/-
Embedded trees of edge ends: the combinatorics and the overlaps of their charts.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Regions
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.SlotDir
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique

/-!
# Systems of places

For surgery on tree claspers it is convenient to see every end of an edge, a place, through its
own chart of the domain of a disk-leaf.  `Clasper.TreeSurgery.PlaceSystem` records what is used:
where two such charts meet, and that every edge is a bridge.  The two charts of an edge glue to
`PlaceSystem.edgeChart`, an embedding of the union of the two domains.

`Clasper.TreeSurgery.IsTreeSet` says that a set of places is built from one edge by attaching two
edges at a free end, repeatedly; the number attached is the number of free ends less one.

## Main results

* `Clasper.TreeSurgery.PlaceSystem.exists_isTreeSet`: a connected bridged set of places with
  constituents of one or three places is built in this way.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- Rotations to slots compose by adding the slots. -/
theorem slotRot_add (j k : Fin 3) (p : ℝ × ℂ) :
    slotRot j (slotRot k p) = slotRot (j + k) p := by
  simp only [slotRot, slotDir_add, mul_assoc]

/-- A twisted flip is an untwisted flip followed by the turn. -/
theorem stdFlip_eq_turn (b : Bool) (p : ℝ × ℂ) : stdFlip b p = stdFlip false (turn b p) := by
  cases b <;> simp [stdFlip, turn, turnOver]

namespace TreeSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The places of the ends of a system of edges in an oriented manifold, each with a chart of
the domain of a disk-leaf.  Charts meet only at one constituent, through the rotation between
the slots, or in the band of an edge between two constituents, through its flip; every edge is a
bridge, witnessed by a function of the constituents that changes only along it. -/
structure PlaceSystem (o : Manifold.Orientation I M) (ι V : Type*) where
  /-- The constituent of a place. -/
  con : ι → V
  /-- The slot of a place at its constituent. -/
  slot : ι → Fin 3
  /-- The other end of the edge at a place. -/
  partner : ι → ι
  /-- The twist of the edge at a place. -/
  twist : ι → Bool
  /-- The chart at a place. -/
  chart : ι → ℝ × ℂ → M
  partner_partner : ∀ x, partner (partner x) = x
  twist_partner : ∀ x, twist (partner x) = twist x
  eq_of_slot : ∀ x y, con x = con y → slot x = slot y → x = y
  bridge : ∀ x, ∃ f : V → ℝ, f (con x) ≠ f (con (partner x)) ∧
    ∀ y, y ≠ x → y ≠ partner x → f (con y) = f (con (partner y))
  contMDiffOn_chart : ∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (chart x) diskLeafDomain
  preservesAt_chart : ∀ x, ∀ p ∈ diskLeafDomain,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (chart x) p
  chart_mem_interior : ∀ x, ∀ p ∈ diskLeafDomain, chart x p ∈ I.interior M
  chart_eq_iff : ∀ x y p p', p ∈ diskLeafDomain → p' ∈ diskLeafDomain →
    (chart x p = chart y p' ↔ (con x = con y ∧ slotRot (slot x) p = slotRot (slot y) p') ∨
      ∃ z, con z = con x ∧ con (partner z) = con y ∧ ∃ q ∈ stdOverlap,
        slotRot (slot x) p = slotRot (slot z) q ∧
          slotRot (slot y) p' = slotRot (slot (partner z)) (stdFlip (twist z) q))

namespace PlaceSystem

variable {o : Manifold.Orientation I M} {ι V : Type*} (S : PlaceSystem o ι V)

/-- The two ends of an edge lie at different constituents. -/
theorem con_partner_ne (x : ι) : S.con (S.partner x) ≠ S.con x := by
  intro h
  obtain ⟨f, hf, -⟩ := S.bridge x
  exact hf (by rw [h])

/-- The two ends of an edge are different places. -/
theorem partner_ne (x : ι) : S.partner x ≠ x :=
  fun h => S.con_partner_ne x (by rw [h])

/-- Two constituents are joined by at most one edge. -/
theorem eq_of_con_eq {x y : ι} (h : S.con x = S.con y)
    (h' : S.con (S.partner x) = S.con (S.partner y)) : x = y := by
  by_contra hne
  obtain ⟨f, hf, hf'⟩ := S.bridge x
  refine hf ?_
  rw [h, h']
  exact hf' y (fun e => hne e.symm) fun e => S.con_partner_ne x (by rw [← e, ← h])

/-- Charts at two places of one constituent meet through the rotation between the slots. -/
theorem chart_eq_iff_of_con_eq {x y : ι} (h : S.con x = S.con y) {p p' : ℝ × ℂ}
    (hp : p ∈ diskLeafDomain) (hp' : p' ∈ diskLeafDomain) :
    S.chart x p = S.chart y p' ↔ p = slotRot (S.slot y - S.slot x) p' := by
  rw [S.chart_eq_iff x y p p' hp hp']
  have key : slotRot (S.slot x) p = slotRot (S.slot y) p' ↔
      p = slotRot (S.slot y - S.slot x) p' := by
    conv_lhs =>
      rhs
      rw [show S.slot y = S.slot x + (S.slot y - S.slot x) by abel, ← slotRot_add]
    exact (slotRot_injective _).eq_iff
  constructor
  · rintro (⟨-, e⟩ | ⟨z, hz, hz', -⟩)
    · exact key.1 e
    · exact absurd (hz'.trans (h.symm.trans hz.symm)) (S.con_partner_ne z)
  · exact fun e => Or.inl ⟨h, key.2 e⟩

/-- Charts at the same place agree only at the same point. -/
theorem injOn_chart (x : ι) : InjOn (S.chart x) diskLeafDomain := by
  intro p hp p' hp' h
  rw [S.chart_eq_iff_of_con_eq rfl hp hp', sub_self] at h
  simpa [slotRot, slotDir] using h

/-- Charts at places of different constituents meet only through an edge between those. -/
theorem exists_edge_of_chart_eq {x y : ι} (h : S.con x ≠ S.con y) {p p' : ℝ × ℂ}
    (hp : p ∈ diskLeafDomain) (hp' : p' ∈ diskLeafDomain) (he : S.chart x p = S.chart y p') :
    ∃ z, S.con z = S.con x ∧ S.con (S.partner z) = S.con y ∧ ∃ q ∈ stdOverlap,
      slotRot (S.slot x) p = slotRot (S.slot z) q ∧
        slotRot (S.slot y) p' = slotRot (S.slot (S.partner z)) (stdFlip (S.twist z) q) := by
  rcases (S.chart_eq_iff x y p p' hp hp').1 he with ⟨h', -⟩ | h'
  · exact absurd h' h
  · exact h'

/-- A point of the cylinder of an end lies in the overlap box of no other slot. -/
theorem slot_eq_of_endCylinder {p q : ℝ × ℂ} (hp : p ∈ endCylinder) (hq : q ∈ stdOverlap)
    {j k : Fin 3} (h : slotRot j p = slotRot k q) : j = k := by
  by_contra hne
  have e : q = slotRot (j - k) p := by
    refine slotRot_injective k ?_
    rw [slotRot_add, ← h, add_sub_cancel]
  have := re_of_mem_slotRot_endCylinder (sub_ne_zero.2 hne) hp
  rw [← e] at this
  linarith [hq.2.1]

/-- The cylinders of two places at different constituents meet only if they are the ends of one
edge, and then in the box of overlap through the flip. -/
theorem eq_partner_of_endCylinder {x y : ι} (h : S.con x ≠ S.con y) {p p' : ℝ × ℂ}
    (hp : p ∈ endCylinder) (hp' : p' ∈ endCylinder) (he : S.chart x p = S.chart y p') :
    y = S.partner x ∧ p ∈ stdOverlap ∧ p' = stdFlip (S.twist x) p := by
  obtain ⟨z, hz, hz', q, hq, e1, e2⟩ := S.exists_edge_of_chart_eq h
    (endCylinder_subset_diskLeafDomain hp) (endCylinder_subset_diskLeafDomain hp') he
  have hx : z = x := S.eq_of_slot z x hz (slot_eq_of_endCylinder hp hq e1).symm
  subst hx
  have hy : S.partner z = y := S.eq_of_slot _ _ hz'
    (slot_eq_of_endCylinder hp' (stdOverlap_stdFlip_mem _ hq) e2).symm
  subst hy
  obtain rfl := slotRot_injective _ e1
  exact ⟨rfl, hq, slotRot_injective _ e2⟩

/-- The domain of the chart of an edge. -/
def edgeDomain : Set (ℝ × ℂ) := diskLeafDomain ∪ stdFlip false '' diskLeafDomain

/-- The chart of the edge at a place: the two charts of its ends, glued along the band. -/
def edgeChart (x : ι) (q : ℝ × ℂ) : M :=
  open Classical in
  if q ∈ diskLeafDomain then S.chart x q else S.chart (S.partner x) (stdFlip (S.twist x) q)

/-- Turning over does not change the domain of a disk-leaf chart. -/
theorem turn_mem_diskLeafDomain (b : Bool) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    turn b p ∈ diskLeafDomain := by
  cases b
  · exact hp
  · exact turnOver_mem_diskLeafDomain hp

/-- On the flipped domain the twisted flip lands in the domain. -/
theorem stdFlip_mem_diskLeafDomain {q : ℝ × ℂ} (b : Bool)
    (hq : q ∈ stdFlip false '' diskLeafDomain) : stdFlip b q ∈ diskLeafDomain := by
  obtain ⟨p, hp, rfl⟩ := hq
  rw [stdFlip_eq_turn, show turn b (stdFlip false p) = stdFlip false (turn b p) by
    rw [turn_stdFlip b b false p]; simp, stdFlip_false_involutive]
  exact turn_mem_diskLeafDomain b hp

/-- On the domain of its first end the chart of an edge is the chart of that end. -/
theorem edgeChart_of_mem (x : ι) {q : ℝ × ℂ} (hq : q ∈ diskLeafDomain) :
    S.edgeChart x q = S.chart x q := if_pos hq

/-- On the flipped domain the chart of an edge is the chart of its second end after the twisted
flip. -/
theorem edgeChart_of_mem_flip (x : ι) {q : ℝ × ℂ} (hq : q ∈ stdFlip false '' diskLeafDomain) :
    S.edgeChart x q = S.chart (S.partner x) (stdFlip (S.twist x) q) := by
  by_cases h : q ∈ diskLeafDomain
  · rw [S.edgeChart_of_mem x h,
      S.chart_eq_iff x (S.partner x) q _ h (stdFlip_mem_diskLeafDomain _ hq)]
    exact Or.inr ⟨x, rfl, rfl, q, diskLeafDomain_inter_flip.subset ⟨h, hq⟩, rfl, rfl⟩
  · exact if_neg h

/-- The domain of the chart of an edge is open. -/
theorem isOpen_edgeDomain : IsOpen edgeDomain := by
  have h := isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))
  have e : stdFlip false '' diskLeafDomain = stdFlip false ⁻¹' diskLeafDomain :=
    Set.ext fun _ => mem_flip_image
  exact h.union (e ▸ h.preimage continuous_stdFlip_false)

/-- The chart of an edge is smooth, orientation preserving and injective, with values in the
interior. -/
theorem edgeChart_spec (x : ι) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (S.edgeChart x) edgeDomain ∧ InjOn (S.edgeChart x) edgeDomain ∧
      ∀ q ∈ edgeDomain, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (S.edgeChart x) q ∧
          S.edgeChart x q ∈ I.interior M := by
  have hD := isOpen_chartDomain (nl := 0) (nd := 1) (nn := 0) (Sum.inr (Sum.inl 0))
  change IsOpen diskLeafDomain at hD
  have hFo : IsOpen (stdFlip false '' diskLeafDomain) := by
    have e : stdFlip false '' diskLeafDomain = stdFlip false ⁻¹' diskLeafDomain :=
      Set.ext fun _ => mem_flip_image
    exact e ▸ hD.preimage continuous_stdFlip_false
  have hF : ∀ q, SmoothPosAt (stdFlip (S.twist x)) q := by
    intro q
    have e : stdFlip (S.twist x) = stdFlip false ∘ turn (S.twist x) :=
      funext (stdFlip_eq_turn _)
    rw [e]
    refine SmoothPosAt.comp (smoothPosAt_stdFlip _) ⟨(contDiff_turn _).contDiffAt, ?_⟩
    cases S.twist x
    · exact (smoothPosAt_id q).2
    · have h2 : turn true = fun p : ℝ × ℂ => (-p.1, Complex.conjCLE p.2) := rfl
      have hd : HasFDerivAt (fun p : ℝ × ℂ => (-p.1, Complex.conjCLE p.2))
          ((-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) q :=
        hasFDerivAt_fst.neg.prodMk
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp q hasFDerivAt_snd)
      have h3 : (((-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) :
          ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
          LinearMap.prodMap ((-1 : ℝ) • LinearMap.id)
            Complex.conjAe.toLinearEquiv.toLinearMap := by
        ext p <;> simp
      rw [h2, hd.fderiv, ContinuousLinearMap.det, h3, LinearMap.det_prodMap, LinearMap.det_smul,
        LinearMap.det_id, Complex.det_conjAe]
      norm_num
  have hsm : ∀ q ∈ edgeDomain, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (S.edgeChart x) q ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (S.edgeChart x) q ∧
      S.edgeChart x q ∈ I.interior M := by
    rintro q (hq | hq)
    · have hev : S.edgeChart x =ᶠ[nhds q] S.chart x :=
        Filter.eventually_of_mem (hD.mem_nhds hq) fun z hz => S.edgeChart_of_mem x hz
      exact ⟨((S.contMDiffOn_chart x).contMDiffAt (hD.mem_nhds hq)).congr_of_eventuallyEq hev,
        (S.preservesAt_chart x q hq).congr_of_eventuallyEq hev.symm,
        by rw [S.edgeChart_of_mem x hq]; exact S.chart_mem_interior x q hq⟩
    · have hev : S.edgeChart x =ᶠ[nhds q] S.chart (S.partner x) ∘ stdFlip (S.twist x) :=
        Filter.eventually_of_mem (hFo.mem_nhds hq) fun z hz => S.edgeChart_of_mem_flip x hz
      have hm := stdFlip_mem_diskLeafDomain (S.twist x) hq
      have hc := (S.contMDiffOn_chart (S.partner x)).contMDiffAt (hD.mem_nhds hm)
      refine ⟨(hc.comp q (hF q).contMDiffAt).congr_of_eventuallyEq hev, ?_, ?_⟩
      · exact (Manifold.Orientation.PreservesAt.comp (S.preservesAt_chart _ _ hm)
          (hF q).preservesAt (hc.mdifferentiableAt (by simp))
          ((hF q).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm
      · rw [S.edgeChart_of_mem_flip x hq]
        exact S.chart_mem_interior _ _ hm
  refine ⟨fun q hq => (hsm q hq).1.contMDiffWithinAt, ?_, fun q hq => (hsm q hq).2⟩
  have cross : ∀ q q', q ∈ diskLeafDomain → q' ∈ stdFlip false '' diskLeafDomain →
      S.edgeChart x q = S.edgeChart x q' → q = q' := by
    intro q q' hq hq' he
    rw [S.edgeChart_of_mem x hq, S.edgeChart_of_mem_flip x hq'] at he
    obtain ⟨z, hz, hz', r, -, e1, e2⟩ := S.exists_edge_of_chart_eq
      (S.con_partner_ne x).symm hq (stdFlip_mem_diskLeafDomain _ hq') he
    obtain rfl := S.eq_of_con_eq hz hz'
    rw [slotRot_injective _ e1]
    have e3 := slotRot_injective _ e2
    rw [stdFlip_eq_turn, stdFlip_eq_turn (S.twist z) r] at e3
    exact (turn_injective _ ((LeftInverse.injective stdFlip_false_involutive) e3)).symm
  rintro q (hq | hq) q' (hq' | hq') he
  · rw [S.edgeChart_of_mem x hq, S.edgeChart_of_mem x hq'] at he
    exact S.injOn_chart x hq hq' he
  · exact cross q q' hq hq' he
  · exact (cross q' q hq' hq he.symm).symm
  · rw [S.edgeChart_of_mem_flip x hq, S.edgeChart_of_mem_flip x hq'] at he
    have e3 := S.injOn_chart _ (stdFlip_mem_diskLeafDomain _ hq)
      (stdFlip_mem_diskLeafDomain _ hq') he
    rw [stdFlip_eq_turn, stdFlip_eq_turn (S.twist x) q'] at e3
    exact turn_injective _ ((LeftInverse.injective stdFlip_false_involutive) e3)

/-- A place is free in a set when it is the only place of the set at its constituent. -/
def IsFree (C : Set ι) (x : ι) : Prop := x ∈ C ∧ ∀ y ∈ C, S.con y = S.con x → y = x

/-- The sets built from one edge by attaching two edges at a free place; the number is the
number of free places less one. -/
inductive IsTreeSet : Set ι → ℕ → Prop
  | edge (x : ι) : IsTreeSet {x, S.partner x} 1
  | grow {C : Set ι} {m : ℕ} {y₀ y₁ y₂ : ι} (hC : IsTreeSet C m) (hy₀ : S.IsFree C y₀)
      (h₁ : S.con y₁ = S.con y₀) (h₂ : S.con y₂ = S.con y₀) (h₀₁ : y₁ ≠ y₀) (h₀₂ : y₂ ≠ y₀)
      (h₁₂ : y₁ ≠ y₂) (hf₁ : ∀ y ∈ C, S.con y ≠ S.con (S.partner y₁))
      (hf₂ : ∀ y ∈ C, S.con y ≠ S.con (S.partner y₂)) :
      IsTreeSet (C ∪ {y₁, S.partner y₁, y₂, S.partner y₂}) (m + 1)

/-- A set of places is closed if it contains, with a place, its partner and the places at its
constituent that lie in the ambient set. -/
def IsClosedIn (C T : Set ι) : Prop :=
  T ⊆ C ∧ (∀ x ∈ T, S.partner x ∈ T) ∧ ∀ x ∈ T, ∀ y ∈ C, S.con y = S.con x → y ∈ T

/-- The constituents beyond an edge: those reached from its far end without crossing it. -/
def side (x : ι) : Set V :=
  {v | Relation.ReflTransGen (fun a b => ∃ z, z ≠ x ∧ z ≠ S.partner x ∧ S.con z = a ∧
    S.con (S.partner z) = b) (S.con (S.partner x)) v}

/-- The near constituent of an edge is not beyond it. -/
theorem con_notMem_side (x : ι) : S.con x ∉ S.side x := by
  obtain ⟨f, hf, hf'⟩ := S.bridge x
  intro h
  have key : ∀ v, v ∈ S.side x → f v = f (S.con (S.partner x)) := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨z, hz, hz', ha, hb⟩ := hstep
      rw [← hb, ← hf' z hz hz', ha, ih]
  exact hf (key _ h)

/-- Beyond an edge that leaves the far end of another one there are only constituents beyond
that one. -/
theorem side_subset {x y : ι} (h : S.con y = S.con (S.partner x)) (hne : y ≠ S.partner x) :
    S.side y ⊂ S.side x := by
  have hyx : y ≠ x := fun e => S.con_partner_ne x (by rw [← h, e])
  have hne' : ¬ (S.partner y = x) := fun e => hne (by rw [← e, S.partner_partner])
  have hbase : S.con (S.partner y) ∈ S.side x :=
    Relation.ReflTransGen.single ⟨y, hyx, hne, h, rfl⟩
  refine ⟨fun v hv => ?_, fun hsub => S.con_notMem_side y
    (hsub (show S.con y ∈ S.side x from h ▸ Relation.ReflTransGen.refl))⟩
  induction hv with
  | refl => exact hbase
  | @tail a b hpre hstep ih =>
    obtain ⟨z, hz, hz', ha, hb⟩ := hstep
    by_cases hzx : z = x
    · subst hzx
      exfalso
      have : S.con z ∈ S.side y := ha ▸ hpre
      refine S.con_notMem_side y ?_
      rw [h]
      exact this.tail ⟨z, fun e => hyx e.symm, fun e => hne' e.symm, rfl, rfl⟩
    · by_cases hzx' : z = S.partner x
      · subst hzx'
        exfalso
        refine S.con_notMem_side y ?_
        rw [h, ha]
        exact hpre
      · exact ih.tail ⟨z, hzx, hzx', ha, hb⟩

/-- **Every finite tree of places is built by attaching pairs of edges.**  A finite nonempty
connected set of places closed under partners, in which a constituent has at most three places
and, if more than one, three, is a tree set for the number of its free places less one. -/
theorem exists_isTreeSet [Finite V] {C : Set ι} (hfin : C.Finite) (hne : C.Nonempty)
    (hp : ∀ x ∈ C, S.partner x ∈ C)
    (hthree : ∀ x ∈ C, ¬ S.IsFree C x → ∀ y, S.con y = S.con x → y ∈ C)
    (htotal : ∀ x ∈ C, ∀ y ∈ C, S.con y = S.con x → y ≠ x →
      ∃ z ∈ C, S.con z = S.con x ∧ z ≠ x ∧ z ≠ y)
    (hconn : ∀ T, S.IsClosedIn C T → T.Nonempty → T = C) :
    ∃ m, S.IsTreeSet C m ∧ m + 1 = {x | S.IsFree C x}.ncard := by
  classical
  induction hn : C.ncard using Nat.strong_induction_on generalizing C with
  | _ n ih =>
  subst hn
  by_cases hall : ∀ x ∈ C, S.IsFree C x
  · obtain ⟨x, hx⟩ := hne
    have hT : S.IsClosedIn C {x, S.partner x} := by
      refine ⟨insert_subset hx (singleton_subset_iff.2 (hp x hx)), ?_, ?_⟩
      · rintro z (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (S.partner_partner x)
      · intro z hz y hy hyz
        have hzC : z ∈ C := by
          rcases hz with rfl | rfl
          · exact hx
          · exact hp x hx
        rw [(hall z hzC).2 y hy hyz]
        exact hz
    have hC := hconn _ hT ⟨x, Or.inl rfl⟩
    refine ⟨1, hC ▸ IsTreeSet.edge x, ?_⟩
    have : {y | S.IsFree C y} = C := Set.ext fun y => ⟨fun h => h.1, hall y⟩
    rw [this, ← hC, ncard_pair (S.partner_ne x).symm]
  -- a place whose far constituent is not free, with the least number of constituents beyond it
  simp only [not_forall] at hall
  obtain ⟨w, hw, hwfree⟩ := hall
  obtain ⟨x, ⟨hx, hxf⟩, hmin⟩ := Set.exists_min_image {x | x ∈ C ∧ ¬ S.IsFree C (S.partner x)}
    (fun x => (S.side x).ncard) (hfin.subset fun x hx => hx.1)
    ⟨S.partner w, hp w hw, by rwa [S.partner_partner]⟩
  set y₀ := S.partner x with hy₀def
  have hy₀ : y₀ ∈ C := hp x hx
  obtain ⟨y₁, hy₁, h₁, h₀₁⟩ : ∃ y ∈ C, S.con y = S.con y₀ ∧ y ≠ y₀ := by
    simp only [IsFree, not_and, not_forall] at hxf
    obtain ⟨y, hy, hye, hne⟩ := hxf hy₀
    exact ⟨y, hy, hye, hne⟩
  obtain ⟨y₂, hy₂, h₂, h₀₂, h₁₂'⟩ := htotal y₀ hy₀ y₁ hy₁ h₁ h₀₁
  have h₁₂ : y₁ ≠ y₂ := h₁₂'.symm
  -- the three places are all the places of this constituent
  have hfull : ∀ y, S.con y = S.con y₀ → y = y₀ ∨ y = y₁ ∨ y = y₂ := by
    intro y hy
    have key : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c := by decide
    rcases key (S.slot y₀) (S.slot y₁) (S.slot y₂) (S.slot y)
      (fun e => h₀₁ (S.eq_of_slot _ _ h₁ e.symm)) (fun e => h₀₂ (S.eq_of_slot _ _ h₂ e.symm))
      (fun e => h₁₂ (S.eq_of_slot _ _ (h₁.trans h₂.symm) e)) with e | e | e
    · exact Or.inl (S.eq_of_slot _ _ hy e)
    · exact Or.inr (Or.inl (S.eq_of_slot _ _ (hy.trans h₁.symm) e))
    · exact Or.inr (Or.inr (S.eq_of_slot _ _ (hy.trans h₂.symm) e))
  have hfree : ∀ y, y ∈ C → S.con y = S.con y₀ → y ≠ y₀ → S.IsFree C (S.partner y) := by
    intro y hy hye hne'
    by_contra h
    have := hmin y ⟨hy, h⟩
    exact absurd (Set.ncard_lt_ncard (S.side_subset hye hne') (Set.toFinite _)) (not_lt.2 this)
  have hz₁ := hfree y₁ hy₁ h₁ h₀₁
  have hz₂ := hfree y₂ hy₂ h₂ h₀₂
  set z₁ := S.partner y₁ with hz₁def
  set z₂ := S.partner y₂ with hz₂def
  have hz₁c : S.con z₁ ≠ S.con y₀ := h₁ ▸ S.con_partner_ne y₁
  have hz₂c : S.con z₂ ≠ S.con y₀ := h₂ ▸ S.con_partner_ne y₂
  have hz₁₂ : z₁ ≠ z₂ := fun e => h₁₂ (by
    rw [← S.partner_partner y₁, ← hz₁def, e, hz₂def, S.partner_partner])
  have hzc : S.con z₁ ≠ S.con z₂ := fun e => hz₁₂ (hz₂.2 z₁ hz₁.1 e)
  set R : Set ι := {y₁, z₁, y₂, z₂} with hRdef
  set C' := C \ R with hC'def
  have hy₀R : y₀ ∉ R := by
    simp only [hRdef, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨h₀₁.symm, fun e => hz₁c (by rw [e]), h₀₂.symm, fun e => hz₂c (by rw [e])⟩
  have hy₀' : y₀ ∈ C' := ⟨hy₀, hy₀R⟩
  have hRC : R ⊆ C :=
    insert_subset hy₁ (insert_subset hz₁.1 (insert_subset hy₂ (singleton_subset_iff.2 hz₂.1)))
  have hCeq : C = C' ∪ R := (sdiff_union_of_subset hRC).symm
  have hp' : ∀ y ∈ C', S.partner y ∈ C' := by
    intro y hy
    refine ⟨hp y hy.1, fun h => hy.2 ?_⟩
    rw [← S.partner_partner y]
    rcases h with e | e | e | e <;> rw [e]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (S.partner_partner y₁)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (S.partner_partner y₂)))
  -- the places at the constituents of the removed edges
  have hRcon : ∀ r ∈ R, ∀ y ∈ C, S.con y = S.con r → y = y₀ ∨ y ∈ R := by
    intro r hr y hy hyr
    rcases hr with rfl | rfl | rfl | rfl
    · rcases hfull y (hyr.trans h₁) with e | e | e <;> simp [hRdef, e]
    · exact Or.inr (hz₁.2 y hy hyr ▸ Or.inr (Or.inl rfl))
    · rcases hfull y (hyr.trans h₂) with e | e | e <;> simp [hRdef, e]
    · exact Or.inr (hz₂.2 y hy hyr ▸ Or.inr (Or.inr (Or.inr rfl)))
  have hfree₀ : S.IsFree C' y₀ := by
    refine ⟨hy₀', fun y hy hye => ?_⟩
    rcases hfull y hye with e | e | e
    · exact e
    · exact absurd (e ▸ Or.inl rfl) hy.2
    · exact absurd (e ▸ Or.inr (Or.inr (Or.inl rfl))) hy.2
  have hfreeiff : ∀ y ∈ C', y ≠ y₀ → (S.IsFree C' y ↔ S.IsFree C y) := by
    intro y hy hne'
    refine ⟨fun h => ⟨hy.1, fun z hz hzy => ?_⟩, fun h => ⟨hy, fun z hz => h.2 z hz.1⟩⟩
    refine h.2 z ⟨hz, fun hzR => ?_⟩ hzy
    rcases hRcon z hzR y hy.1 hzy.symm with e | e
    · exact hne' e
    · exact hy.2 e
  have hlt : C'.ncard < C.ncard :=
    Set.ncard_lt_ncard ⟨sdiff_subset, fun h => (h hy₁).2 (Or.inl rfl)⟩ hfin
  have hthree' : ∀ y ∈ C', ¬ S.IsFree C' y → ∀ z, S.con z = S.con y → z ∈ C' := by
    intro y hy hnf z hz
    have hne' : y ≠ y₀ := fun e => hnf (e ▸ hfree₀)
    rw [hfreeiff y hy hne'] at hnf
    have hzC := hthree y hy.1 hnf z hz
    refine ⟨hzC, fun hzR => ?_⟩
    rcases hRcon z hzR y hy.1 hz.symm with e | e
    · exact hne' e
    · exact hy.2 e
  have htotal' : ∀ y ∈ C', ∀ y' ∈ C', S.con y' = S.con y → y' ≠ y →
      ∃ z ∈ C', S.con z = S.con y ∧ z ≠ y ∧ z ≠ y' := by
    intro y hy y' hy' he hne'
    obtain ⟨z, hz, a, b, c⟩ := htotal y hy.1 y' hy'.1 he hne'
    exact ⟨z, hthree' y hy (fun h => hne' (h.2 y' hy' he)) z a, a, b, c⟩
  have hconn' : ∀ T, S.IsClosedIn C' T → T.Nonempty → T = C' := by
    intro T ⟨hsub, hTp, hTc⟩ hTne
    by_cases h0 : y₀ ∈ T
    · have hclosed : S.IsClosedIn C (T ∪ R) := by
        refine ⟨union_subset (hsub.trans sdiff_subset) hRC, ?_, ?_⟩
        · rintro y (hy | hy)
          · exact Or.inl (hTp y hy)
          · right
            rcases hy with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (S.partner_partner y₁)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl (S.partner_partner y₂)))
        · rintro y (hy | hy) z hz hzy
          · by_cases hzR : z ∈ R
            · exact Or.inr hzR
            · exact Or.inl (hTc y hy z ⟨hz, hzR⟩ hzy)
          · rcases hRcon y hy z hz hzy with e | e
            · exact Or.inl (e ▸ h0)
            · exact Or.inr e
      have hTR := hconn _ hclosed (hTne.mono subset_union_left)
      refine Subset.antisymm hsub fun y hy => ?_
      have : y ∈ T ∪ R := hTR ▸ hy.1
      exact this.resolve_right hy.2
    · exfalso
      have hclosed : S.IsClosedIn C T := by
        refine ⟨hsub.trans sdiff_subset, hTp, fun y hy z hz hzy => ?_⟩
        refine hTc y hy z ⟨hz, fun hzR => ?_⟩ hzy
        rcases hRcon z hzR y (hsub hy).1 hzy.symm with e | e
        · exact h0 (e ▸ hy)
        · exact (hsub hy).2 e
      exact h0 (hconn _ hclosed hTne ▸ hy₀)
  obtain ⟨m, hm, hcard⟩ := ih _ hlt (hfin.subset sdiff_subset) ⟨y₀, hy₀'⟩ hp' hthree' htotal'
    hconn' rfl
  refine ⟨m + 1, ?_, ?_⟩
  · rw [hCeq]
    refine hm.grow hfree₀ h₁ h₂ h₀₁ h₀₂ h₁₂ (fun y hy e => hy.2 ?_) (fun y hy e => hy.2 ?_)
    · exact hz₁.2 y hy.1 e ▸ Or.inr (Or.inl rfl)
    · exact hz₂.2 y hy.1 e ▸ Or.inr (Or.inr (Or.inr rfl))
  · have hfreeC : {y | S.IsFree C y} = ({y | S.IsFree C' y} \ {y₀}) ∪ {z₁, z₂} := by
      ext y
      constructor
      · intro hy
        by_cases hyR : y ∈ R
        · right
          rcases hyR with rfl | rfl | rfl | rfl
          · exact absurd (hy.2 y₀ hy₀ h₁.symm) h₀₁.symm
          · exact Or.inl rfl
          · exact absurd (hy.2 y₀ hy₀ h₂.symm) h₀₂.symm
          · exact Or.inr rfl
        · have hne' : y ≠ y₀ := fun e => h₀₁ ((e ▸ hy).2 y₁ hy₁ h₁)
          exact Or.inl ⟨(hfreeiff y ⟨hy.1, hyR⟩ hne').2 hy, hne'⟩
      · rintro (⟨hy, hne'⟩ | rfl | rfl)
        · exact (hfreeiff y hy.1 hne').1 hy
        · exact hz₁
        · exact hz₂
    have hfin' : {y | S.IsFree C' y}.Finite := hfin.subset fun y hy => hy.1.1
    rw [hfreeC, ncard_union_eq ?_ (hfin'.sdiff) (Set.toFinite _), ncard_pair hz₁₂]
    · have := ncard_sdiff_singleton_add_one (show y₀ ∈ {y | S.IsFree C' y} from hfree₀) hfin'
      simp only [hC'def] at this hcard ⊢
      omega
    · rw [disjoint_left]
      rintro y ⟨hy, -⟩ (rfl | rfl)
      · exact hy.1.2 (Or.inr (Or.inl rfl))
      · exact hy.1.2 (Or.inr (Or.inr (Or.inr rfl)))

variable {S}

/-- A tree set is finite. -/
theorem IsTreeSet.finite {C : Set ι} {m : ℕ} (h : S.IsTreeSet C m) : C.Finite := by
  induction h with
  | edge x => exact (finite_singleton _).insert _
  | grow _ _ _ _ _ _ _ _ _ ih =>
    exact ih.union (((finite_singleton _).insert _).insert _ |>.insert _)

/-- A tree set contains the partners of its places. -/
theorem IsTreeSet.partner_mem {C : Set ι} {m : ℕ} (h : S.IsTreeSet C m) {x : ι} (hx : x ∈ C) :
    S.partner x ∈ C := by
  induction h with
  | edge z =>
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (S.partner_partner z)
  | grow _ _ _ _ _ _ _ _ _ ih =>
    rcases hx with hx | hx
    · exact Or.inl (ih hx)
    · refine Or.inr ?_
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl <;> simp [S.partner_partner]

end PlaceSystem

end TreeSurgery

end Clasper
