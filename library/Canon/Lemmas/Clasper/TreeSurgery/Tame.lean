/-
Strict tree claspers of every degree are tame.
-/
import Canon.Lemmas.Clasper.TreeSurgery.AtlasPlaces
import Canon.Lemmas.Clasper.TreeSurgery.FingerIsotopy
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Clasper.AtlasCompare

/-!
# Tameness of strict tree claspers

Seen from one of its ends, the surgery on an edge moves only points of a thin tube at that end
and of the cylinder at the other end.  So the solid tori of other places avoid it as soon as none
of them sits at the constituent of the other end.  A tree of places grows by pairs of edges from
a free place to new constituents; performing the surgery on the newest edges first, each seen
from its old end, every later solid torus avoids the earlier moves, and the composite realises
the surgery on the whole tree.

## Main results

* `Clasper.TreeSurgery.PlaceSystem.exists_exchange_induction`: surgery on a tree of places, by
  composing surgeries on edges, with any property that this composition keeps.
* `Clasper.TreeSurgery.PlaceSystem.exists_exchange_of_isTreeSet`: surgery on a tree of places.
* `Clasper.GraphClasper.IsSurgeryTube.exists_isTubeExchange_of_isStrict`: strict tree claspers
  are tame, along every system of solid tori.
* `Clasper.GraphClasper.IsTree.exists_isSurgeryMap_of_isStrict`: they have surgery maps.
-/

open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

namespace TreeSurgery

/-- The cylinder at the far end of an edge lies in the cylinder of that end. -/
theorem edgeCylinder_subset : cylinder (9 / 10) (206 / 100) ⊆ endCylinder :=
  cylinder_mono (by norm_num) (by norm_num)

/-- The standard tube lies in the cylinder of an end. -/
theorem stdTube_mem_endCylinder (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 21 / 20) :
    stdTube (t, w) ∈ endCylinder :=
  innerCylinder_subset (tubeRegion_subset_innerCylinder (stdTube_mem_tubeRegion t hw))

/-- The support of the surgery on an edge lies in the domain of the chart of the edge. -/
theorem edgeSupport_subset_edgeDomain : edgeSupport ⊆ PlaceSystem.edgeDomain := by
  rintro q (hq | hq)
  · exact Or.inl (endCylinder_subset_diskLeafDomain
      (innerCylinder_subset (tubeRegion_subset_innerCylinder hq)))
  · exact Or.inr (image_mono (edgeCylinder_subset.trans endCylinder_subset_diskLeafDomain) hq)

namespace PlaceSystem

variable {ι V : Type*} (S : PlaceSystem o ι V)

/-- The solid torus at a place. -/
def tube (x : ι) : ℝ × ℂ → M := S.chart x ∘ stdTube

/-- The neighbourhood covered by the charts of a system of places. -/
def nhd : Set M := ⋃ x, S.chart x '' diskLeafDomain

/-- The second place of an edge maps the flipped model as the chart of the edge does. -/
theorem edgeChart_stdFlip (x : ι) {q : ℝ × ℂ} (hq : q ∈ diskLeafDomain) :
    S.edgeChart x (stdFlip false q) = S.chart (S.partner x) (turn (S.twist x) q) := by
  rw [S.edgeChart_of_mem_flip x (mem_image_of_mem _ hq), stdFlip_eq_turn,
    show turn (S.twist x) (stdFlip false q) = stdFlip false (turn (S.twist x) q) by
      rw [turn_stdFlip (S.twist x) (S.twist x) false q]; simp,
    stdFlip_false_involutive]

/-- A punctured solid torus of one place meets no core of a place. -/
theorem tube_ne_core (x y : ι) {t s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) (h0 : w ≠ 0) :
    S.tube x (t, w) ≠ S.tube y (s, 0) := by
  intro he
  have hx := stdTube_mem_endCylinder t (hw.trans (by norm_num : (1 : ℝ) ≤ 21 / 20))
  have hy := stdTube_mem_endCylinder s (w := 0) (by norm_num)
  have h2 : ‖w‖ ≤ 2 := hw.trans (by norm_num)
  by_cases hc : S.con x = S.con y
  · have e := (S.chart_eq_iff_of_con_eq hc (endCylinder_subset_diskLeafDomain hx)
      (endCylinder_subset_diskLeafDomain hy)).1 he
    by_cases hs : S.slot y - S.slot x = 0
    · rw [hs, slotRot_zero] at e
      have hre : -40 < w.re := by
        linarith [(abs_le.1 ((Complex.abs_re_le_norm w).trans h2)).1]
      exact h0 (exists_int_of_stdTube_eq hre (by norm_num) e).1
    · refine slotRot_stdTube_ne_of_ne (k := 0) (Ne.symm hs) t s (w' := 0) h2 (by norm_num) ?_
      rwa [slotRot_zero]
  · obtain ⟨-, -, e⟩ := S.eq_partner_of_endCylinder hc hx hy he
    refine stdTube_ne_stdFlip_stdTube (S.twist x) s t (w := 0) (by norm_num) h2 ?_
    exact e

/-- **The solid torus of a place avoids the surgery on an edge** seen from `x`, unless the place
is `x` or sits at the constituent of the other end. -/
theorem tube_notMem_edge {x z : ι} (hzx : z ≠ x) (hcon : S.con z ≠ S.con (S.partner x)) (t : ℝ)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    S.tube z (t, w) ∉ S.chart x '' tubeRegion ∪
      S.chart (S.partner x) '' cylinder (9 / 10) (206 / 100) := by
  have hz := stdTube_mem_endCylinder t (hw.trans (by norm_num : (1 : ℝ) ≤ 21 / 20))
  rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
  · have hqE := innerCylinder_subset (tubeRegion_subset_innerCylinder hq)
    by_cases hc : S.con z = S.con x
    · have e := (S.chart_eq_iff_of_con_eq hc (endCylinder_subset_diskLeafDomain hz)
        (endCylinder_subset_diskLeafDomain hqE)).1 he.symm
      obtain ⟨⟨t', w'⟩, ⟨-, hw'⟩, rfl⟩ := hq
      have hw2 : ‖w'‖ ≤ 2 := (mem_closedBall_zero_iff.1 hw').trans (by norm_num)
      have hs : S.slot x - S.slot z ≠ 0 := fun h =>
        hzx (S.eq_of_slot z x hc (sub_eq_zero.1 h).symm)
      refine slotRot_stdTube_ne_of_ne (k := 0) (Ne.symm hs) t t'
        (hw.trans (by norm_num)) hw2 ?_
      rwa [slotRot_zero]
    · obtain ⟨e, -, -⟩ := S.eq_partner_of_endCylinder hc hz hqE he.symm
      refine hcon ?_
      rw [e, S.partner_partner]
  · obtain ⟨e, -, -⟩ :=
      S.eq_partner_of_endCylinder hcon hz (edgeCylinder_subset hq) he.symm
    exact hzx ((S.partner_partner z).symm.trans ((congrArg S.partner e).symm.trans
      (S.partner_partner x)))

/-- A map is the surgery map of an edge, seen from `x`, when it is the clasp surgery map in the
chart of the edge and the identity outside the support. -/
def IsEdgeMap (x : ι) (f : M → M) : Prop :=
  (∀ q ∈ edgeDomain, q ∉ claspCores →
    f (S.edgeChart x q) = S.edgeChart x (claspSurgery q)) ∧
    ∀ p, p ∉ S.edgeChart x '' edgeSupport → f p = p

variable [T2Space M] [CompleteSpace E]

/-- **Surgery on one edge**, seen from its end `x`. -/
theorem exists_edgeExchange (x : ι) :
    ∃ (ν : ({x, S.partner x} : Set ι) → ℝ × ℂ → M) (f : M → M) (D : Set M),
      IsSupportedExchange o (fun z : ({x, S.partner x} : Set ι) => S.tube z.1) ν f D ∧
        D ⊆ S.chart x '' tubeRegion ∪ S.chart (S.partner x) '' cylinder (9 / 10) (206 / 100) ∧
        S.IsEdgeMap x f := by
  classical
  obtain ⟨hsm, hinj, hspec⟩ := S.edgeChart_spec x
  let U : Opens (ℝ × ℂ) := ⟨edgeDomain, isOpen_edgeDomain⟩
  have hU : ∀ {q}, q ∈ edgeSupport → q ∈ U := fun hq => edgeSupport_subset_edgeDomain hq
  have : Nonempty U := ⟨⟨_, hU (Or.inl (stdTube_mem_tubeRegion 0 (w := 0) (by norm_num)))⟩⟩
  have hex := isSupportedExchange_edge
  have hκU : ∀ (z : Fin 1 × Bool) (t : ℝ) (w : ℂ), ‖w‖ < 1 → edgeTubes z (t, w) ∈ U :=
    fun z t w hw => hU (hex.tube_mem z t w hw)
  have h1 := IsTubeExchange.restrictOpens (U := U) hex.exchange hex.isClosed_cores (fun _ => hU)
    hex.apply_of_notMem hκU fun z q hq => hU (hex.nu_mem z (mem_ball_zero_iff.1 hq.2))
  let j : U → M := fun p => S.edgeChart x p
  have hj : ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ j :=
    hsm.comp_contMDiff contMDiff_subtype_val fun p => p.2
  have hjinj : Injective j := fun p q e => Subtype.ext (hinj p.2 q.2 e)
  have hjor : (stdOr.restrictOpens U).Preserves o j := fun p =>
    Manifold.Orientation.PreservesAt.comp (hspec p p.2).1 (stdOr.restrictOpens_preserves U p)
      (((hsm.contMDiffAt (isOpen_edgeDomain.mem_nhds p.2))).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hK : IsCompact ((Subtype.val : U → ℝ × ℂ) ⁻¹' edgeSupport) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
      show (Subtype.val : U → ℝ × ℂ) '' (Subtype.val ⁻¹' edgeSupport) = edgeSupport from
        Subset.antisymm (image_preimage_subset _ _) fun q hq => ⟨⟨q, hU hq⟩, hq, rfl⟩]
    exact hex.isCompact
  have hC : IsClosed (GraphClasper.tubeCores fun z => opensLift U (edgeTubes z)) := by
    rw [tubeCores_opensLift fun z t => hκU z t 0 (by simp)]
    exact hex.isClosed_cores.preimage continuous_subtype_val
  have hid : ∀ p : U, p ∉ (Subtype.val : U → ℝ × ℂ) ⁻¹' edgeSupport →
      opensLift U (claspSurgery ∘ Subtype.val) p = p := fun p hp => by
    have hp' : claspSurgery p = p := hex.apply_of_notMem p hp
    exact (opensLift_eq_iff (g := claspSurgery ∘ Subtype.val)
      (by show claspSurgery p ∈ U; rw [hp']; exact p.2) p).2 hp'
  set sgn : Fin 1 × Bool → Bool := fun z => z.2 && S.twist x with hsgn
  set pl : Fin 1 × Bool → ι := fun z => if z.2 then S.partner x else x with hpl
  have htube : ∀ z t (w : ℂ), ‖w‖ < 1 →
      S.tube (pl z) (t, w) = j (opensLift U (edgeTubes z) (turn (sgn z) (t, w))) := by
    intro z t w hw
    have hw' : ‖(turn (sgn z) (t, w)).2‖ < 1 := by rwa [norm_turn_snd]
    have hm := hκU z (turn (sgn z) (t, w)).1 _ hw'
    show _ = S.edgeChart x _
    rw [coe_opensLift hm]
    have hd : ∀ p : ℝ × ℂ, ‖p.2‖ < 1 → stdTube p ∈ diskLeafDomain := fun p hp =>
      endCylinder_subset_diskLeafDomain
        (stdTube_mem_endCylinder p.1 (hp.le.trans (by norm_num)))
    obtain ⟨i, b⟩ := z
    cases b
    · show S.chart x (stdTube (t, w)) = S.edgeChart x (stdTube (t, w))
      rw [S.edgeChart_of_mem x (hd _ hw)]
    · show S.chart (S.partner x) (stdTube (t, w)) =
        S.edgeChart x (stdFlip false (stdTube (turn (S.twist x) (t, w))))
      rw [S.edgeChart_stdFlip x (hd _ (by rwa [norm_turn_snd])), turn_stdTube, turn_turn]
  have h2 := ((IsTubeExchange.map h1 hC hK hid hj hjinj hjor).turn sgn).congr_tube
    (κ' := fun z => S.tube (pl z)) htube
  -- the two places, numbered
  let g : Fin 1 × Bool → ({x, S.partner x} : Set ι) := fun z =>
    ⟨pl z, by cases hb : z.2 <;> simp [pl, hb]⟩
  have hg : Bijective g := by
    refine ⟨fun z z' e => ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨i, b⟩ := z
      obtain ⟨i', b'⟩ := z'
      have e' := congrArg Subtype.val e
      obtain rfl : i = i' := Subsingleton.elim _ _
      cases b <;> cases b'
      · rfl
      · exact absurd e'.symm (S.partner_ne x)
      · exact absurd e' (S.partner_ne x)
      · rfl
    · rcases hy with rfl | rfl
      · exact ⟨(0, false), rfl⟩
      · exact ⟨(0, true), rfl⟩
  let e := Equiv.ofBijective g hg
  have h3 := (IsTubeExchange.reindex e.symm h2).congr_tube
    (κ' := fun z : ({x, S.partner x} : Set ι) => S.tube z.1) fun z t w _ => by
      show S.tube z (t, w) = S.tube (g (e.symm z)).1 (t, w)
      rw [show g (e.symm z) = z from e.apply_symm_apply z]
  have hout : ∀ p, p ∉ S.edgeChart x '' edgeSupport →
      extend j (j ∘ opensLift U (claspSurgery ∘ Subtype.val)) id p = p := by
    intro p hp
    by_cases hr : p ∈ range j
    · obtain ⟨q, rfl⟩ := hr
      rw [hjinj.extend_apply, comp_apply, hid q fun hq => hp ⟨q, hq, rfl⟩]
    · exact extend_apply' _ _ _ hr
  refine ⟨_, _, S.edgeChart x '' edgeSupport, ⟨h3, ?_, ?_, hout, ?_, ?_⟩, ?_, ?_, hout⟩
  · exact hex.isCompact.image_of_continuousOn
      (hsm.continuousOn.mono edgeSupport_subset_edgeDomain)
  · have : Finite ({x, S.partner x} : Set ι) := Finite.of_equiv _ e
    refine (isCompact_iUnion fun z => ?_).isClosed
    have hp : Periodic (fun t : ℝ => S.tube z.1 (t, 0)) (2 * Real.pi) := fun t => by
      simp only [tube, comp_apply, stdTube_add_two_pi]
    show IsCompact (range fun t : ℝ => S.tube z.1 (t, 0))
    rw [← hp.image_Icc Real.two_pi_pos 0]
    refine isCompact_Icc.image ((S.contMDiffOn_chart z.1).continuousOn.comp_continuous
      (contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const)) fun t =>
        endCylinder_subset_diskLeafDomain (stdTube_mem_endCylinder t (by norm_num)))
  · intro z t w hw
    obtain ⟨z', rfl⟩ := e.surjective z
    show S.tube (pl z') (t, w) ∈ _
    rw [htube z' t w hw]
    have hw' : ‖(turn (sgn z') (t, w)).2‖ < 1 := by rwa [norm_turn_snd]
    have hm := hex.tube_mem z' (turn (sgn z') (t, w)).1 _ hw'
    exact ⟨_, hm, congrArg (S.edgeChart x) (coe_opensLift (hU hm)).symm⟩
  · intro z t w hw h0 hc
    obtain ⟨y, hy⟩ := mem_iUnion.1 hc
    obtain ⟨s, hs⟩ := hy
    exact S.tube_ne_core z.1 y.1 hw.le h0 hs.symm
  · rintro _ ⟨q, hq | ⟨q', hq', rfl⟩, rfl⟩
    · exact Or.inl ⟨q, hq, (S.edgeChart_of_mem x (endCylinder_subset_diskLeafDomain
        (innerCylinder_subset (tubeRegion_subset_innerCylinder hq)))).symm⟩
    · exact Or.inr ⟨_, turn_mem_cylinder _ hq', (S.edgeChart_stdFlip x
        (endCylinder_subset_diskLeafDomain (edgeCylinder_subset hq'))).symm⟩
  · intro q hq hqc
    have hm : claspSurgery q ∈ U := by
      by_cases hs : q ∈ edgeSupport
      · exact hU (claspSurgery_mapsTo hs hqc)
      · rw [hex.apply_of_notMem q hs]; exact hq
    show extend j _ id (j ⟨q, hq⟩) = _
    rw [hjinj.extend_apply, comp_apply]
    exact congrArg (S.edgeChart x) (coe_opensLift (g := claspSurgery ∘ Subtype.val) hm)

omit [T2Space M] [CompleteSpace E] in
/-- The support of the surgery on an edge lies in the neighbourhood covered by the charts. -/
theorem edge_subset_nhd (x : ι) :
    S.chart x '' tubeRegion ∪ S.chart (S.partner x) '' cylinder (9 / 10) (206 / 100) ⊆ S.nhd := by
  rintro p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact mem_iUnion.2 ⟨x, mem_image_of_mem _ (endCylinder_subset_diskLeafDomain
      (innerCylinder_subset (tubeRegion_subset_innerCylinder hq)))⟩
  · exact mem_iUnion.2 ⟨S.partner x, mem_image_of_mem _
      (endCylinder_subset_diskLeafDomain (edgeCylinder_subset hq))⟩

omit [T2Space M] [CompleteSpace E] in
/-- Surgeries on two disjoint sets of places, the second avoiding the support of the first, make
a surgery on their union. -/
theorem exists_exchange_union {A B : Set ι} (hd : Disjoint A B) {νA : A → ℝ × ℂ → M}
    {νB : B → ℝ × ℂ → M} {fA fB : M → M} {DA DB : Set M}
    (hA : IsSupportedExchange o (fun z : A => S.tube z) νA fA DA)
    (hB : IsSupportedExchange o (fun z : B => S.tube z) νB fB DB)
    (havoid : ∀ z ∈ B, ∀ t (w : ℂ), ‖w‖ < 1 → S.tube z (t, w) ∉ DA) :
    ∃ ν : ↥(A ∪ B) → ℝ × ℂ → M,
      IsSupportedExchange o (fun z : ↥(A ∪ B) => S.tube z) ν (fB ∘ fA) (DA ∪ DB) := by
  classical
  have h := (hA.comp hB fun z t w hw => havoid z z.2 t w hw).reindex (Equiv.Set.union hd)
  have e : (fun z : ↥(A ∪ B) => Sum.elim (fun z : A => S.tube z.1) (fun z : B => S.tube z.1)
      (Equiv.Set.union hd z)) = fun z : ↥(A ∪ B) => S.tube z.1 := by
    funext z
    rcases z.2 with hz | hz
    · rw [Equiv.Set.union_apply_left hd hz]
      rfl
    · rw [Equiv.Set.union_apply_right hd hz]
      rfl
  rw [e] at h
  exact ⟨_, h⟩

/-- **Surgery on a tree of places, by composing surgeries on edges**, with any property that
holds for the maps of edges and is kept by the composition. -/
theorem exists_exchange_induction {P : Set ι → ℕ → (M → M) → Prop}
    (base : ∀ {x : ι} {ν : ({x, S.partner x} : Set ι) → ℝ × ℂ → M} {f : M → M} {D : Set M},
      IsSupportedExchange o (fun z : ({x, S.partner x} : Set ι) => S.tube z.1) ν f D →
      S.IsEdgeMap x f → P {x, S.partner x} 1 f)
    (step : ∀ {C : Set ι} {m : ℕ} {y₀ y₁ y₂ : ι} {ν : C → ℝ × ℂ → M} {f f₁ f₂ : M → M}
      {D : Set M}, S.IsTreeSet C m → S.IsFree C y₀ → S.con y₁ = S.con y₀ → S.con y₂ = S.con y₀ →
      y₁ ≠ y₀ → y₂ ≠ y₀ → y₁ ≠ y₂ → (∀ y ∈ C, S.con y ≠ S.con (S.partner y₁)) →
      (∀ y ∈ C, S.con y ≠ S.con (S.partner y₂)) →
      IsSupportedExchange o (fun z : C => S.tube z) ν f D → P C m f →
      S.IsEdgeMap y₁ f₁ → S.IsEdgeMap y₂ f₂ →
      P (C ∪ {y₁, S.partner y₁, y₂, S.partner y₂}) (m + 1) (f ∘ (f₂ ∘ f₁)))
    {C : Set ι} {m : ℕ} (hC : S.IsTreeSet C m) :
    ∃ (ν : C → ℝ × ℂ → M) (f : M → M) (D : Set M),
      IsSupportedExchange o (fun z : C => S.tube z) ν f D ∧ D ⊆ S.nhd ∧ P C m f := by
  induction hC with
  | edge x =>
    obtain ⟨ν, f, D, h, hD, hf⟩ := S.exists_edgeExchange x
    exact ⟨ν, f, D, h, hD.trans (S.edge_subset_nhd x), base h hf⟩
  | @grow C m y₀ y₁ y₂ hC hy₀ h₁ h₂ h₀₁ h₀₂ h₁₂ hf₁ hf₂ ih =>
    obtain ⟨ν, f, D, h, hD, hP⟩ := ih
    obtain ⟨ν₁, f₁, D₁, hh₁, hD₁, he₁⟩ := S.exists_edgeExchange y₁
    obtain ⟨ν₂, f₂, D₂, hh₂, hD₂, he₂⟩ := S.exists_edgeExchange y₂
    have hP' := step hC hy₀ h₁ h₂ h₀₁ h₀₂ h₁₂ hf₁ hf₂ h hP he₁ he₂
    have hc12 : S.con y₂ = S.con y₁ := h₂.trans h₁.symm
    have hp12 : S.con (S.partner y₂) ≠ S.con (S.partner y₁) := fun e =>
      h₁₂ (S.eq_of_con_eq hc12 e).symm
    have hy₁C : y₁ ∉ C := fun hy => h₀₁ (hy₀.2 y₁ hy h₁)
    have hy₂C : y₂ ∉ C := fun hy => h₀₂ (hy₀.2 y₂ hy h₂)
    have hd : Disjoint ({y₁, S.partner y₁} : Set ι) {y₂, S.partner y₂} := by
      have e1 : y₁ ≠ S.partner y₂ := fun e => S.con_partner_ne y₂ (e ▸ hc12.symm)
      have e2 : S.partner y₁ ≠ y₂ := fun e => S.con_partner_ne y₁ (e ▸ hc12)
      have e3 : S.partner y₁ ≠ S.partner y₂ := fun e => hp12 (congrArg S.con e).symm
      rw [Set.disjoint_left]
      rintro z (rfl | rfl) (hz | hz)
      exacts [h₁₂ hz, e1 hz, e2 hz, e3 hz]
    obtain ⟨ν', h'⟩ := S.exists_exchange_union hd hh₁ hh₂ fun z hz t w hw hmem => by
      refine S.tube_notMem_edge ?_ ?_ t hw.le (hD₁ hmem)
      · rcases hz with rfl | rfl
        · exact h₁₂.symm
        · exact fun e => S.con_partner_ne y₂ (by rw [e]; exact hc12.symm)
      · rcases hz with rfl | rfl
        · exact hc12 ▸ (S.con_partner_ne y₁).symm
        · exact hp12
    have hd' : Disjoint ({y₁, S.partner y₁} ∪ {y₂, S.partner y₂} : Set ι) C := by
      rw [Set.disjoint_left]
      rintro z ((rfl | rfl) | (rfl | rfl)) hz
      exacts [hy₁C hz, hf₁ _ hz rfl, hy₂C hz, hf₂ _ hz rfl]
    obtain ⟨ν'', h''⟩ := S.exists_exchange_union hd' h' h fun z hz t w hw hmem => by
      rcases hmem with hmem | hmem
      · exact S.tube_notMem_edge (x := y₁) (z := z) (fun e => hy₁C (e ▸ hz)) (hf₁ z hz) t
          hw.le (hD₁ hmem)
      · exact S.tube_notMem_edge (x := y₂) (z := z) (fun e => hy₂C (e ▸ hz)) (hf₂ z hz) t
          hw.le (hD₂ hmem)
    have hset : C ∪ {y₁, S.partner y₁, y₂, S.partner y₂} =
        {y₁, S.partner y₁} ∪ {y₂, S.partner y₂} ∪ C := by
      ext z
      simp only [mem_union, mem_insert_iff, mem_singleton_iff]
      tauto
    rw [hset] at hP' ⊢
    exact ⟨ν'', _, _, h'', union_subset (union_subset (hD₁.trans (S.edge_subset_nhd y₁))
      (hD₂.trans (S.edge_subset_nhd y₂))) hD, hP'⟩

/-- **Surgery on a tree of places.** -/
theorem exists_exchange_of_isTreeSet {C : Set ι} {m : ℕ} (hC : S.IsTreeSet C m) :
    ∃ (ν : C → ℝ × ℂ → M) (f : M → M) (D : Set M),
      IsSupportedExchange o (fun z : C => S.tube z) ν f D ∧ D ⊆ S.nhd := by
  obtain ⟨ν, f, D, h, hD, -⟩ := S.exists_exchange_induction (P := fun _ _ _ => True)
    (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) hC
  exact ⟨ν, f, D, h, hD⟩

end PlaceSystem

end TreeSurgery

namespace GraphClasper

variable [T2Space M] {γ : Set M}

open TreeSurgery in
/-- **Strict tree claspers are tame**, in every degree and along every system of solid tori: some
map of the manifold which is the identity outside a compact subset of the neighbourhood realises
the surgery. -/
theorem IsSurgeryTube.exists_isTubeExchange_of_isStrict {G : GraphClasper o γ} (hT : G.IsTree)
    (hS : G.IsStrict) {N : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : G.IsSurgeryTube N κ) :
    ∃ (f : M → M) (ν : Fin G.numEdges × Bool → ℝ × ℂ → M),
      (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧ IsTubeExchange o κ ν f := by
  classical
  obtain ⟨ι, V, -, S, ends, hC, htube, hN, -⟩ := G.exists_placeSystem hT hS hκ
  have hd := hT.numDiskLeaves_eq hS
  obtain ⟨ends', twist, χ, hA, -, -⟩ := id hκ
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos
    (by rw [hA.finrank_eq (Sum.inr (Sum.inl ⟨0, by omega⟩))]; norm_num)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ν, f, D, h, hD⟩ := S.exists_exchange_of_isTreeSet hC
  refine ⟨f, _, ⟨D, h.isCompact, hN ▸ hD, h.apply_of_notMem⟩,
    (IsTubeExchange.reindex (ends.symm.trans (Equiv.Set.univ ι).symm) h.exchange).congr_tube
      fun x t w hw => ?_⟩
  conv_lhs => rw [← ends.apply_symm_apply x]
  exact htube _ t w hw.le

/-- **Strict tree claspers of every degree have surgery maps.** -/
theorem IsTree.exists_isSurgeryMap_of_isStrict {G : GraphClasper o γ} (hT : G.IsTree)
    (hS : G.IsStrict) : ∃ f : M → M, G.IsSurgeryMap f := by
  obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
  have hκ : G.IsSurgeryTube (⋃ c, χ c '' chartDomain c) fun z p =>
      χ (endConstituent (ends.symm z)) (slotRot (endSlot (ends.symm z)) (stdTube p)) :=
    ⟨ends, twist, χ, hχ, rfl, fun x t w _ => by simp only [Equiv.symm_apply_apply]⟩
  obtain ⟨f, ν, hK, hex⟩ := hκ.exists_isTubeExchange_of_isStrict hT hS
  exact ⟨f, _, _, ν, hκ, hK, hκ.isFramedTubes, hex⟩

end GraphClasper

end Clasper
