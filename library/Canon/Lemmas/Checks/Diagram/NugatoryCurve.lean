/-
Nugatory crossings of a plane diagram and simple closed curves through them.
-/
import Canon.Lemmas.Checks.Diagram.NugatoryRegions
import Canon.Lemmas.FurtherNotions.TwistCurve.Halves

/-!
# Nugatory crossings and closed curves

`Diagram.PD.IsNugatory` counts the faces at a crossing of a code.  Let the code be read off a plane
diagram.  Then the crossing is nugatory exactly when a simple closed curve in the plane meets the
diagram at this crossing only and crosses it there: two of the four half-strands at the crossing are
on each side of the curve.  For a connected diagram it is enough that some points of the diagram are
on each side.

The curve is the zero level of a smooth function that is negative on one part of the diagram and
positive on the rest.  At a crossing that is not nugatory four different regions meet, and a closed
curve that meets the diagram at this crossing only runs in one of them; the other three join the
half-strands on one side of the curve.

## Main results

* `Checks.NugatoryCurve.isNugatory_iff_exists_curve`: nugatory crossings by closed curves.
* `Checks.NugatoryCurve.isNugatory_iff_exists_curve_of_isPreconnected`: the same for connected
  diagrams.
-/

open Set Filter Topology ComplexCurve Diagram Diagram.RawPD.ComplexDrawing
open FurtherNotions.TwistCurve FurtherNotions.PrimeDiagram FurtherProofs.HaydenSundberg
open Checks.NugatoryRegions
open scoped ContDiff

noncomputable section

namespace Checks.NugatoryCurve

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}

/-- **A nugatory crossing cuts a diagram in two.**  Two darts of the crossing `c` are on one face.
Then a class of arcs contains two neighbouring darts of the four at `c`, and at every other crossing
all darts or none. -/
theorem exists_class (A : P.ComplexDrawing o k) {c : P.Crossing} {i j : ZMod 4} (hij : i ≠ j)
    (h : (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, j)) :
    ∃ (l : ZMod 4) (ε : P.Dart → Prop), (∀ d, ε (P.edge d) ↔ ε d) ∧
      (∀ x, x ≠ c → ∀ s t, ε (x, s) ↔ ε (x, t)) ∧ ∀ s, ε (c, s) ↔ s = l ∨ s = l + 1 := by
  classical
  -- the pieces of the code
  let π : P.Crossing → Set P.Crossing := fun a =>
    {b | Relation.ReflTransGen (fun a b => ∃ i : ZMod 4, (P.edge (a, i)).1 = b) a b}
  have hπ : P.IsPieceMap π := by
    have hsym : ∀ d : P.Dart, ∃ i : ZMod 4, (P.edge ((P.edge d).1, i)).1 = d.1 := fun d =>
      ⟨(P.edge d).2, by rw [Prod.mk.eta, P.edge_edge]⟩
    refine ⟨fun d => ?_, fun a b hab => ?_⟩
    · ext b
      exact ⟨fun h => (Relation.ReflTransGen.single ⟨d.2, rfl⟩).trans h,
        fun h => (Relation.ReflTransGen.single (hsym d)).trans h⟩
    · have h1 : b ∈ π b := Relation.ReflTransGen.refl
      rwa [← hab] at h1
  -- the winding numbers around the crossing
  have hrot : ∀ z, P.IsFlowOn π (π c) z → ∀ s,
      A.rightWinding π (c, s + 1) z = A.rightWinding π (c, s) z + z (c, s) := fun z hz s => by
    obtain ⟨h1, h2⟩ := rightWinding_spec (A := A) hz hπ (d := (c, s)) rfl
    rw [show ((c, s + 1) : P.Dart) = P.rot (c, s) from rfl, h2, ← h1, add_sub_cancel]
  have hw := rightWinding_eq_of_sameCycle (A := A) hπ h
  -- the flow along the curves
  obtain ⟨z₀, hz₀, hz₀'⟩ : ∃ z, P.IsFlowOn π (π c) z ∧ ∀ s, z (c, s) ≠ 0 := by
    let z : P.Dart → ℤ := fun d => if π d.1 = π c then (if o.out d then 1 else -1) else 0
    have hopp : ∀ x s, z (x, s + 2) = -z (x, s) := fun x s => by
      have h1 := o.out_opp (x, s)
      have h2 : P.opp (x, s) = (x, s + 2) := rfl
      rw [h2] at h1
      simp only [z, h1]
      split_ifs <;> simp_all
    refine ⟨z, ⟨fun d => ?_, fun x => ?_, fun d hd => by_contra fun h => hd (if_neg h)⟩, fun s => ?_⟩
    · simp only [z, hπ.edge, o.out_edge]
      split_ifs <;> simp_all
    · have h1 : ∑ s : ZMod 4, z (x, s) = z (x, 0) + z (x, 1) + z (x, 2) + z (x, 3) :=
        Fin.sum_univ_four (fun s : ZMod 4 => z (x, s))
      have h2 : z (x, 2) = -z (x, 0) := hopp x 0
      have h3 : z (x, 3) = -z (x, 1) := hopp x 1
      rw [h1, h2, h3]
      ring
    · simp only [z, if_true]
      split_ifs <;> simp
  have hcases : j = i + 1 ∨ i = j + 1 ∨ j = i + 2 := by
    clear * - hij
    revert i j
    decide
  rcases hcases with rfl | rfl | rfl
  · have h1 := hrot z₀ hz₀ i
    rw [← hw] at h1
    exact absurd (left_eq_add.1 h1) (hz₀' i)
  · have h1 := hrot z₀ hz₀ j
    rw [hw] at h1
    exact absurd (left_eq_add.1 h1) (hz₀' j)
  -- a potential that jumps at the two darts only
  let α : P.Dart → ℂ := fun d => (if d = (c, i) then 1 else 0) + if d = (c, i + 1) then 1 else 0
  have hα : ∀ z, P.IsFlowOn π (π c) z → ∑ d, (z d : ℂ) * α d = 0 := fun z hz => by
    have h1 := hrot z hz (i + 1)
    rw [add_assoc, one_add_one_eq_two, ← hw, hrot z hz i, add_assoc, left_eq_add] at h1
    simp only [α, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact_mod_cast h1
  obtain ⟨Φ, hΦ0, hΦ⟩ := hπ.exists_potential c 0 (fun d => α d - α (P.edge d))
    (fun d => by rw [P.edge_edge, neg_sub]) fun z hz => by
      have h3 : ∑ d, (z d : ℂ) * α (P.edge d) = -∑ d, (z d : ℂ) * α d := by
        rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp P.edgePerm]
        refine Finset.sum_congr rfl fun d _ => ?_
        change (z (P.edge d) : ℂ) * α (P.edge (P.edge d)) = _
        rw [hz.1, P.edge_edge]
        push_cast
        ring
      simp only [mul_sub, Finset.sum_sub_distrib, h3, hα z hz, neg_zero, sub_zero]
  refine ⟨i, fun d => π d.1 = π c ∧ ∃ m : ℤ, Odd m ∧ Φ d.1 + α d = m, fun d => ?_,
    fun x hx s t => ?_, fun s => ?_⟩
  · dsimp only
    rw [hπ.edge]
    refine and_congr_right fun hd => ?_
    rw [show Φ (P.edge d).1 + α (P.edge d) = Φ d.1 + α d by linear_combination hΦ d hd]
  · have h1 : ∀ s, α (x, s) = 0 := fun s => by simp [α, hx]
    simp only [h1]
  · have h1 : α (c, s) = ((if s = i ∨ s = i + 1 then 1 else 0 : ℤ) : ℂ) := by
      have h10 : (1 : ZMod 4) ≠ 0 := by decide
      by_cases h4 : s = i
      · simp [α, h4, h10]
      · simp [α, h4]
    simp only [true_and, hΦ0, h1, zero_add, Int.cast_inj, exists_eq_right']
    split_ifs with h2 <;> simp [h2]

/-- Away from the crossing `c` the arcs of the class are a neighbourhood in the drawing. -/
theorem eventually_mem_classSet {ε : P.Dart → Prop} {c : P.Crossing}
    (hε : ∀ d, ε (P.edge d) ↔ ε d) (hother : ∀ x, x ≠ c → ∀ s t, ε (x, s) ↔ ε (x, t)) {p : ℂ}
    (hp : p ∈ classSet A ε) (hpc : p ≠ A.point (c, 0)) :
    ∀ᶠ z in 𝓝 p, z ∈ A.support → z ∈ classSet A ε := by
  -- the ends of the arcs
  have hend : ∀ f, ε f → A.point f ≠ A.point (c, 0) →
      ∀ᶠ z in 𝓝 (A.point f), z ∈ A.support → z ∈ classSet A ε := by
    rintro ⟨x, s⟩ hf hne
    have hx : x ≠ c := fun h => hne (by rw [h, A.point_eq])
    rw [A.point_eq x s] at hne ⊢
    obtain ⟨s₀, hs₀⟩ := Finite.exists_min fun s : ZMod 4 => A.len (x, s)
    filter_upwards [eventually_exists_arcPoint (A := A) x (A.len_pos (x, s₀))] with z hz hzs
    by_cases hzx : z = A.point (x, 0)
    · exact mem_iUnion₂.2 ⟨(x, 0), (hother x hx _ _).1 hf, 0, ⟨le_rfl, (A.len_pos _).le⟩,
        (A.arcPoint_zero _).trans hzx.symm⟩
    · obtain ⟨t, u, hu, rfl⟩ := hz hzs hzx
      exact mem_iUnion₂.2 ⟨(x, t), (hother x hx _ _).1 hf, u,
        ⟨hu.1.le, hu.2.le.trans (hs₀ t)⟩, rfl⟩
  obtain ⟨d, hd, θ, hθ, rfl⟩ := mem_iUnion₂.1 hp
  rcases hθ.1.eq_or_lt with rfl | h0
  · simp only [A.arcPoint_zero] at hpc ⊢
    exact hend d hd hpc
  rcases hθ.2.eq_or_lt with rfl | h1
  · simp only [A.arcPoint_len] at hpc ⊢
    exact hend _ ((hε d).2 hd) hpc
  -- an inner point
  clear hp hpc hend hθ
  wlog hout : o.out d = true generalizing d θ
  · have h2 := this (d := P.edge d) (θ := A.len d - θ) ((hε d).2 hd) (sub_pos.2 h1)
      (by rw [A.len_edge]; linarith) (out_edge_of_not_out hout)
    rwa [A.arcPoint_edge] at h2
  have hlen : A.len d = A.step d := if_pos hout
  obtain ⟨r, hr, hnear⟩ := exists_near_param_of_dist_lt Real.two_pi_pos A.continuous_curve
    A.periodic (A.arcPoint d θ) (lt_min h0 (sub_pos.2 h1))
  filter_upwards [Metric.ball_mem_nhds _ hr] with z hz hzs
  obtain ⟨i, s, rfl⟩ := hzs
  obtain ⟨s', hs', hss⟩ := hnear i s hz
  have hpt : ∀ θ, A.arcPoint d θ = A.curve (A.comp d) (A.par d + θ) := fun θ => by
    rw [arcPoint, o.sgn_of_out hout, one_mul]
  obtain ⟨hi, m, hm⟩ := A.simple_of_mem d hout θ ⟨h0, hlen ▸ h1⟩ i s' (hs'.trans (hpt θ))
  have h3 : A.curve i s = A.arcPoint d (θ + (s - s')) :=
    (A.curve_eq_of_sameParam ⟨hi, m, by linarith⟩).trans (hpt _).symm
  rw [abs_lt, neg_lt, lt_min_iff, lt_min_iff] at hss
  exact mem_iUnion₂.2 ⟨d, hd, _, ⟨by linarith [hss.1.1], by linarith [hss.2.2]⟩, h3.symm⟩

/-- Of four half-strands two have a property that opposite ones do not share. -/
theorem ncard_eq_two_of_opposite {I : ZMod 4 → Prop} (h : ∀ s, I (s + 2) ↔ ¬ I s) :
    {s | I s}.ncard = 2 := by
  classical
  have h2 : I 2 ↔ ¬ I 0 := h 0
  have h3 : I 3 ↔ ¬ I 1 := h 1
  have h4 := Fin.sum_univ_four fun s : ZMod 4 => if I s then 1 else 0
  rw [ncard_eq_toFinset_card', toFinset_ofPred, Finset.card_filter]
  refine h4.trans ?_
  change (if I 0 then 1 else 0) + (if I 1 then 1 else 0) + (if I 2 then 1 else 0) +
    (if I 3 then 1 else 0) = 2
  simp only [h2, h3]
  split_ifs <;> simp_all

/-- **A smooth closed curve through a nugatory crossing**, which meets the drawing nowhere else and
is transversal to both strands. -/
theorem exists_smooth_curve (A : P.ComplexDrawing o k) {c : P.Crossing} {i j : ZMod 4} (hij : i ≠ j)
    (h : (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, j)) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      (∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) ∧
      A.support ∩ range γ = {A.point (c, 0)} ∧ ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧
        (∀ z ∈ range γ, f z = 0) ∧ ∀ s, fderiv ℝ f (A.point (c, 0)) (A.dir (c, s)) ≠ 0 := by
  obtain ⟨l, ε, hε, hother, hc⟩ := exists_class A hij h
  set p := A.point (c, 0) with hp
  set L := side (A.dir (c, l - 1) + A.dir (c, l))
  have hL : ∀ s, (ε (c, s) → L (A.dir (c, s)) < 0) ∧ (¬ ε (c, s) → 0 < L (A.dir (c, s))) :=
    fun s => by
      rw [hc]
      exact side_dir c l s
  have hL0 : ∀ s, L (A.dir (c, s)) ≠ 0 := fun s => by
    by_cases hs : ε (c, s)
    exacts [((hL s).1 hs).ne, ((hL s).2 hs).ne']
  -- the arcs of the class, and the rest of the drawing
  have hsupp := (isCompact_support A).isClosed
  have hFs : classSet A ε ⊆ A.support := by
    refine iUnion₂_subset fun d _ => ?_
    rintro _ ⟨θ, -, rfl⟩
    exact A.curve_mem_support _ _
  let G : Set ℂ := {z | z ∈ A.support ∧ (z ∈ classSet A ε → z = p)}
  have hG : IsCompact G := by
    refine (isCompact_support A).of_isClosed_subset ?_ fun z hz => hz.1
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    by_cases hzs : z ∈ A.support
    · obtain ⟨hzF, hzp⟩ := Classical.not_imp.1 fun h => hz ⟨hzs, h⟩
      filter_upwards [eventually_mem_classSet hε hother hzF hzp, isOpen_ne.mem_nhds hzp]
        with y h1 h2 hy
      exact h2 (hy.2 (h1 hy.1))
    · filter_upwards [hsupp.isOpen_compl.mem_nhds hzs] with y h1 hy
      exact h1 hy.1
  obtain ⟨p₁, hp₁⟩ := (ne_univ_iff_exists_notMem _).1 (isCompact_support A).ne_univ
  have hps : p ∈ A.support := A.point_mem_support _
  have hne : p ≠ p₁ := fun h => hp₁ (h ▸ hps)
  obtain ⟨f, R, hf, hfl, hfF, hfG, hfr, hfR⟩ := exists_regular_of_sides (isCompact_classSet ε) hG
    (p := ![p, p₁]) (L := ![L, Complex.reCLM]) hne
    (fun z hz => ⟨0, (hz.2.2 hz.1).symm⟩)
    (Fin.forall_fin_two.2 ⟨fun h0 => hL0 0 (by rw [show L = 0 from h0]; rfl), fun h0 => by
      have := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h0
      simp at this⟩)
    (Fin.forall_fin_two.2 ⟨eventually_side_of_mem_classSet hε c fun s => (hL s).1, by
      filter_upwards [hsupp.isOpen_compl.mem_nhds hp₁] with z h1 h2
      exact absurd (hFs h2) h1⟩)
    (Fin.forall_fin_two.2 ⟨by
      obtain ⟨s₀, hs₀⟩ := Finite.exists_min fun s : ZMod 4 => A.len (c, s)
      filter_upwards [eventually_side_of_mem_classSet (A := A) (ε := fun d => ¬ ε d) (L := -L)
        (fun d => not_congr (hε d)) c (fun s hs => neg_neg_of_pos ((hL s).2 hs)),
        eventually_exists_arcPoint (A := A) c (A.len_pos (c, s₀))] with z h1 h2 hz hzp
      obtain ⟨s, t, ht, rfl⟩ := h2 hz.1 hzp
      have hmem : A.arcPoint (c, s) t ∈ A.edgeSet (c, s) :=
        ⟨t, ⟨ht.1.le, ht.2.le.trans (hs₀ s)⟩, rfl⟩
      by_cases hs : ε (c, s)
      · exact absurd (hz.2 (mem_iUnion₂.2 ⟨_, hs, hmem⟩)) hzp
      · exact neg_neg_iff_pos.1 (h1 (mem_iUnion₂.2 ⟨_, hs, hmem⟩) hzp), by
      filter_upwards [hsupp.isOpen_compl.mem_nhds hp₁] with z h1 h2
      exact absurd h2.1 h1⟩)
  have hfp : f p = 0 := by simpa using (hfl 0).self_of_nhds
  have hfd : fderiv ℝ f p = L := by
    refine (hfl 0).fderiv_eq.trans ?_
    exact (L.hasFDerivAt.comp _ ((hasFDerivAt_id p).sub_const p)).fderiv
  obtain ⟨γ, hγ, hinj, hγr, hpγ, hγf⟩ := exists_curve_of_regular hf hfr hfR hfp
  refine ⟨γ, hγ, hinj, hγr, Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hps, hpγ⟩), f, hf, hγf,
    fun s => hfd ▸ hL0 s⟩
  rintro z ⟨hzs, hzγ⟩
  by_contra hzp
  have hz : z ∉ range ![p, p₁] := by
    rw [Matrix.range_cons_cons_empty]
    rintro (h | rfl)
    exacts [hzp h, hp₁ hzs]
  by_cases hzF : z ∈ classSet A ε
  · exact (hfF z hzF hz).ne (hγf z hzγ)
  · exact (hfG z ⟨hzs, fun h => absurd h hzF⟩ hz).ne' (hγf z hzγ)

/-- A curve that leaves a closed set runs at first in one component of the complement. -/
theorem eventually_mem_or_notMem {β : ℝ → ℂ} (hβ : Continuous β) {J : Set ℂ}
    (h : ∀ᶠ t in 𝓝[>] 0, β t ∉ J) (x : ℂ) :
    (∀ᶠ t in 𝓝[>] 0, β t ∈ connectedComponentIn Jᶜ x) ∨
      ∀ᶠ t in 𝓝[>] 0, β t ∉ connectedComponentIn Jᶜ x := by
  obtain ⟨η, hη, h1⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h
  by_cases h2 : ∃ t ∈ Ioo 0 η, β t ∈ connectedComponentIn Jᶜ x
  · obtain ⟨t, ht, h3⟩ := h2
    left
    filter_upwards [Ioo_mem_nhdsGT hη] with s hs
    rw [connectedComponentIn_eq h3]
    refine (isPreconnected_Ioo.image β hβ.continuousOn).subset_connectedComponentIn ⟨t, ht, rfl⟩ ?_
      ⟨s, hs, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    exact h1 hr
  · push Not at h2
    exact .inr (by filter_upwards [Ioo_mem_nhdsGT hη] with s hs using h2 s hs)

/-- **A closed curve through a nugatory crossing** meets the drawing nowhere else, and two of the
four half-strands at the crossing are on each side of it. -/
theorem exists_curve (A : P.ComplexDrawing o k) {c : P.Crossing} {i j : ZMod 4} (hij : i ≠ j)
    (h : (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, j)) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      A.support ∩ range γ = {A.point (c, 0)} ∧ ∀ x ∉ range γ,
        {s | ∀ᶠ t in 𝓝[>] 0, A.arcPoint (c, s) t ∈ connectedComponentIn (range γ)ᶜ x}.ncard = 2 := by
  obtain ⟨γ, hγ, hinj, hγr, hmeet, f, hf, hf0, hfd⟩ := exists_smooth_curve A hij h
  obtain ⟨b, hb, -, hbd, -, hbr⟩ := exists_regular_param hγ hinj hγr
  have hbγ : ∀ s, b s ∈ range γ := fun s => hbr ▸ mem_range_self s
  obtain ⟨s₀, hs₀⟩ : A.point (c, 0) ∈ range b := hbr ▸ (hmeet.superset rfl).2
  have hb0 : fderiv ℝ f (A.point (c, 0)) (deriv b s₀) = 0 := by
    have h1 := (hf.differentiable (by simp) (b s₀)).hasFDerivAt.comp_hasDerivAt s₀
      (hb.differentiable (by simp) s₀).hasDerivAt
    rw [show f ∘ b = fun _ => 0 from funext fun s => hf0 _ (hbγ s), hs₀] at h1
    exact h1.unique (hasDerivAt_const s₀ 0)
  -- opposite half-strands are on different sides
  have hside : ∀ s, ∀ᶠ t in 𝓝[>] 0, A.arcPoint (c, s) t ∉ range γ ∧
      ¬ (A.arcPoint (c, s + 2) t ∈ Jordan.inside (range γ) ↔
        A.arcPoint (c, s) t ∈ Jordan.inside (range γ)) := fun s => by
    have h1 : HasDerivAt (A.arcPoint (c, s)) (A.dir (c, s)) 0 := A.hasDerivAt_branch (c, s)
    have h2 : ∀ t, A.arcPoint (c, s) (-t) = A.arcPoint (c, s + 2) t := fun t => by
      change _ = A.curve (A.comp (P.opp (c, s))) (A.par (P.opp (c, s)) + o.sgn (P.opp (c, s)) * t)
      rw [A.comp_opp, A.par_opp, o.sgn_opp, neg_mul_comm]
      rfl
    filter_upwards [eventually_change_sides hγ hinj hγr hbγ (hb.differentiable (by simp) s₀)
      h1.differentiableAt ((A.arcPoint_zero _).trans ((A.point_eq c s).trans hs₀.symm)) (by
        rw [h1.deriv, LinearIndependent.pair_iff]
        intro x y hxy
        have h3 := congrArg (fderiv ℝ f (A.point (c, 0))) hxy
        simp only [map_add, map_smul, hb0, smul_zero, add_zero, map_zero, smul_eq_zero, hfd s,
          or_false] at h3
        refine ⟨h3, ?_⟩
        simpa [h3, hbd s₀] using hxy)] with t ⟨_, h3, h4⟩
    rw [zero_add] at h3 h4
    rw [zero_sub, h2] at h4
    exact ⟨h3, h4⟩
  refine ⟨γ, hγ, hinj, hmeet, fun x hx => ncard_eq_two_of_opposite fun s => ?_⟩
  have hC : ∀ z ∉ range γ, (z ∈ connectedComponentIn (range γ)ᶜ x ↔
      (z ∈ Jordan.inside (range γ) ↔ x ∈ Jordan.inside (range γ))) := fun z hz => by
    have hxC := mem_connectedComponentIn (F := (range γ)ᶜ) hx
    have h1 := disjoint_left.1 (Jordan.disjoint_inside_outside (range γ))
    have h2 := Jordan.mem_inside_or_mem_outside hz
    rcases Jordan.connectedComponentIn_compl_range hγ hinj hx with h | h <;> rw [h] at hxC ⊢
    · simp [hxC]
    · have h3 : x ∉ Jordan.inside (range γ) := fun h => h1 h hxC
      simp only [h3, iff_false]
      exact ⟨fun h h' => h1 h' h, h2.resolve_left⟩
  have h2 : s + 2 + 2 = s := by
    clear * -
    revert s
    decide
  have h1 := eventually_mem_or_notMem (A.continuous_arcPoint (c, s))
    ((hside s).mono fun t h => h.1) x
  have h3 : ∀ᶠ t in 𝓝[>] 0, (A.arcPoint (c, s + 2) t ∈ connectedComponentIn (range γ)ᶜ x ↔
      ¬ A.arcPoint (c, s) t ∈ connectedComponentIn (range γ)ᶜ x) := by
    filter_upwards [hside s, hside (s + 2)] with t h4 h5
    rw [hC _ h4.1, hC _ h5.1]
    have := h4.2
    tauto
  refine ⟨fun h4 h5 => ?_, fun h4 => ?_⟩
  · obtain ⟨t, h6, h7, h8⟩ := (h3.and (h4.and h5)).exists
    exact h6.1 h7 h8
  · filter_upwards [h3, h1.resolve_left h4] with t h5 h6 using h5.2 h6

/-- A point of a set in the closure of a connected subset is in the component of the latter. -/
theorem mem_component_of_mem_closure {F C : Set ℂ} (hC : IsPreconnected C) (hCF : C ⊆ F) {x y : ℂ}
    (hx : x ∈ C) (hy : y ∈ closure C) (hyF : y ∈ F) : y ∈ connectedComponentIn F x :=
  (hC.subset_closure (subset_insert _ _)
    (insert_subset hy subset_closure)).subset_connectedComponentIn (.inr hx) (insert_subset hyF hCF)
    (mem_insert _ _)

/-- The points of an arc are in the closure of the region on its right. -/
theorem arcPoint_mem_closure {C : Set ℂ} {d : P.Dart} (h : A.IsRightOf C d) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (A.len d)) : A.arcPoint d θ ∈ closure C := by
  set v := o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ) with hv
  have hv0 : v ≠ 0 := mul_ne_zero (by rcases o.sgn_eq_or d with h | h <;> simp [h])
    (A.velocity_ne_zero _ _)
  refine mem_closure_of_tendsto ?_ (h θ hθ (-(v * Complex.I)) ?_)
  · have h1 : Continuous fun ε : ℝ => A.arcPoint d θ + ε * -(v * Complex.I) := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Complex.ofReal_zero, zero_mul, add_zero] at h2
  · rw [← hv, cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
    exact Complex.normSq_pos.2 hv0

/-- **A closed curve through a crossing that is not nugatory**, which meets the drawing nowhere
else, has the four half-strands at the crossing on one side. -/
theorem exists_forall_eventually_mem (A : P.ComplexDrawing o k) {c : P.Crossing}
    (hc : ∀ i j, (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, j) → i = j) {γ : Circle → ℂ}
    (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hmeet : A.support ∩ range γ = {A.point (c, 0)}) :
    ∃ x ∉ range γ, ∀ s, ∀ᶠ t in 𝓝[>] 0, A.arcPoint (c, s) t ∈ connectedComponentIn (range γ)ᶜ x := by
  obtain ⟨hps, z₀, hz₀⟩ := hmeet.superset rfl
  choose q hq using A.exists_isRightOf
  let R : ZMod 4 → Set ℂ := fun i => connectedComponentIn A.supportᶜ (q (c, i))
  have hRs : ∀ i, R i ⊆ A.supportᶜ := fun i => connectedComponentIn_subset _ _
  have hRne : ∀ i, q (c, i) ∈ R i := fun i => by
    obtain ⟨θ, hθ, w, hw⟩ := exists_cross_neg (A := A) (c, i)
    obtain ⟨ε, hε⟩ := (hq (c, i) θ hθ w hw).exists
    exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hε⟩)
  -- the curve runs in one of the regions at most
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i ≠ i₀, R i ⊆ (range γ)ᶜ := by
    have hT : IsPreconnected (γ '' {z₀}ᶜ) :=
      (Circle.isPathConnected_compl_singleton z₀).isConnected.isPreconnected.image γ hγ.continuousOn
    have hTs : γ '' {z₀}ᶜ ⊆ A.supportᶜ := by
      rintro _ ⟨z, hz, rfl⟩ hzs
      exact hz (hinj ((hmeet.subset ⟨hzs, mem_range_self z⟩).trans hz₀.symm))
    have key : ∀ i, ∀ y ∈ R i, y ∈ range γ → γ '' {z₀}ᶜ ⊆ R i := by
      rintro i _ hy ⟨z, rfl⟩
      refine A.subset_component_of_mem hT hTs ⟨z, fun h => ?_, rfl⟩ hy
      rw [mem_singleton_iff.1 h, hz₀] at hy
      exact hRs i hy hps
    by_cases h : ∃ i₀, ∃ y ∈ R i₀, y ∈ range γ
    · obtain ⟨i₀, y, hy, hyγ⟩ := h
      refine ⟨i₀, fun i hi x hx hxγ => hi ?_⟩
      have h1 := key i x hx hxγ
      have h2 := key i₀ y hy hyγ
      obtain ⟨z, hz⟩ : (γ '' {z₀}ᶜ).Nonempty :=
        (Circle.isPathConnected_compl_singleton z₀).isConnected.nonempty.image γ
      exact hc _ _ ((region_eq_iff (hq (c, i)) (hq (c, i₀))).1
        ((connectedComponentIn_eq (h1 hz)).trans (connectedComponentIn_eq (h2 hz)).symm))
    · push Not at h
      exact ⟨0, fun i _ y hy => h i y hy⟩
  -- such a region is on one side of the curve, with the two half-strands next to it
  have hoff : ∀ s, ∀ᶠ t in 𝓝[>] 0, A.arcPoint (c, s) t ∉ range γ := fun s => by
    have h1 : HasDerivAt (A.arcPoint (c, s)) (A.dir (c, s)) 0 := A.hasDerivAt_branch (c, s)
    have h2 : A.dir (c, s) ≠ 0 := fun h => by
      have h3 := A.cross_dir_pos (c, s)
      simp [h, cross] at h3
    filter_upwards [(h1.eventually_ne (c := A.point (c, 0)) h2).filter_mono
      (nhdsWithin_mono _ fun t ht => ne_of_gt ht)] with t ht htγ
    exact ht (hmeet.subset ⟨A.curve_mem_support _ _, htγ⟩)
  have hmem : ∀ i ≠ i₀, ∀ s, (∀ᶠ t in 𝓝[>] 0, A.arcPoint (c, s) t ∈ closure (R i)) →
      ∀ᶠ t in 𝓝[>] 0, A.arcPoint (c, s) t ∈ connectedComponentIn (range γ)ᶜ (q (c, i)) := by
    intro i hi s hs
    filter_upwards [hs, hoff s] with t h1 h2
    exact mem_component_of_mem_closure isPreconnected_connectedComponentIn (hi₀ i hi) (hRne i) h1 h2
  have hright : ∀ i ≠ i₀,
      ∀ᶠ t in 𝓝[>] 0, A.arcPoint (c, i) t ∈ connectedComponentIn (range γ)ᶜ (q (c, i)) :=
    fun i hi => hmem i hi i (by
      filter_upwards [Ioo_mem_nhdsGT (A.len_pos (c, i))] with t ht
      exact arcPoint_mem_closure (hq _) ht)
  have hleft : ∀ i, i + 1 ≠ i₀ →
      ∀ᶠ t in 𝓝[>] 0, A.arcPoint (c, i) t ∈ connectedComponentIn (range γ)ᶜ (q (c, i + 1)) :=
    fun i hi => hmem (i + 1) hi i (by
      obtain ⟨x, h1, h2⟩ := exists_region_of_sameCycle (A := A) (d := P.edge (c, i))
        (d' := (c, i + 1)) ⟨1, by
          change P.rot (P.edge (P.edge (c, i))) = _
          rw [P.edge_edge]
          rfl⟩
      rw [region_eq h2 (hq (c, i + 1))] at h1
      filter_upwards [Ioo_mem_nhdsGT (A.len_pos (c, i))] with t ht
      have h3 := arcPoint_mem_closure h1 (θ := A.len (c, i) - t)
        (by rw [A.len_edge]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      rwa [A.arcPoint_edge] at h3)
  have hstep : ∀ i, i ≠ i₀ → i + 1 ≠ i₀ → connectedComponentIn (range γ)ᶜ (q (c, i)) =
      connectedComponentIn (range γ)ᶜ (q (c, i + 1)) := fun i h1 h2 => by
    obtain ⟨t, h3, h4⟩ := ((hright i h1).and (hleft i h2)).exists
    exact (connectedComponentIn_eq h3).trans (connectedComponentIn_eq h4).symm
  obtain ⟨n1, n2, n3, hs⟩ : i₀ + 1 ≠ i₀ ∧ i₀ + 1 + 1 ≠ i₀ ∧ i₀ + 1 + 1 + 1 ≠ i₀ ∧
      ∀ s, s = i₀ ∨ s = i₀ + 1 ∨ s = i₀ + 1 + 1 ∨ s = i₀ + 1 + 1 + 1 := by
    clear * -
    revert i₀
    decide
  refine ⟨q (c, i₀ + 1), hi₀ _ n1 (hRne _), fun s => ?_⟩
  rcases hs s with rfl | rfl | rfl | rfl
  · exact hleft _ n1
  · exact hright _ n1
  · rw [hstep _ n1 n2]
    exact hright _ n2
  · rw [hstep _ n1 n2, hstep _ n2 n3]
    exact hright _ n3

/-- **A closed curve through a crossing of a connected drawing** meets the drawing nowhere else and
has points of the drawing on each side.  Then the crossing is nugatory. -/
theorem exists_sameCycle_of_curve (hA : IsPreconnected A.support) {c : P.Crossing} {γ : Circle → ℂ}
    (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hmeet : A.support ∩ range γ = {A.point (c, 0)})
    (h : ∀ x ∉ range γ, (A.support ∩ connectedComponentIn (range γ)ᶜ x).Nonempty) :
    ∃ i j, i ≠ j ∧ (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, j) := by
  by_contra! hc
  obtain ⟨x, hx, hxs⟩ := exists_forall_eventually_mem A
    (fun i j h => by_contra fun hij => hc i j hij h) hγ hinj hmeet
  set K := connectedComponentIn (range γ)ᶜ x
  -- the other side of the curve
  obtain ⟨y, hy, hyK⟩ : ∃ y ∉ range γ, y ∉ K := by
    obtain ⟨a, ha⟩ := (Jordan.isConnected_inside_range hγ hinj).nonempty
    obtain ⟨b, hb⟩ := (Jordan.isConnected_outside_range hγ).nonempty
    have h1 := disjoint_left.1 (Jordan.disjoint_inside_outside (range γ))
    rcases Jordan.connectedComponentIn_compl_range hγ hinj hx with h2 | h2
    · exact ⟨b, Jordan.outside_subset_compl hb, fun h3 => h1 (h2 ▸ h3) hb⟩
    · exact ⟨a, Jordan.inside_subset_compl ha, fun h3 => h1 ha (h2 ▸ h3)⟩
  set K' := connectedComponentIn (range γ)ᶜ y
  have hKK : Disjoint K K' := disjoint_left.2 fun z h1 h2 => hyK (by
    have h3 : K = K' := (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
    exact h3 ▸ mem_connectedComponentIn hy)
  have hps : A.point (c, 0) ∈ A.support ∩ range γ := hmeet.superset rfl
  have hpK : A.point (c, 0) ∉ K' := fun h => connectedComponentIn_subset _ _ h hps.2
  have hclosed : IsClosed (A.support ∩ K') := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have hzs : z ∈ A.support := (isCompact_support A).isClosed.closure_subset_iff.2
      inter_subset_left hz
    refine ⟨hzs, ?_⟩
    by_cases hzγ : z ∈ range γ
    · obtain rfl : z = A.point (c, 0) := hmeet.subset ⟨hzs, hzγ⟩
      obtain ⟨η, hη, h1⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (eventually_all.2 hxs)
      obtain ⟨w, hw, h2⟩ := ((mem_closure_iff_frequently.1 hz).and_eventually
        (eventually_exists_arcPoint (A := A) c hη)).exists
      obtain ⟨s, t, ht, rfl⟩ := h2 hw.1 fun e => hpK (e ▸ hw.2)
      exact absurd hw.2 (disjoint_left.1 hKK (h1 ht s))
    · exact mem_component_of_mem_closure isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (mem_connectedComponentIn hy)
        (closure_mono inter_subset_right hz) hzγ
  have hopen : IsOpen K' := (isCompact_range hγ).isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨z, -, h1, h2⟩ := isPreconnected_closed_iff.1 hA _ K'ᶜ hclosed hopen.isClosed_compl
    (fun z hz => (em (z ∈ K')).imp (fun h => ⟨hz, h⟩) id)
    ((h y hy).mono fun z hz => ⟨hz.1, hz⟩) ⟨_, hps.1, hpK⟩
  exact h2 h1.2

variable {Q : PD} {s : Q.Orientation} {D : PlaneDiagram k} {comp : Q.Dart → Fin k}
  {par : Q.Dart → ℝ}

/-- A plane diagram seen in the complex plane. -/
theorem exists_drawing (h : Q.IsMarking s D comp par) :
    ∃ (A : Q.toRaw.ComplexDrawing s.toRaw k) (Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ),
      Φ '' (⋃ i, range (D i)) = A.support ∧ (∀ d, Φ (D (comp d) (par d)) = A.point d) ∧
        ∀ d t, Φ (D (comp d) (par d + if s.out d then t else -t)) = A.arcPoint d t := by
  obtain ⟨A, hcurve, -, rfl, rfl⟩ := h.toRaw.exists_complexDrawing
  let Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toHomeomorph
  have hΦ : ∀ v, Φ v = planeToComplex v := fun v => by
    change Complex.orthonormalBasisOneI.repr.symm v = _
    simp [planeToComplex, ← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_two]
  refine ⟨A, Φ, ?_, fun d => (hΦ _).trans (hcurve _ _).symm, fun d t => ?_⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨i, t, (hcurve i t).trans (hΦ _).symm⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨D i t, mem_iUnion.2 ⟨i, t, rfl⟩, (hΦ _).trans (hcurve i t).symm⟩
  · rw [hΦ, ← hcurve]
    refine congrArg (fun r => A.curve (A.comp d) (A.par d + r)) ?_
    change _ = (if s.out d = true then (1 : ℝ) else -1) * t
    split_ifs <;> simp

/-- Simple closed curves that meet a set in one point, in the plane and in the complex plane. -/
theorem exists_curve_iff {E : Type*} [TopologicalSpace E] (Φ : E ≃ₜ ℂ) {S : Set E} {p : E}
    {N : Set ℂ → Prop} :
    (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ Φ '' S ∩ range γ = {Φ p} ∧
      ∀ x ∉ range γ, N (connectedComponentIn (range γ)ᶜ x)) ↔
    ∃ γ : Circle → E, Continuous γ ∧ Function.Injective γ ∧ S ∩ range γ = {p} ∧
      ∀ x ∉ range γ, N (Φ '' connectedComponentIn (range γ)ᶜ x) := by
  have key : ∀ γ : Circle → E, (Continuous (Φ ∘ γ) ∧ Function.Injective (Φ ∘ γ) ∧
      Φ '' S ∩ range (Φ ∘ γ) = {Φ p} ∧
      ∀ x ∉ range (Φ ∘ γ), N (connectedComponentIn (range (Φ ∘ γ))ᶜ x)) ↔
      Continuous γ ∧ Function.Injective γ ∧ S ∩ range γ = {p} ∧
      ∀ x ∉ range γ, N (Φ '' connectedComponentIn (range γ)ᶜ x) := fun γ => by
    rw [Φ.comp_continuous_iff, Φ.injective.of_comp_iff, range_comp, ← image_inter Φ.injective,
      ← image_singleton, Φ.injective.image_injective.eq_iff, Φ.surjective.forall]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => ?_
    rw [Φ.injective.mem_set_image]
    refine forall_congr' fun hx => ?_
    rw [← image_compl_eq Φ.bijective, Φ.image_connectedComponentIn hx]
  constructor
  · rintro ⟨γ, h⟩
    refine ⟨Φ.symm ∘ γ, (key _).1 ?_⟩
    rwa [← Function.comp_assoc, Φ.self_comp_symm, Function.id_comp]
  · rintro ⟨γ, h⟩
    exact ⟨Φ ∘ γ, (key γ).2 h⟩

/-- **Nugatory crossings and closed curves.**  A crossing of a plane diagram is nugatory exactly
when a simple closed curve in the plane meets the diagram at this crossing only and crosses it
there: each component of the complement of the curve contains two of the four half-strands that
leave the crossing. -/
theorem isNugatory_iff_exists_curve (h : Q.IsMarking s D comp par) (c : Q.Crossing) :
    Q.IsNugatory c ↔ ∃ γ : Circle → EuclideanSpace ℝ (Fin 2), Continuous γ ∧ Function.Injective γ ∧
      (⋃ i, range (D i)) ∩ range γ = {D (comp (c, 0)) (par (c, 0))} ∧ ∀ x ∉ range γ,
        {i : ZMod 4 | ∀ᶠ t in 𝓝[>] 0,
          D (comp (c, i)) (par (c, i) + if s.out (c, i) then t else -t) ∈
            connectedComponentIn (range γ)ᶜ x}.ncard = 2 := by
  obtain ⟨A, Φ, hsupp, hp, hΦ⟩ := exists_drawing h
  have key := exists_curve_iff Φ (S := ⋃ i, range (D i)) (p := D (comp (c, 0)) (par (c, 0)))
    (N := fun C => {i : ZMod 4 | ∀ᶠ t in 𝓝[>] 0,
      Φ (D (comp (c, i)) (par (c, i) + if s.out (c, i) then t else -t)) ∈ C}.ncard = 2)
  simp only [Φ.injective.mem_set_image] at key
  refine Iff.trans ?_ key
  rw [hsupp, hp]
  simp only [hΦ]
  constructor
  · rintro ⟨i, j, hij, h⟩
    exact exists_curve A hij h
  · rintro ⟨γ, hγ, hinj, hmeet, h⟩
    by_contra hc
    obtain ⟨x, hx, h1⟩ := exists_forall_eventually_mem A
      (fun i j h => by_contra fun hij => hc ⟨i, j, hij, h⟩) hγ hinj hmeet
    have h2 : (univ : Set (ZMod 4)).ncard = 2 := by
      rw [← h x hx]
      exact congrArg ncard (eq_univ_of_forall h1).symm
    rw [ncard_univ, Nat.card_zmod] at h2
    exact absurd h2 (by decide)

/-- **Nugatory crossings of a connected diagram and closed curves.**  A crossing of a connected
plane diagram is nugatory exactly when a simple closed curve in the plane meets the diagram at this
crossing only and has points of the diagram on each side. -/
theorem isNugatory_iff_exists_curve_of_isPreconnected (h : Q.IsMarking s D comp par)
    (hD : IsPreconnected (⋃ i, range (D i))) (c : Q.Crossing) :
    Q.IsNugatory c ↔ ∃ γ : Circle → EuclideanSpace ℝ (Fin 2), Continuous γ ∧ Function.Injective γ ∧
      (⋃ i, range (D i)) ∩ range γ = {D (comp (c, 0)) (par (c, 0))} ∧
      ∀ x ∉ range γ, ((⋃ i, range (D i)) ∩ connectedComponentIn (range γ)ᶜ x).Nonempty := by
  constructor
  · intro hc
    obtain ⟨γ, hγ, hinj, hmeet, h1⟩ := (isNugatory_iff_exists_curve h c).1 hc
    refine ⟨γ, hγ, hinj, hmeet, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := (ncard_pos (toFinite _)).1 (two_pos.trans_eq (h1 x hx).symm)
    obtain ⟨t, ht⟩ := Eventually.exists (mem_ofPred_eq ▸ hi)
    exact ⟨_, mem_iUnion.2 ⟨_, mem_range_self _⟩, ht⟩
  · intro hc
    obtain ⟨A, Φ, hsupp, hp, -⟩ := exists_drawing h
    have key := exists_curve_iff Φ (S := ⋃ i, range (D i)) (p := D (comp (c, 0)) (par (c, 0)))
      (N := fun C => (A.support ∩ C).Nonempty)
    simp only [← hsupp, ← image_inter Φ.injective, image_nonempty] at key
    obtain ⟨γ, hγ, hinj, hmeet, h1⟩ := key.2 hc
    rw [hsupp, hp] at hmeet
    rw [hsupp] at h1
    exact exists_sameCycle_of_curve (hsupp ▸ hD.image Φ Φ.continuous.continuousOn) hγ hinj hmeet h1

end Checks.NugatoryCurve
