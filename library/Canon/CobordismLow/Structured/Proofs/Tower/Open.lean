import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Regularity and colourings near one parameter

The points at which the members of a family submerse onto the last times form an open part of
it.  So a compact part of a family which is regular over one parameter is so over the nearby
ones.  In the same way a locally constant colouring of a compact set over one parameter, each
colour inside an open set, extends to locally constant colourings over the nearby ones.

## Main results

* `CobordismLow.Tower.eventually_surjectsOntoTimesFrom`.
* `CobordismLow.Tower.eventually_forall_fibre`, `exists_colouring_nhds`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.Tower

variable {n : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- Near a point at which the tangent space surjects onto the times from a direction on it does
so at all points of the family. -/
theorem eventually_surjectsOntoTimesFrom {I : IntervalGrid k a.len} {M : Set (Point n a.len)}
    (hM : IsBordismFamily I M) {i : Fin n} {p : Point n a.len} (hp : p ∈ M)
    (hs : SurjectsOntoTimesFrom (verticalTangent M p) i) :
    ∀ᶠ q in 𝓝 p, q ∈ M → SurjectsOntoTimesFrom (verticalTangent M q) i := by
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  obtain ⟨q₀, rfl⟩ := exists_inclPoint (hN p hp)
  let τ : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] ({j // i ≤ j} → ℝ) :=
    ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj j.1).comp (ContinuousLinearMap.snd ℝ _ _)
  have hτ : ∀ w, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ
      {v | (v, q₀.2) ∈ inclPoint N ⁻¹' M} q₀.1), τ v = w := by
    classical
    intro w
    obtain ⟨v, hv, hvw⟩ := hs fun j => if h : i ≤ j then w ⟨j, h⟩ else 0
    rw [verticalTangent_inclPoint hN] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    exact ⟨v', hv', funext fun j => (hvw j.1 j.2).trans (dif_pos j.2)⟩
  obtain ⟨T, π, O, W, sec, -, hπ, hπτ, hO, hW, hqW, hsec, hval, huniq⟩ :=
    hfam.exists_graph_preserving_map (p := q₀) hp τ hτ
  let pr : Point n a.len → ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex a.len :=
    fun y => (projLinear n N y.1, y.2)
  have hpr : Continuous pr :=
    ((projLinear n N).continuous.comp continuous_fst).prodMk continuous_snd
  have hpq : pr (inclPoint N q₀) = q₀ := by
    change (projLinear n N (inclPoint N q₀).1, (inclPoint N q₀).2) = q₀
    rw [inclPoint_eq, projLinear_inclLinear]
  filter_upwards [(hW.preimage hpr).mem_nhds (show pr (inclPoint N q₀) ∈ W by rwa [hpq])]
    with q hqW' hq
  have hincl : inclPoint N (pr q) = q := inclPoint_projLinear (hN q hq)
  have hqT : pr q ∈ inclPoint N ⁻¹' M := by rwa [mem_preimage, hincl]
  obtain ⟨hqO, -⟩ := huniq _ hqW' hqT
  rw [← hincl, verticalTangent_inclPoint hN,
    span_tangentConeAt_of_graph π hπ hO hW hsec hval huniq hqW' hqT]
  have hd := hsec.hasFDerivAt hqO
  -- the section keeps the times from the direction on
  have hkey : τ.comp (fibreDeriv sec (π (pr q).1, (pr q).2)) = τ.comp T.subtypeL := by
    have h₂ : HasFDerivAt (fun t : T => τ (sec (t, (pr q).2))) (τ.comp T.subtypeL)
        (π (pr q).1) := by
      refine (τ.comp T.subtypeL).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [(Continuous.prodMk_left _).continuousAt.eventually_mem (hO.mem_nhds hqO)]
        with t ht
      rw [← hπτ, (hval _ ht).2]
      rfl
    exact (τ.hasFDerivAt.comp _ hd).unique h₂
  intro w
  obtain ⟨v, -, hv⟩ := hτ fun j => w j.1
  refine ⟨inclLinear n N (fibreDeriv sec (π (pr q).1, (pr q).2) (π v)),
    Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _), fun j hj => ?_⟩
  have h := DFunLike.congr_fun hkey (π v)
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hπτ, hv] at h
  exact congrFun h ⟨j, hj⟩

variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]

/-- A property open along a compact set which holds over one parameter holds over nearby ones. -/
theorem eventually_forall_fibre [T2Space P] {f : X → P} (hf : Continuous f) {Z : Set X}
    (hZ : IsCompact Z) {Q : X → Prop} {x : P} (h : ∀ z ∈ Z, f z = x → ∀ᶠ y in 𝓝 z, y ∈ Z → Q y) :
    ∀ᶠ p in 𝓝 x, ∀ z ∈ Z, f z = p → Q z := by
  let G : Set X := interior {y | y ∈ Z → Q y}
  have hbad : x ∉ f '' (Z ∩ Gᶜ) := by
    rintro ⟨z, ⟨hz, hzG⟩, hzx⟩
    exact hzG (mem_interior_iff_mem_nhds.2 (h z hz hzx))
  filter_upwards [((hZ.inter_right isOpen_interior.isClosed_compl).image hf).isClosed.isOpen_compl
    |>.eventually_mem hbad] with p hp z hz hzp
  by_contra hQ
  exact hp ⟨z, ⟨hz, fun hG => hQ (interior_subset (s := {y | y ∈ Z → Q y}) hG hz)⟩, hzp⟩

/-- A locally constant colouring over one parameter of a compact set, each colour inside an open
set, extends to one over the nearby parameters. -/
theorem exists_colouring_nhds [T2Space X] [T2Space P] {ι : Type*} [Finite ι] {f : X → P}
    (hf : Continuous f) {Z : Set X} (hZ : IsCompact Z) {V : ι → Set X} (hV : ∀ i, IsOpen (V i))
    {x : P} {c : ↥(Z ∩ f ⁻¹' {x}) → ι} (hc : IsLocallyConstant c) (hcV : ∀ z, z.1 ∈ V (c z)) :
    ∃ O ∈ 𝓝 x, ∃ d : ↥(Z ∩ f ⁻¹' O) → ι, IsLocallyConstant d ∧ ∀ z, z.1 ∈ V (d z) := by
  let Y : ι → Set X := fun i => Subtype.val '' (c ⁻¹' {i})
  have : CompactSpace ↥(Z ∩ f ⁻¹' {x}) :=
    isCompact_iff_compactSpace.1 (hZ.inter_right (isClosed_singleton.preimage hf))
  have hY : ∀ i, IsCompact (Y i) := fun i =>
    (hc.isClosed_fiber i).isCompact.image continuous_subtype_val
  have hsep : ∀ i j, i ≠ j → SeparatedNhds (Y i) (Y j) := fun i j hij =>
    SeparatedNhds.of_isCompact_isCompact (hY i) (hY j) <| disjoint_left.2 fun _ hi hj => by
      obtain ⟨z, hz, rfl⟩ := hi
      obtain ⟨z', hz', he⟩ := hj
      obtain rfl := Subtype.ext he
      exact hij ((show c z' = i from hz).symm.trans hz')
  choose A B hA hB hAY hBY hAB using hsep
  let W : ι → Set X := fun i => V i ∩ ⋂ j, ⋂ h : i ≠ j, A i j h ∩ B j i h.symm
  have hW : ∀ i, IsOpen (W i) := fun i => (hV i).inter (isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun h => (hA i j h).inter (hB j i h.symm))
  have hcov : ∀ᶠ p in 𝓝 x, ∀ z ∈ Z, f z = p → ∃ i, z ∈ W i := by
    refine eventually_forall_fibre hf hZ fun z hz hzx => ?_
    let z' : ↥(Z ∩ f ⁻¹' {x}) := ⟨z, hz, hzx⟩
    refine ((hW (c z')).eventually_mem ?_).mono fun y hy _ => ⟨_, hy⟩
    exact ⟨hcV z', mem_iInter₂.2 fun j hj =>
      ⟨hAY _ _ _ ⟨z', rfl, rfl⟩, hBY _ _ _ ⟨z', rfl, rfl⟩⟩⟩
  let O : Set P := {p | ∀ z ∈ Z, f z = p → ∃ i, z ∈ W i}
  have hd : ∀ z : ↥(Z ∩ f ⁻¹' O), ∃ i, z.1 ∈ W i := fun z => z.2.2 z.1 z.2.1 rfl
  choose d hd using hd
  refine ⟨O, hcov, d, (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_, fun z => (hd z).1⟩
  filter_upwards [((hW (d z)).preimage continuous_subtype_val).eventually_mem (hd z)] with y hy
  by_contra hne
  exact disjoint_left.1 (hAB _ _ (Ne.symm hne)) (mem_iInter₂.1 hy.2 _ (Ne.symm hne)).1
    (mem_iInter₂.1 (hd y).2 (d z) hne).2

end CobordismLow.Tower
