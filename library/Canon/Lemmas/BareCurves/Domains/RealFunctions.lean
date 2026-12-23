/-
Real functions on surfaces with changed coordinates.
-/
import Canon.Lemmas.BareCurves.Domains.Functions
import Canon.Lemmas.BareCurves.RealCover
import Mathlib.GroupTheory.CosetCover

/-!
# Real functions under changes of coordinates

On a compact Riemann surface with a real structure there is a real function, unramified at the
points of a given finite set, that is the limit of real functions for the changed complex
structures, when the change becomes small.

## Main results

* `BareCurves.exists_combination`: real combinations outside finitely many subspaces.
* `BareCurves.IsRealStructure.exists_generic_function`
-/

open Filter RiemannSurface Set StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace BareCurves

open CoordinateChange (small)

/-- Vectors `F` and `G` have a combination with conjugate coefficients outside finitely many
subspaces without `F`. -/
theorem exists_combination {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Finite ι] {F G : E}
    {V : ι → Submodule ℂ E} (h : ∀ i, F ∉ V i) : ∃ a : ℂ, ∀ i, a • F + conj a • G ∉ V i := by
  let L : ℂ →ₗ[ℝ] E :=
    { toFun := fun a => a • F + conj a • G
      map_add' := fun a b => by rw [map_add, add_smul, add_smul]; abel
      map_smul' := fun r a => by simp [mul_smul] }
  by_contra! hL
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun i => ((V i).restrictScalars ℝ).comap L) (eq_univ_of_forall fun a =>
      mem_iUnion.2 (hL a))
  have h1 (a : ℂ) : a • F + conj a • G ∈ V i := by
    have h2 : a ∈ ((V i).restrictScalars ℝ).comap L := hi ▸ Submodule.mem_top
    exact h2
  refine h i ?_
  have h2 := (V i).smul_mem (1 / 2 : ℂ) ((V i).sub_mem (h1 1)
    ((V i).smul_mem Complex.I (h1 Complex.I)))
  convert h2 using 1
  simp only [map_one, one_smul, Complex.conj_I, smul_add, smul_smul, neg_smul, smul_neg,
    Complex.I_mul_I]
  module

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The functions without a pole at a point. -/
def holomorphicAt (x : X) : Submodule ℂ (X → ℂ) where
  carrier := {f | RiemannSurface.MeromorphicAt f x ∧ 0 ≤ order f x}
  add_mem' hf hg := by
    have h := le_order_add hf.1 hg.1 hf.2 hg.2 1 1
    simp only [one_mul] at h
    exact h
  zero_mem' := ⟨MeromorphicAt.const (0 : ℂ) _, analyticAt_const.meromorphicOrderAt_nonneg⟩
  smul_mem' a f hf := by
    have h := le_order_add hf.1 hf.1 hf.2 hf.2 a 0
    simp only [zero_mul, add_zero] at h
    exact h

/-- The functions that are critical at a point. -/
def criticalAt (x : X) : Submodule ℂ (X → ℂ) where
  carrier := {f | HasDerivAt (f ∘ (chartAt ℂ x).symm) 0 (chartAt ℂ x x)}
  add_mem' hf hg := (HasDerivAt.add hf hg).congr_deriv (add_zero 0)
  zero_mem' := hasDerivAt_const _ (0 : ℂ)
  smul_mem' a _ hf := (HasDerivAt.const_smul a hf).congr_deriv (smul_zero a)

variable [CompactSpace X]

/-- **Real functions persist.**  There is a real function, unramified off a finite set without the
points of a given one, that is the limit of real functions for the changed complex structures. -/
theorem IsRealStructure.exists_generic_function {τ : X → X} (hτ : IsRealStructure τ)
    (A : Finset X) :
    ∃ (Q : Finset X) (F : X → ℂ) (G : ∀ c : CoordinateChange X, c.Surface → ℂ),
      Disjoint Q A ∧ (∀ x, τ x ∈ Q ↔ x ∈ Q) ∧ (∀ x, F (τ x) = conj (F x)) ∧
      (∀ c x, G c (c.toSurface (τ x)) = conj (G c (c.toSurface x))) ∧
      (∀ x ∉ Q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x ∧
        order (fun y => F y - F x) x = ((1 : ℤ) : WithTop ℤ)) ∧
      (∀ c : CoordinateChange X, c.IsReal τ →
        ∀ x ∉ Q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G c) (c.toSurface x)) ∧
      ∀ K, IsCompact K → Disjoint K (Q : Set X) →
        TendstoUniformlyOn (fun c x => G c (c.toSurface x)) F (small X) K := by
  classical
  obtain ⟨R, -, hR⟩ := exists_finset_ncard_component (∅ : Finset X) 1
  set B := A ∪ A.image τ ∪ R
  obtain ⟨P, Q, F, G, hPQ, hQB, hPτ, hQτ, hF, hFP, hFB, hG, hGF⟩ :=
    BareCurves.exists_generic_function hτ.involutive B
  have hPo : IsOpen (P : Set X)ᶜ := P.finite_toSet.isClosed.isOpen_compl
  have hBP {x : X} (hx : x ∈ B) : x ∉ P := fun h => Finset.disjoint_left.1 hQB (hPQ h) hx
  have han {f : X → ℂ} (hf : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) {x : X} (hx : x ∉ P) :
      AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    analyticAt_chart (mem_chart_source ℂ x) (eventually_of_mem (hPo.mem_nhds hx) hf)
  -- a real combination with the same poles, unramified at the given points
  obtain ⟨a, ha⟩ := exists_combination (F := F) (G := fun x => conj (F (τ x)))
    (V := Sum.elim (fun p : P => holomorphicAt (p : X)) fun x : B => criticalAt (x : X)) (by
      rintro (p | x) h
      · have h1 := (show _ ∧ _ from h).2
        rw [hFP p p.2] at h1
        exact absurd h1 (by exact_mod_cast (by norm_num : ¬ (0 : ℤ) ≤ -1))
      · exact deriv_comp_symm_ne_zero (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℂ _)
          (han hF (hBP x.2)) (hFB x x.2) (HasDerivAt.deriv h))
  set f : X → ℂ := a • F + conj a • fun x => conj (F (τ x))
  have hf (x : X) (hx : x ∉ P) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x :=
    ((hF x hx).const_smul a).add
      ((hτ.mdifferentiableAt_comp (hF _ ((hPτ x).not.2 hx))).const_smul (conj a))
  have hFm := meromorphicOn_of_finset hF fun p hp => by
    rw [hFP p hp]
    exact_mod_cast (by norm_num : (-1 : ℤ) < 0)
  have hneg (p : X) (hp : p ∈ P) : order f p < 0 := by
    have h1 := (le_order_add (hFm p trivial) (hτ.order_comp (hFm (τ p) trivial)).1
      (min_le_left _ _) (min_le_right _ _) a (conj a)).1
    exact not_le.1 fun h => ha (Sum.inl ⟨p, hp⟩) ⟨h1, h⟩
  have hder {x : X} (hx : x ∈ B) : deriv (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := fun h =>
    ha (Sum.inr ⟨x, hx⟩) ((han hf (hBP hx)).differentiableAt.hasDerivAt.congr_deriv h)
  have hne (x : X) : order (fun y => f y - f x) x ≠ ⊤ := fun h => by
    have h1 := isClopen_setOf_order_eq_top (u := fun y => f y - f x) (meromorphicOn_of_finset
      (fun y hy => (hf y hy).sub mdifferentiableAt_const) fun p hp =>
        (meromorphicOrderAt_add_eq_left_of_lt (f₂ := fun _ => -f x) (MeromorphicAt.const _ _)
          ((hneg p hp).trans_le analyticAt_const.meromorphicOrderAt_nonneg)).trans_lt (hneg p hp))
    obtain ⟨r, hr, hrx⟩ := nonempty_of_ncard_ne_zero (Nat.one_le_iff_ne_zero.1 (hR x))
    have h2 : order (fun y => f y - f x) r = ⊤ := h1.connectedComponent_subset h hrx
    have hrB : r ∈ B := Finset.mem_union_right _ hr
    have h3 : ∀ᶠ w in 𝓝 (chartAt ℂ r r), (f ∘ (chartAt ℂ r).symm) w - f x = 0 :=
      ((han hf (hBP hrB)).sub analyticAt_const).frequently_zero_iff_eventually_zero.1
        (meromorphicOrderAt_eq_top_iff.1 h2).frequently
    refine hder hrB ?_
    rw [EventuallyEq.deriv_eq (h3.mono fun w hw => sub_eq_zero.1 hw), deriv_const]
  set C := (finite_setOf_order_sub_ne_one hf hneg hne).toFinset
  have hC {x : X} (hx : x ∈ B) : x ∉ C := fun h => (Finite.mem_toFinset _).1 h
    (order_sub_eq_one (mem_chart_source ℂ x) (han hf (hBP hx)) (hder hx))
  have hmem (x : X) : x ∈ C.image τ ↔ τ x ∈ C := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ (hτ.involutive y).symm ▸ hy, fun h => ⟨τ x, h, hτ.involutive x⟩⟩
  refine ⟨Q ∪ (C ∪ C.image τ), f, fun c y => a * G c y + conj a * conj (G c (c.toSurface (τ
    (c.toSurface.symm y)))), ?_, fun x => ?_, fun x => ?_, fun c x => ?_, fun x hx => ?_,
    fun c hc x hx => ?_, fun K hK hKQ => ?_⟩
  · refine Finset.disjoint_right.2 fun x hx h => ?_
    have hxB : x ∈ B := Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.disjoint_left.1 hQB h hxB
    · rcases Finset.mem_union.1 h with h | h
      · exact hC hxB h
      · exact hC (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem τ hx))) ((hmem x).1 h)
  · simp only [Finset.mem_union, hQτ, hmem, hτ.involutive x, or_comm (a := τ x ∈ C)]
  · simp [f, hτ.involutive x, add_comm]
  · simp [hτ.involutive x, add_comm]
  · simp only [Finset.mem_union, not_or] at hx
    refine ⟨hf x fun h => hx.1 (hPQ h), ?_⟩
    by_contra h
    exact hx.2.1 ((Finite.mem_toFinset _).2 h)
  · have hxP : x ∉ P := fun h => hx (Finset.mem_union_left _ (hPQ h))
    exact ((hG c x hxP).const_smul a).add ((hc.mdifferentiableAt_comp
      (hG c (τ x) ((hPτ x).not.2 hxP))).const_smul (conj a))
  · have hKQ' : Disjoint K (Q : Set X) := hKQ.mono_right (Finset.coe_subset.2
      Finset.subset_union_left)
    have h1 := (uniformContinuous_const_smul a).comp_tendstoUniformlyOn (hGF K hK hKQ')
    have h2 := (uniformContinuous_const_smul (conj a)).comp_tendstoUniformlyOn
      (Complex.isometry_conj.uniformContinuous.comp_tendstoUniformlyOn
        (((hGF (τ '' K) (hK.image hτ.continuous) (Set.disjoint_left.2 ?_)).comp τ).mono
          (subset_preimage_image τ K)))
    · exact h1.add h2
    · rintro _ ⟨x, hx, rfl⟩ h
      exact Set.disjoint_left.1 hKQ' hx ((hQτ x).1 h)

end BareCurves

end
