/-
Reversing the paths of almost complex structures is a symmetry of the spaces of paths.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Reversed paths in the `C^∞` topology

The reversal `J_s ↦ J_{1 - s}` is a continuous involution of the space of paths, and it carries
the space of nearly symmetric paths, for the same open set and metric, to itself.  So it carries
properties of generic paths to properties of generic paths.

## Main results

* `FloerAnalysis.Duality.continuous_reversePath`: reversal is continuous.
* `FloerAnalysis.Duality.holdsForGenericPath_reverse`: generic properties are carried along.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff Topology Pointwise

namespace FloerAnalysis.Duality

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Iterated derivatives within a set commute with a translation of the variable. -/
theorem iteratedFDerivWithin_comp_add (f : E → F) (s : Set E) (a : E) (k : ℕ) :
    iteratedFDerivWithin ℝ k (fun x => f (x + a)) s =
      fun x => iteratedFDerivWithin ℝ k f (a +ᵥ s) (x + a) := by
  induction k with
  | zero =>
    funext x
    ext v
    simp
  | succ k ih =>
    funext x
    ext v
    rw [iteratedFDerivWithin_succ_apply_left, iteratedFDerivWithin_succ_apply_left, ih,
      fderivWithin_comp_add_right]

end Calculus

/-- Precomposing with a map preserving the family of sets and postcomposing with a uniformly
continuous map preserve continuity for uniform convergence on a family of sets. -/
theorem continuous_ofFun_comp {Y A W : Type*} [TopologicalSpace Y] [UniformSpace W]
    {𝔖 : Set (Set A)} {f : Y → A → W} (hf : Continuous fun y => UniformOnFun.ofFun 𝔖 (f y))
    {r : A → A} (hr : MapsTo (r '' ·) 𝔖 𝔖) {m : W → W} (hm : UniformContinuous m) :
    Continuous fun y => UniformOnFun.ofFun 𝔖 (m ∘ (f y ∘ r)) :=
  (UniformOnFun.postcomp_uniformContinuous hm).continuous.comp
    ((UniformOnFun.precomp_uniformContinuous hr).continuous.comp hf)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X]

/-- Reversal is continuous for the `C^∞` topology on paths. -/
theorem continuous_reversePath :
    @Continuous (EndomorphismPath I X) (EndomorphismPath I X) (smoothPathTopology I)
      (smoothPathTopology I) (reversePath I (X := X)) := by
  refine continuous_iInf_rng.2 fun x₀ => continuous_iInf_rng.2 fun k => continuous_induced_rng.2 ?_
  set T : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target with hT
  let g : (ℝ × E) ≃L[ℝ] ℝ × E :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ E)
  let a : ℝ × E := (1, 0)
  let r : ℝ × E → ℝ × E := fun p => (1 - p.1, p.2)
  let s : Set (ℝ × E) := Icc (-1 : ℝ) 0 ×ˢ (extChartAt I x₀).target
  have hs : UniqueDiffOn ℝ s :=
    (uniqueDiffOn_Icc (by norm_num)).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hgs : g ⁻¹' s = T := by
    ext ⟨t, y⟩
    simp only [s, hT, g, mem_preimage, mem_prod, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.neg_apply, ContinuousLinearEquiv.refl_apply, mem_Icc]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hy⟩
  have has : a +ᵥ s = T := by
    ext ⟨t, y⟩
    simp only [s, hT, a, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Prod.neg_mk, Prod.mk_add_mk,
      mem_prod, mem_Icc, neg_zero, zero_add]
    constructor <;> rintro ⟨⟨h₁, h₂⟩, hy⟩ <;> exact ⟨⟨by linarith, by linarith⟩, hy⟩
  have hga : ∀ p, g p + a = r p := fun p => by
    simp only [g, a, r, ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.neg_apply,
      ContinuousLinearEquiv.refl_apply, Prod.mk_add_mk, add_zero]
    rw [neg_add_eq_sub]
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E) :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ => (g : (ℝ × E) →L[ℝ] ℝ × E)
  set 𝔖 : Set (Set (ℝ × E)) := {K | IsCompact K ∧ K ⊆ T} with h𝔖
  have hmaps : MapsTo (r '' ·) 𝔖 𝔖 := by
    rintro K ⟨hK, hKT⟩
    refine ⟨hK.image (by fun_prop), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, hy⟩ := hKT hp
    exact ⟨⟨sub_nonneg.2 h₂, sub_le_self _ h₁⟩, hy⟩
  have hcont : Continuous fun J : EndomorphismPath I X => UniformOnFun.ofFun 𝔖
      (iteratedFDerivWithin ℝ k (pathInChart I J x₀) T) :=
    continuous_iff_le_induced.2 (iInf_le_of_le x₀ (iInf_le _ k))
  have hstep : Continuous fun J : EndomorphismPath I X => UniformOnFun.ofFun 𝔖
      (L ∘ (iteratedFDerivWithin ℝ k (pathInChart I J x₀) T ∘ r)) :=
    continuous_ofFun_comp (Y := EndomorphismPath I X)
      (W := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E) (E →L[ℝ] E))
      (f := fun J => iteratedFDerivWithin ℝ k (pathInChart I J x₀) T) hcont hmaps
      (uniformContinuous_addMonoidHom_of_continuous (f := L.toLinearMap.toAddMonoidHom)
        L.continuous)
  refine (UniformOnFun.continuous_rng_iff.2 fun K hK => ?_)
  refine ((UniformOnFun.continuous_rng_iff.1 hstep) K hK).congr fun J => ?_
  funext ⟨p, hp⟩
  have hpT : p ∈ T := hK.2 hp
  have hsplit : pathInChart I (reversePath I J) x₀ =
      (fun q => pathInChart I J x₀ (q + a)) ∘ g := by
    funext q
    simp only [Function.comp_apply, hga]
    rfl
  show L (iteratedFDerivWithin ℝ k (pathInChart I J x₀) T (r p)) =
    iteratedFDerivWithin ℝ k (pathInChart I (reversePath I J) x₀) T p
  rw [hsplit, ← hgs, g.iteratedFDerivWithin_comp_right _ hs (hgs ▸ hpT : p ∈ g ⁻¹' s) k,
    iteratedFDerivWithin_comp_add, has, hgs]
  simp only [hga]
  rfl

section Generic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- Nearly symmetric structures do not depend on the order of the two families. -/
theorem isNearlySymmetric_swap
    {J : ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} :
    IsNearlySymmetric b a B V g J ↔ IsNearlySymmetric a b B V g J := by
  have h : (⋃ k, b k ∪ a k) = ⋃ k, a k ∪ b k := iUnion_congr fun k => union_comm _ _
  unfold IsNearlySymmetric IsNearlySymmetric.model IsNearlySymmetric.Data
  rw [h, union_comm (torus.model SymmetricProductSpace.mk b)]

/-- The reversed path of a path in the space of nearly symmetric structures lies in the space
for the families in the other order. -/
theorem reversePath_mem {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g
      {F | IsNearlySymmetric a b B V g F}) :
    (reversePath 𝓘(ℝ, Fin d → ℂ) J :
        EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) ∈
      nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric b a B V g F} := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hJ
  exact ⟨⟨isAlmostComplexPath_reversePath _ h₁, fun s hs => h₂ _ (hmem s hs),
    fun s hs => h₃ _ (hmem s hs)⟩, fun s hs => isNearlySymmetric_swap.2 (h₄ _ (hmem s hs))⟩

/-- If a property holds for a generic path for `(b, a)`, then its pullback under reversal holds
for a generic path for `(a, b)`. -/
theorem holdsForGenericPath_reverse {h : ∃ J, IsNearlySymmetric a b B V g J}
    {h' : ∃ J, IsNearlySymmetric b a B V g J}
    {P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : HoldsForGenericPath h' P) :
    HoldsForGenericPath h fun J => P (reversePath 𝓘(ℝ, Fin d → ℂ) J) := by
  obtain ⟨G, hG, hd, hGP⟩ := hP
  let e : nearlySymmetricPaths SymmetricProductSpace.mk V g
        {F | IsNearlySymmetric a b B V g F} ≃ₜ
      nearlySymmetricPaths SymmetricProductSpace.mk V g {F | IsNearlySymmetric b a B V g F} :=
    { toFun := fun J => ⟨_, reversePath_mem J.2⟩
      invFun := fun J => ⟨_, reversePath_mem J.2⟩
      left_inv := fun J => Subtype.ext (reversePath_reversePath _ _)
      right_inv := fun J => Subtype.ext (reversePath_reversePath _ _)
      continuous_toFun := Continuous.subtype_mk
        (Continuous.comp (Y := EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
          (Z := EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
          (continuous_reversePath _) continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        (Continuous.comp (Y := EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
          (Z := EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
          (continuous_reversePath _) continuous_subtype_val) _ }
  exact ⟨e ⁻¹' G, hG.preimage e.continuous, hd.preimage e.isOpenMap, fun J hJ => hGP (e J) hJ⟩

end Generic

end FloerAnalysis.Duality
