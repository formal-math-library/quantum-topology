import Canon.Lemmas.ClassicalLanglands.Connection.Seesaw
import Canon.Lemmas.ClassicalLanglands.Mukai.Translates.LogDerivative

/-!
# Pullback of logarithmic derivatives, and the derivative given by a primitive

Logarithmic derivatives of transition functions pull back along a morphism carrying one vector
field to the other. A generator on an open gives a primitive there, and a primitive on the whole
space gives a derivative of the module.

## Main results

* `ClassicalLanglands.IsLogDerivative.pullback`,
  `ClassicalLanglands.IsLogDerivative.exists_isPrimitive_of_isGenerator`,
  `ClassicalLanglands.IsLogDerivative.exists_isPrimitive_comp`,
  `ClassicalLanglands.IsLogDerivative.exists_derivative`.
-/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry Scheme.Modules

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {X X' : Over (Spec (CommRingCat.of k))} {M : X.left.Modules}
  {Q : vectorFields X ⊤} {ι : Type w} {W : ι → X.left.Opens} {e : ∀ i, Γ(M, W i)}
  {c : ∀ i j, Γ(X.left, W i ⊓ W j)}

/-- Logarithmic derivatives pull back along a morphism compatible with the vector fields. -/
theorem IsLogDerivative.pullback (hc : IsLogDerivative Q e c) (hM : M.IsInvertible)
    (he : ∀ i, IsGenerator M (e i)) {Q' : vectorFields X' ⊤} (g : X' ⟶ X)
    (hQ : ∀ (V : X.left.Opens) (r : Γ(X.left, V)),
      globalDerivation Q' (g.left ⁻¹ᵁ V) (g.left.app V r) = g.left.app V (globalDerivation Q V r)) :
    IsLogDerivative (W := fun i => g.left ⁻¹ᵁ W i) Q'
      (fun i => pullbackSectionHom g.left M (le_refl (g.left ⁻¹ᵁ W i)) (e i))
      fun i j => pullSection g le_rfl (c i j) := by
  intro i j V hi hj r hr
  have := hM.isQuasicoherent
  obtain ⟨r₀, hr₀⟩ := (he i _ (inf_le_left : W i ⊓ W j ≤ W i)).2 (M.res inf_le_right (e j))
  dsimp only at hr₀
  have hV : V ≤ g.left ⁻¹ᵁ (W i ⊓ W j) := le_inf hi hj
  have hrr : r = pullSection g hV r₀ := by
    refine ((he i).pullbackSection g.left hM.isQuasicoherent V hi).1 ?_
    dsimp only
    rw [← hr, res_pullbackSection, res_pullbackSection,
      ← pullbackSection_res M hV inf_le_right (e j), ← hr₀, pullbackSection_smul,
      pullbackSection_res]
  have h0 := hc i j (W i ⊓ W j) inf_le_left inf_le_right r₀ hr₀.symm
  have hres : restrictSections X' hV (pullSection g le_rfl r₀) = pullSection g hV r₀ :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_map g.left
      (le_refl (g.left ⁻¹ᵁ (W i ⊓ W j))) (homOfLE hV).op) r₀
  have key : ∀ s : Γ(X.left, W i ⊓ W j), pullSection g hV (globalDerivation Q _ s) =
      globalDerivation Q' V (pullSection g hV s) := fun s => by
    have happ : ∀ s : Γ(X.left, W i ⊓ W j),
        pullSection g hV s = restrictSections X' hV (g.left.app _ s) := fun s => rfl
    rw [happ, happ, ← hQ]
    exact (isSheafDerivation_globalDerivation Q').res hV _
  rw [hrr, ← key, ← h0, map_mul]
  refine congrArg (· * _) ?_
  refine (restrictSections_pullSection g _ _ hV le_rfl _).trans (congrArg _ ?_)
  rfl

/-- A generator on an open gives a primitive there. -/
theorem IsLogDerivative.exists_isPrimitive_of_isGenerator (hc : IsLogDerivative Q e c)
    (he : ∀ i, IsGenerator M (e i)) {O : X.left.Opens} {z : Γ(M, O)} (hz : IsGenerator M z) :
    ∃ b, IsPrimitive c O b := by
  let W' : Option ι → X.left.Opens := fun o => o.elim O W
  let e' : ∀ o, Γ(M, W' o) := fun o => match o with | none => z | some i => e i
  have he' : ∀ o, IsGenerator M (e' o) := fun o => match o with | none => hz | some i => he i
  obtain ⟨c', hc'⟩ := exists_isLogDerivative Q he'
  refine ⟨fun i => c' none (some i), fun i j V hO hi hj => ?_⟩
  obtain ⟨r, hr⟩ := (he i V hi).2 (M.res hj (e j))
  obtain ⟨ri, hri⟩ := (hz V hO).2 (M.res hi (e i))
  obtain ⟨s, hs⟩ := (he i V hi).2 (M.res hO z)
  obtain ⟨s', hs'⟩ := (he j V hj).2 (M.res hi (e i))
  dsimp only at hr hri hs hs'
  have hinv : ri * s = 1 := (he i V hi).1 <| by
    change (ri * s) • _ = (1 : Γ(X.left, V)) • _
    rw [one_smul, mul_smul, hs, hri]
  have hinv' : s' * r = 1 := (he i V hi).1 <| by
    change (s' * r) • _ = (1 : Γ(X.left, V)) • _
    rw [one_smul, mul_smul, hr, hs']
  have h1 := hc i j V hi hj r hr.symm
  have h2 := hc' none (some i) V hO hi ri hri.symm
  have h3 := hc' none (some j) V hO hj (r * ri) (by
    change M.res hj (e j) = (r * ri) • M.res hO z
    rw [mul_smul, hri, hr])
  rw [(isSheafDerivation_globalDerivation Q).leibniz] at h3
  refine (IsUnit.of_mul_eq_one (s * s') (show r * ri * (s * s') = 1 by
    linear_combination (r * s') * hinv + hinv')).mul_left_injective ?_
  change (_ - _) * (r * ri) = _ * (r * ri)
  linear_combination h3 - r * h2 - ri * h1

/-- If the pullback along `g` is trivial, there is a primitive along any morphism through `g`. -/
theorem IsLogDerivative.exists_isPrimitive_comp (hc : IsLogDerivative Q e c) (hM : M.IsInvertible)
    (he : ∀ i, IsGenerator M (e i)) {Q' : vectorFields X' ⊤} (g : X' ⟶ X)
    (hQ : ∀ (V : X.left.Opens) (r : Γ(X.left, V)),
      globalDerivation Q' (g.left ⁻¹ᵁ V) (g.left.app V r) = g.left.app V (globalDerivation Q V r))
    (θ : (Scheme.Modules.pullback g.left).obj M ≅ SheafOfModules.unit X'.left.ringCatSheaf)
    {X'' : Over (Spec (CommRingCat.of k))} (h : X'' ⟶ X') {s : X'' ⟶ X} (hs : h ≫ g = s) :
    ∃ b, IsPrimitive (W := fun i => s.left ⁻¹ᵁ W i) (fun i j => pullSection s le_rfl (c i j))
      ⊤ b := by
  subst hs
  obtain ⟨b₀, hb₀⟩ := (hc.pullback hM he g hQ).exists_isPrimitive_of_isGenerator
    (fun i => (he i).pullbackSection _ hM.isQuasicoherent) (isGenerator_of_iso_unit θ)
  refine ⟨fun i => pullSection h (show ⊤ ⊓ (h ≫ g).left ⁻¹ᵁ W i ≤
    h.left ⁻¹ᵁ (⊤ ⊓ g.left ⁻¹ᵁ W i) from le_of_eq rfl) (b₀ i), fun i j O hO hi hj => ?_⟩
  have hV : O ≤ h.left ⁻¹ᵁ (g.left ⁻¹ᵁ W i ⊓ g.left ⁻¹ᵁ W j) := le_inf hi hj
  rw [restrictSections_pullSection h _ _ (V' := O) (U' := g.left ⁻¹ᵁ W i ⊓ g.left ⁻¹ᵁ W j) hV
    (le_inf le_top inf_le_right)]
  rw [restrictSections_pullSection h _ _ (V' := O) (U' := g.left ⁻¹ᵁ W i ⊓ g.left ⁻¹ᵁ W j) hV
    (le_inf le_top inf_le_left), ← map_sub]
  rw [hb₀ i j _ le_top inf_le_left inf_le_right]
  refine (congrArg (pullSection h hV) (restrictSections_pullSection g _ _
    (show g.left ⁻¹ᵁ W i ⊓ g.left ⁻¹ᵁ W j ≤ g.left ⁻¹ᵁ (W i ⊓ W j) from le_rfl) le_rfl _)).trans ?_
  refine (pullSection_pullSection h g _ _ _).trans ?_
  exact (restrictSections_pullSection (h ≫ g) _ _ _ le_rfl _).symm

/-- A primitive on the whole space gives a derivative along the vector field. -/
theorem IsLogDerivative.exists_derivative [Small.{u} ι] (hc : IsLogDerivative Q e c)
    (he : ∀ i, IsGenerator M (e i)) (hW : ⊤ ≤ ⨆ i, W i) {b : ∀ i, Γ(X.left, ⊤ ⊓ W i)}
    (hb : IsPrimitive c ⊤ b) : ∃ a, IsDerivativeAlong (globalDerivation Q) M a := by
  obtain ⟨a, ha, -⟩ := exists_isDerivativeAlong (isSheafDerivation_globalDerivation Q)
    (fun i => ⊤ ⊓ W i) (fun x => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hW (Opens.mem_top x))
      exact ⟨i, trivial, hi⟩)
    (fun i => M.res inf_le_right (e i)) (fun i => (he i).res inf_le_right) b
    fun i j V hi hj r hr => by
      rw [res_res, res_res] at hr
      exact hc.rule hb i j V hi hj r hr
  exact ⟨a, ha⟩

end ClassicalLanglands

end
