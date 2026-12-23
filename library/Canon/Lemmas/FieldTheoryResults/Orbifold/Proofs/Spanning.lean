/-
An orbifold theory agrees with a theory whose spanning vectors it realises.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Comparison
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Comparison through spanning vectors

A non-degenerate theory and a state sum agree as soon as the state sum has vectors with the same
pairings, its spaces are no bigger, and bordisms and unions carry these vectors as they carry
those of the theory: the embeddings that the comparison criterion asks for are then forced.

## Main results

* `FieldTheoryResults.Orbifold.exists_injective_of_pairing`: the linear algebra.
* `FieldTheoryResults.Orbifold.IsStateSum.isMonoidallyIsomorphic_of_spanning`: the criterion.
-/

open scoped Manifold TensorProduct
open BordismB CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe v u u' w w'

namespace FieldTheoryResults.Orbifold

/-- Vectors `w` in a subspace `R` that have the pairings of spanning vectors `v` of a space `A`
with separated points are the images of the `v` under an injection of `A` onto `R`, if `R` is no
bigger than `A`. -/
theorem exists_injective_of_pairing {K : Type v} [Field K] {A P : Type v} [AddCommGroup A]
    [Module K A] [Module.Finite K A] [AddCommGroup P] [Module K P] {ι : Type w} {ι' : Type w'}
    (v : ι → A) (hv : Submodule.span K (Set.range v) = ⊤) (φ : ι' → A →ₗ[K] K)
    (hφ : ∀ a, (∀ l, φ l a = 0) → a = 0) (w : ι → P) (R : Submodule K P) [Module.Finite K R]
    (hw : ∀ i, w i ∈ R) (ψ : ι' → P →ₗ[K] K) (hψ : ∀ i l, ψ l (w i) = φ l (v i))
    (hR : Module.finrank K R ≤ Module.finrank K A) :
    ∃ j : A →ₗ[K] P, (∀ i, j (v i) = w i) ∧ Function.Injective j ∧ LinearMap.range j = R := by
  let Φ : P →ₗ[K] ι' → K := LinearMap.pi ψ
  let E : A →ₗ[K] ι' → K := LinearMap.pi φ
  have hE : Function.Injective E := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun a h =>
    hφ a fun l => congrFun h l)
  let W : Submodule K P := Submodule.span K (Set.range w)
  have hWR : W ≤ R := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hw i)
  have : Module.Finite K W := Submodule.finiteDimensional_of_le hWR
  have hsurj : Submodule.map Φ W = LinearMap.range E := by
    rw [LinearMap.range_eq_map, ← hv, Submodule.map_span, Submodule.map_span, ← Set.range_comp,
      ← Set.range_comp]
    exact congrArg (fun f => Submodule.span K (Set.range f))
      (funext fun i => funext fun l => hψ i l)
  have hle : Module.finrank K (LinearMap.range E) ≤ Module.finrank K W := by
    rw [← hsurj]; exact Submodule.finrank_map_le Φ W
  have hrA : Module.finrank K (LinearMap.range E) = Module.finrank K A :=
    LinearMap.finrank_range_of_inj hE
  have hWle : Module.finrank K W ≤ Module.finrank K R := Submodule.finrank_mono hWR
  have hWR' : W = R := Submodule.eq_of_le_of_finrank_eq hWR (by omega)
  let g : W →ₗ[K] LinearMap.range E :=
    LinearMap.codRestrict _ (Φ.comp W.subtype) fun x => hsurj ▸ Submodule.mem_map_of_mem x.2
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [← hsurj] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hgi : Function.Injective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).2 hg
  let e := LinearEquiv.ofBijective g ⟨hgi, hg⟩
  let j : A →ₗ[K] P := W.subtype.comp (e.symm.toLinearMap.comp E.rangeRestrict)
  refine ⟨j, fun i => ?_, ?_, ?_⟩
  · have : e ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ = E.rangeRestrict (v i) :=
      Subtype.ext (funext fun l => hψ i l)
    exact congrArg Subtype.val (e.symm_apply_eq.2 this.symm)
  · exact W.injective_subtype.comp (e.symm.injective.comp
      fun a b h => hE (congrArg Subtype.val h))
  · rw [← hWR']
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨a, rfl⟩
      exact (e.symm (E.rangeRestrict a)).2
    · obtain ⟨a, ha⟩ := (e ⟨x, hx⟩).2
      have h : E.rangeRestrict a = e ⟨x, hx⟩ := Subtype.ext ha
      exact ⟨a, congrArg Subtype.val (e.symm_apply_eq.2 h)⟩

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r} {V : StateValues D Z} {C' : Type u'} [Category.{v} C']
  [MonoidalCategory C'] [BraidedCategory C'] [RightRigidCategory C'] [Preadditive C']
  [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k} {Z' : RTTheory k θ' r'}

/-- **Comparison through spanning vectors.**  Let vectors `v` span the spaces of `Z'` and
functionals `φ` separate their points, and let the state sum have vectors `w` with the same
pairings in its spaces, which are no bigger.  If bordisms, unions and the unit carry the `w` as
they carry the `v`, every orbifold is monoidally isomorphic to `Z'`. -/
theorem IsStateSum.isMonoidallyIsomorphic_of_spanning (hV : IsStateSum D Z V)
    (ι : ExtendedSurface → Type w) (ι' : ExtendedSurface → Type w')
    (v : ∀ S, ι S → Z'.obj (DecoratedSurface.ofExtended S))
    (φ : ∀ S, ι' S → (Z'.obj (DecoratedSurface.ofExtended S) →ₗ[k] k))
    (hv : ∀ S, Submodule.span k (Set.range (v S)) = ⊤)
    (hφ : ∀ S a, (∀ l, φ S l a = 0) → a = 0)
    (hfin : ∀ S, Module.Finite k (Z'.obj (DecoratedSurface.ofExtended S)))
    (w : ∀ S τ, ι S → Z.obj (D.dualSurface S τ))
    (ψ : ∀ S τ, ι' S → (Z.obj (D.dualSurface S τ) →ₗ[k] k))
    (hpair : ∀ S τ i l, ψ S τ l (w S τ i) = φ S l (v S i))
    (hmem : ∀ S τ i, w S τ i ∈ LinearMap.range (V (trivialCylinder S) τ τ).hom)
    (hrangeFin : ∀ S τ, Module.Finite k (LinearMap.range (V (trivialCylinder S) τ τ).hom))
    (hdim : ∀ S τ, Module.finrank k (LinearMap.range (V (trivialCylinder S) τ τ).hom) ≤
      Module.finrank k (Z'.obj (DecoratedSurface.ofExtended S)))
    (hmap : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface) (i : ι S),
      ∃ i' : ι S', (Z'.map (plainBordism W)).hom (v S i) = v S' i' ∧
        (V W τ τ').hom (w S τ i) = w S' τ' i')
    (hsum : ∀ (S S' : ExtendedSurface) (τ : OrderedTriangulation S.surface)
      (τ' : OrderedTriangulation S'.surface) (τ'' : OrderedTriangulation (S.sum S').surface),
      (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
      ∀ (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'')
        (i : ι S) (i' : ι S'), ∃ i'' : ι (S.sum S'),
        ((Z'.μ _ _).hom ≫ eqToHom (congrArg Z'.obj (ofExtended_sum S S'))).hom
            (v S i ⊗ₜ[k] v S' i') = v (S.sum S') i'' ∧
          ((Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h)).hom (w S τ i ⊗ₜ[k] w S' τ' i') =
            w (S.sum S') τ'' i'')
    (hunit : ∀ (τ : OrderedTriangulation ExtendedSurface.empty.surface)
      (h : DecoratedSurface.empty = D.dualSurface ExtendedSurface.empty τ),
      ∃ i, Z'.unit.hom.hom (1 : k) = v ExtendedSurface.empty i ∧
        (Z.unit.hom ≫ eqToHom (congrArg Z.obj h)).hom (1 : k) = w ExtendedSurface.empty τ i)
    (O : OrbifoldRTTheory D Z) : O.IsMonoidallyIsomorphic Z' := by
  have key : ∀ S τ, ∃ j : Z'.obj (DecoratedSurface.ofExtended S) →ₗ[k] Z.obj (D.dualSurface S τ),
      (∀ i, j (v S i) = w S τ i) ∧ Function.Injective j ∧
        LinearMap.range j = LinearMap.range (V (trivialCylinder S) τ τ).hom := fun S τ =>
    have := hfin S
    have := hrangeFin S τ
    exists_injective_of_pairing (v S) (hv S) (φ S) (hφ S) (w S τ) _ (hmem S τ) (ψ S τ)
      (hpair S τ) (hdim S τ)
  choose j hj hinj hrange using key
  refine hV.isMonoidallyIsomorphic (fun S τ => ModuleCat.ofHom (j S τ)) hinj hrange ?_ ?_ ?_ O
  · intro S S' W τ τ'
    refine ModuleCat.hom_ext (LinearMap.ext_on_range (hv S) fun i => ?_)
    obtain ⟨i', h1, h2⟩ := hmap W τ τ' i
    change j S' τ' ((Z'.map (plainBordism W)).hom (v S i)) = (V W τ τ').hom (j S τ (v S i))
    rw [h1, hj, hj, h2]
  · intro S S' τ τ' τ'' hs h
    refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_on_range (hv S) fun i =>
      LinearMap.ext_on_range (hv S') fun i' => ?_))
    obtain ⟨i'', h1, h2⟩ := hsum S S' τ τ' τ'' hs h i i'
    change ((Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h)).hom (j S τ (v S i) ⊗ₜ[k] j S' τ' (v S' i'))
      = j (S.sum S') τ'' (((Z'.μ _ _).hom ≫ eqToHom (congrArg Z'.obj (ofExtended_sum S S'))).hom
        (v S i ⊗ₜ[k] v S' i'))
    rw [h1, hj, hj, hj, h2]
  · intro τ h
    obtain ⟨i, h1, h2⟩ := hunit τ h
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change j _ τ (Z'.unit.hom.hom (1 : k)) = (Z.unit.hom ≫ eqToHom (congrArg Z.obj h)).hom (1 : k)
    rw [h1, hj, h2]

end FieldTheoryResults.Orbifold

end
