import Canon.Lemmas.TensorCat.Finite.DeligneHom
import Canon.TensorCat.DeligneTensor
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced

/-!
# The Deligne tensor product is functorial for right exact functors only

Douglas, Schommer-Pries and Snyder make right exactness a part of linearity (Warning 2.2.1, p.38),
because categories can be multiplied with a functor only when it is right exact. This is proved
here for finite linear categories `M'` and `N ≠ 0`: a functor `F : M ⥤ M'` is right exact and linear
exactly when some right exact linear functor `M ⊠ N ⥤ M' ⊠ N` sends `m ⊠ n` to `F m ⊠ n`.
-/

namespace Checks.RightExactFunctoriality

open CategoryTheory Limits TensorCat
open scoped TensorProduct

universe w v

variable {k : Type w} [Field k]
  {M M' N : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
  [Category.{v} M'] [Preadditive M'] [Linear k M'] [IsFiniteAbelian k M']
  [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
  {P P' : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]
  [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- Tensoring with an object other than zero is faithful, by the formula for morphisms between
tensor products. -/
theorem faithful_flip_obj {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) {n : N}
    (hn : ¬ IsZero n) : (T.flip.obj n).Faithful := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k (n ⟶ n), φ (𝟙 n) ≠ 0 := by
    by_contra! h
    exact hn ((IsZero.iff_id_eq_zero n).2 ((Module.forall_dual_apply_eq_zero_iff k _).1 h))
  refine ⟨fun {m m'} f f' h => ?_⟩
  obtain ⟨e, he⟩ := hT.exists_linearEquiv_hom m m' n n
  have h' : f ⊗ₜ[k] 𝟙 n = f' ⊗ₜ[k] 𝟙 n := e.injective (by
    rw [he, he, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
    exact h)
  have h'' := congrArg (fun z => TensorProduct.rid k (m ⟶ m') (LinearMap.lTensor _ φ z)) h'
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h''
  exact smul_right_injective _ hφ h''

/-- For `n ≠ 0` the functor `m ↦ m ⊠ n` reflects finite colimits. -/
theorem reflectsColimitsOfShape_flip_obj {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) {n : N}
    (hn : ¬ IsZero n) (J : Type) [SmallCategory J] [FinCategory J] :
    ReflectsColimitsOfShape J (T.flip.obj n) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  subst ha
  have := faithful_flip_obj hT hn
  have := (hT.isRightExactBilinear.2 n).2.2
  exact reflectsColimitsOfShape_of_reflectsIsomorphisms

omit [IsFiniteAbelian k M] in
/-- A functor `F : M ⥤ M'` is right exact and linear if and only if it induces a right exact linear
functor of the Deligne tensor products with `N`, for finite linear categories `M'` and `N ≠ 0`. -/
theorem isRightExactLinear_iff_exists {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    {T' : M' ⥤ N ⥤ P'} (hT' : IsDeligneTensorProduct k T') (hN : ∃ n : N, ¬ IsZero n)
    (F : M ⥤ M') :
    IsRightExactLinear k F ↔
      ∃ G : P ⥤ P', IsRightExactLinear k G ∧
        Nonempty (T ⋙ (Functor.whiskeringRight N P P').obj G ≅ F ⋙ T') := by
  constructor
  · intro hF
    obtain ⟨a, ha⟩ := hT'.abelian
    subst ha
    have hFT : IsRightExactBilinear k (F ⋙ T') :=
      ⟨fun m => hT'.isRightExactBilinear.1 (F.obj m),
        fun n => hF.comp (hT'.isRightExactBilinear.2 n)⟩
    have := hT.isEquivalence P'
    let G := (postcompBilinear k P' T hT.isRightExactBilinear).objPreimage ⟨F ⋙ T', hFT⟩
    exact ⟨G.obj, G.property, ⟨(ObjectProperty.ι _).mapIso
      ((postcompBilinear k P' T hT.isRightExactBilinear).objObjPreimageIso ⟨F ⋙ T', hFT⟩)⟩⟩
  · rintro ⟨G, hG, ⟨e⟩⟩
    obtain ⟨n, hn⟩ := hN
    have h : IsRightExactLinear k (F ⋙ T'.flip.obj n) :=
      ((hT.isRightExactBilinear.2 n).comp hG).of_iso (((flipFunctor M N P').mapIso e).app n)
    obtain ⟨h₁, h₂, h₃⟩ := h
    obtain ⟨h₁', h₂', -⟩ := hT'.isRightExactBilinear.2 n
    have hf := faithful_flip_obj hT' hn
    refine ⟨⟨fun {X Y f g} => (T'.flip.obj n).map_injective ?_⟩,
      ⟨fun {X Y} f r => (T'.flip.obj n).map_injective ?_⟩, ⟨fun J _ _ => ?_⟩⟩
    · exact (h₁.map_add (f := f) (g := g)).trans (T'.flip.obj n).map_add.symm
    · exact (h₂.map_smul f r).trans ((T'.flip.obj n).map_smul r (F.map f)).symm
    · have := reflectsColimitsOfShape_flip_obj hT' hn J
      exact preservesColimitsOfShape_of_reflects_of_preserves F (T'.flip.obj n)

end Checks.RightExactFunctoriality
