import Canon.Lemmas.CategoryTheory.Linear.SingleObj
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear functors out of the one-object category of a field

For a field `k`, the category `SingleObj k` is the `k`-linear category with one object whose
endomorphisms are the scalars: the line, the full subcategory of vector spaces on the
one-dimensional space `k`. An additive `k`-linear functor `F` out of it is determined by the
object `F ⋆`, on which a scalar `c` acts by `c • 𝟙` (`SingleObj.map_eq_smul_id`).

Such a functor preserves every colimit that exists in `SingleObj k`
(`SingleObj.preservesColimit_of_linear`): a colimit cocone in `SingleObj k` has a leg that is
not zero, the cocones on its diagram form a line spanned by it, and a cocone on the image
diagram is seen to be a multiple of the image cocone by applying all linear functionals on
the space of morphisms.

`SingleObj.scalarFunctor k D` is the functor of two variables `(⋆, M) ↦ M` by which the line
acts on a `k`-linear category `D`.
-/

namespace CategoryTheory.SingleObj

open CategoryTheory CategoryTheory.Limits

universe u v₂ u₂ v' u'

variable {k : Type u} [Field k] {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear k B]

attribute [local instance] SingleObj.linearOfAlgebra

/-- The scalar that is a morphism of the one-object category of `k`. -/
abbrev scalar {X Y : SingleObj k} (f : X ⟶ Y) : k :=
  f

/-- The morphism of the one-object category of `k` that is a scalar. -/
abbrev ofScalar (X Y : SingleObj k) (c : k) : X ⟶ Y :=
  c

/-- An additive `k`-linear functor on the one-object category of a field `k` sends the
morphism given by a scalar `c` to `c • 𝟙`. -/
theorem map_eq_smul_id (F : SingleObj k ⥤ B) [F.Additive] [F.Linear k] {X Y : SingleObj k}
    (f : X ⟶ Y) : F.map f = scalar f • 𝟙 (F.obj X) := by
  have h : f = scalar f • 𝟙 X := (mul_one (scalar f)).symm
  calc F.map f = F.map (scalar f • 𝟙 X) := congrArg F.map h
    _ = scalar f • 𝟙 (F.obj X) := by rw [F.map_smul, F.map_id]

variable {J : Type u'} [Category.{v'} J]

/-- A colimit cocone in the one-object category of a field has a leg that is not zero:
otherwise both `0` and `1` would factor it through itself. -/
theorem exists_ι_app_ne_zero {K : J ⥤ SingleObj k} {c : Cocone K} (hc : IsColimit c) :
    ∃ j : J, scalar (c.ι.app j) ≠ 0 := by
  by_contra h
  have h' : ∀ j, scalar (c.ι.app j) = 0 := fun j => by
    by_contra hj
    exact h ⟨j, hj⟩
  have h0 : ∀ j, c.ι.app j ≫ ofScalar c.pt c.pt 0 = c.ι.app j ≫ 𝟙 c.pt := fun j =>
    (zero_mul (scalar (c.ι.app j))).trans
      ((h' j).symm.trans (Category.comp_id (c.ι.app j)).symm)
  exact zero_ne_one (α := k) (hc.hom_ext h0)

/-- An additive `k`-linear functor out of the one-object category of a field `k` preserves
every colimit. -/
theorem preservesColimit_of_linear (F : SingleObj k ⥤ B) [F.Additive] [F.Linear k]
    (K : J ⥤ SingleObj k) : PreservesColimit K F where
  preserves {c} hc := by
    obtain ⟨j₀, hj₀⟩ := exists_ι_app_ne_zero hc
    -- the legs of the cocone, as scalars
    let γ : J → k := fun j => scalar (c.ι.app j)
    -- every cocone on the image diagram is a multiple of the image of `c`
    have key : ∀ (s : Cocone (K ⋙ F)) (j : J),
        s.ι.app j = γ j • ((γ j₀)⁻¹ • s.ι.app j₀) := by
      intro s j
      let σ : J → (F.obj (SingleObj.star k) ⟶ s.pt) := fun i => s.ι.app i
      have hσ : ∀ {i i' : J} (f : i ⟶ i'), scalar (K.map f) • σ i' = σ i := fun {i i'} f => by
        have h2 : (K ⋙ F).map f = scalar (K.map f) • 𝟙 (F.obj (SingleObj.star k)) :=
          map_eq_smul_id F (K.map f)
        calc scalar (K.map f) • σ i'
            = (scalar (K.map f) • 𝟙 (F.obj (SingleObj.star k))) ≫ σ i' := by
              rw [Linear.smul_comp, Category.id_comp]
          _ = σ i := (congrArg (fun x => x ≫ σ i') h2.symm).trans (s.w f)
      change σ j = γ j • ((γ j₀)⁻¹ • σ j₀)
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
      intro φ
      -- the scalar cocone obtained from `s` and the functional `φ`
      let t : Cocone K :=
        { pt := SingleObj.star k
          ι :=
            { app := fun i => ofScalar _ _ (φ (σ i))
              naturality := fun i i' f => by
                change φ (σ i') * scalar (K.map f) = 1 * φ (σ i)
                rw [← hσ f, map_smul, smul_eq_mul, one_mul, mul_comm] } }
      have hm : ∀ i, scalar (hc.desc t) * γ i = φ (σ i) := fun i => hc.fac t i
      have hγ : γ j₀ ≠ 0 := hj₀
      rw [map_sub, map_smul, map_smul, ← hm j, ← hm j₀, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    refine ⟨{ desc := fun s => (γ j₀)⁻¹ • s.ι.app j₀, fac := fun s j => ?_,
              uniq := fun s m hm => ?_ }⟩
    · change F.map (c.ι.app j) ≫ _ = _
      rw [map_eq_smul_id F (c.ι.app j), Linear.smul_comp, Category.id_comp]
      exact (key s j).symm
    · have h := hm j₀
      change F.map (c.ι.app j₀) ≫ m = _ at h
      rw [map_eq_smul_id F (c.ι.app j₀), Linear.smul_comp, Category.id_comp] at h
      rw [← h, smul_smul, inv_mul_cancel₀ hj₀, one_smul]

/-- An additive `k`-linear functor out of the one-object category of a field `k` preserves
finite colimits. -/
theorem preservesFiniteColimits_of_linear (F : SingleObj k ⥤ B) [F.Additive] [F.Linear k] :
    PreservesFiniteColimits F :=
  ⟨fun _ _ _ => ⟨fun {K} => preservesColimit_of_linear F K⟩⟩

section ScalarFunctor

variable (k) (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- The action of the one-object category of `k` on a `k`-linear category `D`, as a functor
of two variables: the object acts as the identity functor of `D` and a scalar `c` as the
natural transformation `c • 𝟙`. It sends `(⋆, M)` to `M`. -/
def scalarFunctor : SingleObj k ⥤ D ⥤ D where
  obj _ := 𝟭 D
  map f := scalar f • 𝟙 (𝟭 D)
  map_id _ := one_smul k _
  map_comp f g := by
    change (scalar g * scalar f) • 𝟙 (𝟭 D) = (scalar f • 𝟙 (𝟭 D)) ≫ (scalar g • 𝟙 (𝟭 D))
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, mul_comm]

variable {k D}

/-- The functor `scalarFunctor k D` sends a scalar `c` and an object `M` to the endomorphism
`c • 𝟙` of `M`. -/
theorem scalarFunctor_map_app {X Y : SingleObj k} (f : X ⟶ Y) (M : D) :
    ((scalarFunctor k D).map f).app M = scalar f • 𝟙 M :=
  rfl

/-- For a fixed object `M`, the functor `⋆ ↦ M` given by `scalarFunctor k D` is additive. -/
theorem scalarFunctor_flip_obj_additive (M : D) : ((scalarFunctor k D).flip.obj M).Additive :=
  ⟨fun {_ _ f g} => add_smul (scalar f) (scalar g) (𝟙 M)⟩

/-- For a fixed object `M`, the functor `⋆ ↦ M` given by `scalarFunctor k D` is
`k`-linear. -/
theorem scalarFunctor_flip_obj_linear (M : D) : ((scalarFunctor k D).flip.obj M).Linear k :=
  ⟨fun {_ _} f a => mul_smul a (scalar f) (𝟙 M)⟩

end ScalarFunctor

end CategoryTheory.SingleObj
