import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.Families
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.VectorSpaces
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Families of vector spaces of finite dimension

The `ℚ`-vector spaces of finite dimension form a triangulated subcategory of all vector spaces with
the trivial shift. The families of such spaces on a finite set whose members at two given indices
have dimensions of the same parity form a localizing subcategory.
-/

universe w

open CategoryTheory Limits Pretriangulated Module
open scoped ZeroObject

noncomputable section

namespace ComplementaryLemmas

theorem IsExactTriangle.even_finrank {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℚ A] [Module ℚ B] [Module ℚ C] [Module.Finite ℚ A] [Module.Finite ℚ B]
    [Module.Finite ℚ C] {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C} {h : C →ₗ[ℚ] A}
    (H : IsExactTriangle f g h) : Even (finrank ℚ A + finrank ℚ B + finrank ℚ C) := by
  obtain ⟨h₁, h₂, h₃⟩ := H
  have e₁ := f.finrank_range_add_finrank_ker
  have e₂ := g.finrank_range_add_finrank_ker
  have e₃ := h.finrank_range_add_finrank_ker
  rw [h₃] at e₁
  rw [h₁] at e₂
  rw [h₂] at e₃
  exact ⟨finrank ℚ (LinearMap.range f) + finrank ℚ (LinearMap.range g) +
    finrank ℚ (LinearMap.range h), by omega⟩

theorem IsExactTriangle.finite {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℚ A] [Module ℚ B] [Module ℚ C] [Module.Finite ℚ A]
    [Module.Finite ℚ C] {f : A →ₗ[ℚ] B} {g : B →ₗ[ℚ] C} {h : C →ₗ[ℚ] A}
    (H : IsExactTriangle f g h) : Module.Finite ℚ B := by
  have : Module.Finite ℚ (LinearMap.ker g) := H.1 ▸ inferInstance
  have : Module.Finite ℚ (B ⧸ LinearMap.ker g) := .equiv g.quotKerEquivRange.symm
  exact .of_submodule_quotient (LinearMap.ker g)

/-- The module that underlies an object of `Vec`. -/
abbrev Vec.space (V : Vec) : ModuleCat.{0} ℚ := V

/-- The vector spaces of finite dimension. -/
def finiteDimensional : ObjectProperty Vec := fun V => Module.Finite ℚ V.space

instance : finiteDimensional.IsClosedUnderIsomorphisms where
  of_iso {V W} e (_ : Module.Finite ℚ V.space) :=
    Module.Finite.equiv (Iso.toLinearEquiv (X := V.space) (Y := W.space) e)

instance : finiteDimensional.IsTriangulated where
  exists_zero := ⟨_, isZero_zero Vec, by
    have : Subsingleton (Vec.space 0) := ModuleCat.subsingleton_of_isZero (isZero_zero Vec)
    exact inferInstanceAs (Module.Finite ℚ (Vec.space 0))⟩
  isStableUnderShiftBy n := ⟨fun _ h => h⟩
  toIsTriangulatedClosed₂ := .mk' fun T (hT : IsExactTriangleHom T.mor₁ T.mor₂ T.mor₃)
      (_ : Module.Finite ℚ T.obj₁.space) (_ : Module.Finite ℚ T.obj₃.space) =>
    IsExactTriangle.finite (A := T.obj₁.space) (B := T.obj₂.space) (C := T.obj₃.space) hT

instance (V : finiteDimensional.FullSubcategory) : Module.Finite ℚ V.obj.space := V.property

/-- The dimension of a vector space. -/
def dimension (V : finiteDimensional.FullSubcategory) : ℕ := finrank ℚ V.obj.space

theorem dimension_of_isZero {V : finiteDimensional.FullSubcategory} (h : IsZero V) :
    dimension V = 0 :=
  have : Subsingleton V.obj.space :=
    ModuleCat.subsingleton_of_isZero (finiteDimensional.ι.map_isZero h)
  finrank_zero_of_subsingleton

namespace Family

/-- The dimension of the member at an index. -/
def dim {I : Type} (M : Family finiteDimensional.FullSubcategory I) (i : I) : ℕ :=
  dimension (M.obj i)

/-- The families whose members at two indices have dimensions of the same parity. -/
def sameParity {I : Type} (i j : I) : ObjectProperty (Family finiteDimensional.FullSubcategory I) :=
  fun M => Even (M.dim i + M.dim j)

variable {I : Type} (i j : I)

theorem dim_eq_of_iso {M N : Family finiteDimensional.FullSubcategory I} (e : M ≅ N) :
    M.dim i = N.dim i :=
  (Iso.toLinearEquiv (X := (M.obj i).obj.space) (Y := (N.obj i).obj.space)
    (finiteDimensional.ι.mapIso ((eval _ i).mapIso e))).finrank_eq

theorem even_dim {T : Triangle (Family finiteDimensional.FullSubcategory I)}
    (hT : T ∈ distTriang _) : Even (T.obj₁.dim i + T.obj₂.dim i + T.obj₃.dim i) :=
  IsExactTriangle.even_finrank (A := (T.obj₁.obj i).obj.space) (B := (T.obj₂.obj i).obj.space)
    (C := (T.obj₃.obj i).obj.space) (hT i)

theorem dim_zero : dim (0 : Family finiteDimensional.FullSubcategory I) i = 0 :=
  dimension_of_isZero (isZero_app i)

theorem dim_shift (n : ℤ) (M : Family finiteDimensional.FullSubcategory I) :
    dim (M⟦n⟧) i = M.dim i :=
  (Iso.toLinearEquiv (X := ((M⟦n⟧).obj i).obj.space) (Y := (M.obj i).obj.space)
    ((finiteDimensional.ι.commShiftIso n).app (M.obj i))).finrank_eq

instance : (sameParity i j).IsClosedUnderIsomorphisms where
  of_iso e h := by
    rw [sameParity] at h ⊢
    rwa [← dim_eq_of_iso i e, ← dim_eq_of_iso j e]

instance : (sameParity i j).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, by rw [sameParity, dim_zero, dim_zero]; exact Even.zero⟩
  isStableUnderShiftBy n := ⟨fun M h => by
    rw [sameParity] at h
    change Even (dim (M⟦n⟧) i + dim (M⟦n⟧) j)
    rwa [dim_shift, dim_shift]⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ => by
    have e₁ := even_dim i hT
    have e₂ := even_dim j hT
    rw [sameParity] at h₁ h₃ ⊢
    grind

/-- The linear map at an index. -/
def linearMap {M N : Family finiteDimensional.FullSubcategory I} (a : M ⟶ N) :
    (M.obj i).obj.space →ₗ[ℚ] (N.obj i).obj.space :=
  ModuleCat.Hom.hom (A := (M.obj i).obj.space) (B := (N.obj i).obj.space) (a.app i).hom

/-- In a sum of families of vector spaces of finite dimension on a finite set, only finitely many
summands are not zero. -/
theorem finite_setOf_not_isZero [Finite I] {J : Type*}
    {X : Family finiteDimensional.FullSubcategory I} (p : ColimitPresentation (Discrete J) X) :
    {j : J | ¬ IsZero (p.diag.obj ⟨j⟩)}.Finite := by
  classical
  let r (j : J) : X ⟶ p.diag.obj ⟨j⟩ := p.isColimit.desc (Cocone.mk _ (Discrete.natTrans fun k =>
    if h : k = ⟨j⟩ then eqToHom (congrArg p.diag.obj h) else 0))
  have hr (j k : J) : p.ι.app ⟨k⟩ ≫ r j = if h : (⟨k⟩ : Discrete J) = ⟨j⟩ then
    eqToHom (congrArg p.diag.obj h) else 0 := p.isColimit.fac _ _
  have h (i : I) : {j : J | LinearMap.range (linearMap i (p.ι.app ⟨j⟩)) ≠ ⊥}.Finite := by
    refine Submodule.finite_ne_bot_of_iSupIndep (R := ℚ) (M := (X.obj i).obj.space) fun j => ?_
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ hx
    have hk : ⨆ k, ⨆ (_ : k ≠ j), LinearMap.range (linearMap i (p.ι.app ⟨k⟩)) ≤
        LinearMap.ker (linearMap i (r j)) := by
      refine iSup₂_le fun k hkj => ?_
      rintro _ ⟨y, rfl⟩
      change linearMap i (p.ι.app ⟨k⟩ ≫ r j) y = 0
      rw [hr, dif_neg fun e => hkj (congrArg Discrete.as e)]
      rfl
    have e : linearMap i (p.ι.app ⟨j⟩ ≫ r j) x = 0 := hk hx
    rw [hr, dif_pos rfl] at e
    have e : x = 0 := e
    rw [e, map_zero]
  refine (Set.finite_iUnion h).subset fun j hj => ?_
  by_contra hj'
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not, LinearMap.range_eq_bot] at hj'
  refine hj ((IsZero.iff_id_eq_zero _).2 ?_)
  have e : p.ι.app ⟨j⟩ ≫ r j = 𝟙 _ := (hr j j).trans (dif_pos rfl)
  rw [← e]
  ext i
  rw [comp_app, show (p.ι.app ⟨j⟩).app i = 0 from
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (hj' i)), zero_comp]
  rfl

theorem isLocalizing_sameParity [Finite I] : (sameParity i j).IsLocalizing.{w} where
  isClosedUnderCoproducts J := by
    classical
    refine ⟨?_⟩
    rintro X ⟨p⟩
    let S := {s : J | ¬ IsZero (p.diag.obj ⟨s⟩)}
    have : Finite S := finite_setOf_not_isZero p.toColimitPresentation
    let f (s : S) := p.diag.obj ⟨s.1⟩
    have : HasFiniteBiproducts (Family finiteDimensional.FullSubcategory I) := inferInstance
    have : HasBiproduct f := inferInstance
    let a : X ⟶ ⨁ f := p.isColimit.desc (Cocone.mk _ (Discrete.natTrans fun k =>
      if h : k.as ∈ S then biproduct.ι f ⟨k.as, h⟩ else 0))
    have ha (k : J) : p.ι.app ⟨k⟩ ≫ a = if h : k ∈ S then biproduct.ι f ⟨k, h⟩ else 0 :=
      p.isColimit.fac _ _
    let b : ⨁ f ⟶ X := biproduct.desc fun s => p.ι.app ⟨s.1⟩
    have hab : a ≫ b = 𝟙 X := p.isColimit.hom_ext fun ⟨k⟩ => by
      rw [← Category.assoc, Category.comp_id]
      refine (congrArg (· ≫ b) (ha k)).trans ?_
      by_cases hk : k ∈ S
      · rw [dif_pos hk]
        exact biproduct.ι_desc _ _
      · exact (not_not.1 hk).eq_of_src _ _
    have hba : b ≫ a = 𝟙 _ := biproduct.hom_ext' _ _ fun s => by
      rw [biproduct.ι_desc_assoc, ha, dif_pos s.2, Category.comp_id]
    have h : sameParity i j (∏ᶜ f) := (sameParity i j).prop_pi f fun s => p.prop_diag_obj _
    exact (sameParity i j).prop_of_iso ((biproduct.isoProduct f).symm ≪≫ ⟨b, a, hba, hab⟩) h

end Family

end ComplementaryLemmas
