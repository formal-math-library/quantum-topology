import Canon.AlgebraicTopology.Spectrum.Completion
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.CategoryTheory.Limits.Preserves.Finite

universe v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Pretriangulated.Sanity

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  {p : ℕ} [Fact p.Prime]

/-- Degenerate case `n = 0`: `C_{p⁰} = C_1`, the cofiber of the identity, is a zero object. -/
theorem mooreSpectrum_isZero_of_zero (M : MooreSpectrum C p 0) : IsZero M.obj := by
  have h := M.distinguished
  rw [pow_zero, one_zsmul] at h
  exact Triangle.isZero₃_of_isIso₁ _ h (inferInstanceAs (IsIso (𝟙 (𝟙_ C))))

/-- `pⁿ` annihilates the bottom cell: `pⁿ · i = 0` in `[𝕊, C_{pⁿ}]`. -/
theorem mooreSpectrum_zsmul_incl {n : ℕ} (M : MooreSpectrum C p n) :
    ((p : ℤ) ^ n) • M.incl = 0 := by
  have h : (((p : ℤ) ^ n) • 𝟙 (𝟙_ C)) ≫ M.incl = 0 :=
    comp_distTriang_mor_zero₁₂ _ M.distinguished
  rwa [Preadditive.zsmul_comp, Category.id_comp] at h

/-- A map `g : 𝕊 → Y` with `pⁿ g = 0` extends over the bottom cell `i : 𝕊 → C_{pⁿ}`. -/
theorem mooreSpectrum_extend {n : ℕ} (M : MooreSpectrum C p n) {Y : C} (g : 𝟙_ C ⟶ Y)
    (hg : ((p : ℤ) ^ n) • g = 0) : ∃ h : M.obj ⟶ Y, g = M.incl ≫ h := by
  have hg' : (((p : ℤ) ^ n) • 𝟙 (𝟙_ C)) ≫ g = 0 := by
    rw [Preadditive.zsmul_comp, Category.id_comp, hg]
  obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ _ M.distinguished g hg'
  exact ⟨h, hh⟩

/-- The mod `pⁿ` reduction of the zero spectrum is zero: `0/pⁿ = 0 ∧ C_{pⁿ} = 0`. -/
theorem reduction_isZero [MonoidalPreadditive C] {n : ℕ} (M : MooreSpectrum C p n) {X : C}
    (hX : IsZero X) : IsZero (M.reduction X) := by
  rw [IsZero.iff_id_eq_zero]
  show 𝟙 (X ⊗ M.obj) = 0
  rw [← id_whiskerRight, hX.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]

/-- Degenerate case: the zero spectrum has finite type mod `p`. -/
theorem finiteTypeModP_of_isZero [MonoidalPreadditive C] {X : C} (hX : IsZero X) :
    FiniteTypeModP p X := fun M k =>
  have : Subsingleton ((𝟙_ C)⟦k⟧ ⟶ M.reduction X) :=
    ⟨fun f g => (reduction_isZero M hX).eq_of_tgt f g⟩
  inferInstance

/-- Finite type mod `p` is degreewise finiteness of `π_*(X/p)` for one (equivalently, every)
mod `p` Moore spectrum `C_p`. -/
theorem finiteTypeModP_iff_exists {X : C} : FiniteTypeModP p X ↔
    ∃ M : MooreSpectrum C p 1, ∀ k : ℤ, Finite ((𝟙_ C)⟦k⟧ ⟶ M.reduction X) := by
  constructor
  · intro h
    obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle (((p : ℤ) ^ 1) • 𝟙 (𝟙_ C))
    exact ⟨⟨Z, g, δ, hT⟩, h _⟩
  · rintro ⟨M, hM⟩ M' k
    obtain ⟨e, -, -⟩ :=
      exists_iso_of_arrow_iso _ _ M.distinguished M'.distinguished (Iso.refl _)
    have := hM k
    exact Finite.of_equiv ((𝟙_ C)⟦k⟧ ⟶ M.reduction X)
      ((Iso.refl _).homCongr (whiskerLeftIso X (Triangle.π₃.mapIso e)))

/-- The Moore tower starts at `C_{p⁰} = C_1 = 0`. -/
theorem mooreTower_moore_zero_isZero (T : MooreTower C p) : IsZero (T.moore 0).obj :=
  mooreSpectrum_isZero_of_zero (T.moore 0)

/-- On `C_p`, the top cell composed with `p` vanishes: `∂ ≫ p⟦1⟧ = 0`, since it factors as
`C_p → C_1 = 0 → 𝕊⟦1⟧`. -/
theorem mooreTower_bdry_one (T : MooreTower C p) :
    (T.moore 1).bdry ≫ ((p : ℤ) • 𝟙 (𝟙_ C))⟦(1 : ℤ)⟧' = 0 := by
  have h := T.tower_bdry 0
  rw [(mooreTower_moore_zero_isZero T).eq_of_tgt (T.tower 0) 0, zero_comp] at h
  exact h.symm

variable [HasProductsOfShape ℕ C]

/-- Degenerate case: the `p`-completion of the zero spectrum is zero. -/
theorem pCompletion_isZero [MonoidalPreadditive C] {T : MooreTower C p} {X : C}
    (P : PCompletion T X) (hX : IsZero X) : IsZero P.obj := by
  have h : IsZero (∏ᶜ fun n => X ⊗ (T.moore n).obj) := by
    rw [IsZero.iff_id_eq_zero]
    exact Pi.hom_ext _ _ fun n => (reduction_isZero (T.moore n) hX).eq_of_tgt _ _
  exact Triangle.isZero₁_of_isZero₂₃ _ P.distinguished h h

/-- The projections `X^_p → X/pⁿ` are compatible with the reductions `X/pⁿ⁺¹ → X/pⁿ`. -/
theorem pCompletion_toProd_compatible {T : MooreTower C p} {X : C} (P : PCompletion T X)
    (n : ℕ) : P.toProd ≫ Pi.π (fun m => X ⊗ (T.moore m).obj) (n + 1) ≫ X ◁ T.tower n =
      P.toProd ≫ Pi.π (fun m => X ⊗ (T.moore m).obj) n := by
  have h0 : P.toProd ≫ (𝟙 _ - T.towerShift X) = 0 :=
    comp_distTriang_mor_zero₁₂ _ P.distinguished
  have h := congrArg (· ≫ Pi.π (fun m => X ⊗ (T.moore m).obj) n) h0
  simp only [Category.assoc, Preadditive.sub_comp,
    Category.id_comp, MooreTower.towerShift, Pi.lift_π, Preadditive.comp_sub, zero_comp,
    sub_eq_zero] at h
  exact h.symm

/-- Weak universal property of `holim`: every compatible family `W → X/pⁿ` factors through
`X^_p → ∏ X/pⁿ`. -/
theorem pCompletion_lift {T : MooreTower C p} {X : C} (P : PCompletion T X) {W : C}
    (f : W ⟶ ∏ᶜ fun n => X ⊗ (T.moore n).obj)
    (hf : ∀ n, f ≫ Pi.π (fun m => X ⊗ (T.moore m).obj) (n + 1) ≫ X ◁ T.tower n =
      f ≫ Pi.π (fun m => X ⊗ (T.moore m).obj) n) :
    ∃ g : W ⟶ P.obj, f = g ≫ P.toProd := by
  have hf' : f ≫ (𝟙 _ - T.towerShift X) = 0 := by
    refine Pi.hom_ext _ _ fun n => ?_
    simp only [Category.assoc, Preadditive.sub_comp, Category.id_comp,
      MooreTower.towerShift, Pi.lift_π, Preadditive.comp_sub, zero_comp, hf, sub_self]
  exact Triangle.coyoneda_exact₂ _ P.distinguished f hf'

/-- The completion map followed by the `n`-th projection is the reduction
`X ≅ X ∧ 𝕊 → X ∧ C_{pⁿ}`. -/
theorem pCompletion_η_π {T : MooreTower C p} {X : C} (P : PCompletion T X) (n : ℕ) :
    P.η ≫ P.toProd ≫ Pi.π (fun m => X ⊗ (T.moore m).obj) n =
      (ρ_ X).inv ≫ X ◁ (T.moore n).incl := by
  rw [← Category.assoc, P.η_toProd, Pi.lift_π]

end CategoryTheory.Pretriangulated.Sanity

namespace CategoryTheory.Pretriangulated.Sanity.PrepWitness

noncomputable section

/-- Cochain complexes of abelian groups (Mathlib's monoidal structure and shift). -/
abbrev Ch : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The homotopy category `K(Ab)` (Mathlib's, before the monoidal structure is put on it). -/
abbrev KH : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

/-- The quotient functor `Ch(Ab) → K(Ab)`. -/
abbrev Q : Ch ⥤ KH := HomotopyCategory.quotient _ _

/-- Homotopy equivalences of complexes of abelian groups. -/
abbrev hEq : MorphismProperty Ch := HomologicalComplex.homotopyEquivalences _ _

/-- Left whiskering by a complex preserves homotopies. -/
def whiskerLeftHomotopy (K : Ch) {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) :
    Homotopy (K ◁ f) (K ◁ g) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) h _ _

/-- Right whiskering by a complex preserves homotopies. -/
def whiskerRightHomotopy {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) (K : Ch) :
    Homotopy (f ▷ K) (g ▷ K) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 K) _ _

/-- Homotopy equivalences are stable under tensoring with a complex. -/
instance : hEq.IsMonoidal where
  whiskerLeft K _ _ g := by
    rintro ⟨e, rfl⟩
    exact ⟨{ hom := K ◁ e.hom
             inv := K ◁ e.inv
             homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyHomInvId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _)))
             homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyInvHomId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _))) }, rfl⟩
  whiskerRight _ := by
    rintro ⟨e, rfl⟩ K
    exact ⟨{ hom := e.hom ▷ K
             inv := e.inv ▷ K
             homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyHomInvId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _)))
             homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyInvHomId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _))) }, rfl⟩

/-- `K(Ab)` with the tensor product of complexes descended from `Ch(Ab)`, unit `ℤ[0]`. -/
abbrev KAb : Type 1 := LocalizedMonoidal Q hEq (Iso.refl (Q.obj (𝟙_ Ch)))

instance : HasZeroObject KAb := inferInstanceAs (HasZeroObject KH)

instance : Preadditive KAb := inferInstanceAs (Preadditive KH)

instance : HasShift KAb ℤ := inferInstanceAs (HasShift KH ℤ)

instance (n : ℤ) : (shiftFunctor KAb n).Additive :=
  inferInstanceAs (shiftFunctor KH n).Additive

instance : Pretriangulated KAb := inferInstanceAs (Pretriangulated KH)

/-- In each degree, the product of complexes is the product of the terms. -/
def piEvalIsLimit (F : ℕ → Ch) (i : ℤ) :
    IsLimit ((HomologicalComplex.eval _ _ i).mapCone (limit.cone (Discrete.functor F))) :=
  isLimitOfPreserves _ (limit.isLimit _)

/-- The degree `i` component of a family of homotopies, glued over the factors. -/
def piHomotopyHom {F : ℕ → Ch} {Y : Ch} (h : ∀ n, ∀ i j, Y.X i ⟶ (F n).X j) (i j : ℤ) :
    Y.X i ⟶ (∏ᶜ F).X j :=
  (piEvalIsLimit F j).lift ⟨Y.X i, Discrete.natTrans fun n => h n.as i j⟩

/-- The glued homotopy component followed by a projection is the factor's component. -/
@[reassoc]
theorem piHomotopyHom_π {F : ℕ → Ch} {Y : Ch} (h : ∀ n, ∀ i j, Y.X i ⟶ (F n).X j)
    (i j : ℤ) (n : ℕ) : piHomotopyHom h i j ≫ (Pi.π F n).f j = h n i j :=
  (piEvalIsLimit F j).fac _ ⟨n⟩

/-- Maps into a degree of a product of complexes are determined by their projections. -/
theorem pi_hom_ext {F : ℕ → Ch} {A : ModuleCat.{0} ℤ} {i : ℤ} {a b : A ⟶ (∏ᶜ F).X i}
    (hab : ∀ n, a ≫ (Pi.π F n).f i = b ≫ (Pi.π F n).f i) : a = b :=
  (piEvalIsLimit F i).hom_ext fun n => hab n.as

/-- Maps into a product of complexes which are homotopic on each factor are homotopic. -/
def piHomotopy {F : ℕ → Ch} {Y : Ch} (g g' : Y ⟶ ∏ᶜ F)
    (h : ∀ n, Homotopy (g ≫ Pi.π F n) (g' ≫ Pi.π F n)) : Homotopy g g' where
  hom := piHomotopyHom fun n => (h n).hom
  zero i j hij := pi_hom_ext fun n => by
    rw [piHomotopyHom_π, (h n).zero i j hij, zero_comp]
  comm i := pi_hom_ext fun n => by
    have hc := (h n).comm i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at hc ⊢
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at hc
    rw [hc, Preadditive.add_comp, Preadditive.add_comp, Category.assoc, piHomotopyHom_π,
      Category.assoc, ← HomologicalComplex.Hom.comm, piHomotopyHom_π_assoc]

/-- The image in `K(Ab)` of a product of complexes is a product. -/
def piIsLimit (F : ℕ → Ch) :
    IsLimit (Fan.mk (Q.obj (∏ᶜ F)) fun n => Q.map (Pi.π F n) :
      Fan fun n => (Q.obj (F n) : KH)) :=
  Fan.IsLimit.mk _
    (fun t => Q.map (Pi.lift fun n => (Q.map_surjective (t.proj n)).choose))
    (fun t n => (Q.map_comp _ _).symm.trans (by
      rw [Pi.lift_π]
      exact (Q.map_surjective (t.proj n)).choose_spec))
    (fun t m hm => by
      obtain ⟨m', rfl⟩ := Q.map_surjective m
      refine HomotopyCategory.eq_of_homotopy _ _ (piHomotopy _ _ fun n =>
        HomotopyCategory.homotopyOfEq _ _ ?_)
      rw [Pi.lift_π, (Q.map_surjective (t.proj n)).choose_spec, Q.map_comp]
      exact hm n)

instance (f : ℕ → KH) : HasLimit (Discrete.functor f) :=
  HasLimit.mk ⟨_, piIsLimit fun n => (f n).as⟩

instance : HasProductsOfShape ℕ KH :=
  ⟨fun G => hasLimit_of_iso (Discrete.natIsoFunctor (F := G)).symm⟩

instance : HasProductsOfShape ℕ KAb := inferInstanceAs (HasProductsOfShape ℕ KH)

/-- `(a · 1) ≫ (b · 1) = (b a) · 1` on an object of a preadditive category. -/
theorem zsmul_id_comp_zsmul_id {D : Type*} [Category* D] [Preadditive D] (X : D) (a b : ℤ) :
    (a • 𝟙 X) ≫ (b • 𝟙 X) = (b * a) • 𝟙 X := by
  rw [Preadditive.comp_zsmul, Category.comp_id, smul_smul]

/-- An abelian group placed in degree `0`. -/
abbrev deg0 (A : ModuleCat.{0} ℤ) : Ch := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A

/-- `A ≅ Hom(ℤ, A)`, `a ↦ (1 ↦ a)`. -/
def pointEquiv (A : ModuleCat.{0} ℤ) : A ≃+ (𝟙_ (ModuleCat.{0} ℤ) ⟶ A) where
  toFun a := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)
  invFun f := f.hom (1 : ℤ)
  left_inv a := (LinearMap.toSpanSingleton_apply ℤ A a 1).trans (A.isModule.one_smul a)
  right_inv f := by ext; exact A.isModule.one_smul _
  map_add' a b := by ext; simp

/-- Placing in degree `0` is bijective on maps out of `ℤ`. -/
def singleEquiv (A : ModuleCat.{0} ℤ) : (𝟙_ (ModuleCat.{0} ℤ) ⟶ A) ≃+ (𝟙_ Ch ⟶ deg0 A) :=
  AddEquiv.ofBijective
    ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).mapAddHom
      (X := 𝟙_ (ModuleCat.{0} ℤ)) (Y := A))
    ⟨fun _ _ h =>
      (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_injective h,
      fun g =>
        (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map_surjective g⟩

/-- Homotopic maps `ℤ[0] → A[0]` are equal (there is no room for a homotopy). -/
theorem eq_of_homotopy_deg0 {A : ModuleCat.{0} ℤ} {f g : 𝟙_ Ch ⟶ deg0 A} (h : Homotopy f g) :
    f = g := by
  refine HomologicalComplex.hom_ext _ _ fun i => ?_
  by_cases hi : i = 0
  · subst hi
    rw [h.comm 0, dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)]
    have h₁ : h.hom 1 0 = 0 := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ (ModuleCat.{0} ℤ)) 1 (by norm_num)).eq_of_src _ _
    have h₂ : h.hom 0 (-1) = 0 := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      A (-1) (by norm_num)).eq_of_tgt _ _
    rw [h₁, h₂, comp_zero, zero_comp, zero_add, zero_add]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _

/-- `[ℤ[0], A[0]]` is the same in `Ch(Ab)` and in `K(Ab)`. -/
def kHomEquiv (A : ModuleCat.{0} ℤ) : (𝟙_ Ch ⟶ deg0 A) ≃+ (Q.obj (𝟙_ Ch) ⟶ Q.obj (deg0 A)) :=
  AddEquiv.ofBijective (Q.mapAddHom (X := 𝟙_ Ch) (Y := deg0 A))
    ⟨fun _ _ hfg => eq_of_homotopy_deg0 (HomotopyCategory.homotopyOfEq _ _ hfg),
      Functor.map_surjective _⟩

/-- `π_0 𝟙 = [ℤ[0], ℤ[0]] ≅ ℤ`. -/
def unitEquiv : ℤ ≃+ (𝟙_ KAb ⟶ 𝟙_ KAb) :=
  (pointEquiv (𝟙_ (ModuleCat.{0} ℤ))).trans ((singleEquiv _).trans (kHomEquiv _))

/-- `unitEquiv` sends `1` to the identity of the unit. -/
theorem unitEquiv_one : unitEquiv (1 : ℤ) = 𝟙 (𝟙_ KAb) := by
  have hp : pointEquiv (𝟙_ (ModuleCat.{0} ℤ)) (1 : ℤ) = 𝟙 _ := by
    ext
    simp [pointEquiv]
  change Q.map ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
    (pointEquiv (𝟙_ (ModuleCat.{0} ℤ)) (1 : ℤ))) = 𝟙 (Q.obj (𝟙_ Ch))
  rw [hp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- `unitEquiv a = a · 1`. -/
theorem unitEquiv_apply (a : ℤ) : unitEquiv a = a • 𝟙 (𝟙_ KAb) := by
  rw [← unitEquiv_one, ← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]

/-- `π_0 𝟙 = [ℤ[0], ℤ[0]] = ℤ · 1` in `K(Ab)`. -/
theorem unit_endo_eq_zsmul (g : 𝟙_ KAb ⟶ 𝟙_ KAb) : ∃ n : ℤ, g = n • 𝟙 (𝟙_ KAb) := by
  obtain ⟨a, rfl⟩ := unitEquiv.surjective g
  exact ⟨a, unitEquiv_apply a⟩

/-- `1 ∈ π_0 𝟙 = ℤ` has infinite order. -/
theorem zsmul_unit_eq_zero {a : ℤ} (h : a • 𝟙 (𝟙_ KAb) = 0) : a = 0 :=
  unitEquiv.injective (by rw [unitEquiv_apply, h, map_zero])

section Generic

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  (p : ℕ) [Fact p.Prime]

/-- The mod `pⁿ` Moore object, the cone of `pⁿ` on the unit by (TR1). -/
def mooreOf (n : ℕ) : MooreSpectrum C p n :=
  let h := distinguished_cocone_triangle (((p : ℤ) ^ n) • 𝟙 (𝟙_ C))
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

/-- The reduction `C_{pⁿ⁺¹} → C_{pⁿ}` given by (TR3) from the map `(p, 1)`. -/
theorem exists_reduction (n : ℕ) : ∃ r : (mooreOf (C := C) p (n + 1)).obj ⟶ (mooreOf p n).obj,
    (mooreOf p (n + 1)).incl ≫ r = 𝟙 _ ≫ (mooreOf p n).incl ∧
    (mooreOf p (n + 1)).bdry ≫ ((p : ℤ) • 𝟙 (𝟙_ C))⟦(1 : ℤ)⟧' = r ≫ (mooreOf p n).bdry :=
  complete_distinguished_triangle_morphism _ _ (mooreOf p (n + 1)).distinguished
    (mooreOf p n).distinguished ((p : ℤ) • 𝟙 (𝟙_ C)) (𝟙 _) (by
      show ((p : ℤ) ^ (n + 1) • 𝟙 (𝟙_ C)) ≫ 𝟙 _ = ((p : ℤ) • 𝟙 (𝟙_ C)) ≫ ((p : ℤ) ^ n • 𝟙 _)
      rw [Category.comp_id, Preadditive.zsmul_comp, Category.id_comp, smul_smul, pow_succ'])

/-- The tower of the Moore objects `mooreOf p n` with (TR3) reductions. -/
def mooreTowerOf : MooreTower C p where
  moore n := mooreOf p n
  tower n := (exists_reduction p n).choose
  incl_tower n := by rw [(exists_reduction p n).choose_spec.1, Category.id_comp]
  tower_bdry n := (exists_reduction p n).choose_spec.2.symm

variable [HasProductsOfShape ℕ C]

/-- The reductions `X → X/pⁿ` form a compatible family. -/
theorem reductions_oneSubShift (T : MooreTower C p) (X : C) :
    (Pi.lift fun n => (ρ_ X).inv ≫ X ◁ (T.moore n).incl) ≫ (𝟙 _ - T.towerShift X) = 0 := by
  refine Pi.hom_ext _ _ fun n => ?_
  simp only [Category.assoc, Preadditive.comp_sub, Category.comp_id, Preadditive.sub_comp,
    MooreTower.towerShift, Pi.lift_π, Pi.lift_π_assoc, zero_comp,
    ← MonoidalCategory.whiskerLeft_comp, T.incl_tower, sub_self]

/-- The `p`-completion of `X`, the fibre of `1 - shift` (TR1 rotated), with `η` lifted through
it by exactness. -/
def pCompletionOf (T : MooreTower C p) (X : C) : PCompletion T X :=
  let h := distinguished_cocone_triangle₁ (𝟙 _ - T.towerShift X)
  let hη := Triangle.coyoneda_exact₂ _ h.choose_spec.choose_spec.choose_spec _
    (reductions_oneSubShift p T X)
  { obj := h.choose
    toProd := h.choose_spec.choose
    δ := h.choose_spec.choose_spec.choose
    distinguished := h.choose_spec.choose_spec.choose_spec
    η := hη.choose
    η_toProd := hη.choose_spec.symm }

end Generic

/-- The bottom cell of a mod `2` Moore object of `K(Ab)` is essential: `i ≠ 0`, since
otherwise `1 = 2g` in `π_0 𝟙 = ℤ`. -/
theorem moore_incl_ne_zero (M : MooreSpectrum KAb 2 1) : M.incl ≠ 0 := fun h0 => by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ M.distinguished (𝟙 (𝟙_ KAb))
    (by simp only [Triangle.mk_mor₂, h0]; exact Category.id_comp _)
  obtain ⟨a, rfl⟩ := unit_endo_eq_zsmul g
  simp only [Triangle.mk_mor₁, pow_one] at hg
  have h2 : 𝟙 (𝟙_ KAb) = (2 * a) • 𝟙 (𝟙_ KAb) := hg.trans (zsmul_id_comp_zsmul_id _ _ _)
  have h1 : (2 * a - 1) • 𝟙 (𝟙_ KAb) = 0 := by
    rw [sub_smul, one_smul, ← h2, sub_self]
  have := zsmul_unit_eq_zero h1
  omega

end

end CategoryTheory.Pretriangulated.Sanity.PrepWitness

namespace CategoryTheory.Pretriangulated.Sanity

open PrepWitness

noncomputable section

/-- The mod `2` Moore spectrum of `K(Ab)`: `𝟙/2`, the mapping cone of `2 : ℤ[0] → ℤ[0]` (the
complex `ℤ --2--> ℤ`, quasi-isomorphic to `ℤ/2`), with its standard triangle
`𝟙 --2--> 𝟙 --i--> 𝟙/2 --∂--> 𝟙⟦1⟧`.
Catalogue: ht-def-mod-p-moore-spectrum. -/
def moore2_prepWitness : MooreSpectrum KAb 2 1 := mooreOf 2 1

/-- `𝟙/2` is not a zero object: its bottom cell is essential. -/
theorem moore2_prepWitness_not_isZero : ¬ IsZero moore2_prepWitness.obj := fun hz =>
  moore_incl_ne_zero moore2_prepWitness (hz.eq_of_tgt _ _)

/-- The tower of mod `2ⁿ` Moore spectra `⋯ → 𝟙/8 → 𝟙/4 → 𝟙/2 → 𝟙/1` of `K(Ab)`: the cones of
`2ⁿ : ℤ[0] → ℤ[0]` with reductions completing `(2, 1)` to maps of triangles.
Catalogue: ht-def-p-completion. -/
def tower2_prepWitness : MooreTower KAb 2 := mooreTowerOf 2

/-- The level `𝟙/2` of the tower is not a zero object. -/
theorem tower2_prepWitness_moore_one_not_isZero :
    ¬ IsZero (tower2_prepWitness.moore 1).obj := fun hz =>
  moore_incl_ne_zero (tower2_prepWitness.moore 1) (hz.eq_of_tgt _ _)

/-- The `2`-completion `𝟙^_2 = holim_n 𝟙/2ⁿ` of the unit `ℤ[0]` of `K(Ab)` (the algebraic
`2`-adic integers), the fibre of `1 - shift` on `∏ₙ 𝟙 ⊗ 𝟙/2ⁿ`, with the completion map
`η : 𝟙 → 𝟙^_2`.
Catalogue: ht-def-p-completion. -/
def unitHat2_prepWitness : PCompletion tower2_prepWitness (𝟙_ KAb) :=
  pCompletionOf 2 tower2_prepWitness (𝟙_ KAb)

/-- `𝟙^_2` is not a zero object: `η` followed by the projection to `𝟙/2` is the bottom cell. -/
theorem unitHat2_prepWitness_not_isZero : ¬ IsZero unitHat2_prepWitness.obj := fun hz => by
  have h := pCompletion_η_π unitHat2_prepWitness 1
  rw [hz.eq_of_tgt unitHat2_prepWitness.η 0, zero_comp] at h
  apply moore_incl_ne_zero (tower2_prepWitness.moore 1)
  have h' := congrArg (· ≫ (λ_ (tower2_prepWitness.moore 1).obj).hom) h
  simp only [zero_comp, Category.assoc, leftUnitor_naturality, ← unitors_inv_equal,
    Iso.inv_hom_id_assoc] at h'
  exact h'.symm

end

end CategoryTheory.Pretriangulated.Sanity

namespace CategoryTheory.Pretriangulated.Sanity

/-- The bottom cell of the mod `4` Moore spectrum has order `4`, not `2`: there is a
pretriangulated monoidal category (`K(Ab)`) with a mod `2²` Moore spectrum `C_4` such that
`2 · i ≠ 0` in `[𝟙, C_4]` (if `2 i = 0`, then `2 = 4a` in `π_0 𝟙 = ℤ`). This rules out a triangle of
`C_{pⁿ}` built on `p` instead of `pⁿ`, under which `p · i = 0` for every `n`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.3, opening sentence: `C_{pⁿ}` is
the cofiber of `pⁿ : 𝕊 → 𝕊`.
Catalogue: ht-def-mod-p-moore-spectrum. -/
theorem mooreSpectrum_two_zsmul_incl_ne_zero :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : MonoidalCategory C) (M : MooreSpectrum C 2 2), (2 : ℤ) • M.incl ≠ 0 := by
  refine ⟨PrepWitness.KAb, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, PrepWitness.mooreOf 2 2, ?_⟩
  generalize (PrepWitness.mooreOf 2 2 : MooreSpectrum PrepWitness.KAb 2 2) = M
  intro h0
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ M.distinguished ((2 : ℤ) • 𝟙 (𝟙_ PrepWitness.KAb))
    (by
      change ((2 : ℤ) • 𝟙 (𝟙_ PrepWitness.KAb)) ≫ M.incl = 0
      rw [Preadditive.zsmul_comp, Category.id_comp, h0])
  obtain ⟨a, rfl⟩ := PrepWitness.unit_endo_eq_zsmul g
  change _ = _ ≫ (((2 : ℕ) : ℤ) ^ 2 • 𝟙 (𝟙_ PrepWitness.KAb)) at hg
  rw [PrepWitness.zsmul_id_comp_zsmul_id] at hg
  have h1 : (2 - ((2 : ℕ) : ℤ) ^ 2 * a) • 𝟙 (𝟙_ PrepWitness.KAb) = 0 := by
    rw [sub_smul, ← hg, sub_self]
  have := PrepWitness.zsmul_unit_eq_zero h1
  omega

/-- The reduction `X/p = X ∧ C_p` depends on `X`: there is a pretriangulated monoidal category
(`K(Ab)`) with a non-zero mod `2` Moore spectrum `C_2` and a spectrum `X` (the zero complex) with
`X/2 = 0` (the tensor product of complexes is additive). This rules out reading `X/pⁿ` as `C_{pⁿ}`,
forgetting `X`, under which `X/p` is `C_p` for every `X`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.3, opening sentence:
`X/pⁿ = X ∧ C_{pⁿ}`.
Catalogue: ht-def-mod-p-moore-spectrum. -/
theorem mooreSpectrum_reduction_isZero_ne :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : MonoidalCategory C) (M : MooreSpectrum C 2 1) (X : C),
      IsZero (M.reduction X) ∧ ¬ IsZero M.obj := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := PrepWitness.Ch)
  refine ⟨PrepWitness.KAb, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, moore2_prepWitness, PrepWitness.Q.obj Z, ?_,
    moore2_prepWitness_not_isZero⟩
  have hZB : IsZero (Z ⊗ moore2_prepWitness.obj.as) := by
    rw [IsZero.iff_id_eq_zero]
    refine HomologicalComplex.hom_ext _ _ fun j => ?_
    refine HomologicalComplex.mapBifunctor.hom_ext fun i₁ i₂ _ => IsZero.eq_of_src ?_ _ _
    have h : IsZero (Z.X i₁) := (HomologicalComplex.eval _ _ i₁).map_isZero hZ
    change IsZero (Z.X i₁ ⊗ moore2_prepWitness.obj.as.X i₂)
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, h.eq_of_src (𝟙 _) 0,
      MonoidalPreadditive.zero_whiskerRight]
  exact (PrepWitness.Q.map_isZero hZB).of_iso (Functor.Monoidal.μIso
    (Localization.Monoidal.toMonoidalCategory PrepWitness.Q PrepWitness.hEq
      (Iso.refl (PrepWitness.Q.obj (𝟙_ PrepWitness.Ch)))) Z moore2_prepWitness.obj.as)

/-- The Moore tower starts at `C_{p⁰} = C_1` and its next level is `C_p`: there is a
pretriangulated monoidal category (`K(Ab)`) with a tower of mod `2ⁿ` Moore spectra whose level
`0` is zero and whose level `1` has an essential bottom cell. Rules out reading level `n` as a mod
`pⁿ⁺¹` Moore spectrum, under which a zero level `0` makes `p`, hence `p²`, invertible on the
unit, so that the bottom cell of level `1` vanishes.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.3; Schwede, Symmetric spectra,
p. 303: the tower `⋯ → C_{p²} → C_p`, `n ≥ 0` in the module's reading.
Catalogue: ht-def-p-completion. -/
theorem mooreTower_isZero_zero_incl_one_ne_zero :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : MonoidalCategory C) (T : MooreTower C 2),
      IsZero (T.moore 0).obj ∧ (T.moore 1).incl ≠ 0 :=
  ⟨PrepWitness.KAb, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, tower2_prepWitness,
    mooreTower_moore_zero_isZero tower2_prepWitness,
    PrepWitness.moore_incl_ne_zero (tower2_prepWitness.moore 1)⟩

/-- The completion map is non-zero at the first level: there is a pretriangulated monoidal
category with countable products (`K(Ab)`) and a `2`-completion `𝟙^_2` of the unit whose composite
`𝟙 → 𝟙^_2 → 𝟙/2` (the reduction, i.e. the bottom cell) is not zero. Rules out reading `X^_p` as the
fibre of `shift`, not of `1 - shift`, under which `X^_p → ∏ X/pⁿ --shift--> ∏ X/pⁿ` is zero, so
that the reduction `X → X/p = (X → X/p² → X/p)` through `X^_p` vanishes.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.3; Schwede, Symmetric spectra,
p. 303: `X^_p = holim_n X/pⁿ`.
Catalogue: ht-def-p-completion. -/
theorem pCompletion_η_π_one_ne_zero :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : MonoidalCategory C) (_ : HasProductsOfShape ℕ C) (T : MooreTower C 2) (X : C)
      (P : PCompletion T X), P.η ≫ P.toProd ≫ Pi.π (fun n => X ⊗ (T.moore n).obj) 1 ≠ 0 := by
  refine ⟨PrepWitness.KAb, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, tower2_prepWitness,
    𝟙_ PrepWitness.KAb, unitHat2_prepWitness, fun h0 => ?_⟩
  have h := pCompletion_η_π unitHat2_prepWitness 1
  rw [h0] at h
  apply PrepWitness.moore_incl_ne_zero (tower2_prepWitness.moore 1)
  have h' := congrArg (· ≫ (λ_ (tower2_prepWitness.moore 1).obj).hom) h
  simp only [zero_comp, Category.assoc, leftUnitor_naturality, ← unitors_inv_equal,
    Iso.inv_hom_id_assoc] at h'
  exact h'.symm

/-- Not every family `W → ∏ X/pⁿ` lifts to the homotopy limit: there is a pretriangulated
monoidal category with countable products (`K(Ab)`), a `2`-completion `𝟙^_2` of the unit and a
map `𝟙 → ∏ 𝟙/2ⁿ` (the bottom cell at level `1`, zero elsewhere: not compatible with the
reduction `𝟙/4 → 𝟙/2`) that does not factor through `𝟙^_2 → ∏ 𝟙/2ⁿ`. A definition reading `shift` as
the identity (the bonding maps forgotten) fails here: under it `1 - shift = 0` and every map into
`∏ X/pⁿ` lifts through `X^_p`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §0.3; Schwede, Symmetric spectra,
p. 303: `X^_p = holim_n X/pⁿ` along the reductions `X/pⁿ⁺¹ → X/pⁿ`.
Catalogue: ht-def-p-completion. -/
theorem pCompletion_exists_not_lift :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : MonoidalCategory C) (_ : HasProductsOfShape ℕ C) (T : MooreTower C 2) (X : C)
      (P : PCompletion T X) (W : C) (f : W ⟶ ∏ᶜ fun n => X ⊗ (T.moore n).obj),
      ¬ ∃ g : W ⟶ P.obj, f = g ≫ P.toProd := by
  refine ⟨PrepWitness.KAb, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, tower2_prepWitness,
    𝟙_ PrepWitness.KAb, unitHat2_prepWitness, 𝟙_ PrepWitness.KAb,
    Pi.lift fun m => (if m = 1 then 1 else 0 : ℤ) •
      ((ρ_ (𝟙_ PrepWitness.KAb)).inv ≫ 𝟙_ PrepWitness.KAb ◁ (tower2_prepWitness.moore m).incl),
    ?_⟩
  rintro ⟨g, hg⟩
  have h := congrArg (g ≫ ·) (pCompletion_toProd_compatible unitHat2_prepWitness 1)
  simp only [← Category.assoc] at h
  rw [← hg, Category.assoc, Pi.lift_π_assoc, Pi.lift_π, if_neg (by norm_num), if_pos rfl,
    zero_smul, zero_comp, one_smul] at h
  apply PrepWitness.moore_incl_ne_zero (tower2_prepWitness.moore 1)
  have h' := congrArg (· ≫ (λ_ (tower2_prepWitness.moore 1).obj).hom) h
  simp only [zero_comp, Category.assoc, leftUnitor_naturality, ← unitors_inv_equal,
    Iso.inv_hom_id_assoc] at h'
  exact h'.symm

end CategoryTheory.Pretriangulated.Sanity
