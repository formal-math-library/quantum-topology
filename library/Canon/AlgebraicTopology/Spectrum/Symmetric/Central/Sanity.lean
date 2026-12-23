import Canon.AlgebraicTopology.Spectrum.Symmetric.Central
import Canon.AlgebraicTopology.Spectrum.Symmetric.Bimodule.Latching
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.RingTheory.Flat.TorsionFree
import Canon.Models.FlatUnitSetting

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Simplicial OnePoint

universe w v u

namespace SSet.SymmetricSpectrum.Bimorphism.CentralSanity

variable {X Y Z : SSet.SymmetricSpectrum.{u}} (b : Bimorphism X Y Z) {d n : ℕ}
  (x : sphereLevel.{u} d ⟶ X.X n)

/-- `λ_x` is `Σₘ`-equivariant, `Σₘ` acting on `(shₙZ)ₘ = Z_{n+m}` through `1 + τ`.
Catalogue: ht-con-left-multiplication-by-an-unstable-class. -/
theorem leftMul_equivariant (m : ℕ) (τ : Equiv.Perm (Fin m)) :
    (sphereLevel.{u} d ◁ (Y.act m τ).hom) ≫ b.leftMul x m =
      b.leftMul x m ≫ (Z.act (n + m) (Equiv.Perm.blockSum n m (1, τ))).hom := by
  have h1 : (X.act n 1).hom = 𝟙 _ := by rw [map_one]; rfl
  have h2 : ∀ ρ : Equiv.Perm (Fin (n + m)), (finCongr (rfl : n + m = n + m)).permCongr ρ = ρ :=
    fun _ => Equiv.ext fun _ => rfl
  have h := b.equivariant n m (n + m) rfl 1 τ
  rw [h1, id_tensorHom, h2] at h
  simp only [Bimorphism.leftMul, Category.assoc]
  rw [whisker_exchange_assoc, h]

/-- `λ_x` commutes with the structure maps: `λ_x ∘ (S^d ∧ σ) = σ ∘ (λ_x ∧ S¹)`, so its levels
form a map of symmetric spectra `S^d ∧ Y → shₙZ`.
Catalogue: ht-con-left-multiplication-by-an-unstable-class. -/
theorem leftMul_σ (m : ℕ) :
    (sphereLevel.{u} d ◁ Y.σ m) ≫ b.leftMul x (m + 1) =
      (α_ _ _ _).inv ≫ (b.leftMul x m ▷ Δ[1]) ≫ Z.σ (n + m) := by
  simp only [Bimorphism.leftMul, comp_whiskerRight, Category.assoc]
  refine (whisker_exchange_assoc _ _ _).trans ?_
  refine (congrArg (fun g => x ▷ (Y.X m ⊗ Δ[1]) ≫ g) (b.σ_right n m)).trans ?_
  exact associator_inv_naturality_left_assoc _ _ _ _

/-- For a based `x`, `λ_x` sends the basepoint of `S^d` to the basepoint.
Catalogue: ht-con-left-multiplication-by-an-unstable-class. -/
theorem leftMul_base (p : 𝟙_ SSet.{u} ⟶ sphereLevel.{u} d) (hx : p ≫ x = X.base n) (m : ℕ) :
    (p ▷ Y.X m) ≫ b.leftMul x m = toUnit _ ≫ Z.base (n + m) := by
  rw [Bimorphism.leftMul, ← comp_whiskerRight_assoc, hx, b.base_left]

end SSet.SymmetricSpectrum.Bimorphism.CentralSanity

namespace SymmetricRingSpectrum.CentralSanity

variable (R : SymmetricRingSpectrum.{u})

/-- `χ_{a,b}` sends `i < a` to `i + b` and `i ≥ a` to `i - a`. -/
private lemma blockShuffle_val (a b : ℕ) (i : Fin (a + b)) :
    (Equiv.Perm.blockShuffle a b i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
  obtain ⟨i, hi⟩ := i
  simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]; exact Nat.add_comm b i
  · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]

/-- The same for `χ_{a,b}` transported to `Σₖ`. -/
private lemma blockShuffleTo_val (a b k : ℕ) (h : a + b = k) (i : Fin k) :
    (Equiv.Perm.blockShuffleTo a b k h i : ℕ) = if (i : ℕ) < a then i + b else i - a := by
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, finCongr_apply, finCongr_symm,
    Fin.val_cast, blockShuffle_val]

/-- `χ_{m,n} χ_{n,m} = 1`. -/
private lemma blockShuffleTo_mul (m n k : ℕ) (h : m + n = k) (h' : n + m = k) :
    Equiv.Perm.blockShuffleTo m n k h * Equiv.Perm.blockShuffleTo n m k h' = 1 := by
  refine Equiv.ext fun i => Fin.ext ?_
  rw [Equiv.Perm.mul_apply, blockShuffleTo_val, blockShuffleTo_val, Equiv.Perm.one_apply]
  have := i.isLt
  split_ifs <;> omega

/-- Test (`n = 1`): the unit `ι₁ : S¹ → R₁` is central.
Catalogue: ht-def-central-element-of-a-ring. -/
theorem isCentral_ι₁ : R.IsCentral R.ι₁ := fun m a y => R.μ_central m y a

/-- Test (`n = 0`): the unit `ι₀ : S⁰ → R₀` is central.
Catalogue: ht-def-central-element-of-a-ring. -/
theorem isCentral_ι₀ : R.IsCentral R.ι₀ := by
  intro m a y
  have hχ : Equiv.Perm.blockShuffle m 0 = 1 := Equiv.ext fun i => Fin.ext (by
    rw [blockShuffle_val, if_pos (show (i : ℕ) < m from i.isLt), Equiv.Perm.one_apply,
      Nat.add_zero])
  rw [hχ, map_one, Homeomorph.one_apply]
  induction a using OnePoint.rec with
  | infty => rw [R.ι₀_infty, R.μ_base_right, R.μ_base_left]
  | coe a =>
    rw [Subsingleton.elim a 0]
    exact (R.μ_unit_right m y).trans (R.μ_unit_left m y).symm

/-- Degenerate case: the constant map at the basepoint of `Rₙ` is central.
Catalogue: ht-def-central-element-of-a-ring. -/
theorem isCentral_const {K : Type*} [TopologicalSpace K] (n : ℕ) :
    R.IsCentral (ContinuousMap.const K (R.base n)) := by
  intro m a y
  simp only [ContinuousMap.const_apply]
  rw [R.μ_base_right, R.act_base, R.μ_base_left]

/-- For `M = R` (the left module `R`, a right `R^op`-module), `λ_x(t, y) = µₙ,ₘ(x t, y)`.
Catalogue: ht-con-left-multiplication-by-a-ring-element-on-a-module-internal-a. -/
theorem leftMulLevel_self {d n : ℕ} (x : C(sphere d, R.R n)) (m : ℕ) (t : sphere d)
    (y : R.R m) : R.leftMulLevel R.op.toRightModule x m (n + m) rfl t y =
      R.μ n m (n + m) rfl (x t) y := by
  have hmul : ∀ (a b : Equiv.Perm (Fin (n + m))) (z : R.R (n + m)),
      R.act (n + m) a (R.act (n + m) b z) = R.act (n + m) (a * b) z :=
    fun a b z => by rw [map_mul, Homeomorph.mul_apply]
  show R.act (n + m) (Equiv.Perm.blockShuffleTo m n (n + m) _)
    (R.act (n + m) (Equiv.Perm.blockShuffleTo n m (n + m) _) (R.μ n m (n + m) _ (x t) y)) = _
  rw [hmul, blockShuffleTo_mul, map_one, Homeomorph.one_apply]

/-- Degenerate case `n = 0`: left multiplication by the unit `ι₀` at the non-base point of `S⁰`
is the identity of `Mₘ`.
Catalogue: ht-con-left-multiplication-by-a-ring-element-on-a-module-internal-a. -/
theorem leftMulLevel_unit (M : R.op.RightModule) (m : ℕ) (y : M.M m) :
    R.leftMulLevel M R.ι₀ m m (Nat.zero_add m) ((0 : Fin 0 → ℝ) : sphere 0) y = y := by
  have hχ : Equiv.Perm.blockShuffleTo m 0 m ((Nat.add_comm m 0).trans (Nat.zero_add m)) = 1 :=
    Equiv.ext fun i => Fin.ext (by
      rw [blockShuffleTo_val, if_pos i.isLt, Equiv.Perm.one_apply, Nat.add_zero])
  show M.act m _ (M.α m 0 m _ y (R.ι₀ _)) = y
  rw [hχ, map_one, Homeomorph.one_apply]
  exact M.α_unit m y

/-- `λ_x` sends the basepoint of `Mₘ` to the basepoint.
Catalogue: ht-con-left-multiplication-by-a-ring-element-on-a-module-internal-a. -/
theorem leftMulLevel_base (M : R.op.RightModule) {d n : ℕ} (x : C(sphere d, R.R n))
    (m k : ℕ) (h : n + m = k) (t : sphere d) :
    R.leftMulLevel M x m k h t (M.base m) = M.base k := by
  exact (congrArg (M.act k _) (M.α_base_left m n k _ (x t))).trans (M.act_base k _)

/-- Alias: `λ_x(t, y)` is the left action `x t · y` of `Bimodule.Latching` (`LeftModule.smul`).
Catalogue: ht-con-left-multiplication-by-a-ring-element-on-a-module-internal-a. -/
theorem leftMulLevel_eq_smul (M : R.LeftModule) {d n : ℕ} (x : C(sphere d, R.R n)) (m : ℕ)
    (t : sphere d) (y : M.M m) :
    R.leftMulLevel M x m (n + m) rfl t y = SymmetricRingSpectrum.LeftModule.smul M (x t) y :=
  rfl

end SymmetricRingSpectrum.CentralSanity

namespace CategoryTheory.ModObj.CentralSanity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {R : C} [MonObj R] (M : C)
  [ModObj R M]

/-- Multiplication by the unit `η : 𝟙 → R` is the unitor `𝟙 ∧ M ≅ M`.
Catalogue: ht-con-left-multiplication-by-a-ring-element-on-a-module-internal-a. -/
theorem leftMul_one : ModObj.leftMul M η[R] = (λ_ M).hom := ModObj.one_smul (M := R) M

/-- `λ̂_{x·y} = λ̂_x ∘ (F ∧ λ̂_y)`: the product `(x ∧ y) ≫ µ` acts by `y` first, then `x`.
Catalogue: ht-con-left-multiplication-by-a-ring-element-on-a-module-internal-a. -/
theorem leftMul_mul {F G : C} (x : F ⟶ R) (y : G ⟶ R) :
    ModObj.leftMul M ((x ⊗ₘ y) ≫ μ[R]) =
      (α_ F G M).hom ≫ (F ◁ ModObj.leftMul M y) ≫ ModObj.leftMul M x := by
  have hm : (μ[R] ▷ M) ≫ (ModObj.smul (M := R) (X := M) : R ⊗ M ⟶ M) =
      (α_ R R M).hom ≫ (R ◁ (ModObj.smul (M := R) (X := M) : R ⊗ M ⟶ M)) ≫
        (ModObj.smul (M := R) (X := M) : R ⊗ M ⟶ M) :=
    ModObj.mul_smul (M := R) M
  simp only [ModObj.leftMul, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [hm, tensorHom_def']
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, associator_naturality_middle_assoc]
  simp only [whisker_exchange_assoc]

end CategoryTheory.ModObj.CentralSanity

namespace SymmetricSpectrum.HomotopySetting.CentralSanity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (S : HomotopySetting.{w} C)
  {R : C} [MonObj R] (M : C) [ModObj R M]

/-- Exactness at `M`: a naive class of `M` dying in `M/x` is a multiple `λ̂_x(v)`.
Catalogue: ht-con-killing-a-homotopy-class-on-a-module-mapping-cone-of-left-mu. -/
theorem exists_of_quotientByMulIncl {F : C} (x : F ⟶ R) (k : ℤ) (w : (S.naive k).obj M)
    (hw : (S.naive k).map (S.quotientByMulIncl M x) w = 0) :
    ∃ v, (S.naive k).map (ModObj.leftMul M x) v = w := by
  have h := (S.exact_naive_cone k (ModObj.leftMul M x)).exact 0
  rw [ShortComplex.ab_exact_iff] at h
  exact h w hw

/-- Degenerate case: killing the unit `η` kills everything, `M → M/1` is zero on `π̂_k`.
Catalogue: ht-con-killing-a-homotopy-class-on-a-module-mapping-cone-of-left-mu. -/
theorem naive_quotientByMulIncl_one (k : ℤ) :
    (S.naive k).map (S.quotientByMulIncl M η[R]) = 0 := by
  exact ((S.exact_naive_cone k (ModObj.leftMul M η[R])).exact 0).epi_f_iff.1 (by
    change Epi ((S.naive k).map (ModObj.leftMul M η[R]))
    rw [CategoryTheory.ModObj.CentralSanity.leftMul_one]
    infer_instance)

/-- Test, surjectivity half (naive form): if `S¹ ∧ λ̂_x` is injective on `π̂_k`, then every
naive class of `M/x` comes from `M`.
Catalogue: ht-con-killing-a-homotopy-class-on-a-module-mapping-cone-of-left-mu. -/
theorem surjective_quotientByMulIncl {F : C} (x : F ⟶ R) (k : ℤ)
    (hinj : Function.Injective ((S.naive k).map (S.susp.map (ModObj.leftMul M x)))) :
    Function.Surjective ((S.naive k).map (S.quotientByMulIncl M x)) := by
  have h := S.exact_naive_cone k (ModObj.leftMul M x)
  have h1 := h.exact 1
  rw [ShortComplex.ab_exact_iff] at h1
  intro w
  refine h1 w (hinj ?_)
  have hz : (S.naive k).map (S.coneProj.app (Arrow.mk (ModObj.leftMul M x))) ≫
      (S.naive k).map (S.susp.map (ModObj.leftMul M x)) = 0 := h.toIsComplex.zero 2
  have h2 := ConcreteCategory.congr_hom hz w
  rw [ConcreteCategory.comp_apply] at h2
  exact h2.trans (map_zero _).symm

/-- Exactness at `M` for Remark 6.40: a naive class dying in `C(g̃)` is in the image of `g̃`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem exists_of_killingIncl {IsFlat : C → Prop} (r : S.FlatUnitReplacement IsFlat R) (k : ℤ)
    (w : (S.naive k).obj M) (hw : (S.naive k).map (r.killingIncl M) w = 0) :
    ∃ v, (S.naive k).map (ModObj.leftMul M r.g) v = w := by
  have h := (S.exact_naive_cone k (ModObj.leftMul M r.g)).exact 0
  rw [ShortComplex.ab_exact_iff] at h
  exact h w hw

/-- Degenerate case: if the unit is flat, `(𝟙, id, η)` is a replacement (of `1 ∈ π₀R`), and
killing it kills everything.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem naive_killingIncl_unit {IsFlat : C → Prop} (hflat : IsFlat (𝟙_ C)) (k : ℤ) :
    (S.naive k).map (FlatUnitReplacement.killingIncl (S := S)
      ⟨𝟙_ C, hflat, 𝟙 _, S.stableEquivalence_of_isIso_naive _ fun j => by
        rw [CategoryTheory.Functor.map_id]; infer_instance, η[R]⟩ M) = 0 :=
  naive_quotientByMulIncl_one S M k

/-- Degenerate case: if the unit is flat, the identity replacement `(𝟙, id, η)` represents the
unit class `η_*(1) ∈ π₀R`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem represents_unit {IsFlat : C → Prop} (hflat : IsFlat (𝟙_ C)) (e : S.sphere ≅ 𝟙_ C) :
    FlatUnitReplacement.Represents (S := S)
      ⟨𝟙_ C, hflat, 𝟙 _, S.stableEquivalence_of_isIso_naive _ fun j => by
        rw [CategoryTheory.Functor.map_id]; infer_instance, η[R]⟩ e
      ((S.trueHomotopy 0).map η[R] ((S.trueHomotopy 0).map e.hom S.sphereFundamentalClass)) :=
  ⟨_, by rw [CategoryTheory.Functor.map_id]; rfl, rfl⟩

end SymmetricSpectrum.HomotopySetting.CentralSanity

namespace SymmetricSpectrum.HomotopySetting.CentralSanity

open Limits

/-- A composable sequence of trivial groups is exact. -/
theorem exact_of_forall_isZero {n : ℕ} (T : ComposableArrows AddCommGrpCat.{0} n)
    (h : ∀ i, IsZero (T.obj i)) : T.Exact :=
  ⟨⟨fun _ _ => (h _).eq_of_src _ _⟩, fun _ _ => ShortComplex.exact_of_isZero_X₂ _ (h _)⟩

/-- The trivial group. -/
abbrev pointGrp : AddCommGrpCat.{0} := AddCommGrpCat.of PUnit

/-- The trivial group is a zero object. -/
theorem pointGrp_isZero : IsZero pointGrp :=
  @AddCommGrpCat.isZero_of_subsingleton pointGrp (inferInstanceAs (Subsingleton PUnit))

/-- The unique morphism between two objects of the one-object category. -/
def pointHom (X Y : Discrete PUnit.{1}) : X ⟶ Y := ⟨⟨Subsingleton.elim _ _⟩⟩

/-- The point setting on the one-object monoidal category `Discrete PUnit`: every naive
group trivial, every map a stable equivalence, every object an Ω-spectrum, `Q`, `S¹ ∧ −`, `Ω`
the identity. No symmetric spectra are involved. -/
def pointSetting : HomotopySetting.{0} (Discrete PUnit.{1}) where
  naive _ := (Functor.const _).obj pointGrp
  stableEquivalence := ⊤
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive _ _ := trivial
  Q := 𝟭 _
  «η» := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η _ := trivial
  stableEquivalence_Q _ _ := trivial
  isIso_naive _ _ _ _ _ _ _ := inferInstanceAs (IsIso (𝟙 pointGrp))
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  stableEquivalence_susp _ _ := trivial
  stableEquivalence_loop _ _ := trivial
  stableEquivalence_unit _ := trivial
  isOmegaSpectrum_loop h := h
  naiveSusp _ := 𝟙 _
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app _ _ := rfl
  free _ _ := ⟨PUnit.unit⟩
  freeClass _ _ _ _ := (PUnit.unit : PUnit)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective _ _ _ _ _ := ⟨pointHom _ _, Subsingleton.elim (α := PUnit) _ _⟩
  sphere := ⟨PUnit.unit⟩
  sphereIso := Iso.refl _
  fiber := Arrow.leftFunc
  fiberIncl := { app := fun _ => pointHom _ _ }
  fiberProj := 𝟙 _
  exact_naive_fiber _ _ _ _ := exact_of_forall_isZero _ fun i => by
    fin_cases i <;> exact pointGrp_isZero
  stableEquivalence_fiber_map _ _ _ := trivial
  isOmegaSpectrum_fiber _ _ := trivial
  cone := Arrow.rightFunc
  coneIncl := 𝟙 _
  coneProj := { app := fun _ => pointHom _ _ }
  exact_naive_cone _ _ _ _ := exact_of_forall_isZero _ fun i => by
    fin_cases i <;> exact pointGrp_isZero
  stableEquivalence_cone_map _ _ _ := trivial
  fiberToLoopCone := { app := fun _ => pointHom _ _ }
  stableEquivalence_fiberToLoopCone _ := trivial
  map_fiberIncl_comp_fiberToLoopCone _ _ :=
    AddCommGrpCat.ext fun _ => Subsingleton.elim (α := PUnit) _ _
  map_fiberToLoopCone_comp_loop_map_coneProj _ _ := rfl

/-- Degenerate witness: the point replacement `(∗, id, id)` of the unit of `Discrete PUnit` in
`pointSetting`, every object counted flat and `R` the point.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
def pointFlatUnitReplacement :
    FlatUnitReplacement pointSetting (fun _ => True) (⟨PUnit.unit⟩ : Discrete PUnit.{1}) where
  Z := ⟨PUnit.unit⟩
  isFlat := trivial
  f := pointHom _ _
  stableEquivalence_f := trivial
  g := pointHom _ _

end SymmetricSpectrum.HomotopySetting.CentralSanity

noncomputable section

namespace SymmetricSpectrum.HomotopySetting.CentralSanity

open Limits

/-- `ℚ[T]`-modules. -/
abbrev QTMod : Type 1 := ModuleCat.{0} (Polynomial ℚ)

/-- `ker f × coker f`, the fibre and the cone of `f`. -/
def qtTri {X Y : QTMod} (f : X ⟶ Y) : QTMod :=
  ModuleCat.of (Polynomial ℚ) (LinearMap.ker f.hom × (Y ⧸ LinearMap.range f.hom))

/-- The projection `ker f × coker f → X`. -/
def qtTriProj {X Y : QTMod} (f : X ⟶ Y) : qtTri f ⟶ X :=
  ModuleCat.ofHom ((LinearMap.ker f.hom).subtype.comp (LinearMap.fst (Polynomial ℚ) _ _))

/-- The inclusion `Y → coker f → ker f × coker f`. -/
def qtTriIncl {X Y : QTMod} (f : X ⟶ Y) : Y ⟶ qtTri f :=
  ModuleCat.ofHom ((LinearMap.inr (Polynomial ℚ) _ _).comp (LinearMap.range f.hom).mkQ)

/-- The naive groups, the underlying abelian group. -/
abbrev qtUnd : QTMod ⥤ AddCommGrpCat.{0} := forget₂ (ModuleCat.{0} (Polynomial ℚ)) AddCommGrpCat.{0}

/-- Elementwise criterion for exactness of `A → B → D` in `AddCommGrpCat`. -/
theorem exact_mk₂_of_forall {A B D : AddCommGrpCat.{0}} (a : A ⟶ B) (b : B ⟶ D)
    (w : ∀ x, b (a x) = 0) (h : ∀ y, b y = 0 → ∃ x, a x = y) :
    (ComposableArrows.mk₂ a b).Exact :=
  ComposableArrows.exact₂_mk _ (AddCommGrpCat.ext w) ((ShortComplex.ab_exact_iff _).2 h)

/-- Four arrows are exact when each consecutive pair is. -/
theorem exact_mk₄_of_mk₂ {A₀ A₁ A₂ A₃ A₄ : AddCommGrpCat.{0}} (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂)
    (c : A₂ ⟶ A₃) (d : A₃ ⟶ A₄) (h₁ : (ComposableArrows.mk₂ a b).Exact)
    (h₂ : (ComposableArrows.mk₂ b c).Exact) (h₃ : (ComposableArrows.mk₂ c d).Exact) :
    (ComposableArrows.mk₄ a b c d).Exact :=
  ComposableArrows.exact_of_δ₀ h₁ (ComposableArrows.exact_of_δ₀ h₂ h₃)

/-- `ker f × coker f → X → Y` is exact. -/
theorem exact_qtTriProj {X Y : QTMod} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (qtUnd.map (qtTriProj f)) (qtUnd.map f)).Exact :=
  exact_mk₂_of_forall _ _ (fun x => x.1.2)
    (fun y hy => ⟨(⟨y, LinearMap.mem_ker.2 hy⟩, 0), rfl⟩)

/-- `X → Y → ker f × coker f` is exact. -/
theorem exact_qtTriIncl {X Y : QTMod} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (qtUnd.map f) (qtUnd.map (qtTriIncl f))).Exact :=
  exact_mk₂_of_forall _ _ (fun x => Prod.ext rfl ((Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))
    (fun _ hy => (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hy))

/-- `Y → ker f × coker f → X` is exact. -/
theorem exact_qtTriIncl_qtTriProj {X Y : QTMod} (f : X ⟶ Y) :
    (ComposableArrows.mk₂ (qtUnd.map (qtTriIncl f)) (qtUnd.map (qtTriProj f))).Exact :=
  exact_mk₂_of_forall _ _ (fun _ => rfl) (fun z hz => by
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ z.2
    exact ⟨y, Prod.ext (Subtype.ext hz.symm) hy⟩)

/-- The map `coker f → coker g` induced by a commutative square `f ⟶ g`. -/
def qtCokMap {f g : Arrow QTMod} (φ : f ⟶ g) :
    (f.right ⧸ LinearMap.range f.hom.hom) →ₗ[Polynomial ℚ]
      (g.right ⧸ LinearMap.range g.hom.hom) :=
  (LinearMap.range f.hom.hom).mapQ _ φ.right.hom fun _ ⟨x, hx⟩ =>
    ⟨φ.left x, by
      rw [← hx, ← ConcreteCategory.comp_apply, Arrow.w, ConcreteCategory.comp_apply]⟩

/-- The map `ker f × coker f → ker g × coker g` induced by a square `f ⟶ g`. -/
def qtTriMap {f g : Arrow QTMod} (φ : f ⟶ g) : qtTri f.hom ⟶ qtTri g.hom :=
  ModuleCat.ofHom (LinearMap.prodMap
    ((φ.left.hom.comp (LinearMap.ker f.hom.hom).subtype).codRestrict (LinearMap.ker g.hom.hom)
      fun x => by
        change g.hom (φ.left x.1) = 0
        rw [← ConcreteCategory.comp_apply, Arrow.w, ConcreteCategory.comp_apply, x.2, map_zero])
    (qtCokMap φ))

/-- `ker f × coker f` as a functor on arrows. -/
def qtTriFunctor : Arrow QTMod ⥤ QTMod where
  obj f := qtTri f.hom
  map φ := qtTriMap φ
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y⟩ => by
    induction y using Submodule.Quotient.induction_on
    rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y⟩ => by
    induction y using Submodule.Quotient.induction_on
    rfl)

/-- The inclusion `Y → ker f × coker f`, natural in `f`. -/
def qtTriInclTrans : Arrow.rightFunc ⟶ qtTriFunctor where
  app f := qtTriIncl f.hom
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ =>
    Prod.ext (Subtype.ext (map_zero _).symm) rfl)

/-- The projection `ker f × coker f → X`, natural in `f`. -/
def qtTriProjTrans : qtTriFunctor ⟶ Arrow.leftFunc where
  app f := qtTriProj f.hom
  naturality _ _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- `id × (−id)` on `ker f × coker f`, the comparison `F(f) → Ω C(f)`. -/
def qtNegCoker (f : Arrow QTMod) : qtTri f.hom ⟶ qtTri f.hom :=
  ModuleCat.ofHom (LinearMap.prodMap LinearMap.id (-LinearMap.id))

/-- `qtNegCoker` is an involution. -/
theorem qtNegCoker_qtNegCoker (f : Arrow QTMod) : qtNegCoker f ≫ qtNegCoker f = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext rfl (neg_neg _))

/-- `qtNegCoker` as a natural transformation `F(f) → Ω C(f)` (with `Ω = 𝟭`). -/
def qtNegCokerTrans : qtTriFunctor ⟶ qtTriFunctor ⋙ 𝟭 _ where
  app := qtNegCoker
  naturality _ _ φ := ModuleCat.hom_ext (LinearMap.ext fun p => Prod.ext rfl
    (show -qtCokMap φ p.2 = qtCokMap φ (-p.2) from (map_neg _ _).symm))

/-- The algebraic setting on `ℚ[T]`-modules (see the section doc). -/
def qtSetting : HomotopySetting.{0} QTMod where
  naive _ := qtUnd
  stableEquivalence := MorphismProperty.isomorphisms _
  IsOmegaSpectrum _ := True
  hasTwoOutOfThreeProperty := inferInstance
  stableEquivalence_of_isIso_naive f h :=
    (have := h 0; isIso_of_reflects_iso f qtUnd : IsIso f)
  Q := 𝟭 _
  «η» := 𝟙 _
  isOmegaSpectrum_Q _ := trivial
  stableEquivalence_η X := (inferInstance : IsIso (𝟙 X))
  stableEquivalence_Q _ hf := hf
  isIso_naive _ _ _ f hf _ _ := (have : IsIso f := hf; inferInstance : IsIso (qtUnd.map f))
  susp := 𝟭 _
  loop := 𝟭 _
  adj := Adjunction.id
  stableEquivalence_susp _ hf := hf
  stableEquivalence_loop _ hf := hf
  stableEquivalence_unit X := (inferInstance : IsIso (𝟙 X))
  isOmegaSpectrum_loop _ := trivial
  naiveSusp _ := 𝟙 _
  naiveLoop _ := Iso.refl _
  naiveSusp_comp_naiveLoop_inv_app _ X := by
    change 𝟙 _ ≫ 𝟙 _ = qtUnd.map (𝟙 X)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  free _ _ := 𝟙_ QTMod
  freeClass _ _ _ f := f.hom (1 : Polynomial ℚ)
  freeClass_comp _ _ _ _ _ _ := rfl
  freeClass_surjective _ _ X _ x :=
    ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton (Polynomial ℚ) X x),
      one_smul (Polynomial ℚ) (show X from x)⟩
  sphere := 𝟙_ QTMod
  sphereIso := Iso.refl _
  fiber := qtTriFunctor
  fiberIncl := qtTriInclTrans
  fiberProj := qtTriProjTrans
  exact_naive_fiber _ _ _ f := exact_mk₄_of_mk₂ _ _ _ _ (exact_qtTriProj f)
    (exact_qtTriIncl f) (exact_qtTriIncl_qtTriProj f)
  stableEquivalence_fiber_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (qtTriFunctor.map φ))
  isOmegaSpectrum_fiber _ _ := trivial
  cone := qtTriFunctor
  coneIncl := qtTriInclTrans
  coneProj := qtTriProjTrans
  exact_naive_cone _ _ _ f := exact_mk₄_of_mk₂ _ _ _ _ (exact_qtTriIncl f)
    (exact_qtTriIncl_qtTriProj f) (exact_qtTriProj f)
  stableEquivalence_cone_map φ hl hr := by
    have : IsIso φ.left := hl
    have : IsIso φ.right := hr
    have := Arrow.isIso_of_isIso_left_of_isIso_right φ
    exact (inferInstance : IsIso (qtTriFunctor.map φ))
  fiberToLoopCone := qtNegCokerTrans
  stableEquivalence_fiberToLoopCone f :=
    (⟨qtNegCoker f, qtNegCoker_qtNegCoker f, qtNegCoker_qtNegCoker f⟩ : IsIso (qtNegCoker f))
  map_fiberIncl_comp_fiberToLoopCone _ _ :=
    AddCommGrpCat.ext fun _ => Prod.ext (Subtype.ext neg_zero.symm) rfl
  map_fiberToLoopCone_comp_loop_map_coneProj _ _ := AddCommGrpCat.ext fun _ => rfl

/-- The ring `R = 𝕊 = ℚ[T]` as a module over itself. -/
abbrev qtRing : QTMod := ModuleCat.of (Polynomial ℚ) (AlgCat.of (Polynomial ℚ) (Polynomial ℚ))

/-- `ℚ[T]` is a monoid object of `(ModuleCat ℚ[T], ⊗)`. -/
instance : MonObj qtRing := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj _

/-- Flatness in the model, flat as a `ℚ[T]`-module. -/
def IsFlatQT (M : QTMod) : Prop := Module.Flat (Polynomial ℚ) M

/-- The flatness predicate of the model excludes an object: `ℚ[T]/(T)` is not flat.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem not_isFlatQT_quotient_T :
    ¬ IsFlatQT (ModuleCat.of (Polynomial ℚ)
      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})) := fun h => by
  have : Module.Flat (Polynomial ℚ)
      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) := h
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})
    (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℚ) ≠ 0))
  have h1 : (Polynomial.X : Polynomial ℚ) •
      (1 : Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) =
      (Polynomial.X : Polynomial ℚ) • 0 := by
    rw [smul_zero, ← map_one (Ideal.Quotient.mk _), ← Ideal.Quotient.mk_eq_mk,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, _root_.mul_one, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self _
  have h2 := hreg h1
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
    ← Ideal.eq_top_iff_one, Ideal.span_singleton_eq_top] at h2
  exact Polynomial.not_isUnit_X h2

/-- `f = −1 : 𝕊 → 𝕊`. -/
def qtNegOne : 𝟙_ QTMod ⟶ 𝟙_ QTMod := ModuleCat.ofHom (-LinearMap.id)

/-- `f = −1` is an involution. -/
theorem qtNegOne_qtNegOne : qtNegOne ≫ qtNegOne = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun z => neg_neg (show Polynomial ℚ from z))

/-- `g : 𝕊 → R`, `1 ↦ −T`. -/
def qtNegT : 𝟙_ QTMod ⟶ qtRing :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton (Polynomial ℚ) _ (-Polynomial.X))

/-- Degenerate witness: the replacement `(𝕊, −1, g)` of the unit in the algebraic setting on
`ℚ[T]`-modules, `𝕊 = ℚ[T]` flat, `f = −1 : 𝕊 → 𝕊` and `g : 𝕊 → R = ℚ[T]`, `1 ↦ −T`; it
represents `x = g_*(f_*⁻¹(1)) = T ∈ π₀R`. Stable equivalences are the isomorphisms there, so `f`
is an automorphism and the term is the identity replacement `(𝕊, id, −g)` up to isomorphism.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
def flatUnitReplacementNegT : qtSetting.FlatUnitReplacement IsFlatQT qtRing where
  Z := 𝟙_ QTMod
  isFlat := Module.Flat.self
  f := qtNegOne
  stableEquivalence_f := (⟨qtNegOne, qtNegOne_qtNegOne, qtNegOne_qtNegOne⟩ : IsIso qtNegOne)
  g := qtNegT

/-- The map `f` of the degenerate witness is not an identity.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem flatUnitReplacementNegT_f_ne_id : flatUnitReplacementNegT.f ≠ 𝟙 _ := fun h => by
  have h1 : (-1 : Polynomial ℚ) = 1 :=
    congrArg (fun φ : 𝟙_ QTMod ⟶ 𝟙_ QTMod => φ.hom (1 : Polynomial ℚ)) h
  have h2 := congrArg (Polynomial.eval (0 : ℚ)) h1
  norm_num at h2

/-- The sphere `𝕊 = ℚ[T]` of the model is the monoidal unit. -/
def qtSphereIso : qtSetting.sphere ≅ 𝟙_ QTMod := Iso.refl _

/-- A polynomial as a class in `π₀R = ℚ[T]`. -/
def qtClass (p : Polynomial ℚ) : (qtSetting.trueHomotopy 0).obj qtRing := p

/-- The degenerate witness represents `T ∈ π₀R`: `f_*(−1) = 1` and `g_*(−1) = T`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem flatUnitReplacementNegT_represents :
    flatUnitReplacementNegT.Represents qtSphereIso (qtClass Polynomial.X) := by
  refine ⟨(-1 : Polynomial ℚ), (neg_neg (1 : Polynomial ℚ) : _), ?_⟩
  change (-1 : Polynomial ℚ) • (-Polynomial.X : Polynomial ℚ) = Polynomial.X
  rw [neg_one_smul, neg_neg]

/-- The degenerate witness does not represent `−T`: the class is read through `f_*⁻¹`, not at
`1 ∈ π₀Z`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem not_flatUnitReplacementNegT_represents_neg :
    ¬ flatUnitReplacementNegT.Represents qtSphereIso (qtClass (-Polynomial.X)) := by
  have key : ∀ z : Polynomial ℚ, -z = 1 → z • (-Polynomial.X : Polynomial ℚ) = -Polynomial.X →
      False := fun z h1 h2 => by
    rw [neg_eq_iff_eq_neg.1 h1, neg_one_smul, neg_neg] at h2
    exact Polynomial.X_ne_zero (self_eq_neg.1 h2)
  rintro ⟨z, hf, hg⟩
  exact key z hf hg

open Canon.Models.FlatUnitSetting in
/-- `g : 𝕊 → R = ℚ[T]`, `1 ↦ 1`, the unit of `R`. -/
def awayUnitG : U ⟶ qtRing := ModuleCat.ofHom (LinearMap.toSpanSingleton (Polynomial ℚ) _ 1)

/-- The element `1 ∈ R = ℚ[T]`. -/
def awayRingOne : qtRing := (1 : Polynomial ℚ)

/-- The class `T⁻¹ = 1/T ∈ π₀R = ℚ[T, T⁻¹]` of the model. -/
def awayInvTClass : (Canon.Models.FlatUnitSetting.awaySetting.trueHomotopy 0).obj qtRing :=
  Canon.Models.FlatUnitSetting.classInv qtRing awayRingOne

/-- Algebraic analogue, not a model in symmetric spectra and not an example of the source, of
the assertion of Schwede, Symmetric spectra, Remark 6.40 (printed p. 127; stated with a
reference, no proof, no example), on killing an arbitrary true homotopy class of a ring spectrum
`R` by means of a flat replacement `(Z, f, g)`, with `Z` flat, `f : Z → 𝕊` a stable equivalence
and `g : Z → R`.
In the setting where the true groups invert `T`, the replacement `(Z, f, g) = (𝕊, T · −, 1)`
with `Z = 𝕊 = ℚ[T]` the unit (flat by `Module.Flat.self`; flatness is not tested at this term),
`f = T · − : Z → 𝕊` a stable equivalence that is not an isomorphism, and `g : Z → R = ℚ[T]`
`1 ↦ 1`; `x = T⁻¹` is a unit of `π₀R`, so `killing` at this term is `M/1` (argued, not
proved here). Collapsed at this term: `Z` is the unit object, flat by `Module.Flat.self`; in this
setting `f ⊗ M` becomes invertible after localisation for every `Z`, so flatness does no work
(argued, not proved here); `g` is the unit of `R`, so the class `T⁻¹` is a unit of `π₀R`. On `π₀`,
`f_*` is multiplication by `T` on `ℚ[T, T⁻¹]`, so `f_*⁻¹(1) = T⁻¹`, and the represented class is
described through the comparison map `c : π̂₀R = ℚ[T] → π₀R = ℚ[T, T⁻¹]`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
def flatUnitReplacementInvT :
    Canon.Models.FlatUnitSetting.awaySetting.FlatUnitReplacement IsFlatQT qtRing where
  Z := Canon.Models.FlatUnitSetting.U
  isFlat := Module.Flat.self
  f := Canon.Models.FlatUnitSetting.fT
  stableEquivalence_f := Canon.Models.FlatUnitSetting.stableEquivalence_fT
  g := awayUnitG

/-- `f` is multiplication by `T` on `Z = 𝕊 = ℚ[T]`, `p ↦ p T`. -/
theorem flatUnitReplacementInvT_f_apply (p : Polynomial ℚ) :
    flatUnitReplacementInvT.f.hom p = p * Polynomial.X :=
  Canon.Models.FlatUnitSetting.fT_apply p

/-- The map `f` of the term is not an isomorphism (that it is a stable equivalence is the field
`stableEquivalence_f`).
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem flatUnitReplacementInvT_f_not_isIso : ¬ IsIso flatUnitReplacementInvT.f :=
  Canon.Models.FlatUnitSetting.not_isIso_fT

/-- `R = ℚ[T]` has no `T`-power torsion. -/
theorem awayRing_regular (n : ℕ) (r : qtRing) (h : (Polynomial.X : Polynomial ℚ) ^ n • r = 0) :
    r = 0 := by
  have h' : (Polynomial.X ^ n : Polynomial ℚ) * (show Polynomial ℚ from r) = 0 := h
  exact (mul_eq_zero.1 h').resolve_left (pow_ne_zero n Polynomial.X_ne_zero)

/-- `1 ∈ R = ℚ[T]` is not a multiple of `T`. -/
theorem awayRing_one_not_mul (r : qtRing) :
    (Polynomial.X : Polynomial ℚ) • r ≠ awayRingOne := fun h => by
  have h' : (Polynomial.X : Polynomial ℚ) * (show Polynomial ℚ from r) = 1 := h
  exact Polynomial.not_isUnit_X ⟨⟨_, _, h', (mul_comm _ _).trans h'⟩, rfl⟩

/-- The class `T⁻¹` is not in the image of the comparison `c : π̂₀R → π₀R`: Example 6.39 cannot
kill it, which is what the replacement is for.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem awayInvTClass_not_mem_range (r : qtRing) :
    (Canon.Models.FlatUnitSetting.awaySetting.comparison 0).app qtRing r ≠ awayInvTClass :=
  Canon.Models.FlatUnitSetting.comparison_ne qtRing awayRing_regular awayRingOne
    awayRing_one_not_mul r

/-- The defining equation of Remark 6.40 at the term, for the one class `x = T⁻¹ ∈ π₀R`: some
`z` has `f_* z = 1` and `g_* z = x`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem flatUnitReplacementInvT_represents :
    flatUnitReplacementInvT.Represents (Iso.refl _) awayInvTClass := by
  refine ⟨Canon.Models.FlatUnitSetting.zInv, Canon.Models.FlatUnitSetting.fT_zInv, ?_⟩
  refine (Canon.Models.FlatUnitSetting.map_zInv qtRing awayUnitG).trans ?_
  exact congrArg (Canon.Models.FlatUnitSetting.classInv qtRing)
    (one_smul (Polynomial ℚ) awayRingOne)

/-- Separation from the degenerate competitor: no identity replacement `(𝕊, id, g')` represents
`T⁻¹`, since it represents only `c(g'(1))`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem not_identity_represents_awayInvTClass (g' : Canon.Models.FlatUnitSetting.U ⟶ qtRing) :
    ¬ FlatUnitReplacement.Represents (S := Canon.Models.FlatUnitSetting.awaySetting)
      (⟨Canon.Models.FlatUnitSetting.U, Module.Flat.self, 𝟙 _,
        Canon.Models.FlatUnitSetting.awaySetting.stableEquivalence_of_isIso_naive _ fun _ => by
          rw [CategoryTheory.Functor.map_id]; infer_instance, g'⟩ :
        Canon.Models.FlatUnitSetting.awaySetting.FlatUnitReplacement IsFlatQT qtRing)
      (Iso.refl _) awayInvTClass := by
  rintro ⟨z, hz, hg⟩
  have hz' : z = Canon.Models.FlatUnitSetting.awaySetting.sphereFundamentalClass := by
    have h1 : (Canon.Models.FlatUnitSetting.awaySetting.trueHomotopy 0).map
        (𝟙 Canon.Models.FlatUnitSetting.U) z =
        (Canon.Models.FlatUnitSetting.awaySetting.trueHomotopy 0).map
        (𝟙 Canon.Models.FlatUnitSetting.U)
          Canon.Models.FlatUnitSetting.awaySetting.sphereFundamentalClass := hz
    rw [CategoryTheory.Functor.map_id] at h1
    exact h1
  subst hz'
  exact awayInvTClass_not_mem_range (g'.hom Canon.Models.FlatUnitSetting.one)
    ((Canon.Models.FlatUnitSetting.map_sphereFundamentalClass qtRing g').symm.trans hg)

open Canon.Models.FlatUnitSetting in
/-- Separation from every replacement whose `f` is an isomorphism: such a replacement represents
only `c((f⁻¹ ≫ g)(1))`, so it does not represent `T⁻¹`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem not_represents_awayInvTClass_of_isIso
    (r : awaySetting.FlatUnitReplacement IsFlatQT qtRing) [IsIso r.f] :
    ¬ r.Represents (Iso.refl _) awayInvTClass := by
  rintro ⟨z, hz, hg⟩
  have hz1 : (awaySetting.trueHomotopy 0).map r.f z = awaySetting.sphereFundamentalClass := by
    have h1 : (awaySetting.trueHomotopy 0).map r.f z =
        (awaySetting.trueHomotopy 0).map (𝟙 U) awaySetting.sphereFundamentalClass := hz
    rw [CategoryTheory.Functor.map_id] at h1
    exact h1
  have hz' : z = (awaySetting.trueHomotopy 0).map (inv r.f) awaySetting.sphereFundamentalClass := by
    rw [← hz1, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  rw [hz'] at hg
  have h2 : (awaySetting.trueHomotopy 0).map (inv r.f ≫ r.g)
      (awaySetting.sphereFundamentalClass : (awaySetting.trueHomotopy 0).obj U) =
        awayInvTClass := by
    rw [CategoryTheory.Functor.map_comp]
    exact (ConcreteCategory.comp_apply _ _ _).trans hg
  exact awayInvTClass_not_mem_range _
    ((map_sphereFundamentalClass qtRing (inv r.f ≫ r.g)).symm.trans h2)

/-- The defining equation joined to the separation: the term represents `T⁻¹`, and `T⁻¹` is not
in the image of the comparison `c : π̂₀R → π₀R`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem flatUnitReplacementInvT_represents_outside_range :
    flatUnitReplacementInvT.Represents (Iso.refl _) awayInvTClass ∧
      ∀ r : qtRing, (Canon.Models.FlatUnitSetting.awaySetting.comparison 0).app qtRing r ≠
        awayInvTClass :=
  ⟨flatUnitReplacementInvT_represents, awayInvTClass_not_mem_range⟩

open Canon.Models.FlatUnitSetting in
/-- `g_*(T⁻¹) = T⁻¹` for the unit map `g : 1 ↦ 1`. -/
theorem awayUnitG_zInv : (awaySetting.trueHomotopy 0).map awayUnitG zInv = awayInvTClass :=
  (map_zInv qtRing awayUnitG).trans
    (congrArg (classInv qtRing) (one_smul (Polynomial ℚ) awayRingOne))

open Canon.Models.FlatUnitSetting in
/-- The term does not represent `c(1) ∈ π₀R`: `f_*⁻¹(1)` is the single class `T⁻¹`, and its image
`T⁻¹` is not `c(1)`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem not_flatUnitReplacementInvT_represents_one :
    ¬ flatUnitReplacementInvT.Represents (Iso.refl _)
      ((awaySetting.comparison 0).app qtRing awayRingOne) := by
  rintro ⟨z, hz, hg⟩
  have hz' : z = zInv := eq_zInv z (hz.trans fT_zInv.symm)
  subst hz'
  exact awayInvTClass_not_mem_range awayRingOne (hg.symm.trans awayUnitG_zInv)

open Canon.Models.FlatUnitSetting in
/-- `g : 𝕊 → R = ℚ[T]`, `1 ↦ 1 + T`. -/
def awayOnePlusTG : U ⟶ qtRing :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton (Polynomial ℚ) _ (1 + Polynomial.X))

/-- The element `1 + T ∈ R = ℚ[T]`. -/
def awayRingOnePlusT : qtRing := (1 + Polynomial.X : Polynomial ℚ)

/-- The class `(1 + T)/T ∈ π₀R = ℚ[T, T⁻¹]`. -/
def awayOnePlusTClass : (Canon.Models.FlatUnitSetting.awaySetting.trueHomotopy 0).obj qtRing :=
  Canon.Models.FlatUnitSetting.classInv qtRing awayRingOnePlusT

/-- A second replacement in the setting where the true groups invert `T`: `Z = 𝕊 = ℚ[T]`,
`f = T · −` and `g : 1 ↦ 1 + T`. It represents `(1 + T)/T`, which is (not proved here) not a unit of `π₀R = ℚ[T, T⁻¹]` and is not in the image of `c`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
def flatUnitReplacementOnePlusT :
    Canon.Models.FlatUnitSetting.awaySetting.FlatUnitReplacement IsFlatQT qtRing where
  Z := Canon.Models.FlatUnitSetting.U
  isFlat := Module.Flat.self
  f := Canon.Models.FlatUnitSetting.fT
  stableEquivalence_f := Canon.Models.FlatUnitSetting.stableEquivalence_fT
  g := awayOnePlusTG

/-- `1 + T ∈ R = ℚ[T]` is not a multiple of `T`. -/
theorem awayRing_onePlusT_not_mul (r : qtRing) :
    (Polynomial.X : Polynomial ℚ) • r ≠ awayRingOnePlusT := fun h => by
  have h' : (Polynomial.X : Polynomial ℚ) * (show Polynomial ℚ from r) = 1 + Polynomial.X := h
  have h0 := congrArg (Polynomial.eval (0 : ℚ)) h'
  rw [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X, add_zero] at h0
  exact zero_ne_one h0

/-- The class `(1 + T)/T` is not in the image of the comparison `c : π̂₀R → π₀R`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem awayOnePlusTClass_not_mem_range (r : qtRing) :
    (Canon.Models.FlatUnitSetting.awaySetting.comparison 0).app qtRing r ≠ awayOnePlusTClass :=
  Canon.Models.FlatUnitSetting.comparison_ne qtRing awayRing_regular awayRingOnePlusT
    awayRing_onePlusT_not_mul r

/-- The defining equation of Remark 6.40 at the second term: some `z` has `f_* z = 1` and
`g_* z = (1 + T)/T`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem flatUnitReplacementOnePlusT_represents :
    flatUnitReplacementOnePlusT.Represents (Iso.refl _) awayOnePlusTClass := by
  refine ⟨Canon.Models.FlatUnitSetting.zInv, Canon.Models.FlatUnitSetting.fT_zInv, ?_⟩
  refine (Canon.Models.FlatUnitSetting.map_zInv qtRing awayOnePlusTG).trans ?_
  exact congrArg (Canon.Models.FlatUnitSetting.classInv qtRing)
    (one_smul (Polynomial ℚ) awayRingOnePlusT)

open Canon.Models.FlatUnitSetting in
/-- `g : 𝕊 → R = ℚ[T]`, `1 ↦ u`. -/
def awayG (u : qtRing) : U ⟶ qtRing :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton (Polynomial ℚ) _ u)

open Canon.Models.FlatUnitSetting in
/-- The replacement `(𝕊, Tⁿ · −, 1 ↦ u)` in the setting where the true groups invert `T`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
def flatUnitReplacementPow (n : ℕ) (u : qtRing) :
    awaySetting.FlatUnitReplacement IsFlatQT qtRing where
  Z := U
  isFlat := Module.Flat.self
  f := fTn n
  stableEquivalence_f := stableEquivalence_fTn n
  g := awayG u

open Canon.Models.FlatUnitSetting in
/-- The defining equation of Remark 6.40 for every class `u/Tⁿ ∈ π₀R = ℚ[T, T⁻¹]`: the
replacement `(𝕊, Tⁿ · −, 1 ↦ u)` represents `u/Tⁿ`.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem flatUnitReplacementPow_represents (n : ℕ) (u : qtRing) :
    (flatUnitReplacementPow n u).Represents (Iso.refl _) (classInvPow qtRing u n) :=
  ⟨classInvPow U one n, fTn_classInvPow n, (map_classInvPow qtRing (awayG u) n).trans
    (congrArg (fun v => classInvPow qtRing v n) (one_smul (Polynomial ℚ) u))⟩

/-- The object `ℚ[T] × ℚ[T]/(T)`. -/
abbrev awayNonFlatZ : QTMod :=
  ModuleCat.of (Polynomial ℚ)
    (Polynomial ℚ × (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}))

open Canon.Models.FlatUnitSetting in
/-- `f = (T · −, 0) : ℚ[T] × ℚ[T]/(T) → 𝕊`. -/
def awayNonFlatF : awayNonFlatZ ⟶ U :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton (Polynomial ℚ) U (Polynomial.X : Polynomial ℚ)).comp
    (LinearMap.fst (Polynomial ℚ) _ _))

open Canon.Models.FlatUnitSetting in
/-- A non-flat competitor: `f = (T · −, 0) : ℚ[T] × ℚ[T]/(T) → 𝕊` is a stable equivalence of the
setting where the true groups invert `T`, and `ℚ[T] × ℚ[T]/(T)` is not flat, so the flatness
clause is the only one that excludes it.
Catalogue: ht-con-killing-an-arbitrary-true-homotopy-class-via-a-flat-replacem. -/
theorem awayNonFlat_stableEquivalence_and_not_isFlat :
    awaySetting.stableEquivalence awayNonFlatF ∧ ¬ IsFlatQT awayNonFlatZ := by
  refine ⟨⟨fun a ha => ⟨1, ?_⟩, fun b => ⟨1, ((b : Polynomial ℚ), 0), ?_⟩⟩, fun h => ?_⟩
  · have h1 : (a.1 : Polynomial ℚ) * Polynomial.X = 0 := ha
    have h2 : a.1 = 0 := (mul_eq_zero.1 h1).resolve_right Polynomial.X_ne_zero
    refine Prod.ext ?_ ?_
    · change (Polynomial.X : Polynomial ℚ) ^ 1 * a.1 = 0
      rw [h2, mul_zero]
    · obtain ⟨p, hp⟩ := Submodule.Quotient.mk_surjective _ a.2
      change (Polynomial.X : Polynomial ℚ) ^ 1 • a.2 = 0
      rw [← hp, pow_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact Ideal.mul_mem_right p _ (Ideal.mem_span_singleton_self _)
  · change (b : Polynomial ℚ) * Polynomial.X = Polynomial.X ^ 1 * (b : Polynomial ℚ)
    rw [pow_one, mul_comm]
  · have hM : Module.Flat (Polynomial ℚ)
        (Polynomial ℚ × (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})) := h
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors
      (M := Polynomial ℚ × (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}))
      (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℚ) ≠ 0))
    have h1 : (Polynomial.X : Polynomial ℚ) •
        ((0, 1) : Polynomial ℚ × (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})) =
        (Polynomial.X : Polynomial ℚ) • 0 := by
      refine Prod.ext rfl ?_
      change (Polynomial.X : Polynomial ℚ) •
          (1 : Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) =
        (Polynomial.X : Polynomial ℚ) • 0
      rw [smul_zero, ← map_one (Ideal.Quotient.mk _), ← Ideal.Quotient.mk_eq_mk,
        ← Submodule.Quotient.mk_smul, smul_eq_mul, _root_.mul_one, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_singleton_self _
    have h2 := congrArg Prod.snd (hreg h1)
    change (1 : Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) = 0 at h2
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      ← Ideal.eq_top_iff_one, Ideal.span_singleton_eq_top] at h2
    exact Polynomial.not_isUnit_X h2

end SymmetricSpectrum.HomotopySetting.CentralSanity

end
