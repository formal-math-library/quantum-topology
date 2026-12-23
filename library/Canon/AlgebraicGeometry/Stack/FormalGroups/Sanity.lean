import Canon.AlgebraicGeometry.Stack.Basic.Sanity
import Canon.AlgebraicGeometry.Stack.FormalGroups
import Mathlib.Data.ZMod.Basic

noncomputable section

universe u u'

open CategoryTheory Bicategory Limits AlgebraicGeometry TensorProduct Opposite ChangeOfRings

set_option quotPrecheck false in
local notation "pull[" φ "]" =>
  (CommRingCat.moduleCatExtendScalarsPseudofunctor.map (Quiver.Hom.toLoc φ)).toFunctor

set_option quotPrecheck false in
local notation "mC[" f ", " g ", " fg ", " h "]" =>
  CommRingCat.moduleCatExtendScalarsPseudofunctor.mapComp' (Quiver.Hom.toLoc f)
    (Quiver.Hom.toLoc g) (Quiver.Hom.toLoc fg) (congrArg Quiver.Hom.toLoc h)

namespace FormalGroup

variable {R : Type*} [CommRing R]

/-- The `n`-series has no constant term. -/
theorem constantCoeff_nSeries' (F : FormalGroup R) (n : ℕ) :
    PowerSeries.constantCoeff (F.nSeries n) = 0 := by
  induction n with
  | zero => exact map_zero _
  | succ n ih =>
    exact MvPowerSeries.constantCoeff_subst_eq_zero
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
        fin_cases s
        · exact ih
        · exact PowerSeries.constantCoeff_X)
      (fun s ↦ by
        fin_cases s
        · exact ih
        · exact PowerSeries.constantCoeff_X) F.zero_constantCoeff

/-- `[n]_{𝔾ₐ}(x) = n x`. -/
theorem nSeries_ga' (n : ℕ) :
    (𝔾ₐ : FormalGroup R).nSeries n = (n : PowerSeries R) * PowerSeries.X := by
  induction n with
  | zero => simp [nSeries]
  | succ n ih =>
    have ha : MvPowerSeries.HasSubst ![(𝔾ₐ : FormalGroup R).nSeries n, PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
        fin_cases s
        · exact constantCoeff_nSeries' _ n
        · exact PowerSeries.constantCoeff_X
    show MvPowerSeries.subst _ (MvPowerSeries.X 0 + MvPowerSeries.X 1) = _
    rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
    show (𝔾ₐ : FormalGroup R).nSeries n + PowerSeries.X = _
    rw [ih]
    push_cast
    ring

/-- The additive formal group law over `𝔽_p` has infinite height (`[p](x) = p x = 0`); it
lies in `M(∞)`. -/
theorem infiniteHeightIdeal_ga_zmod (p : ℕ) [Fact p.Prime] :
    (𝔾ₐ : FormalGroup (ZMod p)).infiniteHeightIdeal p = ⊥ := by
  have h0 : (𝔾ₐ : FormalGroup (ZMod p)).nSeries p = 0 := by
    rw [nSeries_ga', ← map_natCast (algebraMap (ZMod p) (PowerSeries (ZMod p))),
      ZMod.natCast_self, map_zero, zero_mul]
  simp only [infiniteHeightIdeal, heightIdeal, h0, map_zero, iSup_eq_bot]
  intro n
  rw [Ideal.span_eq_bot]
  rintro a ⟨k, -, rfl⟩
  rfl

/-- Non-instance: the additive formal group law over `ℤ` is not in `M(∞)`: the coefficient `p` of
`x` in `[p](x)` lies in `I_1 ⊆ I_∞`. -/
theorem infiniteHeightIdeal_ga_int_ne_bot (p : ℕ) [hp : Fact p.Prime] :
    (𝔾ₐ : FormalGroup ℤ).infiniteHeightIdeal p ≠ ⊥ := by
  intro h
  have hmem : (p : ℤ) ∈ (𝔾ₐ : FormalGroup ℤ).infiniteHeightIdeal p :=
    Submodule.mem_iSup_of_mem 1 (Ideal.subset_span ⟨1, by simpa using hp.out.one_lt, by
      rw [nSeries_ga']; simp⟩)
  rw [h, Ideal.mem_bot] at hmem
  exact hp.out.ne_zero (by exact_mod_cast hmem)

/-- Characterisation: a formal group law of height `n` misses `M(∞)`. Its infinite-height ideal
contains the unit coefficient of `x ^ (p ^ n)`, so it is the unit ideal. -/
theorem infiniteHeightIdeal_eq_top_of_hasHeight (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (F : FormalGroup R) (n : ℕ) (h : F.HasHeight p n) : F.infiniteHeightIdeal p = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Submodule.mem_iSup_of_mem (n + 1) (Ideal.subset_span
    ⟨p ^ n, pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self n), rfl⟩)) h.2

/-- Degenerate: `I_0(F) = 0`, i.e. `M(0) = M_fg`. -/
theorem heightIdeal_zero (p : ℕ) [Fact p.Prime] (F : FormalGroup R) : F.heightIdeal p 0 = ⊥ := by
  rw [heightIdeal, Ideal.span_eq_bot]
  rintro a ⟨k, hk, rfl⟩
  rw [pow_zero, Nat.lt_one_iff] at hk
  subst hk
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_nSeries']

end FormalGroup

namespace HopfAlgebroid

/-- On the pushout square of identities, `desc h k = h`. -/
theorem desc_id_horiz (A : CommRingCat.{u}) {W : CommRingCat.{u}} (h k : A ⟶ W)
    (w : 𝟙 A ≫ h = 𝟙 A ≫ k) : (IsPushout.id_horiz (𝟙 A)).desc h k w = h := by
  have := (IsPushout.id_horiz (𝟙 A)).inl_desc h k w
  rwa [Category.id_comp] at this

/-- The discrete Hopf algebroid `(A, A)`, all structure maps the identity (the
groupoid `Spec A` with identities only). -/
abbrev trivialHopfAlgebroid (A : CommRingCat.{u}) : HopfAlgebroid A where
  Λ := A
  ηL := 𝟙 A
  ηR := 𝟙 A
  ε := 𝟙 A
  c := 𝟙 A
  T := A
  inl := 𝟙 A
  inr := 𝟙 A
  isPushout := IsPushout.id_horiz (𝟙 A)
  Δ := 𝟙 A
  ηL_ε := Category.id_comp _
  ηR_ε := Category.id_comp _
  ηL_c := Category.id_comp _
  ηR_c := Category.id_comp _
  ηL_Δ := rfl
  ηR_Δ := rfl
  counit_left := by simp [desc_id_horiz]
  counit_right := by simp [desc_id_horiz]
  antipode_left := by simp [desc_id_horiz]
  antipode_right := by simp [desc_id_horiz]
  coassoc _ _ _ _ _ _ := by simp [desc_id_horiz]

/-- Degenerate: the Hopf algebroid laws are satisfiable; the discrete groupoid `Spec A` (identities
only) is a Hopf algebroid `(A, A)`. -/
theorem nonempty_hopfAlgebroid (A : CommRingCat.{u}) : Nonempty (HopfAlgebroid A) :=
  ⟨trivialHopfAlgebroid A⟩

/-- A pulled-back identity between two copies of the same `mapComp'` is the identity. -/
theorem mapComp'_id_hom_inv {X : CommRingCat.{u}} (f g fg : X ⟶ X)
    (h h' : f.toLoc ≫ g.toLoc = fg.toLoc) (M : ModuleCat.{u} X) :
    (CommRingCat.moduleCatExtendScalarsPseudofunctor.mapComp' f.toLoc g.toLoc fg.toLoc
        h).hom.toNatTrans.app M ≫
      (CommRingCat.moduleCatExtendScalarsPseudofunctor.map g.toLoc).toFunctor.map
        (𝟙 ((CommRingCat.moduleCatExtendScalarsPseudofunctor.map f.toLoc).toFunctor.obj M)) ≫
      (CommRingCat.moduleCatExtendScalarsPseudofunctor.mapComp' f.toLoc g.toLoc fg.toLoc
        h').inv.toNatTrans.app M = 𝟙 _ := by
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact Cat.Hom.hom_inv_id_toNatTrans_app _ _

/-- The comodule `A` over the discrete Hopf algebroid `(A, A)`, with identity
coaction. -/
abbrev idComodule (A : CommRingCat.{u}) :
    (trivialHopfAlgebroid A).Comodule (trivialHopfAlgebroid A).leftModule where
  ψ := 𝟙 _
  counit := mapComp'_id_hom_inv _ _ _ _ _ _
  coassoc := by
    rw [reassoc_of% mapComp'_id_hom_inv (𝟙 A) (𝟙 A) (𝟙 A ≫ 𝟙 A) rfl rfl]

/-- The cofree map of the identity functional `A → A` is the identity. -/
theorem cofreeMap_idComodule (A : CommRingCat.{u}) (m : (trivialHopfAlgebroid A).leftModule) :
    (idComodule A).cofreeMap
      (ModuleCat.restrictScalarsId'App _ (CommRingCat.hom_id) (ModuleCat.of A A)).hom m = m := by
  rw [Comodule.cofreeMap, ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply, ConcreteCategory.comp_apply]
  erw [ModuleCat.ExtendScalars.map_tmul]
  exact (one_mul (_ : (A : Type u))).trans (mul_one (show (A : Type u) from m))

/-- Degenerate: the discrete Hopf algebroid `(A, A)` is Adams. `ηL = id` is flat, and `Λ = A` is
the one-term filtered colimit of the comodule `A`, with leg the cofree map of `id : A → A`. -/
theorem isAdams_trivial (A : CommRingCat.{u}) : (trivialHopfAlgebroid A).IsAdams := by
  let e := ModuleCat.restrictScalarsId'App _ CommRingCat.hom_id (ModuleCat.of A A)
  refine ⟨Module.Flat.of_linearEquiv e.toLinearEquiv, ⟨{
    I := Discrete PUnit.{u + 1}
    D := (Functor.const _).obj (trivialHopfAlgebroid A).leftModule
    comodule := fun _ ↦ idComodule A
    isHom := fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm
    functional := fun _ ↦ e.hom
    ι := 𝟙 _
    ι_app := fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦ (cofreeMap_idComodule A m).symm)
    isColimit := {
      desc := fun s ↦ s.ι.app ⟨⟨⟩⟩
      fac := fun s j ↦ by rcases j with ⟨⟨⟩⟩; exact Category.id_comp _
      uniq := fun s m hm ↦ (Category.id_comp m).symm.trans (hm ⟨⟨⟩⟩) }
    finite := fun _ ↦ Module.Finite.equiv e.toLinearEquiv.symm
    projective := fun _ ↦ Module.Projective.of_equiv' e.toLinearEquiv.symm }⟩⟩

/-- Evaluation of a morphism of modules at an element, with the modules named. -/
abbrev evalHom {R : CommRingCat.{u}} {X Y : ModuleCat.{u} R} (φ : X ⟶ Y) (x : X) : Y := φ x

/-- The comparison `(g ∘ f)^* M ≅ g^* f^* M` of extension of scalars sends `1 ⊗ m` to
`1 ⊗ (1 ⊗ m)`. -/
theorem mapComp'_hom_one_tmul {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T)
    (h : f ≫ g = fg) (M : ModuleCat.{u} R) (m : M) :
    evalHom (R := T) (X := (ModuleCat.extendScalars fg.hom).obj M)
      (Y := (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj M))
      ((mC[f, g, fg, h]).hom.toNatTrans.app M) ((1 : T) ⊗ₜ[R, fg.hom] m) =
      (1 : T) ⊗ₜ[S, g.hom]
        (show (ModuleCat.extendScalars f.hom).obj M from (1 : S) ⊗ₜ[R, f.hom] m) := by
  subst h
  erw [Pseudofunctor.mapComp'_eq_mapComp]
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul f.hom g.hom M m

/-- In `T ⊗_S N`, `1 ⊗ s n = g(s) (1 ⊗ n)`. -/
theorem one_tmul_smul {S T : CommRingCat.{u}} (g : S ⟶ T) (N : ModuleCat.{u} S) (s : S) (y : N) :
    (show (ModuleCat.extendScalars g.hom).obj N from (1 : T) ⊗ₜ[S, g.hom] (s • y)) =
      g s • (show (ModuleCat.extendScalars g.hom).obj N from (1 : T) ⊗ₜ[S, g.hom] y) :=
  ((ModuleCat.extendRestrictScalarsAdj g.hom).unit.app N).hom.map_smul s y

/-- In `S ⊗_R M`, `s ⊗ m = s (1 ⊗ m)`. -/
theorem tmul_eq_smul {R S : CommRingCat.{u}} (f : R ⟶ S) (M : ModuleCat.{u} R) (s : S) (m : M) :
    (show (ModuleCat.extendScalars f.hom).obj M from s ⊗ₜ[R, f.hom] m) =
      s • (show (ModuleCat.extendScalars f.hom).obj M from (1 : S) ⊗ₜ[R, f.hom] m) :=
  (congrArg (fun t : S ↦ (show (ModuleCat.extendScalars f.hom).obj M from t ⊗ₜ[R, f.hom] m))
    (mul_one s)).symm

/-- The inverse comparison `g^* f^* M ≅ (g ∘ f)^* M` sends `1 ⊗ (s ⊗ m)` to `g(s) ⊗ m`. -/
theorem mapComp'_inv_one_tmul {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T)
    (h : f ≫ g = fg) (M : ModuleCat.{u} R) (s : S) (m : M) :
    evalHom (R := T) (Y := (ModuleCat.extendScalars fg.hom).obj M)
      (X := (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj M))
      ((mC[f, g, fg, h]).inv.toNatTrans.app M) ((1 : T) ⊗ₜ[S, g.hom]
        (show (ModuleCat.extendScalars f.hom).obj M from s ⊗ₜ[R, f.hom] m)) =
      g s ⊗ₜ[R, fg.hom] m := by
  subst h
  let X := (ModuleCat.extendScalars (f ≫ g).hom).obj M
  let Y := (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj M)
  let φ : X ⟶ Y := (mC[f, g, f ≫ g, rfl]).hom.toNatTrans.app M
  let ψ : Y ⟶ X := (mC[f, g, f ≫ g, rfl]).inv.toNatTrans.app M
  have hφψ : φ ≫ ψ = 𝟙 X := Cat.Hom.hom_inv_id_toNatTrans_app _ _
  have e2 : φ.hom ((1 : T) ⊗ₜ[R, (f ≫ g).hom] m) = _ := mapComp'_hom_one_tmul f g _ rfl M m
  change ψ.hom _ = _
  refine (congrArg ψ.hom (((congrArg (fun y ↦ (show Y from (1 : T) ⊗ₜ[S, g.hom] y))
    (tmul_eq_smul f M s m)).trans (one_tmul_smul g _ s _)).trans
      (congrArg (g s • ·) e2.symm))).trans ?_
  rw [map_smul]
  erw [← ModuleCat.comp_apply, hφψ]
  exact (tmul_eq_smul (f ≫ g) M (g s) m).symm

/-- The ring `B ⊗_A C` of two ring maps `f : A → B`, `g : A → C`, as a pushout cocone. -/
abbrev tensorCocone {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : A ⟶ C) :
    PushoutCocone f g :=
  @CommRingCat.pushoutCocone A B C _ _ _ f.hom.toAlgebra g.hom.toAlgebra

/-- A ring `B` over `A` (through `f`) and the restriction of scalars of `B` along `f` are
the same `A`-module. -/
def restrictScalarsEquiv {A B : CommRingCat.{u}} (f : A ⟶ B) :
    letI := f.hom.toAlgebra
    B ≃ₗ[A] (ModuleCat.restrictScalars f.hom).obj (.of B B) :=
  letI := f.hom.toAlgebra
  { toFun := fun b ↦ b
    invFun := fun b ↦ b
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- The ring `B ⊗_A C` and the extension of scalars `B ⊗_A C` of the `A`-module `C` are
identified by the `A`-linear equivalence `TensorProduct.congr` of the two identifications of the
factors; it is `b ⊗ c ↦ b ⊗ c`. -/
def toExtendScalars {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : A ⟶ C) (x : (tensorCocone f g).pt) :
    (ModuleCat.extendScalars f.hom).obj ((ModuleCat.restrictScalars g.hom).obj (.of C C)) :=
  letI := f.hom.toAlgebra
  letI := g.hom.toAlgebra
  TensorProduct.congr (restrictScalarsEquiv f) (restrictScalarsEquiv g) (show B ⊗[A] C from x)

/-- `toExtendScalars` is additive. -/
theorem toExtendScalars_add {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : A ⟶ C)
    (x y : (tensorCocone f g).pt) :
    toExtendScalars f g (x + y) = toExtendScalars f g x + toExtendScalars f g y :=
  letI := f.hom.toAlgebra
  letI := g.hom.toAlgebra
  (TensorProduct.congr (restrictScalarsEquiv f) (restrictScalarsEquiv g)).map_add
    (show B ⊗[A] C from x) y

/-- `toExtendScalars` sends `0` to `0`. -/
theorem toExtendScalars_zero {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : A ⟶ C) :
    toExtendScalars f g 0 = 0 :=
  letI := f.hom.toAlgebra
  letI := g.hom.toAlgebra
  (TensorProduct.congr (restrictScalarsEquiv f) (restrictScalarsEquiv g)).map_zero

/-- The product `(b ⊗ 1) (1 ⊗ c)` is the tensor `b ⊗ c`. -/
theorem toExtendScalars_inl_mul_inr {A B C : CommRingCat.{u}} (f : A ⟶ B) (c : A ⟶ C) (b : B)
    (y : C) :
    toExtendScalars f c ((tensorCocone f c).inl b * (tensorCocone f c).inr y) =
      b ⊗ₜ[A, f.hom] (show (ModuleCat.restrictScalars c.hom).obj (.of C C) from y) := by
  let _ := f.hom.toAlgebra
  let _ := c.hom.toAlgebra
  change TensorProduct.congr (restrictScalarsEquiv f) (restrictScalarsEquiv c)
    ((b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] y)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact TensorProduct.congr_tmul _ _ _ _

/-- Induction on the ring `B ⊗_A C`: zero, products `(b ⊗ 1) (1 ⊗ c)` and sums. -/
@[elab_as_elim]
theorem tensorCocone_induction {A B C : CommRingCat.{u}} (f : A ⟶ B) (c : A ⟶ C)
    {P : (tensorCocone f c).pt → Prop} (x : (tensorCocone f c).pt) (h0 : P 0)
    (ht : ∀ b y, P ((tensorCocone f c).inl b * (tensorCocone f c).inr y))
    (hadd : ∀ x y, P x → P y → P (x + y)) : P x := by
  let _ := f.hom.toAlgebra
  let _ := c.hom.toAlgebra
  induction x using TensorProduct.induction_on with
  | zero => exact h0
  | tmul b y =>
    have := ht b y
    change P ((b ⊗ₜ[A] (1 : C)) * ((1 : B) ⊗ₜ[A] y)) at this
    rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at this
  | add x y hx hy => exact hadd x y hx hy

/-- `1 ⊗ c` is the tensor `1 ⊗ c`. -/
theorem toExtendScalars_inr {A B C : CommRingCat.{u}} (f : A ⟶ B) (c : A ⟶ C) (y : C) :
    toExtendScalars f c ((tensorCocone f c).inr y) =
      ((1 : B) ⊗ₜ (show (ModuleCat.restrictScalars c.hom).obj (.of C C) from y) :
        (ModuleCat.extendScalars f.hom).obj ((ModuleCat.restrictScalars c.hom).obj (.of C C))) := by
  have := toExtendScalars_inl_mul_inr f c 1 y
  rw [map_one, one_mul] at this
  exact this

/-- Multiplication by `b ⊗ 1` in the ring `B ⊗_A C` is the `B`-action. -/
theorem toExtendScalars_inl_mul {A B C : CommRingCat.{u}} (f : A ⟶ B) (g : A ⟶ C) (s : B)
    (x : (tensorCocone f g).pt) :
    toExtendScalars f g ((tensorCocone f g).inl s * x) = s • toExtendScalars f g x := by
  refine tensorCocone_induction f g x ?_ ?_ ?_
  · rw [mul_zero, toExtendScalars_zero, smul_zero]
  · intro b y
    rw [← mul_assoc, ← map_mul, toExtendScalars_inl_mul_inr, toExtendScalars_inl_mul_inr]
    rfl
  · intro x y hx hy
    rw [mul_add, toExtendScalars_add, toExtendScalars_add, hx, hy, smul_add]

/-- The ring map out of `B ⊗_A C` given by its two restrictions. -/
def tensorDesc {A B C R : CommRingCat.{u}} (f : A ⟶ B) (c : A ⟶ C) (u : B ⟶ R) (v : C ⟶ R)
    (w : f ≫ u = c ≫ v) : (tensorCocone f c).pt ⟶ R :=
  PushoutCocone.IsColimit.desc
    (@CommRingCat.pushoutCoconeIsColimit A B C _ _ _ f.hom.toAlgebra c.hom.toAlgebra) u v w

/-- `tensorDesc` restricted along `B → B ⊗_A C`. -/
@[reassoc (attr := simp)]
theorem inl_tensorDesc {A B C R : CommRingCat.{u}} (f : A ⟶ B) (c : A ⟶ C) (u : B ⟶ R) (v : C ⟶ R)
    (w : f ≫ u = c ≫ v) : (tensorCocone f c).inl ≫ tensorDesc f c u v w = u :=
  PushoutCocone.IsColimit.inl_desc _ _ _ _

/-- `tensorDesc` restricted along `C → B ⊗_A C`. -/
@[reassoc (attr := simp)]
theorem inr_tensorDesc {A B C R : CommRingCat.{u}} (f : A ⟶ B) (c : A ⟶ C) (u : B ⟶ R) (v : C ⟶ R)
    (w : f ≫ u = c ≫ v) : (tensorCocone f c).inr ≫ tensorDesc f c u v w = v :=
  PushoutCocone.IsColimit.inr_desc _ _ _ _

/-- Base change `B ⊗_A C → T ⊗_A C` along `g : B → T`. -/
def tensorBaseChange {A B C T : CommRingCat.{u}} (f : A ⟶ B) (c : A ⟶ C) (g : B ⟶ T) (fg : A ⟶ T)
    (h : f ≫ g = fg) : (tensorCocone f c).pt ⟶ (tensorCocone fg c).pt :=
  tensorDesc f c (g ≫ (tensorCocone fg c).inl) (tensorCocone fg c).inr
    (by rw [reassoc_of% h]; exact (tensorCocone fg c).condition)

/-- The inverse comparison `g^* f^* C ≅ (g ∘ f)^* C` is base change
`B ⊗_A C → T ⊗_A C`. -/
theorem mapComp'_inv_toExtendScalars {A B C T : CommRingCat.{u}} (f : A ⟶ B) (c : A ⟶ C)
    (g : B ⟶ T) (fg : A ⟶ T) (h : f ≫ g = fg) (x : (tensorCocone f c).pt) :
    evalHom (R := T)
      (Y := (ModuleCat.extendScalars fg.hom).obj ((ModuleCat.restrictScalars c.hom).obj (.of C C)))
      (X := (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj
        ((ModuleCat.restrictScalars c.hom).obj (.of C C))))
      ((mC[f, g, fg, h]).inv.toNatTrans.app _) ((1 : T) ⊗ₜ[B, g.hom] toExtendScalars f c x) =
      toExtendScalars fg c (tensorBaseChange f c g fg h x) := by
  subst h
  let N := (ModuleCat.extendScalars f.hom).obj ((ModuleCat.restrictScalars c.hom).obj (.of C C))
  let U := ((ModuleCat.extendRestrictScalarsAdj g.hom).unit.app N).hom
  let ψ : (ModuleCat.extendScalars g.hom).obj N ⟶
      (ModuleCat.extendScalars (f ≫ g).hom).obj ((ModuleCat.restrictScalars c.hom).obj (.of C C)) :=
    (mC[f, g, f ≫ g, rfl]).inv.toNatTrans.app _
  refine tensorCocone_induction f c x ?_ ?_ ?_
  · change ψ.hom (U (toExtendScalars f c 0)) = _
    rw [toExtendScalars_zero, map_zero U]
    refine ψ.hom.map_zero.trans ?_
    rw [map_zero, toExtendScalars_zero]
  · intro b y
    rw [toExtendScalars_inl_mul_inr]
    refine (mapComp'_inv_one_tmul f g (f ≫ g) rfl _ b
      (show (ModuleCat.restrictScalars c.hom).obj (.of C C) from y)).trans ?_
    rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, tensorBaseChange,
      inl_tensorDesc, inr_tensorDesc, CommRingCat.comp_apply, toExtendScalars_inl_mul_inr]
  · intro x y hx hy
    change ψ.hom (U (toExtendScalars f c (x + y))) = _
    rw [toExtendScalars_add, map_add U]
    refine (ψ.hom.map_add _ _).trans ?_
    rw [map_add, toExtendScalars_add]
    exact congrArg₂ (· + ·) hx hy

variable {A : CommRingCat.{u}} (H : HopfAlgebroid A)

/-- The comparison `T → Λ ⊗_A Λ` of the chosen pushout with the tensor product ring. -/
def toTensor : H.T ⟶ (tensorCocone H.ηR H.ηL).pt :=
  H.isPushout.desc (tensorCocone H.ηR H.ηL).inl (tensorCocone H.ηR H.ηL).inr
    (tensorCocone H.ηR H.ηL).condition

/-- The coaction `Λ → Λ ⊗_A Λ` of the comodule `Λ`, i.e. `Δ`, as an `A`-linear map. -/
def selfCoaction : H.leftModule ⟶ (ModuleCat.restrictScalars H.ηL.hom).obj
    ((ModuleCat.extendScalars H.ηR.hom).obj H.leftModule) :=
  letI : Module A H.Λ := Module.compHom _ H.ηL.hom
  letI : Module A ((ModuleCat.extendScalars H.ηR.hom).obj H.leftModule) :=
    Module.compHom _ H.ηL.hom
  ModuleCat.ofHom
    { toFun := fun m ↦ toExtendScalars H.ηR H.ηL (H.toTensor (H.Δ m))
      map_add' := fun m m' ↦ by rw [map_add, map_add, toExtendScalars_add]
      map_smul' := fun a m ↦ by
        change toExtendScalars _ _ (H.toTensor (H.Δ (H.ηL a * m))) =
          H.ηL a • toExtendScalars _ _ (H.toTensor (H.Δ m))
        rw [map_mul, map_mul, ← toExtendScalars_inl_mul]
        congr 2
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Category.assoc, H.ηL_Δ,
          Category.assoc, toTensor, IsPushout.inl_desc]
        rfl }

/-- The descent datum `Λ ⊗_{ηL} Λ → Λ ⊗_{ηR} Λ` of the comodule `Λ`,
`λ ⊗ μ ↦ λ Δ(μ)`. -/
def selfψ : (ModuleCat.extendScalars H.ηL.hom).obj H.leftModule ⟶
    (ModuleCat.extendScalars H.ηR.hom).obj H.leftModule :=
  ((ModuleCat.extendRestrictScalarsAdj H.ηL.hom).homEquiv _ _).symm H.selfCoaction

/-- The descent datum of the comodule `Λ` sends `1 ⊗ m` to `Δ(m)`. -/
theorem selfψ_apply (m : H.Λ) :
    H.selfψ.hom ((1 : H.Λ) ⊗ₜ[A, H.ηL.hom] (show H.leftModule from m)) =
      toExtendScalars H.ηR H.ηL (H.toTensor (H.Δ m)) :=
  (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply H.selfψ m).symm.trans
    (congrArg (fun φ ↦ φ.hom m)
      (((ModuleCat.extendRestrictScalarsAdj H.ηL.hom).homEquiv _ _).apply_symm_apply
        H.selfCoaction))

/-- For a ring map `e : Λ → S`, the ring map `S ⊗_{fL} Λ → S ⊗_{fR} Λ`,
`s ⊗ μ ↦ (s ⊗ 1) (e ⊗ id)(Δ μ)`: the descent datum `Δ` pulled back along `e`. -/
def pullΔ {S : CommRingCat.{u}} (e : H.Λ ⟶ S) (fL fR : A ⟶ S) (hL : H.ηL ≫ e = fL)
    (hR : H.ηR ≫ e = fR) : (tensorCocone fL H.ηL).pt ⟶ (tensorCocone fR H.ηL).pt :=
  tensorDesc fL H.ηL (tensorCocone fR H.ηL).inl
    (H.Δ ≫ H.toTensor ≫ tensorBaseChange H.ηR H.ηL e fR hR) (by
      rw [reassoc_of% H.ηL_Δ, toTensor, IsPushout.inl_desc_assoc, tensorBaseChange,
        inl_tensorDesc, reassoc_of% hL])

/-- `pullΔ e` restricted to `Λ` is `(e ⊗ id) ∘ Δ`. -/
theorem pullΔ_inr {S : CommRingCat.{u}} (e : H.Λ ⟶ S) (fL fR : A ⟶ S) (hL : H.ηL ≫ e = fL)
    (hR : H.ηR ≫ e = fR) :
    (tensorCocone fL H.ηL).inr ≫ H.pullΔ e fL fR hL hR =
      H.Δ ≫ H.toTensor ≫ tensorBaseChange H.ηR H.ηL e fR hR :=
  inr_tensorDesc _ _ _ _ _

/-- The coaction `Λ → S ⊗_A Λ`, `μ ↦ (e ⊗ id)(Δ μ)`, of the pullback along `e`, as an
`A`-linear map. -/
def pullCoaction {S : CommRingCat.{u}} (e : H.Λ ⟶ S) (fL fR : A ⟶ S) (hL : H.ηL ≫ e = fL)
    (hR : H.ηR ≫ e = fR) : H.leftModule ⟶ (ModuleCat.restrictScalars fL.hom).obj
      ((ModuleCat.extendScalars fR.hom).obj H.leftModule) :=
  letI : Module A H.Λ := Module.compHom _ H.ηL.hom
  letI : Module A ((ModuleCat.extendScalars fR.hom).obj H.leftModule) := Module.compHom _ fL.hom
  ModuleCat.ofHom
    { toFun := fun m ↦ toExtendScalars fR H.ηL (H.pullΔ e fL fR hL hR
        ((tensorCocone fL H.ηL).inr m))
      map_add' := fun m m' ↦ by rw [map_add, map_add, toExtendScalars_add]
      map_smul' := fun a m ↦ by
        change toExtendScalars _ _ (H.pullΔ e fL fR hL hR ((tensorCocone fL H.ηL).inr
          (H.ηL a * m))) = fL a • toExtendScalars _ _ (H.pullΔ e fL fR hL hR
            ((tensorCocone fL H.ηL).inr m))
        rw [map_mul, map_mul, ← toExtendScalars_inl_mul]
        congr 2
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
          ← reassoc_of% (tensorCocone fL H.ηL).condition, pullΔ, inl_tensorDesc]
        rfl }

/-- The descent datum `Δ` pulled back along `e : Λ → S`, as a map
`S ⊗_{fL} Λ → S ⊗_{fR} Λ`, `s ⊗ μ ↦ s (e ⊗ id)(Δ μ)`. -/
def pullψ {S : CommRingCat.{u}} (e : H.Λ ⟶ S) (fL fR : A ⟶ S) (hL : H.ηL ≫ e = fL)
    (hR : H.ηR ≫ e = fR) : (ModuleCat.extendScalars fL.hom).obj H.leftModule ⟶
      (ModuleCat.extendScalars fR.hom).obj H.leftModule :=
  ((ModuleCat.extendRestrictScalarsAdj fL.hom).homEquiv _ _).symm
    (H.pullCoaction e fL fR hL hR)

/-- `pullψ e` sends `1 ⊗ μ` to `(e ⊗ id)(Δ μ)`. -/
theorem pullψ_apply {S : CommRingCat.{u}} (e : H.Λ ⟶ S) (fL fR : A ⟶ S) (hL : H.ηL ≫ e = fL)
    (hR : H.ηR ≫ e = fR) (m : H.Λ) :
    H.pullψ e fL fR hL hR ((1 : S) ⊗ₜ (show H.leftModule from m)) =
      toExtendScalars fR H.ηL (H.pullΔ e fL fR hL hR ((tensorCocone fL H.ηL).inr m)) :=
  (ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (H.pullψ e fL fR hL hR) m).symm.trans
    (congrArg (fun φ ↦ φ.hom m)
      (((ModuleCat.extendRestrictScalarsAdj fL.hom).homEquiv _ _).apply_symm_apply
        (H.pullCoaction e fL fR hL hR)))

/-- `pullψ e`, read on the rings `S ⊗_A Λ`, is `pullΔ e`. -/
theorem pullψ_toExtendScalars {S : CommRingCat.{u}} (e : H.Λ ⟶ S) (fL fR : A ⟶ S)
    (hL : H.ηL ≫ e = fL) (hR : H.ηR ≫ e = fR) (y : (tensorCocone fL H.ηL).pt) :
    H.pullψ e fL fR hL hR (toExtendScalars fL H.ηL y) =
      toExtendScalars fR H.ηL (H.pullΔ e fL fR hL hR y) := by
  refine tensorCocone_induction fL H.ηL y ?_ ?_ ?_
  · rw [toExtendScalars_zero, map_zero, map_zero, toExtendScalars_zero]
  · intro t (μ : H.Λ)
    rw [toExtendScalars_inl_mul]
    refine (map_smul (ConcreteCategory.hom (H.pullψ e fL fR hL hR)) t _).trans ?_
    rw [toExtendScalars_inr, pullψ_apply, ← toExtendScalars_inl_mul, map_mul,
      ← CommRingCat.comp_apply (tensorCocone _ _).inl, pullΔ, inl_tensorDesc]
  · intro x y hx hy
    rw [toExtendScalars_add, map_add, hx, hy, map_add, toExtendScalars_add]

/-- The pullback of the descent datum of the comodule `Λ` along a ring map `e : Λ → S` is
`pullψ e`. Every law of the comodule `Λ` is an instance. -/
theorem selfψ_pull {S : CommRingCat.{u}} (e : H.Λ ⟶ S) (fL fR : A ⟶ S)
    (hL : H.ηL ≫ e = fL) (hR : H.ηR ≫ e = fR) :
    (mC[H.ηL, e, fL, hL]).hom.toNatTrans.app H.leftModule ≫ pull[e].map H.selfψ ≫
      (mC[H.ηR, e, fR, hR]).inv.toNatTrans.app H.leftModule = H.pullψ e fL fR hL hR := by
  subst hL hR
  apply ModuleCat.ExtendScalars.hom_ext
  intro (m : H.Λ)
  refine Eq.trans ?_ (H.pullψ_apply e _ _ rfl rfl m).symm
  rw [← CommRingCat.comp_apply, pullΔ_inr]
  let c : (ModuleCat.extendScalars (H.ηL ≫ e).hom).obj H.leftModule ⟶
      (ModuleCat.extendScalars e.hom).obj ((ModuleCat.extendScalars H.ηL.hom).obj
        H.leftModule) :=
    (mC[H.ηL, e, H.ηL ≫ e, rfl]).hom.toNatTrans.app H.leftModule
  let b : (ModuleCat.extendScalars e.hom).obj ((ModuleCat.extendScalars H.ηL.hom).obj
      H.leftModule) ⟶ (ModuleCat.extendScalars e.hom).obj
        ((ModuleCat.extendScalars H.ηR.hom).obj H.leftModule) := pull[e].map H.selfψ
  let d : (ModuleCat.extendScalars e.hom).obj ((ModuleCat.extendScalars H.ηR.hom).obj
      H.leftModule) ⟶ (ModuleCat.extendScalars (H.ηR ≫ e).hom).obj H.leftModule :=
    (mC[H.ηR, e, H.ηR ≫ e, rfl]).inv.toNatTrans.app H.leftModule
  have e1 := mapComp'_hom_one_tmul H.ηL e (H.ηL ≫ e) rfl H.leftModule m
  have e2 := H.selfψ_apply m
  have e3 := mapComp'_inv_toExtendScalars H.ηR H.ηL e (H.ηR ≫ e) rfl (H.toTensor (H.Δ m))
  exact (congrArg d.hom ((congrArg b.hom e1).trans
    (congrArg (fun v ↦ (1 : S) ⊗ₜ[H.Λ, e.hom] v) e2))).trans e3

/-- Pulled back along `ε`, `Δ` becomes `(ε ⊗ id)`, read in `A ⊗_A Λ`. -/
theorem toTensor_tensorBaseChange_ε :
    H.toTensor ≫ tensorBaseChange H.ηR H.ηL H.ε (𝟙 A) H.ηR_ε =
      H.isPushout.desc (H.ε ≫ H.ηL) (𝟙 H.Λ) (by rw [reassoc_of% H.ηR_ε, Category.comp_id]) ≫
        (tensorCocone (𝟙 A) H.ηL).inr := by
  apply H.isPushout.hom_ext
  · rw [toTensor, IsPushout.inl_desc_assoc, IsPushout.inl_desc_assoc, tensorBaseChange,
      inl_tensorDesc, Category.assoc, ← (tensorCocone (𝟙 A) H.ηL).condition, Category.id_comp]
  · rw [toTensor, IsPushout.inr_desc_assoc, IsPushout.inr_desc_assoc, tensorBaseChange,
      inr_tensorDesc, Category.id_comp]

/-- Counit law of the comodule `Λ`; it is the counit law `(ε ⊗ id) Δ = id` of `Δ`. -/
theorem selfψ_counit :
    (mC[H.ηL, H.ε, 𝟙 A, H.ηL_ε]).hom.toNatTrans.app H.leftModule ≫ pull[H.ε].map H.selfψ ≫
      (mC[H.ηR, H.ε, 𝟙 A, H.ηR_ε]).inv.toNatTrans.app H.leftModule = 𝟙 _ := by
  rw [H.selfψ_pull H.ε (𝟙 A) (𝟙 A) H.ηL_ε H.ηR_ε]
  apply ModuleCat.ExtendScalars.hom_ext
  intro (m : H.Λ)
  rw [pullψ_apply, ← CommRingCat.comp_apply, pullΔ_inr, toTensor_tensorBaseChange_ε,
    ← Category.assoc, H.counit_left, Category.id_comp, toExtendScalars_inr]
  rfl

/-- The coassociativity of `Δ`, read in the ring `T ⊗_A Λ`. -/
theorem coassoc_ring : H.Δ ≫ H.toTensor ≫ tensorBaseChange H.ηR H.ηL H.inl (H.ηR ≫ H.inl) rfl ≫
      H.pullΔ H.inr (H.ηR ≫ H.inl) (H.ηR ≫ H.inr) H.isPushout.w.symm rfl =
    H.Δ ≫ H.toTensor ≫ tensorBaseChange H.ηR H.ηL H.Δ (H.ηR ≫ H.inr) H.ηR_Δ := by
  let I2 := (tensorCocone (H.ηR ≫ H.inr) H.ηL).inl
  let J2 := (tensorCocone (H.ηR ≫ H.inr) H.ηL).inr
  have w₁ : H.ηR ≫ H.inl ≫ I2 = H.ηL ≫ H.inr ≫ I2 := by rw [reassoc_of% H.isPushout.w]
  have w₂ : H.ηR ≫ H.inr ≫ I2 = H.ηL ≫ J2 := by
    rw [← Category.assoc]; exact (tensorCocone (H.ηR ≫ H.inr) H.ηL).condition
  have h3 : H.isPushout.desc (H.inl ≫ I2) (H.inr ≫ I2) w₁ = I2 :=
    H.isPushout.hom_ext (IsPushout.inl_desc _ _ _ _) (IsPushout.inr_desc _ _ _ _)
  have h4 : H.toTensor ≫ tensorBaseChange H.ηR H.ηL H.inr (H.ηR ≫ H.inr) rfl =
      H.isPushout.desc (H.inr ≫ I2) J2 w₂ := by
    apply H.isPushout.hom_ext
    · rw [toTensor, IsPushout.inl_desc_assoc, tensorBaseChange, inl_tensorDesc, IsPushout.inl_desc]
    · rw [toTensor, IsPushout.inr_desc_assoc, tensorBaseChange, inr_tensorDesc, IsPushout.inr_desc]
  convert (H.coassoc _ (H.inl ≫ I2) (H.inr ≫ I2) J2 w₁ w₂).symm using 2
  · apply H.isPushout.hom_ext
    · rw [toTensor, IsPushout.inl_desc_assoc, tensorBaseChange, inl_tensorDesc_assoc, pullΔ,
        Category.assoc, inl_tensorDesc, IsPushout.inl_desc]
    · rw [toTensor, IsPushout.inr_desc_assoc, tensorBaseChange, inr_tensorDesc_assoc, pullΔ,
        inr_tensorDesc, IsPushout.inr_desc, h4]
  · apply H.isPushout.hom_ext
    · rw [toTensor, IsPushout.inl_desc_assoc, tensorBaseChange, inl_tensorDesc, IsPushout.inl_desc,
        h3]
    · rw [toTensor, IsPushout.inr_desc_assoc, tensorBaseChange, inr_tensorDesc, IsPushout.inr_desc]

/-- Coassociativity law of the comodule `Λ`; it is the coassociativity of `Δ`. -/
theorem selfψ_coassoc :
    (mC[H.ηL, H.inl, H.ηL ≫ H.inl, rfl]).hom.toNatTrans.app H.leftModule ≫
      pull[H.inl].map H.selfψ ≫
      (mC[H.ηR, H.inl, H.ηR ≫ H.inl, rfl]).inv.toNatTrans.app H.leftModule ≫
      (mC[H.ηL, H.inr, H.ηR ≫ H.inl, H.isPushout.w.symm]).hom.toNatTrans.app H.leftModule ≫
      pull[H.inr].map H.selfψ ≫
      (mC[H.ηR, H.inr, H.ηR ≫ H.inr, rfl]).inv.toNatTrans.app H.leftModule =
    (mC[H.ηL, H.Δ, H.ηL ≫ H.inl, H.ηL_Δ]).hom.toNatTrans.app H.leftModule ≫
      pull[H.Δ].map H.selfψ ≫
      (mC[H.ηR, H.Δ, H.ηR ≫ H.inr, H.ηR_Δ]).inv.toNatTrans.app H.leftModule := by
  rw [H.selfψ_pull H.Δ (H.ηL ≫ H.inl) (H.ηR ≫ H.inr) H.ηL_Δ H.ηR_Δ,
    H.selfψ_pull H.inr (H.ηR ≫ H.inl) (H.ηR ≫ H.inr) H.isPushout.w.symm rfl]
  apply ModuleCat.ExtendScalars.hom_ext
  intro (m : H.Λ)
  refine (congrArg (H.pullψ H.inr (H.ηR ≫ H.inl) (H.ηR ≫ H.inr) H.isPushout.w.symm rfl)
    (congrArg (fun φ ↦ evalHom (R := H.T)
      (X := (ModuleCat.extendScalars (H.ηL ≫ H.inl).hom).obj H.leftModule)
      (Y := (ModuleCat.extendScalars (H.ηR ≫ H.inl).hom).obj H.leftModule) φ
        ((1 : H.T) ⊗ₜ (show H.leftModule from m)))
      (H.selfψ_pull H.inl (H.ηL ≫ H.inl) (H.ηR ≫ H.inl) rfl rfl))).trans ?_
  refine (congrArg (H.pullψ H.inr (H.ηR ≫ H.inl) (H.ηR ≫ H.inr) H.isPushout.w.symm rfl)
    (H.pullψ_apply H.inl _ _ rfl rfl m)).trans ?_
  refine Eq.trans ?_ (H.pullψ_apply H.Δ _ _ H.ηL_Δ H.ηR_Δ m).symm
  have p1 : H.pullΔ H.inl (H.ηL ≫ H.inl) (H.ηR ≫ H.inl) rfl rfl
      ((tensorCocone (H.ηL ≫ H.inl) H.ηL).inr m) =
      (H.Δ ≫ H.toTensor ≫ tensorBaseChange H.ηR H.ηL H.inl (H.ηR ≫ H.inl) rfl) m := by
    rw [← CommRingCat.comp_apply, pullΔ_inr]
  have p2 : H.pullΔ H.inr (H.ηR ≫ H.inl) (H.ηR ≫ H.inr) H.isPushout.w.symm rfl
      ((H.Δ ≫ H.toTensor ≫ tensorBaseChange H.ηR H.ηL H.inl (H.ηR ≫ H.inl) rfl) m) =
      (H.Δ ≫ H.toTensor ≫ tensorBaseChange H.ηR H.ηL H.Δ (H.ηR ≫ H.inr) H.ηR_Δ) m := by
    rw [← CommRingCat.comp_apply, Category.assoc, Category.assoc, coassoc_ring]
  have p3 : H.pullΔ H.Δ (H.ηL ≫ H.inl) (H.ηR ≫ H.inr) H.ηL_Δ H.ηR_Δ
      ((tensorCocone (H.ηL ≫ H.inl) H.ηL).inr m) =
      (H.Δ ≫ H.toTensor ≫ tensorBaseChange H.ηR H.ηL H.Δ (H.ηR ≫ H.inr) H.ηR_Δ) m := by
    rw [← CommRingCat.comp_apply, pullΔ_inr]
  rw [pullψ_toExtendScalars, p1, p2, p3]

/-- The comodule `Λ`: the descent datum of the coproduct `Δ`,
`Λ ⊗_{ηL} Λ → Λ ⊗_{ηR} Λ ≅ Λ ⊗_A Λ`, `λ ⊗ μ ↦ λ Δ(μ)`. Its counit and coassociativity laws are
those of `Δ`. -/
def comoduleSelf : H.Comodule H.leftModule where
  ψ := H.selfψ
  counit := H.selfψ_counit
  coassoc := H.selfψ_coassoc

/-- Agreement: for every Hopf algebroid `(A, Λ)`, `Λ` with the coaction `Δ` (the descent datum
`λ ⊗ μ ↦ λ Δ(μ)`) satisfies the counit and coassociativity laws of a comodule. -/
theorem nonempty_comodule_leftModule {A : CommRingCat.{u}} (H : HopfAlgebroid A) :
    Nonempty (H.Comodule H.leftModule) :=
  ⟨H.comoduleSelf⟩

end HopfAlgebroid

namespace CategoryTheory.Pseudofunctor

variable {Y : Scheme.{u}} {F : LocallyDiscrete (Over Y)ᵒᵖ ⥤ᵖ Cat.{u, u'}}

/-- Under `rep`, a point of `W` over `(p, q)` is determined by the morphism it
classifies. -/
theorem classifiedHom_injective {X : Over Y} (x : F.obj (.mk (op X))) {W : Over (X ⨯ X)}
    (rep : (F.presheafHom ((F.map (prod.fst : X ⨯ X ⟶ X).op.toLoc).toFunctor.obj x)
      ((F.map (prod.snd : X ⨯ X ⟶ X).op.toLoc).toFunctor.obj x)).RepresentableBy W)
    {T : Over Y} {c c' : T ⟶ W.left} {p q : T ⟶ X} (h : c ≫ W.hom = prod.lift p q)
    (h' : c' ≫ W.hom = prod.lift p q)
    (e : classifiedHom x rep c p q h = classifiedHom x rep c' p q h') : c = c' := by
  simp only [classifiedHom, Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] at e
  exact congrArg CommaMorphism.left (rep.homEquiv.injective e)

/-- Characterisation: given `x`, `W`, `rep`, `eA` and `eΛ`, the counit is determined. Any ring map
`ε'` whose spectrum is a section over the diagonal classifying the identity of `x` is `ε`. -/
theorem AdamsPresentation.ε_unique (P : F.AdamsPresentation) (ε' : P.H.Λ ⟶ P.A)
    (h : ∃ (s : P.X ⟶ P.W.left) (hs : s ≫ P.W.hom = prod.lift (𝟙 P.X) (𝟙 P.X)),
      s.left = P.eA.inv ≫ Spec.map ε' ≫ P.eΛ.hom ∧
        classifiedHom P.x P.rep s (𝟙 P.X) (𝟙 P.X) hs = 𝟙 _) :
    ε' = P.H.ε := by
  obtain ⟨s, hs, h₁, h₂⟩ := h
  obtain ⟨s', hs', h₁', h₂'⟩ := P.ε_classifies
  have := classifiedHom_injective P.x P.rep hs hs' (h₂.trans h₂'.symm)
  subst this
  rw [h₁, cancel_epi, cancel_mono] at h₁'
  exact Spec.map_injective h₁'

/-- Agreement: an Adams presentation is a rigidification: `X ≅ Spec A` and `X ×_M X ≅ Spec Λ` are
affine. -/
theorem AdamsPresentation.exists_rigidification (P : F.AdamsPresentation) :
    ∃ R : F.Rigidification, R.toPresentation = P.toPresentation :=
  ⟨{ P.toPresentation with
      isAffine_X := IsAffine.of_isIso P.eA.inv
      isAffine_fibre := ⟨P.W, P.rep, IsAffine.of_isIso P.eΛ.inv⟩ }, rfl⟩

/-- The structure morphism to `Y` of a point `φ ≫ eΛ` of `W`. -/
theorem AdamsPresentation.point_hom (P : F.AdamsPresentation) {Z : Scheme.{u}}
    (φ : Z ⟶ Spec P.H.Λ) :
    (φ ≫ P.eΛ.hom) ≫ P.W.left.hom = φ ≫ Spec.map P.H.ηL ≫ P.eA.hom ≫ P.X.hom := by
  have h1 : P.W.left.hom = P.W.hom.left ≫ (prod.fst : P.X ⨯ P.X ⟶ P.X).left ≫ P.X.hom := by
    rw [Over.w (prod.fst : P.X ⨯ P.X ⟶ P.X), Over.w P.W.hom]
  rw [h1, Category.assoc, reassoc_of% P.fst]

/-- Source and target of a point of `W` lie over the same point of `Y`. -/
theorem AdamsPresentation.ηL_eq_ηR (P : F.AdamsPresentation) :
    Spec.map P.H.ηL ≫ P.eA.hom ≫ P.X.hom = Spec.map P.H.ηR ≫ P.eA.hom ≫ P.X.hom := by
  have h1 : (prod.fst : P.X ⨯ P.X ⟶ P.X).left ≫ P.X.hom =
      (prod.snd : P.X ⨯ P.X ⟶ P.X).left ≫ P.X.hom := by
    rw [Over.w (prod.fst : P.X ⨯ P.X ⟶ P.X), Over.w (prod.snd : P.X ⨯ P.X ⟶ P.X)]
  have := P.eΛ.hom ≫= (P.W.hom.left ≫= h1)
  simp only [← Category.assoc] at this
  rw [Category.assoc P.eΛ.hom, P.fst, Category.assoc P.eΛ.hom, P.snd] at this
  simpa [Category.assoc] using this

/-- Characterisation: given `x`, `W`, `rep`, `eA` and `eΛ`, the coproduct is determined. Any ring
map `Δ'` compatible with the units whose spectrum classifies composition at `R`-points is `Δ`. -/
theorem AdamsPresentation.Δ_unique (P : F.AdamsPresentation) (Δ' : P.H.Λ ⟶ P.H.T)
    (hL : P.H.ηL ≫ Δ' = P.H.ηL ≫ P.H.inl) (hR : P.H.ηR ≫ Δ' = P.H.ηR ≫ P.H.inr)
    (h : ∀ (R : CommRingCat.{u}) (t : Spec R ⟶ Y) (f g : P.H.Λ ⟶ R)
      (w : P.H.ηR ≫ f = P.H.ηL ≫ g) (a b c : Over.mk t ⟶ P.W.left) (p q r : Over.mk t ⟶ P.X)
      (ha : a ≫ P.W.hom = prod.lift p q) (hb : b ≫ P.W.hom = prod.lift q r)
      (hc : c ≫ P.W.hom = prod.lift p r), a.left = Spec.map f ≫ P.eΛ.hom →
        b.left = Spec.map g ≫ P.eΛ.hom →
        c.left = Spec.map (Δ' ≫ P.H.isPushout.desc f g w) ≫ P.eΛ.hom →
        classifiedHom P.x P.rep c p r hc =
          classifiedHom P.x P.rep a p q ha ≫ classifiedHom P.x P.rep b q r hb) :
    Δ' = P.H.Δ := by
  have sw : ∀ {R S S' : CommRingCat.{u}} {Z : Scheme.{u}} (f : P.A ⟶ S) (g : S ⟶ R)
      (f' : P.A ⟶ S') (g' : S' ⟶ R) (k : Spec P.A ⟶ Z), f ≫ g = f' ≫ g' →
      Spec.map g ≫ Spec.map f ≫ k = Spec.map g' ≫ Spec.map f' ≫ k := by
    intro R S S' Z f g f' g' k hfg
    rw [← Spec.map_comp_assoc, hfg, Spec.map_comp_assoc]
  have E := P.ηL_eq_ηR
  have hw := P.H.isPushout.w
  have hd : P.H.isPushout.desc P.H.inl P.H.inr hw = 𝟙 _ :=
    P.H.isPushout.hom_ext (by simp) (by simp)
  have lift_eq : ∀ {t : Spec P.H.T ⟶ Y} (a : Over.mk t ⟶ P.W.left) (p q : Over.mk t ⟶ P.X)
      (φ : Spec P.H.T ⟶ Spec P.H.Λ), a.left = φ ≫ P.eΛ.hom →
      p.left = φ ≫ Spec.map P.H.ηL ≫ P.eA.hom → q.left = φ ≫ Spec.map P.H.ηR ≫ P.eA.hom →
      a ≫ P.W.hom = prod.lift p q := by
    intro t a p q φ ha hp hq
    apply prod.hom_ext
    · ext1
      simp only [Category.assoc, prod.lift_fst, Over.comp_left, ha, hp, P.fst]
    · ext1
      simp only [Category.assoc, prod.lift_snd, Over.comp_left, ha, hq, P.snd]
  let t : Spec P.H.T ⟶ Y := Spec.map P.H.inl ≫ Spec.map P.H.ηL ≫ P.eA.hom ≫ P.X.hom
  have hq : (Spec.map P.H.inl ≫ Spec.map P.H.ηR ≫ P.eA.hom) ≫ P.X.hom = t := by
    simp only [t, Category.assoc, E]
  have hr : (Spec.map P.H.inr ≫ Spec.map P.H.ηR ≫ P.eA.hom) ≫ P.X.hom = t := by
    simp only [t, Category.assoc, ← E]
    rw [sw _ _ _ _ _ hw.symm, E]
  let p : Over.mk t ⟶ P.X := Over.homMk (Spec.map P.H.inl ≫ Spec.map P.H.ηL ≫ P.eA.hom)
    (by simp only [t, Over.mk_hom, Category.assoc])
  let q : Over.mk t ⟶ P.X := Over.homMk (Spec.map P.H.inl ≫ Spec.map P.H.ηR ≫ P.eA.hom) hq
  let r : Over.mk t ⟶ P.X := Over.homMk (Spec.map P.H.inr ≫ Spec.map P.H.ηR ≫ P.eA.hom) hr
  let a : Over.mk t ⟶ P.W.left := Over.homMk (Spec.map P.H.inl ≫ P.eΛ.hom)
    (by rw [P.point_hom]; rfl)
  let b : Over.mk t ⟶ P.W.left := Over.homMk (Spec.map P.H.inr ≫ P.eΛ.hom)
    (by rw [P.point_hom, sw _ _ _ _ _ hw.symm, ← E]; rfl)
  let c : Over.mk t ⟶ P.W.left := Over.homMk (Spec.map P.H.Δ ≫ P.eΛ.hom)
    (by rw [P.point_hom, sw _ _ _ _ _ P.H.ηL_Δ]; rfl)
  let c' : Over.mk t ⟶ P.W.left := Over.homMk (Spec.map Δ' ≫ P.eΛ.hom)
    (by rw [P.point_hom, sw _ _ _ _ _ hL]; rfl)
  have ha : a ≫ P.W.hom = prod.lift p q := lift_eq a p q _ rfl rfl rfl
  have hb : b ≫ P.W.hom = prod.lift q r :=
    lift_eq b q r _ rfl (sw _ _ _ _ _ hw) rfl
  have hc : c ≫ P.W.hom = prod.lift p r :=
    lift_eq c p r _ rfl (sw _ _ _ _ _ P.H.ηL_Δ.symm) (sw _ _ _ _ _ P.H.ηR_Δ.symm)
  have hc' : c' ≫ P.W.hom = prod.lift p r :=
    lift_eq c' p r _ rfl (sw _ _ _ _ _ hL.symm) (sw _ _ _ _ _ hR.symm)
  have e₁ := P.Δ_classifies P.H.T t P.H.inl P.H.inr hw a b c p q r ha hb hc rfl rfl
    (by rw [hd, Category.comp_id]; rfl)
  have e₂ := h P.H.T t P.H.inl P.H.inr hw a b c' p q r ha hb hc' rfl rfl
    (by rw [hd, Category.comp_id]; rfl)
  have := congrArg CommaMorphism.left
    (classifiedHom_injective P.x P.rep hc hc' (e₁.trans e₂.symm))
  exact (Spec.map_injective ((cancel_mono P.eΛ.hom).mp this)).symm

open StackSanity HopfAlgebroid in
/-- The Adams presentation of the point stack over `Spec A`. -/
def pointStackAdamsPresentation (A : CommRingCat.{u}) :
    (pointStack (Spec A)).AdamsPresentation :=
  let X : Over (Spec A) := Over.mk (𝟙 (Spec A))
  have hX : IsTerminal X := Over.mkIdTerminal
  have hfs : (prod.fst : X ⨯ X ⟶ X) = prod.snd := hX.hom_ext _ _
  have : IsIso (prod.fst : X ⨯ X ⟶ X) := isIso_prod_fst_of_isTerminal hX
  have : IsIso (prod.fst : X ⨯ X ⟶ X).left :=
    ((Over.forget _).mapIso (asIso (prod.fst : X ⨯ X ⟶ X))).isIso_hom
  { toPresentation := pointStackPresentation (Spec A)
    W := Over.mk (𝟙 (X ⨯ X))
    rep := pointStackRepresentableBy _ _
    A := A
    H := trivialHopfAlgebroid A
    eA := Iso.refl _
    eΛ := (asIso (prod.fst : X ⨯ X ⟶ X).left).symm
    fst := by
      change inv (prod.fst : X ⨯ X ⟶ X).left ≫ 𝟙 _ ≫ (prod.fst : X ⨯ X ⟶ X).left =
        Spec.map (𝟙 A) ≫ 𝟙 _
      simp
      rfl
    snd := by
      change inv (prod.fst : X ⨯ X ⟶ X).left ≫ 𝟙 _ ≫ (prod.snd : X ⨯ X ⟶ X).left =
        Spec.map (𝟙 A) ≫ 𝟙 _
      rw [← hfs]
      simp
      rfl
    ε_classifies := ⟨prod.lift (𝟙 X) (𝟙 X), Category.comp_id _, by
      change (prod.lift (𝟙 X) (𝟙 X)).left = 𝟙 _ ≫ Spec.map (𝟙 A) ≫
        inv (prod.fst : X ⨯ X ⟶ X).left
      rw [Spec.map_id, Category.id_comp, Category.id_comp]
      refine IsIso.eq_inv_of_hom_inv_id ?_
      rw [← Over.comp_left, show (prod.fst : X ⨯ X ⟶ X) ≫ prod.lift (𝟙 X) (𝟙 X) = 𝟙 _ from
        prod.hom_ext (hX.hom_ext _ _) (hX.hom_ext _ _)]
      rfl,
      pointStackHom_ext _ _⟩
    Δ_classifies := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ pointStackHom_ext _ _
    isAdams := isAdams_trivial A }

open StackSanity in
/-- Degenerate: the point stack over `Spec A` (`Spec A` as a stack over itself) is an Adams stack,
presented by `Spec A → Spec A` with the discrete Hopf algebroid `(A, A)`. So the fields
`ε_classifies` and `Δ_classifies` of an Adams presentation are jointly satisfiable. -/
theorem pointStack_isAdamsStack (A : CommRingCat.{u}) :
    (pointStack (Spec A)).IsAdamsStack :=
  ⟨pointStack_isFpqcAlgebraicStack _, ⟨pointStackAdamsPresentation A⟩⟩

end CategoryTheory.Pseudofunctor

namespace Bialgebra

/-- For `K = k` (trivial `H`) the `K`-coaction of a nested comodule is forced to be
`m ↦ m ⊗ 1` by the counit law. So the category reduces to `(A, A ⊗ Γ₀)`-comodules. -/
theorem NestedComodule.ρ_eq_of_trivial {k A Γ : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing Γ] [Bialgebra k Γ] {ρA : A →ₐ[k] A ⊗[k] k} {σA : A →ₐ[k] A ⊗[k] Γ}
    {ρΓ : Γ →ₐ[k] Γ ⊗[k] k} (N : NestedComodule k A k Γ ρA σA ρΓ) :
    N.ρ = (TensorProduct.rid k N.carrier).symm.toLinearMap := by
  have hc : ∀ y : N.carrier ⊗[k] k, (Coalgebra.counit (R := k) (A := k)).lTensor N.carrier y = y :=
    fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add x y hx hy => rw [map_add, hx, hy]
  refine LinearMap.ext fun m ↦ (TensorProduct.rid k N.carrier).injective ?_
  have hm := congrArg (fun f ↦ f m) N.isCoaction_ρ.2
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hm
  erw [hc] at hm
  simpa using hm

/-- Test (existence half): for `K = k`, with trivial coactions on `A` and `Γ₀`, every
`(A, A ⊗ Γ₀)`-comodule `(M, ψ)` is a nested comodule with `K`-coaction `m ↦ m ⊗ 1`. -/
def NestedComodule.ofTrivial {k A Γ : Type u} [CommRing k] [CommRing A]
    [Algebra k A] [CommRing Γ] [Bialgebra k Γ] (σA : A →ₐ[k] A ⊗[k] Γ) (M : Type u)
    [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M] (ψ : M →ₗ[k] M ⊗[k] Γ)
    (hψ : Coalgebra.IsCoaction ψ)
    (hsmul : ∀ (a : A) (m : M), ψ (a • m) = tensorAct k A Γ M (σA a ⊗ₜ ψ m)) :
    NestedComodule k A k Γ (Algebra.TensorProduct.rid k k A).symm.toAlgHom σA
      (Algebra.TensorProduct.rid k k Γ).symm.toAlgHom where
  carrier := M
  ρ := (TensorProduct.rid k M).symm.toLinearMap
  ψ := ψ
  isCoaction_ρ := ⟨by ext m; simp, by ext m; simp⟩
  isCoaction_ψ := hψ
  ρ_smul a m := by simp [tensorAct]
  ψ_smul := hsmul
  ψ_colinear := by
    ext m
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      LinearMap.rTensor_tmul]
    generalize ψ m = y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul n g => simp
    | add y z hy hz => simp only [TensorProduct.add_tmul, map_add, hy, hz]

end Bialgebra
