import Canon.ClassicalLanglands.DModule.Resolution
import Canon.ClassicalLanglands.DModule.RelativeTensor.Sanity
import Canon.DerivedGeometry.DifferentialOperatorSheaf.Sanity
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Descent
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTor
import Canon.Lemmas.Algebra.Homology.TotalisationSingle
import Mathlib.AlgebraicGeometry.Modules.Presheaf

/-!
# Tests for the derived tensor product on complexes

Over a field it respects quasi-isomorphisms, and in degree zero the cohomology of the complex
of a module is the tensor product with the module. On the affine line, tensoring the structure sheaf
with itself gives a complex which is non-zero in degree zero, and in degree `-1` as well: the
resolution starts with `O ⊗_k O → O`, whose kernel does not vanish.
-/

namespace ClassicalLanglands.ResolutionTests

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry
  DerivedGeometry.DifferentialOperatorSheafTests Opposite TopologicalSpace RelativeTensorTests

attribute [local instance] sectionsAlgebra

/-- The derived tensor product respects quasi-isomorphisms. -/
theorem quasiIso_map {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
    {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
    (T : RelativeBimodule f S.obj R.obj) {K L : CochainComplex (SheafOfModules.{u} R) ℤ}
    (φ : K ⟶ L) [QuasiIso φ] : QuasiIso ((RelativeBimodule.tensorComplex α T).map φ) :=
  DerivedTensor.quasiIso_tensorComplex_map α T φ

/-- For a module in degree zero, the cohomology in degree zero is the tensor product. -/
theorem nonempty_homology_zero_single {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
    {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
    (T : RelativeBimodule f S.obj R.obj) (M : SheafOfModules.{u} R) :
    Nonempty (((RelativeBimodule.tensorComplex α T).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology 0 ≅
      T.sheafTensor.obj M.val) := by
  have h := (quasiIsoAt_iff_isIso_homologyMap _ _).1
      (RelativeBimodule.quasiIsoAt_zero_tensorResolutionAugmentation α T M)
  exact ⟨(HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).mapIso
      ((HomologicalComplex₂.totalisationOnSingleIso (A := SheafOfModules.{u} R)
        (B := SheafOfModules.{u} S) (RelativeBimodule.tensorResolution α T)).app M) ≪≫
    @asIso _ _ _ _ _ h ≪≫
    (HomologicalComplex.homologyFunctorSingleIso _ _ 0).app _⟩

section Regular

variable {Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- `1 ⊗ -` as a morphism of presheaves of modules. -/
def unitTensor (P : PresheafOfModules.{u} R.obj) : P ⟶ (regular R.obj).tensor.obj P :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk' (oneTmul (M := P) U.unop)
        fun m n => (regular R.obj).tmul_add (self U.unop) _ m n)
      naturality := fun _ _ i => AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun m => (oneTmul_restrict _ i.unop m).symm) }
    fun U r m => by
      refine ((regular R.obj).act_tmul (self U.unop) r (1 : R.obj.obj (op U.unop)) m).symm.trans ?_
      refine Eq.trans ?_ ((regular R.obj).smul_tmul (self U.unop) r (1 : R.obj.obj (op U.unop)) m).symm
      refine congrArg (fun s => (regular R.obj).tmul (self U.unop) s m) ?_
      change (1 : R.obj.obj (op U.unop)) * (R.obj.map (𝟙 U)).hom r = r * (1 : R.obj.obj (op U.unop))
      rw [CategoryTheory.Functor.map_id, one_mul, mul_one]
      rfl

instance (P : PresheafOfModules.{u} R.obj) : IsIso (unitTensor P) := by
  have : IsIso ((PresheafOfModules.toPresheaf R.obj).map (unitTensor P)) := by
    have (U : (Opens Y)ᵒᵖ) : IsIso (((PresheafOfModules.toPresheaf R.obj).map (unitTensor P)).app U) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (oneTmul_bijective U.unop)
    exact NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso (unitTensor P) (PresheafOfModules.toPresheaf R.obj)

/-- A presheaf with a non-zero map to a sheaf stays non-zero after tensoring with the regular
bimodule and sheafifying. -/
theorem not_isZero_sheafTensor (P : PresheafOfModules.{u} R.obj) (N : SheafOfModules.{u} R)
    (g : P ⟶ N.val) (hg : g ≠ 0) : ¬ IsZero ((regular R.obj).sheafTensor.obj P) := fun h => by
  apply hg
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  have e : (adj.homEquiv _ N).symm (inv (unitTensor P) ≫ g) = (adj.homEquiv _ N).symm 0 :=
    h.eq_of_src _ _
  have e' : inv (unitTensor P) ≫ g = 0 := (adj.homEquiv _ N).symm.injective e
  exact (cancel_epi (inv (unitTensor P))).1 (e'.trans comp_zero.symm)

end Regular

section Sections

variable {Y : TopCat.{u}} {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}}

/-- The morphism out of the regular module given by a global section. -/
def sectionHom (M : PresheafOfModules.{u} R) (x : M.obj (op ⊤)) :
    PresheafOfModules.unit R ⟶ M :=
  (PresheafOfModules.unitHomEquiv M).symm (PresheafOfModules.sectionsMk
    (fun U => M.map (homOfLE (le_top : U.unop ≤ ⊤)).op x)
    fun U _ i => (M.map_comp_apply (homOfLE (le_top : U.unop ≤ ⊤)).op i x).symm)

theorem sectionHom_app_top (M : PresheafOfModules.{u} R) (x : M.obj (op ⊤)) :
    (sectionHom M x).app (op ⊤) (1 : R.obj (op ⊤)) = x := by
  refine (congrArg (fun s : M.sections => s.1 (op ⊤))
    ((PresheafOfModules.unitHomEquiv M).apply_symm_apply _)).trans ?_
  change M.presheaf.map (𝟙 (op ⊤)) x = x
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem sectionHom_comp_eq_zero {M N : PresheafOfModules.{u} R} (x : M.obj (op ⊤)) (φ : M ⟶ N)
    (h : φ.app (op ⊤) x = 0) : sectionHom M x ≫ φ = 0 := by
  apply (PresheafOfModules.unitHomEquiv N).injective
  refine Subtype.ext (funext fun U => ?_)
  change φ.app U ((1 : R.obj U) • (M.map (homOfLE (le_top : U.unop ≤ ⊤)).op x : M.obj U)) = 0
  rw [one_smul, PresheafOfModules.naturality_apply, h, map_zero]
  rfl

theorem action_tensor_sub {k : Type u} [CommRing k] (α : constRing Y k ⟶ R) {U : Opens Y}
    (r : R.obj (op U)) :
    inducedActionApp α (PresheafOfModules.unit R) U
        (inducedTmul α (PresheafOfModules.unit R) le_rfl r (1 : R.obj (op U)) -
          inducedTmul α (PresheafOfModules.unit R) le_rfl (1 : R.obj (op U)) r) = 0 := by
  refine (map_sub _ _ _).trans ((congrArg₂ (· - ·)
    (inducedActionApp_tmul α (PresheafOfModules.unit R) le_rfl r (1 : R.obj (op U)))
    (inducedActionApp_tmul α (PresheafOfModules.unit R) le_rfl (1 : R.obj (op U)) r)).trans ?_)
  change r * (R.map (𝟙 (op U))).hom 1 - 1 * (R.map (𝟙 (op U))).hom r = 0
  rw [CategoryTheory.Functor.map_id]
  simp

theorem id_unit_ne_zero [Nontrivial (R.obj (op ⊤))] : 𝟙 (PresheafOfModules.unit R) ≠ 0 := fun e =>
  one_ne_zero (α := R.obj (op ⊤))
    (congrArg (fun φ : PresheafOfModules.unit R ⟶ PresheafOfModules.unit R =>
      φ.app (op ⊤) (1 : R.obj (op ⊤))) e)

end Sections

section Scheme

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The structure sheaf, as a sheaf of rings. -/
abbrev ringSheaf : Sheaf (Opens.grothendieckTopology X.left.carrier) RingCat.{u} :=
  X.left.ringCatSheaf

/-- The scalars as sections of the structure sheaf. -/
def scalars : constRing X.left.carrier k ⟶ (ringSheaf X).obj where
  app U := RingCat.ofHom (algebraMap k Γ(X.left, U.unop))
  naturality _ _ i := RingCat.hom_ext (RingHom.ext fun c =>
    ((restrictSections X i.unop.le).commutes c).symm)

/-- The structure sheaf, as a presheaf of modules. -/
abbrev structureModule : PresheafOfModules.{u} (ringSheaf X).obj :=
  PresheafOfModules.unit _

variable {X} (P : differentialOperatorsOn X ⊤)

/-- `(r, m) ↦ r * P (m|U)`. -/
def operatorPairing {U V : X.left.Opens} (h : U ≤ V) :
    Γ(X.left, U) →+ Γ(X.left, V) →+ Γ(X.left, U) :=
  AddMonoidHom.mk' (fun r => ((AddMonoidHom.mulLeft r).comp
      (P.1 ⟨U, le_top⟩).toAddMonoidHom).comp (restrictSections X h).toRingHom.toAddMonoidHom)
    fun r r' => AddMonoidHom.ext fun _ => add_mul r r' _

theorem operatorPairing_scalar {U V : X.left.Opens} (h : U ≤ V) (t : Γ(X.left, U)) (c : k)
    (m : Γ(X.left, V)) :
    operatorPairing P h (t * algebraMap k Γ(X.left, U) c) m =
      operatorPairing P h t (algebraMap k Γ(X.left, V) c * m) := by
  change t * algebraMap k Γ(X.left, U) c * P.1 ⟨U, le_top⟩ (restrictSections X h m) =
    t * P.1 ⟨U, le_top⟩ (restrictSections X h (algebraMap k Γ(X.left, V) c * m))
  rw [map_mul, AlgHom.commutes, ← Algebra.smul_def, map_smul, Algebra.smul_def, mul_assoc]

theorem restrictSections_mul_apply {U U' V : X.left.Opens} (h : U ≤ V) (h' : U' ≤ U)
    (r : Γ(X.left, U)) (m : Γ(X.left, V)) :
    restrictSections X h' r * P.1 ⟨U', le_top⟩ (restrictSections X (h'.trans h) m) =
      restrictSections X h' (r * P.1 ⟨U, le_top⟩ (restrictSections X h m)) := by
  rw [map_mul, P.2.1 ⟨U, le_top⟩ ⟨U', le_top⟩ h', restrictSections_restrictSections]

/-- `r ⊗ m ↦ r * P m` on one open. -/
def operatorApp (U : X.left.Opens) :
    (scalarBimodule (scalars X)).TensorObj
        ((PresheafOfModules.restrictScalars (scalars X)).obj (structureModule X)) U →ₗ[
      (ringSheaf X).obj.obj (op U)] (structureModule X).obj (op U) :=
  (scalarBimodule (scalars X)).lift (RingHom.id _) (fun V => operatorPairing P (U := U) (V := V.1) V.2)
    (fun _ s t _ => mul_assoc (show Γ(X.left, U) from s) (show Γ(X.left, U) from t) _)
    (fun V c t m => operatorPairing_scalar P (U := U) (V := V.1) V.2 t c m)
    (fun V V' j t m => congrArg (fun s => (show Γ(X.left, U) from t) * P.1 ⟨U, le_top⟩ s)
      (restrictSections_restrictSections X j.le V'.2 (show Γ(X.left, V.1) from m)).symm)

theorem operatorApp_tmul {U V : X.left.Opens} (h : U ≤ V) (r : Γ(X.left, U)) (m : Γ(X.left, V)) :
    operatorApp P U (inducedTmul (scalars X) (structureModule X) h r m) =
      r * P.1 ⟨U, le_top⟩ (restrictSections X h m) :=
  (scalarBimodule (scalars X)).lift_tmul _ _ _ _ _ _ _ _

/-- `r ⊗ m ↦ r * P m`. -/
def operatorMap : (induced (scalars X)).obj (structureModule X) ⟶ structureModule X :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (operatorApp P U.unop).toAddMonoidHom
      naturality := fun U U' i => AddCommGrpCat.hom_ext (inducedTmul_ext (scalars X)
        fun V hV r m => by
          change operatorApp P U'.unop ((scalarBimodule (scalars X)).restrict i.unop
              (inducedTmul (scalars X) (structureModule X) hV r m)) =
            restrictSections X i.unop.le
              (operatorApp P U.unop (inducedTmul (scalars X) (structureModule X) hV r m))
          refine (congrArg (operatorApp P U'.unop) (restrict_inducedTmul (scalars X)
            (structureModule X) i.unop hV r m)).trans ((operatorApp_tmul P _ _ _).trans ?_)
          exact (restrictSections_mul_apply P hV i.unop.le r m).trans
            (congrArg (restrictSections X i.unop.le) (operatorApp_tmul P hV r m).symm)) }
    fun U s x => (operatorApp P U.unop).map_smul s x

variable (f : Γ(X.left, ⊤))

/-- The element `f ⊗ 1 - 1 ⊗ f`. -/
def diagonalElement :
    (scalarBimodule (scalars X)).TensorObj
      ((PresheafOfModules.restrictScalars (scalars X)).obj (structureModule X)) (⊤ : X.left.Opens) :=
  inducedTmul (scalars X) (structureModule X) (le_refl (⊤ : X.left.Opens)) f (1 : Γ(X.left, ⊤)) -
    inducedTmul (scalars X) (structureModule X) (le_refl (⊤ : X.left.Opens)) (1 : Γ(X.left, ⊤)) f

/-- The action kills `f ⊗ 1 - 1 ⊗ f`. -/
theorem action_diagonalElement :
    inducedActionApp (scalars X) (structureModule X) ⊤ (diagonalElement f) = 0 :=
  action_tensor_sub (scalars X) f

/-- When `f` has non-zero `f P(1) - P(f)`, the first syzygy of the structure sheaf has a non-zero
map to it. -/
theorem kernelMap_ne_zero (h : f * P.1 ⟨⊤, le_rfl⟩ 1 - P.1 ⟨⊤, le_rfl⟩ f ≠ 0) :
    (inducedAction (scalars X)).app (kernel ((inducedAction (scalars X)).app (structureModule X))) ≫
      kernel.ι ((inducedAction (scalars X)).app (structureModule X)) ≫ operatorMap P ≠ 0 := by
  intro e
  have e0 : kernel.ι ((inducedAction (scalars X)).app (structureModule X)) ≫ operatorMap P = 0 :=
    (cancel_epi ((inducedAction (scalars X)).app
      (kernel ((inducedAction (scalars X)).app (structureModule X))))).1 (e.trans comp_zero.symm)
  let s := sectionHom ((induced (scalars X)).obj (structureModule X)) (diagonalElement f)
  have hs : s ≫ (inducedAction (scalars X)).app (structureModule X) = 0 :=
    sectionHom_comp_eq_zero _ _ (action_diagonalElement f)
  have e' : s ≫ operatorMap P = 0 := by
    rw [← kernel.lift_ι _ s hs, Category.assoc, e0, comp_zero]
  apply h
  have e'' : operatorApp P ⊤ (diagonalElement f) = 0 :=
    (congrArg (operatorApp P ⊤) (sectionHom_app_top
      ((induced (scalars X)).obj (structureModule X)) (diagonalElement f))).symm.trans
      (congrArg (fun φ : structureModule X ⟶ structureModule X =>
        φ.app (op (⊤ : X.left.Opens)) (1 : (ringSheaf X).obj.obj (op ⊤))) e')
  have e3 : f * P.1 ⟨⊤, le_top⟩ (restrictSections X (le_refl (⊤ : X.left.Opens)) 1) -
      1 * P.1 ⟨⊤, le_top⟩ (restrictSections X (le_refl (⊤ : X.left.Opens)) f) = 0 :=
    (((map_sub (operatorApp P ⊤) _ _).trans (congrArg₂ (· - ·)
      (operatorApp_tmul P (le_refl (⊤ : X.left.Opens)) f (1 : Γ(X.left, ⊤)))
      (operatorApp_tmul P (le_refl (⊤ : X.left.Opens)) (1 : Γ(X.left, ⊤)) f))).symm.trans e'')
  simpa [restrictSections_self] using e3

end Scheme

section Total

variable {C : Type*} [Category C] [Preadditive C]
  (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
  [K.HasTotal (ComplexShape.up ℤ)]

/-- A summand of a zero term of the total complex is zero. -/
theorem isZero_of_isZero_total (p q n : ℤ) (h : p + q = n)
    (hn : IsZero ((K.total (ComplexShape.up ℤ)).X n)) : IsZero ((K.X p).X q) := by
  let π : (K.total (ComplexShape.up ℤ)).X n ⟶ (K.X p).X q := K.totalDesc fun i j _ =>
    if e : i = p ∧ j = q then eqToHom (by rw [e.1, e.2]) else 0
  rw [IsZero.iff_id_eq_zero]
  have hπ : K.ιTotal (ComplexShape.up ℤ) p q n h ≫ π = 𝟙 _ := by simp [π]
  rw [← hπ, hn.eq_of_src π 0, comp_zero]

end Total

/-- On some sheaf of rings, for a complex concentrated in degree zero, the derived tensor product
is non-zero in degree zero and in degree `-1`. -/
theorem exists_tensorComplex_ne_zero (k : Type u) [Field k] :
    ∃ (Y : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})
      (α : constRing Y k ⟶ R.obj) (T : RelativeBimodule (𝟙 Y) R.obj R.obj)
      (K : CochainComplex (SheafOfModules.{u} R) ℤ), (∀ p : ℤ, p ≠ 0 → IsZero (K.X p)) ∧
        ¬ IsZero (((RelativeBimodule.tensorComplex α T).obj K).X 0) ∧
        ¬ IsZero (((RelativeBimodule.tensorComplex α T).obj K).X (-1)) := by
  let X := specOver k (Polynomial k)
  let O := SheafOfModules.unit (ringSheaf X)
  let K : CochainComplex (SheafOfModules.{u} (ringSheaf X)) ℤ :=
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj O
  let T := regular (ringSheaf X).obj
  let G (n : ℕ) := (inducedResolution (scalars X)).chainComplexFunctor ⋙
    HomologicalComplex.eval _ _ n ⋙ T.sheafTensor
  have key : ∀ (n : ℕ) (q : ℤ), q = -(n : ℤ) →
      IsZero (((RelativeBimodule.tensorComplex (scalars X) T).obj K).X q) →
        IsZero ((G n).obj (structureModule X)) := fun n q hq hz => by
    refine (isZero_of_isZero_total ((RelativeBimodule.tensorBicomplex (scalars X) T).obj K)
      0 q q (zero_add q) hz).of_iso ?_
    exact (G n).mapIso ((SheafOfModules.forget _).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 O).symm) ≪≫
      T.sheafTensor.mapIso (HomologicalComplex.extendXIso _ ComplexShape.embeddingDownNat
        (i := n) (i' := q) hq.symm).symm
  refine ⟨_, ringSheaf X, scalars X, T, K,
    fun p hp => HomologicalComplex.isZero_single_obj_X _ _ _ _ hp, fun hz => ?_, fun hz => ?_⟩
  · refine not_isZero_sheafTensor ((induced (scalars X)).obj (structureModule X)) O
      ((inducedAction (scalars X)).app (structureModule X)) (fun e => ?_)
      ((key 0 0 rfl hz).of_iso (T.sheafTensor.mapIso
        ((inducedResolution (scalars X)).chainComplexXZeroIso (structureModule X)).symm))
    have : Nontrivial ((ringSheaf X).obj.obj (op ⊤)) := (Scheme.ΓSpecIso
      (CommRingCat.of (Polynomial k))).commRingCatIsoToRingEquiv.surjective.nontrivial
    refine id_unit_ne_zero (R := (ringSheaf X).obj)
      ((cancel_epi ((inducedAction (scalars X)).app (structureModule X))).1 ?_)
    exact ((Category.comp_id _).trans e).trans comp_zero.symm
  · refine not_isZero_sheafTensor
      ((induced (scalars X)).obj (kernel ((inducedAction (scalars X)).app (structureModule X)))) O _
      (kernelMap_ne_zero (derivationOperator Polynomial.derivative')
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X) ?_)
      ((key 1 (-1) rfl hz).of_iso (T.sheafTensor.mapIso
        ((inducedResolution (scalars X)).chainComplexXOneIso (structureModule X)).symm))
    intro h
    have hd := derivationOperator_apply (k := k) (A := Polynomial k) Polynomial.derivative'
    have h1 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom.hom h
    have h0 := (hd 1)
    simp at h0
    rw [hd, h0] at h1
    simp at h1

end

end ClassicalLanglands.ResolutionTests
