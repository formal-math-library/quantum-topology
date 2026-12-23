import Canon.ClassicalLanglands.DModule.IntegrableConnection
import Canon.ClassicalLanglands.ConnectionLineBundle
import Canon.ClassicalLanglands.DModule.Holonomic.Sanity
import Canon.AlgebraicGeometry.Modules.VectorBundle.Sanity
import Canon.Lemmas.ClassicalLanglands.DeRham.Tautological
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionHolonomic
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.HorizontalSections

/-!
# Tests for integrable connections

On a smooth scheme over a field of characteristic zero the integrable connections are the vector
bundles with a flat connection: the vector fields act on an integrable connection by one, and every
flat connection on a vector bundle arises in this way from an integrable connection, unique up to a
unique isomorphism.

A matrix `Ω` of one-forms with `dΩ + Ω ∧ Ω = 0` gives the connection `d + Ω` on `O^n`; on a curve
every matrix does. Other examples are `O` with `d + df` for a function `f`, the zero module, and a
connection on two points whose bundle is not free, the rank being one at one of them only.

A quasi-coherent `D`-module is an integrable connection as soon as its sections over affine opens
are finitely generated over the functions. So quasi-coherent submodules and quotients of integrable
connections are again such, as are extensions, and all of them are holonomic. An infinite sum of
copies of `O`, the module `D` of affine space of positive dimension and the functions on the affine
line with poles at the origin are none.
-/

section

universe u

noncomputable section

namespace ClassicalLanglands.IntegrableConnectionTests

open AlgebraicGeometry CategoryTheory DerivedGeometry HolonomicTests Opposite TopologicalSpace
open scoped CategoryTheory.Limits

attribute [local instance] sectionsAlgebra operatorsRing
  Limits.HasFiniteBiproducts.of_hasFiniteProducts

theorem isIntegrableConnection_structureModule {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) : IsIntegrableConnection (structureModule X) := by
  refine (Scheme.Modules.isVectorBundle_free (X := X.left) PUnit.{u + 1}).of_iso ?_
  exact (Limits.coproductUniqueIso fun _ : PUnit.{u + 1} =>
    SheafOfModules.unit X.left.ringCatSheaf) ≪≫ (forgetActionStructureModuleIso X).symm

local instance forgetAction_additive {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) : (forgetAction X).Additive where

/-- The zero module is an integrable connection, of rank zero. -/
theorem isIntegrableConnection_of_isZero {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : Limits.IsZero M) : IsIntegrableConnection M :=
  Scheme.Modules.isVectorBundle_of_isZero ((forgetAction X).map_isZero hM)

/-- A finite sum of copies of `O` is an integrable connection, of any finite rank. -/
theorem isIntegrableConnection_biproduct_structureModule {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) (n : ℕ) :
    IsIntegrableConnection (⨁ fun _ : Fin n => structureModule X) := by
  refine (Scheme.Modules.isVectorBundle_free (X := X.left) (ULift.{u} (Fin n))).of_iso ?_
  let F : Fin n → X.left.Modules := fun _ => (forgetAction X).obj (structureModule X)
  exact (Limits.Sigma.whiskerEquiv (g := F) Equiv.ulift
      fun _ => forgetActionStructureModuleIso X) ≪≫
    (Limits.biproduct.isoCoproduct F).symm ≪≫ ((forgetAction X).mapBiproduct _).symm

section FlatConnections

open AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {E : X.left.Modules}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Derivatives of the sections of `E` along vector fields, additive in both. -/
abbrev Derivatives (E : X.left.Modules) : Type u :=
  ∀ U : X.left.Opens, vectorFields X U →+ Γ(E, U) →+ Γ(E, U)

/-- The derivatives of the sections of `E` along vector fields are a flat connection. -/
structure IsFlat (nabla : Derivatives E) : Prop where
  restrict {U V : X.left.Opens} (h : V ≤ U) (v : vectorFields X U) (s : Γ(E, U)) :
    restrictModuleSection E h (nabla U v s) =
      nabla V (restrictVectorField h v) (restrictModuleSection E h s)
  smul {U : X.left.Opens} (a : Γ(X.left, U)) (v : vectorFields X U) (s : Γ(E, U)) :
    nabla U (a • v) s = a • nabla U v s
  leibniz {U : X.left.Opens} (v : vectorFields X U) (a : Γ(X.left, U)) (s : Γ(E, U)) :
    nabla U v (a • s) = vectorFieldApply v a • s + a • nabla U v s
  bracket {U : X.left.Opens} (v w : vectorFields X U) (s : Γ(E, U)) :
    nabla U ⁅v, w⁆ s = nabla U v (nabla U w s) - nabla U w (nabla U v s)

/-- The vector fields act on the `D`-module `M`, whose underlying `O`-module is `E`, by `nabla`. -/
def ActsBy (nabla : Derivatives E) (e : (forgetAction X).obj M ≅ E) : Prop :=
  ∀ (U : X.left.Opens) (v : vectorFields X U) (s : DSections M U),
    e.hom.app U (vectorFieldSMul M v s) = nabla U v (e.hom.app U s)

variable {nabla : Derivatives E} {e : (forgetAction X).obj M ≅ E}

/-- The action of the vector fields on the sections of a `D`-module. -/
def fieldAction (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Derivatives ((forgetAction X).obj M) := fun U =>
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun s => vectorFieldSMul M v (s : DSections M U))
      fun _ _ => smul_add (A := DSections M U) _ _ _)
    fun _ _ => AddMonoidHom.ext fun s =>
      add_smul (R := (differentialOperatorSheaf X).obj.obj (op U)) (M := DSections M U) _ _ s

theorem fieldAction_restrict {U V : X.left.Opens} (h : V ≤ U) (v : vectorFields X U)
    (s : Γ((forgetAction X).obj M, U)) :
    restrictModuleSection ((forgetAction X).obj M) h (fieldAction M U v s) =
      fieldAction M V (restrictVectorField h v)
        (restrictModuleSection ((forgetAction X).obj M) h s) :=
  restrictDSection_operatorSMul (M := M) h v.1 s

theorem fieldAction_smul {U : X.left.Opens} (a : Γ(X.left, U)) (v : vectorFields X U)
    (s : Γ((forgetAction X).obj M, U)) : fieldAction M U (a • v) s = a • fieldAction M U v s :=
  vectorFieldSMul_smul M a v s

theorem fieldAction_leibniz {U : X.left.Opens} (v : vectorFields X U) (a : Γ(X.left, U))
    (s : Γ((forgetAction X).obj M, U)) : fieldAction M U v (a • s) =
      vectorFieldApply v a • s + a • fieldAction M U v s :=
  vectorFieldSMul_functionSMul M v a s

theorem fieldAction_bracket {U : X.left.Opens} (v w : vectorFields X U)
    (s : Γ((forgetAction X).obj M, U)) : fieldAction M U ⁅v, w⁆ s =
      fieldAction M U v (fieldAction M U w s) - fieldAction M U w (fieldAction M U v s) :=
  (sub_smul (R := (differentialOperatorSheaf X).obj.obj (op U)) (M := DSections M U)
    (v.1 * w.1) (w.1 * v.1) s).trans (congrArg₂ (· - ·)
      (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) (β := DSections M U) v.1 w.1 s)
      (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) (β := DSections M U) w.1 v.1 s))

theorem isFlat_fieldAction (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsFlat (fieldAction M) where
  restrict := fieldAction_restrict
  smul := fieldAction_smul
  leibniz := fieldAction_leibniz
  bracket := fieldAction_bracket

theorem actsBy_fieldAction (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ActsBy (fieldAction M) (Iso.refl ((forgetAction X).obj M)) :=
  fun _ _ _ => rfl

/-- The vector fields act on an integrable connection by a flat connection on a vector bundle, and
this makes a `D`-module an integrable connection. -/
theorem isIntegrableConnection_iff_exists_isFlat : IsIntegrableConnection M ↔
    ∃ (E : X.left.Modules) (nabla : Derivatives E) (e : (forgetAction X).obj M ≅ E),
      Scheme.Modules.IsVectorBundle E ∧ IsFlat nabla ∧ ActsBy nabla e := by
  constructor
  · intro hM
    exact ⟨_, fieldAction M, Iso.refl _, hM, isFlat_fieldAction M, actsBy_fieldAction M⟩
  · rintro ⟨E, nabla, e, hE, -, -⟩
    exact Scheme.Modules.IsVectorBundle.of_iso e.symm hE

theorem le_id (U : X.left.Opens) : U ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U :=
  le_refl U

theorem pullSection_le_id {U : X.left.Opens} (a : Γ(X.left, U)) :
    pullSection (𝟙 X) (le_id U) a = a :=
  (pullSection_id (le_id U) a).trans (restrictSections_self X U a)

/-- A connection along the identity of `X` is a flat connection. -/
theorem isFlat_connectionAlong {S : Over (Spec (CommRingCat.of k))} {q : X ⟶ S}
    (C : ConnectionAlong (𝟙 X) q E) : IsFlat fun U => C.act (le_id U) where
  restrict {U V} h v s := (C.act_map (le_id U) h v s).trans (C.act_restrict h (le_id V) v _).symm
  smul {U} a v s := (C.act_smul (le_id U) a v s).trans
    (congrArg (fun b : Γ(X.left, U) => b • C.act (le_id U) v s) (pullSection_le_id a))
  leibniz {U} v a s := (congrArg (fun b : Γ(X.left, U) => C.act (le_id U) v (b • s))
    (pullSection_le_id a)).symm.trans ((C.act_leibniz (le_id U) a v s).trans
      (congrArg₂ (fun b b' : Γ(X.left, U) => b • s + b' • C.act (le_id U) v s)
        (pullSection_le_id (vectorFieldApply v a)) (pullSection_le_id a)))
  bracket {U} v w s := C.act_lie (le_id U) v w s

/-- The flat connection, for the construction of its `D`-module. -/
def IsFlat.toFlatConnection (h : IsFlat nabla) : FlatConnection E where
  app U v hv := nabla U ⟨v, hv⟩
  res i v hv s := h.restrict i ⟨v, hv⟩ s
  app_add {U _ _} hv hw s := DFunLike.congr_fun (map_add (nabla U) ⟨_, hv⟩ ⟨_, hw⟩) s
  app_mulOn a _ hv s := h.smul a ⟨_, hv⟩ s
  leibniz hv a s := h.leibniz ⟨_, hv⟩ a s
  flat hv hw s := (h.bracket ⟨_, hv⟩ ⟨_, hw⟩ s).symm

attribute [local instance] FlatConnection.sectionsModule in
/-- Operators generated by functions and vector fields act through the connection. -/
theorem app_operatorSMul_of_mem (h : IsFlat nabla) (he : ActsBy nabla e) {W : X.left.Opens}
    {z : FlatConnection.Pairs E W} (hz : z ∈ h.toFlatConnection.pairs W)
    (V : {V : X.left.Opens // V ≤ W}) (s : DSections M V.1) :
    e.hom.app V.1 (operatorSMul M (restrictOperators X V.2 z.1) s) = z.2 V (e.hom.app V.1 s) := by
  have hfun (a : Γ(X.left, W)) (s : DSections M V.1) :
      e.hom.app V.1 (operatorSMul M (restrictOperators X V.2 (mulOn X W a)) s) =
        (FlatConnection.functionPair E W a).2 V (e.hom.app V.1 s) :=
    (congrArg (fun P => e.hom.app V.1 (operatorSMul M P s)) (restrictOperators_mulOn V.2 a)).trans
      (e.hom.app_smul (restrictSections X V.2 a) s)
  induction hz using Algebra.adjoin_induction generalizing s with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨⟨v, hv⟩, rfl⟩
    · exact hfun a s
    · exact he V.1 ⟨_, hv.restrict V.2⟩ s
  | algebraMap r =>
    rw [← AlgHom.commutes (FlatConnection.functionPair E W) r]
    exact hfun _ s
  | add a b _ _ ha hb =>
    refine Eq.trans ?_ ((map_add (e.hom.app V.1).hom _ _).trans (congrArg₂ (· + ·) (ha s) (hb s)))
    exact congrArg (e.hom.app V.1) (add_smul (R := (differentialOperatorSheaf X).obj.obj (op V.1))
      (restrictOperators X V.2 a.1) (restrictOperators X V.2 b.1) s)
  | mul a b _ _ ha hb =>
    refine Eq.trans ?_ ((ha _).trans (congrArg (a.2 V) (hb s)))
    exact congrArg (e.hom.app V.1) (mul_smul
      (show (differentialOperatorSheaf X).obj.obj (op V.1) from restrictOperators X V.2 a.1)
      (show (differentialOperatorSheaf X).obj.obj (op V.1) from restrictOperators X V.2 b.1) s)

variable [CharZero k] [Smooth X.hom]

/-- All operators act through the connection. -/
theorem app_operatorSMul (h : IsFlat nabla) (he : ActsBy nabla e) {W : X.left.Opens}
    (P : differentialOperatorsOn X W) (s : DSections M W) :
    e.hom.app W (operatorSMul M P s) = h.toFlatConnection.act P (e.hom.app W s) := by
  refine FlatConnection.sections_ext fun p hp => ?_
  obtain ⟨T, hTW, hpT, hT, n, ⟨x⟩⟩ := exists_coordinates_le X hp
  obtain ⟨z, hz, hzP⟩ := h.toFlatConnection.exists_pair hT x (restrictOperators X hTW P)
  refine ⟨T, hTW, hpT, ?_⟩
  have h' := app_operatorSMul_of_mem h he hz ⟨T, le_rfl⟩ (restrictDSection M hTW s)
  have hs : E.res hTW (e.hom.app W s) = e.hom.app T (restrictDSection M hTW s) :=
    res_app e.hom hTW s
  rw [h.toFlatConnection.res_act, ← hzP, h.toFlatConnection.act_eq hz, hs, ← h', hzP]
  exact (res_app e.hom hTW _).trans
    (congrArg (e.hom.app T) (restrictDSection_operatorSMul (M := M) hTW P s))

/-- A `D`-module on which the vector fields act by the connection is isomorphic to the one made
from the connection. -/
theorem exists_iso_toDModule (h : IsFlat nabla) (he : ActsBy nabla e) :
    ∃ f : M ≅ h.toFlatConnection.toDModule,
      (forgetAction X).map f.hom ≫ h.toFlatConnection.forgetIso.hom = e.hom := by
  let f : M ⟶ h.toFlatConnection.toDModule :=
    ⟨PresheafOfModules.homMk e.hom.mapPresheaf fun _ P s => app_operatorSMul h he P s⟩
  have hf : (forgetAction X).map f ≫ h.toFlatConnection.forgetIso.hom = e.hom :=
    hom_ext _ _ fun _ => rfl
  have : IsIso ((forgetAction X).map f) := by
    rw [← Iso.eq_comp_inv] at hf
    rw [hf]
    infer_instance
  have : (forgetAction X ⋙ toAbSheaf (X := X.left)).ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X)).ReflectsIsomorphisms
  have : IsIso ((forgetAction X ⋙ toAbSheaf (X := X.left)).map f) :=
    inferInstanceAs (IsIso ((toAbSheaf (X := X.left)).map ((forgetAction X).map f)))
  have : IsIso f := isIso_of_reflects_iso f (forgetAction X ⋙ toAbSheaf (X := X.left))
  exact ⟨asIso f, hf⟩

/-- **Vector bundles with a flat connection are integrable connections.** There is an integrable
connection with underlying bundle `E` on which the vector fields act by `nabla`, and any other such
`D`-module is isomorphic to it by exactly one isomorphism over `E`. -/
theorem exists_isIntegrableConnection_of_isFlat (hE : Scheme.Modules.IsVectorBundle E)
    (h : IsFlat nabla) :
    ∃ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (e : (forgetAction X).obj M ≅ E),
      IsIntegrableConnection M ∧ ActsBy nabla e ∧
        ∀ (M' : SheafOfModules.{u} (differentialOperatorSheaf X))
          (e' : (forgetAction X).obj M' ≅ E), ActsBy nabla e' →
            ∃! f : M' ≅ M, (forgetAction X).map f.hom ≫ e.hom = e'.hom := by
  refine ⟨h.toFlatConnection.toDModule, h.toFlatConnection.forgetIso,
    Scheme.Modules.IsVectorBundle.of_iso h.toFlatConnection.forgetIso.symm hE,
    fun U v s => h.toFlatConnection.act_vectorField v.2 s, fun M' e' he' => ?_⟩
  obtain ⟨f, hf⟩ := exists_iso_toDModule h he'
  refine ⟨f, hf, fun g hg => Iso.ext ?_⟩
  have : (forgetAction X ⋙ toAbSheaf (X := X.left)).Faithful :=
    inferInstanceAs (SheafOfModules.toSheaf (differentialOperatorSheaf X)).Faithful
  have := Functor.Faithful.of_comp (forgetAction X) (toAbSheaf (X := X.left))
  exact (forgetAction X).map_injective ((cancel_mono _).1 (hg.trans hf.symm))

/-- In particular the connections in the sense of `ConnectionAlong` on a vector bundle are
integrable connections. -/
theorem exists_isIntegrableConnection_of_connectionAlong {S : Over (Spec (CommRingCat.of k))}
    {q : X ⟶ S} (C : ConnectionAlong (𝟙 X) q E) (hE : Scheme.Modules.IsVectorBundle E) :
    ∃ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (e : (forgetAction X).obj M ≅ E),
      IsIntegrableConnection M ∧ ActsBy (fun U => C.act (le_id U)) e :=
  have ⟨M, e, hM, he, _⟩ := exists_isIntegrableConnection_of_isFlat hE (isFlat_connectionAlong C)
  ⟨M, e, hM, he⟩

end FlatConnections

section TrivialBundle

open AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens} {n : ℕ}

/-- `n` copies of the functions. -/
def copies (X : Over (Spec (CommRingCat.of k))) (n : ℕ) : Fin n → X.left.Modules :=
  fun _ => SheafOfModules.unit X.left.ringCatSheaf

/-- The trivial bundle `O^n`. -/
def trivialBundle (X : Over (Spec (CommRingCat.of k))) (n : ℕ) : X.left.Modules :=
  ⨁ copies X n

/-- A component of a section of the trivial bundle. -/
def component (i : Fin n) (U : X.left.Opens) : Γ(trivialBundle X n, U) →+ Γ(X.left, U) :=
  ((Limits.biproduct.π (copies X n) i).app U).hom

/-- The section of the trivial bundle with given components. -/
def ofComponents (U : X.left.Opens) (a : Fin n → Γ(X.left, U)) : Γ(trivialBundle X n, U) :=
  ∑ i, (Limits.biproduct.ι (copies X n) i).app U (a i)

theorem component_ofComponents (a : Fin n → Γ(X.left, U)) (i : Fin n) :
    component i U (ofComponents U a) = a i := by
  refine (map_sum (component i U) _ _).trans ((Finset.sum_eq_single i (fun j _ hij => ?_)
    fun h => absurd (Finset.mem_univ i) h).trans ?_)
  · exact congrArg (fun f : copies X n j ⟶ copies X n i => f.app U (a j))
      (Limits.biproduct.ι_π_ne (copies X n) hij)
  · exact congrArg (fun f : copies X n i ⟶ copies X n i => f.app U (a i))
      (Limits.biproduct.ι_π_self (copies X n) i)

theorem ofComponents_component (s : Γ(trivialBundle X n, U)) :
    ofComponents U (fun i => component i U s) = s := by
  let e : (⨁ copies X n ⟶ ⨁ copies X n) →+ Γ(⨁ copies X n, U) :=
    AddMonoidHom.mk' (fun h => h.app U s) fun _ _ => rfl
  exact (map_sum e _ _).symm.trans (congrArg e Limits.biproduct.total)

theorem ext_component {s s' : Γ(trivialBundle X n, U)}
    (h : ∀ i, component i U s = component i U s') : s = s' :=
  (ofComponents_component s).symm.trans
    ((congrArg (ofComponents U) (funext h)).trans (ofComponents_component s'))

theorem component_smul (i : Fin n) (a : Γ(X.left, U)) (s : Γ(trivialBundle X n, U)) :
    component i U (a • s) = a * component i U s :=
  (Limits.biproduct.π (copies X n) i).app_smul a s

theorem component_restrict (i : Fin n) {V : X.left.Opens} (h : V ≤ U)
    (s : Γ(trivialBundle X n, U)) : component i V (restrictModuleSection _ h s) =
      restrictSections X h (component i U s) :=
  (res_app (Limits.biproduct.π (copies X n) i) h s).symm

/-- The trivial bundle is a vector bundle. -/
theorem isVectorBundle_trivialBundle : Scheme.Modules.IsVectorBundle (trivialBundle X n) :=
  (Scheme.Modules.isVectorBundle_free (X := X.left) (ULift.{u} (Fin n))).of_iso
    ((Limits.Sigma.whiskerEquiv (g := copies X n) Equiv.ulift fun _ => Iso.refl _) ≪≫
      (Limits.biproduct.isoCoproduct (copies X n)).symm)

/-- The one-forms on `X`. -/
def OneForm (X : Over (Spec (CommRingCat.of k))) : Type u :=
  globalOneForms X

/-- The value of a one-form on a vector field. -/
def OneForm.apply (ω : OneForm X) (v : vectorFields X U) : Γ(X.left, U) :=
  ω.1 U v

theorem OneForm.apply_add (ω : OneForm X) (v w : vectorFields X U) :
    ω.apply (v + w) = ω.apply v + ω.apply w :=
  (ω.1 U).map_add v w

theorem OneForm.apply_smul (ω : OneForm X) (a : Γ(X.left, U)) (v : vectorFields X U) :
    ω.apply (a • v) = a * ω.apply v :=
  (ω.1 U).map_smul a v

theorem OneForm.restrict_apply (ω : OneForm X) {V : X.left.Opens} (h : V ≤ U)
    (v : vectorFields X U) :
    restrictSections X h (ω.apply v) = ω.apply (restrictVectorField h v) :=
  ω.2 U V h v

variable (Ω : Matrix (Fin n) (Fin n) (OneForm X))

/-- The derivative of a section of the trivial bundle along a vector field for `d + Ω`. -/
def matrixDerivative (v : vectorFields X U) (s : Γ(trivialBundle X n, U)) :
    Γ(trivialBundle X n, U) := ofComponents U fun i =>
  vectorFieldApply v (component i U s) + ∑ j, (Ω i j).apply v * component j U s

theorem component_matrixDerivative (i : Fin n) (v : vectorFields X U)
    (s : Γ(trivialBundle X n, U)) : component i U (matrixDerivative Ω v s) =
      vectorFieldApply v (component i U s) + ∑ j, (Ω i j).apply v * component j U s :=
  component_ofComponents _ i

/-- The curvature `(dΩ + Ω ∧ Ω)(v, w)` of the matrix `Ω` of one-forms. -/
def curvature (v w : vectorFields X U) : Matrix (Fin n) (Fin n) Γ(X.left, U) := fun i j =>
  vectorFieldApply v ((Ω i j).apply w) - vectorFieldApply w ((Ω i j).apply v) -
    (Ω i j).apply ⁅v, w⁆ + ∑ l, ((Ω i l).apply v * (Ω l j).apply w -
      (Ω i l).apply w * (Ω l j).apply v)

theorem sum_add {R : Type*} [CommRing R] (D : R →+ R) (ω f f' : Fin n → R) (x x' : R) :
    D (x + x') + ∑ j, ω j * (f j + f' j) =
      (D x + ∑ j, ω j * f j) + (D x' + ∑ j, ω j * f' j) := by
  simp only [map_add, mul_add, Finset.sum_add_distrib]
  ring

theorem add_sum {R : Type*} [CommRing R] (ω ω' f : Fin n → R) (x x' : R) :
    (x + x') + ∑ j, (ω j + ω' j) * f j = (x + ∑ j, ω j * f j) + (x' + ∑ j, ω' j * f j) := by
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem matrixDerivative_add (v : vectorFields X U) (s s' : Γ(trivialBundle X n, U)) :
    matrixDerivative Ω v (s + s') = matrixDerivative Ω v s + matrixDerivative Ω v s' :=
  ext_component fun i => by
    rw [map_add, component_matrixDerivative, component_matrixDerivative, component_matrixDerivative]
    simp only [map_add (component _ U)]
    exact sum_add (vectorFieldApply v).toAddMonoidHom (fun j => (Ω i j).apply v)
      (fun j => component j U s) (fun j => component j U s') _ _

theorem add_matrixDerivative (v w : vectorFields X U) (s : Γ(trivialBundle X n, U)) :
    matrixDerivative Ω (v + w) s = matrixDerivative Ω v s + matrixDerivative Ω w s :=
  ext_component fun i => by
    rw [map_add, component_matrixDerivative, component_matrixDerivative, component_matrixDerivative]
    simp only [OneForm.apply_add]
    exact add_sum (fun j => (Ω i j).apply v) (fun j => (Ω i j).apply w)
      (fun j => component j U s) _ _

/-- The derivatives `d + Ω`. -/
def matrixDerivatives : Derivatives (trivialBundle X n) := fun _ =>
  AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (matrixDerivative Ω v) (matrixDerivative_add Ω v))
    fun v w => AddMonoidHom.ext (add_matrixDerivative Ω v w)

/-- The curvature commutes with restriction. -/
theorem restrictSections_curvature {V : X.left.Opens} (h : V ≤ U) (v w : vectorFields X U)
    (i j : Fin n) : restrictSections X h (curvature Ω v w i j) =
      curvature Ω (restrictVectorField h v) (restrictVectorField h w) i j := by
  simp only [curvature, map_add, map_sub, map_sum, map_mul, OneForm.restrict_apply,
    restrictSections_vectorFieldApply, restrictVectorField_lie]

/-- The bracket of two multiples of a vector field. -/
theorem lie_smul_smul (d : vectorFields X U) (a b : Γ(X.left, U)) :
    ⁅a • d, b • d⁆ = (a * vectorFieldApply d b - b * vectorFieldApply d a) • d := by
  have h : ⁅d, a • d⁆ = vectorFieldApply d a • d :=
    (vectorFieldBracket_smul d d a).trans ((congrArg (· + vectorFieldApply d a • d)
      ((congrArg (a • ·) (lie_self d)).trans (smul_zero a))).trans (zero_add _))
  have h' : ⁅a • d, d⁆ = -(vectorFieldApply d a • d) :=
    (lie_skew (a • d) d).symm.trans (congrArg Neg.neg h)
  refine (vectorFieldBracket_smul (a • d) d b).trans ((congrArg₂ (· + ·) (congrArg (b • ·) h')
    (congrArg (· • d) (vectorFieldApply_smul a d b))).trans ?_)
  module

theorem sum_multiples {R : Type*} [CommRing R] (D : R →+ R)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (a b g : R) (p q : Fin n → R) :
    a * D (b * g) - b * D (a * g) - (a * D b - b * D a) * g +
      ∑ l, (a * p l * (b * q l) - b * p l * (a * q l)) = 0 := by
  rw [Finset.sum_eq_zero fun l _ => by ring, hD, hD]
  ring

/-- Proportional vector fields have no curvature. -/
theorem curvature_smul_smul (d : vectorFields X U) (a b : Γ(X.left, U)) :
    curvature Ω (a • d) (b • d) = 0 := by
  funext i j
  simp only [curvature, lie_smul_smul, OneForm.apply_smul, vectorFieldApply_smul]
  exact sum_multiples (vectorFieldApply d).toAddMonoidHom (vectorFieldApply_mul d) a b
    ((Ω i j).apply d) (fun l => (Ω i l).apply d) fun l => (Ω l j).apply d

/-- Near each point of a curve the vector fields are the multiples of one of them. -/
theorem exists_vectorField_of_curve [CharZero k] [SmoothOfRelativeDimension 1 X.hom]
    {x : X.left} (hx : x ∈ U) : ∃ (V : X.left.Opens) (_ : V ≤ U), x ∈ V ∧
      ∃ d : vectorFields X V, ∀ v : vectorFields X V, ∃ a : Γ(X.left, V), v = a • d := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨m, V, hV, hxV, hVa, ⟨c⟩⟩ := exists_coordinateChart (X := X) hx
  obtain rfl : m = 1 := dimensionLocus_unique (hV hxV).2
    ((dimensionLocus_eq_top_of_smoothOfRelativeDimension (X := X) 1).ge (Opens.mem_top x))
  exact ⟨V, hV.trans inf_le_left, hxV, coordinateField hVa c le_rfl 0, fun v =>
    ⟨_, (eq_sum_coordinateField hVa c le_rfl v).trans (Fin.sum_univ_one _)⟩⟩

/-- On a curve there is no curvature. -/
theorem curvature_eq_zero_of_curve [CharZero k] [SmoothOfRelativeDimension 1 X.hom]
    (v w : vectorFields X U) : curvature Ω v w = 0 := by
  funext i j
  refine sections_ext_nhds X fun x hx => ?_
  obtain ⟨V, h, hxV, d, hd⟩ := exists_vectorField_of_curve hx
  obtain ⟨a, ha⟩ := hd (restrictVectorField h v)
  obtain ⟨b, hb⟩ := hd (restrictVectorField h w)
  refine ⟨V, h, hxV, (restrictSections_curvature Ω h v w i j).trans ?_⟩
  rw [ha, hb, curvature_smul_smul]
  exact (map_zero _).symm

theorem smul_sum {R : Type*} [CommRing R] (a x : R) (ω f : Fin n → R) :
    a * x + ∑ j, a * ω j * f j = a * (x + ∑ j, ω j * f j) := by
  simp only [mul_add, Finset.mul_sum, mul_assoc]

theorem sum_smul {R : Type*} [CommRing R] (D : R →+ R)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (a x : R) (ω f : Fin n → R) :
    D (a * x) + ∑ j, ω j * (a * f j) = D a * x + a * (D x + ∑ j, ω j * f j) := by
  simp only [hD, mul_add, Finset.mul_sum, mul_left_comm a, mul_comm x]
  ring

theorem sum_bracket {R : Type*} [CommRing R] (D E : R →+ R)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (hE : ∀ a b, E (a * b) = a * E b + b * E a)
    (A B C : Fin n → Fin n → R) (f : Fin n → R) (i : Fin n)
    (hC : ∀ j, D (B i j) - E (A i j) - C i j + ∑ l, (A i l * B l j - B i l * A l j) = 0) :
    (D (E (f i)) - E (D (f i))) + ∑ j, C i j * f j =
      (D (E (f i) + ∑ j, B i j * f j) + ∑ j, A i j * (E (f j) + ∑ l, B j l * f l)) -
        (E (D (f i) + ∑ j, A i j * f j) + ∑ j, B i j * (D (f j) + ∑ l, A j l * f l)) := by
  have h (A B : Fin n → Fin n → R) :
      ∑ j, A i j * ∑ l, B j l * f l = ∑ j, (∑ l, A i l * B l j) * f j := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hC (j : Fin n) : C i j = D (B i j) - E (A i j) + ∑ l, (A i l * B l j - B i l * A l j) := by
    linear_combination -hC j
  simp only [hC, map_add, map_sum, hD, hE, mul_add, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, h, mul_comm (f _)]
  ring

variable {Ω} in
/-- Without curvature `d + Ω` is a flat connection. -/
theorem isFlat_matrixDerivatives
    (hΩ : ∀ (U : X.left.Opens) (v w : vectorFields X U), curvature Ω v w = 0) :
    IsFlat (matrixDerivatives Ω) where
  restrict {U V} h v s := by
    change restrictModuleSection _ h (matrixDerivative Ω v s) =
      matrixDerivative Ω (restrictVectorField h v) (restrictModuleSection _ h s)
    refine ext_component fun i => ?_
    simp only [component_restrict, component_matrixDerivative, map_add, map_sum, map_mul,
      OneForm.restrict_apply, restrictSections_vectorFieldApply]
  smul {U} a v s := by
    change matrixDerivative Ω (a • v) s = a • matrixDerivative Ω v s
    refine ext_component fun i => ?_
    simp only [component_smul, component_matrixDerivative, OneForm.apply_smul,
      vectorFieldApply_smul]
    exact smul_sum a _ (fun j => (Ω i j).apply v) fun j => component j U s
  leibniz {U} v a s := by
    change matrixDerivative Ω v (a • s) = vectorFieldApply v a • s + a • matrixDerivative Ω v s
    refine ext_component fun i => ?_
    simp only [component_smul, component_matrixDerivative, map_add (component _ U)]
    exact sum_smul (vectorFieldApply v).toAddMonoidHom (vectorFieldApply_mul v) a _
      (fun j => (Ω i j).apply v) fun j => component j U s
  bracket {U} v w s := by
    change matrixDerivative Ω ⁅v, w⁆ s = matrixDerivative Ω v (matrixDerivative Ω w s) -
      matrixDerivative Ω w (matrixDerivative Ω v s)
    refine ext_component fun i => ?_
    simp only [component_matrixDerivative, map_sub (component _ U)]
    exact sum_bracket (vectorFieldApply v).toAddMonoidHom (vectorFieldApply w).toAddMonoidHom
      (vectorFieldApply_mul v) (vectorFieldApply_mul w) (fun i j => (Ω i j).apply v)
      (fun i j => (Ω i j).apply w) (fun i j => (Ω i j).apply ⁅v, w⁆) (fun i => component i U s) i
      fun j => congrFun (congrFun (hΩ U v w) i) j

/-- **Connections on trivial bundles.** A matrix `Ω` of one-forms with `dΩ + Ω ∧ Ω = 0` gives an
integrable connection on `O^n`, the vector fields acting by `d + Ω`. -/
theorem exists_isIntegrableConnection_of_matrix [CharZero k] [Smooth X.hom]
    (hΩ : ∀ (U : X.left.Opens) (v w : vectorFields X U), curvature Ω v w = 0) :
    ∃ (M : SheafOfModules.{u} (differentialOperatorSheaf X))
      (e : (forgetAction X).obj M ≅ trivialBundle X n),
      IsIntegrableConnection M ∧ ActsBy (matrixDerivatives Ω) e :=
  have ⟨M, e, hM, he, _⟩ := exists_isIntegrableConnection_of_isFlat isVectorBundle_trivialBundle
    (isFlat_matrixDerivatives hΩ)
  ⟨M, e, hM, he⟩

/-- On a smooth curve `d + Ω` is an integrable connection for every matrix `Ω` of one-forms: on an
elliptic curve, for a constant matrix times the invariant one-form. -/
theorem exists_isIntegrableConnection_of_curve [CharZero k] [SmoothOfRelativeDimension 1 X.hom] :
    ∃ (M : SheafOfModules.{u} (differentialOperatorSheaf X))
      (e : (forgetAction X).obj M ≅ trivialBundle X n),
      IsIntegrableConnection M ∧ ActsBy (matrixDerivatives Ω) e :=
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  exists_isIntegrableConnection_of_matrix Ω fun _ => curvature_eq_zero_of_curve Ω

end TrivialBundle

section Properties

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The functions with the connection `d + df` are an integrable connection, a vector field `v`
sending `s` to `v s + (v f) s`. -/
theorem isIntegrableConnection_exponential (f : Γ(X.left, ⊤)) :
    IsIntegrableConnection (SatakeTheory.exponentialModule f) ∧
      ∀ (U : X.left.Opens) (v : vectorFields X U) (s : Γ(X.left, U)),
        vectorFieldSMul (SatakeTheory.exponentialModule f) v s =
          (vectorFieldApply v s + vectorFieldApply v (restrictSections X le_top f) * s :
            Γ(X.left, U)) :=
  ⟨Scheme.Modules.IsVectorBundle.of_iso (SatakeTheory.exponentialConnection f).forgetIso.symm
      (isIntegrableConnection_structureModule X),
    fun _ v s => SatakeTheory.operatorSMul_exponentialModule f v.2 s⟩

/-- A quasi-coherent `D`-module is an integrable connection as soon as its sections over affine
opens are finitely generated over the functions: the vector fields make them locally free. -/
theorem isIntegrableConnection_iff_finite : IsIntegrableConnection M ↔
    isQuasicoherentDModule X M ∧ ∀ U : X.left.Opens, IsAffineOpen U →
      Module.Finite Γ(X.left, U) Γ((forgetAction X).obj M, U) :=
  isIntegrableConnection_iff

/-- Integrable connections are holonomic. -/
theorem isHolonomic_of_isIntegrableConnection (hM : IsIntegrableConnection M) :
    IsHolonomicDModule M :=
  hM.isHolonomicDModule

/-- In a short exact sequence with quasi-coherent ends the middle is an integrable connection
exactly when both ends are. -/
theorem isIntegrableConnection_iff_of_shortExact
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    (h₁ : isQuasicoherentDModule X S.X₁) (h₃ : isQuasicoherentDModule X S.X₃) :
    IsIntegrableConnection S.X₂ ↔
      IsIntegrableConnection S.X₁ ∧ IsIntegrableConnection S.X₃ := by
  have := hS.mono_f
  have := hS.epi_g
  refine ⟨fun h => ⟨h.of_mono S.f h₁, h.of_epi S.g h₃⟩, fun h => ?_⟩
  have h₂ : isQuasicoherentDModule X S.X₂ := (isHolonomicDModule_of_shortExact hS
    h.1.isHolonomicDModule h.2.isHolonomicDModule).1.1
  refine isIntegrableConnection_iff.2 ⟨h₂, fun U hU => ?_⟩
  have := (isIntegrableConnection_iff.1 h.1).2 U hU
  have := (isIntegrableConnection_iff.1 h.2).2 U hU
  let f : Γ((forgetAction X).obj S.X₁, U) →ₗ[Γ(X.left, U)] Γ((forgetAction X).obj S.X₂, U) :=
    (((forgetAction X).map S.f).val.app (op U)).hom
  let g : Γ((forgetAction X).obj S.X₂, U) →ₗ[Γ(X.left, U)] Γ((forgetAction X).obj S.X₃, U) :=
    (((forgetAction X).map S.g).val.app (op U)).hom
  exact finite_of_exact f g (exact_sections_of_shortExact hS U)
    (app_surjective_of_epi hU S.g h₂ h₃)

/-- An infinite direct sum of copies of `O` is no integrable connection, though it is locally free:
the rank is finite. -/
theorem not_isIntegrableConnection_infiniteSum [Nonempty X.left] :
    ¬ IsIntegrableConnection (∐ fun _ : ULift.{u} ℕ => structureModule X) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X.left›
  obtain ⟨U, hU, hxU, -⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := ⊤) (x := x) trivial
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : Subsingleton Γ(X.left, U) := subsingleton_of_finite_sigma (J := ULift.{u} ℕ) hU
    (DModule.structureSheaf X).property (h.isCoherentDModule.finite hU)
  exact not_nontrivial Γ(X.left, U) inferInstance

end Properties

/-- A finitely generated free sheaf is generated over any object by the free sections. -/
theorem free_eval_eq_sum {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (I : Type u) [Fintype I]
    {N : SheafOfModules.{u} R} (φ : SheafOfModules.free I ⟶ N) [IsIso φ] (U : Cᵒᵖ)
    (x : N.val.obj U) :
    ∃ a : I → R.obj.obj U,
      x = ∑ i, a i • (show N.val.obj U from (N.freeHomEquiv φ i).val U) := by
  classical
  let p (i : I) : SheafOfModules.free (R := R) I ⟶ SheafOfModules.unit R :=
    Limits.Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan I)
      fun j => if j = i then 𝟙 _ else 0
  have hp : ∀ i j, SheafOfModules.ιFree j ≫ p i =
      if j = i then 𝟙 (SheafOfModules.unit R) else 0 := fun i j =>
    Limits.Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan I) _ j
  have hid : ∑ i, p i ≫ SheafOfModules.ιFree i = 𝟙 (SheafOfModules.free (R := R) I) := by
    refine Limits.Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ fun j => ?_
    change SheafOfModules.ιFree j ≫ (∑ i, p i ≫ SheafOfModules.ιFree i) =
      SheafOfModules.ιFree j ≫ 𝟙 (SheafOfModules.free (R := R) I)
    rw [Preadditive.comp_sum, Category.comp_id]
    refine (Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)).trans ?_
    · rw [← Category.assoc, hp, if_neg hij.symm, Limits.zero_comp]
    · rw [← Category.assoc, hp, if_pos rfl, Category.id_comp]
  let g (i : I) : N ⟶ SheafOfModules.unit R := inv φ ≫ p i
  let f (i : I) : SheafOfModules.unit R ⟶ N := SheafOfModules.ιFree i ≫ φ
  have hsum : ∑ i, g i ≫ f i = 𝟙 N := by
    rw [← IsIso.inv_hom_id φ, ← Category.comp_id (inv φ), ← hid, Preadditive.comp_sum,
      Preadditive.sum_comp]
    simp [f, g]
  refine ⟨fun i => (g i).val.app U x, ?_⟩
  let e : (N ⟶ N) →+ N.val.obj U :=
    AddMonoidHom.mk' (fun h => h.val.app U x) fun _ _ => rfl
  refine ((congrArg e hsum).symm.trans (map_sum e _ _)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  let r : R.obj.obj U := (g i).val.app U x
  change (f i).val.app U r = r • (f i).val.app U (1 : R.obj.obj U)
  refine Eq.trans ?_ (((f i).val.app U).hom.map_smul r (1 : R.obj.obj U))
  exact congrArg _ (mul_one r).symm

section Parts

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Functions on the part of an affine open where an idempotent is one extend to the affine open. -/
theorem restrictSections_surjective {t : Γ(X.left, ⊤)} (ht : IsIdempotentElem t)
    {U : X.left.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (restrictSections X (inf_le_right : X.left.basicOpen t ⊓ U ≤ U)) := by
  let r := restrictSections X (le_top : U ≤ ⊤) t
  have hr : IsIdempotentElem r := ht.map (restrictSections X (le_top : U ≤ ⊤))
  have hD : X.left.basicOpen r = X.left.basicOpen t ⊓ U :=
    (X.left.basicOpen_res t _).trans (inf_comm _ _)
  have := hU.isLocalization_basicOpen r
  intro y
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers r)
    (restrictSections X hD.le y)
  have h1 : algebraMap Γ(X.left, U) Γ(X.left, X.left.basicOpen r) r = 1 := by
    have hu : IsUnit (algebraMap Γ(X.left, U) Γ(X.left, X.left.basicOpen r) r) :=
      IsLocalization.Away.algebraMap_isUnit r
    exact hu.mul_left_cancel ((map_mul _ _ _).symm.trans ((congrArg _ hr).trans (mul_one _).symm))
  have h2 : restrictSections X hD.le y =
      algebraMap Γ(X.left, U) Γ(X.left, X.left.basicOpen r) a := by
    simpa [h1] using ha
  refine ⟨a, ?_⟩
  have h3 : restrictSections X hD.le (restrictSections X inf_le_right a) =
      restrictSections X hD.le y :=
    (restrictSections_restrictSections X _ _ a).trans h2.symm
  have h4 := congrArg (restrictSections X hD.ge) h3
  rwa [restrictSections_restrictSections, restrictSections_restrictSections,
    restrictSections_restrictSections, restrictSections_self] at h4

/-- For an idempotent `t` the functions on the part of `X` where `t` is one, extended by zero, are
an integrable connection. -/
theorem isIntegrableConnection_part [CharZero k] [Smooth X.hom] {t : Γ(X.left, ⊤)}
    (ht : IsIdempotentElem t) :
    IsIntegrableConnection
      ((extendFromOpen (X.left.basicOpen t) _).obj (structureModule X)) :=
  isIntegrableConnection_iff_finite.2
    ⟨(isHolonomicDModule_extendFromOpen _ isHolonomicDModule_structureModule).1.1, fun U hU =>
      show (restrictSections X
        (inf_le_right : X.left.basicOpen t ⊓ U ≤ U)).toRingHom.Finite from
      .of_surjective _ (restrictSections_surjective ht hU)⟩


/-- A free sheaf of modules that is not zero has sections wherever there are functions. -/
theorem isEmpty_of_subsingleton_free {Y : Scheme.{u}} {U : Y.Opens} [Nontrivial Γ(Y, U)]
    {I : Type u} (h : Subsingleton ((SheafOfModules.free (R := Y.ringCatSheaf) I).val.obj (op U))) :
    IsEmpty I := by
  refine ⟨fun i => one_ne_zero (α := Γ(Y, U)) ?_⟩
  let p : SheafOfModules.free (R := Y.ringCatSheaf) I ⟶ SheafOfModules.unit Y.ringCatSheaf :=
    Limits.Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan I) fun _ => 𝟙 _
  have hp : SheafOfModules.ιFree i ≫ p = 𝟙 _ :=
    Limits.Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan I) _ i
  have h1 (s : Γ(Y, U)) : p.val.app (op U) ((SheafOfModules.ιFree i).val.app (op U) s) = s :=
    congrArg (fun f : SheafOfModules.unit Y.ringCatSheaf ⟶ SheafOfModules.unit Y.ringCatSheaf =>
      f.val.app (op U) s) hp
  exact (h1 1).symm.trans ((congrArg (p.val.app (op U)) (Subsingleton.elim _ _)).trans (h1 0))


/-- The functions on one of several parts of `X` are not free over all functions. -/
theorem isEmpty_part_iso_free [IsReduced X.left] {t : Γ(X.left, ⊤)} (ht : IsIdempotentElem t)
    (h0 : t ≠ 0) (h1 : t ≠ 1) (I : Type u) :
    IsEmpty ((forgetAction X).obj ((extendFromOpen (X.left.basicOpen t) _).obj
      (structureModule X)) ≅ SheafOfModules.free (R := X.left.ringCatSheaf) I) := by
  refine ⟨fun e => ?_⟩
  let s (U : X.left.Opens) : Γ(X.left, X.left.basicOpen t ⊓ U) ≃
      (SheafOfModules.free (R := X.left.ringCatSheaf) I).val.obj (op U) :=
    { toFun := e.hom.val.app (op U)
      invFun := e.inv.val.app (op U)
      left_inv := fun a => congrArg (fun f => f.val.app (op U) a) e.hom_inv_id
      right_inv := fun a => congrArg (fun f => f.val.app (op U) a) e.inv_hom_id }
  have hne {a : Γ(X.left, ⊤)} (ha : a ≠ 0) : Nonempty (X.left.basicOpen a) :=
    ((Opens.ne_bot_iff_nonempty _).1 fun h => ha ((basicOpen_eq_bot_iff _).1 h)).to_subtype
  have hbot : X.left.basicOpen t ⊓ X.left.basicOpen (1 - t) = ⊥ := by
    rw [← X.left.basicOpen_mul, ht.mul_one_sub_self, Scheme.basicOpen_zero]
  have := hne (sub_ne_zero.2 h1.symm)
  have hI : IsEmpty I := isEmpty_of_subsingleton_free
    ((s (X.left.basicOpen (1 - t))).subsingleton_congr.1 (hbot ▸ inferInstance))
  have := hne h0
  have hs : Subsingleton Γ(X.left, X.left.basicOpen t ⊓ X.left.basicOpen t) :=
    (s _).subsingleton_congr.2 ⟨fun a b => by
      have := Fintype.ofFinite I
      obtain ⟨_, ha⟩ := free_eval_eq_sum I (𝟙 (SheafOfModules.free I)) _ a
      obtain ⟨_, hb⟩ := free_eval_eq_sum I (𝟙 (SheafOfModules.free I)) _ b
      rw [ha, hb, Finset.sum_of_isEmpty, Finset.sum_of_isEmpty]⟩
  rw [inf_idem] at hs
  exact not_nontrivial Γ(X.left, X.left.basicOpen t) inferInstance

/-- The bundle under an integrable connection need not be free: on two points, its rank can be one
at the first and zero at the second. -/
theorem exists_isIntegrableConnection_not_free (k : Type u) [Field k] [CharZero k] :
    ∃ M : SheafOfModules.{u} (differentialOperatorSheaf
        (DifferentialOperatorSheafTests.specOver k (Fin 2 → k))),
      IsIntegrableConnection M ∧ ∀ I : Type u, IsEmpty ((forgetAction _).obj M ≅
        SheafOfModules.free (R := (DifferentialOperatorSheafTests.specOver k
          (Fin 2 → k)).left.ringCatSheaf) I) := by
  let X := DifferentialOperatorSheafTests.specOver k (Fin 2 → k)
  have : Smooth X.hom := by
    change Smooth (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom]
    exact RingHom.smooth_algebraMap.2 inferInstance
  have : IsReduced X.left := inferInstanceAs (IsReduced (Spec (CommRingCat.of (Fin 2 → k))))
  let g : (Fin 2 → k) ≃+* Γ(X.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (Fin 2 → k))).symm.commRingCatIsoToRingEquiv
  have ht : IsIdempotentElem (Pi.single 0 1 : Fin 2 → k) := by
    ext i
    fin_cases i <;> simp
  have h0 : (Pi.single 0 1 : Fin 2 → k) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have h1 : (Pi.single 0 1 : Fin 2 → k) ≠ 1 := fun h => zero_ne_one (congrFun h 1)
  exact ⟨_, isIntegrableConnection_part (ht.map g), isEmpty_part_iso_free (ht.map g)
    ((map_ne_zero_iff g g.injective).2 h0) fun h => h1 (g.injective (h.trans (map_one g).symm))⟩

end Parts

/-- The countable power of `O` on a point is not an integrable connection. -/
theorem not_isIntegrableConnection_infinitePower (k : Type u) [Field k] :
    ¬ IsIntegrableConnection (infinitePower k) := by
  rintro ⟨q, hq, hf⟩
  obtain ⟨V, f, ⟨i, ⟨g⟩⟩, hxV⟩ := q.coversTop ⊤ (default : PrimeSpectrum k) trivial
  have hVtop : V = ⊤ := (eq_bot_or_top k V).resolve_left fun e => by
    subst e
    exact hxV
  subst hVtop
  have : Finite (q.generators i).I := (hf.isFiniteType i).finite
  have := Fintype.ofFinite (q.generators i).I
  have := hq.isIso i
  let Z : (Over (q.X i))ᵒᵖ := op (Over.mk g)
  let gen : (q.generators i).I → (infinitePower k).val.obj (op ⊤) := fun j =>
    (SheafOfModules.freeHomEquiv _ (q.generators i).π j).val Z
  refine not_generated_infinitePower k (gen ∘ (Fintype.equivFin _).symm) fun x => ?_
  obtain ⟨a, ha⟩ := free_eval_eq_sum _ (q.generators i).π Z x
  refine ⟨fun j => a ((Fintype.equivFin _).symm j), fun l => ?_⟩
  let ψ := ((forgetAction (point k)).map (coordinate k l)).val.app (op ⊤)
  refine ((congrArg ψ.hom ha).trans (map_sum ψ.hom _ _)).trans ?_
  rw [← (Fintype.equivFin _).symm.sum_comp]
  exact Finset.sum_congr rfl fun j _ => ψ.hom.map_smul _ _

/-- `D` of affine space of positive dimension is no integrable connection: a connection is
holonomic. -/
theorem not_isIntegrableConnection_operators (k : Type u) [Field k] [CharZero k] {n : ℕ}
    (hn : n ≠ 0) : ¬ IsIntegrableConnection
      (SheafOfModules.unit (differentialOperatorSheaf (affineSpace k n))) := fun h =>
  have : Smooth (affineSpace k n).hom := by
    have : SmoothOfRelativeDimension n (affineSpace k n).hom := by
      change SmoothOfRelativeDimension n (Spec.map _)
      rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n), CommRingCat.hom_ofHom]
      refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
        ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
      simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin n)
    exact SmoothOfRelativeDimension.smooth n _
  not_isHolonomic_operators k n hn h.isHolonomicDModule

/-- `D` of the affine line over `ℚ` is no integrable connection. -/
theorem not_isIntegrableConnection_operators_line : ¬ IsIntegrableConnection
    (SheafOfModules.unit (differentialOperatorSheaf
      (DifferentialOperatorSheafTests.specOver ℚ (MvPolynomial (Fin 1) ℚ)))) :=
  not_isIntegrableConnection_operators ℚ one_ne_zero

section Line

open DifferentialOperatorSheafTests Polynomial

variable (k : Type u) [Field k]

/-- The coordinate function of the affine line. -/
def lineCoordinate : Γ((specOver k k[X]).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of k[X])).inv.hom X

/-- The functions on the affine line with poles at the origin. -/
def laurentFunctions : SheafOfModules.{u} (differentialOperatorSheaf (specOver k k[X])) :=
  (extendFromOpen ((specOver k k[X]).left.basicOpen (lineCoordinate k)) _).obj (structureModule _)

theorem not_isUnit_lineCoordinate : ¬ IsUnit (lineCoordinate k) := fun h =>
  not_isUnit_X (R := k) ((MulEquiv.isUnit_map
    (Scheme.ΓSpecIso (CommRingCat.of k[X])).symm.commRingCatIsoToRingEquiv).1 h)

theorem lineCoordinate_ne_zero : lineCoordinate k ≠ 0 := fun h => X_ne_zero (R := k)
  ((Scheme.ΓSpecIso (CommRingCat.of k[X])).symm.commRingCatIsoToRingEquiv.injective
    (h.trans (map_zero _).symm))

variable {k} in
/-- On an integral scheme the functions with poles along the zeros of `t` are finitely generated
over the functions only if `t` is invertible. -/
theorem isUnit_of_finite_poles {Y : Over (Spec (CommRingCat.of k))} [IsIntegral Y.left]
    {t : Γ(Y.left, ⊤)} (ht : t ≠ 0) (h : Module.Finite Γ(Y.left, ⊤) Γ((forgetAction Y).obj
      ((extendFromOpen (Y.left.basicOpen t) _).obj (structureModule Y)), ⊤)) : IsUnit t := by
  let D := Y.left.basicOpen t
  let f : Γ(Y.left, ⊤) →+* Γ(Y.left, D ⊓ ⊤) :=
    (restrictSections Y (le_top : D ⊓ ⊤ ≤ ⊤)).toRingHom
  have hD : D ⊓ ⊤ ≠ ⊥ := fun h => ht ((basicOpen_eq_bot_iff _).1 ((inf_top_eq D).symm.trans h))
  have : Nonempty (D ⊓ ⊤ : Y.left.Opens) := ((Opens.ne_bot_iff_nonempty _).1 hD).to_subtype
  have hf : f.IsIntegral := RingHom.Finite.to_isIntegral (show f.Finite from h)
  have := hf.isLocalHom (map_injective_of_isIntegral Y.left (homOfLE (le_top : D ⊓ ⊤ ≤ ⊤)))
  refine isUnit_of_map_unit f t ?_
  exact (congrArg IsUnit (restrictSections_restrictSections Y (le_top : D ≤ ⊤)
    (inf_le_left : D ⊓ ⊤ ≤ D) t)).mp
      ((Y.left.toRingedSpace.isUnit_res_basicOpen t).map (restrictSections Y inf_le_left))

/-- The functions on the affine line with poles at the origin are holonomic, but no integrable
connection. -/
theorem not_isIntegrableConnection_laurentFunctions [CharZero k] :
    IsHolonomicDModule (laurentFunctions k) ∧ ¬ IsIntegrableConnection (laurentFunctions k) := by
  have : IsIntegral (specOver k k[X]).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of k[X])))
  exact ⟨isHolonomic_functions_with_poles k _, fun h =>
    not_isUnit_lineCoordinate k (isUnit_of_finite_poles (lineCoordinate_ne_zero k)
      (Scheme.Modules.IsVectorBundle.moduleFinite h (isAffineOpen_top (Spec _))))⟩

/-- On the affine line the connection `d + dx` on the functions has no flat section but zero, the
exponential being no polynomial: it is not the trivial connection. -/
theorem exists_isIntegrableConnection_line [CharZero k] [IsAlgClosed k] :
    ∃ M : SheafOfModules.{u} (differentialOperatorSheaf (specOver k k[X])),
      IsIntegrableConnection M ∧
        Nonempty ((forgetAction _).obj M ≅ (forgetAction _).obj (structureModule _)) ∧
          ∀ φ : structureModule _ ⟶ M, φ = 0 := by
  have := smooth_line k
  have : IrreducibleSpace (specOver k k[X]).left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum k[X]))
  refine ⟨SatakeTheory.exponentialModule (lineCoordinate k),
    (isIntegrableConnection_exponential _).1,
    ⟨(SatakeTheory.exponentialConnection _).forgetIso⟩,
    SatakeTheory.eq_zero_of_hom_exponentialModule ?_⟩
  rintro ⟨a, ha⟩
  rw [algebraMap_specOver] at ha
  have h := (Scheme.ΓSpecIso (CommRingCat.of k[X])).symm.commRingCatIsoToRingEquiv.injective ha
  exact X_ne_C a h.symm

end Line

end ClassicalLanglands.IntegrableConnectionTests

end

end
