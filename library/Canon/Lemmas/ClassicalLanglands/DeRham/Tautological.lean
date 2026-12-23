import Canon.ClassicalLanglands.DModule.FormOperators
import Canon.ClassicalLanglands.RelativeDeRham
import Canon.ClassicalLanglands.TensorConnection

/-!
# The tautological connection of a D-module

A sheaf of left `D_X`-modules on a scheme over a field is a module with an integrable connection
along the identity, linear over the base, a vector field acting through `D_X`.

## Main results

* `ClassicalLanglands.tautologicalConnection`: the connection.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- A function pulled back along the identity is its restriction. -/
theorem pullSection_id {U V : X.left.Opens} (h : V ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U)
    (a : Γ(X.left, U)) : pullSection (𝟙 X) h a = restrictSections X (show V ≤ U from h) a := by
  change ((𝟙 X.left : X.left ⟶ X.left).appLE U V h).hom a = _
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  rfl

variable (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- A function acts on the underlying `O_X`-module through the operators. -/
theorem forgetAction_smul {V : X.left.Opens} (a : Γ(X.left, V))
    (s : Γ((forgetAction X).obj M, V)) :
    (a • s : Γ((forgetAction X).obj M, V)) = functionSMul M a (s : DSections M V) :=
  rfl

/-- A function pulled back from the base is a constant on a nonempty open. -/
theorem exists_eq_algebraMap {V : X.left.Opens}
    {W : (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left.Opens}
    (hW : V ≤ (Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left ⁻¹ᵁ W)
    (r : Γ((Over.mk (𝟙 (Spec (CommRingCat.of k)))).left, W)) :
    Subsingleton Γ(X.left, V) ∨ ∃ c : k, pullSection
      (Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))) hW r =
        algebraMap k Γ(X.left, V) c := by
  rcases eq_or_ne W ⊥ with rfl | hW0
  · left
    obtain rfl : V = ⊥ := le_bot_iff.1 (hW.trans (by simp))
    infer_instance
  · obtain rfl : W = ⊤ := by
      refine top_le_iff.1 fun x _ => ?_
      obtain ⟨y, hy⟩ := (Opens.ne_bot_iff_nonempty W).1 hW0
      rwa [show x = y from @Subsingleton.elim (PrimeSpectrum k) _ x y]
    refine Or.inr ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom r, ?_⟩
    change (X.hom.appLE ⊤ V hW).hom r = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      X.hom.appLE ⊤ V hW).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom r)
    rw [CommRingCat.comp_apply, Iso.hom_inv_id_apply]

/-- A vector field on `U` acting on the sections over an open inside `U`. -/
def tautologicalAct {U V : X.left.Opens} (h : V ≤ U) :
    vectorFields X U →+ Γ((forgetAction X).obj M, V) →+ Γ((forgetAction X).obj M, V) :=
  AddMonoidHom.mk' (fun P => AddMonoidHom.mk'
      (fun s => vectorFieldSMul M (restrictVectorField h P) (s : DSections M V))
      fun _ _ => smul_add (A := DSections M V) _ _ _)
    fun P Q => AddMonoidHom.ext fun s =>
      (congrArg (fun R : differentialOperatorsOn X V => operatorSMul M R s)
        (map_add (restrictOperators X h) P.1 Q.1)).trans
        (add_smul (R := (differentialOperatorSheaf X).obj.obj (op V)) _ _ _)

/-- The value of the action. -/
theorem tautologicalAct_apply {U V : X.left.Opens} (h : V ≤ U) (P : vectorFields X U)
    (s : Γ((forgetAction X).obj M, V)) :
    tautologicalAct M h P s = vectorFieldSMul M (restrictVectorField h P) (s : DSections M V) :=
  rfl

/-- The action is linear in the vector field. -/
theorem tautologicalAct_smul {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U))
    (P : vectorFields X U) (s : Γ((forgetAction X).obj M, V)) :
    tautologicalAct M h (a • P) s = restrictSections X h a • tautologicalAct M h P s := by
  exact (congrArg (fun R : vectorFields X V => vectorFieldSMul M R (s : DSections M V))
    (ConnectionAlong.restrictVectorField_smul h a P)).trans (vectorFieldSMul_smul M _ _ _)

/-- The Leibniz rule. -/
theorem tautologicalAct_leibniz {U V : X.left.Opens} (h : V ≤ U) (P : vectorFields X U)
    (a : Γ(X.left, V)) (s : Γ((forgetAction X).obj M, V)) :
    tautologicalAct M h P (a • s) =
      vectorFieldApply (restrictVectorField h P) a • s + a • tautologicalAct M h P s :=
  vectorFieldSMul_functionSMul M _ a _

/-- The action carries brackets to commutators. -/
theorem tautologicalAct_lie {U V : X.left.Opens} (h : V ≤ U) (P Q : vectorFields X U)
    (s : Γ((forgetAction X).obj M, V)) :
    tautologicalAct M h ⁅P, Q⁆ s =
      tautologicalAct M h P (tautologicalAct M h Q s) -
        tautologicalAct M h Q (tautologicalAct M h P s) := by
  have e := ConnectionAlong.vectorFieldSMul_lie (M := M) (restrictVectorField h P)
    (restrictVectorField h Q) (s : DSections M V)
  exact (congrArg (fun R : vectorFields X V => vectorFieldSMul M R (s : DSections M V))
    (restrictVectorField_lie h P Q)).trans e

/-- The action is linear in the vector field, a function restricting to `b`. -/
theorem tautologicalAct_smul_of_eq {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U))
    {b : Γ(X.left, V)} (hb : b = restrictSections X h a) (P : vectorFields X U)
    (s : Γ((forgetAction X).obj M, V)) :
    tautologicalAct M h (a • P) s = b • tautologicalAct M h P s := by
  subst hb
  exact tautologicalAct_smul M h a P s

/-- The Leibniz rule, a function and its derivative restricting to `b` and `b'`. -/
theorem tautologicalAct_leibniz_of_eq {U V : X.left.Opens} (h : V ≤ U) (a : Γ(X.left, U))
    {b b' : Γ(X.left, V)} (P : vectorFields X U) (hb : b = restrictSections X h a)
    (hb' : b' = restrictSections X h (vectorFieldApply P a))
    (s : Γ((forgetAction X).obj M, V)) :
    tautologicalAct M h P (b • s) = b' • s + b • tautologicalAct M h P s := by
  subst hb hb'
  exact (tautologicalAct_leibniz M h P _ s).trans (congrArg
    (fun b : Γ(X.left, V) => b • s + restrictSections X h a • tautologicalAct M h P s)
    (restrictSections_vectorFieldApply h P a).symm)

/-- The action is linear over functions which vanish or are constant. -/
theorem tautologicalAct_constant {U V : X.left.Opens} (h : V ≤ U) {b : Γ(X.left, V)}
    (hb : Subsingleton Γ(X.left, V) ∨ ∃ c : k, b = algebraMap k Γ(X.left, V) c)
    (P : vectorFields X U) (s : Γ((forgetAction X).obj M, V)) :
    tautologicalAct M h P (b • s) = b • tautologicalAct M h P s := by
  rcases hb with hV | ⟨c, rfl⟩
  · have := Module.subsingleton Γ(X.left, V) Γ((forgetAction X).obj M, V)
    exact Subsingleton.elim _ _
  · refine (tautologicalAct_leibniz M h P _ s).trans ?_
    have e := vectorFieldApply_algebraMap (restrictVectorField h P) c
    refine Eq.trans (congrArg (fun a : Γ(X.left, V) =>
      a • s + algebraMap k Γ(X.left, V) c • tautologicalAct M h P s) e) ?_
    exact (congrArg (· + _) (zero_smul Γ(X.left, V) s)).trans (zero_add _)

/-- A sheaf of left `D_X`-modules as a module with a connection along the identity, linear over
the base. -/
def tautologicalConnection : ConnectionAlong (𝟙 X)
    (Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))))
    ((forgetAction X).obj M) where
  isPullback := IsPullback.id_horiz X.hom
  act {U V} h := tautologicalAct M (show V ≤ U from h)
  act_map {U V V'} h i P s := by
    refine (PresheafOfModules.map_smul M.val (homOfLE i).op _ _).trans ?_
    exact congrArg (fun R : differentialOperatorsOn X V' =>
      operatorSMul M R (restrictModuleSection ((forgetAction X).obj M) i s))
      (congrArg Subtype.val (restrictVectorField_trans (show V ≤ U from h) i P))
  act_restrict {U U' V} hU h P s :=
    congrArg (fun R : differentialOperatorsOn X V => operatorSMul M R (s : DSections M V))
      (congrArg Subtype.val (restrictVectorField_trans hU (show V ≤ U' from h) P))
  act_smul {U V} h a P s :=
    tautologicalAct_smul_of_eq M (show V ≤ U from h) a (pullSection_id h a) P s
  act_leibniz {U V} h a P s :=
    tautologicalAct_leibniz_of_eq M (show V ≤ U from h) a P (pullSection_id h a)
      (pullSection_id h (vectorFieldApply P a)) s
  act_const {U V W} h hW r P s :=
    tautologicalAct_constant M (show V ≤ U from h) (exists_eq_algebraMap hW r) P s
  act_lie {U V} h P Q s := tautologicalAct_lie M (show V ≤ U from h) P Q s

variable {M} in
/-- Maps of D-modules are horizontal for the tautological connections. -/
theorem tautologicalConnection_map {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (f : M ⟶ N) {U V : X.left.Opens} (h : V ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U) (P : vectorFields X U)
    (s : Γ((forgetAction X).obj M, V)) :
    (((forgetAction X).map f).app V).hom ((tautologicalConnection M).act h P s) =
      (tautologicalConnection N).act h P ((((forgetAction X).map f).app V).hom s) :=
  (f.val.app (op V)).hom.map_smul (restrictVectorField (show V ≤ U from h) P).1 (s : DSections M V)

end ClassicalLanglands

end
