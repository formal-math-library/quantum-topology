/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleIso
import Canon.Lemmas.ClassicalLanglands.TransferTensor.Sections
import Canon.Lemmas.SatakeTheory.DModuleFoundations.Generation
import Mathlib.Algebra.Ring.Subring.MulOpposite

/-!
# The bimodule structure on the tensor product with the canonical bundles is unique

Functions and vector fields generate the differential operators of a smooth scheme over a field of
characteristic zero. So the rules for them determine a bimodule whose sheaf is identified with
`ω_Y ⊗ D_{Y→Y'} ⊗ f⁻¹ω_{Y'}⁻¹`.

## Main results

* `ClassicalLanglands.FormTransferEquiv.isoOn`: two such bimodules are isomorphic.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

open AlgebraicGeometry.Scheme.Modules (sectionRes)

variable {k : Type u} [Field k]

/-- A subring of operators which contains the functions and the vector fields contains what they
generate. -/
theorem mem_subring_of_mem_adjoin {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}
    (S : Subring (differentialOperatorsOn X W)) (h₁ : ∀ b, mulOn X W b ∈ S)
    (h₂ : ∀ θ : vectorFields X W, θ.1 ∈ S) {Q : differentialOperatorsOn X W}
    (hQ : Q ∈ Algebra.adjoin k (Set.range (mulOn X W) ∪ (vectorFields X W : Set _))) : Q ∈ S := by
  induction hQ using Algebra.adjoin_induction with
  | mem Q hQ =>
    rcases hQ with ⟨b, rfl⟩ | hθ
    · exact h₁ b
    · exact h₂ ⟨Q, hθ⟩
  | algebraMap r =>
    have e : algebraMap k (differentialOperatorsOn X W) r = mulOn X W (algebraMap k _ r) :=
      Subtype.ext (funext fun V => LinearMap.ext fun b => by
        change r • b = restrictSections X V.2 (algebraMap k Γ(X.left, W) r) * b
        rw [AlgHom.commutes, ← Algebra.smul_def])
    exact e ▸ h₁ _
  | add P Q _ _ hP hQ => exact S.add_mem hP hQ
  | mul P Q _ _ hP hQ => exact S.mul_mem hP hQ

/-- The elements of a ring whose actions correspond under an additive map. -/
def intertwined {A M N : Type*} [NonAssocRing A] [AddCommGroup M] [AddCommGroup N]
    (ρ : A →+* AddMonoid.End M) (ρ' : A →+* AddMonoid.End N) (e : M →+ N) : Subring A where
  carrier := {a | ∀ x, e (ρ a x) = ρ' a (e x)}
  mul_mem' {a b} ha hb x := by
    rw [map_mul, map_mul]
    exact (ha _).trans (congrArg (ρ' a) (hb x))
  one_mem' x := by
    rw [map_one, map_one]
    rfl
  add_mem' {a b} ha hb x := by
    rw [map_add, map_add]
    exact (map_add e _ _).trans (congrArg₂ (· + ·) (ha x) (hb x))
  zero_mem' x := by
    rw [map_zero, map_zero]
    exact map_zero e
  neg_mem' {a} ha x := by
    rw [map_neg, map_neg]
    exact (map_neg e _).trans (congrArg Neg.neg (ha x))

variable {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y ⟶ Y'}

section Actions

variable (T : TransferBimodules f) {U W : Y.left.Opens}

/-- The right action of the operators of `Y`. -/
def rightEnd {B : Y.left.Opens} (h : U ≤ B) :
    (differentialOperatorsOn Y B)ᵐᵒᵖ →+* AddMonoid.End (T.carrier.obj (op U)) :=
  (Module.toAddMonoidEnd (Module.End _ _) _).comp (T.act (U := U) (V := B) h)

/-- The left action of the operators of `Y'`. -/
def leftEnd {B : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ B) :
    differentialOperatorsOn Y' B →+* AddMonoid.End (T.carrier.obj (op U)) :=
  (Module.toAddMonoidEnd
    ((inverseImageRing f.left.base (differentialOperatorSheaf Y').obj).obj.obj (op U)) _).comp
      (toGerms (P := (differentialOperatorSheaf Y').obj) h)

theorem res_rightEnd {B : Y.left.Opens} (i : W ≤ U) (h : U ≤ B)
    (Q : differentialOperatorsOn Y B) (x : T.carrier.obj (op U)) :
    T.res (homOfLE i) (rightEnd T h (MulOpposite.op Q) x) =
      rightEnd T (i.trans h) (MulOpposite.op Q) (T.res (homOfLE i) x) :=
  T.act_map_left (homOfLE i) h Q x

theorem rightEnd_restrict {B B' : Y.left.Opens} (j : B' ≤ B) (h : U ≤ B')
    (Q : differentialOperatorsOn Y B) (x : T.carrier.obj (op U)) :
    rightEnd T h (MulOpposite.op (restrictOperators Y j Q)) x =
      rightEnd T (h.trans j) (MulOpposite.op Q) x :=
  T.act_map_right (U := U) (V := B) (V' := B') (homOfLE j) h Q x

theorem leftEnd_apply {B : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ B)
    (Q : differentialOperatorsOn Y' B) (x : T.carrier.obj (op U)) :
    leftEnd T h Q x = operatorGerms h Q • x :=
  rfl

theorem res_leftEnd {B : Y'.left.Opens} (i : W ≤ U) (h : U ≤ f.left ⁻¹ᵁ B)
    (Q : differentialOperatorsOn Y' B) (x : T.carrier.obj (op U)) :
    T.res (homOfLE i) (leftEnd T h Q x) = leftEnd T (i.trans h) Q (T.res (homOfLE i) x) :=
  T.carrier.map_smul (homOfLE i).op (operatorGerms h Q) x

theorem operatorGerms_restrict {B B' : Y'.left.Opens} (j : B' ≤ B) (h : U ≤ f.left ⁻¹ᵁ B')
    (Q : differentialOperatorsOn Y' B) :
    operatorGerms (f := f) h (restrictOperators Y' j Q) =
      operatorGerms (f := f) (h.trans fun _ hx => j hx) Q :=
  Subtype.ext (funext fun x => TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf Y').obj
    (homOfLE j) (f.left.base x.1) (h x.2) Q)

theorem leftEnd_restrict {B B' : Y'.left.Opens} (j : B' ≤ B) (h : U ≤ f.left ⁻¹ᵁ B')
    (Q : differentialOperatorsOn Y' B) (x : T.carrier.obj (op U)) :
    leftEnd T h (restrictOperators Y' j Q) x = leftEnd T (h.trans fun _ hx => j hx) Q x :=
  congrArg (· • x) (operatorGerms_restrict j h Q)

/-- A section of `ω_{Y'}⁻¹` may be restricted to a smaller open around the image. -/
theorem formTransferTmul_restrict {B B' : Y'.left.Opens} (j : B' ≤ B) (h : U ≤ f.left ⁻¹ᵁ B')
    (η : TopForm Y U) (t : (functionSetting f).operators U) (l : FormDual Y' B) :
    formTransferTmul h η t (Scheme.Modules.restrictFunctionals j l) =
      formTransferTmul (h.trans fun _ hx => j hx) η t l :=
  congrArg (fun z => Scheme.Modules.tmul (M := topFormSheaf Y)
    (N := (transferOverStructure f).sheafTensorOnSheaves.obj
      (Scheme.Modules.dual (topFormSheaf Y'))) η
        ((transferOverStructure f).tensorSection (Scheme.Modules.dual (topFormSheaf Y')) U z))
    ((transferOverStructure f).tmul_map (M := (Scheme.Modules.dual (topFormSheaf Y')).val)
      ⟨B, h.trans fun _ hx => j hx⟩ (V' := ⟨B', h⟩) (homOfLE j) t l)

/-- Near every point a section of `f⁻¹D_{Y'}` is given by a polynomial in functions and vector
fields of `Y'`. -/
theorem exists_map_eq_operatorGerms [CharZero k] [Smooth Y'.hom]
    (s : (inverseImageRing f.left.base (differentialOperatorSheaf Y').obj).obj.obj (op U))
    {p : Y.left} (hp : p ∈ U) : ∃ (V : Y.left.Opens) (i : V ≤ U) (C : Y'.left.Opens)
      (h : V ≤ f.left ⁻¹ᵁ C) (Q : differentialOperatorsOn Y' C), p ∈ V ∧
        Q ∈ Algebra.adjoin k (Set.range (mulOn Y' C) ∪ (vectorFields Y' C : Set _)) ∧
          (inverseImageRing f.left.base (differentialOperatorSheaf Y').obj).obj.map
            (homOfLE i).op s = operatorGerms (f := f) h Q := by
  obtain ⟨W, B, r, hpW, hWU, hWB, hr⟩ := s.2 p hp
  obtain ⟨C, hC, hpC, hQ⟩ := exists_restrictOperators_mem_adjoin (X := Y') (U := B) r (hWB hpW)
  exact ⟨W ⊓ f.left ⁻¹ᵁ C, inf_le_left.trans hWU, C, inf_le_right, restrictOperators Y' hC r,
    ⟨hpW, hpC⟩, hQ, Subtype.ext (funext fun x => (hr x.1 x.2.1).trans
      (TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf Y').obj (homOfLE hC)
        (f.left.base x.1) x.2.2 r).symm)⟩

end Actions

namespace FormTransferEquiv

variable {T T' : TransferBimodules f} (e : FormTransferEquiv T) (e' : FormTransferEquiv T')
  {U : Y.left.Opens}

theorem rightEnd_mulOn {V : Y.left.Opens} (h : V ≤ U) {B : Y'.left.Opens} (hB : V ≤ f.left ⁻¹ᵁ B)
    (b : Γ(Y.left, U)) (η : TopForm Y V) (t : (functionSetting f).operators V) (l : FormDual Y' B) :
    rightEnd T h (MulOpposite.op (mulOn Y U b)) (e.equiv V (formTransferTmul hB η t l)) =
      e.equiv V (formTransferTmul hB (restrictSections Y h b • η) t l) := by
  refine (rightEnd_restrict T h le_rfl (mulOn Y U b) _).symm.trans ?_
  rw [restrictOperators_mulOn]
  exact e.act_function hB _ η t l

theorem rightEnd_vectorField {V : Y.left.Opens} (h : V ≤ U) {B : Y'.left.Opens}
    (hB : V ≤ f.left ⁻¹ᵁ B) (θ : vectorFields Y U) (η : TopForm Y V)
    (t : (functionSetting f).operators V) (l : FormDual Y' B) :
    rightEnd T h (MulOpposite.op θ.1) (e.equiv V (formTransferTmul hB η t l)) =
      -e.equiv V (formTransferTmul hB (TopForm.lieDerivative (restrictVectorField h θ) η) t l) -
        e.equiv V (formTransferTmul hB η
          (transferLeftAction f V (restrictVectorField h θ).1 t) l) :=
  (rightEnd_restrict T h le_rfl θ.1 _).symm.trans
    (e.act_vectorField hB (restrictVectorField h θ) η t l)

theorem sections_sub (a b : Γ(formTransfer f, U)) :
    e.sections e' U (e.equiv U a - e.equiv U b) = e'.equiv U a - e'.equiv U b := by
  rw [map_sub, sections_equiv, sections_equiv]

theorem sections_neg_sub (a b : Γ(formTransfer f, U)) :
    e.sections e' U (-e.equiv U a - e.equiv U b) = -e'.equiv U a - e'.equiv U b := by
  rw [map_sub, map_neg, sections_equiv, sections_equiv]

theorem sections_mulOn (b : Γ(Y.left, U)) (x : T.carrier.obj (op U)) :
    e.sections e' U (rightEnd T le_rfl (MulOpposite.op (mulOn Y U b)) x) =
      rightEnd T' le_rfl (MulOpposite.op (mulOn Y U b)) (e.sections e' U x) :=
  e.sections_apply_eq e' (fun _ h => rightEnd T h (MulOpposite.op (mulOn Y U b)))
    (fun _ h => rightEnd T' h (MulOpposite.op (mulOn Y U b)))
    (fun _ _ h i x => res_rightEnd T i h _ x) (fun _ _ h i x => res_rightEnd T' i h _ x)
    (fun V h _ hB η t l => (congrArg _ (e.rightEnd_mulOn h hB b η t l)).trans
      ((e.sections_equiv e' V _).trans (e'.rightEnd_mulOn h hB b η t l).symm)) x

theorem sections_vectorField (θ : vectorFields Y U) (x : T.carrier.obj (op U)) :
    e.sections e' U (rightEnd T le_rfl (MulOpposite.op θ.1) x) =
      rightEnd T' le_rfl (MulOpposite.op θ.1) (e.sections e' U x) :=
  e.sections_apply_eq e' (fun _ h => rightEnd T h (MulOpposite.op θ.1))
    (fun _ h => rightEnd T' h (MulOpposite.op θ.1))
    (fun _ _ h i x => res_rightEnd T i h _ x) (fun _ _ h i x => res_rightEnd T' i h _ x)
    (fun V h _ hB η t l => (congrArg _ (e.rightEnd_vectorField h hB θ η t l)).trans
      ((e.sections_neg_sub e' (U := V) _ _).trans (e'.rightEnd_vectorField h hB θ η t l).symm)) x

/-- The identification commutes with the operators of `Y`. -/
theorem sections_rightEnd [CharZero k] [Smooth Y.hom] {B : Y.left.Opens} (h : U ≤ B)
    (Q : differentialOperatorsOn Y B) (x : T.carrier.obj (op U)) :
    e.sections e' U (rightEnd T h (MulOpposite.op Q) x) =
      rightEnd T' h (MulOpposite.op Q) (e.sections e' U x) := by
  refine e'.ext_nhds fun p hp => ?_
  obtain ⟨W, hW, hpW, hQ⟩ := exists_restrictOperators_mem_adjoin (restrictOperators Y h Q) hp
  let S : Subring (differentialOperatorsOn Y W) := Subring.unop (intertwined
    (rightEnd T (U := W) (B := W) le_rfl) (rightEnd T' (U := W) (B := W) le_rfl)
      (e.sections e' W).toAddMonoidHom)
  have key : restrictOperators Y hW (restrictOperators Y h Q) ∈ S :=
    mem_subring_of_mem_adjoin S (e.sections_mulOn e') (e.sections_vectorField e') hQ
  have hT (T : TransferBimodules f) (x : T.carrier.obj (op U)) :
      T.res (homOfLE hW) (rightEnd T h (MulOpposite.op Q) x) = rightEnd T (B := W) le_rfl
        (MulOpposite.op (restrictOperators Y hW (restrictOperators Y h Q)))
          (T.res (homOfLE hW) x) :=
    (res_rightEnd T hW h Q x).trans ((rightEnd_restrict T h hW Q _).symm.trans
      (rightEnd_restrict T hW le_rfl (restrictOperators Y h Q) _).symm)
  refine ⟨W, hW, hpW, (e.sections_res e' hW _).symm.trans ((congrArg _ (hT T x)).trans
    ((key _).trans ((congrArg _ (e.sections_res e' hW x)).trans (hT T' _).symm)))⟩

theorem leftEnd_mulOn {B B' C : Y'.left.Opens} (j : C ≤ B) (j' : C ≤ B') (h : U ≤ f.left ⁻¹ᵁ C)
    (b : Γ(Y'.left, B)) (η : TopForm Y U) (t : (functionSetting f).operators U)
    (l : FormDual Y' B') :
    leftEnd T (h.trans fun _ hx => j hx) (mulOn Y' B b)
        (e.equiv U (formTransferTmul (h.trans fun _ hx => j' hx) η t l)) =
      e.equiv U (formTransferTmul h η t
        (restrictSections Y' j b • Scheme.Modules.restrictFunctionals j' l)) := by
  rw [← formTransferTmul_restrict j' h, ← leftEnd_restrict T j h, restrictOperators_mulOn,
    leftEnd_apply]
  exact e.function_smul h _ η t _

theorem leftEnd_vectorField {B B' C : Y'.left.Opens} (j : C ≤ B) (j' : C ≤ B')
    (h : U ≤ f.left ⁻¹ᵁ C) (θ : vectorFields Y' B) (η : TopForm Y U)
    (t : (functionSetting f).operators U) (l : FormDual Y' B') :
    leftEnd T (h.trans fun _ hx => j hx) θ.1
        (e.equiv U (formTransferTmul (h.trans fun _ hx => j' hx) η t l)) =
      e.equiv U (formTransferTmul h η t (FormDual.lieDerivative (restrictVectorField j θ)
        (Scheme.Modules.restrictFunctionals j' l))) -
        e.equiv U (formTransferTmul h η (transferPrecompose f h (restrictVectorField j θ).1 t)
          (Scheme.Modules.restrictFunctionals j' l)) := by
  have h₁ := congrArg (leftEnd T (h.trans fun _ hx => j hx) θ.1)
    (congrArg (e.equiv U) (formTransferTmul_restrict j' h η t l).symm)
  have h₂ := (leftEnd_restrict T j h θ.1
    (e.equiv U (formTransferTmul h η t (Scheme.Modules.restrictFunctionals j' l)))).symm
  exact (h₁.trans h₂).trans (e.vectorField_smul h (restrictVectorField j θ) η t _)

theorem sections_leftEnd_mulOn {B : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ B) (b : Γ(Y'.left, B))
    (x : T.carrier.obj (op U)) : e.sections e' U (leftEnd T h (mulOn Y' B b) x) =
      leftEnd T' h (mulOn Y' B b) (e.sections e' U x) :=
  e.sections_apply_eq e' (fun _ i => leftEnd T (i.trans h) (mulOn Y' B b))
    (fun _ i => leftEnd T' (i.trans h) (mulOn Y' B b))
    (fun _ _ i i' x => res_leftEnd T i' (i.trans h) _ x)
    (fun _ _ i i' x => res_leftEnd T' i' (i.trans h) _ x)
    (fun V i B' hB η t l =>
      (congrArg _ (e.leftEnd_mulOn (C := B ⊓ B') inf_le_left inf_le_right
        (le_inf (i.trans h) hB) b η t l)).trans ((e.sections_equiv e' V _).trans
          (e'.leftEnd_mulOn (C := B ⊓ B') inf_le_left inf_le_right
            (le_inf (i.trans h) hB) b η t l).symm)) x

theorem sections_leftEnd_vectorField {B : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ B)
    (θ : vectorFields Y' B) (x : T.carrier.obj (op U)) :
    e.sections e' U (leftEnd T h θ.1 x) = leftEnd T' h θ.1 (e.sections e' U x) :=
  e.sections_apply_eq e' (fun _ i => leftEnd T (i.trans h) θ.1)
    (fun _ i => leftEnd T' (i.trans h) θ.1)
    (fun _ _ i i' x => res_leftEnd T i' (i.trans h) _ x)
    (fun _ _ i i' x => res_leftEnd T' i' (i.trans h) _ x)
    (fun V i B' hB η t l =>
      (congrArg _ (e.leftEnd_vectorField (C := B ⊓ B') inf_le_left inf_le_right
        (le_inf (i.trans h) hB) θ η t l)).trans ((e.sections_sub e' (U := V) _ _).trans
          (e'.leftEnd_vectorField (C := B ⊓ B') inf_le_left inf_le_right
            (le_inf (i.trans h) hB) θ η t l).symm)) x

theorem sections_leftEnd {B : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ B)
    {Q : differentialOperatorsOn Y' B}
    (hQ : Q ∈ Algebra.adjoin k (Set.range (mulOn Y' B) ∪ (vectorFields Y' B : Set _)))
    (x : T.carrier.obj (op U)) :
    e.sections e' U (leftEnd T h Q x) = leftEnd T' h Q (e.sections e' U x) := by
  let S : Subring (differentialOperatorsOn Y' B) :=
    intertwined (leftEnd T h) (leftEnd T' h) (e.sections e' U).toAddMonoidHom
  have key : Q ∈ S :=
    mem_subring_of_mem_adjoin S (e.sections_leftEnd_mulOn e' h)
      (e.sections_leftEnd_vectorField e' h) hQ
  exact key x

/-- The identification commutes with the sections of `f⁻¹D_{Y'}`. -/
theorem sections_smul [CharZero k] [Smooth Y'.hom]
    (s : (inverseImageRing f.left.base (differentialOperatorSheaf Y').obj).obj.obj (op U))
    (x : T.carrier.obj (op U)) : e.sections e' U (s • x) = s • e.sections e' U x := by
  refine e'.ext_nhds fun p hp => ?_
  obtain ⟨V, i, C, h, Q, hpV, hQ, hs⟩ := exists_map_eq_operatorGerms s hp
  have hT (T : TransferBimodules f) (x : T.carrier.obj (op U)) :
      T.res (homOfLE i) (s • x) = leftEnd T h Q (T.res (homOfLE i) x) :=
    (T.carrier.map_smul (homOfLE i).op s x).trans (congrArg (· • T.res (homOfLE i) x) hs)
  exact ⟨V, i, hpV, (e.sections_res e' i _).symm.trans ((congrArg _ (hT T x)).trans
    ((e.sections_leftEnd e' h hQ _).trans
      ((congrArg _ (e.sections_res e' i x)).trans (hT T' _).symm)))⟩

/-- **The rules determine the bimodule.** -/
def isoOn [CharZero k] [Smooth Y.hom] [Smooth Y'.hom] : T.IsoOn T' ⊤ where
  app U _ := e.sections e' U
  app_res i _ x := e.sections_res e' i.le x
  app_smul _ s x := e.sections_smul e' s x
  app_act _ _ h Q x := e.sections_rightEnd e' h Q x

end FormTransferEquiv

end ClassicalLanglands
