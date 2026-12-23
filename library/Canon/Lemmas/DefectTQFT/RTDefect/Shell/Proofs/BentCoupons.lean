/-
Ribbon graphs with their lower ends bent up.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.MappingCylinder
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.StrandDrawings
import Canon.Lemmas.RibbonDiagram.RowDuality

/-!
# Ribbon graphs with bent ends

The lower ends of a ribbon graph can be bent up to the left, where they are negative points.  Up to
the comparison of right and left duals the value of the new graph is that of the old one, with its
lower row bent up as for the states of a sphere.

## Main definitions

* `DefectTQFT.RTDefect.signedRow V Y`: the row of the ends of strands.
* `DefectTQFT.RTDefect.bendGraph`: the graph with its lower ends bent up.
* `DefectTQFT.RTDefect.signedCoupons f`: a row of strands with coupons.
* `DefectTQFT.RTDefect.turnRow`: the comparison of right and left duals in a row.

## Main results

* `DefectTQFT.RTDefect.eval_bendGraph_comp`: the value of the graph.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect

open MappingCylinder

variable {B : Type u} {ι : Type w} (V : ι → B)

/-- The row of the ends of strands: the upper ends are positive, and the lower ones, which are bent
up, are negative. -/
abbrev signedRow {n : ℕ} (Y : Fin n → Bool × ι) : FreeMonoidalCategory (B × Bool) :=
  orderedTensor fun i => .of (V (Y i).2, (Y i).1)

variable [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]

/-- A ribbon graph with its lower ends bent up to the left, one after the other from the left on. -/
def bendGraph : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι) (Y : Fin m → Bool × ι),
    RibbonDiagramB B (signedRow V fun i => (true, X i)) (signedRow V Y) →
      RibbonDiagramB B .unit (signedRow V (bentRow h X Y))
  | 0, m, N, _, _, _, g => g.comp (.struct (eqToHom (by
      obtain rfl : N = m := by omega
      rfl)))
  | _ + 1, _, _, _, X, Y, g =>
    bendGraph (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y)
      ((RibbonDiagramB.struct (λ_ _).inv).comp
        (((RibbonDiagramB.nestedCup (.of (V (X 0), false))).tensor (.id _)).comp
          ((RibbonDiagramB.struct (α_ _ _ _).hom).comp ((RibbonDiagramB.id _).tensor g))))

/-- Strands with a coupon on each of them. -/
def signedCoupons : ∀ {n : ℕ} {a b : Fin n → B × Bool},
    (∀ i, RibbonDiagramB.obj (.of (a i)) ⟶ RibbonDiagramB.obj (.of (b i))) →
      RibbonDiagramB B (orderedTensor fun i => .of (a i)) (orderedTensor fun i => .of (b i))
  | 0, _, _, _ => .id _
  | _ + 1, a, b, f => (RibbonDiagramB.coupon (.of (a 0)) (.of (b 0)) (f 0)).tensor
      (signedCoupons fun i => f i.succ)

variable [BraidedCategory B] (θ : 𝟭 B ≅ 𝟭 B)

/-- Coupons that are inverse to each other. -/
theorem eval_signedCoupons_comp_eq_id : ∀ {n : ℕ} {a b : Fin n → B × Bool}
    (f : ∀ i, RibbonDiagramB.obj (.of (a i)) ⟶ RibbonDiagramB.obj (.of (b i)))
    (g : ∀ i, RibbonDiagramB.obj (.of (b i)) ⟶ RibbonDiagramB.obj (.of (a i)))
    (_ : ∀ i, f i ≫ g i = 𝟙 _),
    RibbonDiagramB.eval θ (signedCoupons f) ≫ RibbonDiagramB.eval θ (signedCoupons g) = 𝟙 _
  | 0, _, _, _, _, _ => Category.comp_id _
  | _ + 1, _, _, f, g, h => (tensorHom_comp_tensorHom _ _ _ _).trans
      ((congrArg₂ (fun f g => f ⊗ₘ g) (h 0) (eval_signedCoupons_comp_eq_id (fun i => f i.succ)
        (fun i => g i.succ) fun i => h i.succ)).trans (id_tensorHom_id _ _))

variable [LeftRigidCategory B] {θ} (hθ : IsRibbon θ)

/-- The comparison of the object of an end with that in the row of the equator: for a negative end
the comparison of the right and the left dual. -/
def turnEnd : ∀ a : Bool × ι, RibbonDiagramB.obj (.of (V a.2, a.1)) ≅ endObj V a
  | (true, _) => Iso.refl _
  | (false, a) => leftDualIso (RibbonDiagramB.objDualRowPairing hθ (.of (V a, false)))
      (inferInstance : ExactPairing (HasLeftDual.leftDual (V a)) (V a))

/-- The comparison of the objects of a row. -/
def turnRow : ∀ {n : ℕ} (Y : Fin n → Bool × ι),
    RibbonDiagramB.obj (signedRow V Y) ≅ orderedTensor fun i => endObj V (Y i)
  | 0, _ => Iso.refl _
  | _ + 1, Y => turnEnd V hθ (Y 0) ⊗ᵢ turnRow fun i => Y i.succ

/-- This is the value of a row of coupons. -/
theorem eval_signedCoupons_turnEnd : ∀ {n : ℕ} (Y : Fin n → Bool × ι),
    RibbonDiagramB.eval θ (signedCoupons (a := fun i => (V (Y i).2, (Y i).1))
      (b := fun i => (endObj V (Y i), true)) fun i => (turnEnd V hθ (Y i)).hom) =
        (turnRow V hθ Y).hom ≫ eqToHom (obj_strandRow fun i => endObj V (Y i)).symm
  | 0, _ => (Category.comp_id _).symm
  | _ + 1, Y => by
    have key {A A' R S S' : B} (e : S = S') (j : A ⟶ A') (t : R ⟶ S) (e' : A' ⊗ S = A' ⊗ S') :
        (j ⊗ₘ (t ≫ eqToHom e)) = (j ⊗ₘ t) ≫ eqToHom e' := by
      subst e
      simp
    exact (congrArg ((turnEnd V hθ (Y 0)).hom ⊗ₘ ·)
      (eval_signedCoupons_turnEnd fun i => Y i.succ)).trans
        (key (obj_strandRow fun i => endObj V (Y i.succ)).symm _ _ _)

/-- For positive ends this is the identity. -/
theorem turnRow_positive : ∀ {n : ℕ} (X : Fin n → ι),
    (turnRow V hθ fun i => (true, X i)).hom = eqToHom (obj_strandRow fun i => V (X i))
  | 0, _ => rfl
  | _ + 1, X => by
    have key {A R S : B} (e : R = S) (e' : A ⊗ R = A ⊗ S) : 𝟙 A ⊗ₘ eqToHom e = eqToHom e' := by
      subst e
      simp
    exact (congrArg (𝟙 (V (X 0)) ⊗ₘ ·) (turnRow_positive fun i => X i.succ)).trans
      (key (obj_strandRow fun i => V (X i.succ)) _)

/-- The cup over a negative end, read in the row of the equator. -/
theorem eval_nestedCup_comp_turnEnd (a : ι) :
    RibbonDiagramB.eval θ (RibbonDiagramB.nestedCup (.of (V a, false))) ≫
      (turnEnd V hθ (false, a)).hom ▷ V a = η_ (HasLeftDual.leftDual (V a)) (V a) := by
  have h := @coevaluation_comp_leftAdjointMate B _ _ (V a) (V a) inferInstance
    { leftDual := _, exact := RibbonDiagramB.objDualRowPairing hθ (.of (V a, false)) } (𝟙 (V a))
  refine h.trans ?_
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **The value of a graph with bent ends.** -/
theorem eval_bendGraph_comp : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι)
    (Y : Fin m → Bool × ι)
    (g : RibbonDiagramB B (signedRow V fun i => (true, X i)) (signedRow V Y)),
    RibbonDiagramB.eval θ (bendGraph V h X Y g) ≫ (turnRow V hθ (bentRow h X Y)).hom =
      bendEquiv V h X Y ((turnRow V hθ fun i => (true, X i)).inv ≫ RibbonDiagramB.eval θ g ≫
        (turnRow V hθ Y).hom)
  | 0, m, N, h, X, Y, g => by
    obtain rfl : N = m := by omega
    exact (congrArg (· ≫ (turnRow V hθ Y).hom) (Category.comp_id _)).trans
      ((Category.comp_id _).trans (Category.id_comp _)).symm
  | n + 1, m, N, h, X, Y, g => by
    refine (eval_bendGraph_comp (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y) _).trans ?_
    refine congrArg (bendEquiv V (by omega) (fun i => X i.succ) (Fin.cons (false, X 0) Y)) ?_
    have key {A A' A'' R R' S S' : B} [ExactPairing A'' A] (c : 𝟙_ B ⟶ A' ⊗ A) (j : A' ⟶ A'')
        (hj : c ≫ j ▷ A = η_ A'' A) (a : R' ⟶ R) (g : A ⊗ R ⟶ S) (t : S ⟶ S') :
        a ≫ ((λ_ R).inv ≫ (c ⊗ₘ 𝟙 R) ≫ (α_ _ _ _).hom ≫ (𝟙 A' ⊗ₘ g)) ≫ (j ⊗ₘ t) =
          tensorLeftHomEquiv R' A'' A S' ((𝟙 A ⊗ₘ a) ≫ g ≫ t) := by
      have e : A' ◁ g ≫ (j ⊗ₘ t) = j ▷ (A ⊗ R) ≫ A'' ◁ (g ≫ t) := by
        rw [MonoidalCategory.tensorHom_def, whisker_exchange_assoc,
          ← MonoidalCategory.whiskerLeft_comp]
      simp only [tensorHom_id, id_tensorHom, Category.assoc, e, tensorLeftHomEquiv, ← hj,
        Equiv.coe_fn_mk, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
        ← associator_naturality_left_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc]
    exact key (A := V (X 0)) (A'' := HasLeftDual.leftDual (V (X 0))) _ _
      (eval_nestedCup_comp_turnEnd V hθ (X 0)) (turnRow V hθ fun i => (true, X i.succ)).inv
      (RibbonDiagramB.eval θ g) (turnRow V hθ Y).hom

end DefectTQFT.RTDefect

end
