import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical
import Canon.CobordismProgram.Noncompact.Proofs.DualObjects.Reduction

/-!
# Every class of bordisms has its objects among those without critical points

At an index whose last entry is zero each member meets only the interval of that direction, where
it projects submersively to the last time.  So the objects of any class of labelled bordisms that
contains those without critical points are among these, and the theories on the class are the
theories in the part of the target on the objects with duals.

## Main results

* `CobordismProgram.Noncompact.isRegular_of_last_eq_zero`
* `CobordismProgram.Noncompact.isIso_postcomp_of_noCriticalSub_le`
* `CobordismProgram.Noncompact.exists_equivalence_image_of_dualObjects`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge Canon.Bordism
open CobordismLow CobordismLow.DualLink CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (IsRegular regularSub)

noncomputable section

namespace CobordismProgram.Noncompact

/-- **Over one interval of the last time there are no critical points of it.** -/
theorem isRegular_of_last_eq_zero {n m l : ℕ} {k : Fin (n + 1) → ℕ}
    (σ : BordismFamily (n + 1) m k l) (h0 : k (Fin.last n) = 0) : IsRegular σ := by
  intro p hp
  have hbox := σ.isBordismFamily_total.mem_box p hp (Fin.last n)
  refine σ.isBordismFamily_total.submersive p hp (Fin.last n) 0 ⟨hbox.1.le, hbox.2.le.trans ?_⟩
  rw [show Fin.last (k (Fin.last n)) = 0 from Fin.ext h0]
  rfl

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {ι : D ⟶ C}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
      ∀ v : zeroIndex 2 ⟶ K.unop,
        ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ dualizableObjects hC m)

include hι

/-- **Theories on a class of labelled bordisms containing those without critical points are the
theories in the part on the objects with duals.** -/
theorem isIso_postcomp_of_noCriticalSub_le (hD : IsSymmetricMonoidalComplete D)
    {Q : Local.Sub (Opens.fieldBord Framed.labelType)} (hQ : Generation.noCriticalSub ≤ Q) :
    IsIso (coherentNat.postcomp Q.toDiagram (Functor.uncurry.map ι)) :=
  isIso_postcomp_of_objects hC hι hD (Local.Sub.homOfLE hQ) fun _ y ↦
    ⟨⟨y.1, Eq.mpr (congrArg (fun S : Local.Sub (Opens.fieldBord Framed.labelType) ↦ S.Mem y.1)
      Slices.criticalSub_false_eq) (isRegular_of_last_eq_zero _ rfl)⟩, rfl⟩

omit hι in
/-- Values at a vertex commute with pushing theories into the target of a part. -/
theorem postcomp_evalAt_objects (S : Local.Diagram 2)
    (x : (S.obj (objectIndex 2)) _⦋0⦌) :
    coherentNat.postcomp S (Functor.uncurry.map ι) ≫
        coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 2) x =
      coherentNat.evalAt (G := Functor.uncurry.obj D) (objectIndex 2) x ≫
        (ι.app (1 : ℕ)).app (op (zeroIndex 2)) :=
  coherentNat.postcomp_evalAt (Functor.uncurry.map ι) _ _

/-- **From the part on the objects with duals to the whole target.** If evaluation at a point is
a weak equivalence from the theories in the part onto a union `P` of components of its objects,
and these theories are all theories in the target, then it is one from the theories in the target
onto the image of `P`. -/
theorem exists_equivalence_image_of_dualObjects {S : Local.Diagram 2}
    (x : (S.obj (objectIndex 2)) _⦋0⦌)
    [IsIso (coherentNat.postcomp S (Functor.uncurry.map ι))]
    (P : Set (D.obj (1 : ℕ)).Obj) (A : (D.obj (1 : ℕ)).core.Subcomplex)
    (hA : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (D.obj (1 : ℕ)).core.obj Δ),
      s ∈ A.obj Δ ↔ ∀ v : ⦋0⦌ ⟶ Δ.unop, (D.obj (1 : ℕ)).core.map v.op s ∈ P)
    (B : (C.obj (1 : ℕ)).core.Subcomplex)
    (hB : ∀ (Δ : SimplexCategoryᵒᵖ) (s : (C.obj (1 : ℕ)).core.obj Δ),
      s ∈ B.obj Δ ↔ ∀ v : ⦋0⦌ ⟶ Δ.unop, (C.obj (1 : ℕ)).core.map v.op s ∈
        ((ι.app (1 : ℕ)).app (op (zeroIndex 2))).app (op ⦋0⦌) '' P)
    (h : ∃ φ : coherentNat S (Functor.uncurry.obj D) ⟶ (A : SSet.{0}),
      φ ≫ A.ι = coherentNat.evalAt (G := Functor.uncurry.obj D) (objectIndex 2) x ∧
        HigherCat.IsWeakEquivalence φ) :
    ∃ φ : coherentNat S (Functor.uncurry.obj C) ⟶ (B : SSet.{0}),
      φ ≫ B.ι = coherentNat.evalAt (G := Functor.uncurry.obj C) (objectIndex 2) x ∧
        HigherCat.IsWeakEquivalence φ := by
  obtain ⟨φ, hφ, hw⟩ := h
  let ι₀ : (D.obj (1 : ℕ)).core ⟶ (C.obj (1 : ℕ)).core :=
    (ι.app (1 : ℕ)).app (op (zeroIndex 2))
  have hle : SSet.Subcomplex.range (A.ι ≫ ι₀) ≤ B := by
    rintro Δ _ ⟨⟨z, hz⟩, rfl⟩
    exact (hB Δ _).2 fun v ↦ ⟨_, (hA Δ z).1 hz v, NatTrans.naturality_apply ι₀ v.op z⟩
  let j : (A : SSet.{0}) ⟶ (B : SSet.{0}) := SSet.Subcomplex.lift (A.ι ≫ ι₀) hle
  have hj : ∀ l, Function.Bijective (j.app l) := fun l ↦ by
    refine ⟨fun a b e ↦ Subtype.ext ((hι (1 : ℕ) _).1.injective l (congrArg Subtype.val e)),
      fun ⟨s, hs⟩ ↦ ?_⟩
    obtain ⟨Δ⟩ := l
    induction Δ using SimplexCategory.rec with | _ q
    obtain ⟨a, -, ha⟩ := (hB _ s).1 hs (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)
    obtain ⟨z, hz⟩ := (hι (1 : ℕ) (op (zeroIndex 2))).1.mem_range s _ ⟨a, ha⟩
    refine ⟨⟨z, (hA _ z).2 fun v ↦ ?_⟩, Subtype.ext hz⟩
    obtain ⟨b, hb, hb'⟩ := (hB _ s).1 hs v
    have e : ι₀.app (op ⦋0⦌) ((D.obj (1 : ℕ)).core.map v.op z) = ι₀.app (op ⦋0⦌) b := by
      exact (NatTrans.naturality_apply ι₀ v.op z).trans ((congrArg _ hz).trans hb'.symm)
    rw [(hι (1 : ℕ) (op (zeroIndex 2))).1.injective _ e]
    exact hb
  have : ∀ l, IsIso (j.app l) := fun l ↦ (isIso_iff_bijective _).2 (hj l)
  have : IsIso j := NatIso.isIso_of_isIso_app _
  refine ⟨inv (coherentNat.postcomp S (Functor.uncurry.map ι)) ≫ φ ≫ j, ?_,
    (isWeakEquivalence_of_isIso _).comp (hw.comp (isWeakEquivalence_of_isIso j))⟩
  rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι]
  exact (IsIso.inv_comp_eq _).2 ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ι₀) hφ).trans (postcomp_evalAt_objects S x).symm))

end CobordismProgram.Noncompact
