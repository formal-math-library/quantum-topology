import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCover
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Coproduct
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohCoproduct
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.PiLift

/-!
# D-modules on a prestack covered by disjoint pieces

Let a family of morphisms of prestacks in groupoids into `X` be fully faithful on the morphisms
into non-zero reduced algebras, have disjoint images there, and reach every point over a reduced
algebra on the parts of a finite decomposition of the spectrum into clopens.  Then D-modules on
`X` are the families of D-modules on the pieces.

## Main results

* `DerivedGeometry.ClassicalPrestack.isIso_piLift_dmodPullback_coproductι`: D-modules on a
  coproduct.
* `DerivedGeometry.ClassicalPrestack.isEquivalence_piLift_dmodPullback`: D-modules on a prestack
  covered by disjoint pieces.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {ι : Type (u + 1)} {X' : ι → ClassicalPrestack k}
  {X : ClassicalPrestack k}

/-- The map of de Rham prestacks of a morphism on a coproduct restricts to those of its
components. -/
theorem deRhamMap_coproductι_comp (F : ∀ i, (X' i).toBasedCategory ⥤ᵇ X.toBasedCategory) (i : ι) :
    deRhamMap (coproductι i) ≫ deRhamMap (coproductDesc F) = deRhamMap (F i) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  ext n ⟨⟨x, a⟩, hx⟩
  rfl

variable [Algebra ℚ k]

/-- D-modules on a coproduct are the families of D-modules on the summands. -/
theorem isIso_piLift_dmodPullback_coproductι :
    IsIso (Pi.lift fun i => dmodPullback (coproductι (X' := X') i)) := by
  let c (Δ : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ Δ := (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
  have hpt : ∀ (W : Prestack k) (Δ : SimplexCategoryᵒᵖ)
      (w : (Prestack.QCoh W : SSet.{u + 1}).obj Δ),
      (Prestack.qcohProj W).app Δ w.1 = NFin.{u + 1}.map (c Δ) (NFin.pt 1) := fun W Δ w => by
    obtain ⟨f, hf⟩ := w.2
    rw [← hf, show f = c Δ from
      Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        Subsingleton.elim (α := Fin 1) _ _)))]
  refine isIso_pi_lift_of_bijective _ _ (fun Δ x y h => Subtype.ext ?_) fun Δ z => ?_
  · exact Prestack.pullback_jointly_injective (fun i => deRhamMap (coproductι (X' := X') i))
      bijective_deRhamMap_coproductι Δ ((hpt _ Δ x).trans (hpt _ Δ y).symm) fun i =>
        congrArg Subtype.val (h i)
  · obtain ⟨y, hy, hy'⟩ :=
      Prestack.exists_pullback_eq (fun i => deRhamMap (coproductι (X' := X') i))
        bijective_deRhamMap_coproductι Δ (NFin.{u + 1}.map (c Δ) (NFin.pt 1))
        (fun i => (z i).1) fun i => hpt _ Δ (z i)
    exact ⟨⟨y, c Δ, hy.symm⟩, fun i => Subtype.ext (hy' i)⟩

variable (F : ∀ i, (X' i).toBasedCategory ⥤ᵇ X.toBasedCategory)

omit [Algebra ℚ k] in
/-- A family that is fully faithful on the morphisms into non-zero reduced algebras, with
disjoint images there, is so on its coproduct. -/
theorem bijective_coproductDesc_map
    (hff : ∀ i (z z' : (X' i).obj), IsReduced ((X' i).p.obj z') → Nontrivial ((X' i).p.obj z') →
      Function.Bijective ((F i).map : (z ⟶ z') → ((F i).obj z ⟶ (F i).obj z')))
    (hdisj : ∀ i j (z : (X' i).obj) (z' : (X' j).obj), IsReduced ((X' j).p.obj z') →
      Nontrivial ((X' j).p.obj z') → Nonempty ((F i).obj z ⟶ (F j).obj z') → i = j) :
    ∀ z z' : (coproduct X').obj, IsReduced ((coproduct X').p.obj z') →
      Nontrivial ((coproduct X').p.obj z') → Function.Bijective
        ((coproductDesc F).map :
          (z ⟶ z') → ((coproductDesc F).obj z ⟶ (coproductDesc F).obj z')) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hr hn
  refine ⟨?_, fun φ => ?_⟩
  · rintro ⟨h, f⟩ ⟨h', g⟩ e
    obtain rfl : i = j := h
    exact congrArg (fun l : x ⟶ y => (CoproductPoint.Hom.mk rfl l :
      CoproductPoint.Hom (X' := X') ⟨i, x⟩ ⟨i, y⟩)) ((hff i x y hr hn).1 e)
  · obtain rfl := hdisj i j x y hr hn ⟨φ⟩
    obtain ⟨f, hf⟩ := (hff i x y hr hn).2 φ
    exact ⟨(coproductι i).map f, hf⟩

/-- **D-modules on a prestack covered by disjoint pieces are the families of D-modules on the
pieces.**  It is enough that the pieces reach every point over a reduced algebra on the parts of
a finite decomposition of the spectrum into clopens. -/
theorem isEquivalence_piLift_dmodPullback
    (hff : ∀ i (z z' : (X' i).obj), IsReduced ((X' i).p.obj z') → Nontrivial ((X' i).p.obj z') →
      Function.Bijective ((F i).map : (z ⟶ z') → ((F i).obj z ⟶ (F i).obj z')))
    (hdisj : ∀ i j (z : (X' i).obj) (z' : (X' j).obj), IsReduced ((X' j).p.obj z') →
      Nontrivial ((X' j).p.obj z') → Nonempty ((F i).obj z ⟶ (F j).obj z') → i = j)
    (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ (n : ℕ) (e : Fin n → X.p.obj a),
      CompleteOrthogonalIdempotents e ∧ ∀ (l : Fin n) (b : X.obj) (φ : a ⟶ b),
        IsReduced (X.p.obj b) → (X.p.map φ).hom (e l) = 1 →
          ∃ i z, Nonempty ((F i).obj z ⟶ b)) :
    InfinityCat.IsEquivalence (Pi.lift fun i => dmodPullback (F i)) := by
  have h : InfinityCat.IsEquivalence (dmodPullback (coproductDesc F)) :=
    isEquivalence_dmodPullback_of_clopen _ (bijective_coproductDesc_map F hff hdisj) fun a ha => by
      obtain ⟨n, e, he, hb⟩ := hcov a ha
      refine ⟨n, e, he, fun l b φ h₁ h₂ => ?_⟩
      obtain ⟨i, z, hz⟩ := hb l b φ h₁ h₂
      exact ⟨⟨i, z⟩, hz⟩
  have := isIso_piLift_dmodPullback_coproductι (X' := X')
  have := Prestack.quasicategory_qcoh (deRham (coproduct X'))
  have hcomp : (Pi.lift fun i => dmodPullback (F i)) =
      dmodPullback (coproductDesc F) ≫ Pi.lift fun i => dmodPullback (coproductι i) := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π, dmodPullback, dmodPullback, dmodPullback,
      ← cancel_mono (Prestack.QCoh (deRham (X' i))).ι]
    simp only [Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc, ← Prestack.pullback_comp,
      deRhamMap_coproductι_comp]
  rw [hcomp]
  exact h.comp (isEquivalence_of_isIso _)

end DerivedGeometry.ClassicalPrestack

end
