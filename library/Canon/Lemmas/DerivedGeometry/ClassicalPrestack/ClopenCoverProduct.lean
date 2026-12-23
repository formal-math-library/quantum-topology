import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCoverFamily
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DModCoproduct

/-!
# Sheaves on a product with a de Rham prestack covered by disjoint pieces

If disjoint pieces cover a prestack in groupoids on clopen parts, then for every prestack `S` the
sheaves on the product of `S` with its de Rham prestack are the families of sheaves on the
products of `S` with those of the pieces.

## Main results

* `DerivedGeometry.Prestack.isPullback_dgPointsMap_prod`
* `DerivedGeometry.ClassicalPrestack.isEquivalence_piLift_underlyingPullback_prod`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (S Y : Prestack k)

/-- The dg points of a product are the pairs of dg points over one algebra. -/
theorem isPullback_dgPointsMap_prod :
    IsPullback (dgPointsMap (prod.snd S Y)) (dgPointsMap (prod.fst S Y)) (dgPoints.algebra Y)
      (dgPoints.algebra S) := by
  have hι : ∀ {U V : Prestack k} (h : U ⟶ V), dgPointsMap h ≫ (dgPoints V).ι ≫ fst _ _ =
      ((dgPoints U).ι ≫ fst _ _) ≫ Hom.points h := fun h => by
    rw [dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst, Category.assoc]
  refine IsPullback.flip (IsPullback.of_right ?_ ?_ (isPullback_dgPoints S))
  · rw [hι, ← (isPullback_dgPoints Y).w]
    exact (isPullback_dgPointsMap (prod.snd S Y)).paste_horiz
      (IsPullback.of_hasPullback S.proj Y.proj)
  · rw [dgPointsMap_algebra, dgPointsMap_algebra]

variable {S Y}

/-- Products with a prestack keep disjoint unions of points. -/
theorem bijective_points_prodMap {ι : Type (u + 1)} {Y' : ι → Prestack k} (f : ∀ i, Y' i ⟶ Y)
    (hf : ∀ n, Function.Bijective fun p : Σ i, (Y' i).points.obj n =>
      (Hom.points (f p.1)).app n p.2) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun p : Σ i, (prod S (Y' i)).points.obj n =>
      (Hom.points (prod.map (𝟙 S) (f p.1))).app n p.2 := by
  have sq : ∀ W : Prestack k, IsPullback ((Hom.points (prod.fst S W)).app n)
      ((Hom.points (prod.snd S W)).app n) (S.proj.app n) (W.proj.app n) := fun W =>
    (IsPullback.of_hasPullback S.proj W.proj).map ((CategoryTheory.evaluation _ _).obj n)
  have h₁ : ∀ i x, (Hom.points (prod.fst S Y)).app n ((Hom.points (prod.map (𝟙 S) (f i))).app n x) =
      (Hom.points (prod.fst S (Y' i))).app n x := fun i x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (show Hom.points (prod.map (𝟙 S) (f i)) ≫
      Hom.points (prod.fst S Y) = Hom.points (prod.fst S (Y' i)) from
        (pullback.lift_fst _ _ _).trans (Category.comp_id _)) n) x
  have h₂ : ∀ i x, (Hom.points (prod.snd S Y)).app n ((Hom.points (prod.map (𝟙 S) (f i))).app n x) =
      (Hom.points (f i)).app n ((Hom.points (prod.snd S (Y' i))).app n x) := fun i x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (show Hom.points (prod.map (𝟙 S) (f i)) ≫
      Hom.points (prod.snd S Y) = Hom.points (prod.snd S (Y' i)) ≫ Hom.points (f i) from
        pullback.lift_snd _ _ _) n) x
  refine ⟨?_, fun z => ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hs := congrArg (fun w => (Hom.points (prod.snd S Y)).app n w) h
    simp only [h₂] at hs
    obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1
      ((hf n).1 (a₁ := ⟨i, (Hom.points (prod.snd S (Y' i))).app n x⟩)
        (a₂ := ⟨j, (Hom.points (prod.snd S (Y' j))).app n y⟩) hs)
    have hs' := congrArg (fun w => (Hom.points (prod.fst S Y)).app n w) h
    simp only [h₁] at hs'
    exact Sigma.ext rfl (heq_of_eq (Types.ext_of_isPullback (sq (Y' i)) hs' (eq_of_heq hy)))
  · obtain ⟨⟨i, y⟩, hy⟩ := (hf n).2 ((Hom.points (prod.snd S Y)).app n z)
    obtain ⟨x, hx₁, hx₂⟩ := Types.exists_of_isPullback (sq (Y' i))
      ((Hom.points (prod.fst S Y)).app n z) y (by
        rw [← NatTrans.comp_app_apply, ← Hom.points_proj (f i), NatTrans.comp_app_apply]
        exact (ConcreteCategory.congr_hom (sq Y).w z).trans (congrArg (Y.proj.app n) hy.symm))
    refine ⟨⟨i, x⟩, Types.ext_of_isPullback (sq Y) ?_ ?_⟩
    · exact (h₁ i x).trans hx₁
    · exact (h₂ i x).trans ((congrArg _ hx₂).trans hy)

end DerivedGeometry.Prestack

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (S : Prestack k) {X Z : ClassicalPrestack k}

/-- **Sheaves on a product see the points of the de Rham factor only locally on clopen parts.** -/
theorem isEquivalence_underlyingPullback_prod_of_clopen
    (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (hff : ∀ z z' : Z.obj, IsReduced (Z.p.obj z') → Nontrivial (Z.p.obj z') →
      Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
    (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ (n : ℕ) (e : Fin n → X.p.obj a),
      CompleteOrthogonalIdempotents e ∧ ∀ (i : Fin n) (b : X.obj) (φ : a ⟶ b),
        IsReduced (X.p.obj b) → (X.p.map φ).hom (e i) = 1 → ∃ z, Nonempty (G.obj z ⟶ b)) :
    InfinityCat.IsEquivalence
      (Prestack.underlyingPullback (Prestack.prod.map (𝟙 S) (deRhamMap G))) := by
  let F := Prestack.prod.map (𝟙 S) (deRhamMap G)
  let v := lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1))
  have hb : ∀ W : Prestack k,
      MarkedPair.baseAt (Prestack.dgPoints.algebra W ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
        Prestack.dgPoints.algebra W ≫ v := fun W => by
    rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
      comp_const]
  have hb' : MarkedPair.baseAt
      (Prestack.dgPoints.algebra (Prestack.prod S (deRham Z)) ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1) = Prestack.dgPointsMap F ≫
        Prestack.dgPoints.algebra (Prestack.prod S (deRham X)) ≫ v := by
    rw [hb, ← Category.assoc (Prestack.dgPointsMap _), Prestack.dgPointsMap_algebra]
  have h := descends_baseChange_of_clopen G hff hcov
    (Prestack.leftFibrations_dgPointsAlgebra S) (Prestack.isPullback_dgPointsMap_prod S (deRham X))
    (Prestack.isPullback_dgPointsMap_prod S (deRham Z)) (Prestack.dgPointsMap F)
    (by
      rw [← Prestack.dgPointsMap_comp]
      exact congrArg Prestack.dgPointsMap (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((pullback.lift_fst _ _ _).trans (Category.comp_id _)))))
    (by
      rw [← Prestack.dgPointsMap_comp, ← Prestack.dgPointsMap_comp]
      exact congrArg Prestack.dgPointsMap (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        (pullback.lift_snd _ _ _))))
  rw [Prestack.dgPointsMap_algebra] at h
  exact (MarkedPair.Descends.iff_isEquivalence (isCoCartesianFamily_moduleFamilyProj k).1.1
    (hb _) hb' (Prestack.whiskerLeft_underlyingPullback_family F)).2 h

variable {ι : Type (u + 1)} {X' : ι → ClassicalPrestack k}

/-- Sheaves on the product with a coproduct are the families of sheaves on the products. -/
theorem isIso_piLift_underlyingPullback_prod_coproductι :
    IsIso (Pi.lift fun i => Prestack.underlyingPullback
      (Prestack.prod.map (𝟙 S) (deRhamMap (coproductι (X' := X') i)))) := by
  let c (Δ : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ Δ := (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
  have hf := Prestack.bijective_points_prodMap (S := S)
    (fun i => deRhamMap (coproductι (X' := X') i)) bijective_deRhamMap_coproductι
  have hpt : ∀ (W : Prestack k) (Δ : SimplexCategoryᵒᵖ)
      (w : (Prestack.QCoh W : SSet.{u + 1}).obj Δ),
      (Prestack.qcohProj W).app Δ w.1 = NFin.{u + 1}.map (c Δ) (NFin.pt 1) := fun W Δ w => by
    obtain ⟨f, hf⟩ := w.2
    rw [← hf, show f = c Δ from
      Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        Subsingleton.elim (α := Fin 1) _ _)))]
  refine isIso_pi_lift_of_bijective _ _ (fun Δ x y h => Subtype.ext ?_) fun Δ z => ?_
  · exact Prestack.pullback_jointly_injective
      (fun i => Prestack.prod.map (𝟙 S) (deRhamMap (coproductι (X' := X') i))) hf Δ
      ((hpt _ Δ x).trans (hpt _ Δ y).symm) fun i => congrArg Subtype.val (h i)
  · obtain ⟨y, hy, hy'⟩ := Prestack.exists_pullback_eq
      (fun i => Prestack.prod.map (𝟙 S) (deRhamMap (coproductι (X' := X') i))) hf Δ
      (NFin.{u + 1}.map (c Δ) (NFin.pt 1)) (fun i => (z i).1) fun i => hpt _ Δ (z i)
    exact ⟨⟨y, c Δ, hy.symm⟩, fun i => Subtype.ext (hy' i)⟩

variable (F : ∀ i, (X' i).toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- **Sheaves on a product with a de Rham prestack covered by disjoint pieces are the families
of sheaves on the pieces.** -/
theorem isEquivalence_piLift_underlyingPullback_prod
    (hff : ∀ i (z z' : (X' i).obj), IsReduced ((X' i).p.obj z') → Nontrivial ((X' i).p.obj z') →
      Function.Bijective ((F i).map : (z ⟶ z') → ((F i).obj z ⟶ (F i).obj z')))
    (hdisj : ∀ i j (z : (X' i).obj) (z' : (X' j).obj), IsReduced ((X' j).p.obj z') →
      Nontrivial ((X' j).p.obj z') → Nonempty ((F i).obj z ⟶ (F j).obj z') → i = j)
    (hcov : ∀ a : X.obj, IsReduced (X.p.obj a) → ∃ (n : ℕ) (e : Fin n → X.p.obj a),
      CompleteOrthogonalIdempotents e ∧ ∀ (l : Fin n) (b : X.obj) (φ : a ⟶ b),
        IsReduced (X.p.obj b) → (X.p.map φ).hom (e l) = 1 →
          ∃ i z, Nonempty ((F i).obj z ⟶ b)) :
    InfinityCat.IsEquivalence (Pi.lift fun i =>
      Prestack.underlyingPullback (Prestack.prod.map (𝟙 S) (deRhamMap (F i)))) := by
  have h := isEquivalence_underlyingPullback_prod_of_clopen S _
    (bijective_coproductDesc_map F hff hdisj) fun a ha => by
      obtain ⟨n, e, he, hb⟩ := hcov a ha
      refine ⟨n, e, he, fun l b φ h₁ h₂ => ?_⟩
      obtain ⟨i, z, hz⟩ := hb l b φ h₁ h₂
      exact ⟨⟨i, z⟩, hz⟩
  have := isIso_piLift_underlyingPullback_prod_coproductι S (X' := X')
  have := Prestack.quasicategory_qcoh (Prestack.prod S (deRham (coproduct X')))
  have hcomp : (Pi.lift fun i =>
      Prestack.underlyingPullback (Prestack.prod.map (𝟙 S) (deRhamMap (F i)))) =
      Prestack.underlyingPullback (Prestack.prod.map (𝟙 S) (deRhamMap (coproductDesc F))) ≫
        Pi.lift fun i => Prestack.underlyingPullback
          (Prestack.prod.map (𝟙 S) (deRhamMap (coproductι i))) := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Pi.lift_π, ← Prestack.underlyingPullback_comp,
      ← deRhamMap_coproductι_comp F i]
    refine congrArg Prestack.underlyingPullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (pullback.hom_ext ?_ ?_)))
    · exact (pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
          ((Category.comp_id _).trans (pullback.lift_fst _ _ _))))).symm
    · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullback.lift_snd _ _ _)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _))))).symm
  rw [hcomp]
  exact h.comp (isEquivalence_of_isIso _)

end DerivedGeometry.ClassicalPrestack

end
