import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobiUnique
import Canon.Lemmas.ClassicalLanglands.WeilPairing.BundlePullback
import Canon.Lemmas.ClassicalLanglands.WeilPairing.DiagonalValue
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PointBundle
import Canon.Lemmas.MainEquivalence.LeviTwist.LineIsos
import Canon.Lemmas.SatakeTheory.ModuleFibre.CutTransport

/-!
# The Weil line and the diagonal

A map from a smooth projective curve `X` to its Picard stack that the line bundle of the diagonal
classifies sends a point `x` to `O(x)`. The inverse image of the Weil line along the map from
`Pic × X` to `Pic × Pic` is the line with fibre `x^*E` at `(E, x)`.

## Main results

* `ClassicalLanglands.nonempty_weilLine_diagonal_iso`.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite DerivedGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules (pullbackCompCongrIso IsPullbackSquare IsPullbackComp)

namespace AlgebraicGeometry

/-- Maps that compose give a square with the identification along the composite. -/
theorem Scheme.Modules.IsPullbackComp.isPullbackSquare_hom {X Y Z : Scheme.{u}} {g : X ⟶ Y}
    {g' : Y ⟶ Z} {g'' : X ⟶ Z} {e : g ≫ g' = g''} {M : Z.Modules} {M' : Y.Modules}
    {M'' : X.Modules} {a' : (pullback g').obj M ⟶ M'} {a : (pullback g).obj M' ⟶ M''}
    {a'' : (pullback g'').obj M ⟶ M''} (h : IsPullbackComp g g' e a' a a'') :
    IsPullbackSquare g a' a'' (pullbackCompCongrIso e M).hom a :=
  h

/-- The Weil pairing with an inverse image of a family that is given by a module on `X × T`. -/
theorem DetCohomology.BundleFamily.weilClass_along {k : Type u} [Field k]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [IsSmoothProjectiveCurve f] {Y : Type v} [Category* Y]
    {π : Y ⥤ Over (Spec (.of k))} {W : Type w} [Category* W] {Ψ : W ⥤ Y}
    {σ : W ⥤ Over (Spec (.of k))} {T : Over (Spec (.of k))} (E : BundleFamily f σ)
    (F : BundleFamily f π) (h : Ψ ⋙ π = σ) {x : ∀ w, π.obj (Ψ.obj w) ⟶ T}
    (hx : ∀ (a b : W) (g : a ⟶ b), π.map (Ψ.map g) ≫ x b = x a) {x' : ∀ w, σ.obj w ⟶ T}
    (hx' : ∀ (a b : W) (g : a ⟶ b), σ.map g ≫ x' b = x' a) (hxx' : HEq x x')
    {L : (Total f T).Modules} (hL : L.IsVectorBundle)
    (e : ∀ w, (Scheme.Modules.pullback (totalMap f (x w))).obj L ⟶ F.obj (Ψ.obj w))
    (he : ∀ w, IsIso (e w)) (he' : ∀ {a b : W} (g : a ⟶ b),
      IsPullbackComp (totalMap f (π.map (Ψ.map g))) (totalMap f (x b))
        (totalMap_comp f (hx a b g).symm).symm (e b) (F.map (Ψ.map g)).hom (e a)) :
    E.weilClass (F.along Ψ h) = E.weilClass (ofPoints hx' hL) := by
  subst h
  obtain rfl := eq_of_heq hxx'
  exact (E.weilClass_congr (M := ofPoints hx' hL) (N := F.pullback Ψ)
    (fun w => @asIso _ _ _ _ (e w) (he w)) fun g => (he' g).isPullbackSquare_hom).symm

end AlgebraicGeometry

/-- The first component of a map to a product. -/
private theorem prodLift_comp_fst {k : Type u} [CommRing k] {V W Z : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) (G : V.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    (ClassicalPrestack.prodLift F G).comp (ClassicalPrestack.fiberProductFst _ _) = F :=
  rfl

/-- The second component of a map to a product. -/
private theorem prodLift_comp_snd {k : Type u} [CommRing k] {V W Z : ClassicalPrestack k}
    (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) (G : V.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    (ClassicalPrestack.prodLift F G).comp (ClassicalPrestack.fiberProductSnd _ _) = G :=
  rfl

namespace ClassicalLanglands

open AlgebraicGeometry AlgebraicGeometry.DetCohomology LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : ClassicalPrestack k}

section Points

variable (G : V.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)

/-- The points of `X` given by a map to it. -/
def pointOf : StackLine.spectra V ⟶ (Functor.const _).obj X :=
  eqToHom (StackLine.comp_spectra G).symm ≫ Functor.whiskerLeft _ (schemePrestackPoint X)

/-- They are the values of the map. -/
theorem heq_pointOf : HEq (fun v : V.objᵒᵖ => (G.obj v.unop).2) (pointOf G).app := by
  have key {ρ : V.objᵒᵖ ⥤ Over (Spec (CommRingCat.of k))}
      (h : G.toFunctor.op ⋙ StackLine.spectra (schemePrestack X) = ρ) :
      HEq (fun v : V.objᵒᵖ => (G.obj v.unop).2)
        (eqToHom h.symm ≫ Functor.whiskerLeft G.toFunctor.op (schemePrestackPoint X)).app := by
    subst h
    rw [eqToHom_refl, Category.id_comp]
    rfl
  exact key (StackLine.comp_spectra G)

/-- The fibres of the universal line bundle, as the line of a line bundle. -/
theorem fibreLine_eq_ofBundle {h : ((StackSection.ofPoints (pointOf
    (ClassicalPrestack.fiberProductSnd (picardPrestack X).toFinal
      (schemePrestack X).toFinal))).fibre (bundleFamily X (ClassicalPrestack.fiberProductFst
        (picardPrestack X).toFinal (schemePrestack X).toFinal))).IsLineBundle} :
    fibreLine X = StackLine.ofBundle h :=
  (rfl)

end Points

variable [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom]

/-- The Weil pairing with the family of a map given by a line bundle on `X × X`. -/
theorem weilClass_toPicardPrestack (G : V.toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory)
    (E : BundleFamily X.hom (StackLine.spectra V)) (c : (picardStack X).obj ⟨op X⟩)
    (hc : Scheme.Modules.IsVectorBundle (X := Total X.hom X) c.of.obj) :
    E.weilClass (bundleFamily X (G.comp (toPicardPrestack c))) = E.weilClass
      (.ofPoints (x := (pointOf G).app)
        (fun _ _ g => ((pointOf G).naturality g).trans (Category.comp_id _)) hc) :=
  E.weilClass_along (picardFamily X) (StackLine.comp_spectra (G.comp (toPicardPrestack c)))
    (x := fun v => (G.obj v.unop).2) (fun _ _ g => (G.map g.unop).2) _ (heq_pointOf G) hc
    (fun v => (totalCongr (X := X) (G.obj v.unop).2).hom.app c.of.obj ≫ 𝟙 _)
    (fun v => IsIso.comp_isIso'
      ((totalCongr (X := X) (G.obj v.unop).2).app c.of.obj).isIso_hom (IsIso.id _))
    fun g => isPullbackComp_toPicardPrestack c (G.map g.unop)

/-- The inverse image of the Weil line along a map with given components. -/
theorem nonempty_pullback_weilLine_iso_of_eq
    (H : V.toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory)
    {F G : V.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (h₁ : H.comp (picardSquareFst X) = F) (h₂ : H.comp (picardSquareSnd X) = G) :
    Nonempty (((weilLine X).pullback H).Iso (.ofBundle (BundleFamily.isLineBundle_weilPairing
      (bundleFamily X F) (bundleFamily X G)))) := by
  subst h₁ h₂
  exact nonempty_pullback_weilLine_iso X H

/-- The inverse image of the Weil line along the map with two given components. -/
theorem nonempty_pullback_weilLine_prodLift_iso
    (F G : V.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    Nonempty (((weilLine X).pullback (ClassicalPrestack.prodLift F G)).Iso (.ofBundle
      (BundleFamily.isLineBundle_weilPairing (bundleFamily X F) (bundleFamily X G)))) :=
  nonempty_pullback_weilLine_iso_of_eq _ (prodLift_comp_fst F G) (prodLift_comp_snd F G)

/-- **The Weil line and the diagonal**: for a map `a` from the curve to its Picard stack that the
line bundle of the diagonal classifies, the inverse image of the Weil line along `1 × a` is the line
with fibre `x^*E` at `(E, x)`. -/
theorem nonempty_weilLine_diagonal_iso
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : IsDiagonalMap a) :
    Nonempty (((weilLine X).pullback (ClassicalPrestack.prodLift
      (ClassicalPrestack.fiberProductFst (picardPrestack X).toFinal (schemePrestack X).toFinal)
      ((ClassicalPrestack.fiberProductSnd (picardPrestack X).toFinal
        (schemePrestack X).toFinal).comp a))).Iso (fibreLine X)) := by
  obtain ⟨M, hM, ⟨e⟩, ⟨i⟩⟩ := ha
  let c : (picardStack X).obj ⟨op X⟩ := ⟨⟨M, hM⟩⟩
  let fst := ClassicalPrestack.fiberProductFst (picardPrestack X).toFinal (schemePrestack X).toFinal
  let snd := ClassicalPrestack.fiberProductSnd (picardPrestack X).toFinal (schemePrestack X).toFinal
  have t := (weilLine X).pullbackTransform (SatakeTheory.ModuleFibre.prodLiftMap (𝟙 fst)
    (BasedCategory.whiskerLeft snd i.hom))
  obtain ⟨t'⟩ := nonempty_pullback_weilLine_prodLift_iso fst (snd.comp (toPicardPrestack c))
  have hN := StackSection.isLineBundle_fibre (.ofPoints (pointOf snd)) (bundleFamily X fst)
    (isInvertible_picardFamily X fst)
  have h : (bundleFamily X fst).weilClass (bundleFamily X (snd.comp (toPicardPrestack c))) =
      hN.class :=
    (weilClass_toPicardPrestack snd (bundleFamily X fst) c hM.isVectorBundle).trans
      (BundleFamily.weilClass_diagonal (pointOf snd) (bundleFamily X fst)
        (isInvertible_picardFamily X fst) hN hM e)
  obtain ⟨j⟩ := (StackModule.IsLineBundle.class_eq_iff (BundleFamily.isLineBundle_weilPairing
    (bundleFamily X fst) (bundleFamily X (snd.comp (toPicardPrestack c)))) hN).1
      ((BundleFamily.class_weilPairing _ _).trans h)
  rw [fibreLine_eq_ofBundle (h := hN)]
  exact ⟨t.trans (t'.trans (StackLine.ofBundleIso _ hN j))⟩

end ClassicalLanglands

end
