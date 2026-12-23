import Canon.LanglandsStatement.RankOne.Poincare.Witnesses.TorsorMaps

/-!
# Maps of a scheme to a classifying stack are line bundles

For a separated scheme the homotopy classes of maps from its points to the classifying stack of the
multiplicative group are the isomorphism classes of line bundles on it, naturally in the scheme.

## Main results

* `torsorMap_eq_iff`: torsors give homotopic maps if and only if their lines are isomorphic.
* `exists_lineClasses`: the maps are the classes of line bundles.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry
  AlgebraicGeometry DerivedGeometry.ClassicalPrestack

open AlgebraicGeometry.SchemeTorsor (MapOver)
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

noncomputable section

namespace LanglandsSpectral.RankOne.LineBundleMaps

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [Infinite k] [Algebra.Smooth k (LaurentPolynomial k)]
  {Z : Prestack k} (ψ : (torsors k (LaurentPolynomial k)).animatedPoints ⟶ Z.obj)
  (hfib : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map (torsors k (LaurentPolynomial k)).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm A))
      Z.obj.hom (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))

/-- The restriction of maps to `Z` from a scheme to a scheme over it. -/
abbrev restrictMaps (Z : Prestack k) {Y Y' : Over (Spec (CommRingCat.of k))} (h : Y' ⟶ Y) :
    π₀ (mapOver (nerveMap (pointAlgebras Y) ≫ animatedAlgebras.ofAlgebraFunctor k) Z.obj.hom) →
      π₀ (mapOver (nerveMap (pointAlgebras Y') ≫ animatedAlgebras.ofAlgebraFunctor k) Z.obj.hom) :=
  mapπ₀ (mapOver.precomp (nerveMap (CategoryOfElements.map
    ((Scheme.schemePoints (CommRingCat.of k)).map h))) (Category.assoc _ _ _).symm Z.obj.hom)

omit [Infinite k] [Algebra.Smooth k (LaurentPolynomial k)] in
/-- Restriction along the identity changes nothing. -/
theorem restrictMaps_id {Y : Over (Spec (CommRingCat.of k))} (x) :
    restrictMaps Z (𝟙 Y) x = x := by
  obtain ⟨v, rfl⟩ := π₀.mk_surjective x
  rw [restrictMaps, mapπ₀_mk]
  refine congrArg π₀.mk (Subtype.ext ?_)
  have h : nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map (𝟙 Y))) =
      𝟙 _ := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  change (nerveMap _ ▷ Δ[0]) ≫ v.1 = v.1
  rw [h, id_whiskerRight]
  exact Category.id_comp _

include hfib in
/-- **Torsors give the same map to the classifying stack if and only if their lines are
isomorphic.** -/
theorem torsorMap_eq_iff {Y : Over (Spec (CommRingCat.of k))}
    {P P' : SchemeTorsor (multiplicativeGroup k) Y} : torsorMap ψ P = torsorMap ψ P' ↔
      Scheme.LineClass.mk _ P.isInvertible_characterLine =
        Scheme.LineClass.mk _ P'.isInvertible_characterLine := by
  constructor
  · intro h
    obtain ⟨m⟩ := nonempty_mapOver_of_torsorMap_eq ψ hfib h
    have := SchemeTorsor.isIso_adjoint_bundleComparison m
    exact (Scheme.LineClass.pullback_id _).symm.trans
      (Scheme.LineClass.mk_eq_mk_iff.2 ⟨@asIso _ _ _ _ _ this⟩)
  · intro h
    obtain ⟨i⟩ := Scheme.LineClass.mk_eq_mk_iff.1
      ((Scheme.LineClass.pullback_id (Scheme.LineClass.mk _ P.isInvertible_characterLine)).trans h)
    let φ := (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y.left)).homEquiv _ _ i.hom
    have : IsIso (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y : Y ⟶ Y).left).homEquiv
        P.characterLine P'.characterLine).symm φ) := by
      change IsIso (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y.left)).homEquiv
        P.characterLine P'.characterLine).symm φ)
      rw [Equiv.symm_apply_apply]
      infer_instance
    obtain ⟨m, -⟩ := SchemeTorsor.existsUnique_mapOver_of_lineHom (f := 𝟙 Y) φ
    exact (restrictMaps_id _).symm.trans (torsorMap_eq_of_mapOver ψ m)

include hfib in
/-- **Maps of separated schemes to the classifying stack are line bundles**, naturally. -/
theorem exists_lineClasses : ∃ L : ∀ (Y : Over (Spec (CommRingCat.of k))) [IsSeparated Y.hom],
    π₀ (mapOver (nerveMap (pointAlgebras Y) ≫ animatedAlgebras.ofAlgebraFunctor k) Z.obj.hom) ≃
      Y.left.LineClass, ∀ (Y Y' : Over (Spec (CommRingCat.of k))) [IsSeparated Y.hom]
      [IsSeparated Y'.hom] (h : Y' ⟶ Y) x,
        L Y' (restrictMaps Z h x) = Scheme.LineClass.along h (L Y x) := by
  choose P hP using fun (Y : Over (Spec (CommRingCat.of k))) (_ : IsSeparated Y.hom) x =>
    exists_torsorMap_eq (Y := Y) ψ hfib x
  refine ⟨fun Y hY => Equiv.ofBijective
    (fun x => Scheme.LineClass.mk _ (P Y hY x).isInvertible_characterLine) ⟨fun x y h => ?_,
      fun a => ?_⟩, fun Y Y' hY hY' h x => ?_⟩
  · rw [← hP Y hY x, ← hP Y hY y]
    exact (torsorMap_eq_iff ψ hfib).2 h
  · obtain ⟨N, hN, rfl⟩ := Scheme.LineClass.mk_surjective a
    obtain ⟨Q, ⟨i⟩⟩ := SchemeTorsor.exists_characterLine_iso hN
    exact ⟨torsorMap ψ Q, ((torsorMap_eq_iff ψ hfib).1 (hP Y hY _)).trans
      (Scheme.LineClass.mk_eq_mk_iff.2 ⟨i⟩)⟩
  · refine ((torsorMap_eq_iff ψ hfib).1 ?_).trans
      (SchemeTorsor.mk_characterLine_pullback (P Y hY x) h)
    rw [hP Y' hY', ← torsorMap_eq_of_mapOver ψ (MapOver.ofPullback (P Y hY x) h), hP Y hY]

end LanglandsSpectral.RankOne.LineBundleMaps

end
