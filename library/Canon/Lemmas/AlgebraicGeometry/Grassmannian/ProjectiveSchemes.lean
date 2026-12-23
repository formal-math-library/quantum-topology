/-
Projective schemes are the closed subschemes of products of two Grassmannians.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SmoothProjective
import Canon.Lemmas.SharedLemmasB.ProjectiveSchemes
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.Product
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.SectionCharts

/-!
# Projective schemes in products of two Grassmannians

The product of two Grassmannians is projective, by the Plücker and Segre embeddings, and every
projective space is closed in such a product.  So the projective schemes over `ℂ` are the closed
subschemes of these products, and the smooth projective varieties are the smooth projective schemes.

## Main results

* `AlgebraicGeometry.nonempty_projectiveChartData_iff`: a proper scheme is projective exactly when
  it has charts like those of projective space.
* `Module.Grassmannian.isProjectiveOverComplex_iff_exists_pairScheme`: projective schemes are closed
  in products of two Grassmannians.
* `Module.Grassmannian.SmoothProjectiveVariety.exists_iso_iff_isProjectiveOverComplex`: smooth
  projective varieties are smooth projective schemes.
-/

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace AlgebraicGeometry

/-- A proper scheme is projective exactly when it has projective chart data. -/
theorem nonempty_projectiveChartData_iff {A : Type*} [CommRing A] {Y : Scheme}
    {t : Y ⟶ Spec (.of A)} [IsProper t] :
    Nonempty (ProjectiveChartData t) ↔ ∃ (n : ℕ) (f : Y ⟶ projectiveSpaceRing n A),
      IsClosedImmersion f ∧ f ≫ projectiveSpaceToBase n A = t := by
  constructor
  · rintro ⟨D⟩
    let e : Option (D.index ⊕ Empty) ≃ Fin (Nat.card (D.index ⊕ Empty) + 1) :=
      Finite.equivFinOfCardEq Finite.card_option
    let C := D.addSections e (fun _ => Empty.elim) fun _ _ a => a.elim
    have hC (j k : D.index) : C.ratio j (e (some (.inl k))) = D.ratio j k := by
      simp [C, ProjectiveChartData.addSections]
    refine ⟨_, C.toProjectiveSpace, C.isClosedImmersion D.isAffineOpen_chart fun i => ?_,
      C.toProjectiveSpace_toBase⟩
    exact top_le_iff.1 <| (D.closure_eq_top i).ge.trans <| Subring.closure_mono <|
      Set.union_subset_union_right _ <| Set.range_subset_iff.2 fun k => ⟨_, hC i k⟩
  · rintro ⟨n, f, hf, rfl⟩
    exact ⟨(projectiveSpaceChartData n A).ofIsClosedImmersion f⟩

end AlgebraicGeometry

namespace Module.Grassmannian

/-- A projective space is a closed subscheme of a Grassmannian. -/
theorem exists_isClosedImmersion_grassmannianScheme (m : ℕ) :
    ∃ f : projectiveSpaceRing m ℂ ⟶ (grassmannianScheme ℂ (Fin (m + 1)) 1).left,
      IsClosedImmersion f ∧
        f ≫ (grassmannianScheme ℂ (Fin (m + 1)) 1).hom = projectiveSpaceToBase m ℂ := by
  let M : Matrix (Fin 1) (Fin (m + 1)) (MvPolynomial (Fin (m + 1)) ℂ) := .of fun _ => X
  let φ := _root_.Grassmannian.eval (k := ℂ) M
  let π := (_root_.Grassmannian.pluckerMap ℂ (Fin (m + 1)) 1).rangeRestrict
  have hφ : φ.comp π = aeval fun J => X (J 0) := algHom_ext fun J => by
    rw [aeval_X]
    exact (_root_.Grassmannian.eval_coordinate M J).trans (by simp [M])
  let ψ : GradedRingHom (_root_.Grassmannian.grading ℂ (Fin (m + 1)) 1)
      (homogeneousSubmodule (Fin (m + 1)) ℂ) :=
    { φ.toRingHom with
      map_mem := fun {d s} hs => by
        obtain ⟨p, hp, rfl⟩ := _root_.Grassmannian.mem_grading.1 hs
        show (φ.comp π p).IsHomogeneous d
        rw [hφ, ← one_mul d]
        exact hp.aeval _ fun J => isHomogeneous_X _ _ }
  have hψ : Function.Surjective ψ := fun p => by
    refine ⟨π (rename (fun i _ => i) p), (DFunLike.congr_fun hφ _).trans ?_⟩
    rw [aeval_rename]
    exact aeval_X_left_apply p
  refine ⟨Proj.map ψ (Proj.irrelevant_le_map_of_surjective ψ hψ),
    Proj.isClosedImmersion_map_of_surjective ψ hψ, ?_⟩
  show _ ≫ _root_.Grassmannian.toBase ℂ (Fin (m + 1)) 1 = _
  rw [projectiveSpaceToBase, _root_.Grassmannian.toBase, ← Category.assoc,
    Proj.map_toSpecZero ψ (Proj.irrelevant_le_map_of_surjective ψ hψ), Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  ext c : 1
  exact Subtype.ext (φ.commutes c)

/-- A projective space is a closed subscheme of a product of two Grassmannians. -/
theorem exists_isClosedImmersion_pairScheme (m : ℕ) :
    ∃ f : projectiveSpaceRing m ℂ ⟶ (pairScheme (m + 1) 1 0).left,
      IsClosedImmersion f ∧ f ≫ (pairScheme (m + 1) 1 0).hom = projectiveSpaceToBase m ℂ := by
  obtain ⟨f, hf, hf'⟩ := exists_isClosedImmersion_grassmannianScheme m
  obtain ⟨W, -⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
    (pluckerCoord_normalRows (I := (Fin.elim0 : Fin 0 → Fin (m + 1))) (fun i => i.elim0) 0)
  let G (c : ℕ) := grassmannianScheme ℂ (Fin (m + 1)) c
  have (c : ℕ) : IsProper (G c).hom := _root_.Grassmannian.isProper_toBase ℂ (Fin (m + 1)) c
  let q := pullback.fst (G 1).hom (G 0).hom
  let g : projectiveSpaceRing m ℂ ⟶ pullback (G 1).hom (G 0).hom :=
    pullback.lift f (projectiveSpaceToBase m ℂ ≫ schemePoint W) (by
      rw [hf', Category.assoc, schemePoint_comp_hom, Category.comp_id])
  have hg : g ≫ q = f := pullback.lift_fst _ _ _
  have : IsProper q := inferInstance
  have : IsClosedImmersion (g ≫ q) := hg ▸ hf
  exact ⟨g, .of_comp g q,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (G 1).hom) hg).trans hf')⟩

/-- **Projective schemes** over `ℂ` are the closed subschemes of products of two Grassmannians. -/
theorem isProjectiveOverComplex_iff_exists_pairScheme {Y : Over (Spec (.of ℂ))} :
    IsProjectiveOverComplex Y.hom ↔
      ∃ (n a b : ℕ) (i : Y ⟶ pairScheme n a b), IsClosedImmersion i.left := by
  rw [SharedLemmasB.ProjectiveSchemes.isProjectiveOverComplex_iff]
  constructor
  · rintro ⟨m, i, hi, h⟩
    obtain ⟨j, hj, hj'⟩ := exists_isClosedImmersion_pairScheme m
    refine ⟨m + 1, 1, 0, Over.homMk (i ≫ j) (by rw [Category.assoc, hj', h]), ?_⟩
    exact inferInstanceAs (IsClosedImmersion (i ≫ j))
  · rintro ⟨n, a, b, i, hi⟩
    let G (c : ℕ) := _root_.Grassmannian.toBase ℂ (Fin n) c
    have (c : ℕ) : IsProper (G c) := _root_.Grassmannian.isProper_toBase ℂ (Fin n) c
    have hG (c : ℕ) : Nonempty (ProjectiveChartData (G c)) := nonempty_projectiveChartData_iff.2
      (_root_.Grassmannian.exists_isClosedImmersion_projectiveSpace ℂ (Fin n) c)
    obtain ⟨D⟩ := hG a
    obtain ⟨E⟩ := hG b
    let j : Y.left ⟶ pullback (G a) (G b) := i.left
    have : IsClosedImmersion j := hi
    have hj : j ≫ pullback.fst (G a) (G b) ≫ G a = Y.hom := Over.w i
    rw [← hj]
    exact nonempty_projectiveChartData_iff.1 ⟨(D.prod E).ofIsClosedImmersion j⟩

/-- **Smooth projective varieties are the smooth projective schemes**: a scheme over `ℂ` is smooth
and projective if and only if it is isomorphic to the reduced scheme whose complex points are the
points of some `SmoothProjectiveVariety`. -/
theorem SmoothProjectiveVariety.exists_iso_iff_isProjectiveOverComplex {Y : Over (Spec (.of ℂ))} :
    (∃ V : SmoothProjectiveVariety, Nonempty (Y ≅ reducedSubscheme V.points)) ↔
      Smooth Y.hom ∧ IsProjectiveOverComplex Y.hom := by
  rw [exists_iso_iff, isProjectiveOverComplex_iff_exists_pairScheme]

end Module.Grassmannian

end
