import Canon.DerivedGeometry.CanonicalSheaf.SmoothScheme
import Canon.Lemmas.AlgebraicGeometry.SmoothAlgebra
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Smooth schemes of pure dimension by their charts

## Main results

* `DerivedGeometry.Prestack.isSmoothOfDimension_iff_charts`: a derived stack is a smooth scheme when
  its charts cover it and are ordinary smooth algebras.
* `DerivedGeometry.Prestack.isSmoothOfDimension_of_charts`: one cover by such charts is enough.
* `DerivedGeometry.Prestack.isSmoothOfDimension_spec_iff`: spectra.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {d : ℕ}

/-- **Smooth schemes by their charts**, which are ordinary smooth algebras. -/
theorem isSmoothOfDimension_iff_charts :
    IsSmoothOfDimension Y d ↔ IsDerivedStack Y.obj ∧ HasAffineOpenCover Y ∧ ∀ z : AffineChart Y,
      (∀ n : ℤ, n ≠ 0 → (DGModule.self z.algebra.1.obj).HomologyVanishes n) ∧
        SmoothOfRelativeDimension d (AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (algebraMap k z.algebra.1.zeroHomology))) := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h z => ?_, fun h y hy => ?_⟩
  · obtain ⟨h₁, h₂⟩ := h _ z.2
    exact ⟨z.isTruncated_zero_iff.1 h₁,
      smoothOfRelativeDimension_spec_of_algEquiv z.piZeroEquiv.symm h₂⟩
  · obtain ⟨z, e, he⟩ := exists_chart_of_isAffineOpenPoint hT hy
    have : Quasicategory Y.points := (isEquivalence_dgPoints_fst hT Y).2.1
    obtain ⟨I⟩ := he.nonempty_invStruct
    obtain ⟨i, j, hij, hji⟩ := exists_inverse_pointMaps (animatedAlgebras.piZero k) Y.proj I rfl rfl
    exact ⟨(animatedAlgebras.isTruncated_iff_of_isInvertibleEdge (e.map Y.proj) (he.map _)).2
      (z.isTruncated_zero_iff.2 (h z).1), smoothOfRelativeDimension_spec_of_algEquiv
        (z.piZeroEquiv.trans (AlgEquiv.ofAlgHom (pointMap _ Y.proj i).hom (pointMap _ Y.proj j).hom
          (congrArg CommAlgCat.Hom.hom hji) (congrArg CommAlgCat.Hom.hom hij))) (h z).2⟩

variable {ι : Type*} {c : ι → AffineChart Y}
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) →
    ∃ i, Nonempty (Edge (c i).1.1.1 x))

include hcov

/-- **Smoothness is read on a cover by charts**: charts of ordinary algebras, smooth of relative
dimension `d`, make the derived stack that they cover a smooth scheme of dimension `d`. -/
theorem isSmoothOfDimension_of_charts (hY : IsDerivedStack Y.obj)
    (h₀ : ∀ i (n : ℤ), n ≠ 0 → (DGModule.self (c i).algebra.1.obj).HomologyVanishes n)
    (hd : ∀ i, SmoothOfRelativeDimension d (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap k (c i).algebra.1.zeroHomology)))) :
    IsSmoothOfDimension Y d := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have hvan : ∀ (z : AffineChart Y) (n : ℤ),
      (∀ b, ((valueTuple Y (structureSheaf Y) z.1).obj b).toDGModule.HomologyVanishes n) ↔
        (DGModule.self z.algebra.1.obj).HomologyVanishes n := fun z n => by
    unfold valueTuple
    rw [tupleOf_structureSheaf]
    refine (forall_const (Fin 1)).trans ((SemifreeModule.homologyVanishes_unit_iff n).trans ?_)
    exact ⟨fun h x hx => h x hx.1 hx.2, fun h a ha hd => h ⟨ha, hd⟩⟩
  refine isSmoothOfDimension_iff_charts.2 ⟨hY, fun x hx => ?_, fun z => ⟨fun n hn => (hvan z n).1
    (homologyVanishes_of_charts hT hcov (exists_basicOpen hT) _ n
      (fun i => (hvan _ n).2 (h₀ i n hn)) z), smoothOfRelativeDimension_spec_of_away fun p => ?_⟩⟩
  · obtain ⟨i, hi⟩ := hcov x hx
    exact ⟨_, (c i).2, hi⟩
  · obtain ⟨x, e, hx, hunit⟩ := z.exists_field_point p.asIdeal
    obtain ⟨i, ⟨e'⟩⟩ := hcov x hx
    obtain ⟨b, a, v, w, hv, hw, φ, -, ha, -, -, -, hφ, -⟩ :=
      exists_common_basicOpen hT (exists_basicOpen hT) (c i) z hx e' e
    refine ⟨_, CommAlgCat.of k w.algebra.1.zeroHomology,
      CommDGAlgCat.zeroHomologyMap (Localisation.incl a ≫ eqToHom hw.symm), (hunit _).1 ha,
      isLocalization_incl_comp_eqToHom a hw.symm, smoothOfRelativeDimension_spec_of_algEquiv
        (AlgEquiv.ofBijective (CommDGAlgCat.zeroHomologyMap φ)
          (CommDGAlgCat.bijective_zeroHomologyMap_of_isHomologyBijective hφ))
        (smoothOfRelativeDimension_spec_of_isLocalization
          (CommDGAlgCat.zeroHomologyMap (Localisation.incl b ≫ eqToHom hv.symm)) _
          (isLocalization_incl_comp_eqToHom b hv.symm) (hd i))⟩

omit hcov

variable (Y) in
/-- Every point of a prestack is isomorphic to that of a dg point. -/
theorem exists_dgPoint_edges (x : Y.points _⦋0⦌) :
    ∃ w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, Nonempty (Edge w.1.1 x) ∧ Nonempty (Edge x w.1.1) := by
  have hE :=
    isEquivalence_dgPoints_fst (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y
  have : Quasicategory Y.points := hE.2.1
  have := InfinityCat.isEquivalence_hoFunctor_map hE
  obtain ⟨⟨⟨w⟩⟩, ⟨m⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (hoFunctor.map ((dgPoints Y).ι ≫ fst _ _)).toFunctor) (Truncated.HomotopyCategory.mk x)
  exact ⟨w, (InfinityCat.TwoCells.exists_homMk_eq (x := w.1.1) m.hom).nonempty,
    (InfinityCat.TwoCells.exists_homMk_eq (y := w.1.1) m.inv).nonempty⟩

/-- **Smooth affine schemes**: a derived stack with an initial chart is a smooth scheme when the
algebra of that chart is an ordinary smooth algebra. -/
theorem isSmoothOfDimension_iff_of_isStronglyInitial (hY : IsDerivedStack Y.obj)
    (c : AffineChart Y) (hc : InfinityCat.IsStronglyInitial c.1) :
    IsSmoothOfDimension Y d ↔
      (∀ n : ℤ, n ≠ 0 → (DGModule.self c.algebra.1.obj).HomologyVanishes n) ∧
        SmoothOfRelativeDimension d (AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (algebraMap k c.algebra.1.zeroHomology))) := by
  refine ⟨fun h => (isSmoothOfDimension_iff_charts.1 h).2.2 c, fun h =>
    isSmoothOfDimension_of_charts (c := fun _ : Unit => c) (fun x _ => ⟨(), ?_⟩) hY (fun _ => h.1)
      fun _ => h.2⟩
  have : Quasicategory Y.points :=
    (isEquivalence_dgPoints_fst (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) Y).2.1
  obtain ⟨w, ⟨e'⟩, -⟩ := exists_dgPoint_edges Y x
  obtain ⟨e⟩ := hc.nonempty_edge w
  exact (exists_comp_edge (animatedAlgebras.piZero k) Y.proj
    (e.map ((dgPoints Y).ι ≫ fst _ _)) e').nonempty

/-- The spectrum of a dg algebra is a smooth scheme of dimension `d` when the algebra has homology
in degree zero alone, smooth of relative dimension `d`. -/
theorem isSmoothOfDimension_spec_iff {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} :
    IsSmoothOfDimension (Spec ((toAnimated k).app _ (algebraVertex R))) d ↔
      (∀ n : ℤ, n ≠ 0 → (DGModule.self R.1.obj).HomologyVanishes n) ∧
        SmoothOfRelativeDimension d (AlgebraicGeometry.Spec.map
          (CommRingCat.ofHom (algebraMap k R.1.zeroHomology))) :=
  isSmoothOfDimension_iff_of_isStronglyInitial
    (SatakeTheory.AnimatedEquivalence.isDerivedStack_spec _)
    ⟨_, AffineOpenPoints.isAffineOpenPoint_identityPoint _⟩
    (SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint (algebraVertex R))

end DerivedGeometry.Prestack

end
