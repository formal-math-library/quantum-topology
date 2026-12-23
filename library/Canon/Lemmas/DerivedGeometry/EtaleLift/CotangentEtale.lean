import Canon.Lemmas.DerivedGeometry.EtaleLift.CellCriterion
import Canon.Lemmas.DerivedGeometry.EtaleLift.CellModel
import Canon.Lemmas.DerivedGeometry.EtaleLift.CotangentTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.ProjectiveTests
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth

/-!
# Étale and smooth maps from their cotangent complexes

A map of animated algebras that is of finite presentation on `π₀` is joined to the animated map of
a cell extension, whose derivation tests vanish in every degree when the cotangent complex is zero;
so the extension is flat and étale on `H₀`, and the map is étale.  When the cotangent complex is
finitely generated projective the tests of positive degree vanish and the map is smooth.

## Main results

* `DerivedGeometry.animatedAlgebras.piZeroMap_iff_of_homMk_eq`: properties of `π₀` are invariant.
* `DerivedGeometry.piZeroMap_algebraEdge_iff`: properties of `π₀` of a model are those of `H₀`.
* `DerivedGeometry.exists_cellModel_of_piZeroFinitePresentation`: the models.
* `DerivedGeometry.isEtale_of_isZero_cotangentComplex`,
  `DerivedGeometry.isSmooth_of_isFiniteProjective_cotangentComplex`: the criteria.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k]

/-- A property respecting isomorphisms is the same on the two sides of a square of isomorphisms. -/
private theorem iff_of_ringEquiv_square
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] {f : R →+* S} {g : R' →+* S'} (a : R ≃+* R') (b : S ≃+* S')
    (h : ∀ r, b (f r) = g (a r)) : P f ↔ P g := by
  refine ⟨fun hf => ?_, fun hg => ?_⟩
  · refine (congrArg P (RingHom.ext fun x => ?_)).mp (hP.1 _ b (hP.2 _ a.symm hf))
    exact (h _).trans (congrArg g (a.apply_symm_apply x))
  · refine (congrArg P (RingHom.ext fun x => ?_)).mp (hP.1 _ b.symm (hP.2 _ a hg))
    exact (congrArg b.symm (h x)).symm.trans (b.symm_apply_apply _)

/-- A property respecting isomorphisms is unchanged by composing with isomorphisms. -/
private theorem iff_comp_isIso {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {A B C D : CommAlgCat.{u} k} (a : A ⟶ B) (f : B ⟶ C) (b : C ⟶ D)
    [IsIso a] [IsIso b] :
    P f.hom.toRingHom ↔ P ((a ≫ f) ≫ b).hom.toRingHom :=
  iff_of_ringEquiv_square hP (CommAlgCat.algEquivOfIso (asIso a)).symm.toRingEquiv
    (CommAlgCat.algEquivOfIso (asIso b)).toRingEquiv fun r =>
      congrArg (fun t => b.hom (f.hom t))
        ((CommAlgCat.algEquivOfIso (asIso a)).apply_symm_apply r).symm

/-- A property of ring maps respecting isomorphisms holds on `π₀` of one of two maps conjugate by
invertible edges exactly when it holds on that of the other. -/
theorem animatedAlgebras.piZeroMap_iff_of_homMk_eq
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {x y x' y' : (animatedAlgebras k) _⦋0⦌} {e : Edge x y}
    {e' : Edge x' y'} {i : Edge x' x} {j : Edge y y'} (hi : InfinityCat.IsInvertibleEdge i)
    (hj : InfinityCat.IsInvertibleEdge j)
    (h : homMk (V := (truncation 2).obj (animatedAlgebras k)) e'.toTruncated =
      homMk (V := (truncation 2).obj (animatedAlgebras k)) i.toTruncated ≫
        homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated ≫
          homMk (V := (truncation 2).obj (animatedAlgebras k)) j.toTruncated) :
    P (animatedAlgebras.piZeroMap e.edge) ↔ P (animatedAlgebras.piZeroMap e'.edge) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (animatedAlgebras k)) i.toTruncated ≫
      homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i e g).2 hg.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff g j e').2 (by rw [h, hg, Category.assoc])
  have hs := nerve.homEquiv_comp (s.map (animatedAlgebras.piZero k))
  have ht := nerve.homEquiv_comp (t.map (animatedAlgebras.piZero k))
  have := (isInvertibleEdge_iff_isIso_homEquiv _).1 (hi.map (animatedAlgebras.piZero k))
  have := (isInvertibleEdge_iff_isIso_homEquiv _).1 (hj.map (animatedAlgebras.piZero k))
  rw [← animatedAlgebras.homEquiv_map_piZero_iff hP e,
    ← animatedAlgebras.homEquiv_map_piZero_iff hP e', ← ht, ← hs]
  exact iff_comp_isIso hP _ _ _

variable [Algebra ℚ k]

/-- Along a simplex, a property respecting isomorphisms holds on `π₀` exactly where it holds on
`H₀`. -/
private theorem piZeroChain_map_iff
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    P ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom.toRingHom ↔
      P (R := (simplexAlgebra σ i).1.homologyZero) (S := (simplexAlgebra σ j).1.homologyZero)
        (homologyZeroMap (simplexMap σ h)) := by
  symm
  exact iff_of_ringEquiv_square hP (R := (simplexAlgebra σ i).1.homologyZero)
    (S := (simplexAlgebra σ j).1.homologyZero) (piZeroEquiv σ i) (piZeroEquiv σ j)
    fun r => piZeroEquiv_map σ h r

omit [Algebra ℚ k] in
/-- The two readings of a property on `H₀` agree. -/
private theorem homologyZeroMap_iff
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {A B : CommDGAlgCat.{u} k} (φ : A ⟶ B) :
    P (R := A.homologyZero) (S := B.homologyZero) (homologyZeroMap φ) ↔
      P (R := A.zeroHomology) (S := B.zeroHomology) (mapZeroHomology φ).toRingHom := by
  obtain ⟨eA, heA⟩ := exists_zeroHomologyEquiv A
  obtain ⟨eB, heB⟩ := exists_zeroHomologyEquiv B
  refine (iff_of_ringEquiv_square hP eA eB fun r => ?_).symm
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) r
  exact (heB _).trans ((homologyZeroMap_zeroCycleClass φ c).symm.trans
    (congrArg (homologyZeroMap φ) (heA c).symm))

-- Unfolding `piZeroMap` at an edge into the map between its two vertices is slow.
set_option maxHeartbeats 1000000 in
/-- A property of ring maps respecting isomorphisms holds on `π₀` of the animated edge of a map of
semifree algebras exactly when it holds on `H₀` of the map. -/
theorem piZeroMap_algebraEdge_iff
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {R S : SemifreeObj k} (φ : R.1 ⟶ S.1) :
    P (animatedAlgebras.piZeroMap ((algebraEdge φ).map (toAnimated k)).edge) ↔
      P (R := R.1.zeroHomology) (S := S.1.zeroHomology) (mapZeroHomology φ).toRingHom := by
  have h := piZeroChain_map_iff hP ((algebraEdge φ).edge : (DGAlgebra k).obj (op ⦋1⦌))
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1)
  let H : (R.1 ⟶ S.1) → Prop := fun f =>
    P (R := R.1.homologyZero) (S := S.1.homologyZero) (homologyZeroMap f)
  have e : H (simplexMap ((algebraEdge φ).edge : (DGAlgebra k).obj (op ⦋1⦌))
      (Fin.zero_le (1 : Fin 2))) ↔ H φ := iff_of_eq (congrArg H (simplexMap_algebraEdge φ))
  have he : ((algebraEdge φ).map (toAnimated k)).edge =
      (toAnimated k).app _ (algebraEdge φ).edge := rfl
  have hm : ∀ d : (animatedAlgebras k) _⦋1⦌, P (animatedAlgebras.piZeroMap d) ↔
      P ((animatedAlgebras.piZeroChain d).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom := fun _ => Iff.rfl
  rw [he]
  exact (hm _).trans (h.trans (e.trans (homologyZeroMap_iff hP φ)))

/-- **Models of maps of finite presentation on `π₀`**: the cell extension is of finite
presentation on `H₀`, and the map is étale, or smooth, when the extension is flat and so on
`H₀`. -/
theorem exists_cellModel_of_piZeroFinitePresentation
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {f : (animatedAlgebraMaps k) _⦋0⦌}
    (hfp : animatedAlgebras.IsPiZeroFinitePresentation
      (SSet.yonedaEquiv (SSet.homOfVertex f))) :
    ∃ (R : SemifreeObj k) (E : CellExtension R.1) (_ : FreeGenerators E.total)
      (s : Edge f (mapModel (Y := E.semifreeTotal) E.incl)),
      (animatedAlgebraMaps k).IsInvertibleEdge s.edge ∧
        (mapZeroHomology E.incl).toRingHom.FinitePresentation ∧
        (IsFlatMap E.incl → (mapZeroHomology E.incl).toRingHom.Etale →
          animatedAlgebras.IsEtale (SSet.yonedaEquiv (SSet.homOfVertex f))) ∧
        (IsFlatMap E.incl → (mapZeroHomology E.incl).toRingHom.Smooth →
          animatedAlgebras.IsSmooth (SSet.yonedaEquiv (SSet.homOfVertex f))) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨R, E, s, hs⟩ := exists_edge_cellModel hT f
  have hiso := (SSet.isInvertibleEdge_iff_isIso_homMk s).1 hs
  let i : hoObj f ≅ hoObj (mapModel (Y := E.semifreeTotal) E.incl) := @asIso _ _ _ _ _ hiso
  obtain ⟨x, y, e, he⟩ : ∃ (x y : (animatedAlgebras k) _⦋0⦌) (e : Edge x y),
      SSet.yonedaEquiv (SSet.homOfVertex f) = e.edge := ⟨_, _, Edge.mk' _, rfl⟩
  obtain ⟨e', he'⟩ : ∃ e', e' = (algebraEdge (R := R) (S := E.semifreeTotal) E.incl).map
      (toAnimated k) := ⟨_, rfl⟩
  have hf : ihomEdge f = e.edge := (ihomEdge_eq_yonedaEquiv_homOfVertex f).trans he
  have hm : ihomEdge (mapModel (Y := E.semifreeTotal) E.incl) = e'.edge := by
    rw [he']
    exact ihomEdge_mapModel _
  obtain ⟨p, q, hp, hq, h⟩ := exists_invertible_square_of_iso i e e' hf hm
  obtain ⟨p', q', hp', hq', h'⟩ := exists_invertible_square_of_iso i.symm e' e hm hf
  rw [he] at hfp ⊢
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (E.isSemifree_total R.2)
  have kfp := piZeroMap_algebraEdge_iff RingHom.finitePresentation_respectsIso
    (R := R) (S := E.semifreeTotal) E.incl
  have ket := piZeroMap_algebraEdge_iff RingHom.Etale.respectsIso
    (R := R) (S := E.semifreeTotal) E.incl
  have ksm := piZeroMap_algebraEdge_iff RingHom.Smooth.respectsIso
    (R := R) (S := E.semifreeTotal) E.incl
  have kflat := isFlat_toAnimated_iff
    ((algebraEdge (R := R) (S := E.semifreeTotal) E.incl).edge : (DGAlgebra k).obj (op ⦋1⦌))
  rw [← he'] at kfp ket ksm
  have hmap := simplexMap_algebraEdge (R := R) (S := E.semifreeTotal) E.incl
  have hflat : IsFlatMap E.incl → animatedAlgebras.IsFlat e'.edge := fun hF => by
    rw [he']
    exact kflat.2 (hmap.symm ▸ hF)
  exact ⟨R, E, GA, s, hs, kfp.1 ((animatedAlgebras.piZeroMap_iff_of_homMk_eq
    RingHom.finitePresentation_respectsIso hp hq h).1 hfp),
    fun hF hE => animatedAlgebras.IsEtale.of_homMk_eq hp' hq' h' ⟨hflat hF, ket.2 hE⟩,
    fun hF hS => animatedAlgebras.IsSmooth.of_homMk_eq hp' hq' h' ⟨hflat hF, ksm.2 hS⟩⟩

/-- **A map of finite presentation on `π₀` with a zero cotangent complex is étale.** -/
theorem isEtale_of_isZero_cotangentComplex (hT : InfinityCat.IsEquivalence (toAnimated k))
    {f : (animatedAlgebraMaps k) _⦋0⦌}
    (hfp : animatedAlgebras.IsPiZeroFinitePresentation (SSet.yonedaEquiv (SSet.homOfVertex f)))
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d)
    (hz : animatedModules.IsZero (derivationsOf.pair d)) :
    animatedAlgebras.IsEtale (SSet.yonedaEquiv (SSet.homOfVertex f)) := by
  obtain ⟨R, E, GA, s, hs, hfp', hE, -⟩ := exists_cellModel_of_piZeroFinitePresentation hT hfp
  obtain ⟨hflat, het⟩ := (E.isFlatMap_and_etale_iff_nullTests GA R.2 hfp').2 fun j =>
    nullTests_of_isZero_cotangentComplex E (fun _ => GA.classZero_of_ne) GA.classZero_d hT hd hz
      s hs (Int.natCast_nonneg j)
  exact hE hflat het

/-- **A map of finite presentation on `π₀` with a finitely generated projective cotangent complex
is smooth.** -/
theorem isSmooth_of_isFiniteProjective_cotangentComplex
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {f : (animatedAlgebraMaps k) _⦋0⦌}
    (hfp : animatedAlgebras.IsPiZeroFinitePresentation (SSet.yonedaEquiv (SSet.homOfVertex f)))
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d)
    (hp : animatedModules.IsFiniteProjective (derivationsOf.pair d)) :
    animatedAlgebras.IsSmooth (SSet.yonedaEquiv (SSet.homOfVertex f)) := by
  obtain ⟨R, E, GA, s, hs, hfp', -, hS⟩ := exists_cellModel_of_piZeroFinitePresentation hT hfp
  obtain ⟨hflat, hsm⟩ := (E.isFlatMap_and_smooth_iff_nullTests GA R.2 hfp').2 fun j hj =>
    nullTests_of_isFiniteProjective_cotangentComplex E (fun _ => GA.classZero_of_ne)
      GA.classZero_d hT hd hp s hs (by exact_mod_cast hj)
  exact hS hflat hsm

end DerivedGeometry

end
