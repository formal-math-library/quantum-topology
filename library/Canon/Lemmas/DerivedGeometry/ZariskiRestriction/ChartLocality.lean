import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeConnective
import Canon.Lemmas.DerivedGeometry.FlatDescent.CopowerHomology
import Canon.Lemmas.DerivedGeometry.FlatDescent.LocalisationFlat
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Comparison
import Canon.Lemmas.DerivedGeometry.SheafValues
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.OfInjective
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality

/-!
# Conditions on the homology of sheaves are read on a cover by charts

Let charts of a prestack cover it.  Near each point with values in a field a chart agrees with a
member of the cover up to localisations and maps bijective on homology, all flat, so a sheaf whose
homology in one degree vanishes, or is finitely generated, at the members has that property at
every chart: coconnective and coherent are read on the cover.  Connective needs no flatness: a
sheaf connective at the members is connective at every dg point.

## Main results

* `DerivedGeometry.Prestack.homologyVanishes_of_charts`,
  `DerivedGeometry.Prestack.hasFiniteHomology_of_charts`: locality on charts;
* `DerivedGeometry.Prestack.mem_connectiveSheaves_of_charts`: connectivity.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat

noncomputable section

namespace LinearMap.IsSemilinearBaseChange

variable {R S M N : Type u} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {φ : R →+* S} {g : M →ₛₗ[φ] N}

/-- A base change of the zero module is zero. -/
theorem subsingleton (hg : g.IsSemilinearBaseChange) [Subsingleton M] : Subsingleton N :=
  subsingleton_of_forall_eq 0 fun x => hg.induction (p := fun y => y = 0) x rfl
    (fun _ _ hx hy => by rw [hx, hy, add_zero])
    fun s m => by rw [Subsingleton.elim m 0, map_zero, smul_zero]

/-- A base change of a finite module is finite. -/
theorem finite (hg : g.IsSemilinearBaseChange) [Module.Finite R M] : Module.Finite S N := by
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := M)
  classical
  refine ⟨⟨T.image g, top_le_iff.1 fun x _ => ?_⟩⟩
  refine hg.induction (p := fun y => y ∈ Submodule.span S (T.image g : Set N)) x (zero_mem _)
    (fun _ _ => add_mem) fun s m => Submodule.smul_mem _ s ?_
  refine Submodule.span_induction (p := fun m _ => g m ∈ Submodule.span S (T.image g : Set N))
    (fun t ht => Submodule.subset_span (Finset.mem_image_of_mem _ ht)) ?_
    (fun a b _ _ ha hb => ?_) (fun r a _ ha => ?_) (hT ▸ Submodule.mem_top : m ∈ Submodule.span R T)
  · exact (map_zero g).symm ▸ zero_mem _
  · exact (map_add g a b).symm ▸ add_mem ha hb
  · exact (g.map_smulₛₗ r a).symm ▸ Submodule.smul_mem _ (φ r) ha

end LinearMap.IsSemilinearBaseChange

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- Vanishing of homology in one degree passes along flat maps of dg points. -/
theorem homologyVanishes_of_flatEdge (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y')
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1} (hφ : IsFlatMap φ)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge) {n : ℤ}
    (h : ∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((valueTuple Y F y').obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨M, N, hM, hN, hg⟩ := exists_homology_baseChange F e hφ he
  rw [hM] at h
  rw [hN]
  obtain ⟨g, hg⟩ := hg n
  have := (DGModule.homologyVanishes_iff_subsingleton n).1 (h (0 : Fin 1))
  exact fun _ => (DGModule.homologyVanishes_iff_subsingleton n).2 hg.subsingleton

/-- Finite generation of homology in one degree passes along flat maps of dg points. -/
theorem hasFiniteHomology_of_flatEdge (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {y y' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y y')
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1} (hφ : IsFlatMap φ)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge) {n : ℤ}
    (h : ∀ a, ((valueTuple Y F y).obj a).toDGModule.HasFiniteHomology n) :
    ∀ a, ((valueTuple Y F y').obj a).toDGModule.HasFiniteHomology n := by
  obtain ⟨M, N, hM, hN, hg⟩ := exists_homology_baseChange F e hφ he
  rw [hM] at h
  rw [hN]
  obtain ⟨g, hg⟩ := hg n
  have := (DGModule.hasFiniteHomology_iff_finite n).1 (h (0 : Fin 1))
  exact fun _ => (DGModule.hasFiniteHomology_iff_finite n).2 hg.finite

/-- The map into a localisation, composed with an equality of algebras, is flat. -/
theorem isFlatMap_incl_comp_eqToHom {A B : CommDGAlgCat.{u} k} (a : A.zeroCycles)
    (h : Localisation.algebra a = B) : IsFlatMap (Localisation.incl a ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact Localisation.isFlatMap_incl a

/-- On `H₀`, the map into a localisation, composed with an equality of algebras, inverts the
element. -/
theorem isLocalization_incl_comp_eqToHom {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {B : CommDGAlgCat.{u} k} (a : R.1.zeroCycles) (h : Localisation.algebra a = B) :
    letI := (zeroHomologyMap (Localisation.incl a ≫ eqToHom h)).toRingHom.toAlgebra
    IsLocalization.Away (CommDGAlgCat.toZeroHomology R.1 a) B.zeroHomology := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact Localisation.isLocalization_zeroMap a G

variable (hT : InfinityCat.IsEquivalence (toAnimated k)) {ι : Type*} {c : ι → AffineChart Y}
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) →
    ∃ i, Nonempty (Edge (c i).1.1.1 x))

include hT hcov

/-- **A sheaf connective at the members of a cover by charts is connective.** -/
theorem mem_connectiveSheaves_of_charts (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ i a (n : ℤ), n < 0 →
      ((valueTuple Y F (c i).1).obj a).toDGModule.HomologyVanishes n) :
    F ∈ connectiveSheaves Y := by
  choose P hP hmem hyP hinit using fun i => (c i).exists_open hT
  intro z a n hn
  refine homologyVanishes_of_cover hP (fun x hx => (hcov x hx).imp fun i hi => (hmem i x).2 hi)
    F n (fun w hw => ?_) z a
  obtain ⟨i, hi⟩ := hw
  obtain ⟨e⟩ := (hinit i).nonempty_edge ⟨w, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hi⟩
  obtain ⟨R, S, φ, M, -, hM, hbc⟩ := exists_valueTuple_baseChange
    (e.map (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) _).ι) F
  refine (hbc (fun M => M.HomologyVanishes n) fun g h hgh hN => hN.of_maps g h hgh).2 ?_
  have hc := h i
  rw [show valueTuple Y F (c i).1 = oneTuple R M from hM] at hc
  exact SemifreeModule.homologyVanishes_baseChange_of_connective φ (IsSemifree.deg_eq_bot R.2)
    (IsSemifree.deg_eq_bot S.2) (fun m hm => hc (0 : Fin 1) m hm) hn

variable (hbasic : ∀ (y : AffineChart Y) (a : y.algebra.1.zeroCycles),
  ∃ (z : AffineChart Y) (h : z.algebra.1 = Localisation.algebra a),
    IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
    ∀ p, Nonempty (Edge z.1.1.1 p) ↔ ∃ e : Edge y.1.1.1 p,
      IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj e).hom
        (y.piZeroEquiv (CommDGAlgCat.toZeroHomology _ a))))

include hbasic

/-- Near every prime, a chart agrees with a member of the cover along flat maps: the homology of a
sheaf localised there is a flat base change of that at the member. -/
theorem exists_localisation_charts (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (y : AffineChart Y)
    (p : Ideal y.algebra.1.zeroHomology) [p.IsPrime] :
    ∃ (a : y.algebra.1.zeroHomology) (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (φ : y.algebra.1 ⟶ S.1) (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y.1 w),
      a ∉ p ∧ IsFlatMap φ ∧
      (letI := (zeroHomologyMap φ).toRingHom.toAlgebra;
        IsLocalization.Away a S.1.zeroHomology) ∧
      (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge ∧
      ∀ n : ℤ, ((∀ i b, ((valueTuple Y F (c i).1).obj b).toDGModule.HomologyVanishes n) →
          ∀ b, ((valueTuple Y F w).obj b).toDGModule.HomologyVanishes n) ∧
        ((∀ i b, ((valueTuple Y F (c i).1).obj b).toDGModule.HasFiniteHomology n) →
          ∀ b, ((valueTuple Y F w).obj b).toDGModule.HasFiniteHomology n) := by
  obtain ⟨x, e, hx, hunit⟩ := y.exists_field_point p
  obtain ⟨i, ⟨e'⟩⟩ := hcov x hx
  obtain ⟨b, a, z, w, hz, hw, φ, -, ha, ⟨ez, hez⟩, ⟨ew, hew⟩, ⟨eφ, heφ⟩, hφ, -⟩ :=
    exists_common_basicOpen hT hbasic (c i) y hx e' e
  refine ⟨CommDGAlgCat.toZeroHomology _ a, w.algebra, _, w.1, ew, (hunit _).1 ha,
    isFlatMap_incl_comp_eqToHom a hw.symm, isLocalization_incl_comp_eqToHom a hw.symm, hew,
    fun n => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact homologyVanishes_of_flatEdge F eφ (isFlatMap_of_isHomologyBijective hφ) heφ
      (homologyVanishes_of_flatEdge F ez (isFlatMap_incl_comp_eqToHom b hz.symm) hez (h i))
  · exact hasFiniteHomology_of_flatEdge F eφ (isFlatMap_of_isHomologyBijective hφ) heφ
      (hasFiniteHomology_of_flatEdge F ez (isFlatMap_incl_comp_eqToHom b hz.symm) hez (h i))

/-- Finitely many localisations of a chart agreeing with members of the cover generate the unit
ideal of `H₀`. -/
theorem exists_localisations_charts (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (y : AffineChart Y) :
    ∃ (M : SemifreeModule y.algebra.1.obj) (m : ℕ) (a : Fin m → y.algebra.1.zeroHomology)
      (S : Fin m → {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : ∀ j, y.algebra.1 ⟶ (S j).1)
      (N : ∀ j, SemifreeModule (S j).1.obj), valueTuple Y F y.1 = oneTuple y.algebra M ∧
        Ideal.span (Set.range a) = ⊤ ∧ ∀ j,
        (letI := (zeroHomologyMap (φ j)).toRingHom.toAlgebra;
          IsLocalization.Away (a j) (S j).1.zeroHomology) ∧
        ∀ n : ℤ, (∃ g : M.toDGModule.homology n →ₛₗ[(zeroHomologyMap (φ j)).toRingHom]
            (N j).toDGModule.homology n, g.IsSemilinearBaseChange) ∧
          ((∀ i b, ((valueTuple Y F (c i).1).obj b).toDGModule.HomologyVanishes n) →
            (N j).toDGModule.HomologyVanishes n) ∧
          ((∀ i b, ((valueTuple Y F (c i).1).obj b).toDGModule.HasFiniteHomology n) →
            (N j).toDGModule.HasFiniteHomology n) := by
  classical
  choose a S φ w e hap hφ hloc he hn using fun p : PrimeSpectrum y.algebra.1.zeroHomology =>
    exists_localisation_charts hT hcov hbasic F y p.asIdeal
  have hspan : Ideal.span (Set.range a) = ⊤ := by
    by_contra h
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ h
    exact hap ⟨p, hp.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨t, ht, h1⟩ := Submodule.mem_span_finite_of_mem_span
    ((Ideal.eq_top_iff_one _).1 hspan)
  choose q hq using fun b : t => ht b.2
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F (y := y.1) (R := y.algebra)
    (algebraVertex_algebraOf _).symm
  choose M' N hM' hN hg using fun p => exists_homology_baseChange F (e p) (hφ p) (he p)
  let f : Fin t.card → PrimeSpectrum y.algebra.1.zeroHomology := fun j => q (t.equivFin.symm j)
  refine ⟨M, t.card, a ∘ f, S ∘ f, fun j => φ (f j), fun j => N (f j), hM, ?_,
    fun j => ⟨hloc (f j), fun n => ⟨?_, fun h => ?_, fun h => ?_⟩⟩⟩
  · refine (Ideal.eq_top_iff_one _).2 (Ideal.span_mono (fun b hb => ?_) h1)
    exact ⟨t.equivFin ⟨b, hb⟩, by
      simp only [Function.comp_apply, f, Equiv.symm_apply_apply, hq]⟩
  · obtain rfl : M' (f j) = M :=
      congrFun (eq_of_heq (SemifreeTuple.mk.injEq .. |>.mp ((hM' (f j)).symm.trans hM)).2.2) 0
    exact hg (f j) n
  · have hv := (hn (f j) n).1 h
    rw [hN (f j)] at hv
    exact hv (0 : Fin 1)
  · have hv := (hn (f j) n).2 h
    rw [hN (f j)] at hv
    exact hv (0 : Fin 1)

/-- **Homology in one degree that vanishes at a cover by charts vanishes at every chart.** -/
theorem homologyVanishes_of_charts (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    (h : ∀ i b, ((valueTuple Y F (c i).1).obj b).toDGModule.HomologyVanishes n)
    (y : AffineChart Y) : ∀ b, ((valueTuple Y F y.1).obj b).toDGModule.HomologyVanishes n := by
  obtain ⟨M, m, a, S, φ, N, hM, ha, hj⟩ := exists_localisations_charts hT hcov hbasic F y
  rw [hM]
  refine fun _ => (DGModule.homologyVanishes_iff_subsingleton n).2 ?_
  choose g hg using fun j => ((hj j).2 n).1
  exact LinearMap.IsSemilinearBaseChange.subsingleton_of_localisation a ha hg (fun j => (hj j).1)
    fun j => (DGModule.homologyVanishes_iff_subsingleton n).1 (((hj j).2 n).2.1 h)

/-- **Homology in one degree that is finitely generated at a cover by charts is so at every
chart.** -/
theorem hasFiniteHomology_of_charts (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    (h : ∀ i b, ((valueTuple Y F (c i).1).obj b).toDGModule.HasFiniteHomology n)
    (y : AffineChart Y) : ∀ b, ((valueTuple Y F y.1).obj b).toDGModule.HasFiniteHomology n := by
  obtain ⟨M, m, a, S, φ, N, hM, ha, hj⟩ := exists_localisations_charts hT hcov hbasic F y
  rw [hM]
  refine fun _ => (DGModule.hasFiniteHomology_iff_finite n).2 ?_
  choose g hg using fun j => ((hj j).2 n).1
  exact LinearMap.IsSemilinearBaseChange.finite_of_localisation a ha hg (fun j => (hj j).1)
    fun j => (DGModule.hasFiniteHomology_iff_finite n).1 (((hj j).2 n).2.2 h)

end DerivedGeometry.Prestack

end
