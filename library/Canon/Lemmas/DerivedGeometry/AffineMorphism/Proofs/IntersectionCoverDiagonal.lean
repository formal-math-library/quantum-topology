import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.AffineIntersectionCover
import Canon.DerivedGeometry.MappingPrestack.Proofs.AnimatedDescent
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.GluedAlgebras.Animated
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers

/-!
# Affines meeting in affines give an affine diagonal

A derived stack with a finite cover by affine Zariski opens whose pairwise intersections are
affine has affine diagonal: on the ring of a pair of points the loci of pairs in the products of
two members of the cover are open and cover the spectrum, so finitely many basic opens inside
them have elements generating the unit ideal.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.1.

## Main results

* `DerivedGeometry.hasAffineDiagonal_of_hasAffineIntersectionCover`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

section General

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} [SSet.Quasicategory B]
  {π : B ⟶ nerve (CommAlgCat.{u} k)} {q : Y ⟶ B}
  (hπ : HasLocalisations π) (hq : SSet.leftFibrations q) (hd : HasBasicDescent π q)
  (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s)) (hglue : HasGluedAlgebras π)
  (hpush : InfinityCat.HasColimitsOfShape
    (Limits.pushout InfinityCat.intervalZero.{u + 1} InfinityCat.intervalZero.{u + 1}) B)
  (hinit : ∃ o : B _⦋0⦌, IsStronglyInitial o)
  (hfield : ∀ (s : B _⦋0⦌) (p : PrimeSpectrum (pointRing π (𝟙 B) s)), ∃ (t : B _⦋0⦌)
    (e : SSet.Edge s t), IsField (pointRing π (𝟙 B) t) ∧ seenPrimes π e ⊆ {p})

omit [SSet.Quasicategory B] in
include hfield in
/-- Every prime of the ring of a point of a left fibration is seen by an edge to a field. -/
theorem exists_edge_field_point {X : SSet.{u + 1}} {p : X ⟶ B} (hp : SSet.leftFibrations p)
    (x : X _⦋0⦌) (𝔭 : PrimeSpectrum (pointRing π p x)) :
    ∃ (y : X _⦋0⦌) (e : SSet.Edge x y), IsField (pointRing π p y) ∧
      Set.range (PrimeSpectrum.comap (pointMap π p e).hom.toRingHom) ⊆ {𝔭} := by
  obtain ⟨t, g, ht, hg⟩ := hfield (p.app _ x) 𝔭
  obtain ⟨g', hg₁, hg₂⟩ := SSet.leftFibrations.exists_lift_edge hp x g.edge g.src_eq
  let gX : SSet.Edge x (X.δ 0 g') := SSet.Edge.mk g' hg₁ rfl
  obtain rfl : p.app _ (X.δ 0 g') = t :=
    (SSet.δ_naturality_apply p 0 g').trans ((congrArg (B.δ 0) hg₂).trans g.tgt_eq)
  obtain rfl : gX.map p = g := SSet.Edge.ext hg₂
  exact ⟨_, gX, ht, hg⟩

include hπ hq hd hrep hglue hpush hinit hfield in
/-- **A cover by affines meeting in affines gives an affine diagonal**, where algebras glue and
maps descend along basic covers. -/
theorem hasAffineDiagonal_of_affineIntersectionCover (hcover : HasAffineIntersectionCover π q) :
    HasAffineDiagonal q := by
  obtain ⟨m, P, hP, hinter, hcov⟩ := hcover
  refine hasAffineDiagonal_of_pairs_loci hπ hq hd hrep hglue hpush hinit fun z ↦ ?_
  rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
  · -- without field points all rings are zero
    have hall : ∀ y, Subsingleton (pointRing π q y) := fun y ↦ by
      by_contra h
      rw [not_subsingleton_iff_nontrivial] at h
      obtain ⟨y', -, hy', -⟩ := exists_edge_field_point hfield hq y (Classical.arbitrary _)
      exact hm.elim (hcov y' hy').choose
    obtain ⟨y, hy⟩ := exists_isStronglyInitial_of_subsingleton hπ hq hd hinit hall
    refine ⟨0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ ⟨Set.univ, Set.univ, 1, fun _ _ _ _ ↦ trivial,
      fun _ _ _ _ ↦ trivial, ⟨_, isStronglyInitial_univ hy⟩, ⟨_, isStronglyInitial_univ hy⟩, ?_,
      fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ h ↦ h⟩, fun y e ↦ ?_⟩
    · rw [Set.inter_self]
      exact ⟨_, isStronglyInitial_univ hy⟩
    · simp
  let d : pullback q q ⟶ B := pullback.snd q q ≫ q
  have hdl : SSet.leftFibrations d := MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) q q hq) hq
  let R : CommAlgCat.{u} k := pointRing π d z
  -- the pairs in two members are open and cover
  have hfst : ∀ i, IsZariskiOpen π d ((pullback.fst q q).app _ ⁻¹' P i) := fun i ↦ by
    have h := (hP i).1.preimage π (pullback.fst q q)
    rwa [pullback.condition] at h
  choose U hU using fun i ↦ hfst i z
  choose V hV using fun j ↦ (hP j).1.preimage π (pullback.snd q q) z
  have hbasic : ∀ 𝔭 : PrimeSpectrum R, ∃ (ij : Fin m × Fin m) (r : R),
      𝔭 ∈ PrimeSpectrum.basicOpen r ∧ PrimeSpectrum.basicOpen r ≤ U ij.1 ⊓ V ij.2 := fun 𝔭 ↦ by
    obtain ⟨z', e, hz', he⟩ := exists_edge_field_point hfield hdl z 𝔭
    have hz₁ : IsField (pointRing π q ((pullback.fst q q).app _ z')) := by
      have h : pointRing π d z' = pointRing π q ((pullback.fst q q).app _ z') :=
        congrArg (fun f : pullback q q ⟶ B ↦ pointRing π f z') pullback.condition.symm
      exact h ▸ hz'
    obtain ⟨i, hi⟩ := hcov _ hz₁
    obtain ⟨j, hj⟩ := hcov ((pullback.snd q q).app _ z') hz'
    let := hz'.toField
    let r₀ : PrimeSpectrum (pointRing π d z') := ⟨⊥, Ideal.isPrime_bot⟩
    have hr₀ : PrimeSpectrum.comap (pointMap π d e).hom.toRingHom r₀ = 𝔭 := he ⟨r₀, rfl⟩
    have hmem : 𝔭 ∈ U i ⊓ V j :=
      ⟨hr₀ ▸ (hU i z' e).1 hi ⟨r₀, rfl⟩, hr₀ ▸ (hV j z' e).1 hj ⟨r₀, rfl⟩⟩
    obtain ⟨_, ⟨r, rfl⟩, h₁, h₂⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      hmem (U i ⊓ V j).isOpen
    exact ⟨(i, j), r, h₁, h₂⟩
  choose ij r hr hle using hbasic
  have htop : Ideal.span (Set.range r) = ⊤ := PrimeSpectrum.iSup_basicOpen_eq_top_iff.1
    (eq_top_iff.2 fun 𝔭 _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨𝔭, hr 𝔭⟩)
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((Ideal.eq_top_iff_one _).1 htop)
  let g : Fin a.support.card → PrimeSpectrum R := fun l ↦ (a.support.equivFin.symm l).1
  let idx : Fin (a.support.card + 1) → Fin m × Fin m := Fin.cases (i₀, i₀) fun l ↦ ij (g l)
  let f : Fin (a.support.card + 1) → R := Fin.cases 0 fun l ↦ r (g l)
  have hf : ∀ l, PrimeSpectrum.basicOpen (f l) ≤ U (idx l).1 ⊓ V (idx l).2 :=
    Fin.cases (by simp [f]) fun l ↦ hle (g l)
  refine ⟨a.support.card, f, Fin.cases 0 fun l ↦ a (g l), fun l ↦ ⟨P (idx l).1, P (idx l).2, f l,
    fun x y e h ↦ (hP _).1.mem_of_edge e h, fun x y e h ↦ (hP _).1.mem_of_edge e h, (hP _).2,
    (hP _).2, hinter _ _, fun z' e hu ↦ ?_, fun _ _ h ↦ h⟩, fun y e ↦ ?_⟩
  · have h := ((range_comap_subset_basicOpen_iff (pointMap π d e).hom.toRingHom (f l)).2 hu).trans
      (hf l)
    exact ⟨(hU _ z' e).2 (h.trans fun _ hx ↦ hx.1), (hV _ z' e).2 (h.trans fun _ hx ↦ hx.2)⟩
  · rw [Fin.sum_univ_succ]
    simp only [f, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, g]
    rw [a.support.equivFin.symm.sum_comp (fun x ↦ a x.1 * r x.1),
      Finset.sum_coe_sort a.support (fun x ↦ a x * r x),
      show ∑ x ∈ a.support, a x * r x = 1 from ha]
    exact map_one _

end General

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}

/-- **A derived stack with a finite cover by affines meeting in affines has affine diagonal.** -/
theorem hasAffineDiagonal_of_hasAffineIntersectionCover (hZ : IsDerivedStack Z.obj)
    (hcover : HasAffineIntersectionCover (animatedAlgebras.piZero k) Z.proj) :
    HasAffineDiagonal Z.proj :=
  have := animatedAlgebras.quasicategory k
  hasAffineDiagonal_of_affineIntersectionCover
    (hasLocalisations_piZero (isEquivalence_toAnimated k)) Z.2
    (restricts_unitArrows_of_isDerivedStack (isEquivalence_toAnimated k) hZ)
    (fun t ↦ restricts_unitArrows_slice (isEquivalence_toAnimated k) t)
    (hasGluedAlgebras_piZero (isEquivalence_toAnimated k)) (animatedAlgebras.hasPushouts k)
    (animatedAlgebras.exists_isStronglyInitial k) exists_edge_field hcover

end DerivedGeometry

end
