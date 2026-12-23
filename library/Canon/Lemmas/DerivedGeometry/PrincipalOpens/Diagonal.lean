import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Charts

/-!
# Affine diagonals from affine loci

A prestack with descent along basic covers, a finite cover by affine opens and parts that are
corepresented on `π₀` and cut out near every prime by one function, covering the points with
values in fields, has affine diagonal.  For the nonvanishing loci of sections of powers of an
invertible sheaf this says that schemes with an ample bundle have affine diagonal.

See more: Stacks Project, Tag 01PS and its consequence that such schemes are quasi-separated with
affine intersections.

## Main results

* `DerivedGeometry.IsAffineLociCover.hasAffineDiagonal`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B} {ι : Type*} {Q : ι → Set (Y _⦋0⦌)} {z : ι → Y _⦋0⦌}
  {φ : ∀ i x, x ∈ Q i → (pointRing π q (z i) ⟶ pointRing π q x)}
  [SSet.Quasicategory B] (hπ : HasLocalisations π) (hq : SSet.leftFibrations q)
  (hfield : ∀ (y : Y _⦋0⦌) (p : PrimeSpectrum (pointRing π q y)),
    ∃ (y' : Y _⦋0⦌) (e : SSet.Edge y y'), IsField (pointRing π q y') ∧
      Set.range (PrimeSpectrum.comap (pointMap π q e).hom.toRingHom) ⊆ {p})
  (hcover : HasFiniteAffineOpenCover π q)

include hπ hq hfield hcover

/-- Near a prime, two maps to a prestack with loci lie in one affine part where a function is
invertible; where they agree, this is all of a neighbourhood. -/
theorem IsAffineLociCover.exists_pair_chart (hQ : IsAffineLociCover π q Q z φ) {L : SSet.{u + 1}}
    (s₁ s₂ : L ⟶ Y) {d : L ⟶ B} (h₁ : s₁ ≫ q = d) (h₂ : s₂ ≫ q = d) (l : L _⦋0⦌)
    (p : PrimeSpectrum (pointRing π d l)) :
    ∃ a : pointRing π d l, a ∉ p.asIdeal ∧
      ∃ (P : Set (Y _⦋0⦌)) (g : pointRing π d l), (∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) ∧
        (∃ v : (fullSubcomplex Y P : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v) ∧
        (∀ (x : L _⦋0⦌) (e : SSet.Edge l x), IsUnit ((pointMap π d e).hom g) →
          s₁.app _ x ∈ P ∧ s₂.app _ x ∈ P) ∧
        ∀ (x : L _⦋0⦌) (e : SSet.Edge l x), s₁.app _ x = s₂.app _ x →
          IsUnit ((pointMap π d e).hom a) → IsUnit ((pointMap π d e).hom g) := by
  have chart : ∀ (s : L ⟶ Y) (c : L ⟶ B), s ≫ q = c → ∀ p : PrimeSpectrum (pointRing π c l),
      ∃ (i : ι) (P : Set (Y _⦋0⦌)) (g : pointRing π q (z i)),
        (∀ x y, SSet.Edge x y → x ∈ P → y ∈ P) ∧
        (∃ v : (fullSubcomplex Y P : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v) ∧
        (∀ x, x ∈ P ↔ ∃ h : x ∈ Q i, IsUnit ((φ i x h).hom g)) ∧
        ∃ a : pointRing π c l, a ∉ p.asIdeal ∧ ∀ (x : L _⦋0⦌) (e : SSet.Edge l x),
          IsUnit ((pointMap π c e).hom a) → s.app _ x ∈ P := by
    rintro s _ rfl p
    obtain ⟨i, P, g, hPc, hPi, hP, a, ha, hmem⟩ :=
      hQ.exists_chart hπ hq hfield hcover (s.app _ l) p
    exact ⟨i, P, g, hPc, hPi, hP, a, ha, fun x e he => hmem _ (e.map s) he⟩
  have function : ∀ (s : L ⟶ Y) (c : L ⟶ B), s ≫ q = c → ∀ (i : ι) (g : pointRing π q (z i))
      (p : PrimeSpectrum (pointRing π c l)), ∃ a b : pointRing π c l, a ∉ p.asIdeal ∧
        ∀ (x : L _⦋0⦌) (e : SSet.Edge l x),
          (IsUnit ((pointMap π c e).hom a) ∧ ∃ h : s.app _ x ∈ Q i,
            IsUnit ((φ i (s.app _ x) h).hom g)) ↔ IsUnit ((pointMap π c e).hom b) := by
    rintro s _ rfl i g p
    obtain ⟨a, b, ha, hb⟩ := hQ.exists_function hπ hq (s.app _ l) i g p
    exact ⟨a, b, ha, fun x e => hb _ (e.map s)⟩
  obtain ⟨i, P, g, hPc, hPi, hP, a₂, ha₂, hmem₂⟩ := chart s₂ d h₂ p
  obtain ⟨a₁, b, ha₁, hb⟩ := function s₁ d h₁ i g p
  refine ⟨a₁ * a₂, fun h => (p.isPrime.mem_or_mem h).elim ha₁ ha₂, P, a₂ * b, hPc, hPi,
    fun x e he => ?_, fun x e hxx he => ?_⟩
  · rw [map_mul, IsUnit.mul_iff] at he
    exact ⟨(hP _).2 ((hb x e).2 he.2).2, hmem₂ x e he.1⟩
  · rw [map_mul, IsUnit.mul_iff] at he ⊢
    have hx : s₁.app _ x ∈ P := hxx.symm ▸ hmem₂ x e he.2
    exact ⟨he.2, (hb x e).1 ⟨he.1, (hP _).1 hx⟩⟩

variable (hd : HasBasicDescent π q) (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s))
  (hglue : HasGluedAlgebras π)
  (hpush : InfinityCat.HasColimitsOfShape
    (Limits.pushout InfinityCat.intervalZero.{u + 1}
      InfinityCat.intervalZero.{u + 1}) B)
  (hinit : ∃ o : B _⦋0⦌, IsStronglyInitial o)

include hd hrep hglue hpush hinit in
/-- **Affine loci give an affine diagonal.** -/
theorem IsAffineLociCover.hasAffineDiagonal (hQ : IsAffineLociCover π q Q z φ) :
    HasAffineDiagonal q := by
  refine hasAffineDiagonal_of_refinedLoci hπ hq hd hrep hglue hpush hinit fun w => ?_
  let d : pullback q q ⟶ B := pullback.snd q q ≫ q
  choose a ha P g hPc hPi hg hag using fun p => hQ.exists_pair_chart hπ hq hfield hcover
    (pullback.fst q q) (pullback.snd q q) (d := d) pullback.condition rfl w p
  -- finitely many of the functions generate the unit ideal
  obtain ⟨n, f, hf, hle⟩ := exists_fin_span_eq_top (fun p => PrimeSpectrum.basicOpen (a p))
    fun p => ⟨p, ha p⟩
  choose j hj using hle
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    ((Ideal.eq_top_iff_one _).1 hf)
  -- one more function, zero, so that there is one
  have hin : ∀ (m : Fin n) (x : (pullback q q : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge w x),
      IsUnit ((pointMap π d e).hom (f m)) → IsUnit ((pointMap π d e).hom (a (j m))) :=
    fun m x e he => (range_comap_subset_basicOpen_iff _ _).1
      (((range_comap_subset_basicOpen_iff _ _).2 he).trans (hj m))
  refine ⟨n, Fin.snoc f 0, Fin.snoc c 0, fun m => ?_, fun y e => ?_⟩
  · induction m using Fin.lastCases with
    | last =>
      by_cases hR : Nonempty (PrimeSpectrum (pointRing π d w))
      · obtain ⟨p⟩ := hR
        refine ⟨P p, g p, hPc p, hPi p, hg p, fun y e he => ?_⟩
        rw [Fin.snoc_last, map_zero, isUnit_zero_iff] at he
        have := subsingleton_of_zero_eq_one he
        exact isUnit_of_subsingleton _
      · -- the ring is zero, so any affine part will do
        have h0 : ∀ (x : (pullback q q : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge w x),
            Subsingleton (pointRing π d x) := fun x e => by
          have : Subsingleton (pointRing π d w) := by
            rw [← not_nontrivial_iff_subsingleton]
            exact fun h => hR inferInstance
          exact subsingleton_of_zero_eq_one (by
            rw [← map_zero (pointMap π d e).hom, ← map_one (pointMap π d e).hom,
              Subsingleton.elim (0 : pointRing π d w) 1])
        have hz : IsNaturalElement π q (fun _ => 0) := fun _ => map_zero _
        let Z := unitLocus π q (fun _ => 0)
        have hZ : ∀ x, x ∈ Z ↔ Subsingleton (pointRing π q x) := fun x =>
          ⟨fun h => subsingleton_of_zero_eq_one (isUnit_zero_iff.1 h),
            fun h => isUnit_of_subsingleton _⟩
        have hmem : ∀ (s : pullback q q ⟶ Y), s ≫ q = d → ∀ x,
            Subsingleton (pointRing π d x) → s.app _ x ∈ Z := by
          intro s hs x hx
          rw [← hs] at hx
          exact (hZ _).2 hx
        refine ⟨Z, 0, fun x y e => hz.mem_unitLocus_of_edge e,
          exists_isStronglyInitial_of_subsingleton hπ
            (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
              (leftFibrations_fullSubcomplex_ι _ fun e => hz.mem_unitLocus_of_edge e) hq)
            (hd.fullSubcomplex hπ hz) hinit
            (fun x => (hZ x.1).1 ((vertex_mem_fullSubcomplex_iff _).1 x.2)),
          fun x e _ => ⟨hmem _ pullback.condition x (h0 x e), hmem _ rfl x (h0 x e)⟩,
          fun y e he => by
          have := h0 _ e
          exact isUnit_of_subsingleton _⟩
    | cast m =>
      refine ⟨P (j m), g (j m), hPc _, hPi _, hg _, fun y e he => ?_⟩
      rw [Fin.snoc_castSucc] at he
      refine hag (j m) _ e ?_ (hin m _ e he)
      exact (congrArg (fun t : Y ⟶ Y => t.app _ y) ((pullback.diagonal_fst q).trans
        (pullback.diagonal_snd q).symm) :)
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    simp only [smul_eq_mul] at hc
    rw [hc, map_one]

end DerivedGeometry

end
