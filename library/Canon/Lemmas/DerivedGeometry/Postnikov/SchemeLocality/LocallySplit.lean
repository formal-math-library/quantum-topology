import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZariskiCover
import Canon.Lemmas.DerivedGeometry.LocallyTrivialPoints
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.DerivedGeometry.Postnikov.SchemeLocality.Partition
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.LocalisationSmooth
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Etale

/-!
# Every point is étale locally split

When finitely many Zariski opens of a left fibration over animated algebras cover its points with
values in fields, every point is split into them on an étale covering: the product of the
localisations at finitely many elements that generate the unit ideal and whose basic opens refine
the cover.

## Main results

* `DerivedGeometry.exists_locallyConstant_pi_away`: the splitting on the product.
* `DerivedGeometry.exists_span_eq_top_refining`: the refinement.
* `DerivedGeometry.mem_locallyIn_partitionSet`: the result.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat SSet

noncomputable section

namespace DerivedGeometry

/-- The spectrum of a ring isomorphic to a product of localisations is split along the factors,
and each part sees only primes of the open of its element. -/
theorem exists_locallyConstant_pi_away {R R' : Type u} [CommRing R] [CommRing R'] {N : ℕ}
    (f : Fin N → R) (j : (∀ l, Localization.Away (f l)) ≃+* R') :
    ∃ g : LocallyConstant (PrimeSpectrum R') (Fin N),
      ∀ q, j (algebraMap R _ (f (g q))) ∉ q.asIdeal := by
  classical
  let e : Fin N → R' := fun l => j (Pi.single l 1)
  have hsum : ∑ l, e l = 1 :=
    (map_sum j (fun l => Pi.single l (1 : Localization.Away (f l))) Finset.univ).symm.trans
      ((congrArg j (Finset.univ_sum_single
        (1 : ∀ l, Localization.Away (f l)))).trans (map_one j))
  have hmul : ∀ l l', l ≠ l' → e l * e l' = 0 := fun l l' h => by
    rw [← map_mul, ← map_zero j]
    refine congrArg j (funext fun i => ?_)
    rcases eq_or_ne i l with rfl | hi
    · simp [h]
    · simp [hi]
  have hex : ∀ q : PrimeSpectrum R', ∃ l, e l ∉ q.asIdeal := fun q => by
    by_contra h
    exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (hsum ▸ Ideal.sum_mem _ fun l _ => not_not.1 (not_exists.1 h l)))
  choose g hg using hex
  have huniq : ∀ q l, e l ∉ q.asIdeal → g q = l := fun q l hl => by
    by_contra h
    rcases q.isPrime.mem_or_mem ((hmul _ _ h).symm ▸ q.asIdeal.zero_mem) with h' | h'
    exacts [hg q h', hl h']
  have hloc : IsLocallyConstant g := IsLocallyConstant.iff_isOpen_fiber.2 fun l => by
    have h : g ⁻¹' {l} = (PrimeSpectrum.basicOpen (e l) : Set (PrimeSpectrum R')) :=
      Set.ext fun q => ⟨fun h => (h : g q = l) ▸ hg q, huniq q l⟩
    exact h ▸ (PrimeSpectrum.basicOpen (e l)).isOpen
  refine ⟨⟨g, hloc⟩, fun q hq => hg q ?_⟩
  have hx : j (algebraMap R _ (f (g q))) *
      j (Pi.single (g q) (IsLocalization.Away.invSelf (f (g q)))) = e (g q) := by
    rw [← map_mul]
    refine congrArg j (funext fun i => ?_)
    rcases eq_or_ne i (g q) with rfl | hi
    · simp [IsLocalization.Away.mul_invSelf]
    · simp [hi]
  exact hx ▸ q.asIdeal.mul_mem_right _ hq

/-- Finitely many elements that generate the unit ideal with basic opens inside given opens that
cover a spectrum. -/
theorem exists_span_eq_top_refining {R : Type u} [CommRing R] {n : ℕ}
    (U : Fin n → TopologicalSpace.Opens (PrimeSpectrum R)) (hU : ∀ q, ∃ i, q ∈ U i) :
    ∃ (N : ℕ) (f : Fin N → R) (σ : Fin N → Fin n),
      Ideal.span (Set.range f) = ⊤ ∧ ∀ l, PrimeSpectrum.basicOpen (f l) ≤ U (σ l) := by
  classical
  choose i hi using hU
  have hbasis : ∀ q, ∃ r : R, q ∈ PrimeSpectrum.basicOpen r ∧
      PrimeSpectrum.basicOpen r ≤ U (i q) := fun q => by
    obtain ⟨_, ⟨r, rfl⟩, hq, hr⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (hi q) (U (i q)).isOpen
    exact ⟨r, hq, hr⟩
  choose r hr hrU using hbasis
  have hspan : Ideal.span (Set.range r) = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    exact hr ⟨M, hM.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  obtain ⟨s, hs, hs'⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  let f : Fin s.card → R := fun l => s.equivFin.symm l
  have hf : ∀ l, ∃ q, r q = f l := fun l => hs (s.equivFin.symm l).2
  choose q hq using hf
  refine ⟨s.card, f, fun l => i (q l), ?_, fun l => hq l ▸ hrU (q l)⟩
  rw [show Set.range f = (s : Set R) from Set.ext fun x =>
    ⟨fun ⟨l, hl⟩ => hl ▸ (s.equivFin.symm l).2, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp [f]⟩⟩]
  exact hs'

variable {k : Type u} [CommRing k] [Algebra ℚ k] {W : Over (animatedAlgebras k : SSet.{u + 1})}

omit [Algebra ℚ k] in
/-- The pushforward along a lift of an edge whose map is an isomorphism after a map. -/
theorem exists_equiv_pointMap {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (p : X ⟶ B)
    {x y : X _⦋0⦌} (d : Edge x y) {b : B _⦋0⦌} (ε : Edge (p.app _ x) b)
    (hd : p.app _ d.edge = ε.edge) {P : CommAlgCat.{u} k} (φ : pointRing π p x ⟶ P)
    (i : (nerveEquiv (C := CommAlgCat.{u} k) (π.app _ b) : CommAlgCat.{u} k) ≅ P)
    (hi : nerve.homEquiv (ε.map π) ≫ i.hom = φ) :
    ∃ j : P ≃+* pointRing π p y, ∀ r, (pointMap π p d).hom r = j (φ.hom r) := by
  obtain rfl : p.app _ y = b :=
    (d.map p).tgt_eq.symm.trans ((congrArg (B.δ 0) hd).trans ε.tgt_eq)
  obtain rfl : d.map p = ε := Edge.ext hd
  refine ⟨(CommAlgCat.algEquivOfIso i).toRingEquiv.symm, fun r => ?_⟩
  rw [← hi]
  exact ((CommAlgCat.algEquivOfIso i).symm_apply_apply _).symm

omit [Algebra ℚ k] in
/-- A map that becomes faithfully flat after an isomorphism is faithfully flat. -/
theorem faithfullyFlat_of_comp_iso {A B C : CommAlgCat.{u} k} {ψ : A ⟶ B} {φ : A ⟶ C} (i : B ≅ C)
    (h : ψ ≫ i.hom = φ) (hφ : φ.hom.toRingHom.FaithfullyFlat) :
    ψ.hom.toRingHom.FaithfullyFlat := by
  have e : ψ.hom.toRingHom =
      (CommAlgCat.algEquivOfIso i).toRingEquiv.symm.toRingHom.comp φ.hom.toRingHom :=
    congrArg (fun h => h.hom.toRingHom) ((Iso.eq_comp_inv i).2 h)
  rw [e]
  exact RingHom.FaithfullyFlat.respectsIso.1 _ _ hφ

/-- **Every point is étale locally split.** -/
theorem mem_locallyIn_partitionSet (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hW : leftFibrations W.hom) {n : ℕ} {P : Fin n → Set (W.left _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) W.hom (P i))
    (hcov : ∀ z, IsField (pointRing (animatedAlgebras.piZero k) W.hom z) → ∃ i, z ∈ P i)
    (x : W.left _⦋0⦌) : x ∈ locallyIn (etaleCoverings k) W (partitionSet hP n) := by
  let R : Type u := pointRing (animatedAlgebras.piZero k) W.hom x
  obtain ⟨N, f, σ, hf, hfU⟩ := exists_span_eq_top_refining
    (fun i => openAt (hP i) x) (exists_mem_openAt hW hP hcov x)
  let L : Type u := ∀ l, Localization.Away ((f : Fin N → R) l)
  let φ : R →ₐ[k] L := IsScalarTower.toAlgHom k R L
  have : ∀ l, Algebra.Etale R (Localization.Away ((f : Fin N → R) l)) := fun l =>
    Algebra.Etale.of_isLocalizationAway ((f : Fin N → R) l)
  have hφ : φ.toRingHom.Etale := RingHom.etale_algebraMap.2 inferInstance
  have hφ' : φ.toRingHom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 (Module.FaithfullyFlat.pi_away _ hf)
  obtain ⟨B, ε, i, hε, -, hi⟩ :=
    animatedAlgebras.exists_etale_edge hT (W.hom.app _ x) (CommAlgCat.ofHom φ) hφ
  obtain ⟨d', hd₁, hd⟩ := hW.exists_lift_edge x ε.edge ε.src_eq
  let y := W.left.δ 0 d'
  let d : Edge x y := Edge.mk d' hd₁ rfl
  obtain ⟨j, hj⟩ := exists_equiv_pointMap (animatedAlgebras.piZero k) W.hom d ε hd
    (CommAlgCat.ofHom φ) i hi
  obtain ⟨g, hg⟩ := exists_locallyConstant_pi_away (f : Fin N → R) j
  refine ⟨y, d, ?_, ⟨g.map σ, fun q => ⟨(σ (g q)).2, (mem_openAt_of_edge (hP _) hW d q).2
    (hfU (g q) ?_)⟩⟩⟩
  · show (W.hom.app _ d.edge) ∈ etaleCoverings k
    rw [show W.hom.app _ d.edge = ε.edge from hd]
    refine ⟨hε, hε.1, piZeroMap_of_edgeMap (P := fun h ↦ h.FaithfullyFlat) _ ?_⟩
    exact faithfullyFlat_of_comp_iso i hi hφ'
  · show (pointMap (animatedAlgebras.piZero k) W.hom d).hom (f (g q)) ∉ q.asIdeal
    rw [hj]
    exact hg q

end DerivedGeometry

end
