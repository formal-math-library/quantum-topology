/-
The minus complex under a biholomorphism of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain
import Canon.Lemmas.FloerAnalysis.MINUS.RegularPath
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.Regular
import Canon.Lemmas.HeegaardFloer.GradingTransport
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.Core

/-!
# Transport of the minus complex

A biholomorphism of the surfaces that carries the curves and the basepoints of one diagram to
those of another carries good paths of structures to good paths and the minus complex, its
finiteness, its gradings and its equivalence class along.

## Main definitions

* `FloerAnalysis.DoublyPointed.HasFiniteCounts`: finitely many discs of index one up to
  translation.

## Main results

* `FloerAnalysis.Transport.minusDifferential_conj`, `FloerAnalysis.Transport.isGrading_iff_comp`.
* `FloerAnalysis.DoublyPointed.exists_transport`.
-/

open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer HeegaardFloer.ModuliTransport Set Filter

noncomputable section

namespace FloerAnalysis

/-- Finitely many discs of index one of a doubly pointed diagram up to translation: finitely many
in each class, and from each generator finitely many classes that have one. -/
def DoublyPointed.HasFiniteCounts (P : DoublyPointed) (J : P.Path) : Prop :=
  (∀ (x y : P.D.Generator)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1),
    IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ 1 →
    (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 y.1 φ).Finite) ∧
  ∀ x : P.D.Generator,
    {r : Σ y : P.D.Generator,
        WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1 |
      IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) r.2 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin P.D.d → ℂ) J (torus (range ∘ P.D.lower))
          (torus (range ∘ P.D.upper)) x.1 r.1.1 r.2).Nonempty}.Finite

namespace Transport

/-- A bijection of generators that carries a differential and the gradings carries the laws of a
filtered complex. -/
theorem isFilteredComplex_of_equiv {G G' : Type*} [Finite G'] {l : ℕ} {ι : Type*} [DecidableEq ι]
    {comp : Fin l → ι} (e : G ≃ G') {M : G' → ℤ} {A : G' → ι → ℚ}
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (h : Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp i) (1 : ℚ))
      (maslovPiece (M ∘ e)) (alexanderLevel comp (A ∘ e)) δ)
    (hd : ∀ v, δ' (Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) e v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) e (δ v)) :
    Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp i) (1 : ℚ))
      (maslovPiece M) (alexanderLevel comp A) δ' := by
  have := Fintype.ofFinite G'
  set L := Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2))
    (M := MvPolynomial (Fin l) (ZMod 2)) e
  have key : ∀ x y, δ' (Finsupp.single (e x) 1) (e y) = δ (Finsupp.single x 1) y := fun x y => by
    rw [← Finsupp.domLCongr_single (R := MvPolynomial (Fin l) (ZMod 2)) e x 1, hd]
    exact (Finsupp.equivMapDomain_apply e _ _).trans (by rw [e.symm_apply_apply])
  refine MinusLaws.isFilteredComplex M comp A δ' (fun x y m hm => ?_) (fun x y m hm j => ?_) ?_
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [key] at hm
    exact MinusLaws.mem_maslovPiece_iff.1
      (h.d_mem_grade ((M ∘ e) x) _ (single_mem_maslovPiece x)) y m hm
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [key] at hm
    exact MinusLaws.mem_alexanderLevel_iff.1
      (h.d_mem_level ((A ∘ e) x) _ (single_mem_alexanderLevel x)) y m hm j
  · refine LinearMap.ext fun c => ?_
    obtain ⟨v, rfl⟩ := L.surjective c
    rw [LinearMap.comp_apply, hd, hd]
    simpa using congrArg L (LinearMap.congr_fun h.d_comp_d v)

section Relations

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
  {π ρ : Equiv.Perm (Fin d)} (ha : ∀ k, a' k = σ '' a (π k)) (hb : ∀ k, b' k = σ '' b (ρ k))
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hJ : Intertwines (realDiffeomorph (symMap σ)) J J') {l : ℕ} {w z : Fin l → S}
  {w' z' : Fin l → S'} (hw : ∀ i, w' i = σ (w i))

include ha hb hJ hw in
/-- **The minus differentials are conjugate.** -/
theorem minusDifferential_conj
    (v : ↥(torus a ∩ torus b) →₀ MvPolynomial (Fin l) (ZMod 2)) :
    minusDifferential a' b' w' J'
        (Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) (generatorMap ha hb) v) =
      Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) (generatorMap ha hb)
        (minusDifferential a b w J v) :=
  ComplexTransport.minusDifferential_model_domLCongr_of_matchesDisks
    (matchesDisks_classMap ha hb hJ)
    (fun i _ _ φ n => hw i ▸ isClassMultiplicity_classMap_iff ha hb (w i) φ n) v

include hJ hw in
/-- Gradings of the image diagram are the gradings of the diagram. -/
theorem isGrading_iff_comp (hz : ∀ i, z' i = σ (z i)) {r : ℕ} (comp : Fin l → Fin r)
    (M' : ↥(torus a' ∩ torus b') → ℤ) (A' : ↥(torus a' ∩ torus b') → Fin r → ℚ) :
    IsGrading a' b' w' z' J' comp M' A' ↔
      IsGrading a b w z J comp (M' ∘ generatorMap ha hb) (A' ∘ generatorMap ha hb) :=
  ComplexTransport.isGrading_model_iff_of_matchesDisks (matchesDisks_classMap ha hb hJ)
    (fun i _ _ φ n => hw i ▸ isClassMultiplicity_classMap_iff ha hb (w i) φ n)
    (fun i _ _ φ n => hz i ▸ isClassMultiplicity_classMap_iff ha hb (z i) φ n) comp M' A'

include hJ in
/-- The discs of a class up to translation go onto those of the image class. -/
theorem unparametrizedModuli_classMap {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) :
    unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J' (torus a') (torus b') (symMap σ x) (symMap σ y)
        (classMap ha hb x y φ) =
      (fun O => compEquiv (realDiffeomorph (symMap σ)) '' O) ''
        unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ :=
  unparametrizedModuli_eq_image hJ (isWhitneyDisk_compEquiv_iff ha hb)
    (mk_comp_eq_classMap_iff ha hb φ)

end Relations

section Images

variable {D : PointedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] [Nonempty S'] {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'}
  {lo up : Fin D.d → Circle → S'} {π ρ : Equiv.Perm (Fin D.d)}
  (ha : ∀ k, (range ∘ lo) k = σ '' (range ∘ D.lower) (π k))
  (hb : ∀ k, (range ∘ up) k = σ '' (range ∘ D.upper) (ρ k))

include ha hb

end Images

end Transport

namespace DoublyPointed

open Transport

variable {P Q : DoublyPointed} {σ : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface}

/-- **Transport.**  A biholomorphism that carries the curves and both points of one doubly pointed
diagram to those of another carries data to data and each good path to a good path for which
finiteness, gradings and the square are kept and which has a complex equivalent up to shifts. -/
theorem exists_transport (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hl : range (fun i => range (σ ∘ P.D.lower i)) = range (range ∘ Q.D.lower))
    (hu : range (fun i => range (σ ∘ P.D.upper i)) = range (range ∘ Q.D.upper))
    (hw : σ (P.D.w P.m) = Q.D.w Q.m) (hz : σ P.z = Q.z) (A : AnalyticData P.D) :
    ∃ A' : AnalyticData Q.D, A'.marked = σ '' A.marked ∧
      ∀ J, A.IsPath J → P.D.IsMinusRegular p J →
        ∃ J', A'.IsPath J' ∧ Q.D.IsMinusRegular p J' ∧
          (P.HasFiniteCounts J → Q.HasFiniteCounts J') ∧
          (P.differential J ∘ₗ P.differential J = 0 →
            Q.differential J' ∘ₗ Q.differential J' = 0) ∧
          ((∃ M L, P.IsKnotGrading J M L) → ∃ M L, Q.IsKnotGrading J' M L) ∧
          (P.AreRelativelyEquivalent J P J → P.AreRelativelyEquivalent J Q J') := by
  obtain ⟨⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩, m', hk', z'⟩ := Q
  have hdd : d' = P.D.d := by
    have hi : Function.Injective fun i => range (σ ∘ P.D.lower i) := fun i i' hii' =>
      injective_range_of_disjoint P.D.lower_disjoint
        ((show Function.Injective (⇑σ) from σ.injective).image_injective (by
          simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := exists_equiv_of_range_eq hi (injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  obtain ⟨π, ha⟩ := exists_perm_of_range_eq (show Function.Injective (⇑σ) from σ.injective)
    P.D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := exists_perm_of_range_eq (show Function.Injective (⇑σ) from σ.injective)
    P.D.upper_disjoint hud' hu
  obtain ⟨g, hdata, hmeet, hdis, hpath⟩ := exists_image_data ha hb A
  refine ⟨⟨⟨σ '' A.marked, symMap σ '' A.nearDiagonal, g, hdata.elim fun _ h => h.1, hmeet⟩,
    hdis, fun i => ?_⟩, rfl, fun J hJ hreg => ?_⟩
  · have : i = m' := Fin.ext (by
      have h1 : (i : ℕ) < k' := i.isLt
      have h2 : (m' : ℕ) < k' := m'.isLt
      change k' = 1 at hk'
      omega)
    exact ⟨P.D.w P.m, A.w_mem _, this ▸ hw⟩
  set Φ := realDiffeomorph (symMap (d := P.D.d) σ) with hΦ
  have hJJ : Intertwines Φ J (pullbackPath Φ.symm J) := (intertwines_pullbackPath Φ.symm J).symm
  have hw1 : ∀ _ : Fin 1, w' m' = σ (P.D.w P.m) := fun _ => hw.symm
  have hz1 : ∀ _ : Fin 1, z' = σ P.z := fun _ => hz.symm
  set e := generatorMap ha hb with he
  have hconj := minusDifferential_conj (w := fun _ : Fin 1 => P.D.w P.m)
    (w' := fun _ : Fin 1 => w' m') ha hb hJJ hw1
  have hgrad := isGrading_iff_comp (w := fun _ : Fin 1 => P.D.w P.m) (z := fun _ : Fin 1 => P.z)
    (w' := fun _ : Fin 1 => w' m') (z' := fun _ : Fin 1 => z') ha hb hJJ hw1 hz1
    (r := 1) (id : Fin 1 → Fin 1)
  refine ⟨pullbackPath Φ.symm J, hpath J hJ, ?_, ?_,
    fun hsq => ?_, ?_, fun hrefl => ?_⟩
  · exact fun x' y' φ' u' hu' hnc => isRegularDisc_image ha hb hreg hu' hnc
  · rintro ⟨hfin, hset⟩
    refine ⟨fun x' y' φ' hμ => ?_, fun x' => ?_⟩
    · obtain ⟨x, rfl⟩ := e.surjective x'
      obtain ⟨y, rfl⟩ := e.surjective y'
      obtain ⟨φ, rfl⟩ := (classMap ha hb x.1 y.1).surjective φ'
      refine (unparametrizedModuli_classMap ha hb hJJ φ).symm ▸ Finite.image _ ?_
      exact hfin x y φ ((isMaslovIndex_classMap_iff ha hb φ 1).1 hμ)
    · obtain ⟨x, rfl⟩ := e.surjective x'
      refine ((hset x).image fun r => ⟨e r.1, classMap ha hb x.1 r.1.1 r.2⟩).subset ?_
      rintro ⟨y', φ'⟩ ⟨hμ, hne⟩
      obtain ⟨y, rfl⟩ := e.surjective y'
      obtain ⟨φ, rfl⟩ := (classMap ha hb x.1 y.1).surjective φ'
      have hne' := (unparametrizedModuli_classMap ha hb hJJ φ) ▸ hne
      exact ⟨⟨y, φ⟩, ⟨(isMaslovIndex_classMap_iff ha hb φ 1).1 hμ, image_nonempty.1 hne'⟩, rfl⟩
  · refine LinearMap.ext fun c => ?_
    obtain ⟨v, rfl⟩ := (Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2))
      (M := MvPolynomial (Fin 1) (ZMod 2)) e).surjective c
    rw [LinearMap.comp_apply, hconj, hconj]
    simpa using congrArg (Finsupp.domLCongr (R := MvPolynomial (Fin 1) (ZMod 2))
      (M := MvPolynomial (Fin 1) (ZMod 2)) e) (LinearMap.congr_fun hsq v)
  · rintro ⟨M, L, hML⟩
    refine ⟨M ∘ e.symm, L ∘ e.symm, (hgrad _ _).2 ?_⟩
    simpa [Function.comp_assoc, he] using hML
  · intro M L hP M' L' hQ
    have hmatch := matchesDisks_classMap ha hb hJJ
    have hn : ∀ (p₀ : P.D.Surface) (x y : P.D.Generator) φ n,
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) p₀
          φ n →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ lo') (range ∘ up') (σ p₀)
          (classMap ha hb x.1 y.1 φ) n :=
      fun p₀ x y φ n h => (isClassMultiplicity_classMap_iff ha hb p₀ φ n).2 h
    have hQP : P.IsRelativeGrading (M' ∘ e) (L' ∘ e) :=
      ⟨fun x y φ μ nw hμ hnw => hQ.1 (e x) (e y) (classMap ha hb x.1 y.1 φ) μ nw
          (((hmatch x y φ).1 μ).2 hμ) fun i => hw ▸ hn _ x y φ _ (hnw i),
        fun x y φ j nw nz hnw hnz => hQ.2 (e x) (e y) (classMap ha hb x.1 y.1 φ) j nw nz
          (fun i hi => hw ▸ hn _ x y φ _ (hnw i hi)) fun i hi => hz ▸ hn _ x y φ _ (hnz i hi)⟩
    obtain ⟨s, t, h⟩ := hrefl M L hP _ _ hQP
    have : Finite ↥(torus (range ∘ lo') ∩ torus (range ∘ up')) :=
      have := P.D.finite_generator
      Finite.of_equiv _ e
    refine ⟨s, t, h.trans (FilteredHomotopyEquivalent.of_generatorEquiv h.2.1
      (isFilteredComplex_of_equiv (comp := (id : Fin 1 → Fin 1)) (M := fun y => M' y - s)
        (A := fun y => L' y - t) e h.2.1 hconj) e (fun _ => rfl) (fun _ => rfl) fun x => ?_)⟩
    rw [← Finsupp.domLCongr_single (R := MvPolynomial (Fin 1) (ZMod 2)) e x 1]
    refine Eq.trans ?_ (hconj _).symm
    simp [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
    rfl

end DoublyPointed

end FloerAnalysis
