/-
Link complexes with one generator, and comparisons moved along isomorphisms.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.FloerAnalysis.Grid.BigradedSymmetry
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws

/-!
# Complexes with one generator

On a doubly pointed diagram with at most one generator the minus differential and the hat
differential vanish and normalised gradings are zero: a class from the generator to itself has
index twice its multiplicity at `w`, and the symmetry puts the generator at level zero.  So two
such diagrams have the same bigraded homology, and a quasi-isomorphism with the complex of one
gives one with the complex of the other.

## Main results

* `Grid.FilteredQuasiIsomorphic.map_linearEquiv`: a comparison moved along an isomorphism.
* `FloerAnalysis.Link.OneGenerator.eq_zero`: differentials and gradings of a single generator.
* `FloerAnalysis.Link.bigradedHomologyEquiv`: bigraded homology along a bijection of generators.
* `FloerAnalysis.Link.filteredQuasiIsomorphic_relabel`: a comparison along such a bijection.
-/

open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

universe u v w w'

/-- A comparison with a complex gives one with every isomorphic complex. -/
theorem Grid.FilteredQuasiIsomorphic.map_linearEquiv {k : Type u} [CommRing k] {σ : Type w}
    {ι : Type w'} {g : σ → ι → ℚ} {A B B' : Type v} [AddCommGroup A]
    [Module (MvPolynomial σ k) A] [AddCommGroup B] [Module (MvPolynomial σ k) B] [AddCommGroup B']
    [Module (MvPolynomial σ k) B'] {gA : ℤ → AddSubgroup A}
    {lA : (ι → ℚ) → Submodule (MvPolynomial σ k) A} {dA : A →ₗ[MvPolynomial σ k] A}
    {gB : ℤ → AddSubgroup B} {lB : (ι → ℚ) → Submodule (MvPolynomial σ k) B}
    {dB : B →ₗ[MvPolynomial σ k] B} {gB' : ℤ → AddSubgroup B'}
    {lB' : (ι → ℚ) → Submodule (MvPolynomial σ k) B'} {dB' : B' →ₗ[MvPolynomial σ k] B'}
    (h : Grid.FilteredQuasiIsomorphic g gA lA dA gB lB dB) (e : B ≃ₗ[MvPolynomial σ k] B')
    (hd : ∀ b, e (dB b) = dB' (e b)) (hg : ∀ (n : ℤ) (b : B), e b ∈ gB' n ↔ b ∈ gB n)
    (hl : ∀ (s : ι → ℚ) (b : B), e b ∈ lB' s ↔ b ∈ lB s) :
    Grid.FilteredQuasiIsomorphic g gA lA dA gB' lB' dB' := by
  obtain ⟨C, _, _, gC, lC, dC, hC, hφ, ψ, p1, p2, p3, p4⟩ := h
  refine ⟨C, inferInstance, inferInstance, gC, lC, dC, hC, hφ, e.toLinearMap ∘ₗ ψ,
    fun n c hc => (hg n _).2 (p1 n c hc), fun s c hc => (hl s _).2 (p2 s c hc),
    fun c => (congrArg e (p3 c)).trans (hd _), fun s => ⟨fun c hc hdc hb => ?_, fun b hb hdb => ?_⟩⟩
  · obtain ⟨b, hb, hdb⟩ := hb
    refine (p4 s).1 c hc hdc ⟨e.symm b, (hl s _).1 (by simpa using hb), e.injective ?_⟩
    simpa [hd] using hdb
  · obtain ⟨c, hc, hdc, b', hb', hdb'⟩ := (p4 s).2 (e.symm b) ((hl s _).1 (by simpa using hb))
      (e.injective (by simpa [hd] using hdb))
    refine ⟨c, hc, hdc, e b', (hl s _).2 hb', ?_⟩
    simp [← hd, hdb']

namespace FloerAnalysis.Link

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : Fin 1 → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

namespace OneGenerator

/-- **One generator**: both differentials vanish and normalised gradings are zero. -/
theorem eq_zero [Subsingleton ↥(torus a ∩ torus b)] {M : ↥(torus a ∩ torus b) → ℤ}
    {A : ↥(torus a ∩ torus b) → Fin 1 → ℚ}
    (hMA : IsGrading a b w z J (id : Fin 1 → Fin 1) M A) :
    minusDifferential a b w J = 0 ∧
      hatFloerDifferential SymmetricProductSpace.mk a b w z J = 0 ∧
      Nonempty ↥(torus a ∩ torus b) ∧ (∀ x, M x = 0) ∧ ∀ x, A x = 0 := by
  classical
  change IsGrading.model SymmetricProductSpace.mk a b w z J id M A at hMA
  have hno : ∀ (x y : ↥(torus a ∩ torus b))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (m : ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1 →
        ¬ HasClassMultiplicity SymmetricProductSpace.mk a b (w 0) φ m := by
    intro x y φ m h1 hm
    have h := hMA.1 x y φ 1 (fun _ => m) h1 fun i => by rw [Subsingleton.elim i 0]; exact hm
    rw [Subsingleton.elim x y, sub_self] at h
    simp only [maslovDifference, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
      one_smul] at h
    omega
  have hdisk : ∀ (x y : ↥(torus a ∩ torus b))
      (P : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y → Prop),
      (∀ φ, P φ → ∃ m, HasClassMultiplicity SymmetricProductSpace.mk a b (w 0) φ m) →
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y P = 0 := by
    intro x y P hP
    refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun ⟨h1, hφ⟩ => ?_
    obtain ⟨m, hm⟩ := hP φ hφ
    exact hno x y φ m h1 hm
  have hminus : minusDifferential a b w J = 0 := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    refine (congrArg (Finsupp.single y) (finsum_eq_zero_of_forall_eq_zero fun k => ?_)).trans
      (Finsupp.single_zero y)
    exact (congrArg (MvPolynomial.monomial k)
      (hdisk x y _ fun φ hφ => ⟨k 0, (hφ.2 0 _).2 rfl⟩)).trans (map_zero _)
  have hhat : hatFloerDifferential SymmetricProductSpace.mk a b w z J = 0 := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
    refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    exact (congrArg (Finsupp.single y)
      (hdisk x y _ fun φ hφ => ⟨0, ((hφ.2 0).1 0).2 rfl⟩)).trans (Finsupp.single_zero y)
  obtain ⟨-, -, ⟨c, hc0, -, hc⟩, htop, hsym⟩ := hMA
  replace hc : c ≠ 0 := fun h => hc (h ▸ Submodule.zero_mem _)
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 hc
  rw [Finsupp.zero_apply] at hx
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hx
  have hge : 0 ≤ M x := by
    have h1 := MinusLaws.mem_maslovPiece_iff.1 hc0 x m hm
    have : (0 : ℤ) ≤ ∑ i, (m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
    omega
  have hM : M x = 0 := by
    by_contra hne
    obtain ⟨u, hu⟩ := htop (M x) (lt_of_le_of_ne hge (Ne.symm hne)) (Finsupp.single x 1)
      (AddSubgroup.subset_closure ⟨x, 0, by simp, by simp⟩) (LinearMap.congr_fun hminus _)
    exact (Finsupp.single_ne_zero.2 one_ne_zero) (hu.symm.trans (LinearMap.congr_fun hminus u))
  have hA : A x 0 = 0 := by
    by_contra hne
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set δ : (↥(torus a ∩ torus b) →₀ ZMod 2) →ₗ[ZMod 2] (↥(torus a ∩ torus b) →₀ ZMod 2) := 0
    have h0 : ∀ e (t : Fin 1 → ℚ), (∀ y, ¬ (M y = e ∧ A y = t)) →
        Module.finrank (ZMod 2) (bigradedHomology δ M A e t) = 0 := fun e t h => by
      have : Subsingleton (bigradedHomology δ M A e t) := by
        refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => ?_)
        have hv : (v.1 : ↥(torus a ∩ torus b) →₀ ZMod 2) = 0 := Finsupp.ext fun y => by
          by_contra hy
          exact h y ((Finsupp.mem_supported _ _).1 v.2.1 (Finsupp.mem_support_iff.2 hy))
        rw [show v = 0 from Subtype.ext hv]
        exact zero_mem _
      exact Module.finrank_zero_of_subsingleton
    have : Finite ↥(torus a ∩ torus b) := Finite.of_subsingleton
    have h1 : Nontrivial (bigradedHomology δ M A (M x) (A x)) := by
      refine Submodule.Quotient.nontrivial_iff.2 fun htop' => ?_
      have h : (⟨Finsupp.single x 1, Finsupp.single_mem_supported _ _ ⟨rfl, rfl⟩,
          rfl⟩ : ↥(bigradedPiece M A (M x) (A x) ⊓ LinearMap.ker δ)) ∈
            (⊤ : Submodule (ZMod 2) _) := Submodule.mem_top
      rw [← htop'] at h
      obtain ⟨u, -, hu⟩ := h
      exact (Finsupp.single_ne_zero.2 one_ne_zero) (show Finsupp.single x (1 : ZMod 2) = 0 from
        hu.symm.trans (LinearMap.zero_apply u))
    have : Module.Finite (ZMod 2) (bigradedHomology δ M A (M x) (A x)) :=
      Module.Finite.of_surjective (R := ZMod 2)
        (Submodule.mkQ _ : ↥(bigradedPiece M A (M x) (A x) ⊓ LinearMap.ker δ) →ₗ[ZMod 2]
          bigradedHomology δ M A (M x) (A x)) (Submodule.mkQ_surjective _)
    have hL := finsum_eq_single (fun e : ℤ => Module.finrank (ZMod 2)
      (bigradedHomology δ M A e (A x))) (M x) fun e he => h0 e (A x) fun y hy =>
        he (by rw [← hy.1, Subsingleton.elim y x])
    have hR : ∑ᶠ e : ℤ, Module.finrank (ZMod 2)
        (bigradedHomology δ M A e fun _ => -A x 0) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun e => h0 e _ fun y hy => hne (by
        have h2 := congrFun hy.2 0
        rw [Subsingleton.elim y x] at h2
        linarith)
    have h3 := hsym (A x)
    rw [hhat, Grid.alexanderReflection_id] at h3
    exact (Module.finrank_pos (R := ZMod 2) (M := bigradedHomology δ M A (M x) (A x))).ne'
      (hL.symm.trans (h3.trans hR))
  exact ⟨hminus, hhat, ⟨x⟩, fun y => by rw [Subsingleton.elim y x, hM],
    fun y => funext fun j => by rw [Subsingleton.elim y x, Subsingleton.elim j 0, hA]; rfl⟩

end OneGenerator

variable {G G' : Type*} (σ : G ≃ G')

/-- Bigraded homology along a bijection of the generators that keeps gradings and entries. -/
def bigradedHomologyEquiv {l : ℕ} {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {δ' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {M : G → ℤ} {A : G → Fin l → ℚ}
    {M' : G' → ℤ} {A' : G' → Fin l → ℚ} (hM : ∀ x, M' (σ x) = M x) (hA : ∀ x, A' (σ x) = A x)
    (hδ : ∀ c, Finsupp.domLCongr (R := ZMod 2) σ (δ c) = δ' (Finsupp.domLCongr (R := ZMod 2) σ c))
    (e : ℤ) (s : Fin l → ℚ) :
    bigradedHomology δ M A e s ≃ₗ[ZMod 2] bigradedHomology δ' M' A' e s :=
  let E : (G →₀ ZMod 2) ≃ₗ[ZMod 2] (G' →₀ ZMod 2) := Finsupp.domLCongr σ
  have hmem : ∀ (e : ℤ) (s : Fin l → ℚ) (c : G →₀ ZMod 2),
      E c ∈ bigradedPiece M' A' e s ↔ c ∈ bigradedPiece M A e s := fun e s c => by
    simp only [bigradedPiece, Finsupp.mem_supported', Set.mem_ofPred_eq, E]
    refine ⟨fun h x hx => ?_, fun h y hy => ?_⟩
    · have := h (σ x) (by rwa [hM, hA])
      simpa using this
    · obtain ⟨x, rfl⟩ := σ.surjective y
      rw [hM, hA] at hy
      simpa using h x hy
  have hK : (bigradedPiece M A e s ⊓ LinearMap.ker δ).map E.toLinearMap =
      bigradedPiece M' A' e s ⊓ LinearMap.ker δ' := by
    ext c
    obtain ⟨c, rfl⟩ := E.surjective c
    constructor
    · rintro ⟨c', ⟨hc', hk⟩, he⟩
      obtain rfl := E.injective he
      exact ⟨(hmem e s _).2 hc', LinearMap.mem_ker.2 ((hδ _).symm.trans
        ((congrArg E (LinearMap.mem_ker.1 hk)).trans (map_zero E)))⟩
    · rintro ⟨hc', hk⟩
      exact ⟨c, ⟨(hmem e s c).1 hc', LinearMap.mem_ker.2
        (E.injective ((hδ c).trans ((LinearMap.mem_ker.1 hk).trans (map_zero E).symm)))⟩, rfl⟩
  let F := (E.submoduleMap _).trans (LinearEquiv.ofEq _ _ hK)
  Submodule.Quotient.equiv _ _ F (by
    ext ⟨c, hc⟩
    simp only [Submodule.mem_map, Submodule.mem_comap]
    constructor
    · rintro ⟨⟨c₀, hc₀⟩, ⟨u, hu, hu'⟩, hF⟩
      refine ⟨E u, (hmem _ _ u).2 hu, ?_⟩
      rw [← hδ]
      exact (congrArg E hu').trans (congrArg Subtype.val hF)
    · rintro ⟨u, hu, hu'⟩
      obtain ⟨u, rfl⟩ := E.surjective u
      refine ⟨F.symm ⟨c, hc⟩, ⟨u, (hmem _ _ u).1 hu, E.injective ?_⟩, F.apply_symm_apply _⟩
      rw [hδ]
      exact hu'.trans (congrArg Subtype.val (F.apply_symm_apply ⟨c, hc⟩)).symm)

/-- A comparison with a complex of free modules gives one along a bijection of the generators
that keeps gradings and commutes with the differentials. -/
theorem filteredQuasiIsomorphic_relabel {G G' : Type} (σ : G ≃ G') {l : ℕ} {ι : Type}
    [DecidableEq ι] {g : Fin l → ι → ℚ} {X : Type} [AddCommGroup X]
    [Module (MvPolynomial (Fin l) (ZMod 2)) X] {gX : ℤ → AddSubgroup X}
    {lX : (ι → ℚ) → Submodule (MvPolynomial (Fin l) (ZMod 2)) X}
    {dX : X →ₗ[MvPolynomial (Fin l) (ZMod 2)] X} {comp : Fin l → Fin 1} {M : G → ℤ}
    {A : G → Fin 1 → ℚ} {M' : G' → ℤ} {A' : G' → Fin 1 → ℚ} {t : (ι → ℚ) → Fin 1 → ℚ}
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (hM : ∀ x, M' (σ x) = M x) (hA : ∀ x, A' (σ x) = A x)
    (hδ : ∀ c, Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) σ (δ c) =
      δ' (Finsupp.domLCongr (R := MvPolynomial (Fin l) (ZMod 2)) σ c))
    (h : Grid.FilteredQuasiIsomorphic g gX lX dX (maslovPiece M)
      (fun s => alexanderLevel comp A (t s)) δ) :
    Grid.FilteredQuasiIsomorphic g gX lX dX (maslovPiece M')
      (fun s => alexanderLevel comp A' (t s)) δ' := by
  refine h.map_linearEquiv (Finsupp.domLCongr σ) hδ (fun n c => ?_) fun s c => ?_
  · simp only [MinusLaws.mem_maslovPiece_iff]
    exact (σ.forall_congr fun {x} => by simp [hM]).symm
  · simp only [MinusLaws.mem_alexanderLevel_iff]
    exact (σ.forall_congr fun {x} => by simp [hA]).symm

end FloerAnalysis.Link
