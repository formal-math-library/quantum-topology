/-
A diagram with any number of pairs on every component models the diagrams it leads to.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Renumber
import Canon.Lemmas.FloerAnalysis.LINK.StepChain

/-!
# Models with several pairs on a component

A diagram with `k₀` pairs of basepoints gives a complex over `F₂[U_1, …, U_{k₀}]`; moves keep the
pairs and a free stabilisation adds one.  So the complex of a diagram is quasi-isomorphic, as a
filtered complex over its own ring and up to shifts of the gradings, to that of every diagram to
which it leads, each pair keeping its variable (Manolescu, Ozsváth and Sarkar, Proposition 2.3).

## Main definitions

* `ComparisonTheorems.LinkGrading.IsPairModel`: the relation.

## Main results

* `ComparisonTheorems.LinkGrading.isPairModel_of_admissibleSteps`: models along a chain.
* `ComparisonTheorems.LinkGrading.filteredQuasiIsomorphicAlong_renumber`: the complex of a renumbered
  diagram.
-/

noncomputable section

open HeegaardFloer FloerAnalysis FloerAnalysis.Link MvPolynomial

namespace ComparisonTheorems.LinkGrading

variable {Γ G G' : Type} {k₀ k r : ℕ}

/-- The complex `δ₀` of a diagram with the pair `i` on the component `comp₀ i` is a model of the
complex `δ` of one with the pair `i` on `comp i`, the variable of the pair `i` acting as that of the
pair `u i` of the same component. -/
def IsPairModel (comp₀ : Fin k₀ → Fin r) (M₀ : Γ → ℤ) (A₀ : Γ → Fin r → ℚ)
    (δ₀ : (Γ →₀ MvPolynomial (Fin k₀) (ZMod 2)) →ₗ[MvPolynomial (Fin k₀) (ZMod 2)]
      (Γ →₀ MvPolynomial (Fin k₀) (ZMod 2)))
    (comp : Fin k → Fin r) (u : Fin k₀ → Fin k) (M : G → ℤ) (A : G → Fin r → ℚ)
    (δ : (G →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (G →₀ MvPolynomial (Fin k) (ZMod 2))) : Prop :=
  (∀ i, comp (u i) = comp₀ i) ∧
    Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ ∧
    ∃ (a : ℤ) (b : Fin r → ℚ), Grid.FilteredQuasiIsomorphicAlong
      (fun i : Fin k₀ => Pi.single (comp₀ i) (1 : ℚ)) id u (maslovPiece M₀)
      (alexanderLevel comp₀ A₀) δ₀ (maslovPiece fun x => M x - a)
      (alexanderLevel comp fun x => A x - b) δ

variable {comp₀ : Fin k₀ → Fin r} {M₀ : Γ → ℤ} {A₀ : Γ → Fin r → ℚ}
  {δ₀ : (Γ →₀ MvPolynomial (Fin k₀) (ZMod 2)) →ₗ[MvPolynomial (Fin k₀) (ZMod 2)]
    (Γ →₀ MvPolynomial (Fin k₀) (ZMod 2))}
  {comp : Fin k → Fin r} {u : Fin k₀ → Fin k} {M : G → ℤ} {A : G → Fin r → ℚ}
  {δ : (G →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
    (G →₀ MvPolynomial (Fin k) (ZMod 2))}

/-- A filtered complex is a model of itself. -/
theorem IsPairModel.refl (h : Grid.IsFilteredComplex
      (fun i : Fin k₀ => Pi.single (comp₀ i) (1 : ℚ)) (maslovPiece M₀) (alexanderLevel comp₀ A₀)
      δ₀) :
    IsPairModel comp₀ M₀ A₀ δ₀ comp₀ id M₀ A₀ δ₀ := by
  refine ⟨fun _ => rfl, h, 0, 0, ?_⟩
  simp only [sub_zero]
  exact Grid.filteredQuasiIsomorphicAlong_id_iff.2 (Grid.FilteredQuasiIsomorphic.refl h)

/-- A model is carried along a comparison up to shifts. -/
theorem IsPairModel.trans_along [Finite G] {k' : ℕ} {comp' : Fin k' → Fin r} {u' : Fin k₀ → Fin k'}
    {M' : G' → ℤ} {A' : G' → Fin r → ℚ}
    {δ' : (G' →₀ MvPolynomial (Fin k') (ZMod 2)) →ₗ[MvPolynomial (Fin k') (ZMod 2)]
      (G' →₀ MvPolynomial (Fin k') (ZMod 2))}
    (hm : IsPairModel comp₀ M₀ A₀ δ₀ comp u M A δ) (hu' : ∀ i, comp' (u' i) = comp₀ i)
    (hC : Grid.IsFilteredComplex (fun i : Fin k' => Pi.single (comp' i) (1 : ℚ)) (maslovPiece M')
      (alexanderLevel comp' A') δ')
    {a' : ℤ} {b' : Fin r → ℚ}
    (h : Grid.FilteredQuasiIsomorphicAlong (fun i : Fin k₀ => Pi.single (comp₀ i) (1 : ℚ)) u u'
      (maslovPiece M) (alexanderLevel comp A) δ
      (maslovPiece fun x => M' x - a') (alexanderLevel comp' fun x => A' x - b') δ') :
    IsPairModel comp₀ M₀ A₀ δ₀ comp' u' M' A' δ' := by
  obtain ⟨hu, hB, a, b, h₁⟩ := hm
  have h₂ := filteredQuasiIsomorphicAlong_shift h a b
  rw [show (fun x => M' x - a' - a) = fun x => M' x - (a' + a) from funext fun x => by ring,
    show (fun x => A' x - b' - b) = fun x => A' x - (b' + b) from funext fun x => by abel] at h₂
  exact ⟨hu', hC, a' + a, b' + b, Grid.FilteredQuasiIsomorphicAlong.trans
    (g' := fun i => Pi.single (comp i) 1) (fun i => by rw [hu i])
    (isFilteredComplex_shift hB a b) h₁ h₂⟩

/-- **A filtered homotopy equivalence up to shifts** carries a model. -/
theorem IsPairModel.of_homotopyEquivalent [Finite G] [Finite G'] {M' : G' → ℤ}
    {A' : G' → Fin r → ℚ}
    {δ' : (G' →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin k) (ZMod 2))}
    (hm : IsPairModel comp₀ M₀ A₀ δ₀ comp u M A δ) {a' : ℤ} {b' : Fin r → ℚ}
    (h : FilteredHomotopyEquivalent (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ (maslovPiece fun x => M' x - a')
      (alexanderLevel comp fun x => A' x - b') δ') :
    IsPairModel comp₀ M₀ A₀ δ₀ comp u M' A' δ' := by
  obtain ⟨hX, hY, φ, ψ, H, H', f1, -, -, -, f2, g2, u2, v2, hφ, hψ, hH, hH'⟩ := h
  have hY' := isFilteredComplex_shift hY (-a') (-b')
  rw [show (fun x => M' x - a' - -a') = M' from funext fun x => by ring,
    show (fun x => A' x - b' - -b') = A' from funext fun x => by abel] at hY'
  refine hm.trans_along hm.1 hY' (a' := a') (b' := b') ?_
  refine (Grid.filteredQuasiIsomorphicAlong_id_iff.2
    (Grid.filteredQuasiIsomorphic_of_homotopyEquiv hX φ ψ H H' f1 f2
      (LinearMap.congr_fun hφ) g2 (LinearMap.congr_fun hψ) u2 v2 (LinearMap.congr_fun hH)
      (LinearMap.congr_fun hH'))).comp_renaming u fun i => by rw [hm.1 i]

section Chain

variable (Ok : ∀ k : ℕ, LinkPointed k → (Fin k → Fin r) → Prop)
  (Good : ∀ (k : ℕ) (P : LinkPointed k), AnalyticData P.D → P.Path → Prop)

/-- **Models along a chain.**  A diagram of the class models every diagram to which moves and free
stabilisations lead from it through admissible diagrams, the pairs going to distinct pairs. -/
theorem isPairModel_of_admissibleSteps (valid : ∀ k P comp, Ok k P comp → P.IsValid comp)
    (good : ∀ k P comp, Ok k P comp → ∃ A J, Good k P A J)
    (refl : ∀ k P comp, Ok k P comp →
      LinkPointed.AreEquivalentForGoodPaths comp (Good k) P P)
    (move : ∀ k (P Q : LinkPointed k) comp, Ok k P comp → P.IsMove Q →
      Q.D.IsAdmissible → Ok k Q comp ∧ LinkPointed.AreEquivalentForGoodPaths comp (Good k) P Q)
    (free : ∀ k (P : LinkPointed k) (i : Fin k) (Q : LinkPointed (k + 1)) comp, Ok k P comp →
      P.IsFreeStep i Q → Ok (k + 1) Q (Fin.snoc comp (comp i)) ∧
        ∀ A A' J J', Good k P A J → Good (k + 1) Q A' J' → ∀ M L,
          P.IsRelativeGrading comp M L → ∀ M' L',
          Q.IsRelativeGrading (Fin.snoc comp (comp i)) M' L' →
          ∃ (a : ℤ) (b : Fin r → ℚ), Grid.FilteredQuasiIsomorphicAlong
            (fun j : Fin k => Pi.single (comp j) (1 : ℚ)) id Fin.castSucc (maslovPiece M)
            (alexanderLevel comp L) (P.differential J) (maslovPiece fun x => M' x - a)
            (alexanderLevel (Fin.snoc comp (comp i)) fun x => L' x - b) (Q.differential J'))
    {P₀ : LinkPointed k₀} (hP₀ : Ok k₀ P₀ comp₀) {A₀ : AnalyticData P₀.D} {J₀ : P₀.Path}
    (hJ₀ : Good k₀ P₀ A₀ J₀) {M₀ : P₀.D.Generator → ℤ} {L₀ : P₀.D.Generator → Fin r → ℚ}
    (h₀ : P₀.IsRelativeGrading comp₀ M₀ L₀) {x : OnComponents r}
    (h : Relation.ReflTransGen IsAdmissibleStep ⟨k₀, P₀, comp₀⟩ x) :
    Ok x.1 x.2.1 x.2.2 ∧ ∃ u : Fin k₀ → Fin x.1, Function.Injective u ∧
      ∀ A J, Good x.1 x.2.1 A J → ∀ M L, x.2.1.IsRelativeGrading x.2.2 M L →
        IsPairModel comp₀ M₀ L₀ (P₀.differential J₀) x.2.2 u M L (x.2.1.differential J) := by
  induction h with
  | refl =>
    refine ⟨hP₀, id, Function.injective_id, fun A J hJ M L hML => ?_⟩
    have := P₀.D.finite_generator
    obtain ⟨a, b, e⟩ := refl k₀ P₀ comp₀ hP₀ A₀ A J₀ J hJ₀ hJ M₀ L₀ h₀ M L hML
    exact (IsPairModel.refl e.1).of_homotopyEquivalent e
  | @tail y z _ hstep ih =>
    obtain ⟨hy, u, hinj, hu⟩ := ih
    obtain ⟨hstep, hadm⟩ := hstep
    cases hstep with
    | @move k P Q comp hmove =>
      obtain ⟨hQ, heq⟩ := move k P Q comp hy hmove hadm
      obtain ⟨B, I, hI⟩ := good k P comp hy
      obtain ⟨M, L, hML⟩ := (valid k P comp hy).gradings
      refine ⟨hQ, u, hinj, fun A' J' hJ' M' L' hML' => ?_⟩
      have := P.D.finite_generator
      have := Q.D.finite_generator
      obtain ⟨a, b, e⟩ := heq B A' I J' hI hJ' M L hML M' L' hML'
      exact (hu B I hI M L hML).of_homotopyEquivalent e
    | @free k P i Q comp hfree =>
      obtain ⟨hQ, hal⟩ := free k P i Q comp hy hfree
      obtain ⟨B, I, hI⟩ := good k P comp hy
      obtain ⟨M, L, hML⟩ := (valid k P comp hy).gradings
      refine ⟨hQ, fun j => (u j).castSucc, (Fin.castSucc_injective k).comp hinj,
        fun A' J' hJ' M' L' hML' => ?_⟩
      have := P.D.finite_generator
      have := Q.D.finite_generator
      obtain ⟨a, b, e⟩ := hal B A' I J' hI hJ' M L hML M' L' hML'
      obtain ⟨a', b', e'⟩ := refl (k + 1) Q _ hQ A' A' J' J' hJ' hJ' M' L' hML' M' L' hML'
      have hm := hu B I hI M L hML
      refine hm.trans_along (fun j => ?_) e'.1
        (e.comp_renaming u fun j => congrArg (fun t => Pi.single t (1 : ℚ)) (hm.1 j))
      simpa using hm.1 j

end Chain

/-- **The complex of a renumbered diagram** is that of the diagram, the variables renamed. -/
theorem filteredQuasiIsomorphicAlong_renumber (P : LinkPointed k) (σ : Equiv.Perm (Fin k))
    {J : P.Path} {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin r → ℚ}
    (h : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) (P.differential J)) :
    Grid.FilteredQuasiIsomorphicAlong (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) id σ
      (maslovPiece M) (alexanderLevel comp A) (P.differential J) (maslovPiece M)
      (alexanderLevel (comp ∘ σ.symm) A) ((P.renumber σ).differential J) := by
  classical
  have := P.D.finite_generator
  let _ := Fintype.ofFinite P.D.Generator
  set Φ := renumbering (Equiv.refl P.D.Generator) σ with hΦ
  have hΦx : ∀ c x, Φ c x = rename σ (c x) := renumbering_apply (Equiv.refl _) σ
  have hd : ∀ c, Φ (P.differential J c) = (P.renumber σ).differential J (Φ c) := fun c => by
    ext x : 1
    rw [map_apply_eq_sum ((P.renumber σ).differential J), hΦx, map_apply_eq_sum (P.differential J),
      map_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [hΦx, P.differential_renumber σ J, map_mul]
  have hmon : ∀ c (R : P.D.Generator → (Fin k →₀ ℕ) → Prop),
      (∀ x, ∀ m ∈ (Φ c x).support, R x m) ↔
        ∀ x, ∀ m ∈ (c x).support, R x (Finsupp.mapDomain σ m) := fun c R => by
    refine ⟨fun h x m hm => h x _ ?_, fun h x m hm => ?_⟩
    · rw [hΦx, mem_support_iff, coeff_rename_mapDomain _ σ.injective]
      exact mem_support_iff.1 hm
    · rw [hΦx, mem_support_iff] at hm
      obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
      exact h x m₀ (mem_support_iff.2 h₀)
  have happly : ∀ (m : Fin k →₀ ℕ) i, Finsupp.mapDomain σ m (σ i) = m i := fun m i =>
    Finsupp.mapDomain_apply σ.injective m i
  have hgrade : ∀ d c, c ∈ maslovPiece M d → Φ c ∈ maslovPiece M d := fun d c => by
    rw [MinusLaws.mem_maslovPiece_iff, MinusLaws.mem_maslovPiece_iff,
      hmon c fun y m => M y - 2 * ∑ i, (m i : ℤ) = d]
    refine fun h x m hm => (congrArg (fun t : ℤ => M x - 2 * t) ?_).trans (h x m hm)
    rw [← Equiv.sum_comp σ]
    simp only [happly]
  have hlevel : ∀ s c, Φ c ∈ alexanderLevel (comp ∘ σ.symm) A s ↔ c ∈ alexanderLevel comp A s :=
    fun s c => by
    rw [MinusLaws.mem_alexanderLevel_iff, MinusLaws.mem_alexanderLevel_iff, hmon c fun y m => ∀ j,
      A y j - ∑ i ∈ Finset.univ.filter (fun i => (comp ∘ σ.symm) i = j), (m i : ℚ) ≤ s j]
    have hsum : ∀ (m : Fin k →₀ ℕ) j,
        ∑ i ∈ Finset.univ.filter (fun i => (comp ∘ σ.symm) i = j), (Finsupp.mapDomain σ m i : ℚ) =
          ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) := fun m j => by
      rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp σ]
      simp only [Function.comp_apply, σ.symm_apply_apply, happly]
    simp only [hsum]
  refine Grid.FilteredQuasiIsomorphicAlong.of_map h (fun _ => rfl) Φ.toAddMonoidHom
    (fun p c => ?_) hgrade (fun s c hc => (hlevel s c).2 hc) hd
    (fun s c _ _ ⟨b, hb, hdb⟩ => ⟨Φ.symm b, ?_, ?_⟩) fun s b hb hdb =>
      ⟨Φ.symm b, ?_, ?_, 0, zero_mem _, by simp⟩
  · ext x : 1
    simp [hΦx]
  · rwa [← hlevel, Φ.apply_symm_apply]
  · exact Φ.injective (by rw [hd, Φ.apply_symm_apply]; exact hdb)
  · rwa [← hlevel, Φ.apply_symm_apply]
  · exact Φ.injective (by rw [hd, Φ.apply_symm_apply, hdb, map_zero])

end ComparisonTheorems.LinkGrading
