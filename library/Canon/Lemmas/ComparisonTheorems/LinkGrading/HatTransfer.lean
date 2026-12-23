/-
The hat homology of a model of the grid complex, with any number of variables on a component.
-/
import Canon.Lemmas.FloerAnalysis.LINK.HatTransfer

/-!
# Hat homology through a filtered quasi-isomorphism, with several pairs on a component

Let a free complex over `F₂[U_1, …, U_k]` on finitely many bigraded generators be quasi-isomorphic
as a filtered complex to the grid complex of a grid diagram, the variable `i` acting as that of
the column `u i`, where `u` is injective.  Then the homology of its entries of constant coefficient
that keep the multi-grading is in every bidegree the grid homology with the variables of the
columns `u i` zero (Manolescu, Ozsváth, Szabó and Thurston, Section 2).

## Main results

* `ComparisonTheorems.LinkGrading.nonempty_quotientHomology_addEquiv_bigradedHomology`: the free complex
  modulo its variables and lower levels.
* `ComparisonTheorems.LinkGrading.nonempty_bigradedHomology_linearEquiv_gridHomology`: the comparison.
-/

noncomputable section

namespace ComparisonTheorems.LinkGrading

open FloerAnalysis FloerAnalysis.Link HeegaardFloer MvPolynomial

/-- A free complex with any number of variables on a component, modulo all variables and lower
levels, has the bigraded homology of the entries of constant coefficient that keep the
multi-grading. -/
theorem nonempty_quotientHomology_addEquiv_bigradedHomology {Γ : Type*} {k r : ℕ} {ι : Type}
    [DecidableEq ι] (c : Fin r ≃ ι) (comp : Fin k → Fin r) (M : Γ → ℤ) (A : Γ → Fin r → ℚ)
    {d : (Γ →₀ MvPolynomial (Fin k) (ZMod 2)) →+ (Γ →₀ MvPolynomial (Fin k) (ZMod 2))}
    (dhat : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2))
    (hhat : ∀ x y, dhat (Finsupp.single x 1) y =
      if A x = A y then constantCoeff (d (Finsupp.single x 1) y) else 0)
    (ops : List (Fin k ⊕ ι)) (hops : ∀ ω, ω ∈ ops) {ε : ι → ℚ} (hε : ∀ j, 0 < ε j)
    {g : Fin k → ι → ℚ} (hg : ∀ i, g i = Pi.single (c (comp i)) 1)
    (hX : IsOperatorComplex (degreeShift ι) (levelShift g ε)
      (monomialPiece M (fun i => c (comp i)) fun x j => A x (c.symm j)) d (monomialOp id))
    (s : ι → ℚ) (hwin : ∀ (x : Γ) j (z : ℤ), A x (c.symm j) + z ≤ s j →
      s j - ε j < A x (c.symm j) + z → A x (c.symm j) + z = s j) (e : ℤ) :
    Nonempty (quotientHomology (degreeShift ι)
        (monomialPiece M (fun i => c (comp i)) fun x j => A x (c.symm j))
        (modPart (levelShift g ε) (monomialPiece M (fun i => c (comp i)) fun x j => A x (c.symm j))
          (monomialOp id) ops) d (e, s) ≃+
      bigradedHomology dhat M A e (s ∘ c)) := by
  classical
  set A' : Γ → ι → ℚ := fun x j => A x (c.symm j) with hA'
  set comp' : Fin k → ι := fun i => c (comp i) with hcomp'
  let ρ : (Γ →₀ MvPolynomial (Fin k) (ZMod 2)) →+ (Γ →₀ ZMod 2) :=
    Finsupp.mapRange.addMonoidHom (constantCoeff (R := ZMod 2) (σ := Fin k)).toAddMonoidHom
  have hρapp : ∀ v y, ρ v y = constantCoeff (v y) := fun v y => rfl
  have hlvl : ∀ x (j : ι), monomialLevel comp' A' x 0 j = A' x j := fun x j => by
    simp [monomialLevel]
  have hlev : ∀ x, monomialLevel comp' A' x 0 = s ↔ A x = s ∘ c := fun x => by
    rw [show monomialLevel comp' A' x 0 = A x ∘ c.symm from funext (hlvl x),
      Equiv.comp_symm_eq]
  have hleft : ∀ i : ℤ × (ι → ℚ), i.2 = s → ∀ x m, (IsLeft M comp' A' id ε ops i x m ↔
      m = 0 ∧ M x = i.1 ∧ A x = s ∘ c) := fun i hi x m => by
    rw [isLeft_iff hops hε (hi ▸ hwin)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain rfl : m = 0 := Finsupp.ext h1
      exact ⟨rfl, by simpa using h2, (hlev x).1 (h3.trans hi)⟩
    · rintro ⟨rfl, h2, h3⟩
      exact ⟨fun _ => rfl, by simpa using h2, hi ▸ (hlev x).2 h3⟩
  let T : ℤ × (ι → ℚ) → AddSubgroup (Γ →₀ ZMod 2) :=
    fun i => (bigradedPiece M A i.1 (s ∘ c)).toAddSubgroup
  have hT : ∀ i : ℤ × (ι → ℚ), i.2 = s →
      (monomialSpan (IsLeft M comp' A' id ε ops i)).map ρ = T i := fun i hi => by
    ext v
    constructor
    · rintro ⟨v, hv, rfl⟩ y hy
      have h1 : coeff 0 (v y) ≠ 0 := by
        simpa [hρapp, constantCoeff_eq] using Finsupp.mem_support_iff.1 hy
      exact ((hleft i hi y 0).1 (hv y 0 h1)).2
    · intro hv
      have hv' : v ∈ bigradedPiece M A i.1 (s ∘ c) := hv
      refine ⟨Finsupp.mapRange C (map_zero C) v, fun y m hm => ?_, Finsupp.ext fun y => ?_⟩
      · rw [Finsupp.mapRange_apply, coeff_C] at hm
        split_ifs at hm with h0
        · exact (hleft i hi y m).2 ⟨h0.symm, hv' (Finsupp.mem_support_iff.2 hm)⟩
        · exact absurd rfl hm
      · simp [hρapp]
  have hρ : ∀ i : ℤ × (ι → ℚ), i.2 = s →
      ∀ v ∈ monomialSpan (IsLeft M comp' A' id ε ops i), ρ v = 0 → v = 0 := fun i hi v hv h => by
    ext y m
    by_contra hne
    obtain ⟨rfl, -⟩ := (hleft i hi y m).1 (hv y m hne)
    exact hne (by simpa [hρapp, constantCoeff_eq] using DFunLike.congr_fun h y)
  have hdrop : ∀ x y, constantCoeff (d (Finsupp.single x 1) y) ≠ 0 → M y = M x - 1 := by
    intro x y hne
    have hx : Finsupp.single x (1 : MvPolynomial (Fin k) (ZMod 2)) ∈
        monomialPiece M comp' A' ((M x - 1, A' x) + degreeShift ι) := fun y' m hm => by
      rw [Finsupp.single_apply] at hm
      split_ifs at hm with hy
      · subst hy
        rw [coeff_one] at hm
        split_ifs at hm with h0
        · subst h0
          exact ⟨by simp, fun j => by simp [hlvl]⟩
        · exact absurd rfl hm
      · simp at hm
    have := (hX.d_mem _ _ hx y 0 (by simpa [constantCoeff_eq] using hne)).1
    simpa using this
  have hsingle : ∀ i x m, i.2 = s → IsLeft M comp' A' id ε ops (i + degreeShift ι) x m →
      ρ (monomialFilter (IsLeft M comp' A' id ε ops i) (d (Finsupp.single x (monomial m 1)))) =
        dhat.toAddMonoidHom (ρ (Finsupp.single x (monomial m 1))) := fun i x m hi hxm => by
    obtain ⟨rfl, hM, hA⟩ := (hleft _ (by simp [hi]) x m).1 hxm
    have hρx : ρ (Finsupp.single x (monomial (0 : Fin k →₀ ℕ) 1)) = Finsupp.single x 1 := by
      simp [ρ]
    rw [hρx]
    ext y
    change constantCoeff (monomialFilter _ _ y) = dhat (Finsupp.single x 1) y
    rw [hhat, constantCoeff_eq, coeff_monomialFilter, hleft i hi]
    rw [show monomial (0 : Fin k →₀ ℕ) (1 : ZMod 2) = 1 from rfl]
    by_cases h0 : constantCoeff (d (Finsupp.single x 1) y) = 0
    · simp [constantCoeff_eq] at h0
      simp [h0]
    have hMy := hdrop x y h0
    simp only [Prod.fst_add, true_and, hA, eq_comm (a := s ∘ c)] at hM ⊢
    exact if_congr ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩ rfl rfl
  obtain ⟨E⟩ := nonempty_quotientHomology_addEquiv_of_monomial (comp := comp') (u := id) hg
    (fun j => (hε j).le) hX ops ρ T s hT hρ hsingle e
  obtain ⟨F⟩ := nonempty_quotient_addEquiv_submodule (k := ZMod 2)
    (S := T (e, s) ⊓ dhat.toAddMonoidHom.ker)
    (T := (T ((e, s) + degreeShift ι)).map dhat.toAddMonoidHom)
    (P := bigradedPiece M A e (s ∘ c) ⊓ LinearMap.ker dhat)
    (N := (bigradedPiece M A (e + 1) (s ∘ c)).map dhat)
    (fun v => Iff.rfl) (fun v => by simp [T])
  exact ⟨E.trans F⟩

variable {n k r : ℕ} (G : Grid.Diagram n) {u : Fin k → Fin n} {comp : Fin k → Fin r}
  (c : Fin r ≃ G.Component) {Γ : Type} [Finite Γ] (M : Γ → ℤ) (A : Γ → Fin r → ℚ)
  {d : (Γ →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
    (Γ →₀ MvPolynomial (Fin k) (ZMod 2))}

/-- **The hat homology of a model of the grid complex** is in every bidegree the grid homology
with the variables of the chosen columns zero. -/
theorem nonempty_bigradedHomology_linearEquiv_gridHomology (hu : Function.Injective u)
    (hc : ∀ i, c (comp i) = G.comp (u i))
    (dhat : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2))
    (hhat : ∀ x y, dhat (Finsupp.single x 1) y =
      if A x = A y then constantCoeff (d (Finsupp.single x 1) y) else 0)
    (hY : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (G.comp (u i)) (1 : ℚ))
      (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (c j)) d)
    (h : letI := (MvPolynomial.rename u : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2]
        MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
      Grid.FilteredQuasiIsomorphic (fun i : Fin k => Pi.single (G.comp (u i)) (1 : ℚ))
        (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
        (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
          (MvPolynomial (Fin k) (ZMod 2)))
        ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
          (MvPolynomial (Fin k) (ZMod 2)))
        (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (c j)) d)
    (e : ℤ) (s : G.Component → ℚ) :
    Nonempty (bigradedHomology dhat M A e (fun j => s (c j)) ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) (fun _ => 1) (Finset.univ.image u) e s) := by
  classical
  let := (MvPolynomial.rename u : MvPolynomial (Fin k) (ZMod 2) →ₐ[ZMod 2]
    MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
  obtain ⟨ε, hε, hwin⟩ := exists_levelStep
    (fun (x : Γ ⊕ Equiv.Perm (Fin n)) j =>
      x.elim (fun y => A y (c.symm j)) (fun y => G.alexander y j)) s
  set g : Fin k → G.Component → ℚ := fun i => Pi.single (G.comp (u i)) 1 with hgdef
  have hg : ∀ i, g i = Pi.single (c (comp i)) 1 := fun i => by rw [hc]
  have hεle : ∀ j, 0 ≤ ε j := fun j => (hε j).le
  have hG := isFilteredComplex_gridComplex_along G u
  set ops := (Finset.univ : Finset (Fin k ⊕ G.Component)).toList
  have hops : ∀ ω, ω ∈ ops := fun ω => Finset.mem_toList.2 (Finset.mem_univ ω)
  have hnd : ops.Nodup := Finset.nodup_toList _
  have hA : indexedLevel (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
      (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
        (MvPolynomial (Fin k) (ZMod 2))) = monomialPiece G.maslov G.comp G.alexander := by
    funext i
    ext v
    change v ∈ G.alexanderFiltration (ZMod 2) i.2 ∧ v ∈ G.maslovPiece (ZMod 2) i.1 ↔
      ∀ x m, coeff m (v x) ≠ 0 → InPiece G.maslov G.comp G.alexander i x m
    rw [G.mem_alexanderFiltration_iff, G.mem_maslovPiece_iff]
    simp only [← mem_support_iff]
    exact ⟨fun h x m hm => ⟨h.2 x m hm, h.1 x m hm⟩,
      fun h => ⟨fun x m hm => (h x m hm).2, fun x m hm => (h x m hm).1⟩⟩
  have hAop : levelOp (Fin k) G.Component (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) =
      monomialOp u := by
    funext ω
    rcases ω with i | j
    · refine AddMonoidHom.ext fun v => ?_
      change (X i : MvPolynomial (Fin k) (ZMod 2)) • v = _
      rw [← IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) (ZMod 2))
        (X i : MvPolynomial (Fin k) (ZMod 2)) v,
        show algebraMap (MvPolynomial (Fin k) (ZMod 2)) (MvPolynomial (Fin n) (ZMod 2)) (X i) =
          X (u i) from rename_X u i]
      rfl
    · rfl
  have hB : indexedLevel (maslovPiece M) (fun s => alexanderLevel comp A fun j => s (c j)) =
      monomialPiece M (fun i => c (comp i)) fun x j => A x (c.symm j) := by
    funext i
    ext v
    change v ∈ alexanderLevel comp A (fun j => i.2 (c j)) ∧ v ∈ maslovPiece M i.1 ↔
      ∀ x m, coeff m (v x) ≠ 0 →
        InPiece M (fun i => c (comp i)) (fun x j => A x (c.symm j)) i x m
    rw [FloerAnalysis.MinusLaws.mem_alexanderLevel_iff, FloerAnalysis.MinusLaws.mem_maslovPiece_iff]
    simp only [← mem_support_iff]
    have key : ∀ x m j, monomialLevel (fun i => c (comp i)) (fun x j => A x (c.symm j)) x m (c j) =
        A x j - ∑ t ∈ Finset.univ.filter (fun t => comp t = j), (m t : ℚ) := fun x m j => by
      simp [monomialLevel]
    refine ⟨fun h x m hm => ⟨h.2 x m hm, fun j => ?_⟩,
      fun h => ⟨fun x m hm j => ?_, fun x m hm => (h x m hm).1⟩⟩
    · obtain ⟨j, rfl⟩ := c.surjective j
      rw [key]
      exact h.1 x m hm j
    · rw [← key]
      exact (h x m hm).2 (c j)
  have hBop : levelOp (Fin k) G.Component (Γ →₀ MvPolynomial (Fin k) (ZMod 2)) = monomialOp id := by
    funext ω
    rcases ω with i | j <;> rfl
  have hXA := isOperatorComplex_of_isFilteredComplex hG hεle
  have hXB := isOperatorComplex_of_isFilteredComplex hY hεle
  rw [hA, hAop] at hXA
  rw [hB, hBop] at hXB
  have hregA : IsRegularList (levelShift g ε) (monomialPiece G.maslov G.comp G.alexander)
      (monomialOp u) ops := isRegularList_monomialOp (fun _ => rfl) hεle hu ops hnd
  have hregB : IsRegularList (levelShift g ε)
      (monomialPiece M (fun i => c (comp i)) fun x j => A x (c.symm j)) (monomialOp id) ops :=
    isRegularList_monomialOp (comp := fun i => c (comp i)) hg hεle Function.injective_id ops hnd
  rw [← hA, ← hAop] at hregA
  rw [← hB, ← hBop] at hregB
  obtain ⟨E⟩ := nonempty_quotientHomology_addEquiv_of_filteredQuasiIsomorphic hG hY h hεle ops
    hregA hregB (e, s)
  rw [hA, hAop, hB, hBop] at E
  have hdiff : ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
      (MvPolynomial (Fin k) (ZMod 2))).toAddMonoidHom =
        (G.differential (ZMod 2) fun _ => 1).toAddMonoidHom := by
    rw [Grid.Diagram.gridDifferential,
      if_pos (show Grid.IsSignFunction (ZMod 2) (fun _ => (1 : ℤˣ)) from Or.inl rfl)]
    rfl
  rw [hdiff] at E hXA
  obtain ⟨P⟩ := nonempty_quotientHomology_addEquiv_gridHomology G u ops hops hε
    (g := g) (fun _ => rfl) hXA s (fun x j z => hwin (.inr x) j z) e
  obtain ⟨Q⟩ := nonempty_quotientHomology_addEquiv_bigradedHomology c comp M A dhat hhat ops hops hε
    (g := g) hg hXB s (fun x j z => hwin (.inl x) j z) e
  let T := (Q.symm.trans (E.symm.trans P))
  exact ⟨{ T with map_smul' := fun a x => ZMod.map_smul T a x }⟩

end ComparisonTheorems.LinkGrading
