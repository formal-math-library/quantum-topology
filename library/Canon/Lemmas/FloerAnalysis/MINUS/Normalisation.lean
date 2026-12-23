/-
Complexes that are equivalent up to shifts correspond.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.GradingTransfer
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence

/-!
# From equivalence up to shifts to corresponding complexes

An equivalence carries a top class in grading zero to one, and it keeps the ranks of the
associated graded homology at `U = 0` in every bidegree, so it carries the symmetry of the hat
homology.  Hence of two complexes that are equivalent up to shifts one has normalised gradings
when the other has, and for those the shifts are zero.

## Main results

* `FloerAnalysis.DoublyPointed.AreRelativelyEquivalent.areCorresponding`.
-/

open Set
open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace MinusLaws

variable {G G' : Type*} [Finite G] [Finite G'] {M : G → ℤ} {A : G → Fin 1 → ℚ} {M' : G' → ℤ}
  {A' : G' → Fin 1 → ℚ}
  {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
  {δ' : (G' →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin 1) (ZMod 2))}

omit [Finite G] [Finite G'] in
/-- An equivalence carries a cycle in degree zero that is no boundary, and the absence of such
classes above, to the other complex. -/
theorem topClass_of_equivalent
    (e : FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) δ (maslovPiece M') (alexanderLevel id A') δ')
    (htop : ∃ c ∈ maslovPiece M 0, δ c = 0 ∧ c ∉ LinearMap.range δ)
    (hpos : ∀ e, 0 < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ) :
    (∃ c ∈ maslovPiece M' 0, δ' c = 0 ∧ c ∉ LinearMap.range δ') ∧
      ∀ e, 0 < e → ∀ c ∈ maslovPiece M' e, δ' c = 0 → c ∈ LinearMap.range δ' := by
  obtain ⟨-, -, φ, ψ, H, H', f1, g1, -, -, -, -, -, -, hφd, hψd, hr, hr'⟩ := e
  have eψ : ∀ v, δ (ψ v) = ψ (δ' v) := fun v => (LinearMap.congr_fun hψd v).symm
  have eφ : ∀ v, δ' (φ v) = φ (δ v) := fun v => (LinearMap.congr_fun hφd v).symm
  refine ⟨?_, fun e he c hc hdc => ?_⟩
  · obtain ⟨c, hc, hdc, hno⟩ := htop
    refine ⟨φ c, f1 0 c hc, by rw [eφ, hdc, map_zero], ?_⟩
    rintro ⟨v, hv⟩
    refine hno ⟨ψ v - H c, ?_⟩
    have e2 : δ (H c) + H (δ c) = ψ (φ c) - c := LinearMap.congr_fun hr c
    rw [hdc, map_zero, add_zero] at e2
    rw [map_sub, eψ, hv, e2, sub_sub_cancel]
  · obtain ⟨v, hv⟩ := hpos e he (ψ c) (g1 e c hc) (by rw [eψ, hdc, map_zero])
    refine ⟨φ v - H' c, ?_⟩
    have e2 : δ' (H' c) + H' (δ' c) = φ (ψ c) - c := LinearMap.congr_fun hr' c
    rw [hdc, map_zero, add_zero] at e2
    rw [map_sub, eφ, hv, e2, sub_sub_cancel]

omit [Finite G] [Finite G'] in
/-- An equivalence is given by a chain map that is bijective on the associated graded homology
at `U = 0`. -/
theorem exists_map_of_equivalent
    (e : FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) δ (maslovPiece M') (alexanderLevel id A') δ') :
    ∃ f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (G' →₀ MvPolynomial (Fin 1) (ZMod 2)),
      f ∘ₗ δ = δ' ∘ₗ f ∧ (∀ e, ∀ c ∈ maslovPiece M e, f c ∈ maslovPiece M' e) ∧
      (∀ s, ∀ c ∈ alexanderLevel id A s, f c ∈ alexanderLevel id A' s) ∧
      ∃ hc : HS.sameLevel A A' (constantPart f) ∘ₗ HS.sameLevel A A (constantPart δ) =
          HS.sameLevel A' A' (constantPart δ') ∘ₗ HS.sameLevel A A' (constantPart f),
        Function.Bijective (homologyMap (HS.sameLevel A A' (constantPart f)) hc) := by
  obtain ⟨h, h', φ, ψ, H, H', f1, g1, -, -, f2, g2, u2, v2, hφd, hψd, hr, hr'⟩ := e
  have kd : ∀ x, ∀ y ∈ (constantPart δ (Finsupp.single x 1)).support, A y ≤ A x :=
    fun _ _ => level_le_of_mem_support_constantPart h.d_mem_level
  have kd' : ∀ x, ∀ y ∈ (constantPart δ' (Finsupp.single x 1)).support, A' y ≤ A' x :=
    fun _ _ => level_le_of_mem_support_constantPart h'.d_mem_level
  have kf : ∀ x, ∀ y ∈ (constantPart φ (Finsupp.single x 1)).support, A' y ≤ A x :=
    fun _ _ => level_le_of_mem_support_constantPart f2
  have kg : ∀ x, ∀ y ∈ (constantPart ψ (Finsupp.single x 1)).support, A y ≤ A' x :=
    fun _ _ => level_le_of_mem_support_constantPart g2
  have kh : ∀ x, ∀ y ∈ (constantPart H (Finsupp.single x 1)).support, A y ≤ A x :=
    fun _ _ => level_le_of_mem_support_constantPart u2
  have kh' : ∀ x, ∀ y ∈ (constantPart H' (Finsupp.single x 1)).support, A' y ≤ A' x :=
    fun _ _ => level_le_of_mem_support_constantPart v2
  have cf : HS.sameLevel A A' (constantPart φ) ∘ₗ HS.sameLevel A A (constantPart δ) =
      HS.sameLevel A' A' (constantPart δ') ∘ₗ HS.sameLevel A A' (constantPart φ) := by
    rw [← HS.sameLevel_comp kd kf, ← HS.sameLevel_comp kf kd', ← constantPart_comp,
      ← constantPart_comp, hφd]
  have cg : HS.sameLevel A' A (constantPart ψ) ∘ₗ HS.sameLevel A' A' (constantPart δ') =
      HS.sameLevel A A (constantPart δ) ∘ₗ HS.sameLevel A' A (constantPart ψ) := by
    rw [← HS.sameLevel_comp kd' kg, ← HS.sameLevel_comp kg kd, ← constantPart_comp,
      ← constantPart_comp, hψd]
  refine ⟨φ, hφd, f1, f2, cf, (homologyEquivOfHomotopic _ _ cf cg
    (HS.sameLevel A A (constantPart H)) (HS.sameLevel A' A' (constantPart H')) ?_ ?_).bijective⟩
  · rw [← HS.sameLevel_comp kh kd, ← HS.sameLevel_comp kd kh, ← HS.sameLevel_comp kf kg,
      HS.sameLevel, HS.sameLevel, HS.sameLevel, ← HS.projEntries_add, ← constantPart_comp,
      ← constantPart_comp, ← constantPart_comp, ← constantPart_add, hr, constantPart_sub,
      constantPart_id, HS.projEntries_sub]
    exact congrArg (_ - ·) (HS.sameLevel_id A)
  · rw [← HS.sameLevel_comp kh' kd', ← HS.sameLevel_comp kd' kh', ← HS.sameLevel_comp kg kf,
      HS.sameLevel, HS.sameLevel, HS.sameLevel, ← HS.projEntries_add, ← constantPart_comp,
      ← constantPart_comp, ← constantPart_comp, ← constantPart_add, hr', constantPart_sub,
      constantPart_id, HS.projEntries_sub]
    exact congrArg (_ - ·) (HS.sameLevel_id A')

omit [Finite G] in
/-- The entries of the associated graded differential at `U = 0` lower the grading by one and
keep the level. -/
theorem bidegree_of_sameLevel_ne_zero (hM : ∀ e, ∀ c ∈ maslovPiece M e, δ c ∈ maslovPiece M (e - 1))
    (x y : G) (h : HS.sameLevel A A (constantPart δ) (Finsupp.single x 1) y ≠ 0) :
    M y = M x - 1 ∧ A y = A x := by
  obtain ⟨e1, e2⟩ := HS.of_projEntries_ne_zero h
  exact ⟨(maslov_eq_of_mem_support_constantPart (a := -1)
    (fun e c hc => (sub_eq_add_neg e 1) ▸ hM e c hc) (Finsupp.mem_support_iff.2 e2)).trans
      (sub_eq_add_neg _ _).symm, e1⟩

omit [Finite G] [Finite G'] in
/-- An equivalence keeps the totals of the ranks of the associated graded homology at `U = 0`. -/
theorem finsum_finrank_eq_of_equivalent
    (e : FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) δ (maslovPiece M') (alexanderLevel id A') δ') (s : Fin 1 → ℚ) :
    ∑ᶠ k : ℤ, Module.finrank (ZMod 2)
        (bigradedHomology (HS.sameLevel A A (constantPart δ)) M A k s) =
      ∑ᶠ k : ℤ, Module.finrank (ZMod 2)
        (bigradedHomology (HS.sameLevel A' A' (constantPart δ')) M' A' k s) := by
  have h := e.1
  have h' := e.2.1
  obtain ⟨f, -, f1, -, hc, hbij⟩ := exists_map_of_equivalent e
  refine (finsum_finrank_eq_of_bijective (a := 0) (b := (0 : Fin 1 → ℚ))
    (bidegree_of_sameLevel_ne_zero h.d_mem_grade) (bidegree_of_sameLevel_ne_zero h'.d_mem_grade)
    (fun x y hxy => ?_) hc hbij s).trans ?_
  · obtain ⟨e1, e2⟩ := HS.of_projEntries_ne_zero hxy
    exact ⟨maslov_eq_of_mem_support_constantPart (a := 0)
      (fun e c hc => (add_zero e).symm ▸ f1 e c hc) (Finsupp.mem_support_iff.2 e2),
      by rw [e1, add_zero]⟩
  · rw [add_zero]

end MinusLaws

namespace DoublyPointed

variable {P Q : DoublyPointed} {J : P.Path} {J' : Q.Path}

/-- For relative gradings the hat differential off both basepoints is the associated graded of the
minus differential at `U = 0`. -/
theorem hatFloerDifferential_eq_sameLevel (hz : P.z ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin 1 → ℚ} (hg : P.IsRelativeGrading M A) :
    hatFloerDifferential SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper)
        (fun _ : Fin 1 => P.D.w P.m) (fun _ : Fin 1 => P.z) J =
      HS.sameLevel A A (constantPart (P.differential J)) := by
  classical
  have : Finite P.D.Generator := P.D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := ‹Finite P.D.Generator›
  refine Counts.ext_entries fun x y => ?_
  refine (Grid.hatFloerDifferential_wz_apply hg.2 hz x y).trans
    (Eq.trans ?_ (HS.projEntries_apply _ _ x y).symm)
  have key : hatFloerDifferential SymmetricProductSpace.mk (range ∘ P.D.lower)
      (range ∘ P.D.upper) (fun _ : Fin 1 => P.D.w P.m) (fun _ : Fin 1 => P.D.w P.m) J
        (Finsupp.single x 1) y = constantPart (P.differential J) (Finsupp.single x 1) y := by
    refine Eq.trans ?_ (DFunLike.congr_fun (constantPart_single (P.differential J) x) y).symm
    change _ = MvPolynomial.constantCoeff (P.differential J (Finsupp.single x 1) y)
    rw [MvPolynomial.constantCoeff_eq]
    exact (HatDifferential.single_apply (q := SymmetricProductSpace.mk)
      (w := fun _ : Fin 1 => P.D.w P.m) x y).trans (Grid.coeff_minusDifferential hg.1 x y 0).symm
  by_cases e : A x 0 = A y 0
  · rw [if_pos e, if_pos (funext fun j => by rw [Subsingleton.elim j 0, e])]
    exact key
  · rw [if_neg e, if_neg fun h => e (congrFun h 0).symm]

/-- Normalised gradings pass along an equivalence of relative gradings. -/
theorem isKnotGrading_of_equivalent
    (hzP : P.z ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hzQ : Q.z ∈ offCurves (range ∘ Q.D.lower) (range ∘ Q.D.upper))
    {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin 1 → ℚ} (hg : P.IsKnotGrading J M A)
    {M' : Q.D.Generator → ℤ} {A' : Q.D.Generator → Fin 1 → ℚ} (hg' : Q.IsRelativeGrading M' A')
    (e : FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) (P.differential J) (maslovPiece M') (alexanderLevel id A')
      (Q.differential J')) :
    Q.IsKnotGrading J' M' A' := by
  obtain ⟨htop, hpos⟩ := MinusLaws.topClass_of_equivalent e hg.2.2.1 hg.2.2.2.1
  refine ⟨hg'.1, hg'.2, htop, hpos, fun s => ?_⟩
  have hs := hg.2.2.2.2 s
  rw [hatFloerDifferential_eq_sameLevel hzP hg.isRelativeGrading] at hs
  rw [hatFloerDifferential_eq_sameLevel hzQ hg']
  exact (MinusLaws.finsum_finrank_eq_of_equivalent e s).symm.trans
    (hs.trans (MinusLaws.finsum_finrank_eq_of_equivalent e (alexanderReflection id s)))

/-- The symmetry of the hat homology in the form of the minus complex at `U = 0`. -/
theorem IsKnotGrading.finsum_finrank_neg
    (hz : P.z ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin 1 → ℚ} (hg : P.IsKnotGrading J M A)
    (s : Fin 1 → ℚ) :
    ∑ᶠ k : ℤ, Module.finrank (ZMod 2)
        (bigradedHomology (HS.sameLevel A A (constantPart (P.differential J))) M A k (-s)) =
      ∑ᶠ k : ℤ, Module.finrank (ZMod 2)
        (bigradedHomology (HS.sameLevel A A (constantPart (P.differential J))) M A k s) := by
  have h := hg.2.2.2.2 s
  rw [show alexanderReflection (id : Fin 1 → Fin 1) s = -s from funext fun j => by
    simp [alexanderReflection, Subsingleton.elim j 0, Finset.filter_true_of_mem]] at h
  rw [← hatFloerDifferential_eq_sameLevel hz hg.isRelativeGrading]
  exact h.symm

/-- **Equivalence up to shifts gives corresponding complexes.** -/
theorem AreRelativelyEquivalent.areCorresponding (h : P.AreRelativelyEquivalent J Q J')
    (hP : ∃ M A, P.IsRelativeGrading M A) (hQ : ∃ M A, Q.IsRelativeGrading M A)
    (hzP : P.z ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))
    (hzQ : Q.z ∈ offCurves (range ∘ Q.D.lower) (range ∘ Q.D.upper)) :
    P.AreCorresponding J Q J' := by
  refine ⟨⟨fun ⟨M, A, hg⟩ => ?_, fun ⟨M', A', hg'⟩ => ?_⟩, fun M A M' A' hg hg' => ?_⟩
  · obtain ⟨M', A', hg'⟩ := hQ
    obtain ⟨a, b, e⟩ := h M A hg.isRelativeGrading M' A' hg'
    exact ⟨_, _, isKnotGrading_of_equivalent hzP hzQ hg (hg'.shift a b) e⟩
  · obtain ⟨M, A, hg⟩ := hP
    obtain ⟨a, b, e⟩ := h.symm M' A' hg'.isRelativeGrading M A hg
    exact ⟨_, _, isKnotGrading_of_equivalent hzQ hzP hg' (hg.shift a b) e⟩
  obtain ⟨a, b, e⟩ := h M A hg.isRelativeGrading M' A' hg'.isRelativeGrading
  have := P.D.finite_generator
  have := Q.D.finite_generator
  have := Fintype.ofFinite P.D.Generator
  have := Fintype.ofFinite Q.D.Generator
  have hc' := isFilteredComplex_shift (comp := (id : Fin 1 → Fin 1)) e.2.1 (-a) (-b)
  beta_reduce at hc'
  rw [show (fun x => M' x - a - -a) = M' from funext fun x => by ring,
    show (fun x => A' x - b - -b) = A' from funext fun x => by abel] at hc'
  obtain ⟨f, hf, f1, f2, hbij⟩ := MinusLaws.exists_map_of_equivalent e
  rw [show (fun x => A' x - b) = fun x j => A' x j - b 0 from funext fun x => funext fun j => by
    rw [Subsingleton.elim j 0, Pi.sub_apply]] at hbij
  refine (MinusLaws.filteredHomotopyEquivalent_of_normalised e.1 hc' hg.2.2.1 hg.2.2.2.1
    (hg.finsum_finrank_neg hzP) hg'.2.2.1 hg'.2.2.2.1 (hg'.finsum_finrank_neg hzQ) f hf a (b 0)
    (fun x y m hm => ?_) hbij).2.2
  have h1 := MinusLaws.mem_maslovPiece_iff.1 (f1 _ _ (single_mem_maslovPiece x)) y m hm
  have h2 := MinusLaws.mem_alexanderLevel_iff.1 (f2 _ _ (single_mem_alexanderLevel x)) y m hm 0
  simp only [Fin.sum_univ_one, id_eq, Finset.sum_filter, if_true, Pi.sub_apply] at h1 h2
  exact ⟨by linarith, by linarith⟩

end DoublyPointed

end FloerAnalysis
