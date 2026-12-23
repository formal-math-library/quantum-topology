/-
Filtered chain homotopy equivalence over a polynomial ring, and its reduction at zero variables.
-/
import Canon.FloerAnalysis.FilteredHomotopy
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.ALG.FilteredEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.RelativeGradingLaws
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Filtered chain homotopy types over `F₂[U]`

## Main results

* `FloerAnalysis.FilteredHomotopyEquivalent.refl`, `.symm`, `.trans`, `.of_linearEquiv`: the laws.
* `FloerAnalysis.FilteredHomotopyEquivalent.of_generatorEquiv`: relabelling the generators of
  complexes of free modules.
* `FloerAnalysis.constantPart f`: the map that `f` induces when every variable is set to zero.
* `FloerAnalysis.FilteredHomotopyEquivalent.constantPart`: setting the variables to zero turns an
  equivalence of minus complexes into one of hat complexes.
* `FloerAnalysis.constantPart_minusDifferential`: the minus differential gives the hat one.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

open HeegaardFloer

namespace FilteredHomotopyEquivalent

universe u w w'

variable {k : Type u} [CommRing k] {σ : Type w} {ι : Type w'} {g : σ → ι → ℚ}
  {A B C : Type*} [AddCommGroup A] [Module (MvPolynomial σ k) A]
  [AddCommGroup B] [Module (MvPolynomial σ k) B] [AddCommGroup C] [Module (MvPolynomial σ k) C]
  {gA : ℤ → AddSubgroup A} {lA : (ι → ℚ) → Submodule (MvPolynomial σ k) A}
  {dA : A →ₗ[MvPolynomial σ k] A} {gB : ℤ → AddSubgroup B}
  {lB : (ι → ℚ) → Submodule (MvPolynomial σ k) B} {dB : B →ₗ[MvPolynomial σ k] B}
  {gC : ℤ → AddSubgroup C} {lC : (ι → ℚ) → Submodule (MvPolynomial σ k) C}
  {dC : C →ₗ[MvPolynomial σ k] C}

/-- Every filtered complex is equivalent to itself. -/
theorem refl (h : Grid.IsFilteredComplex g gA lA dA) :
    FilteredHomotopyEquivalent g gA lA dA gA lA dA :=
  ⟨h, h, LinearMap.id, LinearMap.id, 0, 0, fun _ _ h => h, fun _ _ h => h,
    fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, fun _ _ h => h, fun _ _ h => h,
    fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _, rfl, rfl,
    LinearMap.ext fun a => by simp, LinearMap.ext fun a => by simp⟩

/-- The relation is symmetric. -/
theorem symm (e : FilteredHomotopyEquivalent g gA lA dA gB lB dB) :
    FilteredHomotopyEquivalent g gB lB dB gA lA dA := by
  obtain ⟨h1, h2, φ, ψ, H, H', f1, g1, u1, v1, f2, g2, u2, v2, fd, gd, r, r'⟩ := e
  exact ⟨h2, h1, ψ, φ, H', H, g1, f1, v1, u1, g2, f2, v2, u2, gd, fd, r', r⟩

/-- The relation is transitive. -/
theorem trans (e : FilteredHomotopyEquivalent g gA lA dA gB lB dB)
    (e' : FilteredHomotopyEquivalent g gB lB dB gC lC dC) :
    FilteredHomotopyEquivalent g gA lA dA gC lC dC := by
  obtain ⟨h1, -, f, g, h, h', f1, g1, u1, u1', f2, g2, u2, u2', fd, gd, r, r'⟩ := e
  obtain ⟨-, h3, p, q, k, k', p1, q1, v1, v1', p2, q2, v2, v2', pd, qd, s, s'⟩ := e'
  refine ⟨h1, h3, p ∘ₗ f, g ∘ₗ q, h + g ∘ₗ k ∘ₗ f, k' + p ∘ₗ h' ∘ₗ q,
    fun e a ha => p1 e _ (f1 e a ha), fun e c hc => g1 e _ (q1 e c hc),
    fun e a ha => add_mem (u1 e a ha) (g1 _ _ (v1 e _ (f1 e a ha))),
    fun e c hc => add_mem (v1' e c hc) (p1 _ _ (u1' e _ (q1 e c hc))),
    fun t a ha => p2 t _ (f2 t a ha), fun t c hc => g2 t _ (q2 t c hc),
    fun t a ha => add_mem (u2 t a ha) (g2 _ _ (v2 t _ (f2 t a ha))),
    fun t c hc => add_mem (v2' t c hc) (p2 _ _ (u2' t _ (q2 t c hc))), ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_assoc, fd, ← LinearMap.comp_assoc, pd, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, qd, ← LinearMap.comp_assoc, gd, LinearMap.comp_assoc]
  · refine LinearMap.ext fun a => ?_
    have hr := LinearMap.congr_fun r a
    have hs := congrArg g (LinearMap.congr_fun s (f a))
    have hfa := LinearMap.congr_fun fd a
    have hgk := LinearMap.congr_fun gd (k (f a))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, map_sub] at hr hs hfa hgk ⊢
    rw [← hfa, hgk] at hs
    calc _ = (dA (h a) + h (dA a)) + (dA (g (k (f a))) + g (k (f (dA a)))) := by abel
      _ = (g (f a) - a) + (g (q (p (f a))) - g (f a)) := by rw [hr, hs]
      _ = _ := by abel
  · refine LinearMap.ext fun c => ?_
    have hr := congrArg p (LinearMap.congr_fun r' (q c))
    have hs := LinearMap.congr_fun s' c
    have hqc := LinearMap.congr_fun qd c
    have hpk := LinearMap.congr_fun pd (h' (q c))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, map_sub] at hr hs hqc hpk ⊢
    rw [← hqc, hpk] at hr
    calc _ = (dC (k' c) + k' (dC c)) + (dC (p (h' (q c))) + p (h' (q (dC c)))) := by abel
      _ = (p (q c) - c) + (p (f (g (q c))) - p (q c)) := by rw [hr, hs]
      _ = _ := by abel

/-- A linear isomorphism that commutes with the differentials and carries degrees and levels into
each other in both directions gives an equivalence. -/
theorem of_linearEquiv (hA : Grid.IsFilteredComplex g gA lA dA)
    (hB : Grid.IsFilteredComplex g gB lB dB) (e : A ≃ₗ[MvPolynomial σ k] B)
    (hg : ∀ j, ∀ a ∈ gA j, e a ∈ gB j) (hg' : ∀ j, ∀ b ∈ gB j, e.symm b ∈ gA j)
    (hl : ∀ t, ∀ a ∈ lA t, e a ∈ lB t) (hl' : ∀ t, ∀ b ∈ lB t, e.symm b ∈ lA t)
    (hd : ∀ a, e (dA a) = dB (e a)) :
    FilteredHomotopyEquivalent g gA lA dA gB lB dB :=
  ⟨hA, hB, e.toLinearMap, e.symm.toLinearMap, 0, 0, hg, hg', fun _ _ _ => zero_mem _,
    fun _ _ _ => zero_mem _, hl, hl', fun _ _ _ => zero_mem _, fun _ _ _ => zero_mem _,
    LinearMap.ext hd, LinearMap.ext fun b => e.injective (by simp [hd]),
    LinearMap.ext fun a => by simp, LinearMap.ext fun b => by simp⟩

end FilteredHomotopyEquivalent

variable {l : ℕ} {ι : Type*} [DecidableEq ι] {comp : Fin l → ι} {G G' G'' : Type*}
  {M : G → ℤ} {A : G → ι → ℚ} {M' : G' → ℤ} {A' : G' → ι → ℚ}

/-- A relabelling of generators carries the Maslov pieces into each other. -/
theorem mapDomain_mem_maslovPiece (τ : G → G') (hM : ∀ x, M' (τ x) = M x) {e : ℤ}
    {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} (hc : c ∈ maslovPiece M e) :
    Finsupp.mapDomain τ c ∈ maslovPiece M' e := by
  induction hc using AddSubgroup.closure_induction with
  | mem c hc =>
    obtain ⟨x, m, hm, rfl⟩ := hc
    rw [Finsupp.mapDomain_single]
    exact AddSubgroup.subset_closure ⟨τ x, m, by rw [hM, hm], rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [Finsupp.mapDomain_add]; exact add_mem ha hb
  | neg a _ ha =>
    change Finsupp.mapDomain.addMonoidHom τ (-a) ∈ _
    rw [map_neg]
    exact neg_mem ha

/-- A relabelling of generators carries the Alexander levels into each other. -/
theorem mapDomain_mem_alexanderLevel (τ : G → G') (hA : ∀ x, A' (τ x) = A x) {s : ι → ℚ}
    {c : G →₀ MvPolynomial (Fin l) (ZMod 2)} (hc : c ∈ alexanderLevel comp A s) :
    Finsupp.mapDomain τ c ∈ alexanderLevel comp A' s := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨x, m, hm, rfl⟩ := hc
    rw [Finsupp.mapDomain_single]
    exact Submodule.subset_span ⟨τ x, m, fun j => by rw [hA]; exact hm j, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [Finsupp.mapDomain_add]; exact add_mem ha hb
  | smul p a _ ha => rw [Finsupp.mapDomain_smul]; exact Submodule.smul_mem _ p ha

/-- A bijection of generators that carries the gradings and the differential of one complex of
free modules to those of another gives an equivalence. -/
theorem FilteredHomotopyEquivalent.of_generatorEquiv {g : Fin l → ι → ℚ}
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (h : Grid.IsFilteredComplex g (maslovPiece M) (alexanderLevel comp A) δ)
    (h' : Grid.IsFilteredComplex g (maslovPiece M') (alexanderLevel comp A') δ')
    (τ : G ≃ G') (hM : ∀ x, M' (τ x) = M x) (hA : ∀ x, A' (τ x) = A x)
    (hd : ∀ x, Finsupp.mapDomain τ (δ (Finsupp.single x 1)) = δ' (Finsupp.single (τ x) 1)) :
    FilteredHomotopyEquivalent g (maslovPiece M) (alexanderLevel comp A) δ
      (maslovPiece M') (alexanderLevel comp A') δ' := by
  let e : (G →₀ MvPolynomial (Fin l) (ZMod 2)) ≃ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2)) := Finsupp.domLCongr τ
  have he : ∀ c, e c = Finsupp.mapDomain τ c := fun c => by
    simp [e, Finsupp.equivMapDomain_eq_mapDomain]
  have he' : ∀ c, e.symm c = Finsupp.mapDomain τ.symm c := fun c => by
    simp [e, Finsupp.equivMapDomain_eq_mapDomain]
  refine .of_linearEquiv h h' e (fun j a ha => ?_) (fun j b hb => ?_) (fun t a ha => ?_)
    (fun t b hb => ?_) fun a => ?_
  · rw [he]; exact mapDomain_mem_maslovPiece τ hM ha
  · rw [he']
    exact mapDomain_mem_maslovPiece τ.symm (fun x => by rw [← hM, τ.apply_symm_apply]) hb
  · rw [he]; exact mapDomain_mem_alexanderLevel τ hA ha
  · rw [he']
    exact mapDomain_mem_alexanderLevel τ.symm (fun x => by rw [← hA, τ.apply_symm_apply]) hb
  · induction a using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [map_add, hv, hw]
    | single x p =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, he, he,
        Finsupp.mapDomain_single, hd]

/-- The coefficient-wise constant term of a chain over the polynomial ring. -/
noncomputable def constantTerms :
    (G →₀ MvPolynomial (Fin l) (ZMod 2)) →+ (G →₀ ZMod 2) :=
  Finsupp.mapRange.addMonoidHom (MvPolynomial.constantCoeff (R := ZMod 2)).toAddMonoidHom

/-- The constant terms of a multiple. -/
theorem constantTerms_smul (p : MvPolynomial (Fin l) (ZMod 2))
    (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) :
    constantTerms (p • c) = MvPolynomial.constantCoeff p • constantTerms c := by
  ext x
  simp [constantTerms]

/-- The map that a map of free modules over the polynomial ring induces when every variable is
set to zero. -/
noncomputable def constantPart
    (f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))) : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x => constantTerms (f (Finsupp.single x 1))

/-- The value of the constant part at a generator. -/
theorem constantPart_single
    (f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))) (x : G) :
    constantPart f (Finsupp.single x 1) = constantTerms (f (Finsupp.single x 1)) := by
  rw [constantPart, Finsupp.linearCombination_single, one_smul]

/-- The constant part commutes with taking constant terms. -/
theorem constantPart_constantTerms
    (f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))) (c : G →₀ MvPolynomial (Fin l) (ZMod 2)) :
    constantPart f (constantTerms c) = constantTerms (f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [map_add, hv, hw]
  | single x p =>
    rw [← Finsupp.smul_single_one, map_smul f, constantTerms_smul, constantTerms_smul,
      map_smul (constantPart f)]
    congr 1
    rw [show constantTerms (Finsupp.single x (1 : MvPolynomial (Fin l) (ZMod 2))) =
      Finsupp.single x 1 by simp [constantTerms], constantPart_single]

/-- The constant part of a composite. -/
theorem constantPart_comp
    (g : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G'' →₀ MvPolynomial (Fin l) (ZMod 2)))
    (f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))) :
    constantPart (g ∘ₗ f) = constantPart g ∘ₗ constantPart f := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, constantPart_single,
    constantPart_constantTerms]

/-- The constant part of a sum. -/
theorem constantPart_add
    (f g : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))) :
    constantPart (f + g) = constantPart f + constantPart g := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, constantPart_single,
    LinearMap.add_apply, map_add]

/-- The constant part of a difference. -/
theorem constantPart_sub
    (f g : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))) :
    constantPart (f - g) = constantPart f - constantPart g := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, constantPart_single,
    LinearMap.sub_apply, map_sub]

/-- The constant part of the identity is the identity. -/
theorem constantPart_id :
    constantPart (LinearMap.id : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l)
      (ZMod 2)] (G →₀ MvPolynomial (Fin l) (ZMod 2))) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp [constantPart_single, constantTerms]

/-- A generator with a non-zero constant term in a chain of a Maslov piece has that grading. -/
theorem maslov_eq_of_constantTerms_ne_zero {e : ℤ} {c : G →₀ MvPolynomial (Fin l) (ZMod 2)}
    (hc : c ∈ maslovPiece M e) {y : G} (hy : constantTerms c y ≠ 0) : M y = e := by
  by_contra hne
  apply hy
  clear hy
  induction hc using AddSubgroup.closure_induction with
  | mem c hc =>
    classical
    obtain ⟨x, m, hm, rfl⟩ := hc
    by_cases hxy : x = y ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hxy
      exact absurd (by simpa using hm) hne
    · rcases not_and_or.1 hxy with h | h <;>
        simp [constantTerms, h, MvPolynomial.constantCoeff_monomial]
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, ha, hb]
  | neg a _ ha => simp [map_neg, ha]

/-- A generator with a non-zero constant term in a chain of an Alexander level has level at most
that one. -/
theorem level_le_of_constantTerms_ne_zero {s : ι → ℚ} {c : G →₀ MvPolynomial (Fin l) (ZMod 2)}
    (hc : c ∈ alexanderLevel comp A s) {y : G} (hy : constantTerms c y ≠ 0) : A y ≤ s := by
  by_contra hne
  apply hy
  clear hy
  induction hc using Submodule.span_induction with
  | mem c hc =>
    classical
    obtain ⟨x, m, hm, rfl⟩ := hc
    by_cases hxy : x = y ∧ m = 0
    · obtain ⟨rfl, rfl⟩ := hxy
      exact absurd (fun j => by simpa using hm j) hne
    · rcases not_and_or.1 hxy with h | h <;>
        simp [constantTerms, h, MvPolynomial.constantCoeff_monomial]
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, ha, hb]
  | smul p a _ ha => simp [constantTerms_smul, ha]

/-- A generator lies in the Maslov piece of its grading. -/
theorem single_mem_maslovPiece (x : G) :
    (Finsupp.single x 1 : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∈ maslovPiece M (M x) :=
  AddSubgroup.subset_closure ⟨x, 0, by simp, by simp⟩

/-- A generator lies in the Alexander level of its grading. -/
theorem single_mem_alexanderLevel (x : G) :
    (Finsupp.single x 1 : G →₀ MvPolynomial (Fin l) (ZMod 2)) ∈ alexanderLevel comp A (A x) :=
  Submodule.subset_span ⟨x, 0, fun j => by simp, by simp⟩

/-- The constant part of a map of degree `a` moves generators by that degree. -/
theorem maslov_eq_of_mem_support_constantPart {a : ℤ}
    {f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (hf : ∀ e, ∀ c ∈ maslovPiece M e, f c ∈ maslovPiece M' (e + a)) {x : G} {y : G'}
    (hy : y ∈ (constantPart f (Finsupp.single x 1)).support) : M' y = M x + a := by
  rw [Finsupp.mem_support_iff, constantPart_single] at hy
  exact maslov_eq_of_constantTerms_ne_zero (hf _ _ (single_mem_maslovPiece x)) hy

/-- The constant part of a filtered map does not raise the level of a generator. -/
theorem level_le_of_mem_support_constantPart
    {f : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (hf : ∀ s, ∀ c ∈ alexanderLevel comp A s, f c ∈ alexanderLevel comp A' s) {x : G} {y : G'}
    (hy : y ∈ (constantPart f (Finsupp.single x 1)).support) : A' y ≤ A x := by
  rw [Finsupp.mem_support_iff, constantPart_single] at hy
  exact level_le_of_constantTerms_ne_zero (hf _ _ (single_mem_alexanderLevel x)) hy

/-- Setting the variables to zero gives a relatively graded filtered complex. -/
theorem isRelativelyGradedComplex_constantPart {g : Fin l → ι → ℚ}
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    (h : Grid.IsFilteredComplex g (maslovPiece M) (alexanderLevel comp A) δ) :
    IsRelativelyGradedComplex (constantPart δ) (fun x y m => M x - M y = m) A where
  d_comp_d := by
    rw [← constantPart_comp, h.d_comp_d]
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp [constantPart_single]
  exists_grading := exists_grading_of_laws (fun x => sub_self _) (fun x y m hm => by omega)
    fun x y z m n hm hn => by omega
  deg_of_mem_support x y hy := by
    have := maslov_eq_of_mem_support_constantPart (a := -1)
      (fun e c hc => by simpa [sub_eq_add_neg] using h.d_mem_grade e c hc) hy
    omega
  level_le_of_mem_support x y hy := level_le_of_mem_support_constantPart h.d_mem_level hy
  exists_level_le := h.exists_level_eq_top.imp fun s hs x =>
    level_le_of_constantTerms_ne_zero (c := Finsupp.single x 1)
      (by rw [hs s le_rfl]; exact Submodule.mem_top) (by simp [constantTerms])

/-- Setting the variables to zero turns an equivalence of minus complexes into an equivalence of
hat complexes that keeps relative gradings and levels. -/
theorem FilteredHomotopyEquivalent.constantPart {g : Fin l → ι → ℚ}
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (e : FilteredHomotopyEquivalent g (maslovPiece M) (alexanderLevel comp A) δ
      (maslovPiece M') (alexanderLevel comp A') δ') :
    AreFilteredHomotopyEquivalent (constantPart δ) (fun x y m => M x - M y = m) A
      (constantPart δ') (fun x y m => M' x - M' y = m) A' := by
  obtain ⟨h1, h2, φ, ψ, H, H', f1, g1, u1, v1, f2, g2, u2, v2, fd, gd, r, r'⟩ := e
  refine ⟨isRelativelyGradedComplex_constantPart h1, isRelativelyGradedComplex_constantPart h2,
    FloerAnalysis.constantPart φ, FloerAnalysis.constantPart ψ, FloerAnalysis.constantPart H,
    FloerAnalysis.constantPart H', fun x x' => M x = M' x',
    fun x y hy => ⟨?_, level_le_of_mem_support_constantPart f2 hy⟩,
    fun x y hy => ⟨?_, level_le_of_mem_support_constantPart g2 hy⟩,
    fun x x' y y' m hx hy => by simp only; omega,
    fun x y hy => ⟨?_, level_le_of_mem_support_constantPart u2 hy⟩,
    fun x y hy => ⟨?_, level_le_of_mem_support_constantPart v2 hy⟩, ?_, ?_, ?_, ?_⟩
  · have := maslov_eq_of_mem_support_constantPart (a := 0) (by simpa using f1) hy
    omega
  · have := maslov_eq_of_mem_support_constantPart (a := 0) (by simpa using g1) hy
    omega
  · have := maslov_eq_of_mem_support_constantPart (a := 1) u1 hy
    omega
  · have := maslov_eq_of_mem_support_constantPart (a := 1) v1 hy
    omega
  · rw [← constantPart_comp, fd, constantPart_comp]
  · rw [← constantPart_comp, gd, constantPart_comp]
  · rw [← constantPart_comp, ← constantPart_comp, ← constantPart_add, r, constantPart_sub,
      constantPart_id, constantPart_comp]
  · rw [← constantPart_comp, ← constantPart_comp, ← constantPart_add, r', constantPart_sub,
      constantPart_id, constantPart_comp]

/-- With finitely many generators and finitely many multiplicity vectors counted between any two
of them, the constant part of the minus differential is the hat differential. -/
theorem constantPart_minusDifferential {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (w : Fin l → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    [Finite ↥(torus a ∩ torus b)]
    (hfin : ∀ x y : ↥(torus a ∩ torus b), {k : Fin l →₀ ℕ |
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y (fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
          ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = k i) ≠ 0}.Finite) :
    FloerAnalysis.constantPart (minusDifferential a b w J) =
      hatFloerDifferential SymmetricProductSpace.mk a b w w J := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  let inst : Fintype ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := @Fintype.ofFinite _ ‹Finite ↥(torus a ∩ torus b)›
  let inst' : Fintype ↥(torus a ∩ torus b) := inst
  have hval : minusDifferential a b w J (Finsupp.single x 1) y =
      ∑ᶠ k : Fin l →₀ ℕ, MvPolynomial.monomial k
        (diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
          (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
            ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = k i) := by
    rw [minusDifferential, minusDifferential.model]
    erw [Finsupp.linearCombination_single]
    rw [one_smul, finsum_eq_sum_of_fintype]
    refine (Finsupp.finsetSum_apply _ _ _).trans ((Finset.sum_eq_single y (fun i _ hi =>
      Finsupp.single_eq_of_ne (Ne.symm hi)) fun h => absurd (Finset.mem_univ y) h).trans
        Finsupp.single_eq_same)
  have hhat : hatFloerDifferential SymmetricProductSpace.mk a b w w J (Finsupp.single x 1) y =
      diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧ ∀ i,
          (∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = 0) ∧
            ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = 0 := by
    rw [hatFloerDifferential]
    erw [Finsupp.linearCombination_single]
    rw [one_smul, finsum_eq_sum_of_fintype]
    refine (Finsupp.finsetSum_apply _ _ _).trans ((Finset.sum_eq_single y (fun i _ hi =>
      Finsupp.single_eq_of_ne (Ne.symm hi)) fun h => absurd (Finset.mem_univ y) h).trans
        Finsupp.single_eq_same)
  change FloerAnalysis.constantPart (minusDifferential a b w J) (Finsupp.single x 1) y =
    hatFloerDifferential SymmetricProductSpace.mk a b w w J (Finsupp.single x 1) y
  rw [constantPart_single, constantTerms, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapRange_apply]
  erw [hval]
  refine Eq.trans ?_ hhat.symm
  rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    finsum_eq_sum_of_support_subset _ (s := (hfin x y).toFinset) (fun k hk => by
      simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
      intro h0
      exact hk (by simp [h0])), map_sum]
  simp only [MvPolynomial.constantCoeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq]
  split_ifs with h0
  · congr 1
    funext φ
    simp
  · rw [not_not] at h0
    rw [← h0]
    congr 1
    funext φ
    simp

end FloerAnalysis
