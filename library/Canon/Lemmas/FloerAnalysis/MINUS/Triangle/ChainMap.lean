/-
The triangle map of the minus complexes commutes with the differentials.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap.Basic
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Map
import Canon.Lemmas.FloerAnalysis.TRI.TriangleAlgebra
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The chain map identity of the minus triangle map

A disc of index one next to a triangle of index zero splices to a class of index one, and the
multiplicities at the basepoints add.  Let all these discs and triangles be finitely many and
non-negative at the basepoints, and let the configurations that splice to one class be evenly
many, which is what the ends of the one-dimensional spaces of triangles give.  Then
`∂ F(u, v) = F(∂ u, v) + F(u, ∂ v)` for the triangle map `F` with all multiplicities.  The squares
of the differentials need not vanish for this.

## Main definitions

* `FloerAnalysis.MinusTriangle.Ends`: the conditions on the discs and the triangles.

## Main results

* `FloerAnalysis.MinusTriangle.differential_map`: the identity.
* `FloerAnalysis.MinusTriangle.flip_map_comp_differential`: with a cycle in the second variable
  the map is a chain map.
-/

open scoped Manifold ContDiff

open HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.MinusTriangle

/-- The value of a linear map between free modules, through the entries. -/
theorem apply_eq_sum {G G' R : Type*} [Fintype G] [CommSemiring R]
    (T : (G →₀ R) →ₗ[R] (G' →₀ R)) (u : G →₀ R) (p : G') :
    T u p = ∑ x, u x * T (Finsupp.single x 1) p := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single u, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Monomials of exponents that depend only on the fibre of a map with even fibres add up to
zero. -/
theorem sum_monomial_eq_zero {l : ℕ} {T C : Type*} [Fintype T] (g : T → C)
    (e : C → Fin l →₀ ℕ) (E : T → Fin l →₀ ℕ) (hE : ∀ t, E t = e (g t))
    (h : ∀ φ, (Nat.card {t // g t = φ} : ZMod 2) = 0) :
    ∑ t, MvPolynomial.monomial (E t) (1 : ZMod 2) = 0 := by
  classical
  refine sum_eq_zero_of_fiberwise g _ fun φ => ?_
  rw [Finset.sum_congr rfl fun t ht => by rw [hE, (Finset.mem_filter.1 ht).2], Finset.sum_const,
    ← map_nsmul, nsmul_one, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h, map_zero]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ}

section Sums

variable {a b c : Fin d → Set S} {w : Fin l → S}

/-- The entry of the differential is the sum of the monomials of its discs, when the index and
the multiplicities of their classes are unique. -/
theorem differential_single_eq_sum {Jab : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    [Finite ↥(torus a ∩ torus b)] {x y : ↥(torus a ∩ torus b)}
    [Fintype (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a b Jab
      (x : SymmetricProductSpace S d) y)]
    (e : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y → Fin l →₀ ℕ)
    (he : ∀ φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y,
      IsMaslovIndex a b φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) Jab (torus a) (torus b)
        (x : SymmetricProductSpace S d) y φ).Nonempty →
      (∀ μ, IsMaslovIndex a b φ μ → μ = 1) ∧
        ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n ↔ n = e φ i) :
    minusDifferential a b w Jab (Finsupp.single x 1) y =
      ∑ t : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a b Jab
        (x : SymmetricProductSpace S d) y, MvPolynomial.monomial (e t.1.1) 1 := by
  refine eq_sum_monomial _ fun k => ?_
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩ torus.model SymmetricProductSpace.mk b) :=
    ‹Finite ↥(torus a ∩ torus b)›
  have h := MinusDifferential.coeff_single_apply (q := SymmetricProductSpace.mk) (a := a) (b := b)
    (w := w) (J := Jab) (x := x) (y := y) (Finite.of_fintype _) k
  refine h.trans (congrArg Nat.cast (Nat.card_eq_of_bijective
    (fun p => ⟨⟨⟨p.1.1, p.1.2.1⟩, p.2⟩, Finsupp.ext fun i => ?_⟩) ⟨?_, ?_⟩))
  · exact_mod_cast ((he _ p.1.2.1 ⟨p.2.1, p.2.2⟩).2 i _).1 ((p.1.2.2.2 i _).2 rfl) |>.symm
  · rintro ⟨⟨φ, hφ⟩, u⟩ ⟨⟨φ', hφ'⟩, u'⟩ he'
    cases he'
    rfl
  · rintro ⟨⟨⟨φ, h1⟩, u⟩, rfl⟩
    exact ⟨⟨⟨φ, h1, (he φ h1 ⟨u.1, u.2⟩).1, (he φ h1 ⟨u.1, u.2⟩).2⟩, u⟩, rfl⟩

/-- The entry of the triangle map is the sum of the monomials of its triangles, when the index
and the multiplicities of their classes are unique. -/
theorem map_single_eq_sum {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    [Finite ↥(torus a ∩ torus c)] {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)}
    {v : ↥(torus a ∩ torus c)}
    [Fintype (RigidTriangles a b c K (x : SymmetricProductSpace S d) y v)]
    (e : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v →
      Fin l →₀ ℕ)
    (he : ∀ ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v,
      IsTriangleIndex a b c ψ 0 → (triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ).Nonempty →
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧
        ∀ i n, IsTriangleMultiplicity (w i) ψ n ↔ n = e ψ i) :
    map a b c w K (Finsupp.single x 1) (Finsupp.single y 1) v =
      ∑ t : RigidTriangles a b c K (x : SymmetricProductSpace S d) y v,
        MvPolynomial.monomial (e t.1.1) 1 := by
  refine eq_sum_monomial _ fun k => ?_
  refine (coeff_map_apply (Finite.of_fintype _) k).trans (congrArg Nat.cast
    (Nat.card_eq_of_bijective (fun p => ⟨⟨⟨p.1.1, (p.1.2.1 0).2 rfl⟩, p.2⟩,
      Finsupp.ext fun i => ?_⟩) ⟨?_, ?_⟩))
  · exact_mod_cast ((he _ ((p.1.2.1 0).2 rfl) ⟨p.2.1, p.2.2⟩).2 i _).1
      ((p.1.2.2 i _).2 rfl) |>.symm
  · rintro ⟨⟨ψ, hψ⟩, u⟩ ⟨⟨ψ', hψ'⟩, u'⟩ he'
    cases he'
    rfl
  · rintro ⟨⟨⟨ψ, h0⟩, u⟩, rfl⟩
    exact ⟨⟨⟨ψ, he ψ h0 ⟨u.1, u.2⟩⟩, u⟩, rfl⟩

end Sums

variable (a b c : Fin d → Set S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- Finitely many discs, finitely many rigid triangles, all non-negative at the basepoints `w`,
and evenly many configurations over each class of index one: what holds for admissible diagrams
and generic structures. -/
structure Ends (w : Fin l → S) : Prop where
  /-- The points of the first pair are finite in number. -/
  finite_ab : Finite ↥(torus a ∩ torus b)
  /-- The points of the second pair are finite in number. -/
  finite_bc : Finite ↥(torus b ∩ torus c)
  /-- The points of the third pair are finite in number. -/
  finite_ac : Finite ↥(torus a ∩ torus c)
  /-- The discs of the first pair are finite in number. -/
  discs_ab : ∀ x x' : ↥(torus a ∩ torus b), Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk a b Jab (x : SymmetricProductSpace S d) x')
  /-- The discs of the second pair are finite in number. -/
  discs_bc : ∀ y y' : ↥(torus b ∩ torus c), Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk b c Jbc (y : SymmetricProductSpace S d) y')
  /-- The discs of the third pair are finite in number. -/
  discs_ac : ∀ v v' : ↥(torus a ∩ torus c), Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk a c Jac (v : SymmetricProductSpace S d) v')
  /-- The rigid triangles are finite in number. -/
  triangles : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)),
    Finite (RigidTriangles a b c K (x : SymmetricProductSpace S d) y v)
  /-- The discs of the first pair are non-negative at the basepoints. -/
  nonneg_ab : ∀ (x x' : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x'),
    IsMaslovIndex a b φ 1 → (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) Jab (torus a) (torus b)
      (x : SymmetricProductSpace S d) x' φ).Nonempty →
    ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (w i) φ n → 0 ≤ n
  /-- The discs of the second pair are non-negative at the basepoints. -/
  nonneg_bc : ∀ (y y' : ↥(torus b ∩ torus c))
    (φ : WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) y'),
    IsMaslovIndex b c φ 1 → (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) Jbc (torus b) (torus c)
      (y : SymmetricProductSpace S d) y' φ).Nonempty →
    ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk b c (w i) φ n → 0 ≤ n
  /-- The discs of the third pair are non-negative at the basepoints. -/
  nonneg_ac : ∀ (v v' : ↥(torus a ∩ torus c))
    (φ : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v'),
    IsMaslovIndex a c φ 1 → (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) Jac (torus a) (torus c)
      (v : SymmetricProductSpace S d) v' φ).Nonempty →
    ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a c (w i) φ n → 0 ≤ n
  /-- The rigid triangles are non-negative at the basepoints. -/
  nonneg : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v),
    IsTriangleIndex a b c ψ 0 → (triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ).Nonempty →
    ∀ i n, IsTriangleMultiplicity (w i) ψ n → 0 ≤ n
  /-- The configurations over a class of index one are evenly many. -/
  even : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (ψ : TriangleClass (torus a) (torus b) (torus c)
      (x : SymmetricProductSpace S d) y v), IsTriangleIndex a b c ψ 1 →
    (Nat.card {t // glue a b c Jab Jbc Jac K x y v t = ψ} : ZMod 2) = 0

variable {a b c} {α β γ : Fin d → Circle → S} {w : Fin l → S} {Jab Jbc Jac K}

/-- What holds for some basepoints holds for any of them. -/
theorem Ends.comp {l' : ℕ} (h : Ends a b c Jab Jbc Jac K w) (σ : Fin l' → Fin l) :
    Ends a b c Jab Jbc Jac K (w ∘ σ) :=
  { h with
    nonneg_ab := fun x x' φ h1 hne i => h.nonneg_ab x x' φ h1 hne (σ i)
    nonneg_bc := fun y y' φ h1 hne i => h.nonneg_bc y y' φ h1 hne (σ i)
    nonneg_ac := fun v v' φ h1 hne i => h.nonneg_ac v v' φ h1 hne (σ i)
    nonneg := fun x y v ψ h0 hne i => h.nonneg x y v ψ h0 hne (σ i) }

/-- The chain map identity at two generators. -/
theorem differential_map_single (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (hw : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k))
    (h : Ends (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K w)
    : ∀ (x : ↥(torus (range ∘ α) ∩ torus (range ∘ β)))
      (y : ↥(torus (range ∘ β) ∩ torus (range ∘ γ))),
    minusDifferential (range ∘ α) (range ∘ γ) w Jac
        (map (range ∘ α) (range ∘ β) (range ∘ γ) w K (Finsupp.single x 1) (Finsupp.single y 1)) =
      map (range ∘ α) (range ∘ β) (range ∘ γ) w K
          (minusDifferential (range ∘ α) (range ∘ β) w Jab (Finsupp.single x 1))
          (Finsupp.single y 1) +
        map (range ∘ α) (range ∘ β) (range ∘ γ) w K (Finsupp.single x 1)
          (minusDifferential (range ∘ β) (range ∘ γ) w Jbc (Finsupp.single y 1)) := by
  classical
  set a : Fin d → Set S := range ∘ α
  set b : Fin d → Set S := range ∘ β
  set c : Fin d → Set S := range ∘ γ
  set F := map a b c w K
  set δ₁ := minusDifferential a b w Jab
  set δ₂ := minusDifferential b c w Jbc
  set δ₃ := minusDifferential a c w Jac
  have := h.finite_ab
  have := h.finite_bc
  have := h.finite_ac
  have := Fintype.ofFinite ↥(torus a ∩ torus b)
  have := Fintype.ofFinite ↥(torus b ∩ torus c)
  have := Fintype.ofFinite ↥(torus a ∩ torus c)
  intro x y
  refine Finsupp.ext fun v => ?_
  rw [Finsupp.add_apply]
  rw [apply_eq_sum δ₃, apply_eq_sum (F (Finsupp.single x 1)),
    show F (δ₁ (Finsupp.single x 1)) (Finsupp.single y 1) v =
      ∑ x', δ₁ (Finsupp.single x 1) x' * F (Finsupp.single x' 1) (Finsupp.single y 1) v from
      apply_eq_sum (F.flip (Finsupp.single y 1)) _ v]
  -- exponents of classes
  have hoff₁ : ∀ i k, w i ∉ a k := fun i k => (hw i k).1
  have hoff₂ : ∀ i k, w i ∉ b k := fun i k => (hw i k).2.1
  have hoff₃ : ∀ i k, w i ∉ c k := fun i k => (hw i k).2.2
  have := fun x x' : ↥(torus a ∩ torus b) =>
    @Fintype.ofFinite _ (h.discs_ab x x')
  have := fun y y' : ↥(torus b ∩ torus c) =>
    @Fintype.ofFinite _ (h.discs_bc y y')
  have := fun v v' : ↥(torus a ∩ torus c) =>
    @Fintype.ofFinite _ (h.discs_ac v v')
  have := fun x y v => @Fintype.ofFinite _ (h.triangles x y v)
  choose n₁ hn₁ u₁ using fun (x x' : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x') (i : Fin l) =>
    CLS.existsUnique_hasClassMultiplicity (hoff₁ i) (hoff₂ i) φ
  choose n₂ hn₂ u₂ using fun (y y' : ↥(torus b ∩ torus c))
    (φ : WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) y') (i : Fin l) =>
    CLS.existsUnique_hasClassMultiplicity (hoff₂ i) (hoff₃ i) φ
  choose n₃ hn₃ u₃ using fun (v v' : ↥(torus a ∩ torus c))
    (φ : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v') (i : Fin l) =>
    CLS.existsUnique_hasClassMultiplicity (hoff₁ i) (hoff₃ i) φ
  choose m hm um using fun (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c))
    (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v)
    (i : Fin l) => existsUnique_isTriangleMultiplicity (hoff₁ i) (hoff₂ i) (hoff₃ i) ψ
  -- non-negative numbers as exponents
  let toExp : (Fin l → ℤ) → Fin l →₀ ℕ := fun n =>
    Finsupp.equivFunOnFinite.symm fun i => (n i).toNat
  have hexp : ∀ (n : Fin l → ℤ) i, 0 ≤ n i → (toExp n i : ℤ) = n i := fun n i hi => by
    simp [toExp, Int.toNat_of_nonneg hi]
  have hadd : ∀ n n' : Fin l → ℤ, (∀ i, 0 ≤ n i) → (∀ i, 0 ≤ n' i) →
      toExp (n + n') = toExp n + toExp n' := fun n n' hn hn' => Finsupp.ext fun i => by
    simp only [toExp, Finsupp.coe_add, Pi.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Int.toNat_add (hn i) (hn' i)
  have hA : ∀ x x', δ₁ (Finsupp.single x 1) x' = ∑ t : MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk a b Jab (x : SymmetricProductSpace S d) x',
        MvPolynomial.monomial (toExp (n₁ x x' t.1.1)) 1 := fun x x' =>
    differential_single_eq_sum (e := fun φ => toExp (n₁ x x' φ)) fun φ h1 hne =>
      ⟨fun μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ).unique hμ h1,
        fun i n => by
          rw [hexp _ i (h.nonneg_ab x x' φ h1 hne i _ (hn₁ x x' φ i))]
          exact ⟨u₁ x x' φ i n, fun e => e ▸ hn₁ x x' φ i⟩⟩
  have hB : ∀ y y', δ₂ (Finsupp.single y 1) y' = ∑ t : MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk b c Jbc (y : SymmetricProductSpace S d) y',
        MvPolynomial.monomial (toExp (n₂ y y' t.1.1)) 1 := fun y y' =>
    differential_single_eq_sum (e := fun φ => toExp (n₂ y y' φ)) fun φ h1 hne =>
      ⟨fun μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex hβ hγ hβγ φ).unique hμ h1,
        fun i n => by
          rw [hexp _ i (h.nonneg_bc y y' φ h1 hne i _ (hn₂ y y' φ i))]
          exact ⟨u₂ y y' φ i n, fun e => e ▸ hn₂ y y' φ i⟩⟩
  have hC : ∀ v v', δ₃ (Finsupp.single v 1) v' = ∑ t : MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk a c Jac (v : SymmetricProductSpace S d) v',
        MvPolynomial.monomial (toExp (n₃ v v' t.1.1)) 1 := fun v v' =>
    differential_single_eq_sum (e := fun φ => toExp (n₃ v v' φ)) fun φ h1 hne =>
      ⟨fun μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex hα hγ hαγ φ).unique hμ h1,
        fun i n => by
          rw [hexp _ i (h.nonneg_ac v v' φ h1 hne i _ (hn₃ v v' φ i))]
          exact ⟨u₃ v v' φ i n, fun e => e ▸ hn₃ v v' φ i⟩⟩
  have hT : ∀ x y v, F (Finsupp.single x 1) (Finsupp.single y 1) v =
      ∑ t : RigidTriangles a b c K (x : SymmetricProductSpace S d) y v,
        MvPolynomial.monomial (toExp (m x y v t.1.1)) 1 := fun x y v =>
    map_single_eq_sum (e := fun ψ => toExp (m x y v ψ)) fun ψ h0 hne =>
      ⟨fun μ => ⟨fun hμ => (Polygon.existsUnique_isTriangleIndex hα hβ hγ hαβ hβγ hαγ ψ).unique
          hμ h0, fun e => e ▸ h0⟩,
        fun i n => by
          rw [hexp _ i (h.nonneg x y v ψ h0 hne i _ (hm x y v ψ i))]
          exact ⟨um x y v ψ i n, fun e => e ▸ hm x y v ψ i⟩⟩
  simp only [hA, hB, hC, hT, Finset.sum_mul_sum, MvPolynomial.monomial_mul, mul_one]
  rw [← CharTwo.sub_eq_add, eq_comm, ← sub_eq_zero, CharTwo.sub_eq_add, CharTwo.sub_eq_add]
  -- all configurations, sorted by the class that they splice to
  have key : ∑ t : Configurations a b c Jab Jbc Jac K x y v,
      MvPolynomial.monomial (Sum.elim (Sum.elim
        (fun t => toExp (n₁ x t.1 t.2.1.1.1) + toExp (m t.1 y v t.2.2.1.1))
        (fun t => toExp (n₂ y t.1 t.2.1.1.1) + toExp (m x t.1 v t.2.2.1.1)))
        (fun t => toExp (m x y t.1 t.2.1.1.1) + toExp (n₃ t.1 v t.2.2.1.1)) t) (1 : ZMod 2) = 0 := by
    refine sum_monomial_eq_zero (glue a b c Jab Jbc Jac K x y v) (fun ψ => toExp (m x y v ψ)) _
      (fun t => ?_) fun ψ => ?_
    · rcases t with (⟨x', ⟨⟨φ, h1⟩, o⟩, ⟨⟨ψ, h0⟩, s⟩⟩ | ⟨y', ⟨⟨φ, h1⟩, o⟩, ⟨⟨ψ, h0⟩, s⟩⟩) |
        ⟨v', ⟨⟨ψ, h0⟩, s⟩, ⟨⟨φ, h1⟩, o⟩⟩
      · refine ((hadd _ _ (fun i => h.nonneg_ab x x' φ h1 ⟨o.1, o.2⟩ i _ (hn₁ x x' φ i))
          fun i => h.nonneg x' y v ψ h0 ⟨s.1, s.2⟩ i _ (hm x' y v ψ i)).symm).trans
            (congrArg toExp (funext fun i => ?_))
        exact um x y v _ i _ (isTriangleMultiplicity_spliceFirst (hoff₁ i) (hoff₂ i) (hoff₃ i)
          (hn₁ x x' φ i) (hm x' y v ψ i))
      · refine ((hadd _ _ (fun i => h.nonneg_bc y y' φ h1 ⟨o.1, o.2⟩ i _ (hn₂ y y' φ i))
          fun i => h.nonneg x y' v ψ h0 ⟨s.1, s.2⟩ i _ (hm x y' v ψ i)).symm).trans
            (congrArg toExp (funext fun i => ?_))
        exact um x y v _ i _ (isTriangleMultiplicity_spliceSecond (hoff₁ i) (hoff₂ i) (hoff₃ i)
          (hn₂ y y' φ i) (hm x y' v ψ i))
      · refine ((hadd _ _ (fun i => h.nonneg x y v' ψ h0 ⟨s.1, s.2⟩ i _ (hm x y v' ψ i))
          fun i => h.nonneg_ac v' v φ h1 ⟨o.1, o.2⟩ i _ (hn₃ v' v φ i)).symm).trans
            (congrArg toExp (funext fun i => ?_))
        exact um x y v _ i _ (isTriangleMultiplicity_spliceThird (hoff₁ i) (hoff₂ i) (hoff₃ i)
          (hm x y v' ψ i) (hn₃ v' v φ i))
    · by_cases hψ : IsTriangleIndex a b c ψ 1
      · exact h.even x y v ψ hψ
      · have : IsEmpty {t // glue a b c Jab Jbc Jac K x y v t = ψ} := by
          refine ⟨fun ⟨t, ht⟩ => hψ (ht ▸ ?_)⟩
          rcases t with (⟨x', ⟨⟨φ, h1⟩, o⟩, ⟨⟨ψ, h0⟩, s⟩⟩ | ⟨y', ⟨⟨φ, h1⟩, o⟩, ⟨⟨ψ, h0⟩, s⟩⟩) |
            ⟨v', ⟨⟨ψ, h0⟩, s⟩, ⟨⟨φ, h1⟩, o⟩⟩
          · exact Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ h1 h0
          · exact Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ h1 h0
          · exact Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ h0 h1
        simp
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, Sum.elim_inl,
    Sum.elim_inr] at key
  linear_combination key

/-- **The chain map identity.** -/
theorem differential_map (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (hw : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k))
    (h : Ends (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K w)
    (u : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) →₀ MvPolynomial (Fin l) (ZMod 2))
    (u' : ↥(torus (range ∘ β) ∩ torus (range ∘ γ)) →₀ MvPolynomial (Fin l) (ZMod 2)) :
    minusDifferential (range ∘ α) (range ∘ γ) w Jac
        (map (range ∘ α) (range ∘ β) (range ∘ γ) w K u u') =
      map (range ∘ α) (range ∘ β) (range ∘ γ) w K
          (minusDifferential (range ∘ α) (range ∘ β) w Jab u) u' +
        map (range ∘ α) (range ∘ β) (range ∘ γ) w K u
          (minusDifferential (range ∘ β) (range ∘ γ) w Jbc u') := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, LinearMap.add_apply, hf, hg]
    abel
  | single x r =>
    induction u' using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [map_add, hf, hg]
      abel
    | single y s =>
      rw [← Finsupp.smul_single_one x r, ← Finsupp.smul_single_one y s]
      simp only [map_smul, LinearMap.smul_apply,
        differential_map_single hα hβ hγ hαβ hβγ hαγ hw h x y, smul_add]

/-- With a cycle in the second variable the triangle map is a chain map. -/
theorem flip_map_comp_differential (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (hw : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k))
    (h : Ends (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K w)
    {θ : ↥(torus (range ∘ β) ∩ torus (range ∘ γ)) →₀ MvPolynomial (Fin l) (ZMod 2)}
    (hθ : minusDifferential (range ∘ β) (range ∘ γ) w Jbc θ = 0) :
    (map (range ∘ α) (range ∘ β) (range ∘ γ) w K).flip θ ∘ₗ
        minusDifferential (range ∘ α) (range ∘ β) w Jab =
      minusDifferential (range ∘ α) (range ∘ γ) w Jac ∘ₗ
        (map (range ∘ α) (range ∘ β) (range ∘ γ) w K).flip θ :=
  LinearMap.ext fun u => by
    simp [differential_map hα hβ hγ hαβ hβγ hαγ hw h u θ, hθ]

end FloerAnalysis.MinusTriangle
