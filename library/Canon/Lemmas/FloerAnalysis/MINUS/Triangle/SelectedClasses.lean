/-
The minus triangle map of a selection of classes.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.SelectedClasses.Basic

/-!
# Minus triangle maps of selected classes

In a triple diagram whose periodic domains are not torsion the classes of index zero through three
corners need not be finite in number, but those of one line bundle of the cobordism are, for
instance those with a prescribed difference of multiplicities at two points.  For a selection of
classes that splicing the counted discs neither leaves nor enters, with finitely many selected
triangles and evenly many configurations over each selected class of index one, the selected
triangles at a cycle in the second slot give a linear map over the polynomial ring that commutes
with the differentials (Ozsváth and Szabó, Theorem 8.12, class by class).

## Main definitions

* `FloerAnalysis.MinusTriangle.SelectedEnds`: what is used of the counts.

## Main results

* `FloerAnalysis.MinusTriangle.exists_selectedMap`: the chain map and its coefficients.
-/

open scoped Manifold ContDiff

open HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.MinusTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} (a b c : Fin d → Set S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (P : ∀ x y v : SymmetricProductSpace S d,
    TriangleClass (torus a) (torus b) (torus c) x y v → Prop)

/-- The selection `P` is kept by splicing the discs of index one, the discs and the selected
triangles are finitely many and non-negative at the basepoints, and over each selected class of
index one the configurations are evenly many. -/
structure SelectedEnds (w : Fin l → S) : Prop where
  /-- The points of the three pairs are finite in number. -/
  finite : Finite ↥(torus a ∩ torus b) ∧ Finite ↥(torus b ∩ torus c) ∧
    Finite ↥(torus a ∩ torus c)
  /-- The discs of the first pair are finite in number. -/
  discs_ab : ∀ x x' : ↥(torus a ∩ torus b), Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk a b Jab (x : SymmetricProductSpace S d) x')
  /-- The discs of the second pair are finite in number. -/
  discs_bc : ∀ y y' : ↥(torus b ∩ torus c), Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk b c Jbc (y : SymmetricProductSpace S d) y')
  /-- The discs of the third pair are finite in number. -/
  discs_ac : ∀ v v' : ↥(torus a ∩ torus c), Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk a c Jac (v : SymmetricProductSpace S d) v')
  /-- The selected triangles are finite in number. -/
  triangles : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)),
    Finite (SelectedTriangles a b c K P (x : SymmetricProductSpace S d) y v)
  /-- The discs of the first pair keep the selection. -/
  first : ∀ (x x' : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a b Jab
      (x : SymmetricProductSpace S d) x') ψ, P x y v (spliceFirst o.1.1 ψ) ↔ P x' y v ψ
  /-- The discs of the second pair keep the selection. -/
  second : ∀ (x : ↥(torus a ∩ torus b)) (y y' : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk b c Jbc
      (y : SymmetricProductSpace S d) y') ψ, P x y v (spliceSecond o.1.1 ψ) ↔ P x y' v ψ
  /-- The discs of the third pair keep the selection. -/
  third : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v' v : ↥(torus a ∩ torus c))
    (o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a c Jac
      (v' : SymmetricProductSpace S d) v) ψ, P x y v (spliceThird ψ o.1.1) ↔ P x y v' ψ
  /-- The discs of the first pair are non-negative at the basepoints. -/
  nonneg_ab : ∀ (x x' : ↥(torus a ∩ torus b)) (o : MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk a b Jab (x : SymmetricProductSpace S d) x') i n,
    HasClassMultiplicity SymmetricProductSpace.mk a b (w i) o.1.1 n → 0 ≤ n
  /-- The discs of the second pair are non-negative at the basepoints. -/
  nonneg_bc : ∀ (y y' : ↥(torus b ∩ torus c)) (o : MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk b c Jbc (y : SymmetricProductSpace S d) y') i n,
    HasClassMultiplicity SymmetricProductSpace.mk b c (w i) o.1.1 n → 0 ≤ n
  /-- The discs of the third pair are non-negative at the basepoints. -/
  nonneg_ac : ∀ (v v' : ↥(torus a ∩ torus c)) (o : MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk a c Jac (v : SymmetricProductSpace S d) v') i n,
    HasClassMultiplicity SymmetricProductSpace.mk a c (w i) o.1.1 n → 0 ≤ n
  /-- The selected triangles are non-negative at the basepoints. -/
  nonneg : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (t : SelectedTriangles a b c K P (x : SymmetricProductSpace S d) y v) i n,
    IsTriangleMultiplicity (w i) t.1.1.1 n → 0 ≤ n
  /-- The configurations over a selected class of index one are evenly many. -/
  even : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c))
    (ψ : TriangleClass (torus a) (torus b) (torus c)
      (x : SymmetricProductSpace S d) y v), IsTriangleIndex a b c ψ 1 → P x y v ψ →
    (Nat.card {t // glue a b c Jab Jbc Jac K x y v t = ψ} : ZMod 2) = 0

/-- The configurations with a selected triangle. -/
abbrev SelectedConfigurations (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c)) : Type _ :=
  ((Σ x' : ↥(torus a ∩ torus b),
      MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a b Jab
          (x : SymmetricProductSpace S d) x' ×
        SelectedTriangles a b c K P (x' : SymmetricProductSpace S d) y v) ⊕
    (Σ y' : ↥(torus b ∩ torus c),
      MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk b c Jbc
          (y : SymmetricProductSpace S d) y' ×
        SelectedTriangles a b c K P (x : SymmetricProductSpace S d) y' v)) ⊕
    (Σ v' : ↥(torus a ∩ torus c),
      SelectedTriangles a b c K P (x : SymmetricProductSpace S d) y v' ×
        MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a c Jac
          (v' : SymmetricProductSpace S d) v)

variable {a b c} {α β γ : Fin d → Circle → S} {w : Fin l → S} {Jab Jbc Jac K P}

/-- The configuration without its selection. -/
def forgetSelection {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)}
    {v : ↥(torus a ∩ torus c)} :
    SelectedConfigurations a b c Jab Jbc Jac K P x y v →
      Configurations a b c Jab Jbc Jac K x y v :=
  Sum.map (Sum.map (Sigma.map id fun _ => Prod.map id Subtype.val)
    (Sigma.map id fun _ => Prod.map id Subtype.val)) (Sigma.map id fun _ => Prod.map Subtype.val id)

/-- The configurations over a selected class all have selected triangles. -/
theorem natCard_selectedConfigurations_eq (h : SelectedEnds a b c Jab Jbc Jac K P w)
    {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)} {v : ↥(torus a ∩ torus c)}
    {ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v}
    (hψ : P x y v ψ) :
    Nat.card {t : SelectedConfigurations a b c Jab Jbc Jac K P x y v //
        glue a b c Jab Jbc Jac K x y v (forgetSelection t) = ψ} =
      Nat.card {t // glue a b c Jab Jbc Jac K x y v t = ψ} := by
  refine Nat.card_eq_of_bijective (fun t => ⟨forgetSelection t.1, t.2⟩) ⟨?_, ?_⟩
  · intro s t e
    refine Subtype.ext ((Sum.map_injective.2 ⟨Sum.map_injective.2 ⟨?_, ?_⟩, ?_⟩)
      (congrArg Subtype.val e))
    · exact Function.injective_id.sigma_map fun _ =>
        Function.injective_id.prodMap Subtype.val_injective
    · exact Function.injective_id.sigma_map fun _ =>
        Function.injective_id.prodMap Subtype.val_injective
    · exact Function.injective_id.sigma_map fun _ =>
        Subtype.val_injective.prodMap Function.injective_id
  · rintro ⟨(⟨x', o, u⟩ | ⟨y', o, u⟩) | ⟨v', u, o⟩, rfl⟩
    · exact ⟨⟨.inl (.inl ⟨x', o, u, (h.first x x' y v o u.1.1).1 hψ⟩), rfl⟩, rfl⟩
    · exact ⟨⟨.inl (.inr ⟨y', o, u, (h.second x y y' v o u.1.1).1 hψ⟩), rfl⟩, rfl⟩
    · exact ⟨⟨.inr ⟨v', ⟨u, (h.third x y v' v o u.1.1).1 hψ⟩, o⟩, rfl⟩, rfl⟩

/-- A configuration with a selected triangle splices to a selected class. -/
theorem selected_glue (h : SelectedEnds a b c Jab Jbc Jac K P w)
    {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)} {v : ↥(torus a ∩ torus c)}
    (t : SelectedConfigurations a b c Jab Jbc Jac K P x y v) :
    P x y v (glue a b c Jab Jbc Jac K x y v (forgetSelection t)) := by
  rcases t with (⟨x', o, u⟩ | ⟨y', o, u⟩) | ⟨v', u, o⟩
  · exact (h.first x x' y v o u.1.1.1).2 u.2
  · exact (h.second x y y' v o u.1.1.1).2 u.2
  · exact (h.third x y v' v o u.1.1.1).2 u.2

/-- **The chain map of the selected triangles at a cycle**, for any three pairs whose classes
have one index and whose configurations splice to index one. -/
theorem exists_selectedMap_of_unique (hoff₁ : ∀ i k, w i ∉ a k) (hoff₂ : ∀ i k, w i ∉ b k)
    (hoff₃ : ∀ i k, w i ∉ c k)
    (h₁ : ∀ x y (φ : WhitneyClass (torus a) (torus b) x y) μ,
      IsMaslovIndex a b φ μ → IsMaslovIndex a b φ 1 → μ = 1)
    (h₂ : ∀ x y (φ : WhitneyClass (torus b) (torus c) x y) μ,
      IsMaslovIndex b c φ μ → IsMaslovIndex b c φ 1 → μ = 1)
    (h₃ : ∀ x y (φ : WhitneyClass (torus a) (torus c) x y) μ,
      IsMaslovIndex a c φ μ → IsMaslovIndex a c φ 1 → μ = 1)
    (hglue : ∀ x y v t, IsTriangleIndex a b c (glue a b c Jab Jbc Jac K x y v t) 1)
    (h : SelectedEnds a b c Jab Jbc Jac K P w) {θ : ↥(torus b ∩ torus c)}
    (hθ : minusDifferential b c w Jbc (Finsupp.single θ 1) = 0) :
    ∃ f : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
        (↥(torus a ∩ torus c) →₀ MvPolynomial (Fin l) (ZMod 2)),
      (∀ x v k, MvPolynomial.coeff k (f (Finsupp.single x 1) v) =
        (Nat.card {t : SelectedTriangles a b c K P (x : SymmetricProductSpace S d) θ v //
          ∀ i, IsTriangleMultiplicity (w i) t.1.1.1 (k i)} : ZMod 2)) ∧
      minusDifferential a c w Jac ∘ₗ f = f ∘ₗ minusDifferential a b w Jab := by
  classical
  have := h.finite.1
  have := h.finite.2.1
  have := h.finite.2.2
  have := Fintype.ofFinite ↥(torus a ∩ torus b)
  have := Fintype.ofFinite ↥(torus b ∩ torus c)
  have := Fintype.ofFinite ↥(torus a ∩ torus c)
  have := fun x x' : ↥(torus a ∩ torus b) => @Fintype.ofFinite _ (h.discs_ab x x')
  have := fun y y' : ↥(torus b ∩ torus c) => @Fintype.ofFinite _ (h.discs_bc y y')
  have := fun v v' : ↥(torus a ∩ torus c) => @Fintype.ofFinite _ (h.discs_ac v v')
  have : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)),
      Fintype (SelectedTriangles a b c K P (x : SymmetricProductSpace S d) y v) :=
    fun x y v => @Fintype.ofFinite _ (h.triangles x y v)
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
  have hadd : ∀ n n' n'' : Fin l → ℤ, (∀ i, 0 ≤ n i) → (∀ i, 0 ≤ n' i) →
      (∀ i, n'' i = n i + n' i) → toExp n'' = toExp n + toExp n' :=
    fun n n' n'' hn hn' he => Finsupp.ext fun i => by
      simp only [toExp, Finsupp.coe_add, Pi.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
        he i]
      exact Int.toNat_add (hn i) (hn' i)
  let E : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)),
      SelectedTriangles a b c K P (x : SymmetricProductSpace S d) y v → Fin l →₀ ℕ :=
    fun x y v t => toExp (m x y v t.1.1.1)
  let T : ↥(torus a ∩ torus b) → ↥(torus b ∩ torus c) → ↥(torus a ∩ torus c) →
      MvPolynomial (Fin l) (ZMod 2) :=
    fun x y v => ∑ t, MvPolynomial.monomial (E x y v t) 1
  refine ⟨Finsupp.linearCombination _ fun x => ∑ v, Finsupp.single v (T x θ v), ?_, ?_⟩
  · intro x v k
    simp only [Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply,
      Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true, T,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_boole]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun t =>
      ⟨fun e i => ?_, fun e => ?_⟩))
    · rw [← e, hexp _ i (h.nonneg x θ v t i _ (hm x θ v _ i))]
      exact hm x θ v _ i
    · refine Finsupp.ext fun i => Int.natCast_inj.1 ?_
      rw [hexp _ i (h.nonneg x θ v t i _ (hm x θ v _ i))]
      exact (um x θ v _ i _ (e i)).symm
  set δ₁ := minusDifferential a b w Jab
  set δ₂ := minusDifferential b c w Jbc
  set δ₃ := minusDifferential a c w Jac
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [apply_eq_sum δ₃, apply_eq_sum _ (δ₁ _)]
  simp only [Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply,
    Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hA : ∀ x' : ↥(torus a ∩ torus b), δ₁ (Finsupp.single x 1) x' =
      ∑ t : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a b Jab
          (x : SymmetricProductSpace S d) x',
        MvPolynomial.monomial (toExp (n₁ x x' t.1.1)) 1 := fun x' =>
    differential_single_eq_sum (e := fun φ => toExp (n₁ x x' φ)) fun φ h1 hne =>
      ⟨fun μ hμ => h₁ _ _ φ μ hμ h1,
        fun i n => by
          rw [hexp _ i (h.nonneg_ab x x' ⟨⟨φ, h1⟩, hne.some, hne.some_mem⟩ i _ (hn₁ x x' φ i))]
          exact ⟨u₁ x x' φ i n, fun e => e ▸ hn₁ x x' φ i⟩⟩
  have hB : ∀ y' : ↥(torus b ∩ torus c), ∑ t : MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk b c Jbc (θ : SymmetricProductSpace S d) y',
        MvPolynomial.monomial (toExp (n₂ θ y' t.1.1)) (1 : ZMod 2) = 0 := fun y' =>
    (differential_single_eq_sum (e := fun φ => toExp (n₂ θ y' φ)) fun φ h1 hne =>
      ⟨fun μ hμ => h₂ _ _ φ μ hμ h1,
        fun i n => by
          rw [hexp _ i (h.nonneg_bc θ y' ⟨⟨φ, h1⟩, hne.some, hne.some_mem⟩ i _ (hn₂ θ y' φ i))]
          exact ⟨u₂ θ y' φ i n, fun e => e ▸ hn₂ θ y' φ i⟩⟩).symm.trans (DFunLike.congr_fun hθ y')
  have hC : ∀ v' : ↥(torus a ∩ torus c), δ₃ (Finsupp.single v' 1) v =
      ∑ t : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a c Jac
          (v' : SymmetricProductSpace S d) v,
        MvPolynomial.monomial (toExp (n₃ v' v t.1.1)) 1 := fun v' =>
    differential_single_eq_sum (e := fun φ => toExp (n₃ v' v φ)) fun φ h1 hne =>
      ⟨fun μ hμ => h₃ _ _ φ μ hμ h1,
        fun i n => by
          rw [hexp _ i (h.nonneg_ac v' v ⟨⟨φ, h1⟩, hne.some, hne.some_mem⟩ i _ (hn₃ v' v φ i))]
          exact ⟨u₃ v' v φ i n, fun e => e ▸ hn₃ v' v φ i⟩⟩
  -- all configurations with a selected triangle, sorted by the class that they splice to
  have key : ∑ t : SelectedConfigurations a b c Jab Jbc Jac K P x θ v,
      MvPolynomial.monomial (Sum.elim (Sum.elim
        (fun t => toExp (n₁ x t.1 t.2.1.1.1) + E t.1 θ v t.2.2)
        (fun t => toExp (n₂ θ t.1 t.2.1.1.1) + E x t.1 v t.2.2))
        (fun t => E x θ t.1 t.2.1 + toExp (n₃ t.1 v t.2.2.1.1)) t) (1 : ZMod 2) = 0 := by
    refine sum_monomial_eq_zero (fun t => glue a b c Jab Jbc Jac K x θ v (forgetSelection t))
      (fun ψ => toExp (m x θ v ψ)) _ (fun t => ?_) fun ψ => ?_
    · rcases t with (⟨x', o, u⟩ | ⟨y', o, u⟩) | ⟨v', u, o⟩
      · exact (hadd _ _ _ (fun i => h.nonneg_ab x x' o i _ (hn₁ x x' _ i))
          (fun i => h.nonneg x' θ v u i _ (hm x' θ v _ i)) fun i =>
          (um x θ v _ i _ (isTriangleMultiplicity_spliceFirst (hoff₁ i) (hoff₂ i) (hoff₃ i)
            (hn₁ x x' o.1.1 i) (hm x' θ v u.1.1.1 i))).symm).symm
      · exact (hadd _ _ _ (fun i => h.nonneg_bc θ y' o i _ (hn₂ θ y' _ i))
          (fun i => h.nonneg x y' v u i _ (hm x y' v _ i)) fun i =>
          (um x θ v _ i _ (isTriangleMultiplicity_spliceSecond (hoff₁ i) (hoff₂ i) (hoff₃ i)
            (hn₂ θ y' o.1.1 i) (hm x y' v u.1.1.1 i))).symm).symm
      · exact (hadd _ _ _ (fun i => h.nonneg x θ v' u i _ (hm x θ v' _ i))
          (fun i => h.nonneg_ac v' v o i _ (hn₃ v' v _ i)) fun i =>
          (um x θ v _ i _ (isTriangleMultiplicity_spliceThird (hoff₁ i) (hoff₂ i) (hoff₃ i)
            (hm x θ v' u.1.1.1 i) (hn₃ v' v o.1.1 i))).symm).symm
    · by_cases hψ : IsTriangleIndex a b c ψ 1 ∧ P x θ v ψ
      · rw [natCard_selectedConfigurations_eq h hψ.2]
        exact h.even x θ v ψ hψ.1 hψ.2
      · have : IsEmpty {t : SelectedConfigurations a b c Jab Jbc Jac K P x θ v //
            glue a b c Jab Jbc Jac K x θ v (forgetSelection t) = ψ} :=
          ⟨fun ⟨t, ht⟩ => hψ (ht ▸ ⟨hglue x θ v (forgetSelection t), selected_glue h t⟩)⟩
        simp
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, Sum.elim_inl,
    Sum.elim_inr] at key
  have hmul : ∀ e e' : Fin l →₀ ℕ, MvPolynomial.monomial (e + e') (1 : ZMod 2) =
      MvPolynomial.monomial e 1 * MvPolynomial.monomial e' 1 := fun e e' => by
    rw [MvPolynomial.monomial_mul, mul_one]
  simp only [hmul, ← Finset.mul_sum, ← Finset.sum_mul, hB, zero_mul, Finset.sum_const_zero,
    add_zero] at key
  simp only [hA, hC]
  exact (CharTwo.add_eq_zero.1 key).symm

/-- **The chain map of the selected triangles at a cycle.**  The coefficient of `U^k` at `x` and
`v` counts the selected triangles through `θ` with multiplicities `k` at the basepoints. -/
theorem exists_selectedMap (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (hw : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k))
    {P : ∀ x y v : SymmetricProductSpace S d, TriangleClass (torus (range ∘ α))
      (torus (range ∘ β)) (torus (range ∘ γ)) x y v → Prop}
    (h : SelectedEnds (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K P w)
    {θ : ↥(torus (range ∘ β) ∩ torus (range ∘ γ))}
    (hθ : minusDifferential (range ∘ β) (range ∘ γ) w Jbc (Finsupp.single θ 1) = 0) :
    ∃ f : (↥(torus (range ∘ α) ∩ torus (range ∘ β)) →₀ MvPolynomial (Fin l) (ZMod 2))
        →ₗ[MvPolynomial (Fin l) (ZMod 2)]
        (↥(torus (range ∘ α) ∩ torus (range ∘ γ)) →₀ MvPolynomial (Fin l) (ZMod 2)),
      (∀ x v k, MvPolynomial.coeff k (f (Finsupp.single x 1) v) =
        (Nat.card {t : SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K P
          (x : SymmetricProductSpace S d) θ v //
            ∀ i, IsTriangleMultiplicity (w i) t.1.1.1 (k i)} : ZMod 2)) ∧
      minusDifferential (range ∘ α) (range ∘ γ) w Jac ∘ₗ f =
        f ∘ₗ minusDifferential (range ∘ α) (range ∘ β) w Jab := by
  refine exists_selectedMap_of_unique (fun i k => (hw i k).1) (fun i k => (hw i k).2.1)
    (fun i k => (hw i k).2.2)
    (fun x y φ μ hμ h1 =>
      (DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ φ).unique hμ h1)
    (fun x y φ μ hμ h1 =>
      (DiagramClasses.existsUnique_hasClassMaslovIndex hβ hγ hβγ φ).unique hμ h1)
    (fun x y φ μ hμ h1 =>
      (DiagramClasses.existsUnique_hasClassMaslovIndex hα hγ hαγ φ).unique hμ h1)
    ?_ h hθ
  rintro x y v ((⟨x', o, u⟩ | ⟨y', o, u⟩) | ⟨v', u, o⟩)
  · exact Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ o.1.2 u.1.2
  · exact Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ o.1.2 u.1.2
  · exact Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ u.1.2 o.1.2

end FloerAnalysis.MinusTriangle
