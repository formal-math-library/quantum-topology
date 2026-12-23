/-
The counts of discs and triangles of each multiplicity at the basepoint obey the Leibniz rule.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap.Basic
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts.Core
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Map
import Canon.Lemmas.FloerAnalysis.TRI.TriangleAlgebra

/-!
# Triangles of each multiplicity at the basepoint

On a diagram of a manifold with homology the classes of index zero through three corners need not
be finite in number, but those of one multiplicity `n` at the basepoint carry finitely many
triangles.  So the triangle map of the flavours is given by one count for each `n`.  When the
configurations over every class of index one are evenly many, the counts obey the Leibniz rule
for the counts of discs, multiplicities adding up (Ozsváth and Szabó, Theorem 8.12).

## Main definitions

* `FloerAnalysis.MinusTriangle.LevelTriangle`: the rigid triangles of one multiplicity.
* `FloerAnalysis.MinusTriangle.LevelEnds`: finitely many points of each multiplicity, none
  negative, evenly many configurations.

## Main results

* `FloerAnalysis.MinusTriangle.triangleLevelCount_eq_natCard`: the coefficients.
* `FloerAnalysis.MinusTriangle.LevelEnds.convolve_levelCounts`: the Leibniz rule.
-/

open scoped Manifold ContDiff

open HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.MinusTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (α β γ : Fin d → Circle → S) (p : S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- Finitely many discs and triangles of each multiplicity at the point, none of negative
multiplicity, and evenly many configurations over each class of index one: what holds for
admissible diagrams and generic structures. -/
structure LevelEnds : Prop where
  /-- The point lies off the circles. -/
  off : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k)
  /-- The discs of the first pair of each multiplicity are finitely many. -/
  finite_ab : ∀ x x' n, Finite (DiscLevels.LevelDisc α β p Jab x x' n)
  /-- The discs of the second pair of each multiplicity are finitely many. -/
  finite_bc : ∀ y y' n, Finite (DiscLevels.LevelDisc β γ p Jbc y y' n)
  /-- The discs of the third pair of each multiplicity are finitely many. -/
  finite_ac : ∀ v v' n, Finite (DiscLevels.LevelDisc α γ p Jac v v' n)
  /-- The triangles of each multiplicity are finitely many. -/
  finite : ∀ x y v n, Finite (LevelTriangle α β γ p K x y v n)
  /-- The discs of the first pair are non-negative at the point. -/
  nonneg_ab : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') (n : ℤ),
    IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 n → 0 ≤ n
  /-- The discs of the second pair are non-negative at the point. -/
  nonneg_bc : ∀ (y y' : Gen β γ) (t : Disc β γ Jbc y y') (n : ℤ),
    IsClassMultiplicity (range ∘ β) (range ∘ γ) p t.1.1 n → 0 ≤ n
  /-- The discs of the third pair are non-negative at the point. -/
  nonneg_ac : ∀ (v v' : Gen α γ) (t : Disc α γ Jac v v') (n : ℤ),
    IsClassMultiplicity (range ∘ α) (range ∘ γ) p t.1.1 n → 0 ≤ n
  /-- The rigid triangles are non-negative at the point. -/
  nonneg : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ)
    (t : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K (x : SymmetricProductSpace S d) y v)
    (n : ℤ), IsTriangleMultiplicity p t.1.1 n → 0 ≤ n
  /-- The configurations over a class of index one are evenly many. -/
  even : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ) ψ,
    IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 →
    (Nat.card {t // glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t = ψ} :
      ZMod 2) = 0

variable {α β γ p Jab Jbc Jac K}

/-- **The coefficients are numbers of triangles.** -/
theorem triangleLevelCount_eq_natCard (hα : IsCurveFamily α) (hβ : IsCurveFamily β)
    (hγ : IsCurveFamily γ) (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
    (hp : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k))
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) :
    triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K x.1 y.1 v.1 n =
      (Nat.card (LevelTriangle α β γ p K x y v n) : ZMod 2) := by
  rw [triangleLevelCount, ← Nat.card_coe_set_eq]
  refine congrArg Nat.cast (Nat.card_eq_of_bijective
    (fun t => ⟨t.1.2.1, t.1.1.1, fun μ => ⟨fun hμ =>
      (Polygon.existsUnique_isTriangleIndex hα hβ hγ hαβ hβγ hαγ t.1.1.1).unique hμ t.1.1.2,
        fun h => h ▸ t.1.1.2⟩, fun m => ⟨fun hm => (existsUnique_isTriangleMultiplicity
          (fun k => (hp k).1) (fun k => (hp k).2.1) (fun k => (hp k).2.2) t.1.1.1).unique hm t.2,
        fun h => h ▸ t.2⟩, t.1.2.2⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨⟨ψ, h⟩, u, hu⟩, hm⟩ ⟨⟨⟨ψ', h'⟩, u', hu'⟩, hm'⟩ e
    obtain rfl : u = u' := congrArg Subtype.val e
    obtain rfl : ψ = ψ' := hu.choose_spec.1.symm.trans hu'.choose_spec.1
    rfl
  · rintro ⟨u, ψ, h0, hn, hu⟩
    exact ⟨⟨⟨⟨ψ, (h0 0).2 rfl⟩, u, hu⟩, (hn n).2 rfl⟩, rfl⟩

/-- The pairs whose joined level is `n`, sorted by the level of the first member: every member and
every pair has one level, those of the members are not negative and add up. -/
theorem nonempty_equiv_of_levels.{u} {ι : Type u} {A B : ι → Type u} {P : ∀ i, A i → ℤ → Prop}
    {Q : ∀ i, B i → ℤ → Prop} {R : (Σ i, A i × B i) → ℤ → Prop} {n : ℤ}
    (hP : ∀ i a, ∃! k, P i a k) (hP₀ : ∀ i a k, P i a k → 0 ≤ k) (hQ : ∀ i b, ∃! k, Q i b k)
    (hQ₀ : ∀ i b k, Q i b k → 0 ≤ k) (hR : ∀ s, ∃! k, R s k)
    (hadd : ∀ i a b k m, P i a k → Q i b m → R ⟨i, a, b⟩ (k + m)) :
    Nonempty ((Σ (i : ι) (k : ↥(Finset.Icc (0 : ℤ) n)), {a // P i a k} × {b // Q i b (n - k)}) ≃
      {s // R s n}) := by
  refine ⟨Equiv.ofBijective (fun s => ⟨⟨s.1, s.2.2.1.1, s.2.2.2.1⟩, by
    simpa using hadd s.1 _ _ _ _ s.2.2.1.2 s.2.2.2.2⟩) ⟨?_, ?_⟩⟩
  · rintro ⟨i, ⟨k, hk⟩, ⟨a, ha⟩, b, hb⟩ ⟨i', ⟨k', hk'⟩, ⟨a', ha'⟩, b', hb'⟩ e
    cases congrArg Subtype.val e
    obtain rfl := (hP i a).unique ha ha'
    rfl
  · rintro ⟨⟨i, a, b⟩, h⟩
    obtain ⟨k, hk, -⟩ := hP i a
    obtain ⟨m, hm, -⟩ := hQ i b
    obtain rfl := (hR _).unique (hadd i a b k m hk hm) h
    exact ⟨⟨i, ⟨k, Finset.mem_Icc.2 ⟨hP₀ i a k hk, le_add_of_nonneg_right (hQ₀ i b m hm)⟩⟩,
      ⟨a, hk⟩, b, by rwa [add_sub_cancel_left]⟩, rfl⟩

namespace LevelEnds

variable (h : LevelEnds α β γ p Jab Jbc Jac K)
include h

/-- The counts of triangles vanish for negative multiplicities. -/
theorem triangleLevelCount_eq_zero_of_neg (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ)
    (hn : n < 0) :
    triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K x.1 y.1 v.1 n = 0 := by
  unfold triangleLevelCount
  convert Nat.cast_zero (R := ZMod 2) using 2
  refine (congrArg Set.ncard (eq_empty_iff_forall_notMem.2 ?_)).trans (ncard_empty _)
  rintro u ⟨ψ, hμ, hm, hu⟩
  exact hn.not_ge (h.nonneg x y v ⟨⟨ψ, (hμ 0).2 rfl⟩, u, hu⟩ n ((hm n).2 rfl))

/-- The configurations that splice to the multiplicity `n`, sorted by that of the first piece. -/
theorem exists_equiv_configurations (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) :
    Nonempty ((((Σ (x' : Gen α β) (k : ↥(Finset.Icc (0 : ℤ) n)),
        DiscLevels.LevelDisc α β p Jab x x' k.1 × LevelTriangle α β γ p K x' y v (n - k.1)) ⊕
      (Σ (y' : Gen β γ) (k : ↥(Finset.Icc (0 : ℤ) n)),
        DiscLevels.LevelDisc β γ p Jbc y y' k.1 × LevelTriangle α β γ p K x y' v (n - k.1))) ⊕
      (Σ (v' : Gen α γ) (k : ↥(Finset.Icc (0 : ℤ) n)),
        LevelTriangle α β γ p K x y v' k.1 × DiscLevels.LevelDisc α γ p Jac v' v (n - k.1))) ≃
      {t : Configurations (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v //
        IsTriangleMultiplicity p
          (glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t) n}) := by
  have h₁ : ∀ k, p ∉ (range ∘ α) k := fun k => (h.off k).1
  have h₂ : ∀ k, p ∉ (range ∘ β) k := fun k => (h.off k).2.1
  have h₃ : ∀ k, p ∉ (range ∘ γ) k := fun k => (h.off k).2.2
  have ht := fun t : TriangleClass (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
    (x : SymmetricProductSpace S d) y v => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ t
  obtain ⟨E₁⟩ := nonempty_equiv_of_levels (n := n)
    (fun x' (a : Disc α β Jab x x') => CLS.existsUnique_hasClassMultiplicity h₁ h₂ a.1.1)
    (h.nonneg_ab x)
    (fun (x' : Gen α β) (b : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
      (x' : SymmetricProductSpace S d) y v) => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ b.1.1)
    (fun x' => h.nonneg x' y v) (fun s => ht (spliceFirst s.2.1.1.1 s.2.2.1.1))
    fun x' a b k m hk hm => isTriangleMultiplicity_spliceFirst h₁ h₂ h₃ hk hm
  obtain ⟨E₂⟩ := nonempty_equiv_of_levels (n := n)
    (fun y' (a : Disc β γ Jbc y y') => CLS.existsUnique_hasClassMultiplicity h₂ h₃ a.1.1)
    (h.nonneg_bc y)
    (fun (y' : Gen β γ) (b : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
      (x : SymmetricProductSpace S d) y' v) => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ b.1.1)
    (fun y' => h.nonneg x y' v) (fun s => ht (spliceSecond s.2.1.1.1 s.2.2.1.1))
    fun y' a b k m hk hm => isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ hk hm
  obtain ⟨E₃⟩ := nonempty_equiv_of_levels (n := n)
    (fun (v' : Gen α γ) (a : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
      (x : SymmetricProductSpace S d) y v') => existsUnique_isTriangleMultiplicity h₁ h₂ h₃ a.1.1)
    (h.nonneg x y)
    (fun v' (b : Disc α γ Jac v' v) => CLS.existsUnique_hasClassMultiplicity h₁ h₃ b.1.1)
    (fun v' => h.nonneg_ac v' v) (fun s => ht (spliceThird s.2.1.1.1 s.2.2.1.1))
    fun v' a b k m hk hm => isTriangleMultiplicity_spliceThird h₁ h₂ h₃ hk hm
  let q := fun t => IsTriangleMultiplicity p
    (glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t) n
  exact ⟨((E₁.sumCongr E₂).sumCongr E₃).trans
    (((Equiv.subtypeSum (p := fun t => q (.inl t))).symm.sumCongr (.refl {t // q (.inr t)})).trans
      (Equiv.subtypeSum (p := q)).symm)⟩

variable (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
include hα hβ hγ hαβ hβγ hαγ

/-- **The Leibniz rule of the counts.** -/
theorem convolve_levelCounts [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)]
    (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) :
    let N := fun (x : Gen α β) (y : Gen β γ) (v : Gen α γ) =>
      triangleLevelCount (range ∘ α) (range ∘ β) (range ∘ γ) p K x.1 y.1 v.1
    FlavourLevels.convolve (fun x v' => N x y v') (DiscLevels.count α γ p Jac) x v n =
      FlavourLevels.convolve (DiscLevels.count α β p Jab) (fun x' v => N x' y v) x v n +
        FlavourLevels.convolve (DiscLevels.count β γ p Jbc) (fun y' v => N x y' v) y v n := by
  classical
  intro N
  have := Fintype.ofFinite (Gen α β)
  have := Fintype.ofFinite (Gen β γ)
  have := Fintype.ofFinite (Gen α γ)
  have := h.finite_ab
  have := h.finite_bc
  have := h.finite_ac
  have := h.finite
  have hab : p ∈ offCurves (range ∘ α) (range ∘ β) :=
    by
    simp [offCurves, curveUnion, fun k => (h.off k).1, fun k => (h.off k).2.1]
  have hbc : p ∈ offCurves (range ∘ β) (range ∘ γ) :=
    by
    simp [offCurves, curveUnion, fun k => (h.off k).2.1, fun k => (h.off k).2.2]
  have hac : p ∈ offCurves (range ∘ α) (range ∘ γ) :=
    by
    simp [offCurves, curveUnion, fun k => (h.off k).1, fun k => (h.off k).2.2]
  obtain ⟨E⟩ := h.exists_equiv_configurations x y v n
  have := Finite.of_equiv _ E
  refine (CharTwo.add_eq_zero.1 ?_).symm
  refine Eq.trans ?_ (BrokenCount.natCard_eq_zero_of_fibers
    (fun t : {t : Configurations (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v //
      IsTriangleMultiplicity p
        (glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t) n} =>
      glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t.1) fun ψ => ?_)
  · rw [← Nat.card_congr E]
    simp only [FlavourLevels.convolve, finsum_eq_sum_of_fintype, Nat.card_sum, Nat.cast_add,
      Nat.card_sigma, Nat.cast_sum, Nat.card_prod, Nat.cast_mul, N,
      triangleLevelCount_eq_natCard hα hβ hγ hαβ hβγ hαγ h.off]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      refine Finset.sum_congr rfl fun w _ => ?_ <;>
      rw [← Finset.sum_coe_sort (Finset.Icc 0 n)] <;>
      refine Finset.sum_congr rfl fun k _ => ?_
    · rw [DiscLevels.levelCount_eq_natCard hα hβ hαβ hab (Finset.mem_Icc.1 k.2).1
        (h.finite_ab _ _ _)]
    · rw [DiscLevels.levelCount_eq_natCard hβ hγ hβγ hbc (Finset.mem_Icc.1 k.2).1
        (h.finite_bc _ _ _)]
    · rw [DiscLevels.levelCount_eq_natCard hα hγ hαγ hac
        (by have := (Finset.mem_Icc.1 k.2).2; omega) (h.finite_ac _ _ _)]
  by_cases hψ : IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 ∧
    IsTriangleMultiplicity p ψ n
  · refine Eq.trans (congrArg Nat.cast (Nat.card_congr
      { toFun := fun t => ⟨t.1.1, t.2⟩
        invFun := fun t => ⟨⟨t.1, t.2.symm ▸ hψ.2⟩, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })) (h.even x y v ψ hψ.1)
  · have : IsEmpty {t : {t : Configurations (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K
        x y v // IsTriangleMultiplicity p
          (glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t) n} //
        glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t.1 = ψ} := by
      refine ⟨fun ⟨⟨t, ht⟩, e⟩ => hψ ⟨?_, e ▸ ht⟩⟩
      subst e
      rcases t with ((t | t) | t)
      · exact Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
      · exact Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
      · exact Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ t.2.1.1.2 t.2.2.1.2
    simp

end LevelEnds

end FloerAnalysis.MinusTriangle
