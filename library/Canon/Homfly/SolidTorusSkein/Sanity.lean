/-
Tests for the oriented halves of the skein of the solid torus and its standard elements.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Homfly.TorusSkein.Sanity
import Canon.Homfly.AistonMorton.Sanity
import Canon.Homfly.FramedAnnulus.Sanity
import Canon.Homfly.FramedSkeinAlgebra.Sanity
import Canon.Homfly.FramedCollarAction.Sanity
import Canon.Homfly.IdempotentClosure.Sanity
import Canon.Lemmas.Homfly.FramedSkein.Cables.Action
import Canon.Lemmas.Homfly.FramedSkein.Cables.GenericField
import Canon.Lemmas.Homfly.FramedSkein.Cables.Meridian
import Canon.Lemmas.Homfly.FramedSkein.Cables.TorusWord
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Fundamental
import Canon.Lemmas.Homfly.FramedSkein.CollarModule
import Canon.Lemmas.Homfly.FramedSkein.ShellDecorateDegree
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Annulus
import Canon.Lemmas.Homfly.FramedSkein.Spanning.HeckeClosure
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Reverse
import Canon.Lemmas.Homfly.FramedSkein.BoundaryAction
import Canon.Lemmas.FurtherNotions.AnnulusBasis.Basis
import Canon.Lemmas.FurtherNotions.SolidTorus.Action
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Independence.CoreClosure
import Canon.Lemmas.SkeinStructure.Independence.EmbeddingParameters
import Canon.Lemmas.SkeinStructure.Independence.OrderedProducts
import Canon.Lemmas.SkeinStructure.Meridian.ClosureEigen
import Canon.Lemmas.SkeinStructure.SolidTorus.Generation
import Canon.Lemmas.SkeinStructure.SolidTorus.HorizontalProducts
import Canon.Lemmas.SkeinStructure.SolidTorus.Polynomial
import Canon.Lemmas.SkeinStructure.SolidTorus.Split
import Canon.Lemmas.SkeinStructure.TorusLoops.Relations
import Canon.SymmetricFunction.Ring

/-!
# Tests for `Homfly.FramedAnnulus` in the solid torus

* The values of `A_m` for small `|m|`, and the reversed core.
* `A_m` is one curve of winding number `m`; at the crossing of `A_2` the strand from the slot `1` is
  the upper one, and the skein relation gives `A_2 - σ̂⁻¹ = (s - s⁻¹) A_1²`, so
  `(s + s⁻¹) P_2 = 2 A_2 - (s - s⁻¹) A_1²`, and `A_2` is not the curve with the negative crossing.
* At `(a, z, δ) = (1, 0, g 0)` the product of a function `g` of the degrees of the components
  around the core is a homomorphism on `C`.  It separates the two orientations: `A_1` lies in
  `C⁺` and not in `C⁻`, and `A_(-1)` the other way round, and closures with other numbers of
  turns are different.
* The word `σ_(m-1) ⋯ σ₁` closes to `A_m` as well.  `A_2` is no polynomial in `A_1`.
* Reversal keeps the sign of a crossing: the reversed closures obey the same skein relation.
* Along the boundary the empty link acts by the identity, and a curve of class `(p, q)` goes to a
  curve of degree `p` around the core: the meridian is `(0, 1)` and not `(1, 0)`.
* `C⁺` is the span of the closed braids and `C⁻` that of the reversed ones; reversal takes `C⁺` onto
  `C⁻` and `A_m` to `A_(-m)`.  The `A_m` with `m > 0` generate `C⁺`, those with `m < 0` generate
  `C⁻`.
* `C⁺` and `C⁻` together are everything; over `ℚ(s, v)` neither is everything, the core run the
  wrong way being outside, `C` is their tensor product, the `A_m` generate it freely, and `C⁻` is the
  ring of symmetric functions, with the reversed closed idempotents as the Schur functions.
* The action is an algebra homomorphism into endomorphisms; a decoration of `(1, 0)` multiplies,
  the meridian takes the empty link to `δ` and the slope `(1, k)` takes it to `v^k` times the core.
* With the core along `(0, 1)` a decoration of `(0, 1)` multiplies, `(-1, 0)` is a meridian and
  `(-k, 1)` takes the empty link to `v^k` times the core.  There `P_(0,1)` adds one cell to the
  closed idempotents, which are eigenvectors of `P_(1,0)` and `P_(-1,0)`, of values `s_(μ,∅)` and
  `s_(∅,μ)`.  They belong to a basis, indexed by pairs of diagrams, of eigenvectors of both
  meridians, on which `P_(0,1)` and `P_(0,-1)` add and take away cells.
* `Q` of a diagram is unique, `2 Q_(2) - Q_(1)² = P_2` as for power sums and Schur functions.
* `Q` of the empty diagram is `1` and nothing else, and `Q` of a row of two cells is
  `(σ^0 + s σ) / (1 + s²)`, the closures being taken.
* The skein of the annulus in the plane has the same `Q`, the relation being
  `Homfly.Annulus.IsIdempotentClosure` there.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open scoped Manifold ContDiff
open Skein Braid Braid.ClosedBraid

variable {R : Type*} [CommRing R] (a z δ : R) {K : Type*} [Field K] (v s : Kˣ) {n : ℕ}

/-- The reversed closure of the trivial braid on one strand is the core run clockwise. -/
theorem closureReversed_nil :
    ∃ h, closureReversed a z δ ([] : List (Fin (1 - 1) × Bool)) =
      FramedSkein.mk _ a z δ
        (fun _ (p : ℝ × ℝ) => ((Circle.exp (-(2 * Real.pi * p.1)), -1 + 8⁻¹ * p.2), (0 : ℝ)) :
          Fin (numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool)))) → ℝ × ℝ →
            (Circle × ℝ) × ℝ) h := by
  have e : (fun i (p : ℝ × ℝ) => braidBands ([] : List (Fin (1 - 1) × Bool)) i (-p.1, p.2)) =
      fun _ (p : ℝ × ℝ) => ((Circle.exp (-(2 * Real.pi * p.1)), -1 + 8⁻¹ * p.2), (0 : ℝ)) := by
    funext i p
    rw [braidBands_nil]
    simp [coreBand]
  refine ⟨e ▸ IsBandFamily.comp_reverse (isBandFamily_braidBands _), ?_⟩
  unfold closureReversed
  congr 1

/-- The values of `A_m` for small `m`. -/
theorem windingClosure_values :
    windingClosure v s 1 = closure _ _ _ ([] : List (Fin (1 - 1) × Bool)) ∧
      windingClosure v s (-1) = closureReversed _ _ _ ([] : List (Fin (1 - 1) × Bool)) ∧
      windingClosure v s 2 = closure _ _ _ [((0 : Fin (2 - 1)), true)] ∧
      windingClosure v s (-3) =
        closureReversed _ _ _ [((0 : Fin (3 - 1)), true), ((1 : Fin (3 - 1)), true)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [windingClosure, List.ofFn_succ]

/-- Without strands the closure is the empty link, so `A_0 = 1`. -/
theorem closure_zero_strands (hn : n = 0) (w : List (Fin (n - 1) × Bool)) :
    closure a z δ w = (1 : FramedSkeinAlgebra Skein.annulusOrientation a z δ) := by
  subst hn
  have h0 : numCycles (strandPerm w) = 0 := by
    rw [numCycles, Finset.card_eq_zero]
    exact Finset.eq_empty_of_forall_notMem fun k => k.elim0
  exact FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr h0)
    fun i => (finCongr h0 i).elim0)

/-- The value of such a homomorphism on closed braids and on reversed closed braids. -/
theorem degree_algHom_closure (g : ℤ → R)
    {Φ : FramedSkeinAlgebra Skein.annulusOrientation a z δ →ₐ[R] R}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i)) →
          Φ (FramedSkein.mk _ a z δ b hb) = ∏ i, g (d i))
    (w : List (Fin (n - 1) × Bool)) :
    Φ (closure a z δ w) = ∏ c : Fin (numCycles (strandPerm w)),
        g (Function.minimalPeriod (strandPerm w) (cycleMin (strandPerm w) c)) ∧
      Φ (closureReversed a z δ w) = ∏ c : Fin (numCycles (strandPerm w)),
        g (-(Function.minimalPeriod (strandPerm w) (cycleMin (strandPerm w) c) : ℤ)) :=
  ⟨hΦ _ _ _ _ (hasDegree_braidBands w), hΦ _ _ _ _ fun c => (hasDegree_braidBands w c).neg⟩

/-- The values on the core run either way. -/
theorem degree_algHom_core (g : ℤ → R)
    {Φ : FramedSkeinAlgebra Skein.annulusOrientation a z δ →ₐ[R] R}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i)) →
          Φ (FramedSkein.mk _ a z δ b hb) = ∏ i, g (d i)) :
    Φ (closure a z δ ([] : List (Fin (1 - 1) × Bool))) = g 1 ∧
      Φ (closureReversed a z δ ([] : List (Fin (1 - 1) × Bool))) = g (-1) := by
  obtain ⟨h₁, h₂⟩ := degree_algHom_closure a z δ g hΦ ([] : List (Fin (1 - 1) × Bool))
  exact ⟨h₁.trans (prod_degree_core g).1, h₂.trans (prod_degree_core g).2⟩

/-- The core and the core run backwards have different classes. -/
theorem closureReversed_ne_closure :
    closureReversed (1 : ℚ) 0 0 ([] : List (Fin (1 - 1) × Bool)) ≠
      closure (1 : ℚ) 0 0 ([] : List (Fin (1 - 1) × Bool)) := by
  obtain ⟨Φ, hΦ⟩ := exists_degree_algHom (1 : ℚ) 0 0 (fun k : ℤ => if k = 1 then (1 : ℚ) else 0)
    rfl rfl rfl
  obtain ⟨h₁, h₂⟩ := degree_algHom_core _ _ _ (fun k : ℤ => if k = 1 then (1 : ℚ) else 0) hΦ
  intro h
  rw [h, h₁] at h₂
  norm_num at h₂

/-- `A_1` is the core run counterclockwise, here at `v = s = 1` over `ℚ`. -/
theorem windingClosure_one_rat :
    windingClosure (1 : ℚˣ) 1 1 = closure _ _ _ ([] : List (Fin (1 - 1) × Bool)) :=
  (windingClosure_values _ _).1

/-- The closed braids lie in the subalgebra of their direction. -/
theorem closure_mem (w : List (Fin (n - 1) × Bool)) :
    closure _ _ _ w ∈ positiveSubalgebra v s ∧ closureReversed _ _ _ w ∈ negativeSubalgebra v s :=
  ⟨Algebra.subset_adjoin ⟨n, w, rfl⟩, Algebra.subset_adjoin ⟨n, w, rfl⟩⟩

/-- `A_1` lies in `C⁺` and not in `C⁻`, and `A_(-1)` in `C⁻` and not in `C⁺`. -/
theorem windingClosure_mem :
    (windingClosure (1 : ℚˣ) 1 1 ∈ positiveSubalgebra (1 : ℚˣ) 1 ∧
      windingClosure (1 : ℚˣ) 1 1 ∉ negativeSubalgebra (1 : ℚˣ) 1) ∧
    (windingClosure (1 : ℚˣ) 1 (-1) ∈ negativeSubalgebra (1 : ℚˣ) 1 ∧
      windingClosure (1 : ℚˣ) 1 (-1) ∉ positiveSubalgebra (1 : ℚˣ) 1) := by
  obtain ⟨hv1, hv2, -⟩ := windingClosure_values (1 : ℚˣ) 1
  -- the homomorphisms of `k ↦ [k = e]` and of `0`
  have key : ∀ e : ℤ, e ≠ 0 → ∃ Φ Φ₀ : AnnulusAlgebra (1 : ℚˣ) 1 →ₐ[ℚ] ℚ,
      Φ (windingClosure (1 : ℚˣ) 1 1) = (if 1 = e then 1 else 0) ∧
      Φ (windingClosure (1 : ℚˣ) 1 (-1)) = (if -1 = e then 1 else 0) ∧
      Φ₀ (windingClosure (1 : ℚˣ) 1 1) = 0 ∧ Φ₀ (windingClosure (1 : ℚˣ) 1 (-1)) = 0 ∧
      (e < 0 → positiveSubalgebra (1 : ℚˣ) 1 ≤ AlgHom.equalizer Φ Φ₀) ∧
      (0 < e → negativeSubalgebra (1 : ℚˣ) 1 ≤ AlgHom.equalizer Φ Φ₀) := by
    intro e he
    obtain ⟨Φ, hΦ⟩ := exists_degree_algHom (↑(1 : ℚˣ)⁻¹ : ℚ) (((1 : ℚˣ) : ℚ) - ↑(1 : ℚˣ)⁻¹)
      ((↑(1 : ℚˣ)⁻¹ - ((1 : ℚˣ) : ℚ)) / (((1 : ℚˣ) : ℚ) - ↑(1 : ℚˣ)⁻¹))
      (fun k : ℤ => if k = e then (1 : ℚ) else 0) (by simp) (by simp) (by simp [he.symm])
    obtain ⟨Φ₀, hΦ₀⟩ := exists_degree_algHom (↑(1 : ℚˣ)⁻¹ : ℚ) (((1 : ℚˣ) : ℚ) - ↑(1 : ℚˣ)⁻¹)
      ((↑(1 : ℚˣ)⁻¹ - ((1 : ℚˣ) : ℚ)) / (((1 : ℚˣ) : ℚ) - ↑(1 : ℚˣ)⁻¹))
      (fun _ : ℤ => (0 : ℚ)) (by simp) (by simp) (by simp)
    refine ⟨Φ, Φ₀, ?_, ?_, ?_, ?_, fun hneg => Algebra.adjoin_le ?_,
      fun hpos => Algebra.adjoin_le ?_⟩
    · rw [hv1]; exact (degree_algHom_core _ _ _ (fun k : ℤ => if k = e then (1 : ℚ) else 0) hΦ).1
    · rw [hv2]; exact (degree_algHom_core _ _ _ (fun k : ℤ => if k = e then (1 : ℚ) else 0) hΦ).2
    · rw [hv1]; exact (degree_algHom_core _ _ _ (fun _ : ℤ => (0 : ℚ)) hΦ₀).1
    · rw [hv2]; exact (degree_algHom_core _ _ _ (fun _ : ℤ => (0 : ℚ)) hΦ₀).2
    all_goals
      rintro _ ⟨n, w, rfl⟩
      simp only [SetLike.mem_coe, AlgHom.mem_equalizer]
    · rw [(degree_algHom_closure _ _ _ (fun k : ℤ => if k = e then (1 : ℚ) else 0) hΦ w).1,
      (degree_algHom_closure _ _ _ (fun _ : ℤ => (0 : ℚ)) hΦ₀ w).1]
      exact Finset.prod_congr rfl fun c _ => if_neg (by omega)
    · rw [(degree_algHom_closure _ _ _ (fun k : ℤ => if k = e then (1 : ℚ) else 0) hΦ w).2,
      (degree_algHom_closure _ _ _ (fun _ : ℤ => (0 : ℚ)) hΦ₀ w).2]
      exact Finset.prod_congr rfl fun c _ => if_neg (by omega)
  refine ⟨⟨hv1 ▸ (closure_mem _ _ _).1, fun h => ?_⟩, hv2 ▸ (closure_mem _ _ _).2, fun h => ?_⟩
  · obtain ⟨Φ, Φ₀, h₁, -, h₀, -, -, hle⟩ := key 1 one_ne_zero
    have := hle one_pos h
    rw [AlgHom.mem_equalizer, h₁, h₀, if_pos rfl] at this
    exact one_ne_zero this
  · obtain ⟨Φ, Φ₀, -, h₁, -, h₀, hle, -⟩ := key (-1) (by norm_num)
    have := hle (by norm_num) h
    rw [AlgHom.mem_equalizer, h₁, h₀, if_pos rfl] at this
    exact one_ne_zero this

/-- `A_m` is one curve winding `m` times around the core: a function of the degrees of the
components takes it to its value at `m`. -/
theorem degree_algHom_windingClosure (g : ℤ → K) {Φ : AnnulusAlgebra v s →ₐ[K] K}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i)) →
          Φ (FramedSkein.mk _ _ _ _ b hb) = ∏ i, g (d i))
    {m : ℤ} (hm : m ≠ 0) : Φ (windingClosure v s m) = g m := by
  set w : List (Fin (m.natAbs - 1) × Bool) :=
    List.ofFn fun l : Fin (m.natAbs - 1) => (l, true) with hw
  have hcw : w = crossingWord m.natAbs (m.natAbs - 1) := by simp [hw, crossingWord]
  have h1 : numCycles (strandPerm w) = 1 := by
    rw [hcw]; exact LoopBands.numCycles_crossingWord (by omega)
  have : Subsingleton (Fin (numCycles (strandPerm w))) := Fin.subsingleton_iff_le_one.2 h1.le
  have hper : ∀ c, Function.minimalPeriod (strandPerm w) (cycleMin (strandPerm w) c) = m.natAbs :=
    fun c => by
      have e := Braid.sum_minimalPeriod (strandPerm w) (cycleMin (strandPerm w))
        (existsUnique_sameCycle_cycleMin (strandPerm w))
      rwa [Fintype.sum_subsingleton _ c] at e
  obtain ⟨h₂, h₃⟩ := degree_algHom_closure _ _ _ g hΦ w
  unfold windingClosure
  split_ifs with h
  · refine h₂.trans ?_
    rw [Fintype.prod_subsingleton _ ⟨0, by omega⟩, hper, Int.natCast_natAbs, abs_of_nonneg h]
  · refine h₃.trans ?_
    rw [Fintype.prod_subsingleton _ ⟨0, by omega⟩, hper, Int.natCast_natAbs,
      abs_of_neg (by omega), neg_neg]

/-- Read from the other end the word `σ₁ ⋯ σ_(n-1)` closes to the same element. -/
theorem closure_generators_reverse :
    closure a z δ (List.ofFn fun l : Fin (n - 1) => (l, true)).reverse =
      closure a z δ (List.ofFn fun l : Fin (n - 1) => (l, true)) := by
  let L := List.finRange (n - 1)
  have hL : (List.ofFn fun l : Fin (n - 1) => (l, true)) = L.map fun l => (l, true) :=
    List.ofFn_eq_map
  have hmk : ∀ l : List (Fin (n - 1)), closure a z δ (l.map fun i => (i, true)) =
      closureBraid a z δ (l.map BraidGroup.σ).prod := fun l => by
    rw [← closureBraid_mk]
    congr 1
    induction l with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons i l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, ← ih, ← BraidGroup.mk_of, ← map_mul]
      rfl
  -- the generators from the number `j` on are read backwards, before the others
  have key : ∀ j ≤ n - 1, closureBraid a z δ (((L.drop j).reverse.map BraidGroup.σ).prod *
      ((L.take j).map BraidGroup.σ).prod) = closureBraid a z δ (L.map BraidGroup.σ).prod := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => rw [List.drop_of_length_le (by simp [L]), List.take_of_length_le (by simp [L])]; simp
    | of_succ j hj ih =>
      have hlen : j < L.length := by simpa [L] using hj
      rw [← ih, ← List.take_concat_get' L j hlen, List.drop_eq_getElem_cons hlen]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
        List.prod_singleton]
      rw [closureBraid_mul_comm, ← mul_assoc, ← mul_assoc]
      congr 2
      refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
      obtain ⟨p, hp, rfl⟩ := List.mem_take_iff_getElem.1 hx'
      obtain ⟨q, hq, rfl⟩ := List.mem_drop_iff_getElem.1 (List.mem_reverse.1 hy')
      exact BraidGroup.σ_comm (by simp [L]; omega)
  rw [hL, ← List.map_reverse, hmk, hmk, ← key 0 (Nat.zero_le _)]
  simp

/-- The braid `σ_(m-1) ⋯ σ₁` closes to `A_m`, as `σ₁ ⋯ σ_(m-1)` does. -/
theorem windingClosure_eq_closure_reverse (m : ℕ) :
    windingClosure v s m =
      closure _ _ _ (List.ofFn fun l : Fin (m - 1) => (l, true)).reverse := by
  rw [closure_generators_reverse, windingClosure, if_pos (Int.natCast_nonneg m)]
  rfl

/-- In particular `A_2` is one curve which winds twice. -/
theorem degree_windingClosure_two_rat {Φ : AnnulusAlgebra (1 : ℚˣ) 1 →ₐ[ℚ] ℚ}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i)) →
          Φ (FramedSkein.mk _ _ _ _ b hb) = ∏ i, if d i = 2 then (1 : ℚ) else 0) :
    Φ (windingClosure (1 : ℚˣ) 1 2) = 1 :=
  (degree_algHom_windingClosure (1 : ℚˣ) 1 (fun k : ℤ => if k = 2 then (1 : ℚ) else 0) hΦ
    two_ne_zero).trans (by simp)

/-- The curve `A_2` is no polynomial in the core `A_1`: a homomorphism takes `A_1` to `0` and
`A_2` to `1`. -/
theorem exists_algHom_windingClosure_two :
    ∃ Φ : AnnulusAlgebra (1 : ℚˣ) 1 →ₐ[ℚ] ℚ,
      Φ (windingClosure (1 : ℚˣ) 1 1) = 0 ∧ Φ (windingClosure (1 : ℚˣ) 1 2) = 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_degree_algHom (↑(1 : ℚˣ)⁻¹ : ℚ) (((1 : ℚˣ) : ℚ) - ↑(1 : ℚˣ)⁻¹)
    ((↑(1 : ℚˣ)⁻¹ - ((1 : ℚˣ) : ℚ)) / (((1 : ℚˣ) : ℚ) - ↑(1 : ℚˣ)⁻¹))
    (fun k : ℤ => if k = 2 then (1 : ℚ) else 0) (by simp) (by simp) (by simp)
  have h := fun m hm => degree_algHom_windingClosure (1 : ℚˣ) 1
    (fun k : ℤ => if k = 2 then (1 : ℚ) else 0) hΦ (m := m) hm
  exact ⟨Φ, (h 1 one_ne_zero).trans (by simp), (h 2 two_ne_zero).trans (by simp)⟩

/-- The curve winding twice clockwise lies in `C⁻`. -/
theorem windingClosure_neg_two_mem_rat :
    windingClosure (1 : ℚˣ) 1 (-2) ∈ negativeSubalgebra (1 : ℚˣ) 1 :=
  (closure_mem _ _ _).2

/-- The skein relation at the one crossing of `A_2`: that crossing is positive, and smoothing it
leaves two cores. -/
theorem windingClosure_two_skein :
    windingClosure v s 2 - closure _ _ _ [((0 : Fin (2 - 1)), false)] =
      ((s : K) - ↑s⁻¹) • (windingClosure v s 1 * windingClosure v s 1) := by
  obtain ⟨h₁, -, h₂, -⟩ := windingClosure_values v s
  rw [h₁, h₂]
  exact closure_crossing_sub _ _ _

/-- Halfway through a generator its two strands have made a quarter turn. -/
theorem turnAngle_values : turnAngle true 0 = 0 ∧ turnAngle true (1 / 2) = -(Real.pi / 2) := by
  have h : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  refine ⟨by simp [turnAngle], ?_⟩
  rw [turnAngle, Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, cond_true]
  field_simp
  norm_num

/-- The crossing of `A_2` is positive: at the angle `π` the strand which moves from `-1` to `-2`
across the annulus lies at the height `1 / 2`, above that which moves from `-2` to `-1`. -/
theorem windingClosure_two_band :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b), n = 1 ∧
      windingClosure v s 2 = FramedSkein.mk _ _ _ _ b hb ∧ ∀ i,
        b i (0, 0) = ((Circle.exp 0, -2), 0) ∧
        b i (1 / 4, 0) = ((Circle.exp Real.pi, -(3 / 2)), -(1 / 2)) ∧
        b i (1 / 2, 0) = ((Circle.exp (2 * Real.pi), -1), 0) ∧
        b i (3 / 4, 0) = ((Circle.exp (3 * Real.pi), -(3 / 2)), 1 / 2) := by
  let w : List (Fin (2 - 1) × Bool) := [(0, true)]
  have hρ : strandPerm w = Equiv.swap 0 1 := (one_mul _).trans rfl
  refine ⟨numCycles (strandPerm w), braidBands w, isBandFamily_braidBands w, ?_,
    (windingClosure_values v s).2.2.1, fun i => ?_⟩
  · rw [hρ]
    decide
  have h0 : cycleMin (strandPerm w) i = 0 := by
    have h₁ : cycleMins (strandPerm w) = {0} := by rw [hρ]; decide
    exact Finset.mem_singleton.1 (h₁.le (Finset.orderEmbOfFin_mem (cycleMins (strandPerm w)) rfl i))
  have hp : Function.minimalPeriod (strandPerm w) 0 = 2 := by
    rw [hρ]
    exact Function.minimalPeriod_eq_prime (by simp [Function.IsPeriodicPt, Function.IsFixedPt])
      (by simp [Function.IsFixedPt])
  have key : ∀ (x : ℝ) (j : ℕ) (t : ℝ), 2 * x = j + t → 0 ≤ t → t < 1 →
      braidBands w i (x, 0) = ((Circle.exp (4 * x * Real.pi),
        -(pagePos 2 (halfTurn (0, true) ((strandPerm w ^ j) 0) t)).1),
          (pagePos 2 (halfTurn (0, true) ((strandPerm w ^ j) 0) t)).2) := by
    intro x j t hx ht ht'
    have hθ : ClosedBraidBand.angle w 0 x / (2 * Real.pi) = (j : ℤ) + t := by
      rw [ClosedBraidBand.angle, hp]
      field_simp
      push_cast
      linarith
    have hf : ⌊(j : ℤ) + t⌋ = j := by
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨ht, ht'⟩, add_zero]
    have hr : Int.fract ((j : ℤ) + t) = t := by
      rw [Int.fract_intCast_add, Int.fract_eq_self.2 ⟨ht, ht'⟩]
    have hs : strandPos w 0 (ClosedBraidBand.angle w 0 x) =
        pagePos 2 (halfTurn (0, true) ((strandPerm w ^ j) 0) t) := by
      rw [strandPos, hθ, hf, hr, zpow_natCast]
      simp [w, strand, ht'.le]
    rw [braidBands, h0, ClosedBraidBand.band, hs, mul_zero, add_zero, ClosedBraidBand.angle, hp]
    congr 3
    push_cast
    ring
  have hI : Complex.exp (-(Real.pi / 2 * Complex.I)) = -Complex.I := by
    rw [← neg_mul, ← neg_div]
    exact Complex.exp_neg_pi_div_two_mul_I
  refine ⟨(key 0 0 0 (by simp) le_rfl one_pos).trans ?_,
    (key (1 / 4) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num)).trans ?_,
    (key (1 / 2) 1 0 (by norm_num) le_rfl one_pos).trans ?_,
    (key (3 / 4) 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)).trans ?_⟩
  all_goals
    norm_num [hρ, pagePos, halfTurn, turnAngle_values, hI]

/-- Reversing all strings keeps the sign of a crossing: the reversed closures obey the skein
relation with the same `z`. -/
theorem closureReversed_crossing_sub :
    closureReversed a z δ [((0 : Fin (2 - 1)), true)] -
        closureReversed a z δ [((0 : Fin (2 - 1)), false)] =
      z • (closureReversed a z δ ([] : List (Fin (1 - 1) × Bool)) *
        closureReversed a z δ ([] : List (Fin (1 - 1) × Bool))) := by
  obtain ⟨Φ, hΦ⟩ := FramedSkeinAlgebra.exists_reverse (o := Skein.annulusOrientation)
    (a := a) (z := z) (δ := δ)
  have hrev : ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool)),
      Φ (closure a z δ w) = closureReversed a z δ w := fun w => hΦ _ _ _
  have e := congrArg Φ (closure_crossing_sub a z δ)
  rwa [map_sub, map_smul, map_mul, hrev, hrev, hrev] at e

/-- The identity `(s + s⁻¹) P_2 = 2 A_2 - (s - s⁻¹) A_1²`. -/
theorem windingClosure_two_powerSum (h : (s : K) + ↑s⁻¹ ≠ 0) :
    ((s : K) + ↑s⁻¹) • powerSum v s 2 =
      (2 : K) • windingClosure v s 2 -
        ((s : K) - ↑s⁻¹) • (windingClosure v s 1 * windingClosure v s 1) := by
  obtain ⟨h₁, -, h₂, -⟩ := windingClosure_values v s
  rw [h₁, h₂, powerSum_two_recursion v s h, powerSum_one]

/-- At `v = -i`, `s = i` the curve with one negative crossing is another class than `A_2`. -/
theorem windingClosure_two_ne_negative :
    windingClosure (-Units.mk0 Complex.I Complex.I_ne_zero) (Units.mk0 Complex.I Complex.I_ne_zero)
        2 ≠ closure _ _ _ [((0 : Fin (2 - 1)), false)] := by
  obtain ⟨h₁, -, h₂, -⟩ := windingClosure_values (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.mk0 Complex.I Complex.I_ne_zero)
  obtain ⟨e₁, e₂, e₃⟩ := parameters_at_I (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.mk0 Complex.I Complex.I_ne_zero) (by simp) (by simp)
  intro h
  have e := windingClosure_two_skein (-Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.mk0 Complex.I Complex.I_ne_zero)
  rw [h, sub_self, eq_comm, smul_eq_zero, h₁, ← closure_two_nil] at e
  exact e.elim (by rw [e₂]; simp) (closure_ne_zero _ e₁ e₂ e₃)

/-- Along the boundary the empty link acts by the identity. -/
theorem boundaryAction_one : boundaryAction v s 1 = LinearMap.id := by
  rw [boundaryAction_eq_collarAction]
  exact FramedSkein.collarAction_one _ _ _ Skein.Lens.isCollarOfEnd_shell

/-- The curve of class `(p, q)` of the boundary, glued to the empty link, has the degree `p`
around the core. -/
theorem degree_boundaryAction_decorate (g : ℤ → K)
    {Φ : AnnulusAlgebra v s →ₐ[K] K}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i)) →
          Φ (FramedSkein.mk _ _ _ _ b hb) = ∏ i, g (d i))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Φ (boundaryAction v s (TorusAlgebra.decorate _ _ _ γ
        (closure _ _ _ ([] : List (Fin (1 - 1) × Bool)))) 1) = g (γ 0 0) := by
  rw [boundaryAction_eq_collarAction]
  exact degree_collarAction_decorate_core _ _ _ g hΦ γ

/-- In particular the curve `(1, 0)` runs once around the core. -/
theorem degree_boundaryAction_longitude_rat {Φ : AnnulusAlgebra (1 : ℚˣ) 1 →ₐ[ℚ] ℚ}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i)) →
          Φ (FramedSkein.mk _ _ _ _ b hb) = ∏ i, if d i = 1 then (1 : ℚ) else 0) :
    Φ (boundaryAction (1 : ℚˣ) 1 (TorusAlgebra.decorate _ _ _ 1
        (closure _ _ _ ([] : List (Fin (1 - 1) × Bool)))) 1) = 1 :=
  (degree_boundaryAction_decorate (1 : ℚˣ) 1 (fun k : ℤ => if k = 1 then (1 : ℚ) else 0) hΦ
    1).trans (by simp)

/-- So the curve `(1, 0)` is not the meridian: glued to the empty link it is not what `(0, 1)`
is. -/
theorem boundaryAction_longitude_ne_meridian :
    boundaryAction (1 : ℚˣ) 1 (TorusAlgebra.decorate _ _ _ 1
        (closure _ _ _ ([] : List (Fin (1 - 1) × Bool)))) 1 ≠
      boundaryAction (1 : ℚˣ) 1 (TorusAlgebra.decorate _ _ _
        (⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (closure _ _ _ ([] : List (Fin (1 - 1) × Bool)))) 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_degree_algHom (↑(1 : ℚˣ)⁻¹ : ℚ) (((1 : ℚˣ) : ℚ) - ↑(1 : ℚˣ)⁻¹)
    ((↑(1 : ℚˣ)⁻¹ - ((1 : ℚˣ) : ℚ)) / (((1 : ℚˣ) : ℚ) - ↑(1 : ℚˣ)⁻¹))
    (fun k : ℤ => if k = 1 then (1 : ℚ) else 0) (by simp) (by simp) (by simp)
  intro h
  have h' := (degree_boundaryAction_decorate (1 : ℚˣ) 1
    (fun k : ℤ => if k = 1 then (1 : ℚ) else 0) hΦ 1).symm.trans ((congrArg Φ h).trans
      (degree_boundaryAction_decorate (1 : ℚˣ) 1
        (fun k : ℤ => if k = 1 then (1 : ℚ) else 0) hΦ _))
  simp at h'

/-- For a row of two cells `Q` is the closure of `(1 + s σ) / (1 + s²)`. -/
theorem isIdempotentClosure_row_two (h : (s : K) * s + 1 ≠ 0) :
    IsIdempotentClosure v s (YoungDiagram.ofRowLens [2] (by decide))
      (((s : K) * s + 1)⁻¹ • (closure _ _ _ ([] : List (Fin (2 - 1) × Bool)) +
        (s : K) • closure _ _ _ [((0 : Fin (2 - 1)), true)])) := by
  classical
  have hl : (YoungDiagram.ofRowLens [2] (by decide)).rowLen 1 = 0 := by
    by_contra hne
    have := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne)
    simp [YoungDiagram.mem_ofRowLens] at this
  set σ := SkeinAlgebra.ofBraid (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹)
    (Braid.BraidGroup.σ (n := 2) 0) with hσ
  let e : SkeinAlgebra K (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹) 2 :=
    aistonMortonElement (1 : Kˣ) s (YoungDiagram.ofRowLens [2] (by decide))
  have key : (∑ π : Equiv.Perm (Fin 2), ((↑((1 : Kˣ)⁻¹ * s) : K) ^ Garside.Perm.invCount π) •
      SkeinAlgebra.ofBraid (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹) (Hecke.positivePermBraid π)) =
      1 + (s : K) • σ := by
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide), AistonMortonSanity.positivePermBraid_one,
      Garside.Perm.invCount_one, pow_zero, one_smul, map_one,
      show Hecke.positivePermBraid (Equiv.swap (0 : Fin 2) 1) =
        Braid.BraidGroup.σ (n := 2) 0 from Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 1) 0,
      show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide, pow_one,
      show ((1 : Kˣ)⁻¹ * s) = s by simp]
  have he : e = 1 + (s : K) • σ :=
    (AistonMortonSanity.aistonMortonElement_row (1 : Kˣ) s _ hl).trans key
  have hw : SkeinAlgebra.ofBraid (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹)
      (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), true)])) = σ := rfl
  let f : List (Fin (2 - 1) × Bool) →₀ K :=
    Finsupp.single [] 1 + Finsupp.single [((0 : Fin (2 - 1)), true)] (s : K)
  have hf : f.sum (fun w c => c • SkeinAlgebra.ofBraid (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹)
      (Braid.BraidGroup.mk 2 (FreeGroup.mk w))) = 1 + (s : K) • σ := by
    rw [Finsupp.sum_add_index (by simp) (by intros; exact add_smul _ _ _),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), hw,
      one_smul, ← FreeGroup.one_eq_mk, map_one, map_one]
  have hcl : f.sum (fun w c => c • closure (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) w) =
      closure _ _ _ ([] : List (Fin (2 - 1) × Bool)) +
        (s : K) • closure _ _ _ [((0 : Fin (2 - 1)), true)] := by
    rw [Finsupp.sum_add_index (by simp) (by intros; exact add_smul _ _ _),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul]
  refine ⟨(s : K) * s + 1, f, h, ?_, he.trans hf.symm, (smul_inv_smul₀ h _).trans hcl.symm⟩
  show e * e = ((s : K) * s + 1) • e
  rw [he, mul_add, mul_one, mul_smul_comm, add_mul, one_mul, smul_mul_assoc, hσ,
    SkeinAlgebra.σ_mul_self, smul_add, Algebra.algebraMap_eq_smul_one]
  simp only [Units.val_one, one_mul, smul_smul, smul_add,
    Units.val_inv_eq_inv_val]
  have hs : (s : K) ≠ 0 := s.ne_zero
  match_scalars <;> field_simp <;> ring

/-- At `v = s = 1` over `ℚ` this is half the sum of the two closures. -/
theorem isIdempotentClosure_row_two_rat :
    IsIdempotentClosure (1 : ℚˣ) 1 (YoungDiagram.ofRowLens [2] (by decide))
      ((1 / 2 : ℚ) • (closure _ _ _ ([] : List (Fin (2 - 1) × Bool)) +
        closure _ _ _ [((0 : Fin (2 - 1)), true)])) := by
  simpa [one_add_one_eq_two] using isIdempotentClosure_row_two (1 : ℚˣ) 1 (by norm_num)

/-- The only `Q` of the empty diagram is `1`. -/
theorem isIdempotentClosure_bot (hμ : (⊥ : YoungDiagram).cells.card = 0)
    (Q : AnnulusAlgebra v s) : IsIdempotentClosure v s ⊥ Q ↔ Q = 1 := by
  classical
  have hall : ∀ w : List (Fin ((⊥ : YoungDiagram).cells.card - 1) × Bool), w = [] := fun w =>
    List.eq_nil_iff_forall_not_mem.2 fun x => absurd x.1.2 (by omega)
  have hone : aistonMortonElement (1 : Kˣ) s (⊥ : YoungDiagram) = 1 := by
    have : IsEmpty (Fin (⊥ : YoungDiagram).cells.card) := ⟨fun i => absurd i.2 (by omega)⟩
    rw [AistonMortonSanity.aistonMortonElement_row (1 : Kˣ) s _ (by simp [YoungDiagram.rowLen]),
      Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin (⊥ : YoungDiagram).cells.card)),
      AistonMortonSanity.positivePermBraid_one, Garside.Perm.invCount_one, pow_zero, one_smul,
      map_one]
  -- the Hecke algebra without strands has a homomorphism onto the field
  have hnt : Nontrivial (SkeinAlgebra K (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹)
      (⊥ : YoungDiagram).cells.card) :=
    (RingQuot.liftAlgHom K ⟨MonoidAlgebra.lift K K _ (1 : Braid.BraidGroup _ →* K),
      fun x y hxy => absurd hxy.choose.2 (by omega)⟩).toRingHom.domain_nontrivial
  have hsum : ∀ f : List (Fin ((⊥ : YoungDiagram).cells.card - 1) × Bool) →₀ K,
      f = Finsupp.single [] (f []) := fun f => Finsupp.ext fun w => by
    rw [hall w, Finsupp.single_eq_same]
  constructor
  · rintro ⟨α, f, hα, he, hf, hQ⟩
    rw [hsum f, Finsupp.sum_single_index (by exact zero_smul _ _)] at hf hQ
    rw [hone, one_mul] at he
    rw [hone, ← FreeGroup.one_eq_mk, map_one, map_one] at hf
    have hα1 : α = 1 := (algebraMap K (SkeinAlgebra K (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹)
      (⊥ : YoungDiagram).cells.card)).injective (by
        rw [Algebra.algebraMap_eq_smul_one, ← he, map_one])
    have hf1 : f [] = 1 := (algebraMap K (SkeinAlgebra K (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹)
      (⊥ : YoungDiagram).cells.card)).injective (by
        rw [Algebra.algebraMap_eq_smul_one, ← hf, map_one])
    rw [hα1, hf1, one_smul, one_smul] at hQ
    rw [hQ]
    exact closure_zero_strands _ _ _ hμ _
  · rintro rfl
    refine ⟨1, Finsupp.single [] 1, one_ne_zero, by rw [hone, one_smul, mul_one], ?_, ?_⟩
    · rw [hone, Finsupp.sum_single_index (by exact zero_smul _ _), one_smul, ← FreeGroup.one_eq_mk,
        map_one, map_one]
    · rw [Finsupp.sum_single_index (by exact zero_smul _ _), one_smul, one_smul]
      exact (closure_zero_strands _ _ _ hμ _).symm

/-- The products of closed braids are combinations of closed braids: `C⁺` is their span. -/
theorem positiveSubalgebra_eq_span :
    Subalgebra.toSubmodule (positiveSubalgebra v s) = Submodule.span K
      {x | ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), closure _ _ _ w = x} := by
  let M : Submonoid (AnnulusAlgebra v s) :=
    { carrier := {x | ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), closure _ _ _ w = x}
      one_mem' := ⟨0, [], closure_zero_strands _ _ _ rfl _⟩
      mul_mem' := by
        rintro _ _ ⟨n, u, rfl⟩ ⟨m, w, rfl⟩
        exact ⟨n + m, sideBySide u w, closure_sideBySide _ _ _ u w⟩ }
  rw [positiveSubalgebra, Algebra.adjoin_eq_span]
  rw [show Submonoid.closure
      {x : AnnulusAlgebra v s | ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), closure _ _ _ w = x} = M
    from Submonoid.closure_eq M]
  rfl

/-- Reversing all strands is an involution of the algebra `C`: it takes `A_m` to `A_(-m)` and
carries `C⁺` onto `C⁻`. -/
theorem exists_reversal :
    ∃ r : AnnulusAlgebra v s ≃ₐ[K] AnnulusAlgebra v s, (∀ x, r (r x) = x) ∧
      (∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        r (closure _ _ _ w) = closureReversed _ _ _ w) ∧
      (∀ m ≠ 0, r (windingClosure v s m) = windingClosure v s (-m)) ∧
      (positiveSubalgebra v s).map r.toAlgHom = negativeSubalgebra v s := by
  obtain ⟨r, h, hr, hm⟩ := SkeinStructure.exists_algEquiv_annulus_reversal v s
  exact ⟨r, h, hr, hm, (SkeinStructure.negativeSubalgebra_eq_map v s hr).symm⟩

/-- `C⁻` is the span of the closed braids run clockwise. -/
theorem negativeSubalgebra_eq_span :
    Subalgebra.toSubmodule (negativeSubalgebra v s) = Submodule.span K
      {x | ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), closureReversed _ _ _ w = x} := by
  obtain ⟨r, -, hr, -, h⟩ := exists_reversal v s
  rw [← h, Subalgebra.map_toSubmodule, positiveSubalgebra_eq_span, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨n, w, rfl⟩, rfl⟩
    exact ⟨n, w, (hr n w).symm⟩
  · rintro ⟨n, w, rfl⟩
    exact ⟨_, ⟨n, w, rfl⟩, hr n w⟩

/-- `C⁺` is generated by the curves `A_m` with `m > 0`, and `C⁻` by those with `m < 0`. -/
theorem halves_eq_adjoin_windingClosure :
    positiveSubalgebra v s =
        Algebra.adjoin K (Set.range fun m : {m : ℤ // 0 < m} => windingClosure v s m) ∧
      negativeSubalgebra v s =
        Algebra.adjoin K (Set.range fun m : {m : ℤ // m < 0} => windingClosure v s m) := by
  obtain ⟨τ, hτ, htr, hblock⟩ := SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  have h := SkeinStructure.positiveSubalgebra_eq_adjoin v s τ hτ htr hblock
  exact ⟨h, SkeinStructure.negativeSubalgebra_eq_adjoin v s h⟩

/-- The two halves together generate the whole skein of the solid torus. -/
theorem positiveSubalgebra_sup_negativeSubalgebra :
    positiveSubalgebra v s ⊔ negativeSubalgebra v s = ⊤ := by
  refine eq_top_of_windingClosure_mem fun m _ => ?_
  unfold windingClosure
  split_ifs
  · exact le_sup_left (α := Subalgebra K (AnnulusAlgebra v s)) (closure_mem v s _).1
  · exact le_sup_right (α := Subalgebra K (AnnulusAlgebra v s)) (closure_mem v s _).2

/-- Gluing is an action of the algebra: a stack acts as the composite, the upper link last. -/
theorem boundaryAction_mul (x y : TorusAlgebra v s) (c : AnnulusAlgebra v s) :
    boundaryAction v s (x * y) c = boundaryAction v s x (boundaryAction v s y c) := by
  rw [boundaryAction_eq_collarAction]
  exact LinearMap.congr_fun
    (FramedSkein.collarAction_map_mul _ _ _ Skein.Lens.isCollarOfEnd_shell x y) c

/-- A decoration of the curve `(1, 0)` multiplies by the decorating element. -/
theorem boundaryAction_decorate_longitude (y c : AnnulusAlgebra v s) :
    boundaryAction v s (TorusAlgebra.decorate _ _ _ 1 y) c = y * c := by
  rw [boundaryAction_eq_collarAction]
  exact Cables.collarAction_decorate_one _ _ _ y c

/-- The meridian `(0, 1)` takes the empty link to the value of the circle. -/
theorem boundaryAction_meridian :
    boundaryAction v s (TorusAlgebra.decorate _ _ _
        (⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (powerSum v s 1)) 1 =
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) • (1 : AnnulusAlgebra v s) := by
  rw [powerSum_one, boundaryAction_eq_collarAction]
  exact (Cables.collarAction_shell_one _ _ _ _).trans
    (Cables.shellMap_decorate_meridian v⁻¹ _ _)

/-- The slope `(1, k)` takes the empty link to `v^k` times the core: the meridian has linking
number `-1` with it. -/
theorem boundaryAction_twist (k : ℤ) :
    boundaryAction v s (TorusAlgebra.decorate _ _ _
        (⟨!![1, 0; k, 1], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (powerSum v s 1)) 1 = ((v ^ k : Kˣ) : K) • powerSum v s 1 := by
  rw [powerSum_one, boundaryAction_eq_collarAction]
  refine ((Cables.collarAction_shell_one _ _ _ _).trans
    (Cables.shellMap_decorate_twist v⁻¹ _ _ k)).trans ?_
  rw [inv_zpow', neg_neg]

/-- In the parametrisation with the core along `(0, 1)`, moving a slope is turning it. -/
theorem coreAction_decorate (γ γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (h : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * γ.1 = γ'.1) (y : AnnulusAlgebra v s) :
    coreAction v s (TorusAlgebra.decorate _ _ _ γ y) =
      boundaryAction v s (TorusAlgebra.decorate _ _ _ γ' y) := by
  rw [coreAction_eq_comp, boundaryAction_eq_collarAction]
  refine congrArg (FramedSkein.collarAction _ _ _ Skein.Lens.isCollarOfEnd_shell) ?_
  exact (TorusAlgebra.mappingClassMap_decorate _ γ y).trans
    (congrArg (fun g => TorusAlgebra.decorate _ _ _ g y) (Subtype.ext h))

/-- In the parametrisation with the core along `(0, 1)`, a decoration of `(0, 1)` multiplies. -/
theorem coreAction_decorate_core (y c : AnnulusAlgebra v s) :
    coreAction v s (TorusAlgebra.decorate _ _ _
        (⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        y) c = y * c := by
  refine (LinearMap.congr_fun (coreAction_decorate v s _ 1 ?_ y) c).trans
    (boundaryAction_decorate_longitude v s y c)
  simp [Matrix.one_fin_two]

/-- In that parametrisation `(-1, 0)` is a meridian: it takes the empty link to the circle. -/
theorem coreAction_meridian :
    coreAction v s (TorusAlgebra.decorate _ _ _
        (⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (powerSum v s 1)) 1 =
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) • (1 : AnnulusAlgebra v s) := by
  refine (LinearMap.congr_fun (coreAction_decorate v s _ _ ?_ _) 1).trans
    (boundaryAction_meridian v s)
  simp

/-- In that parametrisation `(-k, 1)` is `v^k` times the core: `(1, 0)` links the core `+1`. -/
theorem coreAction_twist (k : ℤ) :
    coreAction v s (TorusAlgebra.decorate _ _ _
        (⟨!![-k, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (powerSum v s 1)) 1 = ((v ^ k : Kˣ) : K) • powerSum v s 1 := by
  refine (LinearMap.congr_fun (coreAction_decorate v s _ _ ?_ _) 1).trans
    (boundaryAction_twist v s k)
  simp

/-- With the core along `(0, 1)`, over `ℚ(s, v)`: the closed idempotents are eigenvectors of both
meridians `(1, 0)` and `(-1, 0)`, and the core `(0, 1)` adds one cell in all ways. -/
theorem coreAction_idempotent {K : Type} [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {v s : Kˣ}
    (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    {P : ℤ × ℤ → TorusAlgebra v s} (hP : ∀ x ≠ 0, TorusAlgebra.IsSlopePowerSum v s x (P x))
    {Q : YoungDiagram → AnnulusAlgebra v s} (hQ : ∀ μ, IsIdempotentClosure v s μ (Q μ))
    (μ : YoungDiagram) :
    coreAction v s (P (1, 0)) (Q μ) =
        (((s : K) - ↑s⁻¹) * (↑v⁻¹ * ∑ c ∈ μ.cells, ((s ^ (2 * ((c.2 : ℤ) - c.1)) : Kˣ) : K)) +
          ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) • Q μ ∧
      coreAction v s (P (-1, 0)) (Q μ) =
        (-((s : K) - ↑s⁻¹) * (v * ∑ c ∈ μ.cells, ((s ^ (-2 * ((c.2 : ℤ) - c.1)) : Kˣ) : K)) +
          ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) • Q μ ∧
      coreAction v s (P (0, 1)) (Q μ) = ∑ ν ∈ μ.upperCovers, Q ν := by
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
  have h : ∀ x, coreAction v s (P x) =
      boundaryAction v s (TorusAlgebra.mappingClassMap _ _ _ γ (P x)) := fun x => by
    rw [coreAction_eq_comp, boundaryAction_eq_collarAction]
    rfl
  have hm : ∀ x ≠ 0, TorusAlgebra.IsSlopePowerSum v s (EllipticHall.moveVec γ x)
      (TorusAlgebra.mappingClassMap _ _ _ γ (P x)) := fun x hx =>
    SkeinStructure.isSlopePowerSum_map v s (hP x hx) γ
  have h1 := hm (1, 0) (by simp)
  have h2 := hm (-1, 0) (by simp)
  have h3 := hm (0, 1) (by simp)
  rw [show EllipticHall.moveVec γ (1, 0) = (0, -1) by simp [EllipticHall.moveVec, γ]] at h1
  rw [show EllipticHall.moveVec γ (-1, 0) = (0, 1) by simp [EllipticHall.moveVec, γ]] at h2
  rw [show EllipticHall.moveVec γ (0, 1) = (1, 0) by simp [EllipticHall.moveVec, γ]] at h3
  refine ⟨?_, ?_, ?_⟩
  · rw [h, FurtherNotions.SolidTorusAction.boundaryAction_reversed_meridian_idempotent hs hv h1 (hQ μ)]
    simp only [← zpow_mul]
    congr 1
    ring
  · rw [h, FurtherNotions.SolidTorusAction.boundaryAction_meridian_idempotent hs hv h2 (hQ μ)]
    simp only [← zpow_mul]
    congr 1
    ring
  · rw [h, FurtherNotions.SolidTorusAction.boundaryAction_core_idempotent hs hv h3 hQ μ]

/-- With the core along `(0, 1)`, over `ℚ(s, v)`: the skein of the solid torus has a basis
`Q_(μ,ν)` that contains the closed idempotents, on which the meridians `(±1, 0)` act by numbers and
the cores `(0, ±1)` add a cell to one diagram or take one from the other. -/
theorem exists_basis_coreAction {K : Type} [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {v s : Kˣ}
    (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    {P : ℤ × ℤ → TorusAlgebra v s} (hP : ∀ x ≠ 0, TorusAlgebra.IsSlopePowerSum v s x (P x)) :
    ∃ Q : Module.Basis (YoungDiagram × YoungDiagram) K (AnnulusAlgebra v s),
      FramedSkein.ActsOnPairs P (coreAction v s) Q ∧ ∀ μ, IsIdempotentClosure v s μ (Q (μ, ⊥)) := by
  obtain ⟨Q, h1, h2⟩ := FurtherNotions.AnnulusBasis.exists_basis_coreAction hs hv
  exact ⟨Q, h2 (hP (1, 0) (by simp)) (hP (-1, 0) (by simp)) (hP (0, 1) (by simp))
    (hP (0, -1) (by simp)), h1⟩

/-- The closure does not depend on the words chosen: a diagram has at most one `Q`. -/
theorem IsIdempotentClosure.unique {μ : YoungDiagram} {Q Q' : AnnulusAlgebra v s}
    (h : IsIdempotentClosure v s μ Q) (h' : IsIdempotentClosure v s μ Q') : Q = Q' := by
  obtain ⟨τ, hτ, -⟩ := exists_closureTrace (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
  obtain ⟨α, f, hα, he, hf, hQ⟩ := h
  obtain ⟨α', f', hα', he', hf', hQ'⟩ := h'
  have key : ∀ g : List (Fin (μ.cells.card - 1) × Bool) →₀ K,
      τ _ (g.sum fun w c => c • SkeinAlgebra.ofBraid (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹)
        (Braid.BraidGroup.mk _ (FreeGroup.mk w))) = g.sum fun w c => c • closure _ _ _ w := by
    intro g
    simp only [map_finsuppSum, map_smul, hτ]
  have e : α • Q = τ _ (aistonMortonElement (1 : Kˣ) s μ) := by rw [hQ, hf, key]
  have e' : α' • Q' = τ _ (aistonMortonElement (1 : Kˣ) s μ) := by rw [hQ', hf', key]
  by_cases h0 : aistonMortonElement (1 : Kˣ) s μ = 0
  · rw [h0, map_zero] at e e'
    rw [(smul_eq_zero.1 e).resolve_left hα, (smul_eq_zero.1 e').resolve_left hα']
  · have hαα : α = α' := smul_left_injective K h0 (he.symm.trans he')
    subst hαα
    exact smul_right_injective _ hα (e.trans e'.symm)

/-- Over the annulus `1 ≤ |w| ≤ 2` of the plane `Q_μ` is `Homfly.Annulus.IsIdempotentClosure`: the
linear map to the skein there which takes closed words to closed braids takes `Q_μ` to `Q_μ`. -/
theorem exists_map_isIdempotentClosure_iff (hs : (s : K) - ↑s⁻¹ ≠ 0) :
    ∃ L : AnnulusAlgebra v s →ₗ[K] ClosedSkein Annulus.region 1 v ((s : K) - ↑s⁻¹),
      (∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        L (closure _ _ _ w) = Annulus.braidClosure 1 v _ (BraidGroup.mk n (FreeGroup.mk w))) ∧
      ∀ (μ : YoungDiagram) (Q : AnnulusAlgebra v s), IsIdempotentClosure v s μ Q →
        ∀ Q', Annulus.IsIdempotentClosure 1 v s μ Q' ↔ Q' = L Q := by
  obtain ⟨L, hL⟩ := exists_map_planarAnnulus v s hs
  refine ⟨L, hL, fun μ Q ⟨α, f, hα, he, hf, hQ⟩ Q' => ?_⟩
  have h : Annulus.IsIdempotentClosure 1 v s μ (L Q) := by
    refine ⟨Units.mk0 α hα, he, ?_⟩
    rw [Units.val_mk0, ← map_smul, hQ, hf]
    simp only [map_finsuppSum, map_smul, hL, Annulus.closure_ofBraid]
  exact ⟨fun h' => Annulus.IdempotentClosureSanity.eq_of_isIdempotentClosure _ _ _ _ h' h,
    fun h' => h' ▸ h⟩

/-- Over `ℚ(s, v)` the algebra `C⁻` is the ring of symmetric functions, the closed idempotents run
clockwise being the Schur functions; so they are a basis of `C⁻`. -/
theorem exists_algEquiv_negativeSubalgebra {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {v s : Kˣ}
    (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    ∃ (r : AnnulusAlgebra v s ≃ₐ[K] AnnulusAlgebra v s)
      (Φ : SymmetricFunctionRing K ≃ₐ[K] negativeSubalgebra v s)
      (b : Module.Basis YoungDiagram K (negativeSubalgebra v s)),
      (∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        r (closure _ _ _ w) = closureReversed _ _ _ w) ∧
      ∀ μ Q, IsIdempotentClosure v s μ Q → (b μ : AnnulusAlgebra v s) = r Q ∧
        Φ (SymmetricFunctionRing.ofComplete K (SymmetricFunction.schur K μ)) = b μ := by
  obtain ⟨r, -, hr, -⟩ := exists_reversal v s
  obtain ⟨ι, hι, hrange, hschur⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  let e : MvPolynomial ℕ K ≃ₐ[K] SymmetricFunctionRing K :=
    AlgEquiv.ofBijective _ (FurtherTheory.SymmetricLimit.bijective_ofComplete K)
  let f : MvPolynomial ℕ K ≃ₐ[K] negativeSubalgebra v s :=
    (((AlgEquiv.ofInjective ι hι).trans (Subalgebra.equivOfEq _ _ hrange)).trans
      (r.subalgebraMap _)).trans
        (Subalgebra.equivOfEq _ _ (SkeinStructure.negativeSubalgebra_eq_map v s hr).symm)
  refine ⟨r, e.symm.trans f, (SymmetricFunction.schurBasis K).map f.toLinearEquiv, hr,
    fun μ Q hQ => ?_⟩
  have hb : (SymmetricFunction.schurBasis K).map f.toLinearEquiv μ =
      f (SymmetricFunction.schur K μ) := by
    rw [Module.Basis.map_apply, SymmetricFunction.schurBasis_apply]
    rfl
  rw [hb, hQ.unique v s (hschur μ)]
  exact ⟨rfl, congrArg f (e.symm_apply_apply _)⟩

/-- Over `ℚ(s, v)` the curves `A_m`, `m ≠ 0`, generate `C` freely as a commutative algebra; so `C` is
the tensor product of `C⁺` and `C⁻`. -/
theorem windingClosure_free {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {v s : Kˣ}
    (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    (∃ Θ : MvPolynomial {m : ℤ // m ≠ 0} K ≃ₐ[K] AnnulusAlgebra v s,
      ∀ m, Θ (MvPolynomial.X m) = windingClosure v s m) ∧
    Function.Bijective (TensorProduct.lift
      (((Algebra.lmul K (AnnulusAlgebra v s)).toLinearMap.comp
        (positiveSubalgebra v s).val.toLinearMap).compl₂
          (negativeSubalgebra v s).val.toLinearMap)) := by
  have : CharZero K := SkeinStructure.charZero_of_algebra_mvPolynomial K
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  obtain ⟨τ, hτ, htr, hblock⟩ := SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨W, -, hWs, hP, hW⟩ := SkeinStructure.TorusLoops.exists_bracketFamily_torus (v := v) hs'
  obtain ⟨ι, hι, -, hschur⟩ := SkeinStructure.exists_schurEmbedding_parameters s v hs hv
  have hcore := SkeinStructure.map_complete_one_eq_core τ hτ hschur
  have hFock := SkeinStructure.isFockAction_boundaryAction hs'
    (q := s ^ (-2 : ℤ)) (fun n hn h => hs' ((-2) * n) (by omega) (by rw [zpow_mul, h])) hW
    (hP _ _ (SkeinStructure.isSlopePowerSum_decorate_one v s hs')).symm hι hcore
    (neg_ne_zero.2 (mul_ne_zero (EllipticHall.qDiff_ne_zero s hs' one_ne_zero) (Units.ne_zero v)))
    (SkeinStructure.Meridian.boundaryAction_meridian_schur τ hτ hs' hP hW ι hcore hschur)
  obtain ⟨Θ, hΘ⟩ := SkeinStructure.exists_algEquiv_windingClosure v s τ hτ htr hblock
    (fun n h => by_contra fun hn => hs' n hn h) (fun m => W (m, 0))
    (fun m hm => hWs (m, 0) (by simp [hm])) hFock.linearIndependent_horizontal
  exact ⟨⟨Θ, hΘ⟩, SkeinStructure.bijective_lift_mul Θ hΘ
    (SkeinStructure.positiveSubalgebra_eq_adjoin v s τ hτ htr hblock)⟩

/-- The idempotent closures of rows are complete symmetric functions where the power sums are
power sums: `2 Q_(2) - Q_(1)² = P_2`. -/
theorem two_smul_rowTwo_sub (h : (s : K) * s + 1 ≠ 0) {Q : AnnulusAlgebra v s}
    (hQ : IsIdempotentClosure v s (YoungDiagram.ofRowLens [2] (by decide)) Q) :
    (2 : K) • Q - powerSum v s 1 * powerSum v s 1 = powerSum v s 2 := by
  have hs : (s : K) ≠ 0 := s.ne_zero
  have h' : (s : K) + ↑s⁻¹ ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    intro e
    apply h
    field_simp at e
    linear_combination e
  have h2 : (1 : K) + (s : K) ^ 2 ≠ 0 := fun e => h (by linear_combination e)
  rw [hQ.unique v s (isIdempotentClosure_row_two v s h)]
  refine smul_right_injective _ h' ?_
  dsimp only
  rw [powerSum_two_recursion v s h', smul_sub, powerSum_one, closure_two_nil, smul_smul,
    smul_smul, smul_add, smul_smul]
  match_scalars <;> field_simp <;> ring_nf <;> field_simp <;> ring

/-- The empty diagram and one cell: `Q_∅ = 1` is not zero where `P_1` is not. -/
theorem powerSum_one_mem (hs : (s : K) ^ 2 ≠ 1) (hv : (v : K) ^ 2 ≠ 1) :
    powerSum v s 1 ∈ positiveSubalgebra v s ∧ powerSum v s 1 ≠ 0 ∧
      (1 : AnnulusAlgebra v s) ≠ 0 := by
  have hne := powerSum_one_ne_zero_of_sq_ne_one v s hs hv
  refine ⟨by rw [powerSum_one]; exact (closure_mem v s _).1, hne, fun h => hne ?_⟩
  rw [← mul_one (powerSum v s 1), h, mul_zero]

open EllipticHall.Difference (Coeff) in
/-- Over `ℚ(s, v)` neither half is all of `C`. -/
theorem halves_ne_top :
    positiveSubalgebra (Units.mk0 _ (algebraMap_X_ne_zero 1))
        (Units.mk0 _ (algebraMap_X_ne_zero 0)) ≠ (⊤ : Subalgebra (FractionRing Coeff) _) ∧
      negativeSubalgebra (Units.mk0 _ (algebraMap_X_ne_zero 1))
        (Units.mk0 _ (algebraMap_X_ne_zero 0)) ≠ (⊤ : Subalgebra (FractionRing Coeff) _) :=
  ⟨fun h => notMem_halves_fractionRing.1 (h ▸ Algebra.mem_top),
    fun h => notMem_halves_fractionRing.2 (h ▸ Algebra.mem_top)⟩

end Homfly.FramedAnnulus

end
