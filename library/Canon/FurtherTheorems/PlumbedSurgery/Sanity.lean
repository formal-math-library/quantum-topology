import Canon.GukovManolescu.Expansion
import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.GukovManolescu.StarSeries
import Canon.Lemmas.Inertia.Diagonal
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.ComplementSeries
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Formula
import Canon.FurtherTheorems.PlumbedSurgery
import Mathlib.Tactic

/-!
# Tests of the series of plumbed knot complements and of the numbers of spinᶜ structures

The series of a knot complement depends on the relative spinᶜ structure alone, not on its label, is
odd under conjugation and changes under the meridian and the graph longitude as it should.  The
solid torus has the known series, from two diagrams, and where the other vertices form a negative
definite graph the coefficients are those of the formula.

The series of a knot is that of its complement at any label of the self-conjugate structure and at
any `n`.  The unknot has the series `x^{1/2} - x^{-1/2}` from both of its diagrams, and the positive
trefoil has the series of a torus knot; its transform for `5` surgery is not defined.

Conjugation of spinᶜ structures negates the numbers, which are those of `ℤ + (r + 1)/2` modulo `p`,
each once; on the solid torus they are the usual ones, and gluing with the self-conjugate structure
of the knot complement keeps them.
-/

namespace FurtherTheorems.PlumbedSurgery.Tests

open Matrix Plumbing

/-- Series with the same coefficients up to a sign agree up to the sign. -/
theorem complementSeries_eq_smul {s t : ℕ} {Γ : Graph s} {Δ : Graph t} {v₀ : Fin s} {u₀ : Fin t}
    {a : Fin s → ℤ} {b : Fin t → ℤ} {n k n' k' : ℤ} (c : ℤˣ)
    (h : ∀ e, complementCoeff Γ v₀ a n k e = ((c : ℤ) : ℚ) * complementCoeff Δ u₀ b n' k' e) :
    complementSeries Γ v₀ a n k = ((c : ℤ) : ℚ) • complementSeries Δ u₀ b n' k' := by
  have hs : Function.support (complementCoeff Γ v₀ a n k) =
      Function.support (complementCoeff Δ u₀ b n' k') := by
    ext e
    rw [Function.mem_support, Function.mem_support, h, mul_ne_zero_iff, and_iff_right]
    exact_mod_cast c.ne_zero
  by_cases h' : (Function.support (complementCoeff Δ u₀ b n' k')).IsPWO
  · rw [complementSeries, complementSeries, dif_pos (hs ▸ h'), dif_pos h']
    exact HahnSeries.ext (funext h)
  · rw [complementSeries, complementSeries, dif_neg (hs ▸ h'), dif_neg h', smul_zero]

/-- **Other representatives and the graph longitude.**  Adding twice the image of `w` to the label
adds the entry of `w` at the distinguished vertex to `n`; if that entry is `0`, the label stands for
the same relative spinᶜ structure, and the series is the same. -/
theorem complementSeries_add_mulVec {s : ℕ} (Γ : Graph s) (v₀ : Fin s) (a w : Fin s → ℤ) (n k : ℤ) :
    complementSeries Γ v₀ (a + 2 • Γ.linkingMatrix *ᵥ w) n k =
      complementSeries Γ v₀ a (n + w v₀) k := by
  refine (complementSeries_eq_smul 1 fun e => ?_).trans (one_smul _ _)
  rw [Units.val_one, Int.cast_one, one_mul, complementCoeff, complementCoeff]
  congr 1
  refine finsum_congr fun l => finsum_congr_Prop (propext (and_congr_left fun _ => ?_)) fun _ => rfl
  constructor
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨u + w, rfl, by rw [mulVec_add, smul_add]; abel⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u - w, by rw [Pi.sub_apply, hu, add_sub_cancel_right], ?_⟩
    rw [mulVec_sub, smul_sub]
    abel

/-- **Conjugation** of relative spinᶜ structures: `Ẑ_{-a}(z, n, q) = -Ẑ_a(z⁻¹, -n, q)`. -/
theorem complementSeries_neg {s : ℕ} (Γ : Graph s) (v₀ : Fin s) (a : Fin s → ℤ) (n k : ℤ) :
    complementSeries Γ v₀ (-a) n k = -complementSeries Γ v₀ a (-n) (-k) := by
  classical
  have hdeg : ∀ i, Γ.degree i = Γ.graph.degree i := fun i => by
    rw [Graph.degree, Set.ncard_eq_toFinset_card' (Γ.graph.neighborSet i)]
    rfl
  have hsum : Γ.degree v₀ + 1 + ∑ v ∈ Finset.univ.erase v₀, Γ.degree v =
      2 * Γ.graph.edgeFinset.card + 1 := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
    simp only [hdeg]
    ring
  have hmem : ∀ (a : Fin s → ℤ) (n : ℤ) (e : ℚ) (l : Fin s → ℤ),
      (∃ w : Fin s → ℤ, w v₀ = n ∧ l = a + 2 • Γ.linkingMatrix *ᵥ w) ∧ IsExponent Γ l e →
      (∃ w : Fin s → ℤ, w v₀ = -n ∧ -l = -a + 2 • Γ.linkingMatrix *ᵥ w) ∧
        IsExponent Γ (-l) e := by
    rintro a n e l ⟨⟨w, rfl, hl⟩, y, hy, he⟩
    refine ⟨⟨-w, rfl, by rw [hl, mulVec_neg, smul_neg, neg_add]⟩, -y, ?_, ?_⟩
    · rw [mulVec_neg, hy]
      funext v
      simp
    · rw [he]
      simp [dotProduct]
  refine (complementSeries_eq_smul (-1) fun e => ?_).trans
    (by rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul])
  rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, complementCoeff,
    complementCoeff, ← mul_neg]
  congr 1
  simp only [← finsum_neg_distrib]
  refine finsum_mem_eq_of_bijOn (fun l => -l) ⟨fun l hl => by simpa using hmem _ _ _ _ hl,
    neg_injective.injOn, fun l hl => ⟨-l, by simpa using hmem _ _ _ _ hl, neg_neg l⟩⟩ fun l _ => ?_
  have h1 : k - l v₀ = -(-k - (-l) v₀) := by
    rw [Pi.neg_apply]
    ring
  have h2 : ∀ v, -l v = -(-(-l) v) := fun v => by
    rw [Pi.neg_apply, neg_neg]
  rw [h1, vertexCoeff_neg, Finset.prod_congr rfl fun v _ => by rw [h2 v, vertexCoeff_neg],
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow : (-1 : ℚ) ^ (Γ.degree v₀ + 1) *
      (-1) ^ ∑ v ∈ Finset.univ.erase v₀, Γ.degree v = -1 := by
    rw [← pow_add, hsum, pow_succ, pow_mul]
    norm_num
  linear_combination (vertexCoeff (Γ.degree v₀ + 1) (-k - (-l) v₀) *
    ∏ v ∈ Finset.univ.erase v₀, vertexCoeff (Γ.degree v) (-(-l) v)) * hpow

/-- A sum with at most one term. -/
theorem finsum_mem_eq_ite {α : Type*} {S : Set α} {f : α → ℚ} {a : α} [Decidable (a ∈ S)]
    (hS : ∀ y ∈ S, f y ≠ 0 → y = a) : ∑ᶠ y ∈ S, f y = if a ∈ S then f a else 0 := by
  split_ifs with ha
  · rw [← finsum_mem_singleton (f := f) (a := a)]
    refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun y => and_congr_left fun hy => ?_)
    exact ⟨fun h => hS y h hy, fun h => (Set.mem_singleton_iff.1 h) ▸ ha⟩
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun y hy => ?_
    by_contra hne
    exact ha (hS y hy hne ▸ hy)

/-- A series with one power of `q`. -/
theorem complementSeries_eq_single {s : ℕ} {Γ : Graph s} {v₀ : Fin s} {a : Fin s → ℤ} {n k : ℤ}
    {e₀ c : ℚ} (h : ∀ e, complementCoeff Γ v₀ a n k e = if e = e₀ then c else 0) :
    complementSeries Γ v₀ a n k = HahnSeries.single e₀ c := by
  have hs : (Function.support (complementCoeff Γ v₀ a n k)).IsPWO :=
    ((Set.finite_singleton e₀).subset fun e he => by
      by_contra hne
      exact he ((h e).trans (if_neg hne))).isPWO
  rw [complementSeries, dif_pos hs]
  ext e
  rw [HahnSeries.coeff_single]
  refine (h e).trans ?_
  congr

/-- **The solid torus** of a vertex of weight `p ≠ 0`, at the relative spinᶜ structure of `2 j`:
`-sign(p) q^{(3 sign(p) - p) / 4 - (p n + j)² / p} z^{2 (p n + j)} (z - 1/z)`. -/
theorem complementSeries_vertex {p : ℤ} (hp : p ≠ 0) (j n k : ℤ) :
    complementSeries (⟨⊥, fun _ => p⟩ : Graph 1) 0 (fun _ => 2 * j) n k =
      HahnSeries.single ((3 * (p.sign : ℚ) - p) / 4 - (p * n + j) ^ 2 / p)
        (-(p.sign : ℚ) * ((if k - 2 * (p * n + j) = 1 then 1 else 0) -
          (if k - 2 * (p * n + j) = -1 then 1 else 0))) := by
  classical
  have hM : (⟨⊥, fun _ => p⟩ : Graph 1).linkingMatrix = diagonal fun _ => p := by
    ext i i'
    simp [Graph.linkingMatrix, Subsingleton.elim i i']
  have hdeg : (⟨⊥, fun _ => p⟩ : Graph 1).degree 0 = 0 := by simp [Graph.degree]
  have hpos : (-1 : ℚ) ^ ((⟨⊥, fun _ => p⟩ : Graph 1).linkingMatrix.map
      (Int.cast : ℤ → ℝ)).posInertia = -(p.sign : ℚ) := by
    have hR : (⟨⊥, fun _ => p⟩ : Graph 1).linkingMatrix.map (Int.cast : ℤ → ℝ) =
        diagonal fun _ => (p : ℝ) := by
      rw [hM]
      ext i i'
      simp [Subsingleton.elim i i']
    rw [hR, posInertia_diagonal]
    rcases hp.lt_or_gt with h | h
    · simp [h.not_gt, Int.sign_eq_neg_one_of_neg h]
    · simp [h, Int.sign_eq_one_of_pos h]
  have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hp
  set L : Fin 1 → ℤ := fun _ => 2 * (p * n + j) with hL
  have hexp : IsExponent (⟨⊥, fun _ => p⟩ : Graph 1) L
      ((3 * (p.sign : ℚ) - p) / 4 - (p * n + j) ^ 2 / p) := by
    refine ⟨fun _ => 2 * (p * n + j) / p, ?_, ?_⟩
    · rw [hM]
      funext i
      simp [mulVec_diagonal, hL]
      field_simp
    · rw [signature_map_intCast_of_subsingleton _ 0, hM]
      simp [dotProduct, hL]
      field_simp
      ring
  have hmem : ∀ e, L ∈ {l : Fin 1 → ℤ | (∃ w : Fin 1 → ℤ, w 0 = n ∧ l = (fun _ => 2 * j) +
      2 • (⟨⊥, fun _ => p⟩ : Graph 1).linkingMatrix *ᵥ w) ∧ IsExponent ⟨⊥, fun _ => p⟩ l e} ↔
      e = (3 * (p.sign : ℚ) - p) / 4 - (p * n + j) ^ 2 / p := fun e => by
    refine ⟨fun h => h.2.unique hexp, fun h => ⟨⟨fun _ => n, rfl, ?_⟩, h ▸ hexp⟩⟩
    rw [hM]
    funext i
    simp [hL]
    ring
  refine complementSeries_eq_single fun e => ?_
  rw [complementCoeff, hpos, finsum_mem_eq_ite (a := L) ?_, if_congr (hmem e) rfl rfl, hdeg,
    vertexCoeff_one, show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.prod_empty, mul_one,
    mul_ite, mul_zero]
  rintro _ ⟨⟨w, hw, rfl⟩, -⟩ -
  rw [hM]
  funext i
  simp [hL, Subsingleton.elim i 0, hw]
  ring

/-- Relative spinᶜ structures of the solid torus of one vertex: every label is one of its own. -/
theorem sameRelativeLabel_vertex (p : ℤ) (a a' : Fin 1 → ℤ) :
    SameRelativeLabel (⟨⊥, fun _ => p⟩ : Graph 1) 0 a a' ↔ a = a' := by
  refine ⟨fun ⟨w, hw, h⟩ => ?_, fun h => ⟨0, rfl, by simp [h]⟩⟩
  obtain rfl : w = 0 := funext fun i => by rw [Subsingleton.elim i 0, hw, Pi.zero_apply]
  rw [mulVec_zero, smul_zero, sub_eq_zero] at h
  exact h.symm

/-- Relative spinᶜ structures of the solid torus with a leaf of weight `-1` at the vertex: only the
sum of the entries of a label counts, and the last entry modulo `2`. -/
theorem sameRelativeLabel_edge (k : ℤ) (a a' : Fin 2 → ℤ) :
    SameRelativeLabel (⟨⊤, ![k, -1]⟩ : Graph 2) 0 a a' ↔
      a 0 + a 1 = a' 0 + a' 1 ∧ a 1 ≡ a' 1 [ZMOD 2] := by
  have hmul (w : Fin 2 → ℤ) :
      (⟨⊤, ![k, -1]⟩ : Graph 2).linkingMatrix *ᵥ w = ![k * w 0 + w 1, w 0 - w 1] := by
    funext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_succ, Graph.linkingMatrix, sub_eq_add_neg]
  constructor
  · rintro ⟨w, hw, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [hmul, hw] at h0 h1
    exact ⟨by omega, Int.modEq_iff_dvd.2 ⟨-w 1, by omega⟩⟩
  · rintro ⟨h, h'⟩
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h'
    refine ⟨![0, -c], rfl, funext fun i => ?_⟩
    fin_cases i <;> simp [hmul] <;> omega

/-- **A second diagram of the solid torus** of a vertex of weight `1`: a leaf of weight `-1` at a
vertex of weight `0`.  It has the same series. -/
theorem complementSeries_edge (n k : ℤ) :
    complementSeries (⟨⊤, ![0, -1]⟩ : Graph 2) 0 ![1, -1] n k =
      complementSeries (⟨⊥, fun _ => 1⟩ : Graph 1) 0 (fun _ => 2 * 0) n k := by
  classical
  have hM : (⟨⊤, ![0, -1]⟩ : Graph 2).linkingMatrix = !![0, 1; 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Graph.linkingMatrix]
  have hmul : ∀ w : Fin 2 → ℤ,
      (⟨⊤, ![0, -1]⟩ : Graph 2).linkingMatrix *ᵥ w = ![w 1, w 0 - w 1] := fun w => by
    rw [hM]
    funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]
  have hdeg : ∀ i, (⟨⊤, ![0, -1]⟩ : Graph 2).degree i = 1 := fun i => by
    have h : (⊤ : SimpleGraph (Fin 2)).neighborSet i = {1 - i} := by
      ext j
      fin_cases i <;> fin_cases j <;> simp
    simp [Graph.degree, h]
  obtain ⟨hpos, hneg⟩ := posInertia_negInertia_of_card_two_of_det_neg
    (B := (⟨⊤, ![0, -1]⟩ : Graph 2).linkingMatrix.map (Int.cast : ℤ → ℝ))
    (by rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp) (by simp)
    (by rw [hM]; simp [det_fin_two])
  rw [complementSeries_vertex one_ne_zero]
  refine complementSeries_eq_single fun e => ?_
  set L : Fin 2 → ℤ := ![k, 2 * n - k] with hL
  have hcoeff : vertexCoeff 1 (-L 1) = (if k - 2 * (1 * n + 0) = 1 then 1 else 0) -
      (if k - 2 * (1 * n + 0) = -1 then 1 else 0) := by
    rw [vertexCoeff_one, show -L 1 = k - 2 * (1 * n + 0) by simp [hL]]
  rw [complementCoeff, hpos, pow_one, finsum_mem_eq_ite (a := L) ?_, hdeg,
    show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.prod_singleton, hdeg,
    vertexCoeff_two, if_pos (show k - L 0 = 0 by simp [hL]), one_mul, hcoeff]
  · by_cases h0 : (if k - 2 * (1 * n + 0) = 1 then (1 : ℚ) else 0) -
        (if k - 2 * (1 * n + 0) = -1 then 1 else 0) = 0
    · rw [h0]
      simp
    have hk : k = 2 * n + 1 ∨ k = 2 * n - 1 := by
      by_contra! hk
      exact h0 (by rw [if_neg (by omega), if_neg (by omega), sub_zero])
    have hexp : IsExponent (⟨⊤, ![0, -1]⟩ : Graph 2) L
        ((3 * ((1 : ℤ).sign : ℚ) - (1 : ℤ)) / 4 - (((1 : ℤ) : ℚ) * n + (0 : ℤ)) ^ 2 / (1 : ℤ)) := by
      refine ⟨![2 * n, k], ?_, ?_⟩
      · rw [hM]
        funext i
        fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, hL, sub_eq_add_neg]
      · rw [signature, hpos, hneg]
        rcases hk with rfl | rfl
        · simp [dotProduct, Fin.sum_univ_succ, hL]
          ring
        · simp [dotProduct, Fin.sum_univ_succ, hL]
          ring
    rw [if_congr (?_ : _ ↔ e = (3 * ((1 : ℤ).sign : ℚ) - (1 : ℤ)) / 4 -
      (((1 : ℤ) : ℚ) * n + (0 : ℤ)) ^ 2 / (1 : ℤ)) rfl rfl]
    · simp
    refine ⟨fun h => h.2.unique hexp, fun h => ⟨⟨![n, (k - 1) / 2], rfl, ?_⟩, h ▸ hexp⟩⟩
    rw [hmul]
    funext i
    fin_cases i
    · simp [hL]
      omega
    · simp [hL]
      omega
  · rintro _ ⟨⟨w, hw, rfl⟩, -⟩ h
    rw [hmul] at h ⊢
    have h1 := left_ne_zero_of_mul h
    rw [hdeg, vertexCoeff_two] at h1
    have h2 : k - (1 + 2 * w 1) = 0 := by
      by_contra h2
      exact h1 (if_neg (by simpa using h2))
    funext i
    fin_cases i
    · simp [hL]
      omega
    · simp [hL]
      omega

/-- The linking matrix over the rationals is invertible. -/
theorem isUnit_det {s : ℕ} {Γ : Graph s} (hdet : Γ.linkingMatrix.det ≠ 0) :
    IsUnit (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ)).det := by
  have h := (Int.castRingHom ℚ).map_det Γ.linkingMatrix
  rw [RingHom.mapMatrix_apply] at h
  rw [isUnit_iff_ne_zero]
  exact fun h0 => hdet (by simpa using h.trans h0)

/-- The linking matrix is symmetric. -/
theorem dotProduct_mulVec_comm {s : ℕ} (Γ : Graph s) (x y : Fin s → ℚ) :
    x ⬝ᵥ Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ y =
      y ⬝ᵥ Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, ← transpose_map, (Γ.linkingMatrix_isSymm).eq,
    dotProduct_comm]

/-- The exponent after a change of the vector by the image of an integer vector. -/
theorem isExponent_add {s : ℕ} {Γ : Graph s} {l m : Fin s → ℤ} {u y : Fin s → ℚ} {e : ℚ}
    (hu : Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ u = fun v => (m v : ℚ))
    (hy : Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ y = fun v => (l v : ℚ))
    (he : IsExponent Γ l e) :
    IsExponent Γ (l + 2 • m) (e - (y + u) ⬝ᵥ fun v => (m v : ℚ)) := by
  obtain ⟨y', hy', rfl⟩ := he
  have h0 : y' ⬝ᵥ (fun v => (l v : ℚ)) = y ⬝ᵥ fun v => (l v : ℚ) := by
    rw [← hy, dotProduct_mulVec_comm, hy', hy]
  have h1 : u ⬝ᵥ (fun v => (l v : ℚ)) = y ⬝ᵥ fun v => (m v : ℚ) := by
    rw [← hy, dotProduct_mulVec_comm, hu]
  have h2 : (fun v => ((l + 2 • m) v : ℚ)) =
      (fun v => (l v : ℚ)) + (2 : ℚ) • fun v => (m v : ℚ) := by
    funext v
    simp
  refine ⟨y + (2 : ℚ) • u, ?_, ?_⟩
  · rw [mulVec_add, mulVec_smul, hy, hu, h2]
  · rw [h2, h0]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul]
    ring

/-- **The meridian.**  Adding `2` to the entry of the label at the distinguished vertex multiplies
the series by `z²` and, for fixed `n`, by a power of `q`. -/
theorem complementCoeff_add_single {s : ℕ} {Γ : Graph s} (hdet : Γ.linkingMatrix.det ≠ 0)
    (v₀ : Fin s) (a : Fin s → ℤ) (n k : ℤ) (e : ℚ) :
    complementCoeff Γ v₀ (a + 2 • Pi.single v₀ 1) n (k + 2) (e - (2 * n +
        ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun v => (a v : ℚ)) v₀ +
        (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v₀ v₀)) = complementCoeff Γ v₀ a n k e := by
  classical
  set M := Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) with hM
  have hu : IsUnit M.det := isUnit_det hdet
  have hinv : ∀ y, M *ᵥ M⁻¹ *ᵥ y = y := fun y => by
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  set b := (M⁻¹ *ᵥ fun v => (a v : ℚ)) v₀ with hb
  have hsol : ∀ w : Fin s → ℤ, M *ᵥ ((M⁻¹ *ᵥ fun v => (a v : ℚ)) + fun v => 2 * (w v : ℚ)) =
      fun v => ((a + 2 • Γ.linkingMatrix *ᵥ w) v : ℚ) := fun w => by
    rw [mulVec_add, hinv]
    funext v
    simp [hM, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have h1 : M *ᵥ M⁻¹ *ᵥ Pi.single v₀ 1 = fun v => ((Pi.single v₀ 1 : Fin s → ℤ) v : ℚ) := by
    rw [hinv]
    funext v
    by_cases hv : v = v₀ <;> simp [hv]
  have hadd : ∀ (w : Fin s → ℤ) (e : ℚ), w v₀ = n →
      IsExponent Γ (a + 2 • Γ.linkingMatrix *ᵥ w) e →
      IsExponent Γ (a + 2 • Γ.linkingMatrix *ᵥ w + 2 • Pi.single v₀ 1)
        (e - (2 * n + b + M⁻¹ v₀ v₀)) := fun w e hw he => by
    have h := isExponent_add h1 (hsol w) he
    convert h using 2
    simp [dotProduct, Pi.single_apply, hw, hb]
    ring
  have hiff : ∀ (w : Fin s → ℤ), w v₀ = n →
      (IsExponent Γ (a + 2 • Γ.linkingMatrix *ᵥ w + 2 • Pi.single v₀ 1)
        (e - (2 * n + b + M⁻¹ v₀ v₀)) ↔ IsExponent Γ (a + 2 • Γ.linkingMatrix *ᵥ w) e) := by
    refine fun w hw => ⟨fun h => ?_, hadd w e hw⟩
    have h2 := hadd w _ hw ⟨_, hsol w, rfl⟩
    rw [← sub_left_inj.1 (h2.unique h)]
    exact ⟨_, hsol w, rfl⟩
  rw [complementCoeff, complementCoeff]
  congr 1
  symm
  refine finsum_mem_eq_of_bijOn (fun l => l + 2 • Pi.single v₀ 1)
    ⟨?_, (add_left_injective _).injOn, ?_⟩ fun l _ => ?_
  · rintro _ ⟨⟨w, hw, rfl⟩, he⟩
    exact ⟨⟨w, hw, add_right_comm _ _ _⟩, (hiff w hw).2 he⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, he⟩
    rw [add_right_comm] at he ⊢
    exact ⟨_, ⟨⟨w, hw, rfl⟩, (hiff w hw).1 he⟩, rfl⟩
  · congr 1
    · congr 1
      simp
    · refine Finset.prod_congr rfl fun v hv => ?_
      simp [Finset.ne_of_mem_erase hv]

/-- If the other vertices form a negative definite graph, finitely many vectors of the series have
an exponent below a bound. -/
theorem finite_isExponent_le {s : ℕ} {Γ : Graph (s + 1)} {v₀ : Fin (s + 1)}
    (h : (Γ.deleteVertex v₀).IsNegativeDefinite) (a : Fin (s + 1) → ℤ) (n : ℤ) (C : ℚ) :
    {l : Fin (s + 1) → ℤ | (∃ w : Fin (s + 1) → ℤ, w v₀ = n ∧ l = a + 2 • Γ.linkingMatrix *ᵥ w) ∧
      ∃ e ≤ C, IsExponent Γ l e}.Finite := by
  classical
  rcases Set.eq_empty_or_nonempty {l : Fin (s + 1) → ℤ | (∃ w : Fin (s + 1) → ℤ, w v₀ = n ∧
    l = a + 2 • Γ.linkingMatrix *ᵥ w) ∧ ∃ e ≤ C, IsExponent Γ l e} with h0 | ⟨l₀, ⟨w₀, hw₀, hl₀⟩,
      e₀, -, y₀, hy₀, he₀⟩
  · rw [h0]
    exact Set.finite_empty
  have hM : ∀ i j, (Γ.deleteVertex v₀).linkingMatrix i j =
      Γ.linkingMatrix (v₀.succAbove i) (v₀.succAbove j) := fun i j => by
    simp only [Graph.linkingMatrix, of_apply, Graph.deleteVertex, SimpleGraph.comap_adj,
      Function.comp_apply, (Fin.succAbove_right_injective (p := v₀)).eq_iff]
  refine ((Checks.WeaklyNegativeDefinite.finite_setOf_form_le h
    (fun i => -(l₀ (v₀.succAbove i) : ℚ)) (C - e₀)).image
      fun x => l₀ + 2 • Γ.linkingMatrix *ᵥ v₀.insertNth 0 x).subset ?_
  rintro l ⟨⟨w, hw, hl⟩, e, heC, he⟩
  obtain ⟨x, hx⟩ : ∃ x, w - w₀ = v₀.insertNth 0 x := by
    refine ⟨v₀.removeNth (w - w₀), ?_⟩
    conv_lhs => rw [← v₀.insertNth_self_removeNth (w - w₀)]
    rw [Pi.sub_apply, hw, hw₀, sub_self]
  have hl' : l = l₀ + 2 • Γ.linkingMatrix *ᵥ v₀.insertNth 0 x := by
    rw [← hx, hl, hl₀, mulVec_sub, smul_sub]
    abel
  refine ⟨x, ?_, hl'.symm⟩
  set X : Fin (s + 1) → ℚ := fun v => ((v₀.insertNth 0 x : Fin (s + 1) → ℤ) v : ℚ) with hX
  have hMX : Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ X =
      fun v => ((Γ.linkingMatrix *ᵥ v₀.insertNth 0 x) v : ℚ) := by
    funext v
    simp [hX, mulVec, dotProduct]
  have h1 := he.unique (hl' ▸ isExponent_add hMX hy₀ ⟨y₀, hy₀, he₀⟩)
  rw [← hMX, add_dotProduct, dotProduct_mulVec_comm, hy₀] at h1
  have h2 : X ⬝ᵥ (fun v => (l₀ v : ℚ)) =
      (fun i => (l₀ (v₀.succAbove i) : ℚ)) ⬝ᵥ fun i => (x i : ℚ) := by
    rw [dotProduct_comm, dotProduct, dotProduct, Fin.sum_univ_succAbove _ v₀]
    simp [hX]
  have h3 : X ⬝ᵥ Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ X = (fun i => (x i : ℚ)) ⬝ᵥ
      (Γ.deleteVertex v₀).linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (x i : ℚ) := by
    rw [dotProduct, dotProduct, Fin.sum_univ_succAbove _ v₀]
    simp [hX, mulVec, dotProduct, Fin.sum_univ_succAbove _ v₀, hM]
  rw [h2, h3] at h1
  rw [Set.mem_ofPred_eq, neg_mulVec, dotProduct_neg,
    show (fun i => -(l₀ (v₀.succAbove i) : ℚ)) = -fun i => (l₀ (v₀.succAbove i) : ℚ) from rfl,
    neg_dotProduct]
  linarith

/-- **The series is well defined** when the other vertices form a negative definite graph: it has
the coefficients that its formula gives. -/
theorem coeff_complementSeries {s : ℕ} {Γ : Graph (s + 1)} {v₀ : Fin (s + 1)}
    (h : (Γ.deleteVertex v₀).IsNegativeDefinite) (a : Fin (s + 1) → ℤ) (n k : ℤ) (e : ℚ) :
    (complementSeries Γ v₀ a n k).coeff e = complementCoeff Γ v₀ a n k e := by
  have hs : (Function.support (complementCoeff Γ v₀ a n k)).IsPWO := by
    refine Set.IsWF.isPWO (Set.isWF_iff_no_descending_seq.2 fun g hg hmem => ?_)
    choose l hl using fun j => exists_ne_zero_of_finsum_mem_ne_zero (right_ne_zero_of_mul (hmem j))
    have hinj : Function.Injective l := fun i j hij => hg.injective
      ((hl i).1.2.unique (hij ▸ (hl j).1.2))
    refine Set.infinite_range_of_injective hinj ((finite_isExponent_le h a n (g 0)).subset ?_)
    rintro _ ⟨j, rfl⟩
    exact ⟨(hl j).1.1, g j, hg.antitone (Nat.zero_le j), (hl j).1.2⟩
  rw [complementSeries, dif_pos hs]

/-- If the other vertices present an integral homology sphere, a vector with entry `0` at the
distinguished vertex and an even image is even. -/
theorem two_dvd {s : ℕ} {Γ : Graph (s + 1)} {v₀ : Fin (s + 1)}
    (hdet : IsUnit (Γ.deleteVertex v₀).linkingMatrix.det) (w : Fin (s + 1) → ℤ) (hw : w v₀ = 0)
    (h : ∀ v, 2 ∣ (Γ.linkingMatrix *ᵥ w) v) (v : Fin (s + 1)) : 2 ∣ w v := by
  classical
  choose u hu using fun i => h (v₀.succAbove i)
  have hM : ∀ i j, (Γ.deleteVertex v₀).linkingMatrix i j =
      Γ.linkingMatrix (v₀.succAbove i) (v₀.succAbove j) := fun i j => by
    simp only [Graph.linkingMatrix, of_apply, Graph.deleteVertex, SimpleGraph.comap_adj,
      Function.comp_apply, (Fin.succAbove_right_injective (p := v₀)).eq_iff]
  have h1 : (Γ.deleteVertex v₀).linkingMatrix *ᵥ (fun i => w (v₀.succAbove i)) = 2 • u := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, ← hu i]
    simp [mulVec, dotProduct, Fin.sum_univ_succAbove _ v₀, hw, hM]
  have h2 : (fun i => w (v₀.succAbove i)) = 2 • (Γ.deleteVertex v₀).linkingMatrix⁻¹ *ᵥ u := by
    rw [← mulVec_smul, ← h1, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  cases v using v₀.succAboveCases with
  | x => rw [hw]; exact dvd_zero 2
  | p i => exact ⟨((Γ.deleteVertex v₀).linkingMatrix⁻¹ *ᵥ u) i, by simpa using congrFun h2 i⟩

/-- **The series of the knot** is that of its complement at the self-conjugate relative spinᶜ
structure, whatever label stands for this structure and whatever `n` is. -/
theorem knotSeries_eq_complementSeries {s : ℕ} {Γ : Graph (s + 1)} {v₀ : Fin (s + 1)}
    (hdet : IsUnit (Γ.deleteVertex v₀).linkingMatrix.det)
    (hlong : ∃ u : Fin (s + 1) → ℤ, u v₀ = 1 ∧ Γ.linkingMatrix *ᵥ u = 0) {a : Fin (s + 1) → ℤ}
    (ha : Γ.IsSpinCLabel a) (hconj : SameRelativeLabel Γ v₀ a (-a)) (n k : ℤ) :
    knotSeries Γ v₀ k = complementSeries Γ v₀ a n k := by
  have h : ∃ a, Γ.IsSpinCLabel a ∧ SameRelativeLabel Γ v₀ a (-a) := ⟨a, ha, hconj⟩
  obtain ⟨u, hu, hu0⟩ := hlong
  have hn : complementSeries Γ v₀ a n k = complementSeries Γ v₀ a 0 k := by
    have h1 := complementSeries_add_mulVec Γ v₀ a (n • u) 0 k
    rw [mulVec_smul, hu0, smul_zero, smul_zero, add_zero, Pi.smul_apply, hu, smul_eq_mul, mul_one,
      zero_add] at h1
    exact h1.symm
  rw [hn, knotSeries, dif_pos h]
  obtain ⟨ha', w', hw', hconj'⟩ := h.choose_spec
  obtain ⟨w, hw, hconj⟩ := hconj
  set a' := h.choose
  choose x hx using two_dvd hdet (w - w') (by rw [Pi.sub_apply, hw, hw', sub_zero]) fun v => by
    have h1 := congrFun hconj v
    have h2 := congrFun hconj' v
    have h3 := (ha v).trans (ha' v).symm
    rw [mulVec_sub]
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1 h2 ⊢
    simp only [Int.ModEq] at h3
    omega
  have hx' : a' = a + 2 • Γ.linkingMatrix *ᵥ x := by
    have hwx : w - w' = 2 • x := funext fun v => by rw [hx]; simp
    have h1 : 2 • a' = 2 • (a + 2 • Γ.linkingMatrix *ᵥ x) := by
      rw [← mulVec_smul, ← hwx, mulVec_sub, smul_add, smul_sub, ← hconj, ← hconj', two_smul,
        two_smul]
      abel
    exact smul_right_injective _ (two_ne_zero : (2 : ℕ) ≠ 0) h1
  have hx0 : x v₀ = 0 := by
    have h1 := hx v₀
    rw [Pi.sub_apply, hw, hw'] at h1
    omega
  rw [hx', complementSeries_add_mulVec, hx0, add_zero]

/-- The series is odd under `x ↦ x⁻¹`. -/
theorem knotSeries_neg {s : ℕ} (Γ : Graph s) (v₀ : Fin s) (k : ℤ) :
    knotSeries Γ v₀ (-k) = -knotSeries Γ v₀ k := by
  rw [knotSeries, knotSeries]
  split_ifs with h
  · obtain ⟨-, w, hw, hconj⟩ := h.choose_spec
    have h1 := complementSeries_neg Γ v₀ h.choose 0 k
    rw [sub_eq_iff_eq_add'.1 hconj, complementSeries_add_mulVec, hw, add_zero, neg_zero] at h1
    rw [h1, neg_neg]
  · exact neg_zero.symm

/-- The graph with one vertex of weight `w`. -/
def point (w : ℤ) : Graph 1 := ⟨⊥, fun _ => w⟩

theorem linkingMatrix_point (w : ℤ) : (point w).linkingMatrix = diagonal fun _ => w := by
  ext i j
  simp [Graph.linkingMatrix, point, Subsingleton.elim i j]

theorem degree_point (w : ℤ) (i : Fin 1) : (point w).degree i = 0 := by
  simp [Graph.degree, point]

theorem knotSeries_eq_single {s : ℕ} {Γ : Graph s} {v₀ : Fin s} {k : ℤ} {e₀ c : ℚ}
    (hodd : ∀ w : Fin s → ℤ, w v₀ = 0 → (∀ v, 2 ∣ (Γ.linkingMatrix *ᵥ w) v) → ∀ v, 2 ∣ w v)
    (h : ∀ e, latticeCoeff Γ v₀ k e = if e = e₀ then c else 0) :
    knotSeries Γ v₀ k = HahnSeries.single e₀ c := by
  have hs : (Function.support (latticeCoeff Γ v₀ k)).IsPWO :=
    ((Set.finite_singleton e₀).subset fun e he => by
      by_contra hne
      exact he ((h e).trans (if_neg hne))).isPWO
  rw [knotSeries_eq_dite hodd, dif_pos hs]
  ext e
  rw [HahnSeries.coeff_single]
  refine (h e).trans ?_
  congr

/-- **The unknot**, as a single vertex of weight `0`, has the series `x^{1/2} - x^{-1/2}`. -/
theorem knotSeries_vertex (k : ℤ) : knotSeries (⟨⊥, fun _ => 0⟩ : Graph 1) 0 k =
    (if k = 1 then 1 else 0) - (if k = -1 then 1 else 0) := by
  change knotSeries (point 0) 0 k = _
  have hM : (point 0).linkingMatrix = 0 := by
    rw [linkingMatrix_point]
    exact diagonal_zero
  have hexp : ∀ y : Fin 1 → ℤ, latticeExponent (point 0) y = 0 := fun y => by
    rw [latticeExponent, signature_map_intCast_of_subsingleton _ 0, hM]
    simp [point]
  have hc : ∀ e, latticeCoeff (point 0) 0 k e = if e = 0 then vertexCoeff 1 k else 0 := by
    intro e
    have hset : {y : Fin 1 → ℤ | y 0 = 0 ∧ (point 0).IsSpinCLabel ((point 0).linkingMatrix *ᵥ y) ∧
        latticeExponent (point 0) y = e} = {y | y = 0 ∧ e = 0} := by
      ext y
      refine ⟨fun h => ⟨funext fun i => by rw [Subsingleton.elim i 0]; exact h.1,
        h.2.2.symm.trans (hexp y)⟩, fun h => ?_⟩
      rw [h.1]
      exact ⟨rfl, fun v => by rw [degree_point, mulVec_zero]; rfl, (hexp 0).trans h.2.symm⟩
    have hpos : ((0 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℝ)).posInertia = 0 := by
      rw [Matrix.map_zero _ Int.cast_zero, ← diagonal_zero, posInertia_diagonal]
      simp
    rw [latticeCoeff, hset, hM, hpos, show Finset.univ.erase (0 : Fin 1) = ∅ by decide]
    split_ifs with h1 <;> simp [h1, degree_point]
  rw [knotSeries_eq_single (fun w hw _ v => by rw [Subsingleton.elim v 0, hw]; exact dvd_zero 2) hc,
    vertexCoeff_one, HahnSeries.single_sub]
  split_ifs <;> simp

theorem linkingMatrix_attachChain_one {s : ℕ} (Γ : Graph s) (v : Fin s) (k : Fin 1 → ℤ)
    (i j : Fin (s + 1)) : (Γ.attachChain v k).linkingMatrix i j =
      Fin.lastCases (Fin.lastCases (k 0) (fun j' => if j' = v then 1 else 0) j)
        (fun i' => Fin.lastCases (if i' = v then 1 else 0)
          (fun j' => Γ.linkingMatrix i' j') j) i := by
  classical
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last =>
      have h : (Γ.attachChain v k).weight (Fin.last s) = k 0 :=
        Graph.weight_attachChain_natAdd Γ v k 0
      simp [Graph.linkingMatrix, h]
    | cast j =>
      have h := (Graph.adj_attachChain_castAdd_natAdd Γ v k j 0)
      have h' : (Γ.attachChain v k).graph.Adj (Fin.last s) j.castSucc ↔ j = v := by
        rw [SimpleGraph.adj_comm]
        exact h.trans (by simp)
      simp [Graph.linkingMatrix, h', (Fin.castSucc_lt_last j).ne']
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      have h := (Graph.adj_attachChain_castAdd_natAdd Γ v k i 0)
      have h' : (Γ.attachChain v k).graph.Adj i.castSucc (Fin.last s) ↔ i = v :=
        h.trans (by simp)
      simp [Graph.linkingMatrix, h', (Fin.castSucc_lt_last i).ne]
    | cast j =>
      have h : (Γ.attachChain v k).graph.Adj i.castSucc j.castSucc ↔ Γ.graph.Adj i j :=
        Graph.adj_attachChain_castAdd_castAdd Γ v k i j
      have hw : (Γ.attachChain v k).weight i.castSucc = Γ.weight i :=
        Graph.weight_attachChain_castAdd Γ v k i
      simp [Graph.linkingMatrix, h, hw]

theorem degree_attachChain_one {s : ℕ} (Γ : Graph s) (v : Fin s) (k : Fin 1 → ℤ)
    (i : Fin (s + 1)) : (Γ.attachChain v k).degree i =
      Fin.lastCases 1 (fun i' => Γ.degree i' + if i' = v then 1 else 0) i := by
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last]
    exact Graph.degree_attachChain_natAdd Γ v k 0
  | cast i =>
    rw [Fin.lastCases_castSucc]
    exact Graph.degree_attachChain_castAdd Γ v k i

/-- The second diagram of the unknot: a leaf of weight `-1` at a vertex of weight `-1`. -/
def blownPoint : Graph 2 := (point (-1)).attachChain 0 ![-1]

theorem linkingMatrix_blownPoint : blownPoint.linkingMatrix = !![-1, 1; 1, -1] := by
  have h0 : (point (-1)).linkingMatrix = fun _ _ => -1 := by
    ext i j
    simp [Graph.linkingMatrix, point, Subsingleton.elim i j]
  ext i j
  rw [blownPoint, linkingMatrix_attachChain_one, h0]
  fin_cases i <;> fin_cases j <;> rfl

theorem degree_blownPoint (i : Fin 2) : blownPoint.degree i = 1 := by
  have h0 : (point (-1)).degree = fun _ => 0 := funext (degree_point _)
  rw [blownPoint, degree_attachChain_one, h0]
  fin_cases i <;> rfl

theorem knotSeries_blownPoint :
    knotSeries blownPoint 1 = knotSeries (⟨⊥, fun _ => 0⟩ : Graph 1) 0 := by
  have hI : (blownPoint.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      (blownPoint.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature = -1 := by
    have hM : blownPoint.linkingMatrix.map (Int.cast : ℤ → ℝ) =
        !![1, -1; 0, 1]ᵀ * diagonal ![-1, 0] * !![1, -1; 0, 1] := by
      rw [linkingMatrix_blownPoint]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ, diagonal]
    have hdet : IsUnit (!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det := by simp [det_fin_two]
    have hD : (diagonal ![-1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := isHermitian_diagonal _
    have h1 : Fintype.card {i // 0 < (![-1, 0] : Fin 2 → ℝ) i} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨i, hi⟩ => ?_⟩
      fin_cases i <;> norm_num at hi
    have h2 : Fintype.card {i // (![-1, 0] : Fin 2 → ℝ) i < 0} = 1 := by
      have h : (Finset.univ.filter fun i => (![-1, 0] : Fin 2 → ℝ) i < 0) = {0} := by
        ext i
        fin_cases i <;> norm_num
      rw [Fintype.card_subtype, h]
      rfl
    rw [hM, hD.posInertia_congr _ hdet, hD.signature_congr _ hdet, signature, posInertia_diagonal,
      negInertia_diagonal, h1, h2]
    norm_num
  have hmul : ∀ y : Fin 2 → ℤ,
      blownPoint.linkingMatrix *ᵥ y = ![-y 0 + y 1, y 0 - y 1] := fun y => by
    rw [linkingMatrix_blownPoint]
    funext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_succ]
    · simp [mulVec, dotProduct, Fin.sum_univ_succ]
      ring
  have hterm : ∀ (k : ℤ) (y : Fin 2 → ℤ),
      vertexCoeff (blownPoint.degree 1 + 1) (k - (blownPoint.linkingMatrix *ᵥ y) 1) *
        ∏ v ∈ Finset.univ.erase 1, vertexCoeff (blownPoint.degree v)
          (-(blownPoint.linkingMatrix *ᵥ y) v) =
      (if k = y 0 - y 1 then 1 else 0) * vertexCoeff 1 (y 0 - y 1) := fun k y => by
    have h0 : -(blownPoint.linkingMatrix *ᵥ y) 0 = y 0 - y 1 := by
      rw [hmul]
      exact (by ring : -(-y 0 + y 1) = y 0 - y 1)
    have h1 : (blownPoint.linkingMatrix *ᵥ y) 1 = y 0 - y 1 := by
      rw [hmul]
      rfl
    rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.prod_singleton, h0, h1,
      degree_blownPoint, degree_blownPoint, vertexCoeff_two]
    simp only [sub_eq_zero]
  have hc : ∀ k e, latticeCoeff blownPoint 1 k e = if e = 0 then vertexCoeff 1 k else 0 := by
    intro k e
    classical
    rw [latticeCoeff, hI.1, pow_zero, one_mul]
    simp only [hterm]
    have hone : ∀ y ∈ {y : Fin 2 → ℤ | y 1 = 0 ∧
        blownPoint.IsSpinCLabel (blownPoint.linkingMatrix *ᵥ y) ∧ latticeExponent blownPoint y = e},
        (if k = y 0 - y 1 then (1 : ℚ) else 0) * vertexCoeff 1 (y 0 - y 1) ≠ 0 → y = ![k, 0] := by
      intro y hy hne
      have h1 : k = y 0 - y 1 := by
        by_contra h1
        rw [if_neg h1, zero_mul] at hne
        exact hne rfl
      funext i
      fin_cases i
      · show y 0 = k
        rw [h1, hy.1, sub_zero]
      · exact hy.1
    rw [finsum_mem_eq_ite hone]
    by_cases h0 : vertexCoeff 1 k = 0
    · simp [h0]
    have hk : k = 1 ∨ k = -1 := by
      by_contra! hk
      exact h0 (by rw [vertexCoeff_one, if_neg hk.1, if_neg hk.2, sub_zero])
    have hexp : latticeExponent blownPoint ![k, 0] = 0 := by
      have hw : blownPoint.weight = fun _ => -1 := by
        funext i
        fin_cases i <;> rfl
      rw [latticeExponent, hI.2, hmul, hw]
      rcases hk with rfl | rfl <;> norm_num [Fin.sum_univ_succ, dotProduct]
    have hlab : blownPoint.IsSpinCLabel (blownPoint.linkingMatrix *ᵥ ![k, 0]) := by
      intro v
      rw [hmul, degree_blownPoint]
      rcases hk with rfl | rfl <;> fin_cases v <;> decide
    have hiff : ![k, 0] ∈ {y : Fin 2 → ℤ | y 1 = 0 ∧ blownPoint.IsSpinCLabel
        (blownPoint.linkingMatrix *ᵥ y) ∧ latticeExponent blownPoint y = e} ↔ e = 0 :=
      ⟨fun h => h.2.2.symm.trans hexp, fun h => ⟨rfl, hlab, hexp.trans h.symm⟩⟩
    rw [if_congr hiff rfl rfl]
    simp
  have hodd : ∀ w : Fin 2 → ℤ, w 1 = 0 → (∀ v, 2 ∣ (blownPoint.linkingMatrix *ᵥ w) v) →
      ∀ v, 2 ∣ w v := fun w hw h v => by
    have h0 := h 1
    rw [hmul] at h0
    fin_cases v
    · simpa [hw] using h0
    · simp [hw]
  funext k
  rw [knotSeries_eq_single hodd (hc k), knotSeries_vertex, vertexCoeff_one, HahnSeries.single_sub]
  split_ifs <;> simp

/-- **The unknot**, as an edge between two vertices of weight `-1`, has the series
`x^{1/2} - x^{-1/2}`. -/
theorem knotSeries_edge (k : ℤ) : knotSeries (⟨⊤, fun _ => -1⟩ : Graph 2) 1 k =
    (if k = 1 then 1 else 0) - (if k = -1 then 1 else 0) := by
  have hadj : blownPoint.graph.Adj 0 1 := by
    by_contra h
    have h1 := congrFun (congrFun linkingMatrix_blownPoint 0) 1
    rw [Graph.linkingMatrix, of_apply, if_neg zero_ne_one, if_neg h] at h1
    exact zero_ne_one h1
  have hg : blownPoint.graph = ⊤ := by
    ext i j
    rw [SimpleGraph.top_adj]
    refine ⟨fun h => h.ne, fun h => ?_⟩
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, hadj, hadj.symm, absurd rfl h]
  have hw : blownPoint.weight = fun _ => -1 := by
    funext i
    fin_cases i <;> rfl
  rw [show (⟨⊤, fun _ => -1⟩ : Graph 2) = blownPoint by rw [← hg, ← hw], knotSeries_blownPoint]
  exact knotSeries_vertex k

theorem trefoilLegs : IsTorusKnotLegs 2 3 ![-2] ![-3] :=
  ⟨by simp, by simp, 1, 1, by norm_num, by norm_num [chainFraction, chainPair],
    by norm_num [chainFraction, chainPair]⟩

/-- The plumbing tree of the positive trefoil. -/
def trefoil : Graph 4 := twoLegGraph trefoilLegs

theorem weight_trefoil : trefoil.weight = ![-1, -2, -3, -6] := by
  funext i
  fin_cases i <;> rfl

theorem linkingMatrix_trefoil :
    trefoil.linkingMatrix = !![-1, 1, 1, 1; 1, -2, 0, 0; 1, 0, -3, 0; 1, 0, 0, -6] := by
  have h0 : (⟨⊥, fun _ => -1⟩ : Graph 1).linkingMatrix = fun _ _ => -1 := by
    ext i j
    simp [Graph.linkingMatrix, Subsingleton.elim i j]
  ext i j
  rw [trefoil, twoLegGraph, linkingMatrix_attachChain_one]
  simp only [linkingMatrix_attachChain_one]
  rw [h0]
  fin_cases i <;> fin_cases j <;> rfl

theorem degree_trefoil (i : Fin 4) : trefoil.degree i = ![3, 1, 1, 1] i := by
  have h0 : (⟨⊥, fun _ => -1⟩ : Graph 1).degree = fun _ => 0 := by
    ext i
    simp [Graph.degree]
  rw [trefoil, twoLegGraph, degree_attachChain_one]
  simp only [degree_attachChain_one]
  rw [h0]
  fin_cases i <;> rfl

theorem inertia_trefoil :
    (trefoil.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia = 0 ∧
      (trefoil.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature = -3 := by
  set P : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; -1 / 2, 1, 0, 0; -1 / 3, 0, 1, 0; -1 / 6, 0, 0, 1] with hP
  set d : Fin 4 → ℝ := ![0, -2, -3, -6] with hd
  have hM : trefoil.linkingMatrix.map (Int.cast : ℤ → ℝ) = Pᵀ * diagonal d * P := by
    rw [linkingMatrix_trefoil]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [hP, hd, Matrix.mul_apply, Fin.sum_univ_succ, diagonal, Matrix.vecHead,
        Matrix.vecTail]
  have hdet : IsUnit P.det := by
    simp [hP, det_succ_row_zero, Fin.sum_univ_succ]
  have hD : (diagonal d).IsHermitian := isHermitian_diagonal _
  rw [hM, hD.posInertia_congr P hdet, hD.signature_congr P hdet, signature, posInertia_diagonal,
    negInertia_diagonal]
  have h1 : Fintype.card {i // 0 < d i} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨i, hi⟩ => ?_⟩
    fin_cases i <;> norm_num [hd] at hi
  have h2 : Fintype.card {i // d i < 0} = 3 := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun i => d i < 0) = {1, 2, 3} := by
      ext i
      fin_cases i <;> norm_num [hd] <;> decide
    rw [this]
    rfl
  rw [h1, h2]
  norm_num

theorem mulVec_trefoil (y : Fin 4 → ℤ) :
    trefoil.linkingMatrix *ᵥ y =
      ![-y 0 + y 1 + y 2 + y 3, y 0 - 2 * y 1, y 0 - 3 * y 2, y 0 - 6 * y 3] := by
  rw [linkingMatrix_trefoil]
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The only vector that contributes to the coefficient at `x^{k/2}` for the trefoil. -/
def trefoilVector (k : ℤ) : Fin 4 → ℤ := ![k, 2 * ((k + 2) / 4), (k + 1) / 3, 0]

/-- The term of a vector for the trefoil. -/
noncomputable def trefoilTerm (k : ℤ) (y : Fin 4 → ℤ) : ℚ :=
  vertexCoeff (trefoil.degree 3 + 1) (k - (trefoil.linkingMatrix *ᵥ y) 3) *
    ∏ v ∈ Finset.univ.erase 3, vertexCoeff (trefoil.degree v) (-(trefoil.linkingMatrix *ᵥ y) v)

theorem trefoilTerm_eq (k : ℤ) (y : Fin 4 → ℤ) : trefoilTerm k y =
    (if k = y 0 - 6 * y 3 then 1 else 0) * (vertexCoeff 3 (y 0 - y 1 - y 2 - y 3) *
      (((if 2 * y 1 - y 0 = 1 then 1 else 0) - (if 2 * y 1 - y 0 = -1 then 1 else 0)) *
      ((if 3 * y 2 - y 0 = 1 then 1 else 0) - (if 3 * y 2 - y 0 = -1 then 1 else 0)))) := by
  have he : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  have h0 : -(trefoil.linkingMatrix *ᵥ y) 0 = y 0 - y 1 - y 2 - y 3 := by
    rw [mulVec_trefoil]
    exact (by ring : -(-y 0 + y 1 + y 2 + y 3) = y 0 - y 1 - y 2 - y 3)
  have h1 : -(trefoil.linkingMatrix *ᵥ y) 1 = 2 * y 1 - y 0 := by
    rw [mulVec_trefoil]
    exact neg_sub _ _
  have h2 : -(trefoil.linkingMatrix *ᵥ y) 2 = 3 * y 2 - y 0 := by
    rw [mulVec_trefoil]
    exact neg_sub _ _
  have h3 : (trefoil.linkingMatrix *ᵥ y) 3 = y 0 - 6 * y 3 := by
    rw [mulVec_trefoil]
    rfl
  rw [trefoilTerm, he, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, h0, h1, h2, h3, degree_trefoil, degree_trefoil, degree_trefoil,
    degree_trefoil]
  rw [show (![3, 1, 1, 1] : Fin 4 → ℕ) 3 + 1 = 2 from rfl,
    show (![3, 1, 1, 1] : Fin 4 → ℕ) 0 = 3 from rfl,
    show (![3, 1, 1, 1] : Fin 4 → ℕ) 1 = 1 from rfl,
    show (![3, 1, 1, 1] : Fin 4 → ℕ) 2 = 1 from rfl,
    vertexCoeff_two, vertexCoeff_one, vertexCoeff_one]
  simp only [sub_eq_zero]

theorem isSpinCLabel_trefoil {y : Fin 4 → ℤ}
    (h : trefoil.IsSpinCLabel (trefoil.linkingMatrix *ᵥ y)) :
    (-y 0 + y 1 + y 2 + y 3) % 2 = 1 := by
  have h0 := h 0
  rw [mulVec_trefoil, degree_trefoil] at h0
  have h1 : (-y 0 + y 1 + y 2 + y 3) ≡ 3 [ZMOD 2] := h0
  simpa [Int.ModEq] using h1

theorem trefoilTerm_ne_zero {k : ℤ} {y : Fin 4 → ℤ} (hy : y 3 = 0)
    (h : trefoil.IsSpinCLabel (trefoil.linkingMatrix *ᵥ y)) (hne : trefoilTerm k y ≠ 0) :
    y = trefoilVector k := by
  have hp := isSpinCLabel_trefoil h
  rw [trefoilTerm_eq] at hne
  have h1 : k = y 0 - 6 * y 3 := by
    by_contra h1
    rw [if_neg h1, zero_mul] at hne
    exact hne rfl
  have h2 : 2 * y 1 - y 0 = 1 ∨ 2 * y 1 - y 0 = -1 := by
    by_contra! h2
    rw [if_neg h2.1, if_neg h2.2, sub_zero, zero_mul, mul_zero, mul_zero] at hne
    exact hne rfl
  have h3 : 3 * y 2 - y 0 = 1 ∨ 3 * y 2 - y 0 = -1 := by
    by_contra! h3
    rw [if_neg h3.1, if_neg h3.2, sub_zero, mul_zero, mul_zero, mul_zero] at hne
    exact hne rfl
  funext i
  fin_cases i
  · show y 0 = k
    omega
  · show y 1 = 2 * ((k + 2) / 4)
    omega
  · show y 2 = (k + 1) / 3
    omega
  · exact hy

/-- The coefficient of the series of the trefoil at `x^{k/2}`. -/
def trefoilSign (k : ℤ) : ℚ :=
  if k % 12 = 1 ∨ k % 12 = 11 then (if 0 < k then -1 / 2 else 1 / 2)
  else if k % 12 = 5 ∨ k % 12 = 7 then (if 0 < k then 1 / 2 else -1 / 2) else 0

theorem trefoilTerm_trefoilVector (k : ℤ) : trefoilTerm k (trefoilVector k) = trefoilSign k := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * (2 * ((k + 2) / 4)) - k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * ((k + 1) / 3) - k := ⟨_, rfl⟩
  have hterm : trefoilTerm k (trefoilVector k) =
      vertexCoeff 3 (k - 2 * ((k + 2) / 4) - (k + 1) / 3) *
        (((if a = 1 then 1 else 0) - (if a = -1 then 1 else 0)) *
          ((if b = 1 then 1 else 0) - (if b = -1 then 1 else 0))) := by
    rw [trefoilTerm_eq, ha, hb]
    simp only [trefoilVector,
      show (![k, 2 * ((k + 2) / 4), (k + 1) / 3, 0] : Fin 4 → ℤ) 0 = k from rfl,
      show (![k, 2 * ((k + 2) / 4), (k + 1) / 3, 0] : Fin 4 → ℤ) 1 = 2 * ((k + 2) / 4) from rfl,
      show (![k, 2 * ((k + 2) / 4), (k + 1) / 3, 0] : Fin 4 → ℤ) 2 = (k + 1) / 3 from rfl,
      show (![k, 2 * ((k + 2) / 4), (k + 1) / 3, 0] : Fin 4 → ℤ) 3 = 0 from rfl, mul_zero, sub_zero,
      if_true, one_mul]
  have hv : k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11 →
      vertexCoeff 3 (k - 2 * ((k + 2) / 4) - (k + 1) / 3) =
        if 0 < k then -(1 / 2) else 1 / 2 := fun h => by
    rw [vertexCoeff_three (by rw [Int.odd_iff]; rcases h with h | h | h | h <;> omega)]
    exact if_congr (by rcases h with h | h | h | h <;> omega) rfl rfl
  rw [hterm, trefoilSign]
  have h12 : k % 2 = 0 ∨ k % 3 = 0 ∨ k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11 := by omega
  rcases h12 with h | h | h | h | h | h
  · rw [if_neg (c := a = 1) (by omega), if_neg (c := a = -1) (by omega),
      if_neg (c := k % 12 = 1 ∨ k % 12 = 11) (by omega),
      if_neg (c := k % 12 = 5 ∨ k % 12 = 7) (by omega)]
    simp
  · rw [if_neg (c := b = 1) (by omega), if_neg (c := b = -1) (by omega),
      if_neg (c := k % 12 = 1 ∨ k % 12 = 11) (by omega),
      if_neg (c := k % 12 = 5 ∨ k % 12 = 7) (by omega)]
    simp
  all_goals rw [hv (by omega)]
  · obtain rfl : a = -1 := by omega
    obtain rfl : b = -1 := by omega
    rw [if_pos (c := k % 12 = 1 ∨ k % 12 = 11) (by omega)]
    by_cases hk : 0 < k <;> norm_num [hk]
  · obtain rfl : a = -1 := by omega
    obtain rfl : b = 1 := by omega
    rw [if_neg (c := k % 12 = 1 ∨ k % 12 = 11) (by omega),
      if_pos (c := k % 12 = 5 ∨ k % 12 = 7) (by omega)]
    by_cases hk : 0 < k <;> norm_num [hk]
  · obtain rfl : a = 1 := by omega
    obtain rfl : b = -1 := by omega
    rw [if_neg (c := k % 12 = 1 ∨ k % 12 = 11) (by omega),
      if_pos (c := k % 12 = 5 ∨ k % 12 = 7) (by omega)]
    by_cases hk : 0 < k <;> norm_num [hk]
  · obtain rfl : a = 1 := by omega
    obtain rfl : b = 1 := by omega
    rw [if_pos (c := k % 12 = 1 ∨ k % 12 = 11) (by omega)]
    by_cases hk : 0 < k <;> norm_num [hk]

theorem latticeExponent_trefoilVector {k : ℤ}
    (h : k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11) :
    latticeExponent trefoil (trefoilVector k) = 1 + ((k : ℚ) ^ 2 - 1) / 24 := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * ((k + 2) / 4) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (k + 1) / 3 := ⟨_, rfl⟩
  have hb' : (2 * b - k) ^ 2 = 1 := by
    obtain h' | h' : 2 * b - k = 1 ∨ 2 * b - k = -1 := by omega
    all_goals rw [h']; norm_num
  have hc' : (3 * c - k) ^ 2 = 1 := by
    obtain h' | h' : 3 * c - k = 1 ∨ 3 * c - k = -1 := by
      rcases h with h | h | h | h <;> omega
    all_goals rw [h']; norm_num
  have hq : trefoilVector k ⬝ᵥ trefoil.linkingMatrix *ᵥ trefoilVector k =
      k * (-k + b + c) + b * (k - 2 * b) + c * (k - 3 * c) := by
    rw [mulVec_trefoil, trefoilVector, ← hb, ← hc]
    simp [dotProduct, Fin.sum_univ_succ]
    ring
  have hw : ∑ v, (trefoil.weight v : ℚ) = -12 := by
    rw [weight_trefoil]
    simp [Fin.sum_univ_succ]
    norm_num
  have h6 : 6 * (k * (-k + b + c) + b * (k - 2 * b) + c * (k - 3 * c)) = -k ^ 2 - 5 := by
    linear_combination (-3) * hb' - 2 * hc'
  have h6' : (6 : ℚ) * ((k * (-k + b + c) + b * (k - 2 * b) + c * (k - 3 * c) : ℤ) : ℚ) =
      -(k : ℚ) ^ 2 - 5 := by exact_mod_cast h6
  rw [latticeExponent, hq, hw, inertia_trefoil.2]
  push_cast at h6' ⊢
  linarith

theorem latticeCoeff_trefoil (k : ℤ) (e : ℚ) : latticeCoeff trefoil 3 k e =
    if e = 1 + ((k : ℚ) ^ 2 - 1) / 24 then trefoilSign k else 0 := by
  rw [latticeCoeff, inertia_trefoil.1, pow_zero, one_mul]
  change ∑ᶠ y ∈ _, trefoilTerm k y = _
  set S := {y : Fin 4 → ℤ | y 3 = 0 ∧ trefoil.IsSpinCLabel (trefoil.linkingMatrix *ᵥ y) ∧
    latticeExponent trefoil y = e}
  have hS : ∀ y ∈ S, trefoilTerm k y ≠ 0 → y = trefoilVector k := fun y hy hne =>
    trefoilTerm_ne_zero hy.1 hy.2.1 hne
  by_cases h0 : trefoilSign k = 0
  · rw [h0, ite_self]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun y hy => ?_
    by_contra hne
    exact hne (by rw [hS y hy hne, trefoilTerm_trefoilVector, h0])
  have hk : k % 12 = 1 ∨ k % 12 = 5 ∨ k % 12 = 7 ∨ k % 12 = 11 := by
    by_contra hk
    exact h0 (by rw [trefoilSign, if_neg (by omega), if_neg (by omega)])
  have he := latticeExponent_trefoilVector hk
  split_ifs with hE
  · have hmem : trefoilVector k ∈ S := by
      refine ⟨rfl, fun i => ?_, he.trans hE.symm⟩
      rw [mulVec_trefoil, degree_trefoil, trefoilVector]
      fin_cases i
      · show (-k + 2 * ((k + 2) / 4) + (k + 1) / 3 + 0) % 2 = 3 % 2
        rcases hk with h | h | h | h <;> omega
      · show (k - 2 * (2 * ((k + 2) / 4))) % 2 = 1 % 2
        omega
      · show (k - 3 * ((k + 1) / 3)) % 2 = 1 % 2
        rcases hk with h | h | h | h <;> omega
      · show (k - 6 * 0) % 2 = 1 % 2
        omega
    rw [← trefoilTerm_trefoilVector, ← finsum_mem_singleton (f := trefoilTerm k)]
    refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun y => ?_)
    refine and_congr_left fun hy => ⟨fun h => hS y h hy, fun h => ?_⟩
    rw [Set.mem_singleton_iff.1 h]
    exact hmem
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun y hy => ?_
    by_contra hne
    exact hE (hy.2.2.symm.trans (by rw [hS y hy hne, he]))

theorem two_dvd_trefoil (w : Fin 4 → ℤ) (hw : w 3 = 0)
    (h : ∀ v, 2 ∣ (trefoil.linkingMatrix *ᵥ w) v) (v : Fin 4) : 2 ∣ w v := by
  rw [mulVec_trefoil] at h
  have h0 : 2 ∣ -w 0 + w 1 + w 2 + w 3 := h 0
  have h2 : 2 ∣ w 0 - 3 * w 2 := h 2
  have h3 : 2 ∣ w 0 - 6 * w 3 := h 3
  fin_cases v
  · show 2 ∣ w 0
    omega
  · show 2 ∣ w 1
    omega
  · show 2 ∣ w 2
    omega
  · show 2 ∣ w 3
    omega

/-- **The series of the trefoil**: `½ ∑ ε_m q^{1 + (m² - 1)/24} (x^{m/2} - x^{-m/2})`, where `ε_m`
is `-1` for `m ≡ 1, 11` modulo `12` and `1` for `m ≡ 5, 7`. -/
theorem knotSeries_trefoil :
    knotSeries trefoil 3 = GukovManolescu.antisymmetrization fun m =>
      HahnSeries.single (1 + ((m : ℚ) ^ 2 - 1) / 24)
        (if m % 12 = 1 ∨ m % 12 = 11 then -1 else if m % 12 = 5 ∨ m % 12 = 7 then 1 else 0) := by
  have hsm : ∀ e x : ℚ, (1 / 2 : ℚ) • (HahnSeries.single e x : HahnSeries ℚ ℚ) =
      HahnSeries.single e (1 / 2 * x) := fun e x => by
    ext i
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single, smul_eq_mul,
      mul_ite, mul_zero]
  funext k
  rw [knotSeries_eq_single two_dvd_trefoil (latticeCoeff_trefoil k),
    GukovManolescu.antisymmetrization]
  by_cases hodd : Odd k
  · have hodd' := Int.odd_iff.1 hodd
    rcases lt_or_gt_of_ne (show k ≠ 0 by omega) with hk | hk
    · rw [if_neg (fun h => by omega), if_pos ⟨hodd, hk⟩, zero_sub, ← HahnSeries.single_neg, hsm,
        trefoilSign]
      push_cast
      rw [neg_sq]
      congr 2
      split_ifs <;> first | omega | norm_num
    · rw [if_pos ⟨hodd, hk⟩, if_neg (c := Odd k ∧ k < 0) (fun h => by omega), sub_zero, hsm,
        trefoilSign]
      congr 2
      split_ifs <;> first | omega | norm_num
  · have hodd' := mt Int.odd_iff.2 hodd
    rw [if_neg (fun h => hodd h.1), if_neg (fun h => hodd h.1), sub_zero, smul_zero, trefoilSign,
      if_neg (by omega), if_neg (by omega), HahnSeries.single_eq_zero]

/-- **`5` surgery on the positive trefoil**, a lens space, has no transform to compare with: the
exponents of `q` are not bounded below. -/
theorem not_isLaplaceDefined_trefoil (b : ℤ) :
    ¬ GukovManolescu.IsLaplaceDefined 5 1 b
      (GukovManolescu.surgerySeries 1 (knotSeries trefoil 3)) := by
  intro h
  let u : ℕ → ℤ := fun n => 30 * (n + |b| + 1) + 6 * b
  have hu : ∀ n, 0 < u n := fun n => by
    have h1 := neg_abs_le b
    have h2 := abs_nonneg b
    simp only [u]
    omega
  have hser : ∀ (z : ℤ), 0 < z → z % 6 = 0 →
      (GukovManolescu.surgerySeries 1 (knotSeries trefoil 3) z).coeff
        (1 + ((z : ℚ) ^ 2 - z) / 6) ≠ 0 := by
    intro z hz hz6
    have hat : ∀ k : ℤ, GukovManolescu.coeffAtExponent (knotSeries trefoil 3) ((k : ℚ) / 2) =
        HahnSeries.single (1 + ((k : ℚ) ^ 2 - 1) / 24) (trefoilSign k) := fun k => by
      rw [GukovManolescu.coeffAtExponent, mul_div_cancel₀ _ two_ne_zero,
        if_pos (Rat.den_intCast k), Rat.num_intCast,
        knotSeries_eq_single two_dvd_trefoil (latticeCoeff_trefoil k)]
    have h1 : (z : ℚ) - 1 / (2 * ((1 : ℕ) : ℚ)) = ((2 * z - 1 : ℤ) : ℚ) / 2 := by push_cast; ring
    have h2 : (z : ℚ) + 1 / (2 * ((1 : ℕ) : ℚ)) = ((2 * z + 1 : ℤ) : ℚ) / 2 := by push_cast; ring
    rw [GukovManolescu.surgerySeries, h1, h2, hat, hat, HahnSeries.coeff_sub,
      HahnSeries.coeff_single, HahnSeries.coeff_single, if_pos, if_neg]
    · rw [trefoilSign, if_pos (by omega), if_pos (by omega)]
      norm_num
    · push_cast
      intro h0
      have : (z : ℚ) = 0 := by linarith
      exact hz.ne' (by exact_mod_cast this)
    · push_cast
      ring
  have hinj : Function.Injective fun n : ℕ => ((u n : ℚ), 1 + ((u n : ℚ) ^ 2 - u n) / 6) :=
    fun n m hnm => by
      have h1 : u n = u m := Int.cast_injective (Prod.ext_iff.1 hnm).1
      simp only [u] at h1
      omega
  refine Set.infinite_range_of_injective hinj ((h 1).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨6 * (n + |b| + 1) + b, ?_⟩, hser (u n) (hu n) (by simp only [u]; omega), ?_⟩
  · simp only [u]
    push_cast
    ring
  · have h1 : (0 : ℚ) < u n := by exact_mod_cast hu n
    push_cast
    nlinarith

/-- A preimage under the linking matrix gives the number of a spinᶜ structure. -/
theorem surgeryLabel_eq {s : ℕ} {Γ : Graph s} (hdet : Γ.linkingMatrix.det ≠ 0) (v : Fin s) (p : ℤ)
    {a : Fin s → ℤ} {y : Fin s → ℚ}
    (hy : Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ y = fun u => (a u : ℚ)) :
    surgeryLabel Γ v p a = p / 2 * y v := by
  have hu := isUnit_det hdet
  rw [surgeryLabel, ← hy, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

/-- Conjugation of spinᶜ structures is negation. -/
theorem surgeryLabel_neg {s : ℕ} (Γ : Graph s) (v : Fin s) (p : ℤ) (a : Fin s → ℤ) :
    surgeryLabel Γ v p (-a) = -surgeryLabel Γ v p a := by
  rw [surgeryLabel, surgeryLabel, show (fun u => ((-a) u : ℚ)) = -fun u => (a u : ℚ) by
    funext u; simp, mulVec_neg, Pi.neg_apply, mul_neg]

/-- Two labels of one spinᶜ structure have numbers that differ by a multiple of `p`. -/
theorem surgeryLabel_add {s : ℕ} {Γ : Graph s} (hdet : Γ.linkingMatrix.det ≠ 0) (v : Fin s) (p : ℤ)
    (a n : Fin s → ℤ) :
    surgeryLabel Γ v p (a + 2 • Γ.linkingMatrix *ᵥ n) = surgeryLabel Γ v p a + p * n v := by
  have hu := isUnit_det hdet
  rw [surgeryLabel_eq hdet v p (y := (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
    (fun u => (a u : ℚ)) + fun u => 2 * (n u : ℚ)) ?_, surgeryLabel, Pi.add_apply]
  · ring
  · rw [mulVec_add, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    funext u
    simp [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The solid torus whose vertex has the weight `p`: the structure of the label `2 j` has the
number `j`. -/
theorem surgeryLabel_point (p j : ℤ) (hp : p ≠ 0) :
    surgeryLabel (⟨⊥, fun _ => p⟩ : Graph 1) 0 p (fun _ => 2 * j) = j := by
  have hM : (⟨⊥, fun _ => p⟩ : Graph 1).linkingMatrix = diagonal fun _ => p := by
    ext i j
    simp [Graph.linkingMatrix, Subsingleton.elim i j]
  have hp' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.2 hp
  rw [surgeryLabel_eq (by simp [hM, hp]) 0 p (y := fun _ => 2 * j / p)]
  · field_simp
  · rw [hM]
    funext i
    simp [mulVec_diagonal]
    field_simp

/-- The linear graph of a chain, the tree of a solid torus. -/
def path {n : ℕ} (k : Fin (n + 1) → ℤ) : Graph (n + 1) := ⟨SimpleGraph.pathGraph (n + 1), k⟩

theorem mulVec_path {n : ℕ} (k : Fin (n + 1) → ℤ) (y : Fin (n + 1) → ℚ) (j : Fin (n + 1)) :
    ((path k).linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ y) j = chainRow k 0 y j := by
  classical
  have h := Graph.linkingMatrix_attachChain_mulVec_natAdd (⟨⊥, fun _ => 0⟩ : Graph 1) 0 k
    (R := ℚ) 0 y j
  have hrow : ∀ i, (path k).linkingMatrix j i =
      ((⟨⊥, fun _ => 0⟩ : Graph 1).attachChain 0 k).linkingMatrix (Fin.natAdd 1 j)
        (Fin.natAdd 1 i) := fun i => by
      simp only [Graph.linkingMatrix, of_apply, path, SimpleGraph.pathGraph_adj,
        Graph.adj_attachChain_natAdd_natAdd, Graph.weight_attachChain_natAdd,
        (Fin.natAdd_injective (n + 1) 1).eq_iff]
  rw [Pi.zero_apply] at h
  rw [← h]
  simp only [mulVec, dotProduct]
  rw [Fin.sum_univ_add (a := 1) (b := n + 1)]
  simp [hrow]

/-- **Gluing.**  Let the leaf of weight `m` at `v` have the Seifert longitude as graph longitude,
and glue the chain `k` to it.  The structure glued from the self-conjugate relative structure
`M_Y b` of the knot complement, with `b` zero at the leaf, and a relative structure `a` of the solid
torus has the number of `a`. -/
theorem surgeryLabel_glue {s n : ℕ} {Γ : Graph s} {v : Fin s} {m : ℤ} {k : Fin (n + 1) → ℤ} (p : ℤ)
    (hΓ : Γ.linkingMatrix.det ≠ 0)
    (hm : (m : ℚ) = (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ v v)
    (hk : (path k).linkingMatrix.det ≠ 0)
    (hT : (Γ.attachChain v (k + Pi.single 0 m)).linkingMatrix.det ≠ 0)
    (b : Fin s → ℤ) (a : Fin (n + 1) → ℤ) :
    surgeryLabel (Γ.attachChain v (k + Pi.single 0 m)) (Fin.natAdd s 0) p
        (Fin.append (Γ.linkingMatrix *ᵥ b) (a + Pi.single 0 (b v))) =
      surgeryLabel (path k) 0 p a := by
  classical
  have huΓ := isUnit_det hΓ
  have huk := isUnit_det hk
  set y : Fin (n + 1) → ℚ := ((path k).linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun u => (a u : ℚ)
    with hy
  set x : Fin s → ℚ := (fun u => (b u : ℚ)) -
    y 0 • (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ Pi.single v 1 with hx
  have hpy : ∀ j, chainRow k 0 y j = a j := fun j => by
    rw [← mulVec_path, hy, mulVec_mulVec, mul_nonsing_inv _ huk, one_mulVec]
  have hxv : x v = b v - m * y 0 := by
    rw [hx, hm]
    simp [mul_comm]
  rw [surgeryLabel_eq hT _ p (y := Fin.append x y) ?_, surgeryLabel, Fin.append_right]
  funext u
  refine Fin.addCases (fun i => ?_) (fun j => ?_) u
  · rw [Graph.linkingMatrix_attachChain_mulVec_castAdd, Fin.append_left, hx, mulVec_sub,
      mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ huΓ, one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have h1 : (Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) *ᵥ fun u => (b u : ℚ)) i =
        ((Γ.linkingMatrix *ᵥ b) i : ℤ) := by simp [mulVec, dotProduct]
    rw [h1]
    by_cases hiv : i = v <;> simp [hiv]
  · rw [Graph.linkingMatrix_attachChain_mulVec_natAdd, Fin.append_right, hxv]
    have h1 := hpy j
    rw [chainRow] at h1 ⊢
    cases j using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, Fin.cons_zero] at h1 ⊢
      simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add]
      linear_combination h1
    | succ j =>
      have h0 : ∀ z : ℤ, (Pi.single 0 z : Fin (n + 1) → ℤ) j.succ = 0 := fun z => by simp
      rw [Fin.castSucc_succ, Fin.cons_succ] at h1 ⊢
      rw [Pi.add_apply, Pi.add_apply, h0, h0, add_zero, add_zero]
      exact h1

/-- The numbers of the spinᶜ structures of `p/r` surgery are the classes of `ℤ + (r + 1)/2` modulo
`p`, each once. -/
theorem surgeryLabel_bijective {s n : ℕ} {Γ : Graph s} {v : Fin s} (hneg : Γ.IsNegativeDefinite)
    (hdet : IsUnit Γ.linkingMatrix.det) {p : ℤ} {r : ℕ} (hp : p ≠ 0) (hr : 0 < r)
    (hpr : IsCoprime p (r : ℤ)) (w : Fin (n + 1) → ℤ)
    (hweak : (Γ.attachChain v w).IsWeaklyNegativeDefinite)
    (hcoef : (((p : ℚ) / r : ℚ) : WithTop ℚ) = Γ.seifertCoefficient v w) :
    (∀ a, (Γ.attachChain v w).IsSpinCLabel a →
      ∃ i : ℤ, surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a = i + ((r : ℚ) + 1) / 2) ∧
    (∀ a a', (Γ.attachChain v w).IsSpinCLabel a → (Γ.attachChain v w).IsSpinCLabel a' →
      ((∃ i : ℤ, surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a -
        surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a' = p * i) ↔
          (Γ.attachChain v w).SameSpinCLabel a a')) ∧
    ∀ i : ℤ, ∃ a, (Γ.attachChain v w).IsSpinCLabel a ∧ ∃ j : ℤ,
      surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a = i + ((r : ℚ) + 1) / 2 + p * j := by
  obtain ⟨φ, hφ⟩ := Γ.exists_plumbingSeries v hneg hdet 1 0
  obtain ⟨-, -, h1, h2, h3, -⟩ :=
    surgery_formula_neg hdet (Or.inl rfl) hφ hp hr hpr w hweak hcoef rfl
  have hβ : ∀ a : Fin (s + (n + 1)) → ℤ, surgeryLabel (Γ.attachChain v w) (Fin.natAdd s 0) p a =
      -(-(p * (((Γ.attachChain v w).linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
        fun i => (a i : ℚ)) (Fin.natAdd s 0)) / 2) := fun a => by
    rw [surgeryLabel]
    ring
  refine ⟨fun a ha => ?_, fun a a' ha ha' => ?_, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := h1 a ha
    refine ⟨-i - r, ?_⟩
    rw [hβ, hi]
    push_cast
    ring
  · rw [← h2 a a' ha ha', hβ, hβ]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨-i, by push_cast; linarith⟩
    · rintro ⟨i, hi⟩
      exact ⟨-i, by push_cast; linarith⟩
  · obtain ⟨a, ha, j, hj⟩ := h3 (-i - r)
    refine ⟨a, ha, -j, ?_⟩
    rw [hβ, hj]
    push_cast
    ring

end FurtherTheorems.PlumbedSurgery.Tests
