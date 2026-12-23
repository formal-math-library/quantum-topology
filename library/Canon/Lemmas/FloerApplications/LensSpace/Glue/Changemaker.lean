/-
From surgery shifts of a linear lattice to a changemaker and a parameter on the Berge list.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Glue.ClassNumber
import Canon.Lemmas.FloerApplications.LensSpace.Glue.Embedding
import Canon.Lemmas.Greene.LinearChangemaker
import Canon.Lemmas.Greene.VertexBasis.Basis

/-!
# The changemaker of a lens space surgery

A linear lattice with surgery shifts is the complement of a changemaker, and so it has a vertex
basis on the Berge list.  The shifts are recomputed on that basis, so that the class `k` of the
Berge list is tied to the labelling of the discriminant classes that the shifts come with.

## Main results

* `FarFloer.LensSpace.hasShifts_of_changemaker`: the shifts seen from a basis of the complement.
* `FarFloer.LensSpace.HasShifts.exists_changemaker`: Greene's obstruction with the parameter.
* `FarFloer.LensSpace.exists_changemaker_of_leastSquare`: the same from the least squares.
-/

open Matrix Finset Greene

namespace FarFloer.LensSpace

variable {n : ℕ}

/-- The classes of `p + 2 i` modulo `2 p` in the cubic lattice around `σ` have the surgery shifts
for the basis `w` of the complement. -/
def HasAmbientShifts {σ : Fin (n + 1) → ℤ} (w : Fin n → perp σ) (p : ℕ) (V : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i ≤ p → IsGreatest {r : ℚ | ∃ c : Fin (n + 1) → ℤ, (∀ j, Odd (c j)) ∧
      c ⬝ᵥ σ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧ r = ((n : ℚ) - restrictedSquare w c) / 4}
    (((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 - 2 * V (min i (p - i)))

variable {σ τ : Fin (n + 1) → ℤ} {p : ℕ} {V : ℕ → ℕ}

/-- The restricted square only sees the vector up to the norm and the component along `σ`. -/
theorem hasAmbientShifts_of_gram {w : Fin n → perp σ} (h : HasAmbientShifts w p V)
    (hdet : (Matrix.of fun a b => perpForm σ (w a) (w b)).det = σ ⬝ᵥ σ) (hσ : σ ⬝ᵥ σ ≠ 0)
    (f : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ)) (hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y)
    (hodd : ∀ c, (∀ j, Odd (f c j)) ↔ ∀ j, Odd (c j)) (hτ : f σ = τ) {x : Fin n → perp τ}
    (hx : (Matrix.of fun a b => perpForm τ (x a) (x b)).det = τ ⬝ᵥ τ) :
    HasAmbientShifts x p V := by
  intro i hi
  convert h i hi using 1
  subst hτ
  ext r
  have e : ∀ c, restrictedSquare x (f c) = restrictedSquare w c := fun c => by
    rw [dotProduct_gram_inv_mulVec hdet hσ, dotProduct_gram_inv_mulVec hx (by rwa [hf]),
      hf, hf, hf]
  constructor
  · rintro ⟨c, hc, hmod, rfl⟩
    obtain ⟨c, rfl⟩ := f.surjective c
    exact ⟨c, (hodd c).1 hc, by rwa [hf] at hmod, by rw [e]⟩
  · rintro ⟨c, hc, hmod, rfl⟩
    exact ⟨f c, (hodd c).2 hc, by rwa [hf], by rw [e]⟩

/-- **The shifts seen from a basis of the complement.**  If `τ` has entry one at `0` and `x` spans
its orthogonal complement, the covector of the entries at `0` of the `x` gives the line of
classes. -/
theorem hasShifts_of_changemaker {x : Fin n → perp τ} (h : HasAmbientShifts x p V)
    (h0 : τ 0 = 1) (hτ : τ ⬝ᵥ τ = (p : ℤ))
    (hspan : Submodule.span ℤ (Set.range x) = ⊤) :
    ∃ ξ₀ : Fin n → ℤ, HasShifts (Matrix.of fun a b => perpForm τ (x a) (x b)) p
      (fun a => (x a : Fin (n + 1) → ℤ) 0) ξ₀ V := by
  obtain ⟨⟨c, hc, hmod, -⟩, -⟩ := h 0 (Nat.zero_le _)
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod
  let c₀ : Fin (n + 1) → ℤ := c + (2 * (k - 1)) • τ
  have hc₀ : ∀ j, Odd (c₀ j) := fun j => by
    simp only [c₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact (hc j).add_even (even_two_mul _)
  have hc₀τ : c₀ ⬝ᵥ τ = -(p : ℤ) := by
    simp only [c₀, add_dotProduct, smul_dotProduct, hτ, smul_eq_mul]
    push_cast at hk
    linear_combination -hk
  set ν : Fin n → ℤ := fun a => (x a : Fin (n + 1) → ℤ) 0 with hν
  let ξ : (Fin (n + 1) → ℤ) → Fin n → ℤ := fun d a => d ⬝ᵥ (x a : Fin (n + 1) → ℤ)
  set G : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => perpForm τ (x a) (x b) with hG
  have hsq : ∀ d, restrictedSquare x d = invPairing G (ξ d) (ξ d) := fun d => rfl
  -- the pairings of the vectors of the class `p + 2 i`
  have hline : ∀ (i : ℕ) (z : Fin n → ℤ),
      ξ (c₀ + (2 * (i : ℤ)) • Pi.single 0 1 +
          (2 : ℤ) • ∑ a, z a • (x a : Fin (n + 1) → ℤ)) =
        ξ c₀ + (2 * (i : ℤ)) • ν + (2 : ℤ) • (G *ᵥ z) := fun i z => by
    funext a
    simp only [ξ, add_dotProduct, smul_dotProduct, sum_dotProduct, single_dotProduct,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, hG,
      of_apply, perpForm_apply, ν, one_mul]
    congr 2
    exact sum_congr rfl fun b _ => by rw [dotProduct_comm]; ring
  refine ⟨ξ c₀, ⟨fun j => ?_, fun i hi => ?_⟩⟩
  · simp only [ξ, hG, of_apply, perpForm_apply, dotProduct, ← sum_add_distrib]
    refine sum_induction _ Even (fun _ _ => Even.add) Even.zero fun l _ => ?_
    rw [← add_mul]
    rcases Int.even_or_odd ((x j : Fin (n + 1) → ℤ) l) with hy | hy
    · exact hy.mul_left _
    · exact ((hc₀ l).add_odd hy).mul_right _
  · have hset : {r : ℚ | ∃ d : Fin (n + 1) → ℤ, (∀ j, Odd (d j)) ∧
        d ⬝ᵥ τ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧ r = ((n : ℚ) - restrictedSquare x d) / 4} =
        shiftSet G (ξ c₀ + (2 * (i : ℤ)) • ν) := by
      ext r
      constructor
      · rintro ⟨d, hd, hdmod, rfl⟩
        obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.1 hdmod
        have hy : ∀ j, ∃ y : ℤ, d j - c₀ j = y + y := fun j => (hd j).sub_odd (hc₀ j)
        choose y hy using hy
        have hyd : d = c₀ + (2 : ℤ) • y := funext fun j => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hy j]
        have hyτ : y ⬝ᵥ τ = i + p * (1 - l) := by
          rw [hyd, add_dotProduct, smul_dotProduct, hc₀τ, smul_eq_mul] at hl
          linarith
        have hmem : y - (i : ℤ) • Pi.single 0 1 - (1 - l) • τ ∈ perp τ := by
          rw [mem_perp, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct,
            single_dotProduct, h0, hτ, hyτ, smul_eq_mul, smul_eq_mul]
          ring
        obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
          (show (⟨_, hmem⟩ : perp τ) ∈ Submodule.span ℤ (Set.range x) by
            rw [hspan]; exact Submodule.mem_top)
        have hz' : ∑ a, z a • (x a : Fin (n + 1) → ℤ) =
            y - (i : ℤ) • Pi.single 0 1 - (1 - l) • τ := by
          have := congrArg Subtype.val hz
          rw [Submodule.coe_sum] at this
          exact this
        refine ⟨z, ?_⟩
        rw [hsq, ← hline, show ξ d = ξ (c₀ + (2 * (i : ℤ)) • Pi.single 0 1 +
          (2 : ℤ) • ∑ a, z a • (x a : Fin (n + 1) → ℤ)) from funext fun a => ?_]
        have hxτ : τ ⬝ᵥ (x a : Fin (n + 1) → ℤ) = 0 := by rw [dotProduct_comm]; exact (x a).2
        simp only [ξ, hz', hyd, add_dotProduct, sub_dotProduct, smul_dotProduct, hxτ, smul_eq_mul]
        ring
      · rintro ⟨z, rfl⟩
        refine ⟨c₀ + (2 * (i : ℤ)) • Pi.single 0 1 +
          (2 : ℤ) • ∑ a, z a • (x a : Fin (n + 1) → ℤ), fun j => ?_, ?_, ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
          exact ((hc₀ j).add_even (even_two_mul _)).add_even (even_two_mul _)
        · have hxτ : ∀ a, (x a : Fin (n + 1) → ℤ) ⬝ᵥ τ = 0 := fun a => (x a).2
          simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, single_dotProduct, hxτ,
            smul_eq_mul, mul_zero, sum_const_zero, add_zero, h0, mul_one, hc₀τ]
          exact Int.modEq_iff_dvd.2 ⟨1, by ring⟩
        · rw [hsq, hline]
    exact hset ▸ h i hi

/-- The shifts in other indices for the same vectors. -/
theorem HasShifts.cast {m : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} {ν ξ₀ : Fin n → ℤ}
    (h : HasShifts G p ν ξ₀ V) (e : m = n) :
    HasShifts (G.submatrix (Fin.cast e) (Fin.cast e)) p (ν ∘ Fin.cast e) (ξ₀ ∘ Fin.cast e) V := by
  subst e
  simpa

variable {l : List ℤ}

/-- The chain matrix of a string is symmetric and positive definite. -/
theorem isSymm_and_pos_chainMatrix (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) :
    (chainMatrix l).IsSymm ∧ ∀ z, z ≠ 0 → 2 ≤ z ⬝ᵥ chainMatrix l *ᵥ z := by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun z hz => ?_⟩
  · rcases eq_or_ne i j with rfl | h
    · rfl
    · simp [chainMatrix, h, h.symm, or_comm]
  · have e : z ⬝ᵥ chainMatrix l *ᵥ z = (LinearLatticeData.ofString l).form
        (∑ a, z a • LinearLatticeData.vertex l a) (∑ a, z a • LinearLatticeData.vertex l a) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        LinearLatticeData.form_vertex hl, smul_eq_mul, dotProduct, mulVec, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e]
    refine LinearLatticeData.two_le_form_self fun h => hz (funext fun a => ?_)
    simp only [← LinearLatticeData.vertexBasis_apply] at h
    exact Fintype.linearIndependent_iff.1 (LinearLatticeData.vertexBasis l).linearIndependent z h a

/-- **Greene's obstruction from the shifts.**  If the linear lattice of `l`, with numerator `p`,
has the surgery shifts for `V`, then `p` is the norm of a changemaker with the least norms of
characteristic vectors given by `V`, and for `l' = l` or its reverse there is a parameter `(p, k)`
on the Berge list with `q k² ≡ -1`, such that the shifts hold along a covector of class `± k`. -/
theorem HasShifts.exists_changemaker {G : Matrix (Fin n) (Fin n) ℤ} {ν ξ₀ : Fin n → ℤ} {g : ℕ}
    (h : HasShifts G p ν ξ₀ V) (hn : l.length = n) (hG : ∀ a b, G a b =
      chainMatrix l (Fin.cast hn.symm a) (Fin.cast hn.symm b))
    (hl : ∀ a ∈ l, (2 : ℤ) ≤ a) (hnum : num l = (p : ℤ)) (hp : 2 ≤ p) (hV : Antitone V)
    (hg : IsLeast {i | V i = 0} g) :
    ∃ τ : Fin (n + 1) → ℤ, IsChangemaker τ ∧ τ ⬝ᵥ τ = (p : ℤ) ∧ ∑ j, τ j + 2 * g = (p : ℤ) ∧
      (∀ i : ℕ, 2 * i ≤ p → IsLeast {m | ∃ c : Fin (n + 1) → ℤ, (∀ j, Odd (c j)) ∧
          c ⬝ᵥ τ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧ ∑ j, c j ^ 2 = m}
        ((Fintype.card (Fin (n + 1)) : ℤ) + 8 * V i)) ∧
      ∃ (l' : List ℤ) (ν' ξ' : Fin l'.length → ℤ) (k : ℤ), (l' = l ∨ l' = l.reverse) ∧
        HasShifts (chainMatrix l') p ν' ξ' V ∧ IsBergeParameter p k ∧
        (p : ℤ) ∣ den l' * k ^ 2 + 1 ∧
        (k = ∑ i : Fin l'.length, num (l'.take i) * ν' i ∨
          k = -∑ i : Fin l'.length, num (l'.take i) * ν' i) := by
  subst hn
  obtain rfl : G = chainMatrix l := Matrix.ext fun a b => by rw [hG]; rfl
  obtain ⟨hsym, htwo⟩ := isSymm_and_pos_chainMatrix hl
  have hdet : (chainMatrix l).det = (p : ℤ) := by rw [det_chainMatrix, hnum]
  obtain ⟨σ, w, hσ, hgram, -, hamb⟩ :=
    h.exists_embedding hsym hdet hp fun z hz => zero_lt_two.trans_le (htwo z hz)
  have hgram' : (Matrix.of fun a b => perpForm σ (w a) (w b)) = chainMatrix l :=
    Matrix.ext hgram
  have hwdet : (Matrix.of fun a b => perpForm σ (w a) (w b)).det = σ ⬝ᵥ σ := by
    rw [hgram', hdet, hσ]
  have hone : ∀ y ∈ Submodule.span ℤ (Set.range w), perpForm σ y y ≠ 1 := by
    intro y hy
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have := htwo z hz
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hgram,
        smul_eq_mul, dotProduct, mulVec, mul_sum] at this ⊢
      rw [sum_comm]
      refine fun e => ?_
      have e' : ∑ a, ∑ b, z a * (chainMatrix l a b * z b) = 1 := by
        rw [← e]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      omega
  have hd : ∀ i : ℕ, 2 * i ≤ p → IsGreatest {r : ℚ | ∃ c : Fin (l.length + 1) → ℤ,
      (∀ j, Odd (c j)) ∧ c ⬝ᵥ σ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧
        r = ((l.length : ℚ) - restrictedSquare w c) / 4}
      (((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 - 2 * V i) := fun i hi => by
    have := hamb i (by omega)
    rwa [min_eq_left (by omega)] at this
  obtain ⟨htop, -, -, -, -, -⟩ :=
    exists_isChangemaker_of_correctionTerms hwdet hone hσ (by omega) hV hg hd
  -- sort the absolute values
  have hne : ∀ j, σ j ≠ 0 :=
    ne_zero_of_forall_ne_one fun y => hone y (htop ▸ Submodule.mem_top)
  have hnorm : ∑ i, σ i ^ 2 = (p : ℤ) := hσ ▸ sum_congr rfl fun i _ => sq (σ i)
  have hleast := fun (i : ℕ) (hi : 2 * i ≤ p) =>
    isLeast_norm_of_isGreatest_shift hwdet hσ (by omega) hi (hd i hi)
  have hshort : ∀ i : ℕ, 2 * i ≤ p → ((∃ c : Fin (l.length + 1) → ℤ,
      (∀ j, c j = 1 ∨ c j = -1) ∧ ∑ j, c j * σ j ≡ (p : ℤ) + 2 * i [ZMOD 2 * p]) ↔ g ≤ i) :=
    fun i hi => (exists_short_iff_of_isLeast (hleast i hi)).trans
      ⟨fun h => hg.2 h, fun h => Nat.le_zero.1 ((hV h).trans hg.1.le)⟩
  set π := Tuple.sort fun i => |σ i| with hπ
  set τ : Fin (l.length + 1) → ℤ := fun i => |σ (π i)| with hτdef
  have hτc : IsChangemaker τ :=
    isChangemaker_abs_sort hne fun k hk => exists_subset_sum_natAbs_eq hnorm hshort hk
  let s : Fin (l.length + 1) → ℤ := fun i => Int.sign (σ (π i))
  have hs : ∀ i, s i * s i = 1 := fun i => by
    rcases lt_or_gt_of_ne (hne (π i)) with h | h <;>
      simp [s, Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, h]
  let f : (Fin (l.length + 1) → ℤ) ≃ₗ[ℤ] (Fin (l.length + 1) → ℤ) :=
    { toFun := fun z i => s i * z (π i)
      map_add' := fun x y => funext fun i => mul_add _ _ _
      map_smul' := fun c x => funext fun i => by simp [mul_left_comm]
      invFun := fun z i => s (π.symm i) * z (π.symm i)
      left_inv := fun z => funext fun i => by simp [← mul_assoc, hs]
      right_inv := fun z => funext fun i => by simp [← mul_assoc, hs] }
  have hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y := fun x y => by
    rw [dotProduct, dotProduct, ← Equiv.sum_comp π fun i => x i * y i]
    exact sum_congr rfl fun i _ => by
      rw [show f x i * f y i = s i * s i * (x (π i) * y (π i)) by
        simp only [f, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; ring, hs, one_mul]
  have hfσ : f σ = τ := funext fun i => Int.sign_mul_self_eq_abs _
  have hodd : ∀ c, (∀ j, Odd (f c j)) ↔ ∀ j, Odd (c j) := fun c => by
    have hso : ∀ i, Odd (s i) := fun i => (Int.odd_mul.1 (by rw [hs]; exact odd_one)).1
    refine ⟨fun hc j => ?_, fun hc j => (hso j).mul (hc (π j))⟩
    have := hc (π.symm j)
    simp only [f, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
      Int.odd_mul] at this
    exact this.2
  have hττ : τ ⬝ᵥ τ = (p : ℤ) := by rw [← hfσ, hf, hσ]
  have hsum : ∑ j, τ j + 2 * g = (p : ℤ) := by
    have := sum_natAbs_add_two_mul_eq hnorm hshort
    rw [← this]
    push_cast
    rw [← Equiv.sum_comp π fun i => |σ i|]
  -- the isometry of the complements
  let w' : Fin l.length → perp τ := fun a => ⟨f (w a), by
    rw [mem_perp, ← hfσ, hf]; exact (w a).2⟩
  have hgw' : ∀ a b, perpForm τ (w' a) (w' b) = chainMatrix l a b := fun a b => by
    rw [perpForm_apply, hf, ← perpForm_apply, hgram]
  have hspan' : Submodule.span ℤ (Set.range w') = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : f.symm (y : Fin (l.length + 1) → ℤ) ∈ perp σ := by
      rw [mem_perp, ← hf, f.apply_symm_apply, hfσ]; exact y.2
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
      (show (⟨_, hy⟩ : perp σ) ∈ Submodule.span ℤ (Set.range w) by
        rw [htop]; exact Submodule.mem_top)
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨z, Subtype.ext ?_⟩
    have hval : ((∑ i, z i • w i : perp σ) : Fin (l.length + 1) → ℤ) = f.symm y :=
      congrArg Subtype.val hz
    rw [Submodule.coe_sum, ← f.apply_symm_apply (y : Fin (l.length + 1) → ℤ), ← hval,
      Submodule.coe_sum, map_sum]
    exact sum_congr rfl fun a _ => by rw [SetLike.val_smul, SetLike.val_smul, map_smul]
  obtain ⟨e, he, -⟩ := LinearLatticeData.exists_isometry_of_chain hl w' hspan' hgw'
  obtain ⟨xs, hb, hk⟩ := LinearModel.hasBergeBasis ⟨_, e, he⟩ hτc fun q hq hql hgap => by
    simp only [LinearLatticeData.ofString] at hql hgap
    omega
  obtain ⟨e', he'⟩ := hb.exists_isometry hτc
  have hxs := LinearLatticeData.eq_or_eq_reverse_of_isometry hl hb.two_le (e.symm.trans e')
    fun x y => by
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he', ← he, e.apply_symm_apply,
        e.apply_symm_apply]
  have hlen : (norms xs).length = l.length := by
    rcases hxs with e | e <;> simp [e]
  have hnx : num (norms xs) = (p : ℤ) := by rw [hb.num_norms hτc, hττ]
  let x : Fin l.length → perp τ := fun a => hb.vec (Fin.cast hlen.symm a)
  have hxspan : Submodule.span ℤ (Set.range x) = ⊤ := by
    rw [← hb.span_vec hτc]
    congr 1
    exact (finCongr hlen.symm).surjective.range_comp hb.vec
  have hxdet : (Matrix.of fun a b => perpForm τ (x a) (x b)).det = τ ⬝ᵥ τ := by
    rw [hττ, ← hnx, ← det_chainMatrix, ← det_submatrix_equiv_self (finCongr hlen.symm)
      (chainMatrix (norms xs))]
    congr 1
    ext a b
    simp [x, hb.perpForm_vec]
  have hambτ : HasAmbientShifts x p V :=
    hasAmbientShifts_of_gram hamb hwdet (by rw [hσ]; omega) f hf hodd hfσ hxdet
  obtain ⟨ξ', hξ'⟩ := hasShifts_of_changemaker hambτ hτc.zero_eq hττ hxspan
  refine ⟨τ, hτc, hττ, hsum, fun i hi => ?_, norms xs,
    fun a => (hb.vec a : Fin (l.length + 1) → ℤ) 0, ξ' ∘ Fin.cast hlen, ?_⟩
  · have := hambτ i (by omega)
    rw [min_eq_left (by omega)] at this
    exact isLeast_norm_of_isGreatest_shift hxdet hττ (by omega) hi this
  have hshift : HasShifts (chainMatrix (norms xs)) p
      (fun a => (hb.vec a : Fin (l.length + 1) → ℤ) 0) (ξ' ∘ Fin.cast hlen) V := by
    have h' := hξ'.cast hlen
    rwa [show (Matrix.of fun a b => perpForm τ (x a) (x b)).submatrix (Fin.cast hlen)
      (Fin.cast hlen) = chainMatrix (norms xs) from
        Matrix.ext fun a b => by simp [x, hb.perpForm_vec]] at h'
  have hdvd := hb.dvd_den_mul_weightSum_sq_add_one hτc
  have hweight : weightSum [] (decoration xs) =
      ∑ i : Fin (norms xs).length, num ((norms xs).take i) *
        (hb.vec i : Fin (l.length + 1) → ℤ) 0 := by
    rw [weightSum_eq_sum, ← Equiv.sum_comp (finCongr (show (norms xs).length =
      (decoration xs).length by simp [norms, decoration]))]
    refine sum_congr rfl fun i _ => ?_
    simp only [List.nil_append, Fin.getElem_fin, decoration, List.getElem_map, dotProduct_unit _ (Nat.zero_le _),
      List.map_map, norms]
    rfl
  rcases hk with hk | hk
  · exact ⟨_, hxs, hshift, by rwa [hnx] at hk, by rwa [hnx] at hdvd, Or.inl hweight⟩
  · refine ⟨_, hxs, hshift, by rwa [hnx] at hk, ?_, Or.inr (congrArg Neg.neg hweight)⟩
    rwa [hnx, ← neg_sq] at hdvd

/-- **Greene's obstruction from the least squares.**  If along an affine labelling of the classes
of the string `l` the least squares are those of a surgery with coefficients `V`, then `p` is the
norm of a changemaker whose sum is `p - 2 g`, and some `(p, k)` on the Berge list has `q k² ≡ -1`
for the string or its reverse, `k` being the class of the shifts. -/
theorem exists_changemaker_of_leastSquare (hl : ∀ b ∈ l, (2 : ℤ) ≤ b) (hnum : num l = (p : ℤ))
    (hp : 2 ≤ p) {N₀ a : ℤ} (hN : Even (N₀ + num l + den l + 1)) {g : ℕ} (hV : Antitone V)
    (hg : IsLeast {i | V i = 0} g) (h : ∀ i : ℕ, i ≤ p → leastSquare l (N₀ + 2 * a * i) =
      l.length + 1 - (2 * (i : ℚ) - p) ^ 2 / p + 8 * V (min i (p - i))) :
    ∃ τ : Fin (l.length + 1) → ℤ, IsChangemaker τ ∧ τ ⬝ᵥ τ = (p : ℤ) ∧
      ∑ j, τ j + 2 * g = (p : ℤ) ∧
      (∀ i : ℕ, 2 * i ≤ p → IsLeast {m | ∃ c : Fin (l.length + 1) → ℤ, (∀ j, Odd (c j)) ∧
          c ⬝ᵥ τ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧ ∑ j, c j ^ 2 = m}
        ((Fintype.card (Fin (l.length + 1)) : ℤ) + 8 * V i)) ∧
      ∃ (l' : List ℤ) (ν' ξ' : Fin l'.length → ℤ) (k : ℤ), (l' = l ∨ l' = l.reverse) ∧
        HasShifts (chainMatrix l') p ν' ξ' V ∧ IsBergeParameter p k ∧
        (p : ℤ) ∣ den l' * k ^ 2 + 1 ∧
        (k = ∑ i : Fin l'.length, num (l'.take i) * ν' i ∨
          k = -∑ i : Fin l'.length, num (l'.take i) * ν' i) :=
  have ⟨_, _, hs, _⟩ := exists_hasShifts_of_leastSquare hl hnum hp hN h
  hs.exists_changemaker rfl (fun _ _ => rfl) hl hnum hp hV hg

end FarFloer.LensSpace
