/-
The Kirby colour of `sl₂` on a tree of rings, as a sum of powers of the variable.
-/
import Canon.Lemmas.QuantumInvariant.Sl2KinkValue
import Canon.Lemmas.Disproofs.LogarithmicGrowth.TreeValue

/-!
# The Kirby colour on the tree of rings

The invariant of the tree of rings `treeWord`, with the Kirby colour of `sl₂` on every component, is
computed as a sum of powers of the variable, and evaluated at a complex number.

## Main results

* `Disproofs.kirbyValue_treeWord`: the value of the tree of rings at `ζ`.
-/

namespace Disproofs

open QuantumGroup QuantumInvariant IsLinkValue CartanDatum

section Sums

variable {A : Type*} [CommRing A] (s : Aˣ) (m : ℕ)

/-- The sum of `s ^ (2 n ν)` over the weights `ν = -k, -k + 2, …, k` of the module `V_k`. -/
def weightSum (n : ℤ) (k : ℕ) : A :=
  ∑ i ∈ Finset.range (k + 1), ((s ^ (2 * n * (2 * (i : ℤ) - k)) : Aˣ) : A)

/-- The scalar of a ring with the colours `ψ j`, `j < m`, around a strand with the colour `k`. -/
def ringSum (ψ : ℕ → A) (k : ℕ) : A :=
  ∑ j ∈ Finset.range m, ψ j * weightSum s (k + 1) j

/-- The scalar of a leaf with the framing `f` and the Kirby colour around a strand with the colour
`k`. -/
def leafSum (f : ℤ) (k : ℕ) : A :=
  ringSum s m (fun j => weightSum s 1 j * ((s ^ (f * ((j : ℤ) * (j + 2))) : Aˣ) : A)) k

/-- The value of the tree of rings with the Kirby colour on every component. -/
def treeSum : A :=
  ∑ k ∈ Finset.range m, weightSum s 1 k * ((s ^ (2 * ((k : ℤ) * (k + 2))) : Aˣ) : A) *
    ringSum s m (fun j => weightSum s 1 j * leafSum s m (-2) j *
      ringSum s m (fun i => weightSum s 1 i * leafSum s m (-2) i * leafSum s m 2 i) j) k *
        weightSum s 1 k

theorem ringSum_congr {ψ ψ' : ℕ → A} (h : ∀ j < m, ψ j = ψ' j) (k : ℕ) :
    ringSum s m ψ k = ringSum s m ψ' k :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

variable {B : Type*} [CommRing B] (f : A →+* B)

theorem map_weightSum (n : ℤ) (k : ℕ) :
    f (weightSum s n k) = weightSum (Units.map (f : A →* B) s) n k := by
  simp only [weightSum, map_sum, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]

theorem map_ringSum (ψ : ℕ → A) (k : ℕ) :
    f (ringSum s m ψ k) = ringSum (Units.map (f : A →* B) s) m (fun j => f (ψ j)) k := by
  simp only [ringSum, map_sum, map_mul, map_weightSum]

theorem map_leafSum (n : ℤ) (k : ℕ) :
    f (leafSum s m n k) = leafSum (Units.map (f : A →* B) s) m n k := by
  simp only [leafSum, map_ringSum, map_mul, map_weightSum, ← map_zpow, Units.coe_map,
    MonoidHom.coe_coe]

/-- A homomorphism of rings carries the value of the tree of rings to the value at the image of the
variable. -/
theorem map_treeSum : f (treeSum s m) = treeSum (Units.map (f : A →* B) s) m := by
  simp only [treeSum, map_sum, map_mul, map_ringSum, map_leafSum, map_weightSum, ← map_zpow,
    Units.coe_map, MonoidHom.coe_coe]

end Sums

section Weyl

variable {K : Type*} [Field K] (s : Kˣ) (hs4 : (s : K) ^ 4 ≠ 1) (m : ℕ)

/-- A sum over the basis of the sum of the modules `V_0, …, V_(m - 1)`, of a function of the colour
times a power of `s` that depends on the weight. -/
theorem sum_weylSum (ψ : ℕ → K) (n : ℤ) :
    ∑ u : Σ j : Fin m, Fin ((j : ℕ) + 1),
        ψ u.1 * ((s ^ (-2 * n * weylSumWeight m u) : Kˣ) : K) =
      ∑ j ∈ Finset.range m, ψ j * weightSum s n j := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range fun j => ψ j * weightSum s n j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weightSum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range fun i =>
    ψ j * ((s ^ (2 * n * (2 * (i : ℤ) - (j : ℕ))) : Kˣ) : K)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 3
  unfold weylSumWeight
  ring

/-- **The state sum of the tree of rings** in the sum of the modules `V_0, …, V_(m - 1)`, when the
colour of each component is `∑ [k + 1] V_k`, the sum over `k < m`. -/
theorem braidValue_weylSum_treeWord (hs : ¬ IsOfFinOrder s) (Ω : (Fin 1 → ℤ) → K)
    (hΩ : ∀ k < m, Ω (fun _ => (k : ℤ)) = weightSum s 1 k) :
    braidValue (typeA 1) s (weylSum s hs4 m) (weylSumColour m)
      (braiding (typeA 1) s (weylSum s hs4 m) (weylSum s hs4 m) [0]) treeWord
        (fun _ => Ω) = treeSum s m := by
  have hlong := isLongestWord_typeA_one
  have hC := hlong.isFiniteType
  have hq := pow_index_pow_ne_one (typeA 1) s hC hs
  have hρ := isHighestWeightSum_weylSum s hs4 m hs
  obtain ⟨hexch, hdet⟩ := braiding_exchange_and_isUnit (typeA 1) s (weylSum s hs4 m) hq hρ [0] hlong
  have hbr := isBraiding_braiding (typeA 1) s hq (weylSum s hs4 m) (weylSumColour m) hρ [0] hlong
  have hK : weylSum s hs4 m (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      (-(typeA 1).twoRho)) = Matrix.diagonal fun a =>
        ((s ^ (-2 * weylSumWeight m a) : Kˣ) : K) := by
    rw [weylSum_K]
    congr 1
    funext a
    rw [Finsupp.neg_apply, twoRho_typeA_one]
    congr 2
    ring
  set c := braiding (typeA 1) s (weylSum s hs4 m) (weylSum s hs4 m) [0] with hc
  set γ : (Σ j : Fin m, Fin ((j : ℕ) + 1)) → K := fun a =>
    ((s ^ (-2 * weylSumWeight m a) : Kˣ) : K) with hγ
  have hcc : crossings c [true, true] = c * c := by simp [crossings]
  have hinter : ∀ p q, c p q ≠ 0 → γ p.1 * γ p.2 = γ q.1 * γ q.2 := by
    intro p q hpq
    have h1 := congrFun (congrFun (hbr.2.2.1 (-(typeA 1).twoRho)) p) q
    rw [tensorK, hK, Matrix.diagonal_kronecker_diagonal, Matrix.mul_diagonal,
      Matrix.diagonal_mul, mul_comm] at h1
    exact (mul_right_cancel₀ hpq h1).symm
  have hT : ∀ b x y, ∑ z, γ z * crossings c [b] (x, z) (y, z) =
      ((s ^ ((if b then 1 else -1) * (weylSumColour m x 0 * (weylSumColour m x 0 + 2))) : Kˣ) : K) *
        (1 : Matrix _ _ K) x y := by
    intro b x y
    have h1 := partialTrace_braiding_of_isHighestWeightSum (typeA 1) s (weylSum s hs4 m) hq hρ [0]
      hlong x y
    have h2 : IsKnotValue.scaledCasimir (typeA 1) (weylSumColour m x) =
        weylSumColour m x 0 * (weylSumColour m x 0 + 2) := scaledCasimir_typeA_one _
    have h3 : ∀ M : Matrix ((Σ j : Fin m, Fin ((j : ℕ) + 1)) × Σ j : Fin m, Fin ((j : ℕ) + 1))
        ((Σ j : Fin m, Fin ((j : ℕ) + 1)) × Σ j : Fin m, Fin ((j : ℕ) + 1)) K,
        ∑ u, ∑ v, (Matrix.diagonal γ) v u * M (x, u) (y, v) = ∑ z, γ z * M (x, z) (y, z) := by
      intro M
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u]
      · rw [Matrix.diagonal_apply_eq]
      · intro v _ hv
        rw [Matrix.diagonal_apply_ne _ hv, zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hK, h3, h3, h2] at h1
    cases b
    · simpa [crossings] using h1.2
    · simpa [crossings] using h1.1
  -- the scalars of a ring and of a kink
  obtain ⟨R, hR⟩ : ∃ R : ((Fin 1 → ℤ) → K) → (Fin 1 → ℤ) → K, ∀ ψ μ, R ψ μ =
      ∑ u, ψ (weylSumColour m u) * ((s ^ (-2 * (μ 0 + 1) * weylSumWeight m u) : Kˣ) : K) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨T, hT'⟩ : ∃ T : Bool → (Fin 1 → ℤ) → K, ∀ b μ, T b μ =
      ((s ^ ((if b then 1 else -1) * (μ 0 * (μ 0 + 2))) : Kˣ) : K) := ⟨_, fun _ _ => rfl⟩
  have hring : ∀ (ψ : (Fin 1 → ℤ) → K) (k : ℕ),
      R ψ (fun _ => (k : ℤ)) = ringSum s m (fun j => ψ fun _ => (j : ℤ)) k := fun ψ k =>
    (hR _ _).trans (sum_weylSum s m (fun j => ψ fun _ => (j : ℤ)) (k + 1))
  have hkink : ∀ (b : Bool) (j : ℕ), j < m → (Ω * T b * T b) (fun _ => (j : ℤ)) =
      weightSum s 1 j * ((s ^ ((if b then 2 else -2) * ((j : ℤ) * (j + 2))) : Kˣ) : K) := by
    intro b j hj
    rw [Pi.mul_apply, Pi.mul_apply, hT', hΩ j hj, mul_assoc, ← Units.val_mul, ← zpow_add]
    congr 3
    split_ifs <;> ring
  have hleaf : ∀ (b : Bool) (k : ℕ), R (Ω * T b * T b) (fun _ => (k : ℤ)) =
      leafSum s m (if b then 2 else -2) k := fun b k =>
    (hring _ k).trans (ringSum_congr s m (hkink b) k)
  rw [braidValue_treeWord (typeA 1) s (weylSum s hs4 m) hK hexch Ω,
    colourSum_treeWord hdet hexch hinter R T
      (fun ψ x y => by rw [hcc, hR]; exact partialTrace_braiding_sq s hs4 m hs ψ x y)
      (fun b x y => by rw [hT']; exact hT b x y) Ω]
  refine (sum_weylSum s m (fun k => (Ω * T true * T true * R _) fun _ => (k : ℤ)) 1).trans ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Pi.mul_apply, hkink true k (Finset.mem_range.1 hk), hring, if_pos rfl]
  congr 2
  refine ringSum_congr s m (fun j hj => ?_) k
  rw [Pi.mul_apply, Pi.mul_apply, hleaf, hΩ j hj, hring, if_neg Bool.false_ne_true]
  congr 1
  refine ringSum_congr s m (fun i hi => ?_) j
  rw [Pi.mul_apply, Pi.mul_apply, hleaf, hleaf, hΩ i hi, if_neg Bool.false_ne_true, if_pos rfl]

end Weyl

open WRT.Lie WRT.Lie.IsStrongKirbyLevel in
/-- **The Kirby colour of `sl₂` on the tree of rings.**  In every colour module at `ζ ≠ 0` the
invariant at `ζ` of the tree of rings with the Kirby colour on every component is `treeSum`, with
the colours `k = 0, …, 4 r - 1` of the box, `r` the order of `ζ ^ 4`. -/
theorem kirbyValue_treeWord {ζ : ℂ} {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} {w₀ : List (Fin 1)} (hζ : ζ ≠ 0)
    (h : IsColourModule (typeA 1) ζ ρ col w₀) :
    kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ w₀) treeWord =
      treeSum (Units.mk0 ζ hζ) (4 * orderOf (ζ ^ 4)) := by
  have hs : ¬ IsOfFinOrder (ratParam : (RatFunc ℂ)ˣ) := not_isOfFinOrder_ratFuncX
  have hs4 : ((ratParam : (RatFunc ℂ)ˣ) : RatFunc ℂ) ^ 4 ≠ 1 := fun h4 =>
    hs (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Units.ext (by simpa using h4)⟩)
  set m := 4 * orderOf (ζ ^ 4) with hm
  have hbox : ∀ k < m, (fun _ => (k : ℤ) : Fin 1 → ℤ) ∈ box (typeA 1) ζ := fun k hk =>
    (mem_box_typeA_one_iff ζ _).2 ⟨Int.natCast_nonneg k, by exact_mod_cast hk⟩
  have hq := pow_index_pow_ne_one (typeA 1) ratParam isLongestWord_typeA_one.isFiniteType hs
  have hrange : ∀ μ, kirbyColor (typeA 1) ζ ρ col μ ≠ 0 →
      μ ∈ Set.range col ∧ μ ∈ Set.range (weylSumColour m) := by
    intro μ hμ
    have hμb : μ ∈ box (typeA 1) ζ := by
      by_contra hb
      exact hμ (by rw [kirbyColor, if_neg hb])
    obtain ⟨h0, h1⟩ := (mem_box_typeA_one_iff ζ μ).1 hμb
    refine ⟨h.2.2 hμb, ⟨⟨(μ 0).toNat, by omega⟩, 0⟩, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    exact Int.toNat_of_nonneg h0
  have hΩ : ∀ k < m, kirbyColor (typeA 1) ζ ρ col (fun _ => (k : ℤ)) =
      weightSum ratParam 1 k := by
    intro k hk
    rw [kirbyColor, if_pos (hbox k hk), quantumDim_typeA_one ratParam hs h.1 k (h.2.2 (hbox k hk)),
      weightSum]
    simp only [mul_one]
  unfold kirbyValue WRT.Lie.IsStrongKirbyColor.value
  rw [braidValue_eq_of_isHighestWeightSum (typeA 1) ratParam ρ (weylSum ratParam hs4 m) hq h.1
      (isHighestWeightSum_weylSum ratParam hs4 m hs) h.2.1 isLongestWord_typeA_one treeWord
      (fun _ => kirbyColor (typeA 1) ζ ρ col) (fun _ => hrange),
    braidValue_weylSum_treeWord ratParam hs4 m hs _ hΩ]
  -- the evaluation at `ζ`
  have hX : ∀ n : ℤ, (RatFunc.X : RatFunc ℂ) ^ n ∈ laurentRing ℂ := zpow_mem_laurentRing
  let u : (↥(laurentRing ℂ))ˣ :=
    { val := ⟨RatFunc.X ^ (1 : ℤ), hX 1⟩
      inv := ⟨RatFunc.X ^ (-1 : ℤ), hX (-1)⟩
      val_inv := Subtype.ext (by
        rw [Subring.coe_mul, ← zpow_add₀ RatFunc.X_ne_zero]
        simp)
      inv_val := Subtype.ext (by
        rw [Subring.coe_mul, ← zpow_add₀ RatFunc.X_ne_zero]
        simp) }
  have h1 : Units.map ((laurentRing ℂ).subtype : ↥(laurentRing ℂ) →* RatFunc ℂ) u = ratParam :=
    Units.ext (zpow_one _)
  have h2 : Units.map (laurentEval ζ hζ : ↥(laurentRing ℂ) →* ℂ) u = Units.mk0 ζ hζ := by
    refine Units.ext ?_
    change laurentEval ζ hζ ⟨RatFunc.X ^ (1 : ℤ), hX 1⟩ = ζ
    rw [laurentEval_apply]
    change RatFunc.eval _ _ (RatFunc.X ^ (1 : ℤ)) = ζ
    rw [zpow_one, RatFunc.eval_X]
  rw [← h1, ← map_treeSum, Subring.coe_subtype, ← laurentEval_apply ζ hζ, map_treeSum, h2]

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
