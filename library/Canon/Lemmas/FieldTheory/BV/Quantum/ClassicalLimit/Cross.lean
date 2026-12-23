/-
Cross terms as coderivations and their derivatives in the direction of a field.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.KernelField
import Canon.Lemmas.FieldTheory.BV.Quantum.SecondOrder.Product
import Canon.Lemmas.FieldTheory.BV.Insertion.Compose

/-!
# Cross terms as coderivations

For a symmetric kernel `K` of degree `e` and an observable `B` of degree `b` the cross terms with
`B` are the coderivation of the field that `K` makes of `B`.  For a kernel of degree zero the
derivative of the cross terms of two observables of degree zero in the direction of a field is
then the sum of the coderivations of the two fields applied to the derivatives: no derivative of
the kernel enters.

## Main results

* `BVTheory.observableCross_eq_coderivation`: cross terms as a coderivation.
* `BVTheory.fieldDerivative_observableCross`: the derivative of cross terms.
-/

open scoped Manifold ContDiff Topology Nat
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ} {K : Kernel E 2}

/-- A permutation of the two places of a kernel in front. -/
theorem reindex_blockPerm_one_insertKernel (K : Kernel E 2) (σ : Equiv.Perm (Fin 2))
    (w : Kernel E m) :
    reindex (blockPerm σ (1 : Equiv.Perm (Fin m))) (insertKernel K w) =
      insertKernel (reindex σ K) w := by
  funext z α
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := z), ← Fin.append_castAdd_natAdd (f := α)]
  simp only [reindex, insertKernel, koszulSign_blockPerm, koszulSign_one, mul_one,
    append_comp_blockPerm, Equiv.Perm.coe_one, Function.comp_id]
  rw [show ∀ (f : Fin 2 → M) (g : Fin m → M), Fin.append f g ∘ Fin.castAdd m = f from
      fun f g => funext fun i => Fin.append_left f g i,
    show ∀ (f : Fin 2 → M) (g : Fin m → M), Fin.append f g ∘ Fin.natAdd 2 = g from
      fun f g => funext fun i => Fin.append_right f g i,
    show ∀ (f : Fin 2 → Fin E.size) (g : Fin m → Fin E.size),
      Fin.append f g ∘ Fin.castAdd m = f from fun f g => funext fun i => Fin.append_left f g i,
    show ∀ (f : Fin 2 → Fin E.size) (g : Fin m → Fin E.size),
      Fin.append f g ∘ Fin.natAdd 2 = g from fun f g => funext fun i => Fin.append_right f g i]
  simp only [Function.comp_def]
  ring

/-- The places of one point and three blocks. -/
theorem one_add_add_one_add_eq (k l : ℕ) : 1 + (l + (1 + k)) = 1 + l + (1 + k) := by omega

/-- The permutation that puts the pair in front at the first places of the two blocks. -/
def splitPairPerm (l k : ℕ) : Equiv.Perm (Fin (1 + l + (1 + k))) :=
  (finCongr (one_add_add_one_add_eq k l)).permCongr
    (blockPerm (1 : Equiv.Perm (Fin 1)) (frontFlip l k))

/-- Where that permutation sends the pair. -/
theorem splitPairPerm_frontPlace (l k : ℕ) :
    splitPairPerm l k (frontPlace (two_add_add_eq l k) 0) =
        Fin.castAdd (1 + k) (Fin.castAdd l 0) ∧
      splitPairPerm l k (frontPlace (two_add_add_eq l k) 1) =
        Fin.natAdd (1 + l) (Fin.castAdd k 0) := by
  constructor
  · have e : (finCongr (one_add_add_one_add_eq k l)).symm (frontPlace (two_add_add_eq l k) 0) =
        Fin.castAdd (l + (1 + k)) (0 : Fin 1) := Fin.ext rfl
    rw [splitPairPerm, Equiv.permCongr_apply, e, blockPerm_castAdd]
    exact Fin.ext rfl
  · have e : (finCongr (one_add_add_one_add_eq k l)).symm (frontPlace (two_add_add_eq l k) 1) =
        Fin.natAdd 1 (Fin.cast (one_add_add_eq l k) (Fin.castAdd (l + k) (0 : Fin 1))) :=
      Fin.ext rfl
    rw [splitPairPerm, Equiv.permCongr_apply, e, blockPerm_natAdd, frontFlip_apply_zero]
    exact Fin.ext (show 1 + (l + 0) = 1 + l + 0 by omega)

/-- The array with the pair at the first places of the two blocks. -/
theorem reindex_splitPairPerm_apply (K : Kernel E 2) (v : Kernel E (l + k)) (z x : Fin 1 → M)
    (r : Fin l → M) (q : Fin k → M) (c' c : Fin 1 → Fin E.size) (ρ : Fin l → Fin E.size)
    (ν : Fin k → Fin E.size) :
    reindex (splitPairPerm l k) (castKernel (two_add_add_eq l k) (insertKernel K v))
        (Fin.append (Fin.append z r) (Fin.append x q))
        (Fin.append (Fin.append c' ρ) (Fin.append c ν)) =
      (-1 : ℝ) ^ (E.wordDegree ρ * E.wordDegree c) *
        (K ![z 0, x 0] ![c' 0, c 0] * v (Fin.append r q) (Fin.append ρ ν)) := by
  have h : 2 + (l + k) = 1 + (1 + (l + k)) := by omega
  have h' : 1 + (1 + (l + k)) = 1 + (l + (1 + k)) := by omega
  let V : Kernel E (1 + (l + k)) := fun p μ =>
    castKernel h (insertKernel K v) (Fin.append z p) (Fin.append c' μ)
  have e0 : castKernel (two_add_add_eq l k) (insertKernel K v) =
      castKernel (one_add_add_one_add_eq k l)
        (castKernel h' (castKernel h (insertKernel K v))) := rfl
  rw [splitPairPerm, e0, reindex_castKernel]
  have hflip := reindex_frontFlip_apply V r x q ρ c ν
  calc castKernel (one_add_add_one_add_eq k l) (reindex (blockPerm 1 (frontFlip l k))
        (castKernel h' (castKernel h (insertKernel K v))))
        (Fin.append (Fin.append z r) (Fin.append x q))
        (Fin.append (Fin.append c' ρ) (Fin.append c ν))
      = reindex (blockPerm 1 (frontFlip l k)) (castKernel h' (castKernel h (insertKernel K v)))
          (Fin.append z (Fin.append r (Fin.append x q)))
          (Fin.append c' (Fin.append ρ (Fin.append c ν))) := by
        simp only [castKernel, Fin.append_assoc]
        rfl
    _ = reindex (frontFlip l k) (castKernel (one_add_add_eq l k) V)
          (Fin.append r (Fin.append x q)) (Fin.append ρ (Fin.append c ν)) := by
        simp only [reindex, castKernel, V, append_comp_blockPerm, koszulSign_blockPerm,
          koszulSign_one, one_mul, Equiv.Perm.coe_one, Function.comp_id]
        have hM : ∀ p : Fin (l + (1 + k)) → M, Fin.append z p ∘ Fin.cast h' =
            Fin.append z (p ∘ Fin.cast (one_add_add_eq l k)) := fun p =>
          funext fun i => Fin.addCases (fun j => by
            rw [Function.comp_apply, show Fin.cast h' (Fin.castAdd (1 + (l + k)) j) =
              Fin.castAdd (l + (1 + k)) j from Fin.ext rfl, Fin.append_left, Fin.append_left])
            (fun j => by
              rw [Function.comp_apply, show Fin.cast h' (Fin.natAdd 1 j) =
                Fin.natAdd 1 (Fin.cast (one_add_add_eq l k) j) from Fin.ext rfl, Fin.append_right,
                Fin.append_right, Function.comp_apply]) i
        have hE : ∀ p : Fin (l + (1 + k)) → Fin E.size, Fin.append c' p ∘ Fin.cast h' =
            Fin.append c' (p ∘ Fin.cast (one_add_add_eq l k)) := fun p =>
          funext fun i => Fin.addCases (fun j => by
            rw [Function.comp_apply, show Fin.cast h' (Fin.castAdd (1 + (l + k)) j) =
              Fin.castAdd (l + (1 + k)) j from Fin.ext rfl, Fin.append_left, Fin.append_left])
            (fun j => by
              rw [Function.comp_apply, show Fin.cast h' (Fin.natAdd 1 j) =
                Fin.natAdd 1 (Fin.cast (one_add_add_eq l k) j) from Fin.ext rfl, Fin.append_right,
                Fin.append_right, Function.comp_apply]) i
        simp only [hM, hE]
    _ = _ := by
        rw [hflip]
        refine congrArg (_ * ·) ?_
        simp only [V, castKernel, insertKernel]
        have hl : ∀ {A : Type u} (a b : Fin 1 → A) (p : Fin (l + k) → A),
            (Fin.append a (Fin.append b p) ∘ Fin.cast h) ∘ Fin.castAdd (l + k) = ![a 0, b 0] ∧
              (Fin.append a (Fin.append b p) ∘ Fin.cast h) ∘ Fin.natAdd 2 = p := fun a b p => by
          constructor
          · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
            · rw [Function.comp_apply, Function.comp_apply, show Fin.cast h (Fin.castAdd (l + k)
                (0 : Fin 2)) = Fin.castAdd (1 + (l + k)) (0 : Fin 1) from Fin.ext rfl,
                Fin.append_left]
              rfl
            · rw [Function.comp_apply, Function.comp_apply, show Fin.cast h (Fin.castAdd (l + k)
                (1 : Fin 2)) = Fin.natAdd 1 (Fin.castAdd (l + k) (0 : Fin 1)) from Fin.ext rfl,
                Fin.append_right, Fin.append_left]
              rfl
          · funext i
            rw [Function.comp_apply, Function.comp_apply, show Fin.cast h (Fin.natAdd 2 i) =
              Fin.natAdd 1 (Fin.natAdd 1 i) from Fin.ext (show 2 + (i : ℕ) = 1 + (1 + i) by omega),
              Fin.append_right, Fin.append_right]
        have hl' : ∀ (a b : Fin 1 → Fin E.size) (p : Fin (l + k) → Fin E.size),
            (Fin.append a (Fin.append b p) ∘ Fin.cast h) ∘ Fin.castAdd (l + k) = ![a 0, b 0] ∧
              (Fin.append a (Fin.append b p) ∘ Fin.cast h) ∘ Fin.natAdd 2 = p := fun a b p => by
          constructor
          · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
            · rw [Function.comp_apply, Function.comp_apply, show Fin.cast h (Fin.castAdd (l + k)
                (0 : Fin 2)) = Fin.castAdd (1 + (l + k)) (0 : Fin 1) from Fin.ext rfl,
                Fin.append_left]
              rfl
            · rw [Function.comp_apply, Function.comp_apply, show Fin.cast h (Fin.castAdd (l + k)
                (1 : Fin 2)) = Fin.natAdd 1 (Fin.castAdd (l + k) (0 : Fin 1)) from Fin.ext rfl,
                Fin.append_right, Fin.append_left]
              rfl
          · funext i
            rw [Function.comp_apply, Function.comp_apply, show Fin.cast h (Fin.natAdd 2 i) =
              Fin.natAdd 1 (Fin.natAdd 1 i) from Fin.ext (show 2 + (i : ℕ) = 1 + (1 + i) by omega),
              Fin.append_right, Fin.append_right]
        rw [(hl _ _ _).1, (hl _ _ _).2, (hl' _ _ _).1, (hl' _ _ _).2]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {U V : Set M} {d b e f : ℤ}

section

variable (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0)
  (hKp : E.projectKernel K = K) (hKs : ∀ π : Equiv.Perm (Fin 2), reindex π K = K)
  {O B : Jet E} (hO : IsClassicalObservable U d O) (hB : IsClassicalObservable V b B)
include hK hKe hKp hKs hO hB

omit hKe hKp hKs hO in
/-- The tensor product on the array with the pair at the first places of the blocks is the first
functional on the field of the kernel and the second. -/
theorem tensor_splitPairPerm (v : Kernel E (l + k)) (hv : IsSmoothKernel v) :
    tensor (O (1 + l)) (B (1 + k))
        (reindex (splitPairPerm l k) (castKernel (two_add_add_eq l k) (insertKernel K v))) =
      O (1 + l) (applyFirst (kernelField K b B k)
        (reindex (flipPerm l k) (castKernel (Nat.add_comm l k) v))) := by
  have hd := hB.isDistribution (1 + k)
  have hc := (hB.hasCompactSupportIn (1 + k)).isCompact_distSupport
  set S := reindex (splitPairPerm l k) (castKernel (two_add_add_eq l k) (insertKernel K v))
  set X := reindex (flipPerm l k) (castKernel (Nat.add_comm l k) v)
  have hS : IsSmoothKernel S := ((hK.insertKernel hv).castKernel _).reindex _
  have hX : IsSmoothKernel X := (hv.castKernel _).reindex _
  rw [tensor_apply]
  refine congrArg (O (1 + l)) (funext fun y => funext fun γ => ?_)
  obtain ⟨z, r, rfl⟩ : ∃ z r, y = Fin.append z r :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := y)).symm⟩
  obtain ⟨c', ρ, rfl⟩ : ∃ c' ρ, γ = Fin.append c' ρ :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := γ)).symm⟩
  rw [applyFirst_eq, Fin.append_left, Fin.append_left,
    show Fin.append z r ∘ Fin.natAdd 1 = r from funext fun i => Fin.append_right z r i,
    show Fin.append c' ρ ∘ Fin.natAdd 1 = ρ from funext fun i => Fin.append_right c' ρ i]
  simp only [kernelField]
  have hins := isSmoothKernel_insertField (contMDiff_kernelRow hK (z 0) (c' 0))
    (hX.firstSlice r ρ)
  rw [← hd.map_smul _ _ ((isAdmissible_iff hc).2 hins)]
  refine (hB.isOfDegree (1 + k)).apply_congr hd hc (hS.tensorSlice _ _) (hins.const_smul _)
    fun w α hα => ?_
  obtain ⟨x, q, rfl⟩ : ∃ x q, w = Fin.append x q :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := w)).symm⟩
  obtain ⟨c, ν, rfl⟩ : ∃ c ν, α = Fin.append c ν :=
    ⟨_, _, (Fin.append_castAdd_natAdd (f := α)).symm⟩
  simp only [tensorSlice, S, X, reindex_splitPairPerm_apply, Pi.smul_apply, smul_eq_mul,
    insertField, firstSlice, kernelRow, Fin.append_left,
    show Fin.append x q ∘ Fin.natAdd 1 = q from funext fun i => Fin.append_right x q i,
    show Fin.append c ν ∘ Fin.natAdd 1 = ν from funext fun i => Fin.append_right c ν i,
    reindex_flipPerm_apply, wordDegree_append]
  rw [wordDegree_append] at hα
  have hb : (-1 : ℝ) ^ ((E.wordDegree c' + E.wordDegree ρ) * (E.wordDegree c + E.wordDegree ν)) *
      (-1 : ℝ) ^ (E.wordDegree ρ * E.wordDegree c) =
        (-1 : ℝ) ^ (b * E.degree (c' 0)) * (-1 : ℝ) ^ (E.wordDegree ν * E.wordDegree ρ) := by
    rw [neg_one_zpow_mul, neg_one_zpow_mul]
    refine neg_one_zpow_congr ?_
    rw [show E.wordDegree c' = E.degree (c' 0) by simp [FieldBundle.wordDegree],
      show E.wordDegree ν = -b - E.wordDegree c by omega]
    push_cast
    generalize (E.degree (c' 0) : ZMod 2) = p
    generalize (E.wordDegree ρ : ZMod 2) = q
    generalize (E.wordDegree c : ZMod 2) = r
    generalize (b : ZMod 2) = t
    revert p q r t
    decide
  rw [← mul_assoc, hb]
  ring

omit hKe hKp in
/-- One coefficient of the cross terms as a sum of values on the field. -/
theorem crossContract_eq_sum_applyFirst {u : Kernel E (l + k)} (hu : IsSmoothKernel u) :
    crossContract K (O (1 + l)) (B (1 + k)) u = ((k ! * l ! : ℕ) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (k + l)), O (1 + l) (applyFirst (kernelField K b B k)
        (reindex π (castKernel (Nat.add_comm l k) u))) := by
  rw [crossContract_eq_inv_mul_sum hK (hO.coeff _) (hB.coeff _) hu]
  set h := two_add_add_eq l k
  set g := pairTerm h K (tensor (O (1 + l)) (B (1 + k))) u
  have hOc := (hO.hasCompactSupportIn (1 + l)).isCompact_distSupport
  have hBc := (hB.hasCompactSupportIn (1 + k)).isCompact_distSupport
  set a₀ : Fin (1 + l + (1 + k)) := Fin.castAdd (1 + k) (Fin.castAdd l 0)
  set b₀ : Fin (1 + l + (1 + k)) := Fin.natAdd (1 + l) (Fin.castAdd k 0)
  have hblock : ∀ (i : Fin (1 + l)) (j : Fin (1 + k)),
      pairPart h g (Fin.castAdd (1 + k) i) (Fin.natAdd (1 + l) j) = pairPart h g a₀ b₀ ∧
        pairPart h g (Fin.natAdd (1 + l) j) (Fin.castAdd (1 + k) i) = pairPart h g b₀ a₀ := by
    intro i j
    set σ := blockPerm (Equiv.swap i (Fin.castAdd l 0)) (Equiv.swap j (Fin.castAdd k 0))
    have hσ : ∀ π, g (σ * π) = g π := fun π => by
      simp only [g, pairTerm, σ]
      rw [← reindex_reindex, tensor_reindex_blockPerm (hO.isDistribution _) hOc
        (hB.isDistribution _) hBc (hO.isSymmetric _) (hB.isSymmetric _) _ _
        (((hK.insertKernel hu).castKernel _).reindex π)]
    have h1 : σ (Fin.castAdd (1 + k) i) = a₀ := by
      simp only [σ, blockPerm_castAdd, Equiv.swap_apply_left, a₀]
    have h2 : σ (Fin.natAdd (1 + l) j) = b₀ := by
      simp only [σ, blockPerm_natAdd, Equiv.swap_apply_left, b₀]
    rw [← pairPart_apply h hσ, ← pairPart_apply h hσ (Fin.natAdd (1 + l) j), h1, h2]
    exact ⟨rfl, rfl⟩
  have hflip : pairPart h g b₀ a₀ = pairPart h g a₀ b₀ := by
    set s : Equiv.Perm (Fin (1 + l + (1 + k))) :=
      (finCongr h).permCongr (blockPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin (l + k))))
    have hs : ∀ a, s (frontPlace h a) = frontPlace h (Equiv.swap 0 1 a) := fun a => by
      simp only [s, Equiv.permCongr_apply, frontPlace]
      rw [show (finCongr h).symm (Fin.cast h (Fin.castAdd (l + k) a)) = Fin.castAdd (l + k) a from
        Fin.ext rfl, blockPerm_castAdd]
      rfl
    refine Finset.sum_equiv (Equiv.mulRight s) (fun π => ?_) fun π _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight,
        Equiv.Perm.mul_apply, hs, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact and_comm
    · simp only [g, pairTerm, Equiv.coe_mulRight]
      rw [← reindex_reindex, show s = (finCongr h).permCongr (blockPerm (Equiv.swap (0 : Fin 2) 1)
        (1 : Equiv.Perm (Fin (l + k)))) from rfl, reindex_castKernel,
        reindex_blockPerm_one_insertKernel, hKs]
  obtain ⟨hp0, hp1⟩ := splitPairPerm_frontPlace l k
  have hsum : pairPart h g a₀ b₀ = ∑ π : Equiv.Perm (Fin (k + l)), O (1 + l)
      (applyFirst (kernelField K b B k) (reindex π (castKernel (Nat.add_comm l k) u))) := by
    rw [show a₀ = _ from hp0.symm, show b₀ = _ from hp1.symm, ← sum_frontPerm h g (splitPairPerm l k)]
    refine Fintype.sum_equiv
      (((finCongr (Nat.add_comm l k)).permCongr).trans (Equiv.mulLeft (flipPerm l k))) _ _
      fun θ => ?_
    simp only [g, pairTerm, Equiv.trans_apply, Equiv.coe_mulLeft]
    rw [← reindex_reindex, reindex_frontPerm_insertKernel,
      tensor_splitPairPerm hK hB _ (hu.reindex θ), ← reindex_castKernel,
      reindex_reindex]
  rw [sum_pairPart h g, sum_crossWeight]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [(hblock i j).1, (hblock i j).2, hflip], ← hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  generalize pairPart h g a₀ b₀ = S
  rw [Nat.add_comm 1 l, Nat.add_comm 1 k, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **Cross terms are coderivations**: of the field of the kernel and the second factor, applied to
the first, up to a sign. -/
theorem observableCross_eq_coderivation :
    observableCross K O B =
      (-1 : ℝ) ^ ((e + b) * (d + b + e)) • coderivation (e + b) (kernelField K b B) O := by
  have hV := fun k => isInsertion_kernelField hK hKe hKp hKs hB k
  funext m w
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hw : IsSmoothKernel w
  swap
  · simp [coderivation, observableCross, onSmooth_of_not _ hw]
  rw [coderivation_eq_sum_perm hV hO hw, observableCross_apply, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_coe_sort (antidiagonal m) fun p : ℕ × ℕ => (-1 : ℝ) ^ ((e + b) * (d + b + e)) *
      (((p.1 ! * p.2 ! : ℕ) : ℝ)⁻¹ *
        coderivationSum (kernelField K b B) O p.1 p.2 (degreeTwist (e + b) w))]
  refine Fintype.sum_equiv ((Equiv.prodComm ℕ ℕ).subtypeEquiv
    (p := (· ∈ antidiagonal m)) (q := (· ∈ antidiagonal m))
    fun p => by simp [Finset.mem_antidiagonal, add_comm]) _ _ ?_
  rintro ⟨⟨l, k⟩, hp⟩
  rw [Finset.mem_antidiagonal] at hp
  subst hp
  simp only [castFunctional, castKernel_rfl, Equiv.subtypeEquiv_apply, Equiv.prodComm_apply,
    Prod.swap_prod_mk]
  rw [onSmooth_apply _ hw, crossContract_eq_sum_applyFirst hK hKs hO hB hw,
    coderivationSum, dif_pos (Nat.add_comm k l), mul_left_comm]
  refine congrArg₂ (· * ·) rfl ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  set X := reindex π (castKernel (Nat.add_comm l k) w)
  have hXs : IsSmoothKernel X := (hw.castKernel _).reindex π
  rw [show reindex π (castKernel (Nat.add_comm k l).symm (degreeTwist (e + b) w)) =
    degreeTwist (e + b) X from by rw [← degreeTwist_castKernel, ← degreeTwist_reindex]]
  have hd := hO.isDistribution (1 + l)
  have hc := (hO.hasCompactSupportIn (1 + l)).isCompact_distSupport
  have hs := (hV k).isSmoothKernel_applyFirst hXs
  have hs' := (hV k).isSmoothKernel_applyFirst (hXs.degreeTwist (e + b))
  have h1 := (hV k).degreeTwist_applyFirst (e + b) hXs
  have h2 : O (1 + l) (degreeTwist (e + b) (applyFirst (kernelField K b B k) X)) =
      (-1 : ℝ) ^ ((e + b) * d) * O (1 + l) (applyFirst (kernelField K b B k) X) := by
    rw [← hd.map_smul _ _ ((isAdmissible_iff hc).2 hs)]
    refine (hO.isOfDegree _).apply_congr hd hc (hs.degreeTwist _) (hs.const_smul _) fun y γ hγ => ?_
    simp only [degreeTwist, Pi.smul_apply, smul_eq_mul, show E.wordDegree γ = -d by omega]
    rw [mul_neg, zpow_neg, ← inv_zpow, inv_neg_one]
  rw [h1, hd.map_smul _ _ ((isAdmissible_iff hc).2 hs')] at h2
  rw [show (e + b) * (d + b + e) = (e + b) * d + (e + b) * (e + b) by ring,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_assoc, h2, ← mul_assoc, neg_one_zpow_mul_self,
    one_mul]

end

variable {P : Kernel E 2} (hP : IsSmoothKernel P) (hP0 : ∀ x α, E.wordDegree α ≠ 0 → P x α = 0)
  (hPp : E.projectKernel P = P) (hPs : ∀ π : Equiv.Perm (Fin 2), reindex π P = P)
include hP hP0 hPp hPs

/-- Cross terms of a kernel of degree zero with an observable of degree zero. -/
theorem observableCross_eq_coderivation_zero {O B : Jet E} (hO : IsClassicalObservable U d O)
    (hB : IsClassicalObservable V 0 B) :
    observableCross P O B = coderivation 0 (kernelField P 0 B) O := by
  rw [observableCross_eq_coderivation hP hP0 hPp hPs hO hB]
  simp

/-- **The derivative of cross terms**: for observables of degree zero it is the sum of the cross
terms with the derivative on either side, written as coderivations. -/
theorem fieldDerivative_observableCross {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (hdeg : ∀ z c, E.degree c ≠ f → u z c = 0)
    (hproj : E.projectField u = u) {A B : Jet E} (hA : IsClassicalObservable U 0 A)
    (hB : IsClassicalObservable U 0 B) :
    fieldDerivative u (observableCross P A B) =
      coderivation 0 (kernelField P 0 B) (fieldDerivative u A) +
        coderivation 0 (kernelField P 0 A) (fieldDerivative u B) := by
  have hU := isInsertion_constantField hu hdeg hproj
  have hVB : ∀ k, IsInsertion 0 (kernelField P 0 B k) := fun k => by
    simpa using isInsertion_kernelField hP hP0 hPp hPs hB k
  have hDB : IsClassicalObservable U f (fieldDerivative u B) := by
    simpa using hB.fieldDerivative hu hdeg hproj
  have hDA : IsClassicalObservable U f (fieldDerivative u A) := by
    simpa using hA.fieldDerivative hu hdeg hproj
  have hVDB : ∀ k, IsInsertion f (kernelField P f (fieldDerivative u B) k) := fun k => by
    simpa using isInsertion_kernelField hP hP0 hPp hPs hDB k
  -- the composite of the field and the derivative
  have hcomp : ∀ q v, IsSmoothKernel v → kernelField P f (fieldDerivative u B) q v =
      (-1 : ℝ) ^ ((0 : ℤ) * f) • compositeFamily (kernelField P 0 B) (constantField u) q v -
        compositeFamily (constantField u) (kernelField P 0 B) q v := by
    intro q v hv
    have hzero : compositeFamily (constantField u) (kernelField P 0 B) q v = 0 := by
      have h0 : ∀ j (s : Kernel E (1 + j)), constantField u (1 + j) s = 0 := fun j s => by
        cases j <;> rfl
      exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun π _ => h0 _ _
    rw [hzero, sub_zero, zero_mul, zpow_zero, one_smul]
    funext z c'
    simp only [compositeFamily, Finset.sum_apply]
    have hd := hB.isDistribution (1 + (1 + q))
    have hc := (hB.hasCompactSupportIn (1 + (1 + q))).isCompact_distSupport
    have hrow := contMDiff_kernelRow hP z c'
    rw [Finset.sum_eq_single (⟨(0, q), Finset.mem_antidiagonal.2 (Nat.zero_add q)⟩ : antidiagonal q)]
    · have h1 : ∀ π ∈ shuffles 0 q, kernelField P 0 B (1 + q) (applyFirst (constantField u 0)
          (reindex π (castKernel (Nat.zero_add q).symm v))) z c' =
            B (1 + (1 + q)) (insertField (kernelRow P z c') (insertField u v)) := by
        intro π hπ
        have hπ1 : π = blockPerm (1 : Equiv.Perm (Fin 0))
            ((finCongr (Nat.zero_add q)).permCongr π) := by
          refine Equiv.ext fun i => Fin.addCases (fun j => j.elim0) (fun j => ?_) i
          rw [blockPerm_natAdd]
          refine Fin.ext ?_
          simp [Equiv.permCongr_apply]
        rw [hπ1, (hU 0).applyFirst_reindex _ _ (hv.castKernel _), (hVB (1 + q)).apply_reindex _ _
          ((hU 0).isSmoothKernel_applyFirst (hv.castKernel _))]
        simp only [kernelField, zero_mul, zpow_zero, one_mul]
        refine congrArg (fun s => B (1 + (1 + q)) (insertField (kernelRow P z c') s)) ?_
        funext y γ
        rw [applyFirst_eq]
        show castKernel _ v (Fin.append Fin.elim0 (y ∘ Fin.natAdd 1))
          (Fin.append Fin.elim0 (γ ∘ Fin.natAdd 1)) * u _ _ = _
        simp [insertField, castKernel, Fin.elim0_append, Function.comp_def, mul_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_const]
      have hcard : (shuffles 0 q).card = 1 := by
        have := card_shuffles_mul 0 q
        simpa [Nat.factorial_ne_zero] using this
      rw [hcard, one_smul]
      simp only [kernelField, fieldDerivative]
      rw [onSmooth_apply _ (isSmoothKernel_insertField hrow hv)]
      have hs1 := isSmoothKernel_insertField hu (isSmoothKernel_insertField hrow hv)
      rw [← hd.map_smul _ _ ((isAdmissible_iff hc).2 hs1),
        ← (hB.isSymmetric _).apply_reindex hd hc (frontFlip 1 q) (hs1.const_smul _)]
      refine congrArg (B (1 + (1 + q))) (funext fun y => funext fun γ => ?_)
      obtain ⟨z₀, r₀, rfl⟩ : ∃ z₀ r₀, y = Fin.append z₀ r₀ :=
        ⟨_, _, (Fin.append_castAdd_natAdd (f := y)).symm⟩
      obtain ⟨a, r, rfl⟩ : ∃ a r, γ = Fin.append a r :=
        ⟨_, _, (Fin.append_castAdd_natAdd (f := γ)).symm⟩
      obtain ⟨x₀, w₀, rfl⟩ : ∃ x₀ w₀, r₀ = Fin.append x₀ w₀ :=
        ⟨_, _, (Fin.append_castAdd_natAdd (f := r₀)).symm⟩
      obtain ⟨c, ν, rfl⟩ : ∃ c ν, r = Fin.append c ν :=
        ⟨_, _, (Fin.append_castAdd_natAdd (f := r)).symm⟩
      refine (reindex_frontFlip_apply (a := 1) (c := q) _ z₀ x₀ w₀ a c ν).trans ?_
      simp only [Pi.smul_apply, smul_eq_mul, insertField, kernelRow, Function.comp_def,
        Fin.append_left, Fin.append_right,
        show E.wordDegree a = E.degree (a 0) by simp [FieldBundle.wordDegree],
        show E.wordDegree c = E.degree (c 0) by simp [FieldBundle.wordDegree]]
      by_cases hc0 : E.degree (c 0) = f
      · by_cases ha0 : E.degree (a 0) = 0 - E.degree c'
        · have hs : (-1 : ℝ) ^ (E.degree (a 0) * E.degree (c 0)) *
              (-1 : ℝ) ^ (f * E.degree c') = 1 := by
            rw [hc0, ha0, neg_one_zpow_mul,
              show (0 - E.degree c') * f + f * E.degree c' = 0 by ring, zpow_zero]
          linear_combination (u (x₀ 0) (c 0) * P ![z, z₀ 0] ![c', a 0] * v w₀ ν) * hs
        · simp [hP0 ![z, z₀ 0] ![c', a 0] fun h => ha0 (by
            simp [FieldBundle.wordDegree] at h
            omega)]
      · simp [hdeg _ _ hc0]
    · rintro ⟨⟨a, c⟩, hac⟩ _ hne
      have ha : a ≠ 0 := fun h => hne (Subtype.ext (Prod.ext h (by
        show c = q
        have := Finset.mem_antidiagonal.1 hac
        simp only at this
        omega)))
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      refine Finset.sum_eq_zero fun π _ => ?_
      simp only [kernelField, zero_mul, zpow_zero, one_mul]
      refine (congrArg (B (1 + (1 + c))) (funext fun y => funext fun γ => ?_)).trans
        (hB.isDistribution (1 + (1 + c))).map_zero
      simp [insertField, applyFirst_eq, constantField]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : ∀ k, IsInsertion (0 + f) (kernelField P f (fieldDerivative u B) k) := fun k => by
    simpa using hVDB k
  have hcoder := coderivation_commutator hVB hU (exists_compact_kernelField hB)
    exists_compact_constantField hR hcomp hA
  have hX : IsClassicalObservable U 0 (coderivation 0 (kernelField P 0 B) A) := by
    simpa using coderivation_mem hVB (exists_compact_kernelField hB) hA
  have h1 := observableCross_eq_coderivation hP hP0 hPp hPs hA hDB
  have h2 := observableCross_comm hP hA hDB
  rw [observableCross_eq_coderivation_zero hP hP0 hPp hPs hDB hA, h1] at h2
  rw [coderivation_constantField hu hdeg hproj hX, coderivation_constantField hu hdeg hproj hA,
    coderivation_smul] at hcoder
  simp only [zero_mul, zero_add, add_zero, zpow_zero, one_mul, smul_smul] at hcoder h2
  rw [← smul_sub] at hcoder
  rw [← hcoder, smul_smul, neg_one_zpow_mul_self, one_smul] at h2
  rw [observableCross_eq_coderivation_zero hP hP0 hPp hPs hA hB, h2, add_sub_cancel]

end BVTheory
