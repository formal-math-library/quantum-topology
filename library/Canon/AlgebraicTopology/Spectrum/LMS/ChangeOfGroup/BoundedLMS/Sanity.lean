import Canon.AlgebraicTopology.Spectrum.LMS.ChangeOfGroup.BoundedLMS

universe u u'

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-- The source's block sum `⊕_{a' ≤ k, b' < n(k + 1)} V' a' b'` increases with `k`. -/
theorem LinearIsometrySpace.iSup_blockLMS_mono (V' : ℕ → ℕ → Submodule ℝ U') (n : ℕ) {k l : ℕ}
    (hkl : k ≤ l) :
    (⨆ (a' : Fin (k + 1)) (b' : Fin (n * (k + 1))), V' a' b') ≤
      ⨆ (a' : Fin (l + 1)) (b' : Fin (n * (l + 1))), V' a' b' :=
  iSup₂_le fun a' b' => le_iSup₂_of_le (f := fun (a' : Fin (l + 1)) (b' : Fin (n * (l + 1))) =>
    V' a' b') (⟨a', by omega⟩ : Fin (l + 1))
    (⟨b', lt_of_lt_of_le b'.2 (Nat.mul_le_mul_left n (by omega))⟩ : Fin (n * (l + 1))) le_rfl

/-- A sound object: the identity of `U` lies in the source's `Z_1` for `U' = U` with the same
summands, each `V a b` with `a, b ≤ k` going to itself.
Catalogue: ht-con-the-space-z-of-bounded-linear-isometries-u-u-and-its-g-homot. -/
theorem LinearIsometrySpace.id_mem_boundedFiltrationLMS_one (V : ℕ → ℕ → Submodule ℝ U) :
    (⟨LinearIsometry.id⟩ : LinearIsometrySpace U U) ∈ boundedFiltrationLMS V V 1 :=
  fun k a _ b _ _ hv => Submodule.mem_iSup_of_mem (⟨a, by omega⟩ : Fin (k + 1))
    (Submodule.mem_iSup_of_mem (⟨b, by omega⟩ : Fin (1 * (k + 1))) hv)

/-- A non-degenerate object: on `ℝ` with the one summand `V 0 0 = ℝ` (all others `0`), the
identity lies in the source's `Z_1`.
Catalogue: ht-con-the-space-z-of-bounded-linear-isometries-u-u-and-its-g-homot. -/
theorem LinearIsometrySpace.id_mem_boundedFiltrationLMS_one_line :
    (⟨LinearIsometry.id⟩ : LinearIsometrySpace ℝ ℝ) ∈ boundedFiltrationLMS
      (fun k i : ℕ => if k = 0 ∧ i = 0 then (⊤ : Submodule ℝ ℝ) else ⊥)
      (fun k i : ℕ => if k = 0 ∧ i = 0 then (⊤ : Submodule ℝ ℝ) else ⊥) 1 :=
  id_mem_boundedFiltrationLMS_one _

/-- The source's `Z_n` summand by summand: `f ∈ Z_n` iff each `V a b` goes into the block
`⊕_{a' ≤ max a b, b' < n(max a b + 1)} V' a' b'` (the blocks increase with `k`).
Catalogue: ht-con-the-space-z-of-bounded-linear-isometries-u-u-and-its-g-homot. -/
theorem LinearIsometrySpace.mem_boundedFiltrationLMS_iff (V : ℕ → ℕ → Submodule ℝ U)
    (V' : ℕ → ℕ → Submodule ℝ U') (n : ℕ) (f : LinearIsometrySpace U U') :
    f ∈ boundedFiltrationLMS V V' n ↔ ∀ a b, ∀ v ∈ V a b,
      f v ∈ ⨆ (a' : Fin (max a b + 1)) (b' : Fin (n * (max a b + 1))), V' a' b' :=
  ⟨fun hf a b v hv => hf (max a b) a (le_max_left a b) b (le_max_right a b) v hv,
    fun hf _ a ha b hb v hv => iSup_blockLMS_mono V' n (max_le ha hb) (hf a b v hv)⟩

/-- The source's `Z_n` shuts out a type shift: if every copy `V' 0 b` of type `0` is orthogonal to
`V' 1 0` and `f` carries a nonzero `v ∈ V 0 0` into `V' 1 0`, then `f` lies in no source's `Z_n`
(its block `k = 0` forces `f v` into the copies of type `0`).
Catalogue: ht-con-the-space-z-of-bounded-linear-isometries-u-u-and-its-g-homot. -/
theorem LinearIsometrySpace.not_mem_boundedFiltrationLMS_of_type_shift
    (V : ℕ → ℕ → Submodule ℝ U) (V' : ℕ → ℕ → Submodule ℝ U') (hV' : ∀ b, V' 0 b ⟂ V' 1 0)
    (f : LinearIsometrySpace U U') {v : U} (hv : v ∈ V 0 0) (hv0 : v ≠ 0) (hfv : f v ∈ V' 1 0)
    (n : ℕ) : f ∉ boundedFiltrationLMS V V' n := by
  intro hf
  have hle : (⨆ (a' : Fin (0 + 1)) (b' : Fin (n * (0 + 1))), V' a' b') ≤ (V' 1 0)ᗮ :=
    iSup₂_le fun a' b' => by
      have ha : (a' : ℕ) = 0 := by have := a'.2; omega
      rw [ha]
      exact hV' b'
  have h0 : f v = 0 := inner_self_eq_zero.1
    (Submodule.inner_right_of_mem_orthogonal hfv (hle (hf 0 0 le_rfl 0 le_rfl v hv)))
  apply hv0
  rw [← norm_eq_zero, ← f.toLinearIsometry.norm_map v]
  exact norm_eq_zero.2 h0

/-- The widening is strict (the separating object): on `ℝ`, with `V 0 0 = ℝ` and `V' 1 0 = ℝ`
(all other summands `0`), the identity carries type `0` into type `1`; it lies in the wide `Z_1`,
whose type bound at `k = i = 0` is `1`, and in no source's `Z_n`, whose block `k = 0` allows the
target type `0` alone.
Catalogue: ht-con-the-space-z-of-bounded-linear-isometries-u-u-and-its-g-homot. -/
theorem LinearIsometrySpace.typeShift_separates_boundedFiltrationLMS :
    (⟨LinearIsometry.id⟩ : LinearIsometrySpace ℝ ℝ) ∈ boundedFiltration
        (fun k i : ℕ => if k = 0 ∧ i = 0 then (⊤ : Submodule ℝ ℝ) else ⊥)
        (fun k i : ℕ => if k = 1 ∧ i = 0 then (⊤ : Submodule ℝ ℝ) else ⊥) 1 ∧
      ∀ n, (⟨LinearIsometry.id⟩ : LinearIsometrySpace ℝ ℝ) ∉ boundedFiltrationLMS
        (fun k i : ℕ => if k = 0 ∧ i = 0 then (⊤ : Submodule ℝ ℝ) else ⊥)
        (fun k i : ℕ => if k = 1 ∧ i = 0 then (⊤ : Submodule ℝ ℝ) else ⊥) n := by
  refine ⟨fun k i v hv => ?_, fun n hf => ?_⟩
  · by_cases h : k = 0 ∧ i = 0
    · obtain ⟨rfl, rfl⟩ := h
      exact Submodule.mem_iSup_of_mem (⟨1, by norm_num⟩ : Fin (1 * (0 + 0 + 1) + 1))
        (Submodule.mem_iSup_of_mem (⟨0, by norm_num⟩ : Fin (1 * (0 + 0 + 1) + 1)) (by simp))
    · simp only [if_neg h, Submodule.mem_bot] at hv
      subst hv
      exact zero_mem _
  · have h := hf 0 0 le_rfl 0 le_rfl 1 (by simp)
    have hle : (⨆ (a' : Fin (0 + 1)) (b' : Fin (n * (0 + 1))),
        (fun k i : ℕ => if k = 1 ∧ i = 0 then (⊤ : Submodule ℝ ℝ) else ⊥) a' b') ≤ ⊥ :=
      iSup₂_le fun _ _ => by simp
    exact one_ne_zero ((Submodule.mem_bot ℝ).1 (hle h))

end CoordinateFree
