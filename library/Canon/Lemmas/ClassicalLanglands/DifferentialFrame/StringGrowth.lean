import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DimensionToGrowth
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.IntegrableFamily

/-!
# Growth of modules with injective lowering operators

If the lowering operators of a semisimple Lie algebra of vector fields are injective on a module,
products of them embed the vectors of bounded degree into vectors of larger degree with very short
strings. So the module grows no faster than the latter.

## Main result

* `DifferentialFrame.exists_growthFiltration_of_injective`
-/

noncomputable section

open Module RootStrings

namespace DifferentialFrame

variable {k R D : Type*} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D]
  {n : ℕ} {Φ : DifferentialFrame R D n} {σ : Type*} {g : σ → R}
  {M : Type*} [AddCommGroup M] [Module k M] [Module D M] [IsScalarTower k D M]
  {ι : Type*} {A : ι → ι → ℤ} {e f h : ι → D}

/-- Every operator moves a growth filtration a bounded number of steps. -/
theorem IsGrowthFiltration.exists_smul_mem {F : ℕ → Submodule k M}
    (hF : Φ.IsGrowthFiltration k g F) (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) (Q : D) :
    ∃ a, ∀ j, ∀ m ∈ F j, Q • m ∈ F (j + a) := by
  obtain ⟨s, rfl⟩ := Φ.nf.surjective Q
  induction s using MvPolynomial.induction_on with
  | C r => rw [nf_C]; exact hF.exists_coeff_mem hk hg r
  | add s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    refine ⟨a + b, fun j m hm => ?_⟩
    rw [map_add, add_smul]
    exact add_mem (hF.mono (by omega) (ha j m hm)) (hF.mono (by omega) (hb j m hm))
  | mul_X s i hs =>
    obtain ⟨a, ha⟩ := hs
    refine ⟨1 + a, fun j m hm => ?_⟩
    rw [nf_mul_X, mul_smul, ← add_assoc]
    exact ha _ _ (hF.op_mem i j m hm)

/-- If the vectors with very short strings grow slowly and all lowering operators are injective, the
whole module grows slowly. -/
theorem exists_growthFiltration_of_injective [IsAddTorsionFree M] [Finite σ] [Finite ι]
    (hk : ∀ c, Φ.coeff (algebraMap k R c) = algebraMap k D c)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) (hR : Φ.IsIntegrableFamily k A e f h) {μ : ι → ℤ}
    (hA : IsLowered A μ) (hμ : ∀ i, μ i < 0)
    (hM : ∀ m : M, ∃ c : ℕ, m ∈ moduleBound k M e h fun _ => c)
    (hf : ∀ i, ∀ m : M, f i • m = 0 → m = 0) {F : ℕ → Submodule k M}
    (hF : Φ.IsGrowthFiltration k g F) {N c d : ℕ}
    (hY : ∀ l : ι → ℤ, (∀ i, l i ≤ -N) → ∀ j,
      finrank k ↥(F j ⊓ moduleBound k M e h l) ≤ c * (j + 1) ^ d) :
    ∃ (F' : ℕ → Submodule k M) (b : ℕ), Φ.IsGrowthFiltration k g F' ∧
      ∀ j, finrank k (F' j) ≤ c * b * (j + 1) ^ d := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := hR.exists_prod_smul_mem (k := k) (M := M) hA
  choose a ha using fun i => hF.exists_smul_mem hk hg (f i)
  have hword (w : List ι) : ∀ j, ∀ m ∈ F j,
      (w.map f).prod • m ∈ F (j + Finset.univ.sup a * w.length) := by
    induction w with
    | nil => intro j m hm; simpa using hm
    | cons i w ih =>
      intro j m hm
      rw [List.map_cons, List.prod_cons, mul_smul, List.length_cons, mul_add, mul_one, ← add_assoc]
      exact hF.mono (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ i)) _)
        (ha i _ _ (ih j m hm))
  have hinj (w : List ι) : ∀ m : M, (w.map f).prod • m = 0 → m = 0 := by
    induction w with
    | nil => intro m hm; simpa using hm
    | cons i w ih =>
      intro m hm
      rw [List.map_cons, List.prod_cons, mul_smul] at hm
      exact ih m (hf i _ hm)
  -- the generators have bounded strings
  choose b hb using hR.exists_mem_stringBound
  set c₁ := Finset.univ.sup (fun s => b (Φ.coeff (g s))) + Finset.univ.sup (fun i => b (Φ.op i)) + 1
  have hadd {Q : D} {j : ℕ} {m : M} (hQ : b Q ≤ c₁)
      (hm : m ∈ moduleBound k M e h fun _ => (c₁ * j : ℕ)) :
      Q • m ∈ moduleBound k M e h fun _ => (c₁ * (j + 1) : ℕ) :=
    stringBound_mono k (fun _ => by simp only [Pi.add_apply]; push_cast; nlinarith)
      (smul_mem_stringBound (fun i => isOver_ad (e i) M) (fun i => isOver_ad (h i) M) (hb Q) hm)
  refine ⟨fun j => F j ⊓ moduleBound k M e h fun _ => (c₁ * j : ℕ),
    (1 + Finset.univ.sup a * C * (c₁ + N + 1)) ^ d, ⟨?_, ?_, ?_, ?_, ?_⟩, fun j => ?_⟩
  · exact fun i j hij => inf_le_inf (hF.mono hij) (stringBound_mono k fun _ =>
      Nat.cast_le.2 (Nat.mul_le_mul_left _ hij))
  · exact fun j => have := hF.finite j; Submodule.finiteDimensional_of_le inf_le_left
  · refine fun s j m hm => ⟨hF.coeff_mem s j m hm.1, hadd ?_ hm.2⟩
    have := Finset.le_sup (f := fun s => b (Φ.coeff (g s))) (Finset.mem_univ s)
    exact this.trans (by omega)
  · refine fun i j m hm => ⟨hF.op_mem i j m hm.1, hadd ?_ hm.2⟩
    have := Finset.le_sup (f := fun i => b (Φ.op i)) (Finset.mem_univ i)
    exact this.trans (by omega)
  · intro m
    obtain ⟨i, hi⟩ := hF.exhaustive m
    obtain ⟨j, hj⟩ := hM m
    refine ⟨i + j, hF.mono (Nat.le_add_right i j) hi, stringBound_mono k (fun _ => ?_) hj⟩
    have : j ≤ c₁ * (i + j) := le_trans (Nat.le_add_left j i) (Nat.le_mul_of_pos_left _ (by omega))
    exact Nat.cast_le.2 this
  · obtain ⟨w, hw, hwm⟩ := hC (c₁ * j + N)
    set B := j + Finset.univ.sup a * (C * (c₁ * j + N + 1)) with hB
    set l : ι → ℤ := fun i => ((c₁ * j + N : ℕ) + 1) * μ i - 1 with hl
    have hlN : ∀ i, l i ≤ -N := fun i => by
      have h1 : ((c₁ * j + N : ℕ) + 1 : ℤ) * μ i ≤ ((c₁ * j + N : ℕ) + 1) * -1 :=
        mul_le_mul_of_nonneg_left (by have := hμ i; omega) (by omega)
      rw [hl]
      push_cast at h1 ⊢
      nlinarith
    have := hF.finite B
    have : Module.Finite k ↥(F B ⊓ moduleBound k M e h l) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have h1 := LinearMap.finrank_le_finrank_of_injective
      (f := ((Algebra.lsmul k k M (w.map f).prod).restrict
        (p := F j ⊓ moduleBound k M e h fun _ => (c₁ * j : ℕ)) (q := F B ⊓ moduleBound k M e h l)
        fun m hm => ⟨hF.mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) j) (hword w j m hm.1),
          hwm m (stringBound_mono k (fun _ => by push_cast; omega) hm.2)⟩))
      (by
        rw [injective_iff_map_eq_zero]
        exact fun m hm => Subtype.ext (hinj w m (congrArg Subtype.val hm)))
    refine h1.trans ((hY l hlN B).trans ?_)
    rw [mul_assoc, ← mul_pow]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ d)
    have h2 : c₁ * j + N + 1 ≤ (c₁ + N + 1) * (j + 1) := by nlinarith
    have h3 := Nat.mul_le_mul_left (Finset.univ.sup a * C) h2
    rw [hB]
    nlinarith

end DifferentialFrame
