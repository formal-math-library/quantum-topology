/-
The induction on the height that constructs the global bases.
-/
import Canon.Lemmas.Crystal.Global.LowerInfinity
import Canon.Lemmas.Crystal.Global.Kernel
import Canon.Lemmas.Crystal.Global.Consistency
import Canon.Lemmas.Crystal.Global.LowerModule
import Canon.Lemmas.Crystal.Global.ModuleStep
import Canon.Lemmas.Crystal.Global.Base
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# The induction for the global bases

The invariants `QuantumGroup.LusztigAlgebraB.GlobalInv C r` and
`QuantumGroup.IntegrableModule.RootForm.GlobalInv C n r` of the construction of the global bases hold at
every height `r`.  The induction runs on `r`, for the negative part `f` and all the modules
`V(λ)` together.

* **The step for `f`.**  In a weight `ξ` of height `r + 1`, every `i` gives a ladder: a set of
  members of the global basis in the span of the products `θ_i^(s) y`, `s ≥ 1`.  Two members
  coming from two ladders, along `i` and along `j`, with the same class modulo `q L(∞)` are
  equal: this is the consistency lemma, proved through the modules `V(λ)` at height `r` and the
  anti-involution of `f`.  The union of the ladders is then the global basis in weight `ξ`.
* **The key trick.**  A member `G` of the global basis of `f` of height `r + 1` with `G • v_λ`
  in `q L(λ)` has `G • v_λ = 0`, by the ladder of `V(λ)` at height `r`.
* **The step for `V(λ)`.**  The global basis of `V(λ)` in height `r + 1` consists of the nonzero
  vectors `G • v_λ`.

## Main results

* `QuantumGroup.LusztigAlgebraB.globalInv`: the invariant for `f`, at every height.
* `QuantumGroup.IntegrableModule.RootForm.globalInv`: the invariant for `V(λ)`, at every height.
-/

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

variable {I : Type*} {C : CartanDatum I}

/-- **The step for `f`.**  The invariant for `f` up to height `r + 1` follows from the invariant
for `f` and for all the modules `V(λ)` up to height `r`. -/
theorem GlobalInv.succ (h : IntegrableModule.RootForm.LoopOutput C) {r : ℕ} (hf : GlobalInv C r)
    (hV : ∀ n : I → ℕ, IntegrableModule.RootForm.GlobalInv C n r) : GlobalInv C (r + 1) := by
  have key : ∀ ξ : I →₀ ℕ, ξ.degree = r + 1 →
      (∀ x ∈ rationalForm C, x ∈ weightSpace C ξ →
        x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C → bar C x ∈ crystalLattice C → x = 0) ∧
      (∀ x ∈ rationalForm C, x ∈ weightSpace C ξ →
        x ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
          (globalBasis C ∩ (weightSpace C ξ : Set (LusztigAlgebraB C)))) ∧
      (∀ w : List I, LusztigFree.weight w = ξ →
        mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C →
        ∃ G ∈ globalBasis C, G ∈ weightSpace C ξ ∧
          G - mono C w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∧
      (∀ G ∈ globalBasis C, G ∈ weightSpace C ξ → ∀ i : I,
        kashiwaraE C i G ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ∨ G ∈ lowerForm C i 1) := by
    intro ξ hξ
    choose S hS1 hS2 hS3 hS4 hS5 using fun i => hf.exists_lower h i hξ
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hξ
      omega
    have hcons : ∀ i j, ∀ G ∈ S i, ∀ G' ∈ S j,
        G - G' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C → G = G' :=
      fun i j G hG G' hG' hGG' => eq_of_sub_mem_of_mem_lowerForm h hξ0
        (fun n i x hx hxξ hxq hxb => (hV n).eq_zero_of_mem_lowerForm h i hξ hx hxξ hxq hxb)
        (fun k => hS5 k) (hS1 i hG).1 (hS1 i hG).2 (hS2 i hG) (hS1 j hG').1 (hS1 j hG').2
        (hS2 j hG') hGG'
    have hSU : (⋃ i, S i) ⊆ globalBasis C ∩ (weightSpace C ξ : Set (LusztigAlgebraB C)) :=
      Set.iUnion_subset hS1
    have hspan : ∀ x ∈ rationalForm C, x ∈ weightSpace C ξ →
        x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (⋃ i, S i) := by
      intro x hx hxξ
      refine (iSup_le fun i y hy => ?_ : (⨆ i, lowerFormPart C i 1 ξ) ≤
        Submodule.span (laurentSubalgebra ℚ ℚ) (⋃ i, S i)) (mem_iSup_lowerFormPart C hξ0 hx hxξ)
      exact Submodule.span_mono (Set.subset_iUnion S i)
        (hS3 i y (lowerFormPart_le_lowerForm C i 1 ξ hy) (lowerFormPart_le_weightSpace C i 1 ξ hy))
    have hinj : ∀ x ∈ rationalForm C, x ∈ weightSpace C ξ →
        x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C → bar C x ∈ crystalLattice C →
        x = 0 := by
      intro x hx hxξ hxq hxb
      have hmem : ∀ g : (⋃ i, S i), (g : LusztigAlgebraB C) ∈ globalBasis C := fun g =>
        (hSU g.2).1
      have hinjB : Function.Injective (fun g : (⋃ i, S i) =>
          (⟨Submodule.Quotient.mk (g : LusztigAlgebraB C),
            mk_mem_crystalImage_of_mem_globalBasis (hmem g)⟩ : crystalImage C)) := by
        intro g g' hgg'
        have h1 : (Submodule.Quotient.mk (g : LusztigAlgebraB C) : LusztigAlgebraB C ⧸
            (RatFunc.X : RatFunc ℚ) • crystalLattice C) = Submodule.Quotient.mk g'.1 :=
          congrArg Subtype.val hgg'
        rw [Submodule.Quotient.eq] at h1
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp g.2
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp g'.2
        exact Subtype.ext (hcons i j _ hi _ hj h1)
      refine Crystal.eq_zero_of_mem_span (crystalLattice C) (bar C).toAddMonoidHom
        (fun a x => bar_smul C a x) (fun g : (⋃ i, S i) => (g : LusztigAlgebraB C))
        (fun g => (hmem g).2.1) (fun g => (hmem g).2.2.1)
        (h.isCrystalBasis.basis_indep.comp _ hinjB) ?_ hxq hxb
      rw [Subtype.range_coe]
      exact hspan x hx hxξ
    have hex : ∀ (i : I) (w : List I), LusztigFree.weight w = ξ →
        mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C →
        kashiwaraE C i (mono C w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C →
        ∃ G ∈ S i, G - mono C w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := hS4
    refine ⟨hinj, fun x hx hxξ => Submodule.span_mono hSU (hspan x hx hxξ), ?_, ?_⟩
    · intro w hw hwq
      cases w with
      | nil =>
        rw [LusztigFree.weight_nil] at hw
        exact absurd hw.symm hξ0
      | cons i w₁ =>
        have hE : kashiwaraE C i (mono C (i :: w₁)) ∉
            (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
          rw [mono_cons, kashiwaraE_kashiwaraF_apply]
          intro hc
          apply hwq
          rw [mono_cons]
          exact kashiwaraF_mem_X_smul C i hc
        obtain ⟨G, hG, hGw⟩ := hex i (i :: w₁) hw hwq hE
        exact ⟨G, (hS1 i hG).1, (hS1 i hG).2, hGw⟩
    · intro G hG hGξ i
      by_cases hE : kashiwaraE C i G ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C
      · exact Or.inl hE
      · right
        obtain ⟨hG0, w, hGw⟩ :=
          (mk_mem_crystalImage_iff C).mp (mk_mem_crystalImage_of_mem_globalBasis hG)
        have hwξ : LusztigFree.weight w = ξ := by
          by_contra hne
          exact hG0 (mem_X_smul_of_sub_mem h (Ne.symm hne) hGξ (mono_mem_weightSpace C w) hGw)
        have hwq : mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
          intro hc
          have h1 := add_mem hGw hc
          rw [sub_add_cancel] at h1
          exact hG0 h1
        have hwE : kashiwaraE C i (mono C w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
          intro hc
          apply hE
          have h1 := h.kashiwaraE_mem_X_smul i hGw
          rw [map_sub] at h1
          have h2 := add_mem h1 hc
          rwa [sub_add_cancel] at h2
        obtain ⟨G₀, hG₀, hG₀w⟩ := hex i w hwξ hwq hwE
        have hd : G - G₀ ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
          have h1 := sub_mem hGw hG₀w
          rwa [sub_sub_sub_cancel_right] at h1
        have h0 := hinj (G - G₀) (sub_mem hG.1 (hS1 i hG₀).1.1) (sub_mem hGξ (hS1 i hG₀).2) hd
          (by rw [map_sub, hG.2.2.1, (hS1 i hG₀).1.2.2.1]
              exact sub_mem hG.2.1 (hS1 i hG₀).1.2.1)
        rw [sub_eq_zero] at h0
        rw [h0]
        exact hS2 i hG₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    rcases Nat.lt_or_ge r ξ.degree with hlt | hle
    · exact (key ξ (by omega)).1
    · exact hf.inj ξ hle
  · intro ξ hξ
    rcases Nat.lt_or_ge r ξ.degree with hlt | hle
    · exact (key ξ (by omega)).2.1
    · exact hf.span ξ hle
  · intro w hw hwq
    rcases Nat.lt_or_ge r w.length with hlt | hle
    · exact (key (LusztigFree.weight w)
        (by rw [IntegrableModule.RootForm.degree_weight]; omega)).2.2.1 w rfl hwq
    · exact hf.exists_mk w hle hwq
  · intro ξ hξ
    rcases Nat.lt_or_ge r ξ.degree with hlt | hle
    · exact (key ξ (by omega)).2.2.2
    · exact hf.lower ξ hle

/-- **The key trick.**  Given the invariant for `f` up to height `r + 1` and for `V(λ)` up to
height `r`: a member `G` of the global basis of `f` of height `r + 1` with `G • v_λ` in
`q L(λ)` has `G • v_λ = 0`. -/
theorem GlobalInv.smul_vector_eq_zero (h : IntegrableModule.RootForm.LoopOutput C) {r : ℕ}
    (hf : GlobalInv C (r + 1)) {n : I → ℕ} (hV : IntegrableModule.RootForm.GlobalInv C n r)
    {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) {G : LusztigAlgebraB C} (hG : G ∈ globalBasis C)
    (hGξ : G ∈ weightSpace C ξ)
    (hq : G • IntegrableModule.RootForm.vector C n ∈
      (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) :
    G • IntegrableModule.RootForm.vector C n = 0 := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hξ
    omega
  obtain ⟨hG0, w, hGw⟩ := (mk_mem_crystalImage_iff C).mp (mk_mem_crystalImage_of_mem_globalBasis hG)
  have hwξ : LusztigFree.weight w = ξ := by
    by_contra hne
    exact hG0 (mem_X_smul_of_sub_mem h (Ne.symm hne) hGξ (mono_mem_weightSpace C w) hGw)
  have hwq : mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
    intro hc
    have h1 := add_mem hGw hc
    rw [sub_add_cancel] at h1
    exact hG0 h1
  cases w with
  | nil =>
    rw [LusztigFree.weight_nil] at hwξ
    exact absurd hwξ.symm hξ0
  | cons i w₁ =>
    have hE : kashiwaraE C i G ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
      intro hc
      have h1 := h.kashiwaraE_mem_X_smul i hGw
      rw [map_sub, mono_cons, kashiwaraE_kashiwaraF_apply] at h1
      have h2 := sub_mem hc h1
      rw [sub_sub_cancel] at h2
      apply hwq
      rw [mono_cons]
      exact kashiwaraF_mem_X_smul C i h2
    have hGl : G ∈ lowerForm C i 1 := (hf.lower ξ hξ.le G hG hGξ i).resolve_left hE
    refine hV.eq_zero_of_mem_lowerForm h i hξ
      (IntegrableModule.RootForm.smul_vector_mem_lowerForm C n i 1 hGl)
      (IntegrableModule.smul_vector_mem_weightSpace C n hGξ) hq ?_
    rw [IntegrableModule.RootForm.bar_smul_vector, hG.2.2.1]
    exact h.smul_vector_mem hG.2.1 n

end LusztigAlgebraB

/-- The invariants for `f` and for all the modules `V(λ)`, at every height. -/
theorem globalInv_and {I : Type*} {C : CartanDatum I} (h : IntegrableModule.RootForm.LoopOutput C) :
    ∀ r : ℕ, LusztigAlgebraB.GlobalInv C r ∧ ∀ n : I → ℕ, IntegrableModule.RootForm.GlobalInv C n r
  | 0 => ⟨LusztigAlgebraB.globalInv_zero C, fun n => IntegrableModule.RootForm.globalInv_zero C n⟩
  | r + 1 =>
    have hf1 : LusztigAlgebraB.GlobalInv C (r + 1) :=
      (globalInv_and h r).1.succ h (globalInv_and h r).2
    ⟨hf1, fun n => ((globalInv_and h r).2 n).succ h hf1 fun _ hξ _ hG hGξ hq =>
      hf1.smul_vector_eq_zero h ((globalInv_and h r).2 n) hξ hG hGξ hq⟩

/-- The invariant for `f` holds at every height. -/
theorem LusztigAlgebraB.globalInv {I : Type*} (C : CartanDatum I) (r : ℕ) :
    LusztigAlgebraB.GlobalInv C r :=
  (globalInv_and (IntegrableModule.RootForm.loopOutput C) r).1

/-- The invariant for `V(λ)` holds at every height. -/
theorem IntegrableModule.RootForm.globalInv {I : Type*} (C : CartanDatum I) (n : I → ℕ) (r : ℕ) :
    IntegrableModule.RootForm.GlobalInv C n r :=
  (globalInv_and (IntegrableModule.RootForm.loopOutput C) r).2 n

end QuantumGroup
