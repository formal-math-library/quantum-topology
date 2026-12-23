/-
The step of the construction of the global bases, for the integrable highest weight modules.
-/
import Canon.Lemmas.Crystal.Global.Kernel
import Canon.Lemmas.Crystal.Global.RationalStrings
import Canon.Lemmas.Crystal.Global.Triangular
import Canon.Lemmas.Crystal.Loop.InfinityBasis
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# The step for `V(λ)`

The invariant of the construction of the global basis of `V(λ)` passes from height `r` to height
`r + 1`, given the invariant for `f` at height `r + 1` and the fact that a member `G` of the
global basis of `f` of height `r + 1` with `G • v_λ ∈ q L(λ)` has `G • v_λ = 0`: the global
basis of `V(λ)` in height `r + 1` consists of the nonzero vectors `G • v_λ`.
-/

namespace QuantumGroup

open scoped Pointwise

namespace IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I} {n : I → ℕ}

/-- A vector of weight `λ - ξ` of the rational form of `V(λ)` is `P • v_λ` with `P` of weight
`ξ` in the rational form of `f`. -/
theorem exists_smul_vector_of_mem_rationalForm {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ rationalForm C n) (hxξ : x ∈ weightSpace C n ξ) :
    ∃ P ∈ LusztigAlgebraB.rationalForm C, P ∈ LusztigAlgebraB.weightSpace C ξ ∧
      P • vector C n = x := by
  let φ : LusztigAlgebraB C →ₗ[laurentSubalgebra ℚ ℚ] IntegrableModule.RootForm C n :=
    { toFun := fun P => P • vector C n
      map_add' := fun P Q => add_smul P Q _
      map_smul' := fun a P => smul_assoc (a : RatFunc ℚ) P (vector C n) }
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_dividedPowerSpan C n (laurentSubalgebra ℚ ℚ) hx
  have h1 : φ P ∈ ⨆ ν, Submodule.map φ (Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ⊓
      (LusztigAlgebraB.weightSpace C ν).restrictScalars (laurentSubalgebra ℚ ℚ)) := by
    rw [← Submodule.map_iSup]
    exact Submodule.mem_map_of_mem (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C hP)
  have h2 := (iSupIndep_weightSpace C n).mem_of_add_mem_iSup
    (T := fun ν => Submodule.map φ (Subalgebra.toSubmodule (LusztigAlgebraB.rationalForm C) ⊓
      (LusztigAlgebraB.weightSpace C ν).restrictScalars (laurentSubalgebra ℚ ℚ)))
    (fun ν => by
      rintro _ ⟨Q, hQ, rfl⟩
      exact smul_vector_mem_weightSpace C n hQ.2) hxξ (zero_mem _)
    (by rw [add_zero]; exact h1)
  obtain ⟨Q, hQ, hQx⟩ := h2
  exact ⟨Q, hQ.1, hQ.2, hQx⟩

/-- A member `G` of the global basis of `f` with `G • v_λ` outside `q L(λ)` gives the member
`G • v_λ` of the global basis of `V(λ)`. -/
theorem LoopOutput.smul_vector_mem_globalBasis (h : LoopOutput C) {G : LusztigAlgebraB C}
    (hG : G ∈ LusztigAlgebraB.globalBasis C) (n : I → ℕ)
    (h0 : G • vector C n ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    G • vector C n ∈ globalBasis C n := by
  refine (mem_globalBasis_iff C n).mpr
    ⟨smul_vector_mem_dividedPowerSpan C n (laurentSubalgebra ℚ ℚ) hG.1,
      h.smul_vector_mem hG.2.1 n, ?_, ?_⟩
  · rw [bar_smul_vector, hG.2.2.1]
  · exact (h.mk_smul_vector_mem_or n
      (LusztigAlgebraB.mk_mem_crystalImage_of_mem_globalBasis hG)).resolve_right fun hz =>
      h0 ((Submodule.Quotient.mk_eq_zero _).mp hz)

/-- If the monomial of `w` in `V(λ)` is outside `q L(λ)`, the monomial of `w` in `f` is outside
`q L(∞)`. -/
theorem LoopOutput.mono_notMem_X_smul (h : LoopOutput C) {w : List I}
    (hw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    LusztigAlgebraB.mono C w ∉ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
  intro hc
  apply hw
  have h1 := h.smul_vector_mem_X_smul hc n
  have h2 := sub_mem h1 (h.mono_smul_vector_sub_mem n w)
  rwa [sub_sub_cancel] at h2

/-- **The step for `V(λ)`.**  The invariant for `V(λ)` up to height `r + 1` follows from the
invariant for `V(λ)` up to height `r`, the invariant for `f` up to height `r + 1`, and the
vanishing of `G • v_λ` for the members `G` of the global basis of `f` of height `r + 1` with
`G • v_λ` in `q L(λ)`. -/
theorem GlobalInv.succ (h : LoopOutput C) {r : ℕ} (hf : LusztigAlgebraB.GlobalInv C (r + 1))
    (hV : GlobalInv C n r)
    (hkill : ∀ ξ : I →₀ ℕ, ξ.degree = r + 1 → ∀ G ∈ LusztigAlgebraB.globalBasis C,
      G ∈ LusztigAlgebraB.weightSpace C ξ →
      G • vector C n ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n → G • vector C n = 0) :
    GlobalInv C n (r + 1) := by
  -- the family of the nonzero `G • v_λ` in weight `ξ`
  have hspan' : ∀ ξ : I →₀ ℕ, ξ.degree = r + 1 → ∀ x ∈ rationalForm C n,
      x ∈ weightSpace C n ξ → x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range
        fun G : {G : LusztigAlgebraB C // G ∈ LusztigAlgebraB.globalBasis C ∧
          G ∈ LusztigAlgebraB.weightSpace C ξ ∧
          G • vector C n ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n} =>
          (G : LusztigAlgebraB C) • vector C n) := by
    intro ξ hξ x hx hxξ
    obtain ⟨P, hP, hPξ, rfl⟩ := exists_smul_vector_of_mem_rationalForm hx hxξ
    refine Submodule.span_induction (p := fun P _ => P • vector C n ∈
      Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range
        fun G : {G : LusztigAlgebraB C // G ∈ LusztigAlgebraB.globalBasis C ∧
          G ∈ LusztigAlgebraB.weightSpace C ξ ∧
          G • vector C n ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n} =>
          (G : LusztigAlgebraB C) • vector C n)) ?_ ?_ ?_ ?_ (hf.span ξ hξ.le P hP hPξ)
    · rintro G ⟨hG, hGξ⟩
      by_cases hq : G • vector C n ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
      · rw [hkill ξ hξ G hG hGξ hq]
        exact zero_mem _
      · exact Submodule.subset_span ⟨⟨G, hG, hGξ, hq⟩, rfl⟩
    · rw [zero_smul]
      exact zero_mem _
    · intro P Q _ _ hP hQ
      rw [add_smul]
      exact add_mem hP hQ
    · intro a P _ hP
      rw [show (a • P) • vector C n = a • (P • vector C n) from
        smul_assoc (a : RatFunc ℚ) P (vector C n)]
      exact Submodule.smul_mem _ a hP
  have hinj' : ∀ ξ : I →₀ ℕ, ξ.degree = r + 1 → ∀ x ∈ rationalForm C n,
      x ∈ weightSpace C n ξ → x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      bar C n x ∈ crystalLattice C n → x = 0 := by
    intro ξ hξ x hx hxξ hxq hxb
    have hmem : ∀ G : {G : LusztigAlgebraB C // G ∈ LusztigAlgebraB.globalBasis C ∧
        G ∈ LusztigAlgebraB.weightSpace C ξ ∧
        G • vector C n ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n},
        (G : LusztigAlgebraB C) • vector C n ∈ globalBasis C n := fun G =>
      h.smul_vector_mem_globalBasis G.2.1 n G.2.2.2
    have hinjB : Function.Injective (fun G : {G : LusztigAlgebraB C //
        G ∈ LusztigAlgebraB.globalBasis C ∧ G ∈ LusztigAlgebraB.weightSpace C ξ ∧
        G • vector C n ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n} =>
        (⟨Submodule.Quotient.mk ((G : LusztigAlgebraB C) • vector C n),
          mk_mem_crystalImage_of_mem_globalBasis (hmem G)⟩ :
          crystalImage C n)) := by
      intro G G' hGG'
      have h1 : (Submodule.Quotient.mk ((G : LusztigAlgebraB C) • vector C n) :
          IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
          Submodule.Quotient.mk ((G' : LusztigAlgebraB C) • vector C n) :=
        congrArg Subtype.val hGG'
      have h2 := h.mk_eq_of_mk_smul_vector_eq n
        (LusztigAlgebraB.mk_mem_crystalImage_of_mem_globalBasis G.2.1)
        (LusztigAlgebraB.mk_mem_crystalImage_of_mem_globalBasis G'.2.1)
        (fun hz => G.2.2.2 ((Submodule.Quotient.mk_eq_zero _).mp hz)) h1
      rw [Submodule.Quotient.eq] at h2
      have h3 := hf.inj ξ hξ.le ((G : LusztigAlgebraB C) - G')
        ((LusztigAlgebraB.rationalForm C).sub_mem G.2.1.1 G'.2.1.1)
        (sub_mem G.2.2.1 G'.2.2.1) h2
        (by rw [map_sub, G.2.1.2.2.1, G'.2.1.2.2.1]; exact sub_mem G.2.1.2.1 G'.2.1.2.1)
      exact Subtype.ext (sub_eq_zero.mp h3)
    exact Crystal.eq_zero_of_mem_span (crystalLattice C n) (bar C n)
      (fun a x => bar_smul C n a x) _ (fun G => (hmem G).2.1) (fun G => (hmem G).2.2.1)
      ((h.basis n).basis_indep.comp _ hinjB) (hspan' ξ hξ x hx hxξ) hxq hxb
  have hex : ∀ w : List I, w.length = r + 1 →
      mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      ∃ G ∈ LusztigAlgebraB.globalBasis C, G ∈ LusztigAlgebraB.weightSpace C (LusztigFree.weight w) ∧
        G - LusztigAlgebraB.mono C w ∈
          (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C ∧
        G • vector C n ∈ globalBasis C n ∧
        G • vector C n - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    intro w hw hwq
    obtain ⟨G, hG, hGξ, hGw⟩ := hf.exists_mk w hw.le (h.mono_notMem_X_smul hwq)
    have h1 := h.smul_vector_sub_mono_mem n hGw
    refine ⟨G, hG, hGξ, hGw, h.smul_vector_mem_globalBasis hG n fun hc => hwq ?_, h1⟩
    have h2 := sub_mem hc h1
    rwa [sub_sub_cancel] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ hξ x hx hxξ hxq hxb
    rcases Nat.of_le_succ hξ with hle | heq
    · exact hV.inj ξ hle x hx hxξ hxq hxb
    · exact hinj' ξ heq x hx hxξ hxq hxb
  · intro ξ hξ x hx hxξ
    rcases Nat.of_le_succ hξ with hle | heq
    · exact hV.span ξ hle x hx hxξ
    · refine (Submodule.span_le.mpr ?_) (hspan' ξ heq x hx hxξ)
      rintro _ ⟨G, rfl⟩
      exact Submodule.subset_span ⟨h.smul_vector_mem_globalBasis G.2.1 n G.2.2.2,
        smul_vector_mem_weightSpace C n G.2.2.1⟩
  · intro w hw hwq
    rcases Nat.of_le_succ hw with hle | heq
    · exact hV.exists_mk w hle hwq
    · obtain ⟨G, -, hGξ, -, hGv, hGw⟩ := hex w heq hwq
      exact ⟨G • vector C n, hGv, smul_vector_mem_weightSpace C n hGξ, hGw⟩
  · intro ξ hξ G' hG' hG'ξ i
    rcases Nat.of_le_succ hξ with hle | heq
    · exact hV.lower ξ hle G' hG' hG'ξ i
    · obtain ⟨hG'0, w, hG'w⟩ :=
        mk_mem_crystalImage_iff.mp (mk_mem_crystalImage_of_mem_globalBasis hG')
      have hwξ : LusztigFree.weight w = ξ := by
        by_contra hne
        exact hG'0 (mem_smul_crystalLattice_of_sub_mem C n (Ne.symm hne) hG'ξ
          (mono_mem_weightSpace C n w) hG'w)
      have hwq : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
        intro hc
        have h1 := add_mem hG'w hc
        rw [sub_add_cancel] at h1
        exact hG'0 h1
      have hlen : w.length = r + 1 := by
        rw [← degree_weight, hwξ, heq]
      obtain ⟨G, hG, hGξ, hGw, hGv, hGvw⟩ := hex w hlen hwq
      rw [hwξ] at hGξ
      have hGG' : G' = G • vector C n := by
        have h1 : G' - G • vector C n ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
          have h2 := sub_mem hG'w hGvw
          rwa [sub_sub_sub_cancel_right] at h2
        have h3 := hinj' ξ heq (G' - G • vector C n) (sub_mem hG'.1 hGv.1)
          (sub_mem hG'ξ (smul_vector_mem_weightSpace C n hGξ)) h1
          (by rw [map_sub, hG'.2.2.1, hGv.2.2.1]; exact sub_mem hG'.2.1 hGv.2.1)
        exact sub_eq_zero.mp h3
      have hGv0 : G • vector C n ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
        rw [← hGG']
        exact hG'0
      rcases hf.lower ξ heq.le G hG hGξ i with hE | hL
      · left
        have h1 := h.mk_kashiwaraE_smul_vector n i
          (LusztigAlgebraB.mk_mem_crystalImage_of_mem_globalBasis hG)
          (fun hz => hGv0 ((Submodule.Quotient.mk_eq_zero _).mp hz))
        have h2 : (Submodule.Quotient.mk (LusztigAlgebraB.kashiwaraE C i G • vector C n) :
            IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (h.smul_vector_mem_X_smul hE n)
        rw [h2, Submodule.Quotient.mk_eq_zero] at h1
        rw [hGG']
        exact h1
      · right
        rw [hGG']
        exact smul_vector_mem_lowerForm C n i 1 hL

end IntegrableModule.RootForm

end QuantumGroup
