/-
The crystal basis of the negative part, deduced from the crystal bases of the modules.
-/
import Canon.Lemmas.Crystal.Loop.Infinity
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# The crystal basis `(L(∞), B(∞))`, from the modules `V(λ)`

Let `h : QuantumGroup.IntegrableModule.RootForm.LoopOutput C` hold the results of the grand loop on the
integrable modules: every `(L(λ), B(λ))` is a crystal basis of `V(λ)`, and the projections
`V(λ + μ) → V(λ)` are compatible with Kashiwara's operators modulo `q`.  This file deduces
Kashiwara's theorem on the negative part `f` and on the maps `f → V(λ)`, `P ↦ P • v_λ`.

## Main results

* `h.kashiwaraF_mono_sub_mem`, `h.e_basis`, `h.f_eq_iff`, `h.basis_indep`, `h.lattice`: the
  axioms of a crystal basis for `(L(∞), B(∞))`, each transported from a module `V(λ)` with `λ`
  large.
* `h.isCrystalBasis`: `(L(∞), B(∞))` is a crystal basis of `f`.
* `h.mem_crystalLattice_iff`, `h.mk_smul_vector_mem_or`, `h.exists_mk_smul_vector_eq`,
  `h.mk_eq_of_mk_smul_vector_eq`, `h.mk_kashiwaraE_smul_vector`: the map `P ↦ P • v_λ` sends
  `L(∞)` onto `L(λ)` and induces a map `B(∞) → B(λ) ∪ {0}` that is onto `B(λ)`, injective on
  the members with nonzero image, and compatible with `ẽ_i` on these members.
* `h.crystal_basis_existence_uniqueness`: the full statement of Kashiwara's theorem, with the
  uniqueness of both crystal bases.
-/

namespace QuantumGroup

open scoped Pointwise

open Crystal (regularAtZero)

namespace IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I}

/-- In `f`: if `ẽ_i` sends the monomial of `w'` to the monomial of `w` modulo `q L(∞)`, and
neither monomial lies in `q L(∞)`, then `f̃_i` sends the monomial of `w` to the monomial of `w'`
modulo `q L(∞)`. -/
theorem LoopOutput.kashiwaraF_mono_sub_mem (h : LoopOutput C) (i : I) {w w' : List I}
    (hw : LusztigAlgebraB.mono C w ∉ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)
    (hw' : LusztigAlgebraB.mono C w' ∉ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)
    (hE : LusztigAlgebraB.kashiwaraE C i (LusztigAlgebraB.mono C w') - LusztigAlgebraB.mono C w ∈
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) :
    LusztigAlgebraB.kashiwaraF C i (LusztigAlgebraB.mono C w) - LusztigAlgebraB.mono C w' ∈
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
  obtain ⟨N, hN⟩ := h.exists_forall_sub_mem i (LusztigAlgebraB.mono C w')
  set n : I → ℕ := fun _ => max N (max w.length w'.length) with hn_def
  have hn : ∀ j, LusztigFree.weight w j ≤ n j := fun j =>
    weight_apply_le_of_length_le (le_trans (le_max_left _ _) (le_max_right _ _)) j
  have hn' : ∀ j, LusztigFree.weight w' j ≤ n j := fun j =>
    weight_apply_le_of_length_le (le_trans (le_max_right _ _) (le_max_right _ _)) j
  have hmw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
    fun hc => hw ((h.mono_mem_X_smul_iff hn).mp hc)
  have hmw' : mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
    fun hc => hw' ((h.mono_mem_X_smul_iff hn').mp hc)
  have hb : (Submodule.Quotient.mk (mono C n w) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n :=
    mk_mem_crystalImage_iff.mpr ⟨hmw, w, by rw [sub_self]; exact zero_mem _⟩
  have hb' : (Submodule.Quotient.mk (mono C n w') :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n :=
    mk_mem_crystalImage_iff.mpr ⟨hmw', w', by rw [sub_self]; exact zero_mem _⟩
  -- `ẽ_i m_w' ≡ m_w` in `V(λ)`
  have h1 : kashiwaraE C n i (mono C n w') - mono C n w ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    have a1 := (hN n (le_max_left _ _)).2
    have a2 := h.kashiwaraE_mem_X_smul_module n i (h.mono_smul_vector_sub_mem n w')
    rw [map_sub] at a2
    have a3 := h.smul_vector_mem_X_smul hE n
    rw [sub_smul] at a3
    have a4 := h.mono_smul_vector_sub_mem n w
    have a5 := add_mem (sub_mem (sub_mem a3 a1) a2) a4
    convert a5 using 1
    abel
  have h2 := ((h.basis n).f_eq_iff i _ (mono_mem_crystalLattice C n w) _
    (mono_mem_crystalLattice C n w') hb hb').mpr ((Submodule.Quotient.eq _).mpr h1)
  have h3 : kashiwaraF C n i (mono C n w) - mono C n w' ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n := (Submodule.Quotient.eq _).mp h2
  -- the weights agree
  have hwt : LusztigFree.weight w + Finsupp.single i 1 = LusztigFree.weight w' := by
    by_contra hne
    refine hmw' (mem_smul_crystalLattice_of_sub_mem C n (Ne.symm hne)
      (mono_mem_weightSpace C n w')
      (kashiwaraF_mem_weightSpace C n i (mono_mem_weightSpace C n w)) ?_)
    rw [← neg_sub]
    exact neg_mem h3
  refine h.mem_X_smul_crystalLattice_of_smul_vector_mem (ξ := LusztigFree.weight w')
    (sub_mem (hwt ▸ LusztigAlgebraB.kashiwaraF_mem_weightSpace C i
      (LusztigAlgebraB.mono_mem_weightSpace C w)) (LusztigAlgebraB.mono_mem_weightSpace C w'))
    hn' ?_
  rw [sub_smul]
  have b1 := h.kashiwaraF_smul_vector_sub_mem i
    (h.crystalLattice_le_pullbackLattice (LusztigAlgebraB.mono_mem_crystalLattice C w)) n
  have b2 := kashiwaraF_mem_X_smul C n i (h.mono_smul_vector_sub_mem n w)
  rw [map_sub] at b2
  have b3 := h.mono_smul_vector_sub_mem n w'
  have b4 := sub_mem (add_mem (add_mem b1 b2) h3) b3
  convert b4 using 1
  abel

/-- `ẽ_i` maps `B(∞)` into `B(∞) ∪ {0}`. -/
theorem LoopOutput.e_basis (h : LoopOutput C) (i : I) {x : LusztigAlgebraB C}
    (hb : (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)
        ∈ LusztigAlgebraB.crystalImage C) :
    (Submodule.Quotient.mk (LusztigAlgebraB.kashiwaraE C i x) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈
        LusztigAlgebraB.crystalImage C ∨
      (Submodule.Quotient.mk (LusztigAlgebraB.kashiwaraE C i x) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) = 0 := by
  obtain ⟨-, w, hxw⟩ := (LusztigAlgebraB.mk_mem_crystalImage_iff C).mp hb
  have h1 := h.kashiwaraE_mem_X_smul i hxw
  rw [map_sub] at h1
  by_cases hz : LusztigAlgebraB.kashiwaraE C i x ∈
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C
  · exact Or.inr ((Submodule.Quotient.mk_eq_zero _).mpr hz)
  · left
    refine (LusztigAlgebraB.mk_mem_crystalImage_iff C).mpr ⟨hz, ?_⟩
    rcases h.kashiwaraE_mono i w with h2 | ⟨w', h2⟩
    · exfalso
      have h3 := add_mem h1 h2
      rw [sub_add_cancel] at h3
      exact hz h3
    · refine ⟨w', ?_⟩
      have h3 := add_mem h1 h2
      rwa [sub_add_sub_cancel] at h3

/-- For `b`, `b'` in `B(∞)`: `f̃_i b = b'` if and only if `ẽ_i b' = b`. -/
theorem LoopOutput.f_eq_iff (h : LoopOutput C) (i : I) {x y : LusztigAlgebraB C}
    (hbx : (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈ LusztigAlgebraB.crystalImage C)
    (hby : (Submodule.Quotient.mk y : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)
        ∈ LusztigAlgebraB.crystalImage C) :
    (Submodule.Quotient.mk (LusztigAlgebraB.kashiwaraF C i x) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) = Submodule.Quotient.mk y ↔
      (Submodule.Quotient.mk (LusztigAlgebraB.kashiwaraE C i y) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) = Submodule.Quotient.mk x := by
  rw [Submodule.Quotient.eq, Submodule.Quotient.eq]
  obtain ⟨hx0, w, hxw⟩ := (LusztigAlgebraB.mk_mem_crystalImage_iff C).mp hbx
  obtain ⟨hy0, w', hyw'⟩ := (LusztigAlgebraB.mk_mem_crystalImage_iff C).mp hby
  constructor
  · intro hf
    have h1 := h.kashiwaraE_mem_X_smul i hf
    rw [map_sub, LusztigAlgebraB.kashiwaraE_kashiwaraF_apply] at h1
    rw [← neg_sub]
    exact neg_mem h1
  · intro he
    have hw : LusztigAlgebraB.mono C w ∉
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
      intro hc
      have h1 := add_mem hxw hc
      rw [sub_add_cancel] at h1
      exact hx0 h1
    have hw' : LusztigAlgebraB.mono C w' ∉
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
      intro hc
      have h1 := add_mem hyw' hc
      rw [sub_add_cancel] at h1
      exact hy0 h1
    have a1 := h.kashiwaraE_mem_X_smul i hyw'
    rw [map_sub] at a1
    have a2 : LusztigAlgebraB.kashiwaraE C i (LusztigAlgebraB.mono C w') - LusztigAlgebraB.mono C w ∈
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
      have h1 := add_mem (sub_mem he a1) hxw
      convert h1 using 1
      abel
    have a3 := h.kashiwaraF_mono_sub_mem i hw hw' a2
    have a4 := LusztigAlgebraB.kashiwaraF_mem_X_smul C i hxw
    rw [map_sub] at a4
    have a5 := sub_mem (add_mem a4 a3) hyw'
    convert a5 using 1
    abel

end IntegrableModule.RootForm

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- `f̃_i` maps `B(∞)` into `B(∞) ∪ {0}`. -/
theorem f_basis (i : I) {x : LusztigAlgebraB C}
    (hb : (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C) :
    (Submodule.Quotient.mk (kashiwaraF C i x) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C ∨
      (Submodule.Quotient.mk (kashiwaraF C i x) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice C) = 0 := by
  obtain ⟨-, w, hxw⟩ := (mk_mem_crystalImage_iff C).mp hb
  have h1 := kashiwaraF_mem_X_smul C i hxw
  rw [map_sub] at h1
  by_cases hz : kashiwaraF C i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C
  · exact Or.inr ((Submodule.Quotient.mk_eq_zero _).mpr hz)
  · left
    refine (mk_mem_crystalImage_iff C).mpr ⟨hz, i :: w, ?_⟩
    rwa [mono_cons]

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I}

/-- The map from `f` modulo `q L(∞)` to `V(λ)` modulo `q L(λ)` induced by `P ↦ P • v_λ`. -/
noncomputable def LoopOutput.residueMap (h : LoopOutput C) (n : I → ℕ) :
    (LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)
      →ₗ[regularAtZero]
    (IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :=
  Submodule.mapQ _ _ ((toVector C n).restrictScalars regularAtZero)
    (fun _ hP => h.smul_vector_mem_X_smul hP n)

/-- The value of the residue map on a class. -/
theorem LoopOutput.residueMap_mk (h : LoopOutput C) (n : I → ℕ) (P : LusztigAlgebraB C) :
    h.residueMap n (Submodule.Quotient.mk P) = Submodule.Quotient.mk (P • vector C n) :=
  rfl

/-- The residue map sends the class of the monomial of a word in `f` to the class of the
monomial of the same word in `V(λ)`. -/
theorem LoopOutput.residueMap_mk_mono (h : LoopOutput C) (n : I → ℕ) (w : List I) :
    h.residueMap n (Submodule.Quotient.mk (LusztigAlgebraB.mono C w)) =
      Submodule.Quotient.mk (mono C n w) := by
  rw [h.residueMap_mk, Submodule.Quotient.eq]
  exact h.mono_smul_vector_sub_mem n w

/-- The members of `B(∞)` are linearly independent over `ℚ`. -/
theorem LoopOutput.basis_indep (h : LoopOutput C) :
    LinearIndependent ℚ (fun b : LusztigAlgebraB.crystalImage C =>
      (b : LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg b₀ hb₀
  have hex : ∀ b : LusztigAlgebraB.crystalImage C, ∃ w : List I,
      (b : LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) =
        Submodule.Quotient.mk (LusztigAlgebraB.mono C w) := fun b => b.2.2
  choose W hW using hex
  have hW0 : ∀ b, LusztigAlgebraB.mono C (W b) ∉
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
    intro b hc
    refine b.2.1 ?_
    rw [hW b]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hc
  set n : I → ℕ := fun _ => s.sup (fun b => (W b).length) with hn_def
  have hn : ∀ b ∈ s, ∀ j, LusztigFree.weight (W b) j ≤ n j := fun b hb j =>
    weight_apply_le_of_length_le (Finset.le_sup (f := fun b => (W b).length) hb) j
  have hmem : ∀ b : s, (Submodule.Quotient.mk (mono C n (W b.1)) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
        crystalImage C n := fun b =>
    mk_mem_crystalImage_iff.mpr ⟨fun hc => hW0 b.1 ((h.mono_mem_X_smul_iff (hn b.1 b.2)).mp hc),
      W b.1, by rw [sub_self]; exact zero_mem _⟩
  have hinj : Function.Injective (fun b : s => (⟨_, hmem b⟩ : crystalImage C n)) := by
    intro b b' hbb
    have hbb' : (Submodule.Quotient.mk (mono C n (W b.1)) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
        Submodule.Quotient.mk (mono C n (W b'.1)) := congrArg Subtype.val hbb
    have h1 := (Submodule.Quotient.eq _).mp hbb'
    have hwt : LusztigFree.weight (W b.1) = LusztigFree.weight (W b'.1) :=
      eq_of_mk_eq_of_mem_weightSpace C n (mono_mem_weightSpace C n _)
        (mono_mem_weightSpace C n _) hbb' (hmem b).1
    have h2 : LusztigAlgebraB.mono C (W b.1) - LusztigAlgebraB.mono C (W b'.1) ∈
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
      refine h.mem_X_smul_crystalLattice_of_smul_vector_mem
        (ξ := LusztigFree.weight (W b.1))
        (sub_mem (LusztigAlgebraB.mono_mem_weightSpace C _)
          (hwt ▸ LusztigAlgebraB.mono_mem_weightSpace C _)) (hn b.1 b.2) ?_
      rw [sub_smul]
      have h3 := add_mem (sub_mem (h.mono_smul_vector_sub_mem n (W b.1))
        (h.mono_smul_vector_sub_mem n (W b'.1))) h1
      convert h3 using 1
      abel
    apply Subtype.ext
    apply Subtype.ext
    rw [hW b.1, hW b'.1]
    exact (Submodule.Quotient.eq _).mpr h2
  have hli := (h.basis n).basis_indep.comp _ hinj
  rw [Fintype.linearIndependent_iff] at hli
  have hsum : ∑ b : s, g b.1 • (Submodule.Quotient.mk (mono C n (W b.1)) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0 := by
    have h1 := congrArg (h.residueMap n) hg
    rw [map_sum, map_zero] at h1
    rw [← h1, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.map_smul_of_tower, hW b.1, h.residueMap_mk_mono]
  exact hli (fun b => g b.1) hsum ⟨b₀, hb₀⟩

/-- `L(∞)` is the `A₀`-span of a basis of `f` over `ℚ(q)`: of one monomial for each member of
`B(∞)`. -/
theorem LoopOutput.lattice (h : LoopOutput C) :
    ∃ S : Set (LusztigAlgebraB C),
      LinearIndependent (RatFunc ℚ) (fun x : S => (x : LusztigAlgebraB C)) ∧
        Submodule.span (RatFunc ℚ) S = ⊤ ∧
          LusztigAlgebraB.crystalLattice C = Submodule.span regularAtZero S := by
  classical
  have hex : ∀ b : LusztigAlgebraB.crystalImage C, ∃ w : List I,
      (b : LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) =
        Submodule.Quotient.mk (LusztigAlgebraB.mono C w) := fun b => b.2.2
  choose W hW using hex
  have hli : LinearIndependent (RatFunc ℚ) fun b : LusztigAlgebraB.crystalImage C =>
      LusztigAlgebraB.mono C (W b) := by
    refine Crystal.linearIndependent_of_linearIndependent_mk (LusztigAlgebraB.crystalLattice C) _
      (fun b => LusztigAlgebraB.mono_mem_crystalLattice C _) ?_
    have e : (fun b : LusztigAlgebraB.crystalImage C =>
        (Submodule.Quotient.mk (LusztigAlgebraB.mono C (W b)) :
          LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) =
        fun b : LusztigAlgebraB.crystalImage C =>
          (b : LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) :=
      funext fun b => (hW b).symm
    rw [e]
    exact h.basis_indep
  have hL : LusztigAlgebraB.crystalLattice C = Submodule.span regularAtZero
      (Set.range fun b : LusztigAlgebraB.crystalImage C => LusztigAlgebraB.mono C (W b)) := by
    apply le_antisymm
    · have key : ∀ ξ : I →₀ ℕ, LusztigAlgebraB.latticePart C ξ ≤ Submodule.span regularAtZero
          (Set.range fun b : LusztigAlgebraB.crystalImage C => LusztigAlgebraB.mono C (W b)) := by
        intro ξ
        refine Crystal.le_of_le_sup_X_smul (LusztigAlgebraB.latticePart_fg C ξ) ?_
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨w, hw, rfl⟩
        have hw' : LusztigFree.weight w = ξ := hw
        by_cases hc : LusztigAlgebraB.mono C w ∈
            (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C
        · exact Submodule.mem_sup_right (h.mem_X_smul_latticePart_of_smul_vector_mem
            (hw' ▸ LusztigAlgebraB.mono_mem_weightSpace C w) (n := fun j => ξ j)
            (fun j => le_rfl) (h.smul_vector_mem_X_smul hc _))
        · set b : LusztigAlgebraB.crystalImage C :=
            ⟨Submodule.Quotient.mk (LusztigAlgebraB.mono C w),
              (LusztigAlgebraB.mk_mem_crystalImage_iff C).mpr
                ⟨hc, w, by rw [sub_self]; exact zero_mem _⟩⟩ with hb_def
          have hb : LusztigAlgebraB.mono C w - LusztigAlgebraB.mono C (W b) ∈
              (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C :=
            (Submodule.Quotient.eq _).mp (hW b)
          set n : I → ℕ := fun _ => max w.length (W b).length with hn_def
          have hn : ∀ j, LusztigFree.weight w j ≤ n j := fun j =>
            weight_apply_le_of_length_le (le_max_left _ _) j
          have hwt : LusztigFree.weight w = LusztigFree.weight (W b) := by
            by_contra hne
            have h1 := h.smul_vector_mem_X_smul hb n
            rw [sub_smul] at h1
            have h2 := mem_smul_crystalLattice_of_sub_mem C n hne
              (smul_vector_mem_weightSpace C n (LusztigAlgebraB.mono_mem_weightSpace C w))
              (smul_vector_mem_weightSpace C n (LusztigAlgebraB.mono_mem_weightSpace C (W b))) h1
            exact hc (h.mem_X_smul_crystalLattice_of_smul_vector_mem
              (LusztigAlgebraB.mono_mem_weightSpace C w) hn h2)
          have h3 : LusztigAlgebraB.mono C w - LusztigAlgebraB.mono C (W b) ∈
              (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.latticePart C ξ :=
            h.mem_X_smul_latticePart_of_smul_vector_mem
              (sub_mem (hw' ▸ LusztigAlgebraB.mono_mem_weightSpace C w)
                (hw' ▸ hwt ▸ LusztigAlgebraB.mono_mem_weightSpace C (W b)))
              (n := n) (fun j => hw' ▸ hn j) (h.smul_vector_mem_X_smul hb n)
          have h4 := Submodule.add_mem_sup
            (Submodule.subset_span (s := Set.range fun b : LusztigAlgebraB.crystalImage C =>
              LusztigAlgebraB.mono C (W b)) ⟨b, rfl⟩) h3
          rwa [add_sub_cancel] at h4
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      exact key _ (LusztigAlgebraB.mono_mem_latticePart C w)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨b, rfl⟩
      exact LusztigAlgebraB.mono_mem_crystalLattice C _
  refine ⟨_, hli.linearIndepOn_id, ?_, hL⟩
  rw [eq_top_iff, ← LusztigAlgebraB.iSup_weightSpace C]
  refine iSup_le fun ξ Q hQ => ?_
  obtain ⟨c, hc⟩ := h.exists_X_pow_smul_mem_pullbackLattice Q
  have h1 := h.mem_latticePart_of_smul_vector_mem (Submodule.smul_mem _ _ hQ)
    (n := fun j => ξ j) (fun j => le_rfl) (mem_pullbackLattice.mp hc _)
  have h2 := LusztigAlgebraB.latticePart_le_crystalLattice C ξ h1
  rw [hL] at h2
  have h3 := Submodule.span_le_restrictScalars regularAtZero (RatFunc ℚ) _ h2
  have h4 := Submodule.smul_mem _ ((RatFunc.X : RatFunc ℚ) ^ c)⁻¹ h3
  rwa [inv_smul_smul₀ (pow_ne_zero _ RatFunc.X_ne_zero)] at h4

/-- **The crystal basis of the negative part.**  If every `(L(λ), B(λ))` is a crystal basis of
`V(λ)` and the projections `V(λ + μ) → V(λ)` are compatible with Kashiwara's operators modulo
`q`, then `(L(∞), B(∞))` is a crystal basis of the negative part `f`. -/
theorem LoopOutput.isCrystalBasis (h : LoopOutput C) :
    Crystal.IsCrystalBasis (fun _ : Unit => (⊤ : Submodule (RatFunc ℚ) (LusztigAlgebraB C)))
      (LusztigAlgebraB.kashiwaraE C) (LusztigAlgebraB.kashiwaraF C)
      (LusztigAlgebraB.crystalLattice C) (LusztigAlgebraB.crystalImage C) where
  lattice := h.lattice
  basis_indep := h.basis_indep
  basis_span := fun _ hx =>
    Crystal.mk_mem_span_monomialResidues (LusztigAlgebraB.kashiwaraF C) 1 hx
  basis_mem := by
    rintro b ⟨-, l, rfl⟩
    exact ⟨(), _, LusztigAlgebraB.mono_mem_crystalLattice C l, trivial, rfl⟩
  weight_sum := by
    rw [iSup_const, Submodule.restrictScalars_top, inf_top_eq]
  stable_e := fun i _ hx => h.kashiwaraE_mem_crystalLattice i hx
  stable_f := fun i _ hx => LusztigAlgebraB.kashiwaraF_mem_crystalLattice C i hx
  e_basis := fun i _ _ hb => h.e_basis i hb
  f_basis := fun i _ _ hb => LusztigAlgebraB.f_basis C i hb
  f_eq_iff := fun i _ _ _ _ hbx hby => h.f_eq_iff i hbx hby

/-! ### The maps `L(∞) → L(λ)` and `B(∞) → B(λ) ∪ {0}` -/

/-- `L(λ)` is the image of `L(∞)` under `P ↦ P • v_λ`. -/
theorem LoopOutput.mem_crystalLattice_iff (h : LoopOutput C) (n : I → ℕ)
    (y : IntegrableModule.RootForm C n) :
    y ∈ crystalLattice C n ↔ ∃ P ∈ LusztigAlgebraB.crystalLattice C, P • vector C n = y := by
  constructor
  · intro hy
    have hle : crystalLattice C n ≤ (LusztigAlgebraB.crystalLattice C).map
        ((toVector C n).restrictScalars regularAtZero) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨w, rfl⟩
      obtain ⟨x, hx, hxw⟩ := h.exists_proj_eq n (fun j => LusztigFree.weight w j)
        (mono_mem_latticePart C n w)
      obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_weightSpace C _ hx.2
      rw [weightProj_smul_vector] at hxw
      have hPL := h.mem_latticePart_of_smul_vector_mem hP
        (n := n + fun j => LusztigFree.weight w j) (fun j => Nat.le_add_left _ _) hx.1
      exact ⟨P, LusztigAlgebraB.latticePart_le_crystalLattice C _ hPL, hxw⟩
    obtain ⟨P, hP, hPy⟩ := hle hy
    exact ⟨P, hP, hPy⟩
  · rintro ⟨P, hP, rfl⟩
    exact h.smul_vector_mem hP n

/-- If `P` is congruent to the monomial of `w` modulo `q L(∞)`, then `P • v_λ` is congruent to
the monomial of `w` modulo `q L(λ)`. -/
theorem LoopOutput.smul_vector_sub_mono_mem (h : LoopOutput C) (n : I → ℕ)
    {P : LusztigAlgebraB C} {w : List I}
    (hPw : P - LusztigAlgebraB.mono C w ∈
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) :
    P • vector C n - mono C n w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  have h1 := h.smul_vector_mem_X_smul hPw n
  rw [sub_smul] at h1
  have h2 := add_mem h1 (h.mono_smul_vector_sub_mem n w)
  rwa [sub_add_sub_cancel] at h2

/-- The map `P ↦ P • v_λ` sends `B(∞)` into `B(λ) ∪ {0}`. -/
theorem LoopOutput.mk_smul_vector_mem_or (h : LoopOutput C) (n : I → ℕ) {P : LusztigAlgebraB C}
    (hb : (Submodule.Quotient.mk P : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)
        ∈ LusztigAlgebraB.crystalImage C) :
    (Submodule.Quotient.mk (P • vector C n) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
        crystalImage C n ∨
      (Submodule.Quotient.mk (P • vector C n) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0 := by
  obtain ⟨-, w, hPw⟩ := (LusztigAlgebraB.mk_mem_crystalImage_iff C).mp hb
  by_cases hz : P • vector C n ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
  · exact Or.inr ((Submodule.Quotient.mk_eq_zero _).mpr hz)
  · exact Or.inl (mk_mem_crystalImage_iff.mpr ⟨hz, w, h.smul_vector_sub_mono_mem n hPw⟩)

/-- Every member of `B(λ)` is the image of a member of `B(∞)`. -/
theorem LoopOutput.exists_mk_smul_vector_eq (h : LoopOutput C) (n : I → ℕ)
    {b : IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n}
    (hb : b ∈ crystalImage C n) :
    ∃ P ∈ LusztigAlgebraB.crystalLattice C,
      (Submodule.Quotient.mk P : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈
          LusztigAlgebraB.crystalImage C ∧
        Submodule.Quotient.mk (P • vector C n) = b := by
  obtain ⟨hb0, w, rfl⟩ := hb
  refine ⟨LusztigAlgebraB.mono C w, LusztigAlgebraB.mono_mem_crystalLattice C w, ?_, ?_⟩
  · refine (LusztigAlgebraB.mk_mem_crystalImage_iff C).mpr
      ⟨fun hc => hb0 ?_, w, by rw [sub_self]; exact zero_mem _⟩
    rw [Submodule.Quotient.mk_eq_zero]
    have h1 := h.smul_vector_mem_X_smul hc n
    have h2 := sub_mem h1 (h.mono_smul_vector_sub_mem n w)
    rwa [sub_sub_cancel] at h2
  · exact (Submodule.Quotient.eq _).mpr (h.mono_smul_vector_sub_mem n w)

variable (C) in
/-- The class of `θ_i^(⟨h_i, λ⟩ + 1)` is a member of `B(∞)` that is sent to `0` in `V(λ)`. -/
theorem exists_mk_smul_vector_eq_zero (n : I → ℕ) (i : I) :
    ∃ P ∈ LusztigAlgebraB.crystalLattice C,
      (Submodule.Quotient.mk P : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈
          LusztigAlgebraB.crystalImage C ∧
        (Submodule.Quotient.mk (P • vector C n) :
          IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0 := by
  refine ⟨_, LusztigAlgebraB.dividedPower_theta_mem_monomialSpan C i (n i + 1),
    LusztigAlgebraB.mk_dividedPower_theta_mem_monomialResidues C i (n i + 1), ?_⟩
  rw [dividedPower_theta_smul_vector_eq_zero C n i (Nat.lt_succ_self _),
    Submodule.Quotient.mk_zero]

/-- A member of `B(∞)` is sent to `0` in `V(λ)` only if `I` is not empty: for the empty index
set `B(∞)` is the class of `1` alone, which is sent to the class of `v_λ`. -/
theorem LoopOutput.nonempty_of_mk_smul_vector_eq_zero (h : LoopOutput C) (n : I → ℕ)
    {P : LusztigAlgebraB C}
    (hb : (Submodule.Quotient.mk P : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈ LusztigAlgebraB.crystalImage C)
    (h0 : (Submodule.Quotient.mk (P • vector C n) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0) :
    Nonempty I := by
  by_contra hI
  rw [not_nonempty_iff] at hI
  obtain ⟨-, w, hPw⟩ := (LusztigAlgebraB.mk_mem_crystalImage_iff C).mp hb
  obtain rfl : w = [] := by
    cases w with
    | nil => rfl
    | cons a _ => exact isEmptyElim a
  have h1 := h.smul_vector_sub_mono_mem n hPw
  rw [Submodule.Quotient.mk_eq_zero] at h0
  have h2 := sub_mem h0 h1
  rw [sub_sub_cancel, mono_nil] at h2
  exact vector_not_mem_smul_crystalLattice C n h2

/-- For a word `w` whose monomial in `V(λ)` is not in `q L(λ)`, the map `P ↦ P • v_λ` commutes
with `ẽ_i` on the monomial of `w`, modulo `q L(λ)`. -/
theorem LoopOutput.kashiwaraE_mono_smul_vector_sub_mem (h : LoopOutput C) (n : I → ℕ) (i : I)
    {w : List I} (hw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    LusztigAlgebraB.kashiwaraE C i (LusztigAlgebraB.mono C w) • vector C n -
        kashiwaraE C n i (mono C n w) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨N, hN⟩ := h.exists_forall_sub_mem i (LusztigAlgebraB.mono C w)
  have h1 := (hN (n + fun _ => N) (Nat.le_add_left N (n i))).2
  have h2 := h.kashiwaraE_mem_X_smul_module (n + fun _ => N) i
    (h.mono_smul_vector_sub_mem (n + fun _ => N) w)
  rw [map_sub] at h2
  have h3 := add_mem h1 h2
  rw [sub_add_sub_cancel] at h3
  have h4 := h.proj_mem_X_smul n (fun _ => N) h3
  rw [map_sub, weightProj_smul_vector] at h4
  have h5 := add_mem h4 (h.proj_raise n (fun _ => N) i w hw)
  rwa [sub_add_sub_cancel] at h5

/-- The map `B(∞) → B(λ) ∪ {0}` commutes with `ẽ_i` on the members with nonzero image. -/
theorem LoopOutput.mk_kashiwaraE_smul_vector (h : LoopOutput C) (n : I → ℕ) (i : I)
    {P : LusztigAlgebraB C}
    (hb : (Submodule.Quotient.mk P : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈ LusztigAlgebraB.crystalImage C)
    (h0 : (Submodule.Quotient.mk (P • vector C n) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ≠ 0) :
    (Submodule.Quotient.mk (kashiwaraE C n i (P • vector C n)) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
      Submodule.Quotient.mk (LusztigAlgebraB.kashiwaraE C i P • vector C n) := by
  obtain ⟨-, w, hPw⟩ := (LusztigAlgebraB.mk_mem_crystalImage_iff C).mp hb
  have hPm := h.smul_vector_sub_mono_mem n hPw
  have hw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    intro hc
    apply h0
    rw [Submodule.Quotient.mk_eq_zero]
    have h1 := add_mem hPm hc
    rwa [sub_add_cancel] at h1
  rw [Submodule.Quotient.eq]
  have a1 := h.kashiwaraE_mem_X_smul_module n i hPm
  rw [map_sub] at a1
  have a2 := h.kashiwaraE_mono_smul_vector_sub_mem n i hw
  have a3 := h.smul_vector_mem_X_smul (h.kashiwaraE_mem_X_smul i hPw) n
  rw [map_sub, sub_smul] at a3
  have a4 := sub_mem (sub_mem a1 a2) a3
  convert a4 using 1
  abel

/-- Two words whose monomials in `V(λ)` are congruent modulo `q L(λ)`, and not in `q L(λ)`, have
congruent monomials in `f` modulo `q L(∞)`. -/
theorem LoopOutput.mono_sub_mem_of_mono_sub_mem (h : LoopOutput C) (n : I → ℕ) :
    ∀ w w' : List I, mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      mono C n w - mono C n w' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      LusztigAlgebraB.mono C w - LusztigAlgebraB.mono C w' ∈
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
  intro w
  induction w with
  | nil =>
    intro w' hw hww'
    have hwt : LusztigFree.weight w' = 0 := by
      by_contra hne
      refine hw (mem_smul_crystalLattice_of_sub_mem C n (Ne.symm hne) ?_
        (mono_mem_weightSpace C n w') hww')
      have h1 := mono_mem_weightSpace C n ([] : List I)
      rwa [LusztigFree.weight_nil] at h1
    have hw' : w' = [] := by
      cases w' with
      | nil => rfl
      | cons j u =>
        exfalso
        have h1 := DFunLike.congr_fun hwt j
        rw [LusztigFree.weight_cons, Finsupp.add_apply, Finsupp.single_eq_same] at h1
        simp at h1
    subst hw'
    rw [sub_self]
    exact zero_mem _
  | cons i u ih =>
    intro w' hw hww'
    rw [mono_cons] at hw hww'
    have hu : mono C n u ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
      fun hc => hw (kashiwaraF_mem_X_smul C n i hc)
    have hbu : (Submodule.Quotient.mk (mono C n u) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
          crystalImage C n :=
      mk_mem_crystalImage_iff.mpr ⟨hu, u, by rw [sub_self]; exact zero_mem _⟩
    have hbw : (Submodule.Quotient.mk (kashiwaraF C n i (mono C n u)) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
          crystalImage C n :=
      mk_mem_crystalImage_iff.mpr ⟨hw, i :: u, by rw [mono_cons, sub_self]; exact zero_mem _⟩
    have h1 : kashiwaraE C n i (kashiwaraF C n i (mono C n u)) - mono C n u ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
      (Submodule.Quotient.eq _).mp (((h.basis n).f_eq_iff i _ (mono_mem_crystalLattice C n u) _
        (kashiwaraF_mem_crystalLattice C n i (mono_mem_crystalLattice C n u)) hbu hbw).mp rfl)
    have hw'0 : mono C n w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
      intro hc
      have h2 := add_mem hww' hc
      rw [sub_add_cancel] at h2
      exact hw h2
    have h2 := h.kashiwaraE_mono_smul_vector_sub_mem n i hw'0
    have h3 := h.kashiwaraE_mem_X_smul_module n i hww'
    rw [map_sub] at h3
    have h4 : LusztigAlgebraB.kashiwaraE C i (LusztigAlgebraB.mono C w') • vector C n -
        mono C n u ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
      have h5 := add_mem (sub_mem h2 h3) h1
      convert h5 using 1
      abel
    rcases h.kashiwaraE_mono i w' with h5 | ⟨u', h5⟩
    · exfalso
      have h6 := h.smul_vector_mem_X_smul h5 n
      have h7 := sub_mem h6 h4
      rw [sub_sub_cancel] at h7
      exact hu h7
    · have h6 := h.smul_vector_sub_mono_mem n h5
      have h7 : mono C n u - mono C n u' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
        have h8 := sub_mem h6 h4
        rwa [sub_sub_sub_cancel_left] at h8
      have h8 := ih u' hu h7
      have hMu : LusztigAlgebraB.mono C u ∉
          (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
        intro hc
        have a := h.smul_vector_mem_X_smul hc n
        have b := sub_mem a (h.mono_smul_vector_sub_mem n u)
        rw [sub_sub_cancel] at b
        exact hu b
      have hMu' : LusztigAlgebraB.mono C u' ∉
          (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
        intro hc
        have a := add_mem h8 hc
        rw [sub_add_cancel] at a
        exact hMu a
      have hMw' : LusztigAlgebraB.mono C w' ∉
          (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
        intro hc
        have a := h.smul_vector_mem_X_smul hc n
        have b := sub_mem a (h.mono_smul_vector_sub_mem n w')
        rw [sub_sub_cancel] at b
        exact hw'0 b
      have h9 := h.kashiwaraF_mono_sub_mem i hMu' hMw' h5
      have h10 := LusztigAlgebraB.kashiwaraF_mem_X_smul C i h8
      rw [map_sub] at h10
      rw [LusztigAlgebraB.mono_cons]
      have h11 := add_mem h10 h9
      rwa [sub_add_sub_cancel] at h11

/-- Two members of `B(∞)` with the same nonzero image in `B(λ)` are equal. -/
theorem LoopOutput.mk_eq_of_mk_smul_vector_eq (h : LoopOutput C) (n : I → ℕ)
    {P P' : LusztigAlgebraB C}
    (hb : (Submodule.Quotient.mk P : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈ LusztigAlgebraB.crystalImage C)
    (hb' : (Submodule.Quotient.mk P' : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) ∈ LusztigAlgebraB.crystalImage C)
    (h0 : (Submodule.Quotient.mk (P • vector C n) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ≠ 0)
    (he : (Submodule.Quotient.mk (P • vector C n) :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
        Submodule.Quotient.mk (P' • vector C n)) :
    (Submodule.Quotient.mk P : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) = Submodule.Quotient.mk P' := by
  obtain ⟨-, w, hPw⟩ := (LusztigAlgebraB.mk_mem_crystalImage_iff C).mp hb
  obtain ⟨-, w', hPw'⟩ := (LusztigAlgebraB.mk_mem_crystalImage_iff C).mp hb'
  have a1 := h.smul_vector_sub_mono_mem n hPw
  have a2 := h.smul_vector_sub_mono_mem n hPw'
  have a3 := (Submodule.Quotient.eq _).mp he
  have hw : mono C n w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    intro hc
    apply h0
    rw [Submodule.Quotient.mk_eq_zero]
    have h1 := add_mem a1 hc
    rwa [sub_add_cancel] at h1
  have a4 : mono C n w - mono C n w' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    have h1 := add_mem (sub_mem a3 a1) a2
    convert h1 using 1
    abel
  have a5 := h.mono_sub_mem_of_mono_sub_mem n w w' hw a4
  rw [Submodule.Quotient.eq]
  have a6 := add_mem (sub_mem hPw hPw') a5
  convert a6 using 1
  abel

/-- **Kashiwara's theorem, from the results on the modules.**  If every `(L(λ), B(λ))` is a
crystal basis of `V(λ)` and the projections `V(λ + μ) → V(λ)` are compatible with Kashiwara's
operators modulo `q`, then: `(L(∞), B(∞))` is the unique crystal basis of the negative part
with `L(∞) ∩ f_0 = A₀ 1` and the class of `1` in `B(∞)`; `(L(λ), B(λ))` is the unique crystal
basis of `V(λ)` with `L(λ) ∩ V(λ)_λ = A₀ v_λ` and the class of `v_λ` in `B(λ)`; the map
`P ↦ P • v_λ` sends `L(∞)` onto `L(λ)`, commutes with `f̃_i` modulo `q L(λ)`, and induces a map
`B(∞) → B(λ) ∪ {0}` that is onto `B(λ)`, sends some member to `0` exactly when `I` is not
empty, is injective on the members with nonzero image and commutes with `ẽ_i` on these members. -/
theorem LoopOutput.crystal_basis_existence_uniqueness (h : LoopOutput C) :
    Crystal.IsCrystalBasis (fun _ : Unit => (⊤ : Submodule (RatFunc ℚ) (LusztigAlgebraB C)))
        (LusztigAlgebraB.kashiwaraE C) (LusztigAlgebraB.kashiwaraF C)
        (LusztigAlgebraB.crystalLattice C) (LusztigAlgebraB.crystalImage C) ∧
      (∀ (L : Submodule Crystal.regularAtZero (LusztigAlgebraB C))
          (B : Set (LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • L)),
        Crystal.IsCrystalBasis (fun _ : Unit => (⊤ : Submodule (RatFunc ℚ) (LusztigAlgebraB C)))
            (LusztigAlgebraB.kashiwaraE C) (LusztigAlgebraB.kashiwaraF C) L B →
          (∀ x : LusztigAlgebraB C, x ∈ L ∧ x ∈ LusztigAlgebraB.weightSpace C 0 ↔
            x ∈ Submodule.span Crystal.regularAtZero {(1 : LusztigAlgebraB C)}) →
          Submodule.Quotient.mk (1 : LusztigAlgebraB C) ∈ B →
          L = LusztigAlgebraB.crystalLattice C ∧
            ∀ x : LusztigAlgebraB C, Submodule.Quotient.mk x ∈ B ↔
              Submodule.Quotient.mk x ∈ LusztigAlgebraB.crystalImage C) ∧
      ∀ n : I → ℕ,
        Crystal.IsCrystalBasis (IntegrableModule.RootForm.weightSpace C n)
            (IntegrableModule.RootForm.kashiwaraE C n) (IntegrableModule.RootForm.kashiwaraF C n)
            (IntegrableModule.RootForm.crystalLattice C n) (IntegrableModule.RootForm.crystalImage C n) ∧
          (∀ (L : Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n))
              (B : Set (IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • L)),
            Crystal.IsCrystalBasis (IntegrableModule.RootForm.weightSpace C n)
                (IntegrableModule.RootForm.kashiwaraE C n) (IntegrableModule.RootForm.kashiwaraF C n) L B →
              (∀ x : IntegrableModule.RootForm C n, x ∈ L ∧ x ∈ IntegrableModule.RootForm.weightSpace C n 0 ↔
                x ∈ Submodule.span Crystal.regularAtZero {IntegrableModule.RootForm.vector C n}) →
              Submodule.Quotient.mk (IntegrableModule.RootForm.vector C n) ∈ B →
              L = IntegrableModule.RootForm.crystalLattice C n ∧
                ∀ x : IntegrableModule.RootForm C n, Submodule.Quotient.mk x ∈ B ↔
                  Submodule.Quotient.mk x ∈ IntegrableModule.RootForm.crystalImage C n) ∧
          (∀ y : IntegrableModule.RootForm C n, y ∈ IntegrableModule.RootForm.crystalLattice C n ↔
            ∃ P ∈ LusztigAlgebraB.crystalLattice C, P • IntegrableModule.RootForm.vector C n = y) ∧
          (∀ (i : I), ∀ P ∈ LusztigAlgebraB.crystalLattice C,
            LusztigAlgebraB.kashiwaraF C i P • IntegrableModule.RootForm.vector C n -
                IntegrableModule.RootForm.kashiwaraF C n i (P • IntegrableModule.RootForm.vector C n) ∈
              (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) ∧
          (∀ P ∈ LusztigAlgebraB.crystalLattice C,
            Submodule.Quotient.mk P ∈ LusztigAlgebraB.crystalImage C →
              Submodule.Quotient.mk (P • IntegrableModule.RootForm.vector C n) ∈
                  IntegrableModule.RootForm.crystalImage C n ∨
                (Submodule.Quotient.mk (P • IntegrableModule.RootForm.vector C n) :
                  IntegrableModule.RootForm C n ⧸
                    (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) = 0) ∧
          (∀ b ∈ IntegrableModule.RootForm.crystalImage C n, ∃ P ∈ LusztigAlgebraB.crystalLattice C,
            Submodule.Quotient.mk P ∈ LusztigAlgebraB.crystalImage C ∧
              Submodule.Quotient.mk (P • IntegrableModule.RootForm.vector C n) = b) ∧
          ((∃ P ∈ LusztigAlgebraB.crystalLattice C,
            Submodule.Quotient.mk P ∈ LusztigAlgebraB.crystalImage C ∧
              (Submodule.Quotient.mk (P • IntegrableModule.RootForm.vector C n) :
                IntegrableModule.RootForm C n ⧸
                  (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) = 0) ↔
            Nonempty I) ∧
          (∀ P ∈ LusztigAlgebraB.crystalLattice C, ∀ P' ∈ LusztigAlgebraB.crystalLattice C,
            Submodule.Quotient.mk P ∈ LusztigAlgebraB.crystalImage C →
            Submodule.Quotient.mk P' ∈ LusztigAlgebraB.crystalImage C →
            (Submodule.Quotient.mk (P • IntegrableModule.RootForm.vector C n) :
              IntegrableModule.RootForm C n ⧸
                (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) ≠ 0 →
            (Submodule.Quotient.mk (P • IntegrableModule.RootForm.vector C n) :
              IntegrableModule.RootForm C n ⧸
                (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) =
              Submodule.Quotient.mk (P' • IntegrableModule.RootForm.vector C n) →
            (Submodule.Quotient.mk P :
              LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) =
              Submodule.Quotient.mk P') ∧
          ∀ (i : I), ∀ P ∈ LusztigAlgebraB.crystalLattice C,
            Submodule.Quotient.mk P ∈ LusztigAlgebraB.crystalImage C →
            (Submodule.Quotient.mk (P • IntegrableModule.RootForm.vector C n) :
              IntegrableModule.RootForm C n ⧸
                (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) ≠ 0 →
            (Submodule.Quotient.mk
                (IntegrableModule.RootForm.kashiwaraE C n i (P • IntegrableModule.RootForm.vector C n)) :
              IntegrableModule.RootForm C n ⧸
                (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n) =
              Submodule.Quotient.mk
                (LusztigAlgebraB.kashiwaraE C i P • IntegrableModule.RootForm.vector C n) :=
  ⟨h.isCrystalBasis,
    fun _ _ hLB hL0 hB => LusztigAlgebraB.eq_crystalLattice_of_isCrystalBasis C h.isCrystalBasis
      hLB ((hL0 1).mpr (Submodule.subset_span rfl)).1 hB,
    fun n => ⟨h.basis n,
      fun _ _ hLB hL0 hB => eq_crystalLattice_of_isCrystalBasis C n (h.basis n) hLB
        ((hL0 (vector C n)).mpr (Submodule.subset_span rfl)).1 hB,
      h.mem_crystalLattice_iff n,
      fun i _ hP => h.kashiwaraF_smul_vector_sub_mem i (h.crystalLattice_le_pullbackLattice hP) n,
      fun _ _ hb => h.mk_smul_vector_mem_or n hb,
      fun _ hb => h.exists_mk_smul_vector_eq n hb,
      ⟨fun ⟨_, _, hb, h0⟩ => h.nonempty_of_mk_smul_vector_eq_zero n hb h0,
        fun ⟨i⟩ => exists_mk_smul_vector_eq_zero C n i⟩,
      fun _ _ _ _ hb hb' h0 he => h.mk_eq_of_mk_smul_vector_eq n hb hb' h0 he,
      fun i _ _ hb h0 => h.mk_kashiwaraE_smul_vector n i hb h0⟩⟩

end IntegrableModule.RootForm

end QuantumGroup
