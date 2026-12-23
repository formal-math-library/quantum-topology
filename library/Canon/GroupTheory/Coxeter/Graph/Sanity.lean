import Canon.GroupTheory.Coxeter.Graph
import Mathlib.GroupTheory.SpecificGroups.Dihedral

open scoped Pointwise

namespace CoxeterSystem.GraphSanity

open CoxeterMatrix DihedralGroup

/-- In the infinite dihedral group the two vertices are joined (`m = ∞`).
Catalogue: rt-def-coxeter-graph. -/
theorem graph_infiniteDihedral_adj : CoxeterMatrix.infiniteDihedral.graph.Adj 0 1 := by
  simp [CoxeterMatrix.infiniteDihedral]

/-- The Coxeter graph of `A₁ × A₁` (`m = 2`) has no edge.
Catalogue: rt-def-coxeter-graph. -/
theorem graph_dihedral_two_eq_bot : (CoxeterMatrix.dihedral 2 le_rfl).graph = ⊥ := by
  ext i j
  by_cases h : i = j
  · simp [h]
  · simp [CoxeterMatrix.dihedral, h]

/-- The full subgraph `[I]` is Mathlib's induced subgraph of the Coxeter graph on `I`.
Catalogue: rt-def-coxeter-graph. -/
theorem fullSubgraph_eq_induce {B : Type*} (M : CoxeterMatrix B) (I : Set B) :
    M.fullSubgraph I = M.graph.induce I := by
  ext i j
  simp [CoxeterMatrix.fullSubgraph, CoxeterMatrix.restrict, Subtype.ext_iff]

/-- `A₃` is irreducible: its Coxeter graph `0 – 1 – 2` is connected.
Catalogue: rt-def-irreducible-coxeter-group-coxeter-graph. -/
theorem isIrreducible_A_three : (CoxeterMatrix.A 3).IsIrreducible := by
  rw [CoxeterMatrix.IsIrreducible, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Adj.reachable (by simp [CoxeterMatrix.A])
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (by simp [CoxeterMatrix.A])

/-- The trivial Coxeter system (`S = ∅`) is not irreducible.
Catalogue: rt-def-irreducible-coxeter-group-coxeter-graph. -/
theorem not_isIrreducible_A_zero : ¬ (CoxeterMatrix.A 0).IsIrreducible :=
  fun h ↦ h.nonempty.elim fun v ↦ v.elim0

/-- `A₁ × A₁` is not irreducible.
Catalogue: rt-def-irreducible-coxeter-group-coxeter-graph. -/
theorem not_isIrreducible_dihedral_two : ¬ (CoxeterMatrix.dihedral 2 le_rfl).IsIrreducible := by
  intro h
  have h01 := h.preconnected 0 1
  rw [graph_dihedral_two_eq_bot, SimpleGraph.reachable_bot] at h01
  exact absurd h01 (by decide)

/-- `H₃` (an entry `5`) is not integral, since `4 cos²(π/5) ∉ ℕ`.
Catalogue: rt-def-integral-coxeter-group. -/
theorem not_isIntegral_H₃ : ¬ CoxeterMatrix.H₃.IsIntegral := by
  intro h
  have e : CoxeterMatrix.H₃.entryENat 1 2 = 5 := by
    simp [CoxeterMatrix.entryENat, show CoxeterMatrix.H₃ 1 2 = 5 by decide]
  have h12 := h 1 2 (by decide)
  rw [e] at h12
  norm_num at h12

/-- The infinite dihedral group (`m = ∞`) is integral.
Catalogue: rt-def-integral-coxeter-group. -/
theorem isIntegral_infiniteDihedral : CoxeterMatrix.infiniteDihedral.IsIntegral := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.entryENat, CoxeterMatrix.infiniteDihedral]

/-- `G₂` (`m = 6`) is integral.
Catalogue: rt-def-integral-coxeter-group. -/
theorem isIntegral_G₂ : CoxeterMatrix.G₂.IsIntegral := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.entryENat, CoxeterMatrix.G₂]

/-- The infinite dihedral group is right-angled.
Catalogue: rt-def-right-angled-coxeter-group. -/
theorem isRightAngled_infiniteDihedral : CoxeterMatrix.infiniteDihedral.IsRightAngled := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.entryENat, CoxeterMatrix.infiniteDihedral]

/-- `A₁ × A₁` is right-angled.
Catalogue: rt-def-right-angled-coxeter-group. -/
theorem isRightAngled_dihedral_two : (CoxeterMatrix.dihedral 2 le_rfl).IsRightAngled := by
  intro i j hij
  simp [CoxeterMatrix.entryENat, CoxeterMatrix.dihedral, hij]

/-- `A₃` (an entry `3`) is not right-angled.
Catalogue: rt-def-right-angled-coxeter-group. -/
theorem not_isRightAngled_A_three : ¬ (CoxeterMatrix.A 3).IsRightAngled := by
  intro h
  have h01 := h 0 1 (by decide)
  norm_num [CoxeterMatrix.entryENat, CoxeterMatrix.A] at h01

/-- The infinite dihedral group (`m = ∞ ≥ 4`) is extra-large.
Catalogue: rt-def-extra-large-coxeter-group. -/
theorem isExtraLarge_infiniteDihedral : CoxeterMatrix.infiniteDihedral.IsExtraLarge := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [CoxeterMatrix.entryENat, CoxeterMatrix.infiniteDihedral]

/-- `I₂(4)` (`m = 4`) is extra-large.
Catalogue: rt-def-extra-large-coxeter-group. -/
theorem isExtraLarge_dihedral_four : (CoxeterMatrix.dihedral 4 (by norm_num)).IsExtraLarge := by
  intro i j hij
  simp [CoxeterMatrix.entryENat, CoxeterMatrix.dihedral, hij]

/-- `A₃` (an entry `3`) is not extra-large.
Catalogue: rt-def-extra-large-coxeter-group. -/
theorem not_isExtraLarge_A_three : ¬ (CoxeterMatrix.A 3).IsExtraLarge := by
  intro h
  have h01 := h 0 1 (by decide)
  norm_num [CoxeterMatrix.entryENat, CoxeterMatrix.A] at h01

section Flip

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A 3) W)

/-- The endomorphism of `W(A₃)` induced by the diagram flip `s_i ↦ s_{2-i}`. -/
def flipHom : W →* W :=
  cs.lift ⟨fun i ↦ cs.simple i.rev, fun i i' ↦ by
    have h : CoxeterMatrix.A 3 i i' = CoxeterMatrix.A 3 i.rev i'.rev := by
      fin_cases i <;> fin_cases i' <;> decide
    rw [h]; exact cs.simple_mul_simple_pow _ _⟩

/-- The diagram flip on simple reflections. -/
theorem flipHom_simple (i : Fin 3) : flipHom cs (cs.simple i) = cs.simple i.rev :=
  cs.lift_apply_simple _ i

/-- The diagram flip is an involution. -/
theorem flipHom_comp : (flipHom cs).comp (flipHom cs) = MonoidHom.id W :=
  cs.ext_simple fun i ↦ by simp [flipHom_simple]

/-- The diagram flip of `A₃` as an automorphism of `W`. -/
def diagramFlip : MulAut W :=
  (flipHom cs).toMulEquiv (flipHom cs) (flipHom_comp cs) (flipHom_comp cs)

/-- The diagram flip of `A₃` lies in `A_W`.
Catalogue: rt-def-diagram-automorphism-group-coxeter-group. -/
theorem diagramFlip_mem_diagramAutGroup : diagramFlip cs ∈ cs.diagramAutGroup := by
  rw [CoxeterSystem.diagramAutGroup, MulAction.mem_stabilizer_iff, Set.smul_set_range]
  have h : (fun i ↦ diagramFlip cs • cs.simple i) = cs.simple ∘ Fin.rev :=
    funext fun i ↦ flipHom_simple cs i
  rw [h, Fin.rev_surjective.range_comp]

end Flip

/-- The map from a Coxeter system of type `U₂` to `DihedralGroup 3`, `s₀ ↦ sr 0`, `s₁ ↦ sr 1`. -/
def toD3 {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.infiniteDihedral W) :
    W →* DihedralGroup 3 :=
  cs.lift ⟨![sr 0, sr 1], by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [CoxeterMatrix.infiniteDihedral, sr_mul_sr]⟩

/-- `toD3` on simple reflections. -/
theorem toD3_simple {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.infiniteDihedral W)
    (i : Fin 2) : toD3 cs (cs.simple i) = ![sr 0, sr 1] i :=
  cs.lift_apply_simple _ i

/-- Conjugation by `s₀` in the infinite dihedral group does not preserve `S`, so is not in `A_W`.
Catalogue: rt-def-diagram-automorphism-group-coxeter-group. -/
theorem conj_simple_notMem_diagramAutGroup {W : Type*} [Group W]
    (cs : CoxeterSystem CoxeterMatrix.infiniteDihedral W) :
    MulAut.conj (cs.simple 0) ∉ cs.diagramAutGroup := by
  intro h
  rw [CoxeterSystem.diagramAutGroup, MulAction.mem_stabilizer_iff] at h
  have hmem : MulAut.conj (cs.simple 0) • cs.simple 1 ∈ Set.range cs.simple := by
    rw [← h]; exact Set.smul_mem_smul_set ⟨1, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  have h2 := congrArg (toD3 cs) hj
  simp only [MulAut.smul_def, MulAut.conj_apply, map_mul, map_inv, toD3_simple] at h2
  fin_cases j <;> revert h2 <;> decide

/-- `maxEntry I I'` is the largest entry on `I × I'`: an upper bound attained at some entry.
Catalogue: rt-def-coxeter-matrix-like-integer-m-i-i. -/
theorem maxEntry_eq {B : Type*} (M : CoxeterMatrix B) (I I' : Set B) (v : ℕ∞)
    (hle : ∀ i ∈ I, ∀ i' ∈ I', M.entryENat i i' ≤ v)
    (hv : ∃ i ∈ I, ∃ i' ∈ I', M.entryENat i i' = v) : M.maxEntry I I' = v := by
  refine le_antisymm (iSup₂_le fun i hi ↦ iSup₂_le fun i' hi' ↦ hle i hi i' hi') ?_
  obtain ⟨i, hi, i', hi', h⟩ := hv
  rw [← h]
  exact le_iSup₂_of_le i hi (le_iSup₂_of_le i' hi' le_rfl)

/-- `M_{I,I} = 1`.
Catalogue: rt-def-coxeter-matrix-like-integer-m-i-i. -/
theorem foldedEntry_self {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (I : Set B) : cs.foldedEntry I I = 1 := by
  simp [CoxeterSystem.foldedEntry]

/-- Folding `A₃` by its flip: `M_{{0,2},{1}} = 4` (`µ = 3`, `p = 2`), giving `B₂`.
Catalogue: rt-def-coxeter-matrix-like-integer-m-i-i. -/
theorem foldedEntry_A_three {W : Type*} [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.A 3) W) : cs.foldedEntry {0, 2} {1} = 4 := by
  have hm : (CoxeterMatrix.A 3).maxEntry {0, 2} {0, 2} = 2 := maxEntry_eq _ _ _ _ (by
      intro i hi i' hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
        simp [CoxeterMatrix.entryENat, CoxeterMatrix.A])
    ⟨0, by simp, 2, by simp, by simp [CoxeterMatrix.entryENat, CoxeterMatrix.A]⟩
  have hm' : (CoxeterMatrix.A 3).maxEntry {1} {1} = 1 := maxEntry_eq _ _ _ _ (by
      intro i hi i' hi'
      simp only [Set.mem_singleton_iff] at hi hi'
      subst hi hi'
      simp [CoxeterMatrix.entryENat, CoxeterMatrix.A])
    ⟨1, by simp, 1, by simp, by simp [CoxeterMatrix.entryENat, CoxeterMatrix.A]⟩
  have hμ : (CoxeterMatrix.A 3).maxEntry {0, 2} {1} = 3 := maxEntry_eq _ _ _ _ (by
      intro i hi i' hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
      subst hi'
      rcases hi with rfl | rfl <;> simp [CoxeterMatrix.entryENat, CoxeterMatrix.A])
    ⟨0, by simp, 1, by simp, by simp [CoxeterMatrix.entryENat, CoxeterMatrix.A]⟩
  have hne : ({0, 2} : Set (Fin 3)) ≠ {1} := by
    intro h
    have := congrArg (fun s : Set (Fin 3) ↦ (0 : Fin 3) ∈ s) h
    simp at this
  have hfin : Finite (cs.parabolicSubgroup ({0, 2} ∪ {1})) := inferInstance
  have hp : max ({0, 2} : Set (Fin 3)).ncard ({1} : Set (Fin 3)).ncard /
      min ({0, 2} : Set (Fin 3)).ncard ({1} : Set (Fin 3)).ncard = 2 := by
    rw [Set.ncard_pair (by decide), Set.ncard_singleton]
    decide
  simp only [CoxeterSystem.foldedEntry]
  rw [if_neg hne, if_neg (not_not.mpr hfin), hμ, hm, hm', hp]
  norm_num

/-- Folding `A₄` by its flip: `M_{{0,3},{1,2}} = 4` (`µ = 3`, `p = 1`, `(m, m') = (2, 3)`).
Catalogue: rt-def-coxeter-matrix-like-integer-m-i-i. -/
theorem foldedEntry_A_four {W : Type*} [Group W] [Finite W]
    (cs : CoxeterSystem (CoxeterMatrix.A 4) W) : cs.foldedEntry {0, 3} {1, 2} = 4 := by
  have hm : (CoxeterMatrix.A 4).maxEntry {0, 3} {0, 3} = 2 := maxEntry_eq _ _ _ _ (by
      intro i hi i' hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
        simp [CoxeterMatrix.entryENat, CoxeterMatrix.A])
    ⟨0, by simp, 3, by simp, by simp [CoxeterMatrix.entryENat, CoxeterMatrix.A]⟩
  have hm' : (CoxeterMatrix.A 4).maxEntry {1, 2} {1, 2} = 3 := maxEntry_eq _ _ _ _ (by
      intro i hi i' hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
        simp [CoxeterMatrix.entryENat, CoxeterMatrix.A])
    ⟨1, by simp, 2, by simp, by simp [CoxeterMatrix.entryENat, CoxeterMatrix.A]⟩
  have hμ : (CoxeterMatrix.A 4).maxEntry {0, 3} {1, 2} = 3 := maxEntry_eq _ _ _ _ (by
      intro i hi i' hi'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hi'
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;>
        simp [CoxeterMatrix.entryENat, CoxeterMatrix.A] <;> norm_num)
    ⟨0, by simp, 1, by simp, by simp [CoxeterMatrix.entryENat, CoxeterMatrix.A]⟩
  have hne : ({0, 3} : Set (Fin 4)) ≠ {1, 2} := by
    intro h
    have := congrArg (fun s : Set (Fin 4) ↦ (0 : Fin 4) ∈ s) h
    simp at this
  have hfin : Finite (cs.parabolicSubgroup ({0, 3} ∪ {1, 2})) := inferInstance
  have hp : max ({0, 3} : Set (Fin 4)).ncard ({1, 2} : Set (Fin 4)).ncard /
      min ({0, 3} : Set (Fin 4)).ncard ({1, 2} : Set (Fin 4)).ncard = 1 := by
    rw [Set.ncard_pair (by decide), Set.ncard_pair (by decide)]
    decide
  simp only [CoxeterSystem.foldedEntry]
  rw [if_neg hne, if_neg (not_not.mpr hfin), hμ, hm, hm', hp]
  norm_num

/-- In an infinite Coxeter system of type `U₂`, `M_{{0},{1}} = ∞`.
Catalogue: rt-def-coxeter-matrix-like-integer-m-i-i. -/
theorem foldedEntry_infiniteDihedral {W : Type*} [Group W] [Infinite W]
    (cs : CoxeterSystem CoxeterMatrix.infiniteDihedral W) : cs.foldedEntry {0} {1} = ⊤ := by
  have hU : ({0} ∪ {1} : Set (Fin 2)) = Set.univ := by
    ext i; fin_cases i <;> simp
  have hinf : ¬ Finite (cs.parabolicSubgroup ({0} ∪ {1})) := by
    rw [hU, CoxeterSystem.parabolicSubgroup, Set.image_univ, cs.subgroup_closure_range_simple]
    intro hf
    have : Finite W := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
    exact not_finite W
  have hne : ({0} : Set (Fin 2)) ≠ {1} := by simp
  simp only [CoxeterSystem.foldedEntry]
  rw [if_neg hne, if_pos hinf]

/-- The generators `g_I` of `W'` are involutions (`M_{I,I} = 1`).
Catalogue: rt-con-coxeter-group-w-presented-s-matrix-m. -/
theorem foldedGenerator_sq {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (τ : MulAut W) (I : cs.finiteOrbitParabolics τ) : cs.foldedGenerator τ I ^ 2 = 1 := by
  have h : (FreeGroup.of I * FreeGroup.of I) ^ (1 : ℕ) ∈ cs.foldedRelations τ :=
    ⟨I, I, 1, by simp [CoxeterSystem.foldedEntry], rfl⟩
  have h1 := PresentedGroup.one_of_mem h
  rw [pow_one, map_mul] at h1
  rw [pow_two]
  exact h1

/-- `(g_I g_{I'})^{M_{I,I'}} = 1` in `W'` whenever `M_{I,I'}` is finite.
Catalogue: rt-con-coxeter-group-w-presented-s-matrix-m. -/
theorem foldedGenerator_mul_pow {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (τ : MulAut W) (I I' : cs.finiteOrbitParabolics τ) (n : ℕ)
    (h : cs.foldedEntry I I' = n) :
    (cs.foldedGenerator τ I * cs.foldedGenerator τ I') ^ n = 1 := by
  have h1 := PresentedGroup.one_of_mem (rels := cs.foldedRelations τ) ⟨I, I', n, h, rfl⟩
  rw [map_pow, map_mul] at h1
  exact h1

/-- The generators `g_I` of `W'` are nontrivial (they have sign `-1`).
Catalogue: rt-con-coxeter-group-w-presented-s-matrix-m. -/
theorem foldedGenerator_ne_one {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (τ : MulAut W) (I : cs.finiteOrbitParabolics τ) :
    cs.foldedGenerator τ I ≠ 1 := by
  intro h
  have hrel : ∀ r ∈ cs.foldedRelations τ, FreeGroup.lift (fun _ ↦ (-1 : ℤˣ)) r = 1 := by
    rintro _ ⟨J, J', n, -, rfl⟩
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of, mul_neg, mul_one, neg_neg, one_pow]
  have h1 : PresentedGroup.toGroup hrel (PresentedGroup.of I) = 1 := by
    rw [show (PresentedGroup.of I : PresentedGroup (cs.foldedRelations τ)) = 1 from h, map_one]
  rw [PresentedGroup.toGroup.of] at h1
  exact absurd h1 (by decide)

/-- A relation `p * q = r * s` in a group, applied inside a right-associated product. -/
theorem mul_mul_eq_of_mul_eq {G : Type*} [Group G] {p q r s : G} (h : p * q = r * s) (x : G) :
    p * (q * x) = r * (s * x) := by
  rw [← mul_assoc, h, mul_assoc]

/-- A braid relation `p * q * p = q * p * q` in a group, applied inside a right-associated
product. -/
theorem mul_mul_mul_eq_of_braid {G : Type*} [Group G] {p q : G} (h : p * q * p = q * p * q)
    (x : G) : p * (q * (p * x)) = q * (p * (q * x)) := by
  rw [← mul_assoc, ← mul_assoc, h, mul_assoc, mul_assoc]

/-- In a group, a Coxeter element `abc` of a path `a – b – c` of involutions has `(abc)⁴ = 1`. -/
theorem pow_four_of_path {G : Type*} [Group G] {a b c : G} (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c)
    (hac : a * c = c * a) : (a * b * c) ^ 4 = 1 := by
  have hbc' : b * (c * b) = c * (b * c) := by simpa only [mul_assoc] using hbc
  obtain ⟨v, hv⟩ : ∃ v, v = a * b * c := ⟨_, rfl⟩
  have h1 : v * a = b * v := by
    rw [hv]; simp only [mul_assoc]
    rw [← hac, mul_mul_mul_eq_of_braid hab]
  have h2 : v * b = c * v := by
    rw [hv]; simp only [mul_assoc]
    rw [hbc', mul_mul_eq_of_mul_eq hac]
  have hvc : v * c = a * b := by rw [hv, mul_assoc, hc, mul_one]
  have hab3 : (a * b) ^ 3 = 1 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [mul_mul_mul_eq_of_braid hab, ← mul_assoc b b, hb, one_mul, ← mul_assoc a a, ha, one_mul,
      hb]
  have h : (v * c) ^ 3 = v ^ 3 * (a * b * c) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_mul_eq_of_mul_eq h1.symm,
      mul_mul_eq_of_mul_eq h2.symm]
  rw [hvc, hab3, ← hv, ← pow_succ] at h
  rw [← hv]; exact h.symm

/-- In a group, a Coxeter element `abcd` of a path `a – b – c – d` of involutions has
`(abcd)⁵ = 1`. -/
theorem pow_five_of_path {G : Type*} [Group G] {a b c d : G} (ha : a * a = 1) (hb : b * b = 1)
    (hc : c * c = 1) (hd : d * d = 1) (hab : a * b * a = b * a * b) (hbc : b * c * b = c * b * c)
    (hcd : c * d * c = d * c * d) (hac : a * c = c * a) (had : a * d = d * a)
    (hbd : b * d = d * b) : (a * b * c * d) ^ 5 = 1 := by
  have hcd' : c * (d * c) = d * (c * d) := by simpa only [mul_assoc] using hcd
  obtain ⟨u, hu⟩ : ∃ u, u = a * b * c * d := ⟨_, rfl⟩
  have h1 : u * a = b * u := by
    rw [hu]; simp only [mul_assoc]
    rw [← had, mul_mul_eq_of_mul_eq hac.symm, mul_mul_mul_eq_of_braid hab]
  have h2 : u * b = c * u := by
    rw [hu]; simp only [mul_assoc]
    rw [← hbd, mul_mul_mul_eq_of_braid hbc, mul_mul_eq_of_mul_eq hac]
  have h3 : u * c = d * u := by
    rw [hu]; simp only [mul_assoc]
    rw [hcd', mul_mul_eq_of_mul_eq hbd, mul_mul_eq_of_mul_eq had]
  have hud : u * d = a * b * c := by rw [hu, mul_assoc, hd, mul_one]
  have h : (u * d) ^ 4 = u ^ 4 * (a * b * c * d) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_mul_eq_of_mul_eq h1.symm,
      mul_mul_eq_of_mul_eq h2.symm, mul_mul_eq_of_mul_eq h3.symm]
  rw [hud, pow_four_of_path ha hb hc hab hbc hac, ← hu, ← pow_succ] at h
  rw [← hu]; exact h.symm

section H4

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₈ W)

/-- Two simple reflections of `E₈` with `m = 2` have product of order dividing `2`. -/
theorem e₈_sq (a b : Fin 8) (h : CoxeterMatrix.E₈ a b = 2) :
    (cs.simple a * cs.simple b) ^ 2 = 1 := by
  rw [← h]; exact cs.simple_mul_simple_pow a b

/-- Two simple reflections of `E₈` with `m = 2` commute. -/
theorem e₈_commute (a b : Fin 8) (h : CoxeterMatrix.E₈ a b = 2) :
    Commute (cs.simple a) (cs.simple b) := by
  have h2 := e₈_sq cs a b h
  rw [pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, cs.inv_simple, cs.inv_simple] at h2
  exact h2

/-- Two simple reflections of `E₈` with `m = 3` satisfy the braid relation. -/
theorem e₈_braid (a b : Fin 8) (h : CoxeterMatrix.E₈ a b = 3) :
    cs.simple a * cs.simple b * cs.simple a = cs.simple b * cs.simple a * cs.simple b := by
  have h3 := cs.simple_mul_simple_pow a b
  rw [h] at h3
  have h6 : cs.simple a * cs.simple b * cs.simple a *
      (cs.simple b * cs.simple a * cs.simple b) = 1 := by
    rw [← h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [mul_eq_one_iff_eq_inv] at h6
  rw [h6]
  simp only [mul_inv_rev, inv_simple, mul_assoc]

/-- Two bonds `a – c`, `b – d` of `E₈` with `m = 3`, the four cross pairs and `b, c` with `m = 2`:
`(s_a s_b · s_c s_d)³ = 1`. -/
theorem e₈_pow_three (a b c d : Fin 8) (hac : CoxeterMatrix.E₈ a c = 3)
    (hbd : CoxeterMatrix.E₈ b d = 3) (hab : CoxeterMatrix.E₈ a b = 2)
    (had : CoxeterMatrix.E₈ a d = 2) (hcb : CoxeterMatrix.E₈ c b = 2)
    (hcd : CoxeterMatrix.E₈ c d = 2) :
    (cs.simple a * cs.simple b * (cs.simple c * cs.simple d)) ^ 3 = 1 := by
  have hx : Commute (cs.simple a * cs.simple c) (cs.simple b * cs.simple d) :=
    ((e₈_commute cs a b hab).mul_right (e₈_commute cs a d had)).mul_left
      ((e₈_commute cs c b hcb).mul_right (e₈_commute cs c d hcd))
  have h3 := cs.simple_mul_simple_pow a c
  have h3' := cs.simple_mul_simple_pow b d
  rw [hac] at h3
  rw [hbd] at h3'
  rw [mul_assoc, ← mul_assoc (cs.simple b), ← (e₈_commute cs c b hcb).eq, mul_assoc,
    ← mul_assoc, hx.mul_pow, h3, h3', one_mul]

/-- Each generator of the `H₄` subgroup is an involution (it pairs two non-adjacent vertices).
Catalogue: rt-def-coxeter-group-type-h4. -/
theorem h₄Generator_sq (i : Fin 4) : cs.h₄Generator i ^ 2 = 1 := by
  fin_cases i
  · exact e₈_sq cs 7 0 (by decide)
  · exact e₈_sq cs 6 2 (by decide)
  · exact e₈_sq cs 5 3 (by decide)
  · exact e₈_sq cs 4 1 (by decide)

/-- The generators `g₀, g₂`, `g₀, g₃`, `g₁, g₃` commute, as `m = 2` for these pairs in `H₄`.
Catalogue: rt-def-coxeter-group-type-h4. -/
theorem h₄Generator_commute :
    (cs.h₄Generator 0 * cs.h₄Generator 2) ^ 2 = 1 ∧
      (cs.h₄Generator 0 * cs.h₄Generator 3) ^ 2 = 1 ∧
        (cs.h₄Generator 1 * cs.h₄Generator 3) ^ 2 = 1 := by
  have key : ∀ a b c d : Fin 8, CoxeterMatrix.E₈ a c = 2 → CoxeterMatrix.E₈ a d = 2 →
      CoxeterMatrix.E₈ b c = 2 → CoxeterMatrix.E₈ b d = 2 → CoxeterMatrix.E₈ a b = 2 →
      CoxeterMatrix.E₈ c d = 2 →
      (cs.simple a * cs.simple b * (cs.simple c * cs.simple d)) ^ 2 = 1 := by
    intro a b c d hac had hbc hbd hab hcd
    have hx : Commute (cs.simple a * cs.simple b) (cs.simple c * cs.simple d) :=
      ((e₈_commute cs a c hac).mul_right (e₈_commute cs a d had)).mul_left
        ((e₈_commute cs b c hbc).mul_right (e₈_commute cs b d hbd))
    rw [hx.mul_pow, e₈_sq cs a b hab, e₈_sq cs c d hcd, one_mul]
  exact ⟨key 7 0 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    key 7 0 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    key 6 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- `s₀ ∉ W'`: every generator of `W'` is even (sign `1`), `s₀` is odd.
Catalogue: rt-def-coxeter-group-type-h4. -/
theorem simple_notMem_h₄Subgroup : cs.simple 0 ∉ cs.h₄Subgroup := by
  have hs : ∀ j, cs.sign (cs.simple j) = -1 := fun j ↦ cs.lift_apply_simple _ j
  have hle : cs.h₄Subgroup ≤ cs.sign.ker := by
    rw [CoxeterSystem.h₄Subgroup, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · show cs.simple 7 * cs.simple 0 ∈ cs.sign.ker
      rw [MonoidHom.mem_ker, map_mul, hs, hs]; decide
    · show cs.simple 6 * cs.simple 2 ∈ cs.sign.ker
      rw [MonoidHom.mem_ker, map_mul, hs, hs]; decide
    · show cs.simple 5 * cs.simple 3 ∈ cs.sign.ker
      rw [MonoidHom.mem_ker, map_mul, hs, hs]; decide
    · show cs.simple 4 * cs.simple 1 ∈ cs.sign.ker
      rw [MonoidHom.mem_ker, map_mul, hs, hs]; decide
  intro h
  have h0 := hle h
  rw [MonoidHom.mem_ker, hs] at h0
  exact absurd h0 (by decide)

/-- The `H₄` bond `g₀ – g₁`: `(g₀ g₁)³ = 1`, as `g₀ g₁ = (s₇ s₆)(s₀ s₂)` with commuting factors.
Catalogue: rt-def-coxeter-group-type-h4. -/
theorem h₄Generator_zero_one_pow_three : (cs.h₄Generator 0 * cs.h₄Generator 1) ^ 3 = 1 :=
  e₈_pow_three cs 7 0 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The `H₄` bond `g₁ – g₂`: `(g₁ g₂)³ = 1`, as `g₁ g₂ = (s₆ s₅)(s₂ s₃)` with commuting factors.
Catalogue: rt-def-coxeter-group-type-h4. -/
theorem h₄Generator_one_two_pow_three : (cs.h₄Generator 1 * cs.h₄Generator 2) ^ 3 = 1 :=
  e₈_pow_three cs 6 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The `H₄` bond `g₂ – g₃` with `m = 5`: `(g₂ g₃)⁵ = 1`, as `g₂ g₃ = s₅ s₃ s₄ s₁` is conjugate (by
`s₃ s₁`) to the Coxeter element `s₅ s₄ s₃ s₁` of the `A₄` path `5 – 4 – 3 – 1`.
Catalogue: rt-def-coxeter-group-type-h4. -/
theorem h₄Generator_two_three_pow_five : (cs.h₄Generator 2 * cs.h₄Generator 3) ^ 5 = 1 := by
  have hu := pow_five_of_path (cs.simple_mul_simple_self 5) (cs.simple_mul_simple_self 4)
    (cs.simple_mul_simple_self 3) (cs.simple_mul_simple_self 1) (e₈_braid cs 5 4 (by decide))
    (e₈_braid cs 4 3 (by decide)) (e₈_braid cs 3 1 (by decide))
    (e₈_commute cs 5 3 (by decide)).eq (e₈_commute cs 5 1 (by decide)).eq
    (e₈_commute cs 4 1 (by decide)).eq
  have hs : SemiconjBy (cs.simple 3 * cs.simple 1)
      (cs.simple 5 * cs.simple 4 * cs.simple 3 * cs.simple 1)
      (cs.simple 5 * cs.simple 3 * (cs.simple 4 * cs.simple 1)) := by
    rw [SemiconjBy]
    simp only [mul_assoc]
    rw [mul_mul_eq_of_mul_eq (e₈_commute cs 5 1 (by decide)).eq.symm,
      mul_mul_eq_of_mul_eq (e₈_commute cs 4 1 (by decide)).eq.symm,
      mul_mul_eq_of_mul_eq (e₈_commute cs 5 3 (by decide)).eq.symm]
  have h5 := hs.pow_right 5
  rw [hu, SemiconjBy, mul_one] at h5
  exact mul_right_cancel (h5.symm.trans (one_mul _).symm)

end H4

/-- Support lemma (about Mathlib's matrix `H₄`, not about `h₄Subgroup`): `H₄` is not integral (an
entry `5`). -/
theorem not_isIntegral_H₄ : ¬ CoxeterMatrix.H₄.IsIntegral := by
  intro h
  have e : CoxeterMatrix.H₄.entryENat 2 3 = 5 := by
    simp [CoxeterMatrix.entryENat, show CoxeterMatrix.H₄ 2 3 = 5 by decide]
  have h23 := h 2 3 (by decide)
  rw [e] at h23
  norm_num at h23

/-- The simply-laced matrix of a graph has that graph as its Coxeter graph.
Catalogue: rt-def-affine-weyl-group-type-n. -/
theorem graph_ofSimpleGraph {B : Type*} (G : SimpleGraph B) :
    (CoxeterMatrix.ofSimpleGraph G).graph = G := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · by_cases hG : G.Adj i j <;> simp [CoxeterMatrix.ofSimpleGraph, h, hG]

/-- `Ẽ₆`, `Ẽ₇`, `Ẽ₈` have `7`, `8`, `9` vertices (`n + 1`).
Catalogue: rt-def-affine-weyl-group-type-n. -/
theorem card_threeArmVertex : Fintype.card (ThreeArmVertex 3 3 3) = 7 ∧
    Fintype.card (ThreeArmVertex 4 4 2) = 8 ∧ Fintype.card (ThreeArmVertex 6 3 2) = 9 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- In `Ẽ₆`, `Ẽ₇`, `Ẽ₈` the centre is joined to the first vertex of an arm.
Catalogue: rt-def-affine-weyl-group-type-n. -/
theorem affineE_centre : CoxeterMatrix.affineE₆ none (some ⟨0, ⟨0, by decide⟩⟩) = 3 ∧
    CoxeterMatrix.affineE₇ none (some ⟨1, ⟨0, by decide⟩⟩) = 3 ∧
    CoxeterMatrix.affineE₈ none (some ⟨2, ⟨0, by decide⟩⟩) = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [CoxeterMatrix.affineE₆, CoxeterMatrix.affineE₇, CoxeterMatrix.affineE₈,
      CoxeterMatrix.threeArm, CoxeterMatrix.ofSimpleGraph, CoxeterMatrix.threeArmGraph]

/-- In `Ẽ₆` the first and second vertices of arm `0` are joined (an edge along an arm).
Catalogue: rt-def-affine-weyl-group-type-n. -/
theorem affineE₆_along_arm :
    CoxeterMatrix.affineE₆ (some ⟨0, ⟨0, by decide⟩⟩) (some ⟨0, ⟨1, by decide⟩⟩) = 3 := by
  simp [CoxeterMatrix.affineE₆, CoxeterMatrix.threeArm, CoxeterMatrix.ofSimpleGraph,
    CoxeterMatrix.threeArmGraph]
  decide

/-- In `Ẽ₈` the first vertex of arm `0` is not joined to the second vertex of arm `1`.
Catalogue: rt-def-affine-weyl-group-type-n. -/
theorem affineE₈_arms :
    CoxeterMatrix.affineE₈ (some ⟨0, ⟨0, by decide⟩⟩) (some ⟨1, ⟨1, by decide⟩⟩) = 2 := by
  simp [CoxeterMatrix.affineE₈, CoxeterMatrix.threeArm, CoxeterMatrix.ofSimpleGraph,
    CoxeterMatrix.threeArmGraph]
  intro h
  exact absurd (congrArg Sigma.fst h) (by decide)

end CoxeterSystem.GraphSanity
