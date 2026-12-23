/-
Exact covers of core families.
-/
import Canon.Lemmas.CubeComplex.ExactCover.ShiftGroup

/-!
# Exact covers

In a word-hyperbolic group with separable quasiconvex subgroups acting properly cofinitely on a
halfspace system, let cores form an almost malnormal family. For every deep enough equivariant
family `J` of subgroups of their stabilisers, every deep enough family `E` below it gives a normal
subgroup of finite index meeting each stabiliser exactly in the kernel of the core, which lies in
`E` and depends on the core, `J` and `E` only.

The normal subgroup is the intersection of the conjugates of the shift groups of the finitely
many sets of colours. It meets the stabiliser of a core inside the kernel, since on the core
spread colours are those of the orbits. It contains the kernels, since on a translate by the big
subgroup shifts are those of a smaller set of colours and on all other cores they are trivial for
`E` below the bounds.

## Main results

* `CubeComplex.ExactCover.IsCoreFamily.exists_exact_cover`.
-/

open MulAction
open scoped Classical

universe u

namespace CubeComplex.ExactCover

variable {G V P α : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G α]
  {X : HalfspaceSystem V P} {C : α → Set V}

namespace Spread

variable {K D : ℕ} {N : Subgroup G} {a : α} {J U : Subgroup G} {Ec : Set P → Subgroup G}
  (hS : Spread X C K D N a J U Ec) {E : Subgroup G} {hE : E ≤ J}
include hS

/-- An element fixing the core in the shift groups of the colours of representatives is in the
kernel. -/
theorem mem_kernelSet {W : Set P} (hW : ∀ p, X.CutsSet (C a) p → ∃ j ∈ J, j • p ∈ W) {t : G}
    (hta : t • a = a) (ht : ∀ S : Set W,
      t ∈ hS.shiftGroup E hE ((fun w : W => orbit J (w : P)) '' S)) :
    t ∈ kernelSet X (C a) J E := by
  refine ⟨hS.mem_of_fix t ((iInf_le Ec ∅).trans (hS.colour_le ∅) (ht ∅).1) hta,
    fun M o ho x hx => ?_⟩
  have hto : t • o ∈ C a := hS.family.smul_mem_of_stabilizer (mem_stabilizer_iff.2 hta) ho
  obtain ⟨e, he, hex⟩ := (ht {w | orbit J (w : P) ∈ M}).2 o x hx
  refine ⟨e, he, ?_⟩
  have hcls : classColour X (C a) J M = classColour X (C a) J
      {c ∈ (fun w : W => orbit J (w : P)) '' {w | orbit J (w : P) ∈ M} | (1 : G) ∈ Ec c} := by
    funext p
    rw [classColour, classColour]
    have hiff : X.CutsSet (C a) p ∧ orbit J p ∈ M ↔ X.CutsSet (C a) p ∧ orbit J p ∈
        {c ∈ (fun w : W => orbit J (w : P)) '' {w | orbit J (w : P) ∈ M} | (1 : G) ∈ Ec c} := by
      refine and_congr_right fun hp => ⟨fun hM => ⟨?_, one_mem _⟩, ?_⟩
      · obtain ⟨j, hj, hjW⟩ := hW p hp
        have he : orbit J (j • p) = orbit J p := orbit_eq_iff.2 ⟨⟨j, hj⟩, rfl⟩
        exact ⟨⟨_, hjW⟩, by rwa [Set.mem_ofPred_eq, he], he⟩
      · rintro ⟨⟨w, hw, hwp⟩, -⟩
        exact hwp ▸ hw
    by_cases h : X.CutsSet (C a) p ∧ orbit J p ∈ M
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg fun h' => h (hiff.2 h')]
  rwa [hcls, ← hS.shift_translate (one_mem U) ho hto, one_smul, one_smul]

/-- The kernels of all cores lie in every shift group once they lie in the bounds. -/
theorem kernelSet_subset_shiftGroup {M : Set (Set P)} {A B : α → Subgroup G}
    (hA : IsFamily G A) (hB : IsFamily G B) (hAJ : A a = J) (hBE : B a = E) {b : α}
    (hAN : A b ≤ N) (hBA : B b ≤ A b) (hbd : B b ≤ hS.coreBound M b) {t : G}
    (ht : t ∈ kernelSet X (C b) (A b) (B b)) : t ∈ hS.shiftGroup E hE M := by
  have hC := hS.family
  have htb := (hS.mem_coreBound).1
    (hbd (hS.threshold.kernelSet_subset hC (hA.le_stabilizer b) hAN hBA ht))
  have h1 := htb.2 1
  rw [inv_one, one_mul, mul_one, one_smul] at h1
  split_ifs at h1 with hb
  · obtain ⟨u, hu, rfl⟩ := hb
    have hAa : A a ≤ N := hAJ.le.trans (hS.le.trans hS.le_threshold)
    have ht' := hS.threshold.smul_mem_kernelSet hC (g := u⁻¹) (J' := A a) (E' := B a) hAN hAa
      (fun x => by simpa using hA.mem_smul_iff u⁻¹ (u • a) x)
      (fun x => by simpa using hB.mem_smul_iff u⁻¹ (u • a) x) ht
    rw [inv_smul_smul, inv_inv, hAJ, hBE] at ht'
    obtain ⟨o, ho⟩ := hC.core_nonempty a
    refine hS.mem_shiftGroup_of_base h1 (u • o) fun x hx => ?_
    obtain ⟨e, he, hex⟩ := ht'.2 {c ∈ M | u ∈ Ec c} o ho x hx
    refine ⟨e, he, ?_⟩
    rw [show t • u • o = u • (u⁻¹ * t * u) • o by simp [mul_smul],
      hS.shift_translate hu ho (hC.smul_mem_of_stabilizer (hS.le_stabilizer ht'.1) ho), hex]
  · obtain ⟨hg, hshift⟩ := h1
    refine ⟨hg, fun o x hx => ?_⟩
    obtain ⟨e, he, hex⟩ := hshift o x hx
    exact ⟨e, Subgroup.mem_bot.1 he ▸ E.one_mem, hex⟩

end Spread

namespace IsCoreFamily

/-- **Exact covers.** For all deep enough families `J` and all deep enough families `E` below them
some normal subgroup of finite index meets every stabiliser exactly in the kernel of the core. -/
theorem exists_exact_cover (hC : IsCoreFamily G X C) :
    ∃ J₀ : α → Subgroup G, IsFamily G J₀ ∧
      ∀ J : α → Subgroup G, IsFamily G J → (∀ a, J a ≤ J₀ a) →
        ∃ E₀ : α → Subgroup G, IsFamily G E₀ ∧ (∀ a, E₀ a ≤ J a) ∧
          ∀ E : α → Subgroup G, IsFamily G E → (∀ a, E a ≤ E₀ a) →
            ∃ U : Subgroup G, U.Normal ∧ U.FiniteIndex ∧ ∀ a,
              U ⊓ stabilizer G a = coreKernel X (C a) (J a) (E a) ∧
                coreKernel X (C a) (J a) (E a) ≤ E a := by
  have := hC.finite_cores
  obtain ⟨δ, K, D, hB⟩ := hC.exists_constants
  obtain ⟨N, hN⟩ := hC.exists_threshold K D
  have := hN.normal
  have := hN.finiteIndex
  refine ⟨fun a => stabilizer G a ⊓ N, ⟨fun a => inf_le_left, fun a => ?_, fun g a x => ?_⟩,
    fun J hJ hJ₀ => ?_⟩
  · rw [Subgroup.inf_relIndex_left]
    exact fun h0 => hN.finiteIndex.index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h0)
  · simp only [Subgroup.mem_inf, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · simpa using hN.normal.conj_mem x h g⁻¹
    · simpa [mul_assoc] using hN.normal.conj_mem _ h g
  have hJN : ∀ a, J a ≤ N := fun a => (hJ₀ a).trans inf_le_right
  -- spread the colours at representatives
  set rep : orbitRel.Quotient G α → α := Quotient.out
  have hrep : ∀ a : α, ∃ g : G, ∃ o, g • rep o = a := fun a => by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G α) a)
    exact ⟨g⁻¹, ⟦a⟧, inv_smul_eq_iff.2 hg.symm⟩
  choose U Ec hS using fun o => hN.exists_spread hC hB (hJ.le_stabilizer (rep o)) (hJN (rep o))
    (hJ.relIndex_ne_zero (rep o))
  choose W hW hWcut hWc using fun o =>
    hC.exists_finite_walls (hJ.le_stabilizer (rep o)) (hJ.relIndex_ne_zero (rep o))
  have := fun o => (hW o).to_subtype
  let col : (i : Σ o, Set (W o)) → Set (Set P) := fun i =>
    (fun w : W i.1 => orbit (J (rep i.1)) (w : P)) '' i.2
  refine ⟨fun b => J b ⊓ ⨅ i : Σ o, Set (W o), (hS i.1).coreBound (col i) b,
    ⟨fun b => inf_le_left.trans (hJ.le_stabilizer b), fun b => ?_, fun g b x => ?_⟩,
    fun b => inf_le_left, fun E hE hE₀ => ?_⟩
  · exact Subgroup.relIndex_inf_ne_zero (hJ.relIndex_ne_zero b) (Subgroup.relIndex_iInf_ne_zero
      fun i => (hS i.1).relIndex_coreBound_ne_zero (hJ.relIndex_ne_zero _) b)
  · simp only [Subgroup.mem_inf, Subgroup.mem_iInf, hJ.mem_smul_iff g b x,
      Spread.mem_coreBound_smul]
  have hEJ : ∀ a, E a ≤ J a := fun a => (hE₀ a).trans inf_le_left
  let sh : (i : Σ o, Set (W o)) → Subgroup G := fun i =>
    (hS i.1).shiftGroup (E (rep i.1)) (hEJ _) (col i)
  have hfin : ∀ i, (sh i).FiniteIndex := fun i =>
    (hS i.1).finiteIndex_shiftGroup (hE.relIndex_ne_zero _)
  have := Subgroup.finiteIndex_iInf hfin
  refine ⟨(⨅ i, sh i).normalCore, Subgroup.normalCore_normal _, inferInstance, fun a => ?_⟩
  have hconj : ∀ (g : G) (b : α) {t : G}, t ∈ kernelSet X (C b) (J b) (E b) →
      g * t * g⁻¹ ∈ kernelSet X (C (g • b)) (J (g • b)) (E (g • b)) := fun g b =>
    hN.smul_mem_kernelSet hC (hJN b) (hJN _) (hJ.mem_smul_iff g b) (hE.mem_smul_iff g b)
  have hker : ∀ b, kernelSet X (C b) (J b) (E b) ⊆ (⨅ i, sh i).normalCore := fun b t ht g =>
    Subgroup.mem_iInf.2 fun i => (hS i.1).kernelSet_subset_shiftGroup (A := J) (B := E) hJ hE rfl
      rfl (hJN _) (hEJ _)
      ((hE₀ _).trans (inf_le_right.trans (iInf_le _ i))) (hconj g b ht)
  have hmem : ∀ t ∈ (⨅ i, sh i).normalCore, t • a = a → t ∈ kernelSet X (C a) (J a) (E a) := by
    intro t ht hta
    obtain ⟨g, o, rfl⟩ := hrep a
    have hg : g⁻¹ * t * g ∈ ⨅ i, sh i := by simpa using ht g⁻¹
    have h := hconj g (rep o) ((hS o).mem_kernelSet (E := E (rep o)) (hE := hEJ _) (hWc o)
      (by rw [mul_smul, mul_smul, hta, inv_smul_smul])
      fun S => (Subgroup.mem_iInf.1 hg ⟨o, S⟩))
    simpa [mul_assoc] using h
  have hle : coreKernel X (C a) (J a) (E a) ≤ E a := (Subgroup.closure_le _).2
    (hN.kernelSet_subset hC (hJ.le_stabilizer a) (hJN a) (hEJ a))
  refine ⟨le_antisymm (fun t ht => Subgroup.subset_closure (hmem t ht.1 ht.2))
    (le_inf ((Subgroup.closure_le _).2 (hker a)) (hle.trans (hE.le_stabilizer a))), hle⟩

end IsCoreFamily

end CubeComplex.ExactCover
