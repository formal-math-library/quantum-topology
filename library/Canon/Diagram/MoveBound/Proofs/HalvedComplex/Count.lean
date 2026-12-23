/-
The number of tetrahedra of a halved complex.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Nat

/-!
# The tetrahedra of a halved complex

A tetrahedron of the halved complex lies over a flag of a tetrahedron of the complex, and in the
rectangle of the pairs of sizes it is one of at most three monotone paths.  So a complex of
tetrahedra halved at a complex of edges has at most seventy-two tetrahedra for each old one.

## Main results

* `LowDimensionalTopology.card_tets_halved_le`.

This file contains auxiliary lemmas only.
-/

open Canon Finset

namespace LowDimensionalTopology

variable {ι : Type*} [DecidableEq ι] {J L : Finset (Finset ι)}

omit [DecidableEq ι] in
/-- Comparable sets of one size are equal. -/
theorem eq_of_total_of_card {s t : Finset ι} (h : s ⊆ t ∨ t ⊆ s) (hc : s.card = t.card) : s = t :=
  h.elim (fun h => eq_of_subset_of_card_le h hc.ge)
    fun h => (eq_of_subset_of_card_le h hc.le).symm

/-- The first `s` corners of a facet in the order given by a permutation. -/
def flagFace {P : Type*} (e : P → Fin 4 → ι) (p : P) (π : Equiv.Perm (Fin 4)) (s : ℕ) : Finset ι :=
  ({i : Fin 4 | (i : ℕ) < s} : Finset (Fin 4)).image fun i => e p (π i)

/-- A tetrahedron over a flag: its vertices in order, the pairs of whose sizes climb one at a time
from `(0, X + 1)` to `(X, 4)`, the sets of the sizes up to `X` lying in `L` and the others not. -/
theorem exists_flag {P : Type*} (e : P → Fin 4 → ι) (hne : ∀ σ ∈ J, σ.Nonempty)
    (hJ : ∀ σ ∈ J, ∃ p, σ ⊆ univ.image (e p)) (hL2 : ∀ a ∈ L, a.card ≤ 2)
    {F : Finset (Fin (halvedVertices J L).card)}
    (hF : F ∈ (halvedTriangulation J L).tetraComplex.tets) :
    ∃ (p : P) (π : Equiv.Perm (Fin 4)) (X : ℕ) (v : Fin 4 → Fin (halvedVertices J L).card),
      X ≤ 2 ∧ F = univ.image v ∧
      (∀ r, (halvedPair J L (v r)).1.card + (halvedPair J L (v r)).2.card = X + 1 + r) ∧
      (halvedPair J L (v 0)).1.card = 0 ∧ (halvedPair J L (v 3)).1.card = X ∧
      (∀ r r' : Fin 4, r ≤ r' → (halvedPair J L (v r)).1.card ≤ (halvedPair J L (v r')).1.card ∧
        (halvedPair J L (v r)).2.card ≤ (halvedPair J L (v r')).2.card) ∧
      (∀ r, halvedPair J L (v r) = (flagFace e p π (halvedPair J L (v r)).1.card,
        flagFace e p π (halvedPair J L (v r)).2.card)) ∧
      (∀ s, 1 ≤ s → s ≤ X → flagFace e p π s ∈ L) ∧
      ∀ s, X < s → s ≤ 4 → flagFace e p π s ∉ L := by
  classical
  obtain ⟨hFf, hF4⟩ : F ∈ (halvedComplex J L).faces ∧ F.card = 4 := by
    exact (halvedTriangulation J L).mem_tets.1 hF
  obtain ⟨-, hchain, hcross⟩ := hFf
  let a : Fin (halvedVertices J L).card → Finset ι := fun v => (halvedPair J L v).1
  let u : Fin (halvedVertices J L).card → Finset ι := fun v => (halvedPair J L v).2
  have htot : ∀ v ∈ F, ∀ w ∈ F, (a v ⊆ a w ∧ u v ⊆ u w) ∨ (a w ⊆ a v ∧ u w ⊆ u v) :=
    fun v hv w hw => hchain.total (Set.mem_image_of_mem _ hv) (Set.mem_image_of_mem _ hw)
  have hlt : ∀ v ∈ F, ∀ w ∈ F, (a v).card < (u w).card := fun v hv w hw => by
    obtain ⟨-, hu, huL, -⟩ := halvedPair_spec w
    refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hcross v hv w hw, fun he => ?_⟩)
    rcases (halvedPair_spec v).1 with h | h
    · exact (hne _ hu).ne_empty ((he.symm.trans h))
    · exact huL ((show (halvedPair J L v).1 = (halvedPair J L w).2 from he) ▸ h)
  have ha2 : ∀ v, (a v).card ≤ 2 := fun v => (halvedPair_spec v).1.elim
    (fun h => by simp [a, h]) fun h => hL2 _ h
  have hu4 : ∀ v, (u v).card ≤ 4 := fun v => by
    obtain ⟨p, hp⟩ := hJ _ (halvedPair_spec v).2.1
    exact (card_le_card hp).trans (card_image_le.trans (by simp))
  have hFne : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨vmax, hvmax, hmax⟩ := F.exists_max_image (fun v => (a v).card) hFne
  set X := (a vmax).card
  let rk : Fin (halvedVertices J L).card → ℕ := fun v => (a v).card + (u v).card
  have hrk : Set.InjOn rk F := fun v hv w hw he => by
    simp only [rk] at he
    refine halvedPair_injective (Prod.ext_iff.2 (show a v = a w ∧ u v = u w from ?_))
    rcases htot v hv w hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      have c₁ := card_le_card h₁ <;> have c₂ := card_le_card h₂
    · exact ⟨eq_of_subset_of_card_le h₁ (by omega), eq_of_subset_of_card_le h₂ (by omega)⟩
    · exact ⟨(eq_of_subset_of_card_le h₁ (by omega)).symm,
        (eq_of_subset_of_card_le h₂ (by omega)).symm⟩
  have himg : F.image rk = Icc (X + 1) (X + 4) := by
    refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hr
      have := hlt vmax hvmax v hv
      have := hmax v hv
      have := hu4 v
      simp only [mem_Icc, rk]
      omega
    · rw [card_image_of_injOn hrk, hF4, Nat.card_Icc]
      omega
  choose v hvF hv using fun r : Fin 4 => mem_image.1 (show X + 1 + (r : ℕ) ∈ F.image rk by
    rw [himg, mem_Icc]
    have := r.isLt
    omega)
  simp only [rk] at hv
  have hmono : ∀ r r' : Fin 4, r ≤ r' → a (v r) ⊆ a (v r') ∧ u (v r) ⊆ u (v r') := fun r r' h => by
    rcases htot _ (hvF r) _ (hvF r') with h' | ⟨h₁, h₂⟩
    · exact h'
    · have := card_le_card h₁
      have := card_le_card h₂
      have := hv r
      have := hv r'
      rw [Fin.le_def] at h
      exact ⟨(eq_of_subset_of_card_le h₁ (by omega)).ge, (eq_of_subset_of_card_le h₂ (by omega)).ge⟩
  have hstep : ∀ r r' : Fin 4, r ≤ r' → (a (v r)).card ≤ (a (v r')).card ∧
      (u (v r)).card ≤ (u (v r')).card := fun r r' h =>
    ⟨card_le_card (hmono r r' h).1, card_le_card (hmono r r' h).2⟩
  have h0 : (a (v 0)).card = 0 := by
    have := hlt _ hvmax _ (hvF 0)
    have := hv 0
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod] at this
    omega
  have h3 : (a (v 3)).card = X := by
    have := hmax _ (hvF 3)
    have := hu4 (v 3)
    have := hv 3
    simp only [Fin.coe_ofNat_eq_mod] at this
    omega
  have hvimg : F = univ.image v := (eq_of_subset_of_card_le (image_subset_iff.2 fun r _ => hvF r)
    (by
      rw [card_image_of_injective _ fun r r' he => Fin.ext (by
        have := hv r
        have := hv r'
        rw [he] at *
        omega), hF4]
      simp)).symm
  -- the sets of every size
  let D : Finset (Finset ι) := F.image a ∪ F.image u
  have hD : ∀ σ ∈ D, ∀ τ ∈ D, σ ⊆ τ ∨ τ ⊆ σ := by
    simp only [D, mem_union, mem_image]
    rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) _ (⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩)
    · exact (htot w hw w' hw').imp And.left And.left
    · exact .inl (hcross w hw w' hw')
    · exact .inr (hcross w' hw' w hw)
    · exact (htot w hw w' hw').imp And.right And.right
  have hex : ∀ s, s ≤ 4 → ∃ σ ∈ D, σ.card = s ∧ (1 ≤ s → s ≤ X → σ ∈ L) ∧ (X < s → σ ∉ L) := by
    intro s hs
    obtain ⟨r, hr⟩ : ∃ r, (s ≤ X ∧ (a (v r)).card = s) ∨ (X < s ∧ (u (v r)).card = s) := by
      have := hv 0; have := hv 1; have := hv 2; have := hv 3
      have := hstep 0 1 (by decide); have := hstep 1 2 (by decide); have := hstep 2 3 (by decide)
      simp only [Fin.coe_ofNat_eq_mod] at *
      have : ((s ≤ X ∧ (a (v 0)).card = s) ∨ (X < s ∧ (u (v 0)).card = s)) ∨
          ((s ≤ X ∧ (a (v 1)).card = s) ∨ (X < s ∧ (u (v 1)).card = s)) ∨
          ((s ≤ X ∧ (a (v 2)).card = s) ∨ (X < s ∧ (u (v 2)).card = s)) ∨
          ((s ≤ X ∧ (a (v 3)).card = s) ∨ (X < s ∧ (u (v 3)).card = s)) := by omega
      rcases this with h | h | h | h <;> exact ⟨_, h⟩
    rcases hr with ⟨hsX, hc⟩ | ⟨hsX, hc⟩
    · refine ⟨a (v r), mem_union_left _ (mem_image_of_mem _ (hvF r)), hc,
        fun h1 _ => (halvedPair_spec (v r)).1.resolve_left fun he => ?_, fun h => by omega⟩
      simp only [a, he, card_empty] at hc
      omega
    · exact ⟨u (v r), mem_union_right _ (mem_image_of_mem _ (hvF r)), hc,
        fun _ h => by omega, fun _ => (halvedPair_spec (v r)).2.2.1⟩
  choose! C hCD hCc hCL hCnL using hex
  have hCmem : ∀ σ ∈ D, σ.card ≤ 4 → σ = C σ.card := fun σ hσ h =>
    eq_of_total_of_card (hD σ hσ _ (hCD _ h)) (hCc _ h).symm
  have hCmono : ∀ s t, s ≤ t → t ≤ 4 → C s ⊆ C t := fun s t h ht => by
    rcases hD _ (hCD s (h.trans ht)) _ (hCD t ht) with h' | h'
    · exact h'
    · have := card_le_card h'
      have h₁ := hCc s (h.trans ht)
      have h₂ := hCc t ht
      exact (eq_of_subset_of_card_le h' (by omega)).ge
  -- the facet and the order of its corners
  obtain ⟨p, hp⟩ := hJ _ (halvedPair_spec (v 3)).2.1
  have hu3 : u (v 3) = C 4 := by
    have hc : (u (v 3)).card = 4 := by
      have := hv 3
      simp only [Fin.coe_ofNat_eq_mod] at this
      omega
    have := hCmem _ (mem_union_right _ (mem_image_of_mem _ (hvF 3))) hc.le
    rwa [hc] at this
  have hC4 : univ.image (e p) = C 4 := (eq_of_subset_of_card_le (hu3 ▸ hp)
    (card_image_le.trans (by simp [hCc 4 le_rfl]))).symm
  have hep : Function.Injective (e p) := fun i i' he =>
    (card_image_iff.1 (by rw [hC4, hCc 4 le_rfl]; simp) : Set.InjOn (e p) ↑(univ : Finset (Fin 4)))
      (mem_univ i) (mem_univ i') he
  have hnew : ∀ i : Fin 4, ∃ j, e p j ∈ C (i + 1) ∧ e p j ∉ C i := fun i => by
    obtain ⟨x, hx, hx'⟩ := not_subset.1 fun h : C (i + 1) ⊆ C i => by
      have := card_le_card h
      have := i.isLt
      rw [hCc _ (by omega), hCc _ (by omega)] at *
      omega
    obtain ⟨j, -, rfl⟩ := mem_image.1
      (hC4.symm ▸ hCmono _ 4 (by have := i.isLt; omega) le_rfl hx : x ∈ univ.image (e p))
    exact ⟨j, hx, hx'⟩
  choose g hg hg' using hnew
  have hginj : Function.Injective g := fun i i' he => by
    by_contra hne'
    rcases Fin.val_ne_of_ne hne' |>.lt_or_gt with h | h
    · exact hg' i' (he ▸ hCmono _ _ h (by omega) (hg i))
    · exact hg' i (he.symm ▸ hCmono _ _ h (by omega) (hg i'))
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj)
  have hflag : ∀ s, s ≤ 4 → flagFace e p π s = C s := fun s hs => by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact hCmono _ _ (mem_filter.1 hi).2 hs (hg i)
    · rw [flagFace, card_image_of_injective (H := fun i i' h => π.injective (hep h)), hCc s hs]
      refine le_of_eq ?_
      rcases s with _ | _ | _ | _ | _ | s <;> first | rfl | omega
  refine ⟨p, π, X, v, ha2 _, hvimg, hv, h0, h3, hstep, fun r => Prod.ext ?_ ?_,
    fun s h₁ h₂ => ?_, fun s h₁ h₂ => ?_⟩
  · show a (v r) = _
    rw [hflag _ ((ha2 _).trans (by omega))]
    exact hCmem _ (mem_union_left _ (mem_image_of_mem _ (hvF r))) ((ha2 _).trans (by omega))
  · show u (v r) = _
    rw [hflag _ (hu4 _)]
    exact hCmem _ (mem_union_right _ (mem_image_of_mem _ (hvF r))) (hu4 _)
  · have := ha2 vmax
    rw [hflag s (by omega)]
    exact hCL s (by omega) h₁ h₂
  · rw [hflag s h₂]
    exact hCnL s h₂ h₁

/-- **A complex of tetrahedra halved at edges has at most seventy-two tetrahedra for each.** -/
theorem card_tets_halved_le {P : Type*} [Fintype P] (e : P → Fin 4 → ι)
    (hne : ∀ σ ∈ J, σ.Nonempty) (hJ : ∀ σ ∈ J, ∃ p, σ ⊆ univ.image (e p))
    (hL2 : ∀ a ∈ L, a.card ≤ 2) :
    (halvedTriangulation J L).tetraComplex.tets.card ≤ 72 * Fintype.card P := by
  classical
  set T := (halvedTriangulation J L).tetraComplex
  choose p π X v hX himg hrank h0 h3 hstep hpair hin hout using
    fun F : {F // F ∈ T.tets} => exists_flag e hne hJ hL2 F.2
  let code : {F // F ∈ T.tets} → P × Equiv.Perm (Fin 4) × Fin 3 := fun F =>
    (p F, π F, ⟨((halvedPair J L (v F 1)).1.card + (halvedPair J L (v F 2)).1.card) % 3,
      Nat.mod_lt _ (by omega)⟩)
  have hinj : Function.Injective code := fun F G he => by
    simp only [code, Prod.mk.injEq, Fin.mk.injEq] at he
    obtain ⟨hp, hπ, hc⟩ := he
    have hXeq : X F = X G := by
      rcases lt_trichotomy (X F) (X G) with h | h | h
      · exact absurd (hp ▸ hπ ▸ hin G (X F + 1) (by omega) h)
          (hout F (X F + 1) (by omega) (by have := hX G; omega))
      · exact h
      · exact absurd (hp ▸ hπ ▸ hin F (X G + 1) (by omega) h)
          (hout G (X G + 1) (by omega) (by have := hX F; omega))
    have key : ∀ r : Fin 4, (halvedPair J L (v F r)).1.card = (halvedPair J L (v G r)).1.card := by
      have := hstep F 0 1 (by decide); have := hstep F 1 2 (by decide)
      have := hstep F 2 3 (by decide); have := hstep G 0 1 (by decide)
      have := hstep G 1 2 (by decide); have := hstep G 2 3 (by decide)
      have := hrank F 0; have := hrank F 1; have := hrank F 2; have := hrank F 3
      have := hrank G 0; have := hrank G 1; have := hrank G 2; have := hrank G 3
      have := h0 F; have := h0 G; have := h3 F; have := h3 G; have := hX F; have := hX G
      simp only [Fin.coe_ofNat_eq_mod] at *
      have hF : (halvedPair J L (v F 1)).1.card = 0 ∨ (halvedPair J L (v F 1)).1.card = 1 := by
        omega
      have hG : (halvedPair J L (v G 1)).1.card = 0 ∨ (halvedPair J L (v G 1)).1.card = 1 := by
        omega
      intro r
      fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        rcases hF with hF | hF <;> rcases hG with hG | hG <;> omega
    have hv : v F = v G := funext fun r => halvedPair_injective <| by
      have h₁ := key r
      have h₂ : (halvedPair J L (v F r)).2.card = (halvedPair J L (v G r)).2.card := by
        have := hrank F r
        have := hrank G r
        omega
      rw [hpair F r, hpair G r, h₁, h₂, hp, hπ]
    exact Subtype.ext ((himg F).trans (hv ▸ (himg G).symm))
  calc T.tets.card = Fintype.card {F // F ∈ T.tets} := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (P × Equiv.Perm (Fin 4) × Fin 3) := Fintype.card_le_of_injective code hinj
    _ = 72 * Fintype.card P := by
      simp [Fintype.card_perm, Nat.factorial]
      ring

end LowDimensionalTopology
