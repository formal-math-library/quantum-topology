/-
The group of a split manifold as an amalgam, and the products of strands in it.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Filling
import Canon.Lemmas.GroupTheory.PushoutAlternating

/-!
# Strands in the amalgam of a split

When the group of the surface of a flat split injects in that of the manifold, so do the groups
of the two pieces, and the group of the manifold maps to their amalgam.  If moreover no strand
comes from the surface, the class of a vertical segment of the torus comes from a piece only when
it crosses at most one annulus, one of that piece.

## Main definitions

* `CyclicSurgery.Split.side`, `sideIncl`, `sideHom`: the two pieces indexed by `Bool`.
* `CyclicSurgery.Split.sideStrand`: a strand in the piece of its annulus.

## Main results

* `CyclicSurgery.Split.injective_pieceHom`: the pieces inject.
* `CyclicSurgery.Split.eq_of_vertical_mem_range`: one strand at most.
-/

open Set Topology
open Monoid (PushoutI)

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The first piece for `true`, the second for `false`. -/
def side (b : Bool) : Set M := cond b S.pieceOne S.pieceTwo

/-- The surface lies on both sides. -/
theorem surface_subset_side (b : Bool) : S.surface ⊆ S.side b := by
  cases b
  exacts [inter_subset_right, inter_subset_left]

/-- An annulus lies on the side of its parity. -/
theorem annulus_subset_side (k : ℕ) : S.annulus k ⊆ S.side (decide (Odd k)) := by
  by_cases hk : Odd k
  · rw [decide_eq_true hk]
    exact S.annulus_subset_pieceOne hk
  · rw [decide_eq_false hk]
    exact S.annulus_subset_pieceTwo (Nat.not_odd_iff_even.1 hk)

variable [PathConnectedSpace S.surface] (x₀ : S.surface)

/-- The group of a side. -/
abbrev SideGroup (b : Bool) : Type _ :=
  FundamentalGroup (S.side b) (Set.inclusion (S.surface_subset_side b) x₀)

/-- The group of the surface in that of a side. -/
def sideIncl (b : Bool) : FundamentalGroup S.surface x₀ →* S.SideGroup x₀ b :=
  FundamentalGroup.map ⟨Set.inclusion (S.surface_subset_side b), continuous_inclusion _⟩ x₀

/-- The group of a side in that of the manifold. -/
def sideHom (b : Bool) : S.SideGroup x₀ b →* FundamentalGroup M (x₀ : M) :=
  FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.side b, M))
    (Set.inclusion (S.surface_subset_side b) x₀)

/-- The strand across the annulus `k`, on its side. -/
def sideStrand (k : ℕ) : S.SideGroup x₀ (decide (Odd k)) :=
  S.strand x₀ (S.surface_subset_side _) k (S.annulus_subset_side k)

omit [PathConnectedSpace S.surface] in
/-- The surface on a side in the manifold. -/
theorem sideHom_sideIncl (b : Bool) (d : FundamentalGroup S.surface x₀) :
    S.sideHom x₀ b (S.sideIncl x₀ b d) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀ d := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
  rfl

/-- A strand on its side is the segment across its annulus. -/
theorem sideHom_sideStrand (k : ℕ) :
    S.sideHom x₀ _ (S.sideStrand x₀ k) = S.globalClass x₀ (0, (k : ℤ)) (0, ((k + 1 : ℕ) : ℤ)) :=
  S.map_planeClass x₀ (S.surface_subset_side _) (0, (k : ℤ)) (0, ((k + 1 : ℕ) : ℤ))
    fun _ hz => S.annulus_subset_side k (S.mapsTo_segment_strand k hz)

variable (hM : TopManifold.IsTopologicalManifold 3 M)
  (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  (hinj : Function.Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))

include hM h₁ h₂ hflat in
/-- The manifold maps to the amalgam of the two sides. -/
theorem exists_hom_pushout :
    ∃ ψ : FundamentalGroup M (x₀ : M) →* PushoutI (S.sideIncl x₀),
      ∀ b g, ψ (S.sideHom x₀ b g) = PushoutI.of b g := by
  obtain ⟨ψ, hp, hm⟩ := S.exists_hom_manifold x₀ hM h₁ h₂ hflat
    (PushoutI.of (φ := S.sideIncl x₀) true) (PushoutI.of (φ := S.sideIncl x₀) false)
    (fun d => (PushoutI.of_apply_eq_base (S.sideIncl x₀) true d).trans
      (PushoutI.of_apply_eq_base (S.sideIncl x₀) false d).symm)
  refine ⟨ψ, fun b g => ?_⟩
  cases b
  · exact DFunLike.congr_fun hm g
  · exact DFunLike.congr_fun hp g

omit [PathConnectedSpace S.surface] in
include hinj in
/-- The surface injects in both sides. -/
theorem injective_sideIncl (b : Bool) : Function.Injective (S.sideIncl x₀ b) := fun d d' h =>
  hinj (by rw [← S.sideHom_sideIncl x₀ b, ← S.sideHom_sideIncl x₀ b, h])

include hM h₁ h₂ hflat hinj in
/-- Both sides inject in the manifold. -/
theorem injective_sideHom (b : Bool) : Function.Injective (S.sideHom x₀ b) := by
  obtain ⟨ψ, hψ⟩ := S.exists_hom_pushout x₀ hM h₁ h₂ hflat
  intro g g' h
  exact PushoutI.of_injective (S.injective_sideIncl x₀ hinj) b (by rw [← hψ, ← hψ, h])

include hM h₁ h₂ hflat hinj in
/-- **The pieces inject.** -/
theorem injective_pieceHom :
    Function.Injective (S.pieceHomOne x₀) ∧ Function.Injective (S.pieceHomTwo x₀) :=
  ⟨S.injective_sideHom x₀ hM h₁ h₂ hflat hinj true,
    S.injective_sideHom x₀ hM h₁ h₂ hflat hinj false⟩

/-- A class from one integral point to itself is trivial. -/
theorem globalClass_self (P : ℤ × ℤ) : S.globalClass x₀ P P = 1 :=
  left_eq_mul.1 (S.globalClass_mul x₀ P P P).symm

/-- The class of the segment back is the inverse. -/
theorem globalClass_inv (P Q : ℤ × ℤ) : (S.globalClass x₀ P Q)⁻¹ = S.globalClass x₀ Q P :=
  inv_eq_of_mul_eq_one_left ((S.globalClass_mul x₀ P Q P).trans (S.globalClass_self x₀ P))

variable (hs : ∀ k, 0 < k → S.sideStrand x₀ k ∉ (S.sideIncl x₀ (decide (Odd k))).range)

include hs in
/-- A vertical segment is an alternating product of strands. -/
theorem exists_list_vertical {ψ : FundamentalGroup M (x₀ : M) →* PushoutI (S.sideIncl x₀)}
    (hψ : ∀ b g, ψ (S.sideHom x₀ b g) = PushoutI.of b g) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    ∃ L : List (Σ b, S.SideGroup x₀ b), L.length = n ∧
      L.IsChain (fun u v => u.1 ≠ v.1) ∧ (∀ u ∈ L, u.2 ∉ (S.sideIncl x₀ u.1).range) ∧
      (∀ u ∈ L.head?, u.1 = decide (Odd (p + n - 1))) ∧
      (L.map fun u => PushoutI.of (φ := S.sideIncl x₀) u.1 u.2).prod =
        ψ (S.globalClass x₀ (0, (p : ℤ)) (0, ((p + n : ℕ) : ℤ))) := by
  induction n with
  | zero => exact ⟨[], rfl, List.isChain_nil, by simp, by simp,
      ((congrArg ψ (S.globalClass_self x₀ (0, (p : ℤ)))).trans (map_one ψ)).symm⟩
  | succ n ih =>
    obtain ⟨L, hlen, hchain, hred, hhead, hprod⟩ := ih
    refine ⟨⟨_, S.sideStrand x₀ (p + n)⟩ :: L, by simp [hlen],
      List.isChain_cons.2 ⟨fun u hu => ?_, hchain⟩, ?_, ?_, ?_⟩
    · have hn : 0 < n := by
        rcases L with - | ⟨v, L⟩
        · simp at hu
        · simp at hlen; omega
      rw [hhead u hu]
      simp only [ne_eq, decide_eq_decide, Nat.odd_iff]
      omega
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hs (p + n) (by omega)
      · exact hred u hu
    · intro u hu
      cases hu
      rfl
    · rw [List.map_cons, List.prod_cons, hprod, ← hψ, sideHom_sideStrand, ← map_mul,
        S.globalClass_mul]
      rfl

include hM h₁ h₂ hflat hinj hs in
/-- A segment crossing annuli upwards comes from a side only when it crosses one, of that side. -/
theorem eq_one_of_vertical_mem_range {p n : ℕ} (hp : 0 < p) (hn : 0 < n) {b : Bool}
    (h : S.globalClass x₀ (0, (p : ℤ)) (0, ((p + n : ℕ) : ℤ)) ∈ (S.sideHom x₀ b).range) :
    n = 1 ∧ b = decide (Odd p) := by
  obtain ⟨ψ, hψ⟩ := S.exists_hom_pushout x₀ hM h₁ h₂ hflat
  obtain ⟨L, hlen, hchain, hred, hhead, hprod⟩ := S.exists_list_vertical x₀ hs hψ hp n
  obtain ⟨g, hg⟩ := h
  have hmem : (L.map fun u => PushoutI.of (φ := S.sideIncl x₀) u.1 u.2).prod ∈
      (PushoutI.of (φ := S.sideIncl x₀) b).range := ⟨g, by rw [← hψ, hg, hprod]⟩
  have hφ := S.injective_sideIncl x₀ hinj
  have hn1 : n = 1 := by
    by_contra hne
    exact PushoutI.listProd_notMem_range_of_two_le hφ (by omega) hchain hred b hmem
  refine ⟨hn1, ?_⟩
  by_contra hb
  refine PushoutI.listProd_notMem_range hφ (List.ne_nil_of_length_pos (hlen ▸ hn)) hchain hred
    (fun u hu => ?_) hmem
  rw [hhead u hu, hn1, Nat.add_sub_cancel]
  exact fun e => hb e.symm

include hM h₁ h₂ hflat hinj hs in
/-- **One strand at most.** A vertical segment of the torus comes from a side only when it
crosses no annulus or one of that side. -/
theorem eq_of_vertical_mem_range {p q : ℤ} {b : Bool}
    (h : S.globalClass x₀ (0, p) (0, q) ∈ (S.sideHom x₀ b).range) :
    q = p ∨ (q = p + 1 ∧ b = decide (Odd p)) ∨ (p = q + 1 ∧ b = decide (Odd q)) := by
  have key : ∀ p q : ℤ, p < q → S.globalClass x₀ (0, p) (0, q) ∈ (S.sideHom x₀ b).range →
      q = p + 1 ∧ b = decide (Odd p) := by
    intro p q hpq h
    have hnum : (0 : ℤ) < S.num := Int.natCast_pos.2 S.num_pos
    set N : ℤ := |p| + 1
    obtain ⟨p', hp'⟩ : ∃ p' : ℕ, (p' : ℤ) = p + 2 * S.num * N :=
      ⟨_, Int.toNat_of_nonneg (by nlinarith [abs_nonneg p, neg_abs_le p])⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = q - p := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    have hp0 : 0 < p' := by
      have : (0 : ℤ) < p + 2 * S.num * N := by nlinarith [abs_nonneg p, neg_abs_le p]
      omega
    rw [← S.globalClass_add x₀ (0, p) (0, q) 0 N] at h
    simp only [Prod.mk_add_mk, add_zero] at h
    rw [← hp', show q + 2 * S.num * N = ((p' + n : ℕ) : ℤ) by push_cast; omega] at h
    obtain ⟨h1, h2⟩ := S.eq_one_of_vertical_mem_range x₀ hM h₁ h₂ hflat hinj hs hp0 (by omega) h
    refine ⟨by omega, h2.trans (decide_eq_decide.2 ?_)⟩
    rw [← Int.odd_coe_nat, hp', Int.odd_add]
    simp
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact Or.inr (Or.inl (key p q hpq h))
  · exact Or.inl rfl
  · refine Or.inr (Or.inr (key q p hqp ?_))
    rw [← S.globalClass_inv x₀]
    exact inv_mem h

end CyclicSurgery.Split

end
