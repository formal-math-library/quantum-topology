import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.Order.CompletePartialOrder

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace AddMarks

variable {n : ℕ} {X : Type} [TopologicalSpace X]

omit [TopologicalSpace X] in
lemma vanish_anti {P P' : Set X} (h : P ⊆ P') : vanish (ZMod n) P' ≤ vanish (ZMod n) P :=
  fun _ hg x hx => hg x (h hx)

lemma gauge_mono {P P' : Set X} (h : P ⊆ P') : gauge (ZMod n) P' ≤ gauge (ZMod n) P :=
  AddSubgroup.map_mono (vanish_anti h)

lemma gam_anti {P P' : Set X} (h : P ⊆ P') : Gam (ZMod n) P' ≤ Gam (ZMod n) P :=
  inf_le_inf_right _ (vanish_anti h)

/-- restriction of a function to `P' \ P` -/
def rst (P P' : Set X) : (X → ZMod n) →+ ((P' \ P : Set X) → ZMod n) where
  toFun g s := g s
  map_zero' := rfl
  map_add' _ _ := rfl

/-- the class of the coboundary of a function, modulo gauge changes vanishing on `P'` -/
def cls (P' : Set X) : (X → ZMod n) →+ Bun (ZMod n) X P' :=
  (QuotientAddGroup.mk' (gauge (ZMod n) P')).comp cob

/-- forgetting the trivialisation at the points of `P' \ P` -/
def proj {P P' : Set X} (h : P ⊆ P') : Bun (ZMod n) X P' →+ Bun (ZMod n) X P :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (gauge_mono h)

lemma proj_mk {P P' : Set X} (h : P ⊆ P') (ρ : Coc (ZMod n) X) :
    proj h (ρ : Bun (ZMod n) X P') = (ρ : Bun (ZMod n) X P) := rfl

lemma proj_surj {P P' : Set X} (h : P ⊆ P') : Function.Surjective (proj (n := n) h) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H ρ => exact ⟨ρ, rfl⟩

lemma ker_cls (P' : Set X) :
    (cls (n := n) P').ker = vanish (ZMod n) P' ⊔ (cob (A := ZMod n) (X := X)).ker := by
  rw [← AddSubgroup.comap_map_eq]
  ext g
  exact QuotientAddGroup.eq_zero_iff (cob g)

lemma ker_proj {P P' : Set X} (h : P ⊆ P') :
    (proj (n := n) h).ker = (vanish (ZMod n) P).map (cls P') := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H ρ =>
    rw [AddMonoidHom.mem_ker, proj_mk, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, hgρ⟩
      have h1 : -cob g + ρ ∈ gauge (ZMod n) P' := QuotientAddGroup.eq.mp hgρ
      obtain ⟨g', hg', hg'e⟩ := h1
      refine ⟨g + g', add_mem hg (vanish_anti h hg'), ?_⟩
      rw [map_add, hg'e]
      abel

omit [TopologicalSpace X] in
lemma ker_rst {P P' : Set X} (h : P ⊆ P') :
    (rst (n := n) P P').ker ⊓ vanish (ZMod n) P = vanish (ZMod n) P' := by
  ext g
  simp only [AddSubgroup.mem_inf, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    by_cases hxP : x ∈ P
    · exact h2 x hxP
    · exact congrFun h1 ⟨x, hx, hxP⟩
  · intro hg
    exact ⟨funext fun s => hg s s.2.1, vanish_anti h hg⟩

omit [TopologicalSpace X] in
lemma map_rst (P P' : Set X) : (vanish (ZMod n) P).map (rst P P') = ⊤ := by
  classical
  refine eq_top_iff.mpr fun f _ => ?_
  refine ⟨fun x => if hx : x ∈ P' \ P then f ⟨x, hx⟩ else 0, fun x hx => ?_, ?_⟩
  · simp only [mem_sdiff, hx, not_true_eq_false, and_false, dite_false]
  · funext s
    simp only [rst, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Subtype.coe_prop, dite_true]

omit [TopologicalSpace X] in
lemma relIndex_rst {P P' : Set X} (h : P ⊆ P') (hfin : (P' \ P).Finite) :
    (vanish (ZMod n) P').relIndex (vanish (ZMod n) P) = n ^ (P' \ P).ncard := by
  have := hfin.to_subtype
  rw [← ker_rst (n := n) h, AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_ker, map_rst,
    AddSubgroup.card_top, Nat.card_fun, Nat.card_zmod, Nat.card_coe_set_eq]

lemma ker_cls_inf {P P' : Set X} (h : P ⊆ P') :
    (cls (n := n) P').ker ⊓ vanish (ZMod n) P = Gam (ZMod n) P ⊔ vanish (ZMod n) P' := by
  rw [ker_cls, sup_inf_assoc_of_le _ (vanish_anti h), Gam, sup_comm, inf_comm]

lemma vanish_inf_gam {P P' : Set X} (h : P ⊆ P') :
    vanish (ZMod n) P' ⊓ Gam (ZMod n) P = Gam (ZMod n) P' := by
  rw [Gam, Gam, ← inf_assoc, inf_eq_left.mpr (vanish_anti (n := n) h)]

lemma card_count {P P' : Set X} (h : P ⊆ P') (hfin : (P' \ P).Finite) :
    Nat.card (proj (n := n) h).ker * Nat.card (Gam (ZMod n) P) =
      n ^ (P' \ P).ncard * Nat.card (Gam (ZMod n) P') := by
  have hV'K : vanish (ZMod n) P' ≤ (cls (n := n) P').ker ⊓ vanish (ZMod n) P := by
    rw [ker_cls_inf h]
    exact le_sup_right
  have h1 := AddSubgroup.relIndex_mul_relIndex _ _ _ hV'K inf_le_right
  have h2 : ((cls (n := n) P').ker ⊓ vanish (ZMod n) P).relIndex (vanish (ZMod n) P) =
      Nat.card (proj (n := n) h).ker := by
    rw [AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_ker, ker_proj]
  have h4 : (vanish (ZMod n) P').relIndex ((cls (n := n) P').ker ⊓ vanish (ZMod n) P) =
      (Gam (ZMod n) P').relIndex (Gam (ZMod n) P) := by
    rw [ker_cls_inf h, AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right,
      vanish_inf_gam h]
  have h5 : Nat.card (Gam (ZMod n) P') * (Gam (ZMod n) P').relIndex (Gam (ZMod n) P) =
      Nat.card (Gam (ZMod n) P) := by
    rw [← AddSubgroup.relIndex_bot_left, ← AddSubgroup.relIndex_bot_left]
    exact AddSubgroup.relIndex_mul_relIndex _ _ _ bot_le (gam_anti h)
  rw [← h5, ← relIndex_rst h hfin, ← h1, h2, h4]
  ring

lemma card_fibre {P P' : Set X} (h : P ⊆ P') [Fintype (Bun (ZMod n) X P')]
    [DecidableEq (Bun (ZMod n) X P)] (x : Bun (ZMod n) X P) :
    Fintype.card {x' // proj h x' = x} = Nat.card (proj (n := n) h).ker := by
  obtain ⟨y, hy⟩ := proj_surj h x
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun x' => ⟨x'.1 - y, by rw [AddMonoidHom.mem_ker, map_sub, x'.2, hy, sub_self]⟩
      invFun := fun k => ⟨k.1 + y, by rw [map_add, k.2, hy, zero_add]⟩
      left_inv := fun x' => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun k => Subtype.ext (add_sub_cancel_right _ _) }

lemma inv_out {P P' : Set X} (h : P ⊆ P') (G : Coc (ZMod n) X → ℂ)
    (hG : ∀ ρ, ∀ g ∈ vanish (ZMod n) P, G (ρ + cob g) = G ρ) (x' : Bun (ZMod n) X P') :
    G (Quotient.out (proj h x')) = G (Quotient.out x') := by
  have hx : proj h x' = ((Quotient.out x' : Coc (ZMod n) X) : Bun (ZMod n) X P) := by
    conv_lhs => rw [← QuotientAddGroup.out_eq' x']
    rfl
  rw [hx]
  obtain ⟨⟨t, g, hg, rfl⟩, ht⟩ :=
    QuotientAddGroup.mk_out_eq_add (gauge (ZMod n) P) (Quotient.out x')
  rw [ht, hG _ g hg]

lemma sum_fibre {P P' : Set X} (h : P ⊆ P') [Fintype (Bun (ZMod n) X P')]
    [Fintype (Bun (ZMod n) X P)] (G : Coc (ZMod n) X → ℂ)
    (hG : ∀ ρ, ∀ g ∈ vanish (ZMod n) P, G (ρ + cob g) = G ρ) :
    ∑ x' : Bun (ZMod n) X P', G (Quotient.out x') =
      Nat.card (proj (n := n) h).ker * ∑ x : Bun (ZMod n) X P, G (Quotient.out x) := by
  classical
  simp_rw [← inv_out h G hG]
  rw [← Fintype.sum_fiberwise' (proj h) (fun x => G (Quotient.out x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_const, Finset.card_univ, card_fibre h x, nsmul_eq_mul]

end AddMarks

open DijkgraafWitten.AddMarks in
theorem avgAddMarks : AvgAddMarks n := by
  intro X _ P P' h hfin hB hG G hinv
  have hB' : Finite (Bun (ZMod n) X P) := Finite.of_surjective _ (proj_surj h)
  have hG' : Finite (Gam (ZMod n) P') :=
    Finite.of_injective _ (AddSubgroup.inclusion_injective (gam_anti h))
  have : Fintype (Bun (ZMod n) X P') := Fintype.ofFinite _
  have : Fintype (Bun (ZMod n) X P) := Fintype.ofFinite _
  have hc : (Nat.card (proj (n := n) h).ker : ℂ) * Nat.card (Gam (ZMod n) P) =
      (n : ℂ) ^ (P' \ P).ncard * Nat.card (Gam (ZMod n) P') := by
    exact_mod_cast card_count h hfin
  have h0 : (Nat.card (Gam (ZMod n) P) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h0' : (Nat.card (Gam (ZMod n) P') : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [avgP, finsum_eq_sum_of_fintype, sum_fibre h G hinv, inv_pow]
  field_simp
  linear_combination (-∑ x : Bun (ZMod n) X P, G (Quotient.out x)) * hc

end DijkgraafWitten
