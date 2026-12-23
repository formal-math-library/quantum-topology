/-
Godement's resolution of a presheaf whose sheaf is flasque.
-/
import Canon.Lemmas.DeligneWeight.Godement.Basic
import Mathlib.Order.Zorn

/-!
# Godement's resolution of a flasque sheaf

The sections of Godement's resolution over an open set are exact if the sheaf of the presheaf is
flasque.

## Main results

* `ComparisonTheorems.DeligneWeight.exists_forall_of_germ`: sections with a property of their germs exist
  if they can be extended to a neighbourhood of each point.
* `ComparisonTheorems.DeligneWeight.HasPrimitives.succ`: the resolution is exact on sections.
-/

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf Topology Filter

noncomputable section

namespace ComparisonTheorems.DeligneWeight

universe u v

/-- Let `q x s` be a property of the germ of the family `s` at `x`.  If a family with the property
at the points of an open set `U` agrees on `U`, near each point, with a family that has the property
near this point, then there is a family with the property at all points. -/
theorem exists_forall_of_germ {X : Type u} [TopologicalSpace X] {E : X → Type v}
    [∀ x, Nonempty (E x)] {q : X → (∀ x, E x) → Prop}
    (hq : ∀ {x s s'}, (∀ᶠ y in 𝓝 x, s y = s' y) → q x s → q x s') {W : Set X}
    (h : ∀ (U : Opens X) (s : ∀ x, E x), (∀ x ∈ U, q x s) → ∀ x ∈ W, ∃ s',
      ∀ᶠ y in 𝓝 x, q y s' ∧ (y ∈ U → s y = s' y)) : ∃ s, ∀ x ∈ W, q x s := by
  classical
  let r (a b : {p : Opens X × ∀ x, E x // ∀ x ∈ p.1, q x p.2}) : Prop :=
    a.1.1 ≤ b.1.1 ∧ ∀ x ∈ a.1.1, a.1.2 x = b.1.2 x
  obtain ⟨m, hm⟩ : ∃ m, ∀ a, r m a → r a m := by
    refine exists_maximal_of_chains_bounded (fun c hc => ?_) fun hab hbc =>
      ⟨hab.1.trans hbc.1, fun x hx => (hab.2 x hx).trans (hbc.2 x (hab.1 hx))⟩
    let s (x : X) : E x :=
      if hx : ∃ a ∈ c, x ∈ a.1.1 then hx.choose.1.2 x else Classical.arbitrary _
    have hs {a} (ha : a ∈ c) {x} (hx : x ∈ a.1.1) : a.1.2 x = s x := by
      have hx' : ∃ a ∈ c, x ∈ a.1.1 := ⟨a, ha, hx⟩
      rw [show s x = hx'.choose.1.2 x from dif_pos hx']
      obtain he | hr | hr : a = hx'.choose ∨ r a hx'.choose ∨ r hx'.choose a := by
        by_cases he : a = hx'.choose
        · exact .inl he
        · exact .inr (hc ha hx'.choose_spec.1 he)
      · rw [← he]
      · exact hr.2 x hx
      · exact (hr.2 x hx'.choose_spec.2).symm
    refine ⟨⟨(⨆ a : c, a.1.1.1, s), fun x hx => ?_⟩, fun a ha =>
      ⟨le_iSup (fun a : c => a.1.1.1) ⟨a, ha⟩, fun x hx => hs ha hx⟩⟩
    obtain ⟨⟨a, ha⟩, hx⟩ := Opens.mem_iSup.1 hx
    exact hq (eventually_of_mem (a.1.1.isOpen.mem_nhds hx) fun y hy => hs ha hy) (a.2 x hx)
  refine ⟨m.1.2, fun x hx => m.2 x ?_⟩
  obtain ⟨s', hs'⟩ := h m.1.1 m.1.2 m.2 x hx
  obtain ⟨V, hV, ho, hxV⟩ := eventually_nhds_iff.1 hs'
  let s (y : X) : E y := if y ∈ m.1.1 then m.1.2 y else s' y
  have hsV y (hy : y ∈ V) : s' y = s y := by
    by_cases hm : y ∈ m.1.1
    · rw [show s y = m.1.2 y from if_pos hm, (hV y hy).2 hm]
    · exact (if_neg hm).symm
  refine (hm ⟨(m.1.1 ⊔ ⟨V, ho⟩, s), ?_⟩ ⟨le_sup_left, fun y hy => (if_pos hy).symm⟩).1 (.inr hxV)
  rintro y (hy | hy)
  · exact hq (eventually_of_mem (m.1.1.isOpen.mem_nhds hy) fun z hz => (if_pos hz).symm) (m.2 y hy)
  · exact hq (eventually_of_mem (ho.mem_nhds hy) hsV) (hV y hy).1

variable {X : TopCat.{0}} {F : RationalPresheaf X}

variable (F) in
/-- Each cocycle of degree `n + 1` of Godement's resolution over an open set is the coboundary of a
section over the whole space. -/
def HasPrimitives (n : ℕ) : Prop :=
  ∀ (W : Opens X) (t : (godement F (n + 1)).obj (op W)),
    (godementCoboundary F (n + 1)).app (op W) t = 0 → ∃ s : (godement F n).obj (op ⊤),
      (godementCoboundary F n).app (op W) ((godement F n).map (homOfLE le_top).op s) = t

/-- If each cocycle of a degree is the coboundary of a section over the whole space, so is each
cocycle of the next degree. -/
theorem HasPrimitives.succ {n : ℕ} (h : HasPrimitives F n) : HasPrimitives F (n + 1) := by
  classical
  intro W t ht
  let P := godement F n
  let D := godementCoboundary F (n + 1)
  -- families over all points as sections over an open set
  let sec (s : ∀ x : X, P.stalk x) (V : Opens X) : (discontinuous P).obj (op V) := fun x => s x.1
  let q (x : X) (s : ∀ x : X, P.stalk x) : Prop := ∃ (V : Opens X) (hV : V ≤ W), x ∈ V ∧
    D.app (op V) (sec s V) = (godement F (n + 2)).map (homOfLE hV).op t
  have hqV {V : Opens X} (hV : V ≤ W) {s} (hs : ∀ x ∈ V, q x s) :
      D.app (op V) (sec s V) = (godement F (n + 2)).map (homOfLE hV).op t := by
    funext x
    obtain ⟨V', hV', hx, he⟩ := hs x.1 x.2
    have h₁ := congrFun (NatTrans.naturality_apply D
      (homOfLE (inf_le_left : V ⊓ V' ≤ V)).op (sec s V)) ⟨x.1, x.2, hx⟩
    have h₂ := congrFun (NatTrans.naturality_apply D
      (homOfLE (inf_le_right : V ⊓ V' ≤ V')).op (sec s V')) ⟨x.1, x.2, hx⟩
    exact h₁.symm.trans (h₂.trans (congrFun he ⟨x.1, hx⟩))
  obtain ⟨s, hs⟩ : ∃ s, ∀ x ∈ (W : Set X), q x s := by
    refine exists_forall_of_germ ?_ fun U s hs x hx => ?_
    · rintro x s s' he ⟨V, hV, hx, hs⟩
      obtain ⟨V', he, ho, hx'⟩ := eventually_nhds_iff.1 he
      refine ⟨V ⊓ ⟨V', ho⟩, inf_le_left.trans hV, ⟨hx, hx'⟩, ?_⟩
      have hss : sec s' (V ⊓ ⟨V', ho⟩) =
          (discontinuous P).map (homOfLE (inf_le_left : V ⊓ ⟨V', ho⟩ ≤ V)).op (sec s V) :=
        funext fun y => (he y.1 y.2.2).symm
      rw [hss]
      refine (NatTrans.naturality_apply D _ _).trans ?_
      rw [hs]
      rfl
    · obtain ⟨V, hV, hxV, r, hr⟩ :=
        (isStalkExact_godementCoboundary F (n + 1)).exists_restrict_eq ht hx
      let r' (y : X) : P.stalk y := if hy : y ∈ V then (r : ∀ y : V, P.stalk y.1) ⟨y, hy⟩ else 0
      have hr' : sec r' V = r := funext fun y => dif_pos y.2
      have hrV y (hy : y ∈ V) : q y r' := ⟨V, hV, hy, (congrArg _ hr').trans hr⟩
      have hUV : U ⊓ V ≤ W := inf_le_right.trans hV
      obtain ⟨e, he⟩ := h (U ⊓ V) (sec s _ - sec r' _) <| (map_sub (D.app _).hom _ _).trans <|
        sub_eq_zero.2 ((hqV hUV fun y hy => hs y hy.1).trans (hqV hUV fun y hy => hrV y hy.2).symm)
      let c : (discontinuous P).obj (op ⊤) := (godementCoboundary F n).app (op ⊤) e
      let c' (y : X) : P.stalk y := (c : ∀ y : (⊤ : Opens X), P.stalk y.1) ⟨y, trivial⟩
      have hc : D.app (op V) (sec c' V) = 0 :=
        (NatTrans.naturality_apply D (homOfLE le_top).op c).trans <| (congrArg _
          (congrArg (fun φ => φ.app (op ⊤) e) (godementCoboundary_comp F n))).trans
            (map_zero ((godement F (n + 2)).map (homOfLE le_top).op).hom)
      refine ⟨r' + c', eventually_of_mem (V.isOpen.mem_nhds hxV) fun y hy =>
        ⟨⟨V, hV, hy, ?_⟩, fun hyU => ?_⟩⟩
      · exact (map_add (D.app (op V)).hom (sec r' V) (sec c' V)).trans
          ((congrArg₂ _ ((congrArg _ hr').trans hr) hc).trans (add_zero _))
      · exact (sub_eq_iff_eq_add'.1 ((congrFun ((NatTrans.naturality_apply (godementCoboundary F n)
          (homOfLE le_top).op e).symm.trans he) ⟨y, hyU, hy⟩).symm))
  refine ⟨sec s ⊤, (hqV le_rfl hs).trans ?_⟩
  rfl

/-- The resolution is exact on sections in all degrees if it is in the first one. -/
theorem HasPrimitives.of_zero (h : HasPrimitives F 0) : ∀ n, HasPrimitives F n
  | 0 => h
  | n + 1 => (of_zero h n).succ

end ComparisonTheorems.DeligneWeight
