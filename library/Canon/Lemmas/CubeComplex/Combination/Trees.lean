/-
Separability from an action on a tree and combinations.
-/
import Canon.Lemmas.CubeComplex.Combination.ConvexHull
import Canon.Lemmas.CubeComplex.Filling.TreeQuasiconvex
import Canon.Lemmas.GroupTheory.TreeSeparability.Finite
import Canon.Lemmas.GroupTheory.QuasiconvexWalks
import Canon.Lemmas.GroupTheory.SubgroupSeparable.Basic

/-!
# One tree

A word-hyperbolic group acts properly and cofinitely on a halfspace system and, besides, on a
tree: without inversions, with finitely many edges at a node up to its stabiliser, quasiconvex
edge stabilisers and finite common stabilisers of two edges at a node. If separable quasiconvex
subgroups admit combinations in the halfspace system, a quasiconvex subgroup has them when its
parts fixing nodes have them.

A quasiconvex subgroup acts cofinitely on the subtree spanned by translates of a node; the
stabilisers of its nodes are quasiconvex, hence convex cocompact.

## Main results

* `CubeComplex.Agol.hasSeparableQuasiconvexSubgroups_of_tree`: one tree.
-/

open MulAction SimpleGraph SimpleGraph.IsTree

universe u

namespace CubeComplex.Agol

variable {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}
  [Finite (orbitRel.Quotient G V)] [Nonempty V]
  (hG : Group.IsWordHyperbolic G)
  (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
  (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
  (hstab : ∀ v : V, (stabilizer G v : Set G).Finite)
  (hcomb : HasCombinations X fun H : Subgroup G => Group.HasSeparableQuasiconvexSubgroups H)
  {S : Set G} (hfin : S.Finite) (hS : Subgroup.closure S = ⊤)

include hG hstep hnext hstab hcomb hfin hS in
/-- **One tree.** A quasiconvex subgroup has separable quasiconvex subgroups if its parts fixing
the nodes of an acylindrical tree with quasiconvex edge stabilisers have them. -/
theorem hasSeparableQuasiconvexSubgroups_of_tree {α : Type u} [MulAction G α] {T : SimpleGraph α}
    (hT : T.IsTree) (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a)
    (hloc : ∀ a, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B)
    (hedge : ∀ a b, T.Adj a b → (stabilizer G a ⊓ stabilizer G b).IsQuasiconvex S)
    (hacyl : ∀ a b c, T.Adj a b → T.Adj a c → b ≠ c →
      ((stabilizer G a ⊓ stabilizer G b ⊓ stabilizer G c : Subgroup G) : Set G).Finite)
    {H : Subgroup G} (hH : H.IsQuasiconvex S)
    (hnode : ∀ a : α, (H ⊓ stabilizer G a).IsQuasiconvex S →
      Group.HasSeparableQuasiconvexSubgroups (H ⊓ stabilizer G a : Subgroup G)) :
    Group.HasSeparableQuasiconvexSubgroups H := by
  classical
  obtain ⟨k, hk⟩ := Subgroup.exists_isCentredHyperbolic_mulCayley hG hfin hS
  have hqc : ∀ a, (H ⊓ stabilizer G a).IsQuasiconvex S := fun a => by
    obtain ⟨B, hB, hBa⟩ := hloc a
    exact hH.inf hS hfin hk
      (Filling.isQuasiconvex_stabilizer_of_tree hG hfin hS hT hadj hB hBa (hedge a))
  -- finitely many edges whose translates span the orbit of a node
  obtain ⟨R, hR, hRg, -⟩ := hH.exists_comparison hS hfin
  obtain ⟨v⟩ := hT.connected.nonempty
  obtain ⟨E, hE, hET, hEv, -⟩ := hT.exists_finite_spanning (hR.image ((↑) : H → G)) v
  set D := translateGraph H E with hD
  have hDT : D ≤ T := fun a b hab => by
    have aux : ∀ {a b : α}, (∃ l ∈ H, (l • a, l • b) ∈ E) → T.Adj a b := by
      rintro a b ⟨l, -, he⟩
      simpa using hadj l⁻¹ _ _ (hET _ he)
    exact hab.2.elim aux fun h => (aux h).symm
  have hvH : ∀ h ∈ H, D.Reachable v (h • v) := fun h hh =>
    translateGraph_reachable_of_closure (X := ((↑) : H → G) '' R)
      (by rw [← Subgroup.coe_subtype, ← MonoidHom.map_closure, hRg, ← MonoidHom.range_eq_map,
        Subgroup.range_subtype])
      (by rintro _ ⟨x, -, rfl⟩; exact x.2) (fun x hx => hEv H x hx) hh
  let C : SubMulAction H α :=
    { carrier := {a | D.Reachable v a}
      smul_mem' := fun h a ha =>
        (hvH h h.2).trans (translateGraph_reachable_smul h.2 ha) }
  let T' : SimpleGraph C := D.comap Subtype.val
  have hadj' : ∀ (h : H) (a b : C), T'.Adj a b → T'.Adj (h • a) (h • b) := by
    intro h a b hab
    have hab' : D.Adj (a : α) b := hab
    refine ⟨fun e => hab'.1 (MulAction.injective (h : G) e), hab'.2.imp ?_ ?_⟩ <;>
    · rintro ⟨l, hl, he⟩
      exact ⟨l * (h : G)⁻¹, H.mul_mem hl (H.inv_mem h.2),
        by simpa [mul_smul, Subgroup.smul_def] using he⟩
  have hreach : ∀ (a b : α) (_ : D.Walk a b) (ha : a ∈ C) (hb : b ∈ C),
      T'.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b w
    induction w with
    | nil => exact fun _ _ => Reachable.rfl
    | @cons a c b hac w ih =>
      intro ha hb
      have hc : c ∈ C := Reachable.trans ha hac.reachable
      exact (Adj.reachable (G := T') (u := ⟨a, ha⟩) (v := ⟨c, hc⟩) hac).trans (ih hc hb)
  have hT' : T'.IsTree := by
    have : Nonempty C := ⟨⟨v, Reachable.rfl⟩⟩
    refine ⟨⟨fun a b => ?_⟩, ?_⟩
    · obtain ⟨w⟩ := Reachable.trans (Reachable.symm a.2) b.2
      exact hreach _ _ w a.2 b.2
    · exact IsAcyclic.comap (G' := T) ⟨Subtype.val, fun h => hDT h⟩ Subtype.val_injective
        hT.isAcyclic
  let F : Set α := insert v (Prod.fst '' E ∪ Prod.snd '' E)
  have hF : F.Finite := ((hE.image _).union (hE.image _)).insert v
  have hcov : ∀ a, D.Reachable v a → ∃ h ∈ H, h • a ∈ F := fun a ha => by
    rcases eq_or_ne a v with hav | hav
    · exact ⟨1, H.one_mem, by simp [F, hav]⟩
    obtain ⟨w⟩ := Reachable.symm ha
    cases w with
    | nil => exact absurd rfl hav
    | cons hadj' _ =>
      obtain ⟨l, hl, he⟩ | ⟨l, hl, he⟩ := hadj'.2
      · exact ⟨l, hl, Or.inr (Or.inl ⟨_, he, rfl⟩)⟩
      · exact ⟨l, hl, Or.inr (Or.inr ⟨_, he, rfl⟩)⟩
  have hquot : Finite (orbitRel.Quotient H C) := by
    have : Finite {a : C | (a : α) ∈ F} :=
      (hF.preimage Subtype.val_injective.injOn).to_subtype
    refine Finite.of_surjective
      (fun a : {a : C | (a : α) ∈ F} => (⟦(a : C)⟧ : orbitRel.Quotient H C)) fun q => ?_
    induction q using Quotient.inductionOn with
    | h a =>
      obtain ⟨h, hh, hhF⟩ := hcov a a.2
      exact ⟨⟨(⟨h, hh⟩ : H) • a, hhF⟩, Quotient.sound ⟨⟨h, hh⟩, rfl⟩⟩
  have hloc' : ∀ a : C, ∃ B : Set C, B.Finite ∧
      ∀ b, T'.Adj a b → ∃ h : H, h • a = a ∧ h • b ∈ B := fun a => by
    let r : α × α → α := fun d =>
      if h : ∃ l ∈ H, l • (a : α) = d.1 then h.choose⁻¹ • d.2 else a
    refine ⟨Subtype.val ⁻¹' (r '' (E ∪ Prod.swap '' E)),
      ((hE.union (hE.image _)).image _).preimage Subtype.val_injective.injOn, fun b hab => ?_⟩
    have hab' : D.Adj (a : α) b := hab
    obtain ⟨l, hl, he⟩ : ∃ l ∈ H, (l • (a : α), l • (b : α)) ∈ E ∪ Prod.swap '' E := by
      obtain ⟨l, hl, he⟩ | ⟨l, hl, he⟩ := hab'.2
      exacts [⟨l, hl, Or.inl he⟩, ⟨l, hl, Or.inr ⟨_, he, rfl⟩⟩]
    have hex : ∃ j ∈ H, j • (a : α) = l • a := ⟨l, hl, rfl⟩
    refine ⟨⟨hex.choose⁻¹ * l, H.mul_mem (H.inv_mem hex.choose_spec.1) hl⟩, Subtype.ext ?_,
      ⟨_, he, ?_⟩⟩
    · change (hex.choose⁻¹ * l) • (a : α) = a
      rw [mul_smul, inv_smul_eq_iff, hex.choose_spec.2]
    · change r _ = (hex.choose⁻¹ * l) • (b : α)
      simp only [r, dif_pos hex, mul_smul]
  have heq : ∀ a : C, stabilizerIn H a = H ⊓ stabilizer G (a : α) := fun a => by
    ext g
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h.2, congrArg Subtype.val hh⟩
    · rintro ⟨hgH, hga⟩
      exact ⟨⟨g, hgH⟩, Subtype.ext hga, rfl⟩
  have hconv : ∀ {J : Subgroup G}, J.IsQuasiconvex S → IsConvexCocompact X J :=
    isConvexCocompact_of_isQuasiconvex hG hstep hnext hstab hfin hS
  refine hcomb H (hconv hH) C T' hT' hadj'
    (fun h a b hab e₁ e₂ => hinv (h : G) _ _ (hDT hab) (congrArg Subtype.val e₁)
      (congrArg Subtype.val e₂)) hquot hloc' (fun a => ?_) (fun a b _ => ?_)
    fun a b c hab hac hbc => ?_
  · beta_reduce
    rw [heq]
    exact ⟨hnode _ (hqc a), hconv (hqc a)⟩
  · rw [heq, heq]
    exact hconv ((hqc a).inf hS hfin hk (hqc b))
  · rw [heq, heq, heq]
    exact (hacyl _ _ _ (hDT hab) (hDT hac) fun e => hbc (Subtype.ext e)).subset
      fun g hg => ⟨⟨hg.1.1.2, hg.1.2.2⟩, hg.2.2⟩

end CubeComplex.Agol
