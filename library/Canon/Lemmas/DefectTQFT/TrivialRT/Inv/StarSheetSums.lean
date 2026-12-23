/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarContract

/-!
# Contractions sheet by sheet at a cut edge of a line

The factors at a cut edge of a line are, for each sheet, a number times the action of an element.
They are contracted sheet by sheet; both on the complex and on the starred one a sheet acts by
the element of its triangle.

## Main results

* `DefectTQFT.indexSum_prod_act`: the contraction sheet by sheet;
* `DefectTQFT.sheetWord_mul`: two edges act by one product;
* `DefectTQFT.CutTriangle.indexSum_cut_sheet`, `DefectTQFT.CutTriangle.indexSum_halves_sheet`: one
  sheet on the complex and on the starred one.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k]

/-- Numbers times the actions of all sheets are contracted sheet by sheet. -/
theorem indexSum_prod_act {x : LineMultimodule k} {r : Slot → ℕ} {β : Slot → ℕ}
    (S : Fin x.size → Finset Slot) (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (f : Fin x.size → (Slot → ℕ) → k) (g : ∀ i, (Slot → ℕ) → (x.sheet i).surface.carrier)
    (hlocal : ∀ i, ∀ γ γ' : Slot → ℕ, (∀ l, (∀ j, j ≠ i → l ∉ S j) → γ l = γ' l) →
      f i γ = f i γ' ∧ g i γ = g i γ')
    (G : ∀ i, (x.sheet i).surface.carrier)
    (hsum : ∀ i (ψ : (x.sheet i).surface.carrier →ₗ[k] k) (β' : Slot → ℕ),
      (∀ l, (∀ j, l ∉ S j) → β' l = β l) →
        indexSum (S i) r (fun γ => f i γ * ψ (g i γ)) β' = ψ (G i))
    (φ : Module.End k x.carrier →ₗ[k] k) :
    indexSum (univ.biUnion S) r
        (fun γ => (∏ i, f i γ) * φ (List.ofFn fun i => x.act i (g i γ)).prod) β =
      φ (List.ofFn fun i => x.act i (G i)).prod := by
  classical
  have H : ∀ l : List (Fin x.size), l.Nodup → ∀ (φ : Module.End k x.carrier →ₗ[k] k)
      (β' : Slot → ℕ), (∀ a, (∀ j, a ∉ S j) → β' a = β a) →
      indexSum (l.toFinset.biUnion S) r
          (fun γ => (l.map fun i => f i γ).prod * φ (l.map fun i => x.act i (g i γ)).prod) β' =
        φ (l.map fun i => x.act i (G i)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro hl φ β' hβ'
      obtain ⟨hil, hl⟩ := List.nodup_cons.1 hl
      have hdi : Disjoint (S i) (l.toFinset.biUnion S) := (disjoint_biUnion_right ..).2 fun j hj =>
        hd i j fun h => hil (h ▸ List.mem_toFinset.1 hj)
      rw [List.toFinset_cons, biUnion_insert, indexSum_union hdi]
      refine (indexSum_congr fun γ _ hγ => ?_).trans
        (hsum i (φ ∘ₗ LinearMap.mulRight k (l.map fun j => x.act j (G j)).prod ∘ₗ x.act i) β' hβ')
      refine (indexSum_congr (F' := fun δ => f i γ * ((l.map fun j => f j δ).prod *
        (φ ∘ₗ LinearMap.mulLeft k (x.act i (g i γ))) (l.map fun j => x.act j (g j δ)).prod))
          fun δ _ hδ => ?_).trans ?_
      · obtain ⟨hf, hg⟩ := hlocal i δ γ fun a ha => hδ a fun ha' => by
          obtain ⟨j, hj, haj⟩ := mem_biUnion.1 ha'
          exact ha j (fun h => hil (h ▸ List.mem_toFinset.1 hj)) haj
        simp only [List.map_cons, List.prod_cons, hf, hg, LinearMap.comp_apply,
          LinearMap.mulLeft_apply, mul_assoc]
      · rw [indexSum_mul (G := fun _ => f i γ) fun _ _ => rfl,
          ih hl _ γ fun a ha => (hγ a (ha i)).trans (hβ' a ha)]
        rfl
  have key := H (List.finRange x.size) (List.nodup_finRange _) φ β fun _ _ => rfl
  simp only [← List.ofFn_eq_map, Fin.prod_ofFn] at key
  rwa [show (List.finRange x.size).toFinset = univ from
    eq_univ_of_forall fun i => by simp] at key

/-- The actions of all sheets at the two halves of an edge multiply sheet by sheet. -/
theorem sheetWord_mul (x : LineMultimodule k) (b a : Fin x.size → ℕ) :
    sheetWord x b * sheetWord x a = (List.ofFn fun i => x.act i
      (if (x.sheet i).sign = 1
        then (x.sheet i).surface.copairingVec (b i) * (x.sheet i).surface.copairingVec (a i)
        else (x.sheet i).surface.copairingVec (a i) *
          (x.sheet i).surface.copairingVec (b i))).prod := by
  set B : Fin x.size → Module.End k x.carrier := fun i =>
    x.act i ((x.sheet i).surface.copairingVec (b i)) with hB
  set C : Fin x.size → Module.End k x.carrier := fun i =>
    x.act i ((x.sheet i).surface.copairingVec (a i)) with hC
  have hact : ∀ i, x.act i (if (x.sheet i).sign = 1
      then (x.sheet i).surface.copairingVec (b i) * (x.sheet i).surface.copairingVec (a i)
      else (x.sheet i).surface.copairingVec (a i) * (x.sheet i).surface.copairingVec (b i)) =
      B i * C i := fun i => by
    split_ifs with hs <;> rw [x.act_mul]
    · rw [if_pos hs]
    · rw [if_neg hs]
  have key : ∀ l : List (Fin x.size), l.Nodup →
      (l.map B).prod * (l.map C).prod = (l.map fun i => B i * C i).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro hl
      obtain ⟨hil, hl⟩ := List.nodup_cons.1 hl
      have hcomm : Commute (l.map B).prod (C i) :=
        Commute.list_prod_left _ _ fun y hy => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
          exact x.act_comm j i (fun h => hil (h ▸ hj)) _ _
      simp only [List.map_cons, List.prod_cons]
      rw [← ih hl, mul_assoc (B i), ← mul_assoc (l.map B).prod, hcomm.eq]
      simp only [mul_assoc]
  simp only [sheetWord, hact, List.ofFn_eq_map]
  exact key _ (List.nodup_finRange _)

variable {A : StratifiedComplex (trivialRTLabel k) 0} {p q w : ℕ} {E E' : NetEnds k}
  (hpq : p ≠ q) (hw : w ∉ A.vertices)

namespace CutTriangle

variable {T : Finset ℕ} {σ : SurfaceLabel k} {x y r : ℕ} (hT : CutTriangle A p q T σ x y r)
include hpq hw hT

/-- One sheet on the complex acts by the element of its triangle. -/
theorem indexSum_cut_sheet (c : GraphChoices A) {β α : Slot → ℕ}
    (hβ : ∀ s f : Finset ℕ, f ≠ {p, q} → β (.inl (s, f)) = α (.inl (s, f)))
    (ψ : σ.carrier →ₗ[k] k) :
    indexSum {.inl (T, {p, q})} (netRank A) (fun γ => c.triangleAt E (γ ∘ starSlot p q w) T *
        ψ (σ.copairingVec (γ (.inl (T, {p, q}))))) β =
      ψ (eulerPow σ (c.netExponent E T) *
        (σ.vec (α (.inl ({x, w, r}, {r, x}))) * σ.vec (α (.inl ({w, y, r}, {y, r}))))) := by
  obtain ⟨hxw, hyw, hrw⟩ := hT.ne_new hpq hw
  have hr : r ∉ ({p, q} : Finset ℕ) := by
    rw [← hT.pair_eq]
    simp [hT.left.symm, hT.right.symm]
  have h1 : ({r, x} : Finset ℕ) ≠ {p, q} := fun h => hr (h ▸ mem_insert_self r _)
  have h2 : ({y, r} : Finset ℕ) ≠ {p, q} := fun h => hr (h ▸ by simp)
  have hrk : netRank A (.inl (T, {p, q})) = σ.rank := by
    simp only [netRank, slotRank, Sum.elim_inl, hT.label_eq]
    rfl
  simp only [indexSum_singleton, hrk, hT.triangleAt_eq hpq hw, Function.update_apply,
    Sum.inl.injEq, Prod.mk.injEq, h1, h2, and_false, if_false, if_true, hβ _ _ h1, hβ _ _ h2]
  conv_rhs => rw [← _root_.one_mul (eulerPow σ _ * _), ← σ.sum_counit_smul_copairingVec _ 1]
  simp only [map_sum, map_smul, smul_eq_mul, _root_.mul_one]

/-- One sheet on the starred complex acts by the element of the cut triangle: the halves are
taken in the order of the listing. -/
theorem indexSum_halves_sheet (he : {p, q} ∈ A.faces) (hE : NetEnds.IsStarred A p q w E E')
    (hA : A.HasFacets ↑E.faces) {c : GraphChoices A} {c' : GraphChoices (A.starEdge p q w)}
    (hexp : c'.netExponent E' {x, w, r} + c'.netExponent E' {w, y, r} - 2 = c.netExponent E T)
    {β α : Slot → ℕ} (hβ : ∀ s f : Finset ℕ, w ∉ f → β (.inl (s, f)) = α (.inl (s, f)))
    (ψ : σ.carrier →ₗ[k] k) :
    indexSum {.inl ({x, w, r}, {x, w}), .inl ({w, y, r}, {y, w})}
        (netRank (A.starEdge p q w)) (fun γ => c'.piecesAt p q w E' γ T *
          ψ (σ.copairingVec (γ (.inl ({x, w, r}, {x, w}))) *
            σ.copairingVec (γ (.inl ({w, y, r}, {y, w}))))) β =
      ψ (eulerPow σ (c.netExponent E T) *
        (σ.vec (α (.inl ({x, w, r}, {r, x}))) * σ.vec (α (.inl ({w, y, r}, {y, r}))))) := by
  obtain ⟨hxw, hyw, hrw⟩ := hT.ne_new hpq hw
  obtain ⟨l1, l2, -⟩ := hT.label_pieces hpq hw
  have hne := hT.ne hpq
  have hr : ∀ {s f : Finset ℕ}, (A.starEdge p q w).label s = some ⟨2, σ⟩ →
      netRank (A.starEdge p q w) (.inl (s, f)) = σ.rank := fun {s f} hl => by
    simp only [netRank, slotRank, Sum.elim_inl, hl]
    rfl
  have hfe : ({x, w} : Finset ℕ) ≠ {y, w} := fun hh => by
    simpa [hne, hxw] using (hh.le (mem_insert_self x {w}) :)
  have hw1 : w ∉ ({r, x} : Finset ℕ) := by simp [hrw.symm, hxw.symm]
  have hw2 : w ∉ ({y, r} : Finset ℕ) := by simp [hrw.symm, hyw.symm]
  have hf : ∀ f g : Finset ℕ, w ∉ f → w ∈ g → f ≠ g := fun f g h1 h2 h => h1 (h ▸ h2)
  rw [indexSum_insert (by simp [hfe]), hr l1]
  simp only [indexSum_singleton, hr l2, piecesAt, hT.indexSum_spoke hpq hw he hE hA, hexp,
    Function.update_apply, Sum.inl.injEq, Prod.mk.injEq, hfe, hfe.symm,
    hf _ _ hw1 (show w ∈ ({x, w} : Finset ℕ) by simp),
    hf _ _ hw1 (show w ∈ ({y, w} : Finset ℕ) by simp),
    hf _ _ hw2 (show w ∈ ({x, w} : Finset ℕ) by simp),
    hf _ _ hw2 (show w ∈ ({y, w} : Finset ℕ) by simp),
    and_false, if_false, if_true, hβ _ _ hw1, hβ _ _ hw2]
  conv_rhs => rw [← σ.sum_cut_line_edge (eulerPow σ _ * _)]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [sum_comm]

end CutTriangle

end DefectTQFT
