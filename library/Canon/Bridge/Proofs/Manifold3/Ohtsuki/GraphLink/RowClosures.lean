/-
Products of boxes along a matching close to links along trivalent graphs.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.ClosureBracket
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.GraphLayout
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.GraphRow
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.StrandOrders
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.StrandRelabel
import Canon.Other.Proofs.Lemmas.FiniteType.BraidSymbol.ChordValue

/-!
# The graded pieces are spanned by links along graphs

For every order of the strands of a matching without loops a product of boxes, their signs given
by the order, closes to a link along a trivalent graph. All signs reduce to these, so that, the
comparisons with the filtration by Y-graphs given, these links span the step `3 n` of Ohtsuki's
filtration modulo the next one.

## Main results

* `Manifold3.exists_sign_matchedAlternation_mem`: the signs that come from orders.
* `Manifold3.iSup_asFiltration_le_sup_span_trivalentGraphLinks`: the reduction.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Manifold3

open Canon Canon.BraidGroup

/-- There is a sign such that signs that come from an order of the strands give brackets of links
along trivalent graphs. -/
theorem exists_sign_matchedAlternation_mem : ∃ σ : Bool, ∀ {n : ℕ}, 0 < n →
    ∀ {τ : Equiv.Perm (Fin (2 * n) × Fin 3)}, Involutive τ → (∀ a, τ a ≠ a) →
    ∀ {t : Fin (2 * n) → Fin 3 → Fin (3 * n)},
    (∀ a b : Fin (2 * n) × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b) →
    (∀ p, ∃ v k, t v k = p) → (∀ v, Injective (t v)) → ∀ ε, IsOrdered t σ ε →
      matchedAlternation t ε ∈
        (graphBrackets n).map (Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv) ⊔
          yGraphFiltration ℚ (2 * n + 1) := by
  obtain ⟨σ, hσ⟩ := GraphLink.exists_boxes_slotMotion
  refine ⟨σ, fun {n} hn {τ} hτ hne {t} ht hsurj hinj ε ⟨g, π, hmono, hcls⟩ => ?_⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨Λ, hΛ⟩ := GraphLink.exists_layout (t := fun v => g ∘ t v) hτ hne
    (fun a b => g.injective.eq_iff.trans (ht a b))
    (fun p => by obtain ⟨v, k, h⟩ := hsurj (g.symm p); exact ⟨v, k, by simp [h]⟩) hmono
  obtain ⟨x, w, hw, hx, hrow⟩ := hσ (by omega) Λ
  have hd : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (show 0 < 2 * n by omega)
  obtain ⟨G, L', e, hG, hiso, _, _, hL⟩ := GraphLink.exists_graphClasper_row Λ hd
  -- the braid that numbers the strands by the order
  obtain ⟨u, hu⟩ := exists_toPerm_eq g
  have hx' : ∀ v, modTerm (pureBraidGroup (3 * n)) 2 (x v) =
      modTerm (pureBraidGroup (3 * n)) 2 (conjPureHom u (signedBox (t v ∘ π v) σ)) := fun v => by
    rw [hx, eq_comm, hΛ]
    suffices h : modTerm (pureBraidGroup (3 * n)) 2 (conjPureHom u (signedBox (t v ∘ π v) true)) =
        modTerm (pureBraidGroup (3 * n)) 2 (signedBox ((g ∘ t v) ∘ π v) true) by
      cases σ
      · simp only [← Bool.not_true, signedBox_not, map_inv, h]
      · exact h
    refine modTerm_two_eq_iff.2 ?_
    rw [coe_conjPure, coe_signedBox, coe_signedBox, cond_true, cond_true]
    have hi := (hinj v).comp (π v).injective
    simpa [hu, comp_apply] using conj_tripleBox_mul_inv_mem (hi.ne (by decide : (0 : Fin 3) ≠ 1))
      (hi.ne (by decide : (1 : Fin 3) ≠ 2)) u
  have hser : ∀ v, x v ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (3 * n))) 1 :=
    fun v => by
      have h := mul_mem (Subgroup.lowerCentralSeries_antitone _ one_le_two
        ((mk'_eq_iff _).1 (hx v))) (signedBox_mem (Λ.pos v) σ)
      rwa [inv_mul_cancel_right] at h
  have hprod : (List.ofFn x).prod ∈
      Subgroup.lowerCentralSeries (⊤ : Subgroup (pureBraidGroup (3 * n))) 1 :=
    list_prod_mem fun y hy => by obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hy; exact hser v
  have hbr := fullAlternation_mem_graphBrackets hG (coe_mem_pureSeries hprod) hw
    ((hrow _ le_rfl hd).trans hiso.symm) hL
  have hj : 3 * (2 * n) ≤ 2 * (3 * n) := by omega
  have h₁ := fullAlternation_eq_of_modTerm hj hprod
    (β' := conjPureHom u (List.ofFn fun v => signedBox (t v ∘ π v) σ).prod) (by
      simp only [map_list_prod, List.map_ofFn]
      congr 2
      exact funext fun v => (hx' v).symm)
  rw [fullAlternation_conj] at h₁
  have h₂ := fullAlternation_eq_of_modTerm hj
    (β := (List.ofFn fun v => signedBox (t v ∘ π v) σ).prod)
    (β' := (List.ofFn fun v => signedBox (t v) (ε v)).prod)
    (list_prod_mem fun y hy => by obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hy; exact signedBox_mem _ _)
    (by
      simp only [map_list_prod, List.map_ofFn]
      congr 2
      exact funext fun v => (hcls v).symm)
  have h := add_mem (Submodule.mem_sup_right (S := (graphBrackets n).map
    (Finsupp.lmapDomain ℚ ℚ HomologySphereClass.otherEquiv)) (add_mem h₂ h₁))
    (Submodule.mem_sup_left hbr)
  simpa [matchedAlternation] using h

/-- The links along trivalent graphs span the step `3 n` of Ohtsuki's filtration modulo the next
one, the comparisons with the filtration by Y-graphs given. -/
theorem iSup_asFiltration_le_sup_span_trivalentGraphLinks (n : ℕ)
    (hT1 : algebraicallySplitFiltration ℚ (3 * n) ≤ yGraphFiltration ℚ (2 * n))
    (hT2 : yGraphFiltration ℚ (2 * n + 1) ≤ algebraicallySplitFiltration ℚ (3 * n + 1)) :
    (⨆ j ≥ 3 * n, asFiltration ℚ j) ≤
      (⨆ j ≥ 3 * n + 1, asFiltration ℚ j) ⊔ graphBrackets n := by
  refine iSup_asFiltration_le_of_matchedAlternation n hT1 hT2 _
    fun τ hτ hne hloop t ht hsurj => ?_
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · intro ε
    refine Submodule.mem_sup_left ?_
    obtain ⟨k, δ, M, hk, hk₁, hδ, hkδ, htube, hnode⟩ := GraphLink.exists_scale
    let Λ : GraphLink.SlotLayout (2 * 0) (3 * 0) :=
      { pos := fun v => v.elim0
        mono := fun v => v.elim0
        place := ⟨fun x => x.1.elim0, fun a => a.1.elim0, fun x => x.1.elim0, fun a => a.1.elim0⟩
        pos_place := fun x => x.1.elim0 }
    obtain ⟨c, hc, hchart⟩ :=
      GraphLink.exists_isChartData Λ (fun _ => true) hk hk₁ hδ hkδ htube hnode
    obtain ⟨β, h⟩ := hchart c ⟨hc, le_rfl⟩
    obtain ⟨η, -, -, -, -, G, hG, _, _, htriv⟩ := GraphLink.exists_graphClasper_nodeMap h
    exact fullAlternation_mem_graphBrackets (n := 0) hG (one_mem _)
      (w := ([] : BraidWord (3 * 0))) rfl (e := Equiv.ofBijective _
        ⟨fun p => p.elim0, BraidWord.componentAt_surjective _⟩)
      (Link.isIsotopicMatching_refl _ _)
      fun L T _ => htriv (fun p => p.elim0) (fun p => p.elim0) L T fun p => p.elim0
  · obtain ⟨σ, hσ⟩ := exists_sign_matchedAlternation_mem
    exact matchedAlternation_mem_of_isOrdered (σ := σ) (by omega) hloop ht
      (GraphLink.injective_of_matching hloop ht) le_sup_right
      (hσ hn hτ hne ht hsurj (GraphLink.injective_of_matching hloop ht))

end Manifold3
