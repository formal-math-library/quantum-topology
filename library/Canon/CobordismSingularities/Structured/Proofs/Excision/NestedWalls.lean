import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkFamily
import Canon.CobordismSingularities.Structured.Proofs.Excision.ProductValues

/-!
# Walls over points of links are walls

The walls over a point of a link, put into the walls of the representative whose link it is, are
again walls along the link of their stratum: they are linear and injective as both are, and their
domain is that of the walls in the link, as the points and vectors of the nested link lie in the
link by its collar at the wall.

## Main results

* `CobordismSingularities.Structured.Excision.boxComb_addRadial`: combinations of box vectors
  without radial component.
* `CobordismSingularities.Structured.Excision.IsWalls.of_isOver`: the walls over a point of a link.
* `CobordismSingularities.Structured.Excision.IsWalls.radial_of_isOver`: they are zero on the
  radial vector.
-/

open Set Canon Canon.Bordism

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ}

/-- Combinations of box vectors without component in the radial direction do not see the radial
vector. -/
theorem boxComb_addRadial {P : Type} {c : ℕ} (K : ℕ) (r : Rep P n c) {a : Fin n → ℝ}
    (ha : ∀ d : Fin n, (d : ℕ) + 1 = c → a d = 0) :
    boxComb c (r.addRadial K).vec a = boxComb c r.vec a := by
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hd : (d : ℕ) + 1 = c
  · rw [ha d hd, zero_smul, zero_smul]
  · refine congrArg (a d • ·) ?_
    unfold boxFrame
    split_ifs with h
    · exact if_neg (show (⟨(d : ℕ) - c, _⟩ : Fin n).1 ≠ n - c by
        have := d.isLt
        dsimp only
        omega)
    · rfl

/-- Putting in the radial vector keeps walls. -/
theorem IsWalls.addRadial {X : ConfigShape n k} {i : Fin k} {β : StratumRep X i.succ}
    (hβ : IsWalls i β) (K : ℕ) : IsWalls i (β.addRadial K) where
  unique := hβ.unique
  injective := hβ.injective
  domain := hβ.domain
  empty := hβ.empty
  add_mem := hβ.add_mem
  smul_mem := hβ.smul_mem
  point_eq := hβ.point_eq
  support := hβ.support

/-- Combinations of box vectors lie in the span of the vectors. -/
theorem boxComb_mem_span {c : ℕ} (v : Fin n → Ambient n) (a : Fin n → ℝ) :
    boxComb c v a ∈ Submodule.span ℝ (range v) := by
  refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
  unfold boxFrame
  split_ifs
  · exact Submodule.subset_span (mem_range_self _)
  · exact Submodule.subset_span (mem_range_self _)
  · exact Submodule.zero_mem _

variable {X : ConfigShape n k} {I : Fin k} {w : StratumRep X I.succ} {i : Fin (I : ℕ)}
  {e pt : ℕ → ℝ} {r : StratumRep (X.cutLength I) i.succ}
  {r₁ : StratumRep X (i.castLE I.isLt.le).succ}

/-- **The walls over a point of a link are walls** into the coordinates of the link of its
stratum, when they use no others. -/
theorem IsWalls.of_isOver (hX : IsLinkData X) (hL : IsLinkFamily X) (hw : IsWalls I w)
    (hr : (e, r) ∈ X.link I w.frame i.succ) (h : IsOver w e r pt r₁)
    (hsupp : ∀ j : ℕ, ∀ x ∈ compWalls w.walls e r j,
      ∀ p ∉ range (linkCoord k (i : ℕ)), x.2.1 p = 0 ∧ x.2.2 p = 0) :
    IsWalls (i.castLE I.isLt.le) r₁ := by
  have hwr := hL.walls I w.frame i e r hr
  have hB : ∀ a b : Fin n → ℝ, boxComb ((i.succ : Fin ((I : ℕ) + 1)) : ℕ) r.vec (a + b) =
      boxComb _ r.vec a + boxComb _ r.vec b := fun a b ↦ (boxCombₗ _ r.vec).map_add a b
  refine
    { unique := fun j x hx x' hx' hxx ↦ ?_
      injective := fun j x hx x' hx' hxx hbox ↦ ?_
      domain := fun j e'' U ↦ ⟨?_, ?_⟩
      empty := fun j hj ↦ eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      add_mem := fun j e'' U U' q V V' hU hU' ↦ ?_
      smul_mem := fun j e'' U q V b hU ↦ ?_
      point_eq := fun j e'' U U' q q' V V' hU hU' ↦ ?_
      support := ?_ }
  · rw [h.walls] at hx hx'
    obtain ⟨p, u, pt₀, V₀, pt₁, V₁, hx₁, hx₀, hxp, hxe⟩ := hx
    obtain ⟨p', u', pt₀', V₀', pt₁', V₁', hx₁', hx₀', hxp', hxe'⟩ := hx'
    rw [← hxx] at hx₁' hx₀' hxp'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hwr.unique j _ hx₁ _ hx₁' rfl)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hw.unique _ _ hx₀ _ hx₀' rfl)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hw.unique _ _ hxp _ hxp' rfl)
    rw [hxe, hxe']
  · rw [h.walls] at hx hx'
    obtain ⟨p, u, pt₀, V₀, pt₁, V₁, hx₁, hx₀, hxp, hxe⟩ := hx
    obtain ⟨p', u', pt₀', V₀', pt₁', V₁', hx₁', hx₀', hxp', hxe'⟩ := hx'
    rw [← hbox] at hx₀' hxp'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hw.unique _ _ hx₀ _ hx₀' rfl)
    rw [hxe, hxe'] at hxx
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxx
    obtain rfl : pt₁ = pt₁' := sub_left_injective h₁
    obtain rfl : V₁ = V₁' := sub_left_injective h₂
    have he := hw.injective _ _ hxp _ hxp' rfl rfl
    obtain ⟨hep, heu⟩ := Prod.ext_iff.1 he
    obtain rfl : p = p' := add_left_cancel hep
    obtain rfl : u = u' := congrArg Prod.fst (add_right_cancel heu :)
    exact (hwr.injective j _ hx₁ _ hx₁' rfl hbox :)
  · rintro ⟨o, ho⟩
    rw [h.walls] at ho
    obtain ⟨p, u, _, _, _, _, ho, -⟩ := ho
    rw [h.frame]
    exact (hwr.domain j e'' U).1 ⟨_, ho⟩
  · rintro ⟨r'', hr'', hU⟩
    rw [h.frame] at hr''
    obtain ⟨⟨p, u⟩, hpu⟩ := (hwr.domain j e'' U).2 ⟨r'', hr'', hU⟩
    obtain ⟨p', r', hover⟩ := (hwr.addRadial (I : ℕ)).exists_offset_isOver hr''
    obtain rfl : p' = p := hwr.point_eq j e'' _ _ _ _ _ _ hover.offset hpu
    -- the point lies in the link, at the wall
    obtain ⟨O, -, hfO, c, hc, hcol⟩ := hL.collar I w.frame
    have hmem : (e + p', r') ∈ X.link I w.frame
        (j.castLE (Nat.succ_le_succ i.isLt.le)) := by
      have hrad : radialCoord (I : ℕ) i ∉ range (linkCoord (I : ℕ) (i : ℕ)) :=
        fun ⟨q, hq⟩ ↦ linkCoord_ne_radialCoord i.isLt q hq
      refine (hcol w.frame hfO i j (e + p') r' ?_).2
        ⟨e, r, hr, e'', r'', hr'', 0, p', le_rfl, hover, ?_⟩
      · have hp0 : p' (radialCoord (I : ℕ) i) = 0 :=
          ((hwr.addRadial (I : ℕ)).support j _ hover.offset _ hrad).1
        rw [Pi.add_apply, hL.wall_zero I w.frame i e r hr, hp0, zero_add]
        exact hc
      · rw [Pi.single_zero, add_zero, add_comm]
    -- the radial component is dropped
    let a' : Fin n → ℝ := fun d ↦ if (d : ℕ) = i then U.2 d else 0
    have ha' : ((0, a') : Ambient n) ∈ Submodule.span ℝ (range r''.vec) :=
      hX.exists_mem_span (i := i.castLE I.isLt.le) hr'' a' fun d hd ↦
        if_neg (show (d : ℕ) ≠ (i : ℕ) from fun e ↦ (lt_irrefl _ (e ▸ hd :)))
    obtain ⟨⟨q, V'⟩, hq⟩ := (hwr.domain j e'' _).2 ⟨r'', hr'', ha'⟩
    obtain rfl : q = p' := hwr.point_eq j e'' _ _ _ _ _ _ hq hover.offset
    obtain rfl : V' = 0 := hL.radial I w.frame i e r hr j e'' q V' a'
      (fun d hd ↦ if_neg hd) hq
    have hU' : U - (0, a') ∈ Submodule.span ℝ (range r''.vec) := Submodule.sub_mem _ hU ha'
    have hu : ((e'', U - (0, a')), (q, u)) ∈ r.walls j := by
      have := hwr.add_mem j e'' _ _ q _ _ hpu (hwr.smul_mem j e'' _ q _ (-1) hq)
      simpa [sub_eq_add_neg] using this
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hU'
    obtain ⟨V, hV, hsum⟩ := (hwr.addRadial (I : ℕ)).exists_sum hover.offset Finset.univ b
      (U := r''.vec) (E := r'.vec) fun d _ ↦ hover.vec d
    rw [hb] at hV hsum
    obtain rfl : V = u := congrArg Prod.snd (hwr.unique j _ hV _ hu rfl)
    have hv0 : boxComb ((i.succ : Fin ((I : ℕ) + 1)) : ℕ) r.vec a' = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases hd : (d : ℕ) = i
      · refine smul_eq_zero_of_right _ ?_
        unfold boxFrame
        rw [if_neg (by simp [hd]), dif_pos (by simp [hd])]
        exact hX.vec_eq_zero I w.frame i.succ e r hr _ le_rfl
      · rw [show a' d = 0 from if_neg hd, zero_smul]
    have hvec : ((V, 0) : Ambient n) + boxComb ((i.succ : Fin ((I : ℕ) + 1)) : ℕ) r.vec U.2 ∈
        Submodule.span ℝ (range r'.vec) := by
      have hsplit : boxComb ((i.succ : Fin ((I : ℕ) + 1)) : ℕ) r.vec U.2 =
          boxComb ((i.succ : Fin ((I : ℕ) + 1)) : ℕ) (r.addRadial (I : ℕ)).vec
            (U - (0, a')).2 := by
        rw [boxComb_addRadial _ r fun d hd ↦ ?_]
        · conv_lhs => rw [← sub_add_cancel U.2 a', hB (U.2 - a') a', hv0, add_zero]
          rfl
        · have hd' : (d : ℕ) = i := Nat.succ_injective hd
          simp [a', hd']
      rw [hsplit, ← hsum]
      exact Submodule.sum_mem _ fun d _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self d))
    obtain ⟨⟨pt₀, V₀⟩, h₀⟩ := (hw.domain i.succ e _).2 ⟨r, hr, boxComb_mem_span r.vec U.2⟩
    obtain ⟨⟨pt₁, V₁⟩, h₁⟩ := (hw.domain (j.castLE (Nat.succ_le_succ i.isLt.le)) (e + q) _).2
      ⟨r', hmem, hvec⟩
    exact ⟨(pt₁ - pt₀, V₁ - V₀), h.walls ▸ ⟨q, V, pt₀, V₀, pt₁, V₁, hpu, h₀, h₁, rfl⟩⟩
  · rw [h.walls] at hx
    obtain ⟨p, u, _, _, _, _, hx, -⟩ := hx
    rw [hwr.empty j hj] at hx
    exact hx
  · rw [h.walls] at hU hU' ⊢
    obtain ⟨p, u, pt₀, V₀, pt₁, V₁, hU₁, hU₀, hUp, hUe⟩ := hU
    obtain ⟨p', u', pt₀', V₀', pt₁', V₁', hU₁', hU₀', hUp', hUe'⟩ := hU'
    obtain rfl : p = p' := hwr.point_eq j e'' _ _ _ _ _ _ hU₁ hU₁'
    obtain rfl : pt₀ = pt₀' := hw.point_eq _ e _ _ _ _ _ _ hU₀ hU₀'
    obtain rfl : pt₁ = pt₁' := hw.point_eq _ (e + p) _ _ _ _ _ _ hUp hUp'
    refine ⟨p, u + u', pt₀, V₀ + V₀', pt₁, V₁ + V₁', hwr.add_mem j e'' U U' p u u' hU₁ hU₁', ?_, ?_,
      ?_⟩
    · dsimp only
      rw [show (U + U').2 = U.2 + U'.2 from rfl, hB]
      exact hw.add_mem _ e _ _ pt₀ _ _ hU₀ hU₀'
    · dsimp only
      rw [show (U + U').2 = U.2 + U'.2 from rfl, hB,
        show ((u + u', 0) : Ambient n) = (u, 0) + (u', 0) from Prod.ext rfl (add_zero _).symm,
        add_add_add_comm]
      exact hw.add_mem _ (e + p) _ _ pt₁ _ _ hUp hUp'
    · obtain ⟨hq, hV⟩ := Prod.ext_iff.1 hUe
      obtain ⟨-, hV'⟩ := Prod.ext_iff.1 hUe'
      dsimp only at hq hV hV' ⊢
      rw [hq, hV, hV', add_sub_add_comm]
  · rw [h.walls] at hU ⊢
    obtain ⟨p, u, pt₀, V₀, pt₁, V₁, hU₁, hU₀, hUp, hUe⟩ := hU
    refine ⟨p, b • u, pt₀, b • V₀, pt₁, b • V₁, hwr.smul_mem j e'' U p u b hU₁, ?_, ?_, ?_⟩
    · dsimp only
      rw [show (b • U).2 = b • U.2 from rfl]
      show ((e, boxCombₗ _ r.vec (b • U.2)), _) ∈ _
      rw [map_smul]
      exact hw.smul_mem _ e _ pt₀ _ b hU₀
    · dsimp only
      rw [show (b • U).2 = b • U.2 from rfl]
      show ((e + p, (b • u, 0) + boxCombₗ _ r.vec (b • U.2)), _) ∈ _
      rw [map_smul, show ((b • u, 0) : Ambient n) = b • (u, 0) from Prod.ext rfl (smul_zero b).symm,
        ← smul_add]
      exact hw.smul_mem _ (e + p) _ pt₁ _ b hUp
    · obtain ⟨hq, hV⟩ := Prod.ext_iff.1 hUe
      dsimp only at hq hV ⊢
      rw [hq, hV, smul_sub]
  · rw [h.walls] at hU hU'
    obtain ⟨p, u, pt₀, V₀, pt₁, V₁, hU₁, hU₀, hUp, hUe⟩ := hU
    obtain ⟨p', u', pt₀', V₀', pt₁', V₁', hU₁', hU₀', hUp', hUe'⟩ := hU'
    obtain rfl : p = p' := hwr.point_eq j e'' _ _ _ _ _ _ hU₁ hU₁'
    obtain rfl : pt₀ = pt₀' := hw.point_eq _ e _ _ _ _ _ _ hU₀ hU₀'
    obtain rfl : pt₁ = pt₁' := hw.point_eq _ (e + p) _ _ _ _ _ _ hUp hUp'
    exact (congrArg Prod.fst hUe :).trans (congrArg Prod.fst hUe' :).symm
  · rw [h.walls]
    exact hsupp

/-- The walls over a point of a link are zero on the radial vector. -/
theorem IsWalls.radial_of_isOver (hX : IsLinkData X) (hL : IsLinkFamily X) (hw : IsWalls I w)
    (hr : (e, r) ∈ X.link I w.frame i.succ) (h : IsOver w e r pt r₁) {j : ℕ} {e' q V : ℕ → ℝ}
    {a : Fin n → ℝ} (ha : ∀ d : Fin n, (d : ℕ) ≠ i → a d = 0)
    (hmem : ((e', (0, a)), (q, V)) ∈ r₁.walls j) : V = 0 := by
  rw [h.walls] at hmem
  obtain ⟨p, u, pt₀, V₀, pt₁, V₁, hU₁, hU₀, hUp, hUe⟩ := hmem
  obtain rfl : u = 0 := hL.radial I w.frame i e r hr j e' p u a ha hU₁
  have hv0 : boxComb ((i.succ : Fin ((I : ℕ) + 1)) : ℕ) r.vec a = 0 := by
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hd : (d : ℕ) = i
    · refine smul_eq_zero_of_right _ ?_
      unfold boxFrame
      rw [if_neg (by simp [hd]), dif_pos (by simp [hd])]
      exact hX.vec_eq_zero I w.frame i.succ e r hr _ le_rfl
    · rw [ha d hd, zero_smul]
  dsimp only at hU₀ hUp hUe
  rw [hv0] at hU₀ hUp
  rw [show ((0 : ℕ → ℝ), (0 : Fin n → ℝ)) = (0 : Ambient n) from rfl, add_zero] at hUp
  have hV : V = V₁ - V₀ := congrArg Prod.snd hUe
  rw [hV, hw.snd_eq_zero hU₀, hw.snd_eq_zero hUp, sub_zero]

end CobordismSingularities.Structured.Excision
