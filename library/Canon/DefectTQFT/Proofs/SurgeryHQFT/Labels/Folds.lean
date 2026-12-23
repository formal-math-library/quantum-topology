/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Chains
import Canon.DefectTQFT.Proofs.PL.Chains.FoldCycles

/-!
# Degrees along folds

Along a fold the degrees of the smaller complex are pulled back by the map of the fold, and the
oriented complex with these degrees is joined to its image with the pushed orientation and the
given degrees.

## Main results

* `DefectTQFT.Folds.labelledPush`: folds have that property.
-/

open Finset Function Pachner DefectTQFT.Away
open Canon.Stellar (IsCycle push push_push push_congr)

namespace DefectTQFT

variable {V : Type*} [DecidableEq V] [Infinite V] {G : Type*} [Group G] {P : Finset V}
  {K : Set (Finset V)} {f : V → V} {n : ℕ}

omit [DecidableEq V] [Infinite V] [Group G] in
/-- The image of an edge under a map of the vertices. -/
theorem image_pair {U : Type*} [DecidableEq U] [DecidableEq V] (g : U → V) (u v : U) :
    ({u, v} : Finset U).image g = {g u, g v} := by simp

omit [Infinite V] in
/-- Flat degrees downstairs pull back to flat degrees along a map of completions. -/
theorem isFlatOff_pullDeg_map {L : Set (Finset V)} {d : Option V → Option V → G}
    (hmap : ∀ s ∈ coned (P : Set V) K, s.image (Option.map f) ∈ coned (P : Set V) L)
    (hd : IsFlatOff none (coned (P : Set V) L) d) :
    IsFlatOff none (coned (P : Set V) K) (pullDeg (Option.map f) d) := fun s hs hn =>
  (hd _ (hmap s hs) fun h => by
    obtain ⟨o, ho, he⟩ := mem_image.1 h
    exact hn (Option.map_eq_none_iff.1 he ▸ ho)).comp fun x hx => mem_image_of_mem _ hx

variable (G) in
/-- Every oriented complex with degrees pulled back along `f` is joined to its image with the
pushed orientation and the given degrees. -/
def LabelledPush (P : Finset V) (n : ℕ) (K : Set (Finset V)) (f : V → V) : Prop :=
  ∀ c : (Fin (n + 1) → Option V) →₀ ℤ, IsCycle (coned P K) c →
    ∀ d : Option V → Option V → G, IsFlatOff none (coned (P : Set V) (rename f K)) d →
      LabelledChain none (coned (P : Set V) K, ⇑c, pullDeg (Option.map f) d)
        (coned (P : Set V) (rename f K), ⇑(push (Option.map f) c), d)

/-- An exchange off `P` joins completions whose orientations agree off it and whose degrees agree
on the common edges. -/
theorem labelledChain_coned_exchange (hK : IsFiniteComplex K) (hn : 2 ≤ n)
    (hlinks : SphereLinks none (n + 1) (coned (P : Set V) K)) {A Q : Finset V}
    (hex : IsExchange K A Q) (hA : ¬A ⊆ P) (hQ : ¬Q ⊆ P)
    {ω ω' : (Fin (n + 1) → Option V) → ℤ} (hω : IsTopCycle n (coned (P : Set V) K) ω)
    (hω' : IsTopCycle n (coned (P : Set V) (exchange K A Q)) ω')
    (hag : Agree (A.image some) (Q.image some) ω ω') {d d' : Option V → Option V → G}
    (hd : IsFlatOff none (coned (P : Set V) K) d)
    (hd' : IsFlatOff none (coned (P : Set V) (exchange K A Q)) d')
    (hage : AgreeEdges none (coned (P : Set V) K) (coned P (exchange K A Q)) d d') :
    LabelledChain none (coned (P : Set V) K, ω, d) (coned P (exchange K A Q), ω', d') := by
  obtain ⟨hex', hoA, hoQ, e⟩ := exchange_coned (P := (P : Set V)) hK hex
    (by simpa using hA) (by simpa using hQ)
  rw [e] at hω' hd' hage ⊢
  exact labelledChain_exchange hn (isFiniteComplex_coned hK) hlinks
    (by simpa [mem_coned] using hK.empty_mem) hex' hoA hoQ hω hω' hag hd hd' hage

/-- An exchange off `P` carries flat degrees of completions. -/
theorem exists_coned_exchange (hK : IsFiniteComplex K) (hn : 2 ≤ n)
    (hlinks : SphereLinks none (n + 1) (coned (P : Set V) K)) {A Q : Finset V}
    (hex : IsExchange K A Q) (hA : ¬A ⊆ P) (hQ : ¬Q ⊆ P) {d : Option V → Option V → G}
    (hd : IsFlatOff none (coned (P : Set V) K) d) :
    ∃ d', IsFlatOff none (coned (P : Set V) (exchange K A Q)) d' ∧
      AgreeEdges none (coned (P : Set V) K) (coned P (exchange K A Q)) d d' := by
  obtain ⟨hex', hoA, hoQ, e⟩ := exchange_coned (P := (P : Set V)) hK hex
    (by simpa using hA) (by simpa using hQ)
  rw [e]
  exact hd.exists_exchange hn (isFiniteComplex_coned hK) hlinks
    (by simpa [mem_coned] using hK.empty_mem) hex' hoA hoQ

/-- **A fold pulls degrees back.** -/
theorem Folds.labelledPush (h : Folds P K f) (hK : IsFiniteComplex K) (hn : 2 ≤ n)
    (hlinks : SphereLinks none (n + 1) (coned (P : Set V) K)) : LabelledPush G P n K f := by
  induction h with
  | @perm K π hπ =>
    intro c hc d hd
    obtain ⟨hπo, hfix, e⟩ := rename_coned (P := (P : Set V)) (K := K) π hπ
    have hflat := isFlatOff_pullDeg_map
      (fun _ hs => (Folds.perm π hπ).image_map_mem_coned hK hs) hd
    refine .single ⟨hflat, hd, Or.inr (Or.inr ⟨Equiv.optionCongr π, hπo, hfix, e, ?_, ?_⟩)⟩
    · funext g
      obtain ⟨g, rfl⟩ : ∃ g', Equiv.optionCongr π ∘ g' = g :=
        ⟨(Equiv.optionCongr π).symm ∘ g, funext fun i => by simp⟩
      show push (Option.map π) c _ = _
      rw [show Option.map π = Equiv.optionCongr π from rfl, push,
        Finsupp.mapDomain_apply (Equiv.optionCongr π).injective.comp_left, pushCycle,
        ← comp_assoc, Equiv.symm_comp_self, id_comp]
    · funext u v
      show d u v = d (Equiv.optionCongr π ((Equiv.optionCongr π).symm u))
        (Equiv.optionCongr π ((Equiv.optionCongr π).symm v))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  | @fold K x v y hex hx hy he hins =>
    intro c hc d hd
    have hfold : Folds P K (update id x v) := .fold hex hx hy he hins
    have hflat := isFlatOff_pullDeg_map (fun _ hs => hfold.image_map_mem_coned hK hs) hd
    have hpush := isTopCycle_coe (hfold.isCycle_push hK hc)
    rw [← he] at hd hpush ⊢
    refine labelledChain_coned_exchange hK hn hlinks hex
      (fun hs => hx (singleton_subset_iff.1 hs)) (fun hs => hy (hs (mem_insert_self _ _)))
      (isTopCycle_coe hc) hpush
      (agree_push_fold hK (by omega) hlinks hx
        (fun e => disjoint_singleton_left.1 hex.disjoint (e ▸ mem_insert_self _ _)) hins hc)
      hflat hd fun u w _ _ _ huw => ?_
    have hfix : ∀ z ∈ ({u, w} : Finset (Option V)), Option.map (update id x v) z = z := by
      rintro (_ | z) hz
      · rfl
      · refine congrArg some (update_of_ne (fun e => huw.1.1 ?_) _ _)
        rw [singleton_subset_iff, mem_eraseNone]
        exact e ▸ hz
    simp [pullDeg, hfix u (by simp), hfix w (by simp)]
  | @square K f A Q hex hA hQ h hex' hA' hQ' he ih =>
    intro c hc d hd
    have hsq : Folds P K f := .square hex hA hQ h hex' hA' hQ' he
    have hK₁ := hK.exchange hex.nonempty_left Q
    have hC := carries_coned_exchange hK (by omega) hlinks hex hA hQ
    have hlinks₁ := hC.moves.sphereLinks hlinks
    obtain ⟨hm, -, -⟩ := h.carriesPush hK₁ (by omega) hlinks₁
    obtain ⟨ω, hω, hag, -⟩ := hC.1 _ (isTopCycle_coe hc)
    have hex₁ : IsExchange (rename f (exchange K A Q)) (Q.image f) (A.image f) :=
      he ▸ hex'.symm (hK.rename f)
    have hback : exchange (rename f (exchange K A Q)) (Q.image f) (A.image f) = rename f K :=
      he ▸ hex'.exchange_exchange (hK.rename f)
    have hlinks' : SphereLinks none (n + 1) (coned (P : Set V) (rename f (exchange K A Q))) :=
      hm.sphereLinks hlinks₁
    have hm' := (carries_coned_exchange (hK₁.rename f) (by omega) hlinks' hex₁ hQ' hA').moves
    rw [hback] at hm'
    -- the degrees on the far side
    obtain ⟨d₁, hd₁, hage⟩ := exists_coned_exchange (hK.rename f) hn
      (hm'.sphereLinks hlinks') hex' hA' hQ' hd
    rw [he] at hd₁ hage
    have hflat := isFlatOff_pullDeg_map (fun _ hs => hsq.image_map_mem_coned hK hs) hd
    have hflat₁ := isFlatOff_pullDeg_map (fun _ hs => h.image_map_mem_coned hK₁ hs) hd₁
    have hc₁ := h.isCycle_push hK₁ hω.isCycle_ofSupportFinite
    refine ((labelledChain_coned_exchange hK hn hlinks hex hA hQ (isTopCycle_coe hc) hω hag hflat
      hflat₁ fun u w hu hw hK' hL' => ?_).trans
        (ih hK₁ hlinks₁ _ hω.isCycle_ofSupportFinite _ hd₁)).trans ?_
    · have hu' : Option.map f u ≠ none := by simpa [Option.map_eq_none_iff] using hu
      have hw' : Option.map f w ≠ none := by simpa [Option.map_eq_none_iff] using hw
      refine hage _ _ hu' hw' ?_ ?_ <;> rw [← image_pair]
      · exact hsq.image_map_mem_coned hK hK'
      · exact h.image_map_mem_coned hK₁ hL'
    · have hpush := push_eq_of_agree (c := c)
        (c' := Finsupp.ofSupportFinite ω hω.finite) hag (Option.map f)
      rw [image_image, image_image, show Option.map f ∘ some = some ∘ f from rfl,
        ← image_image, ← image_image] at hpush
      refine LabelledChain.symm ?_
      have hstep := labelledChain_coned_exchange (hK.rename f) hn (hm'.sphereLinks hlinks') hex'
        hA' hQ' (isTopCycle_coe (hsq.isCycle_push hK hc)) (he ▸ isTopCycle_coe hc₁) hpush hd
        (he ▸ hd₁) (he ▸ hage)
      rwa [he] at hstep
  | @trans K f g h h' ih ih' =>
    intro c hc d hd
    rw [← rename_rename] at hd ⊢
    obtain ⟨hm, -, -⟩ := h.carriesPush hK (by omega) hlinks
    have := (ih hK hlinks c hc _ (isFlatOff_pullDeg_map
      (fun _ hs => h'.image_map_mem_coned (hK.rename f) hs) hd)).trans
        (ih' (hK.rename f) (hm.sphereLinks hlinks) _ (h.isCycle_push hK hc) d hd)
    rw [push_push, Option.map_comp_map, show pullDeg (Option.map f) (pullDeg (Option.map g) d) =
      pullDeg (Option.map (g ∘ f)) d from funext fun u => funext fun v => by
        simp [pullDeg, Option.map_map]] at this
    exact this
  | @congr K f g h hfg ih =>
    intro c hc d hd
    have e := rename_congr hK hfg
    have hgflat := isFlatOff_pullDeg_map (K := K) (f := g) (fun s hs => ?_) hd
    swap
    · exact DefectTQFT.image_map_mem_coned (fun x hx hxK => (hfg x hxK).symm.trans
        (h.apply_eq_self hx hxK))
        hK hs
    rw [← e] at hd ⊢
    have hmap : ∀ {z : Option V} {s : Finset (Option V)}, s ∈ coned (P : Set V) K → z ∈ s →
        Option.map f z = Option.map g z := by
      rintro (_ | z) s hs hz
      · rfl
      · exact congrArg some (hfg z (hK.subset_vertexSet hs.1 (mem_eraseNone.2 hz)))
    have hpush : push (Option.map f) c = push (Option.map g) c :=
      push_congr fun s hs => funext fun i =>
        hmap (hc.image_mem s hs) (mem_image_of_mem s (mem_univ i))
    refine LabelledChain.trans (t := (coned (P : Set V) K, ⇑c, pullDeg (Option.map f) d))
      (.single ⟨hgflat, isFlatOff_pullDeg_map
      (fun _ hs => h.image_map_mem_coned hK hs) hd, Or.inr (Or.inl ⟨rfl, rfl, 1, fun _ _ => rfl,
        fun u v _ _ huv => ?_⟩)⟩) (hpush ▸ ih hK hlinks c hc d hd)
    rw [StateSum.gaugeDeg_of_eq_one (pullDeg (Option.map g) d) (l := 1) rfl rfl]
    simp [pullDeg, hmap huv (mem_insert_self u _),
      hmap huv (mem_insert_of_mem (mem_singleton_self v))]

end DefectTQFT
