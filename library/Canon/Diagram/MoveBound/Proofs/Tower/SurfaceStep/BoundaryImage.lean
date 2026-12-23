/-
The image of the boundary of a surface under a map by walks.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CutPotential
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapseFilling
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The image of the boundary

Count the edges of walks mod 2.  A move changes the count by the sides of triangles, so a map by
walks takes the total of the boundary of a surface to a total of sides of triangles.  On a
connected surface only the empty set and all triangles have no interior edge as such a total, so a
map that is simplicial and injective on the boundary takes it onto the boundary.

## Main results

* `LowDimensionalTopology.Tower.exists_boundary_preimage`: every boundary edge of the target is an image.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A map by walks of surfaces that is simplicial and injective on the boundary, into the boundary
of a connected surface, covers that boundary. -/
theorem exists_boundary_preimage {α β : Type*} [DecidableEq α] [DecidableEq β]
    {T : Finset (Finset α)} {R : Finset (Finset β)} {f : α → β} {π : α → α → List β} {L A : ℕ}
    (hT : IsSurface T) (hTb : (TriangleSurface.boundary T).Nonempty)
    (hR : IsSurface R) (hRc : TriangleSurface.IsConnected R)
    (hπ : IsWalkMap (triangleFill T) (triangleFill R) L A f π)
    (hinj : InjOn f (TriangleSurface.vertices (TriangleSurface.boundary T)))
    (hb : ∀ e ∈ TriangleSurface.boundary T, ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
      π x y = [f x, f y] ∧ ({f x, f y} : Finset β) ∈ TriangleSurface.boundary R) :
    ∀ e' ∈ TriangleSurface.boundary R, ∃ e ∈ TriangleSurface.boundary T, e.image f = e' := by
  classical
  -- sides of sets of triangles
  let sides : (Finset β → ZMod 2) →+ (Finset β → ZMod 2) := AddMonoidHom.mk'
    (fun z e => if e.card = 2 then ∑ r ∈ R.filter (e ⊆ ·), z r else 0) fun z z' => by
      funext e
      simp only [Pi.add_apply]
      split_ifs <;> simp [Finset.sum_add_distrib]
  let q := QuotientAddGroup.mk' sides.range
  let ind : β → β → Finset β → ZMod 2 := fun p r => if p = r then 0 else Pi.single {p, r} 1
  have htwo : ∀ v : Finset β → ZMod 2, v + v = 0 := fun v => funext fun e =>
    CharTwo.add_self_eq_zero _
  have hface : ∀ a b c, triangleFill R a b c → q (ind a b) + q (ind b c) = q (ind a c) := by
    rintro a b c ⟨r, hr, ha, hb', hc⟩
    rw [← sub_eq_zero, ← map_add, ← map_sub, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff]
    by_cases hab : a = b
    · subst hab
      simp only [ind, if_true, zero_add, sub_self]
      exact zero_mem _
    by_cases hbc : b = c
    · subst hbc
      simp only [ind, if_true, add_zero, sub_self]
      exact zero_mem _
    by_cases hac : a = c
    · subst hac
      simp only [ind, if_neg hab, if_neg hbc, if_true, sub_zero, Finset.pair_comm b a, htwo]
      exact zero_mem _
    obtain rfl : ({a, b, c} : Finset β) = r :=
      Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hb', hc])
        (by rw [hR.card_eq r hr, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩])
    refine ⟨Pi.single {a, b, c} 1, funext fun e => ?_⟩
    have h3 := sum_powersetCard_two hab hac hbc fun e' => if e = e' then (1 : ZMod 2) else 0
    rw [Finset.sum_ite_eq] at h3
    simp only [sides, AddMonoidHom.mk'_apply, ind, if_neg hab, if_neg hbc, if_neg hac,
      Pi.sub_apply, Pi.add_apply, CharTwo.sub_eq_add, Finset.sum_pi_single', Finset.mem_filter]
    rw [← ite_and]
    refine Eq.trans (if_congr ⟨fun h => Finset.mem_powersetCard.2 ⟨h.2.2, h.1⟩,
      fun h => ⟨(Finset.mem_powersetCard.1 h).2, hr, (Finset.mem_powersetCard.1 h).1⟩⟩ rfl rfl)
      (h3.trans ?_)
    simp only [Pi.single_apply]
    ring
  -- moves keep the count
  let σ : β → β → Multiplicative (Finset β → ZMod 2) := fun p r => .ofAdd (ind p r)
  let τ : β → β → Multiplicative ((Finset β → ZMod 2) ⧸ sides.range) :=
    fun p r => .ofAdd (q (ind p r))
  have hτ : ∀ w, walkProd τ w = .ofAdd (q (walkProd σ w).toAdd) := by
    intro w
    induction w with
    | nil => simp [walkProd]
    | cons x w ih =>
      cases w with
      | nil => simp [walkProd]
      | cons y w =>
        rw [walkProd_cons_cons, walkProd_cons_cons, ih, toAdd_mul, map_add, ofAdd_add]
        rfl
  have hmoves : ∀ {n w w'}, MovesWithin (triangleFill R) n w w' →
      q (walkProd σ w).toAdd = q (walkProd σ w').toAdd := by
    intro n w w' h
    refine Multiplicative.ofAdd.injective ?_
    rw [← hτ, ← hτ]
    let F : β → β → β → Prop := fun a b c => triangleFill R a b c ∨ a = b ∧ b = c
    have hF : IsFaceRel F :=
      ⟨fun h => h.imp (isFaceRel_triangleFill R).swap (by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩),
        fun h => h.imp (isFaceRel_triangleFill R).rot (by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩),
        fun h => h.imp (isFaceRel_triangleFill R).dup (by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩)⟩
    have hone : ∀ x, τ x x = 1 := fun x => by simp [τ, ind]
    have hF3 : ∀ x y z, F x y z → τ x y * τ y z = τ x z := by
      rintro x y z (h | ⟨rfl, rfl⟩)
      · exact congrArg Multiplicative.ofAdd (hface x y z h)
      · rw [hone, one_mul]
    induction h with
    | refl => rfl
    | head hs _ ih =>
      refine Eq.trans ?_ ih
      rcases hs with hs | hs
      · exact (walkProd_of_move hF hF3 (fun x _ => hone x) (hs.imp fun _ _ _ h => .inl h)).2
          fun x _ => .inr ⟨rfl, rfl⟩
      · exact ((walkProd_of_move hF hF3 (fun x _ => hone x) (hs.imp fun _ _ _ h => .inl h)).2
          fun x _ => .inr ⟨rfl, rfl⟩).symm
  -- the count of an edge
  let Φ : α → α → Finset β → ZMod 2 := fun x y => (walkProd σ (π x y)).toAdd
  have hadd : ∀ a b c, triangleFill T a b c → q (Φ a b) + q (Φ b c) = q (Φ a c) := by
    intro a b c h
    obtain ⟨t, ht⟩ := exists_eq_cons (hπ.ends b c).1
    rw [← hmoves (hπ.face a b c h), ht, List.tail_cons, walkProd_join σ t (hπ.ends a b).2, ← ht,
      toAdd_mul, map_add]
  have hself : ∀ a, Φ a a = 0 := fun a => by simp [Φ, hπ.self, walkProd_singleton]
  have hsymm : ∀ a b, triangleFill T a a b → q (Φ b a) = q (Φ a b) := by
    intro a b h
    have h' := hadd a b a ((isFaceRel_triangleFill T).rot h)
    rw [hself, map_zero, ← map_zero q, ← htwo (Φ a b), map_add, add_right_inj] at h'
    exact h'
  let Θ : Finset α → Finset β → ZMod 2 := fun e =>
    if h : ∃ a b, a ≠ b ∧ e = {a, b} then Φ h.choose h.choose_spec.choose else 0
  have hΘ : ∀ a b, a ≠ b → triangleFill T a a b → q (Θ {a, b}) = q (Φ a b) := by
    intro a b hne h
    have hex : ∃ a' b', a' ≠ b' ∧ ({a, b} : Finset α) = {a', b'} := ⟨a, b, hne, rfl⟩
    simp only [Θ, dif_pos hex]
    generalize hex.choose = a', hex.choose_spec.choose = b', hex.choose_spec.choose_spec = hs
    obtain ⟨hne', he⟩ := hs
    have ha : a' = a ∨ a' = b := by
      simpa using show a' ∈ ({a, b} : Finset α) by rw [he]; simp
    have hb' : b' = a ∨ b' = b := by
      simpa using show b' ∈ ({a, b} : Finset α) by rw [he]; simp
    rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
    exacts [absurd rfl hne', rfl, hsymm _ _ h, absurd rfl hne']
  have hzero : ∀ t ∈ T, q (∑ e ∈ t.powersetCard 2, Θ e) = 0 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 (hT.card_eq t ht)
    rw [show ∑ e ∈ ({a, b, c} : Finset α).powersetCard 2, Θ e =
      Θ {a, b} + (Θ {a, c} + Θ {b, c}) from funext fun e' => by
        rw [Finset.sum_apply, sum_powersetCard_two hab hac hbc]; rfl,
      map_add, map_add, hΘ a b hab ⟨_, ht, by simp, by simp, by simp⟩,
      hΘ a c hac ⟨_, ht, by simp, by simp, by simp⟩,
      hΘ b c hbc ⟨_, ht, by simp, by simp, by simp⟩, ← add_assoc,
      add_right_comm, hadd a b c ⟨_, ht, by simp, by simp, by simp⟩, ← map_add, htwo, map_zero]
  -- the total of the boundary bounds
  have htot : ∑ t ∈ T, ∑ e ∈ t.powersetCard 2, Θ e = ∑ e ∈ TriangleSurface.boundary T, Θ e := by
    rw [Finset.sum_congr rfl fun t ht => by rw [powersetCard_two_eq_filter ht, Finset.sum_filter],
      Finset.sum_comm, TriangleSurface.boundary, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_filter, Finset.sum_const, ← degree]
    have := hT.degree_le e he
    have := one_le_degree he
    split_ifs with h
    · rw [h, one_smul]
    · rw [show degree T e = 2 by omega, two_smul, htwo]
  let v : Finset β → ZMod 2 := ∑ e ∈ TriangleSurface.boundary T, Pi.single (e.image f) 1
  have hpair : ∀ e ∈ TriangleSurface.boundary T, ∃ x y, x ≠ y ∧ e = {x, y} := fun e he =>
    Finset.card_eq_two.1 (mem_edges.1 (boundary_subset_edges he)).1
  have hv : v ∈ sides.range := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change q v = 0
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun e he => ?_) (?_ :
      ∑ e ∈ TriangleSurface.boundary T, q (Θ e) = 0)
    · obtain ⟨x, y, hne, rfl⟩ := hpair e he
      obtain ⟨-, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
      obtain ⟨hπe, hRe⟩ := hb _ he x (by simp) y (by simp) hne
      rw [hΘ x y hne ⟨t, ht, het (by simp), het (by simp), het (by simp)⟩]
      have hfne : f x ≠ f y := fun h => by
        simpa [h] using (mem_edges.1 (boundary_subset_edges hRe)).1
      simp [Φ, hπe, σ, ind, walkProd_cons_cons, walkProd_singleton, hfne, Finset.image_insert]
    · rw [← map_sum, ← htot, map_sum]
      exact Finset.sum_eq_zero hzero
  obtain ⟨z, hz⟩ := hv
  -- its values on the edges
  have himg : ∀ e ∈ TriangleSurface.boundary T, e.image f ∈ TriangleSurface.boundary R := by
    intro e he
    obtain ⟨x, y, hne, rfl⟩ := hpair e he
    simpa [Finset.image_insert] using (hb _ he x (by simp) y (by simp) hne).2
  have hvval : ∀ e', v e' = if ∃ e ∈ TriangleSurface.boundary T, e.image f = e' then 1 else 0 := by
    intro e'
    simp only [v, Finset.sum_apply]
    split_ifs with h
    · obtain ⟨e, he, rfl⟩ := h
      rw [Finset.sum_eq_single e (fun e₁ he₁ hne => ?_) (fun h => absurd he h)]
      · simp
      · refine Pi.single_eq_of_ne (fun h' => hne ?_) _
        have hsub : ∀ e ∈ TriangleSurface.boundary T, (e : Set α) ⊆
            (TriangleSurface.vertices (TriangleSurface.boundary T) : Set α) := fun e he x hx =>
          Finset.mem_coe.2 (TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩)
        have h'' : f '' (e₁ : Set α) = f '' (e : Set α) := by
          rw [← Finset.coe_image, ← Finset.coe_image, h']
        exact Finset.coe_injective ((hinj.image_eq_image_iff (hsub e₁ he₁) (hsub e he)).1 h'')
    · exact Finset.sum_eq_zero fun e he => Pi.single_eq_of_ne (fun h' => h ⟨e, he, h'.symm⟩) _
  have hsides : ∀ e' ∈ edges R, v e' = ∑ r ∈ R.filter (e' ⊆ ·), z r := fun e' he' => by
    rw [← hz]
    exact if_pos (mem_edges.1 he').1
  have hadj : ∀ r₁ r₂, Adj R (fun _ => True) r₁ r₂ → z r₁ = z r₂ := by
    rintro r₁ r₂ ⟨h₁, h₂, e, he, -, he₁, he₂⟩
    by_cases hne : r₁ = r₂
    · rw [hne]
    have hfil : R.filter (e ⊆ ·) = {r₁, r₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · simp [Finset.insert_subset_iff, h₁, h₂, he₁, he₂]
      · rw [Finset.card_pair hne]
        exact hR.degree_le e he
    have h0 : v e = 0 := by
      rw [hvval, if_neg]
      rintro ⟨e₀, he₀, rfl⟩
      have := (mem_boundary.1 (himg e₀ he₀)).2
      rw [degree, hfil, Finset.card_pair hne] at this
      omega
    rw [hsides e he, hfil, Finset.sum_pair hne] at h0
    exact CharTwo.add_eq_zero.1 h0
  have hconst : ∀ r₁ ∈ R, ∀ r₂ ∈ R, z r₁ = z r₂ := fun r₁ h₁ r₂ h₂ => by
    induction hRc.2 r₁ h₁ r₂ h₂ with
    | refl => rfl
    | tail _ h ih => exact ih h.1 |>.trans (hadj _ _ h)
  have hval : ∀ e' ∈ TriangleSurface.boundary R, ∃ r ∈ R, v e' = z r := fun e' he' => by
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (mem_boundary.1 he').2
    refine ⟨r, (Finset.mem_filter.1 (hr ▸ Finset.mem_singleton_self r)).1, ?_⟩
    rw [hsides e' (boundary_subset_edges he'), hr, Finset.sum_singleton]
  intro e' he'
  obtain ⟨e₀, he₀⟩ := hTb
  obtain ⟨r₀, hr₀, h₀⟩ := hval _ (himg e₀ he₀)
  obtain ⟨r, hr, h⟩ := hval e' he'
  rw [hvval, if_pos ⟨e₀, he₀, rfl⟩] at h₀
  rw [hvval, hconst r hr r₀ hr₀, ← h₀] at h
  by_contra hn
  rw [if_neg hn] at h
  exact zero_ne_one h

end LowDimensionalTopology.Tower
