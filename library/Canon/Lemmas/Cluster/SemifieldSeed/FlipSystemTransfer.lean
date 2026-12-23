/-
Systems of flips moved along bijections.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystem
import Mathlib.Logic.Equiv.Set

/-!
# Systems of flips moved along bijections

A bijection of the labels that respects compatibility carries maximal sets, labellings and
systems of exchanges from one relation to the other, and the index set of a system of exchanges
can be replaced by any set in bijection with it.

* `Cluster.FlipSystem.isMaxCompatible_image_iff`, `isLabelling_comp_iff`.
* `Cluster.FlipSystem.HasExchanges.comap`, `HasExchanges.congr`.
-/

namespace Cluster.FlipSystem

open Function

variable {A A' ι ι' : Type*} {r : A → A → Prop} {r' : A' → A' → Prop} (e : A' ≃ A)

/-- A bijection respecting compatibility respects maximal sets. -/
theorem isMaxCompatible_image_iff (he : ∀ a b, r' a b ↔ r (e a) (e b)) {X : Set A'} :
    IsMaxCompatible r (e '' X) ↔ IsMaxCompatible r' X := by
  unfold IsMaxCompatible
  rw [e.injective.injOn.pairwise_image]
  refine and_congr ⟨fun h a ha b hb hab => (he a b).2 (h ha hb hab),
    fun h a ha b hb hab => (he a b).1 (h ha hb hab)⟩ (e.forall_congr fun a => ?_).symm
  rw [e.injective.mem_set_image, Set.forall_mem_image]
  simp [he]

/-- A bijection respecting compatibility respects labellings. -/
theorem isLabelling_comp_iff (he : ∀ a b, r' a b ↔ r (e a) (e b)) {T : ι → A'} :
    IsLabelling r (e ∘ T) ↔ IsLabelling r' T := by
  rw [IsLabelling, IsLabelling, Set.range_comp, isMaxCompatible_image_iff e he,
    e.injective.of_comp_iff]

/-- **A system of exchanges moved along a bijection of the labels.** -/
theorem HasExchanges.comap [DecidableEq ι] (h : HasExchanges r ι)
    (he : ∀ a b, r' a b ↔ r (e a) (e b)) : HasExchanges r' ι where
  refl a := (he a a).2 (h.refl _)
  symm hab := (he _ _).2 (h.symm ((he _ _).1 hab))
  exists_labelling {X} hX := by
    obtain ⟨T, hT, hTX⟩ := h.exists_labelling ((isMaxCompatible_image_iff e he).2 hX)
    refine ⟨e.symm ∘ T, e.symm.injective.comp hT, ?_⟩
    rw [Set.range_comp, hTX, ← Set.image_comp, e.symm_comp_self, Set.image_id]
  existsUnique_exchange {T} hT k := by
    have := h.existsUnique_exchange ((isLabelling_comp_iff e he).2 hT) k
    refine (e.existsUnique_congr fun γ => ?_).2 this
    rw [← comp_update, Set.range_comp, isMaxCompatible_image_iff e he]
    simp [e.injective.ne_iff]
  connected {X Y} hX hY := by
    have hXY := h.connected ((isMaxCompatible_image_iff e he).2 hX)
      ((isMaxCompatible_image_iff e he).2 hY)
    have := hXY.lift (fun Z => e.symm '' Z) (p := IsExchange r') fun Z W => by
      rintro ⟨hZ, hW, x, hx, y, hy, rfl⟩
      refine ⟨(isMaxCompatible_image_iff e he).1 (by rwa [e.image_symm_image]),
        (isMaxCompatible_image_iff e he).1 (by rwa [e.image_symm_image]), _,
        Set.mem_image_of_mem _ hx, e.symm y, ?_, ?_⟩
      · rwa [e.symm.injective.mem_set_image]
      · simp only [Set.image_insert_eq, Set.image_sdiff e.symm.injective, Set.image_singleton]
    simpa only [Function.onFun, e.symm_image_image] using this
  exists_superset s hs := by
    classical
    obtain ⟨X, hX, hsX⟩ := h.exists_superset (s.map e.toEmbedding) (by
      rw [Finset.coe_map, Equiv.coe_toEmbedding, e.injective.injOn.pairwise_image]
      exact fun a ha b hb hab => (he a b).1 (hs ha hb hab))
    refine ⟨e.symm '' X, (isMaxCompatible_image_iff e he).1 (by rwa [e.image_symm_image]),
      fun a ha => ⟨e a, hsX (Finset.mem_map_of_mem e.toEmbedding ha), e.symm_apply_apply a⟩⟩

/-- **A system of exchanges with another index set.** -/
theorem HasExchanges.congr [DecidableEq ι] [DecidableEq ι'] (h : HasExchanges r ι) (f : ι ≃ ι') :
    HasExchanges r ι' where
  refl := h.refl
  symm := h.symm
  exists_labelling hX := by
    obtain ⟨T, hT, hTX⟩ := h.exists_labelling hX
    exact ⟨T ∘ f.symm, hT.comp f.symm.injective, by rw [f.symm.surjective.range_comp, hTX]⟩
  existsUnique_exchange {T} hT k := by
    have hT' : IsLabelling r (T ∘ f) :=
      ⟨hT.1.comp f.injective, by rw [f.surjective.range_comp]; exact hT.2⟩
    refine (existsUnique_congr fun γ => ?_).1 (h.existsUnique_exchange hT' (f.symm k))
    rw [← update_comp_eq_of_injective T f.injective, f.surjective.range_comp]
    simp
  connected := h.connected
  exists_superset := h.exists_superset

end Cluster.FlipSystem
