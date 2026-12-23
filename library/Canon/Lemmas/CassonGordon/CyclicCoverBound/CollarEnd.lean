/-
An invariant collar at the end gives a primitively acyclic end.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.EndDefect
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Collars

If an open piece `U` of a compact space has an end `L × ℝ`, open embedded compatibly with the
actions and closed towards `+∞`, and `L` has no primitive cohomology in degrees one to three,
then `U` has a primitively acyclic end.

## Main results

* `CassonGordon.exists_end_of_collar`: the end and its primitive cohomology.
* `CassonGordon.hasAcyclicEnd_of_collar`, `CassonGordon.hasPrimitiveEnd_of_collar`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Module Submodule Topology

noncomputable section

namespace CassonGordon

variable {L : Type} [TopologicalSpace L] {gL : C(L, L)} {N k : ℕ}

/-- A section of the product of `L` with a half-line is injective on cohomology. -/
theorem injective_map_section (a : ℝ) (k : ℕ) :
    Function.Injective (singularCohomologyB.map ℚ ℚ k
      ((⟨fun l => (l, ⟨a + 1, show a < a + 1 by linarith⟩),
        continuous_id.prodMk continuous_const⟩ : C(L, L × ↥(Set.Ioi a))))) := by
  let pr : C(L × ↥(Set.Ioi a), L) := ⟨Prod.fst, continuous_fst⟩
  let sec : C(L, L × ↥(Set.Ioi a)) :=
    ⟨fun l => (l, ⟨a + 1, show a < a + 1 by linarith⟩), continuous_id.prodMk continuous_const⟩
  let H : ContinuousMap.Homotopy (sec.comp pr) (ContinuousMap.id _) :=
    { toFun := fun tx => (tx.2.1, ⟨(1 - (tx.1 : ℝ)) * (a + 1) + (tx.1 : ℝ) * (tx.2.2 : ℝ), by
        have h2 : a < (tx.2.2 : ℝ) := tx.2.2.2
        have h0 := tx.1.2.1
        have h1 := tx.1.2.2
        show a < _
        rcases eq_or_lt_of_le h1 with h | h
        · rw [h]
          linarith
        · nlinarith [mul_nonneg h0 (sub_nonneg.2 h2.le)]⟩)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Prod.ext rfl (Subtype.ext (by simp [sec, pr]))
      map_one_left := fun x => Prod.ext rfl (Subtype.ext (by simp)) }
  refine (injective_iff_map_eq_zero _).2 fun x h0 => ?_
  calc x = singularCohomologyB.map ℚ ℚ k (sec.comp pr) x := by
        rw [singularCohomologyB.map_eq_of_homotopy ℚ ℚ k H, singularCohomologyB.map_id,
          LinearMap.id_apply]
    _ = 0 := by rw [singularCohomologyB.map_comp, LinearMap.comp_apply, h0, map_zero]

/-- **An invariant collar.**  Off every compact subset an end `L × ℝ` of `U`, closed towards
`+∞`, cuts out a piece whose primitive cohomology embeds in that of the base. -/
theorem exists_end_of_collar {X : Type} [TopologicalSpace X] [T2Space X] (g : X ≃ₜ X)
    {U : Set X} (hgU : g ⁻¹' U = U) {e : C(L × ℝ, X)} (he : IsOpenEmbedding e)
    (heU : range e ⊆ U) (gL' : L ≃ₜ L) (hge : ∀ l t, g (e (l, t)) = e (gL' l, t))
    (hclosed : ∀ a, IsClosed (Uᶜ ∪ e '' (univ ×ˢ Set.Ici a)))
    (hopen : ∀ a, IsOpen (Uᶜ ∪ e '' (univ ×ˢ Set.Ioi a)))
    (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ O : Set X, IsOpen O ∧ Uᶜ ⊆ O ∧ Disjoint K O ∧
      ∃ gc : C(↥(U ∩ O), ↥(U ∩ O)), (∀ y, (gc y : X) = g y) ∧
        (∀ y, (g : X → X) y ∈ O ↔ y ∈ O) ∧
        ∀ k, ∃ f : primitivePart N (singularCohomologyB.map ℚ ℚ k gc) →ₗ[ℚ]
          primitivePart N (singularCohomologyB.map ℚ ℚ k (gL' : C(L, L))), Function.Injective f := by
  obtain ⟨a, ha⟩ : ∃ a, Disjoint K (e '' (univ ×ˢ Set.Ici a)) := by
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun m : ℕ => (Uᶜ ∪ e '' (univ ×ˢ Set.Ici (m : ℝ)))ᶜ)
      (fun m => (hclosed m).isOpen_compl) fun x hx => by
        refine mem_iUnion.2 ?_
        by_cases h : x ∈ range e
        · obtain ⟨⟨l, s⟩, rfl⟩ := h
          obtain ⟨m, hm⟩ := exists_nat_gt s
          refine ⟨m, ?_⟩
          rintro (h | ⟨⟨l', s'⟩, ⟨-, hs'⟩, he'⟩)
          · exact h (hKU hx)
          · obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (he.injective he')
            exact absurd (mem_Ici.1 hs') hm.not_ge
        · exact ⟨0, fun h' => h'.elim (fun h'' => h'' (hKU hx)) fun h'' =>
            h (image_subset_range _ _ h'')⟩
    refine ⟨(t.sup id : ℕ), Set.disjoint_left.2 fun x hx hx' => ?_⟩
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 (ht hx)
    refine hxm (Or.inr (Set.image_mono (prod_mono subset_rfl (Set.Ici_subset_Ici.2 ?_)) hx'))
    exact_mod_cast Finset.le_sup (f := id) hm
  have hUO : U ∩ (Uᶜ ∪ e '' (univ ×ˢ Set.Ioi a)) = e '' (univ ×ˢ Set.Ioi a) := by
    rw [inter_union_distrib_left, inter_compl_self, empty_union, inter_eq_right]
    exact (image_subset_range _ _).trans heU
  have hgO : ∀ y, g y ∈ e '' (univ ×ˢ Set.Ioi a) ↔ y ∈ e '' (univ ×ˢ Set.Ioi a) := fun y => by
    constructor
    · rintro ⟨⟨l, s⟩, ⟨-, hs⟩, h⟩
      refine ⟨(gL'.symm l, s), ⟨trivial, hs⟩, g.injective ?_⟩
      rw [hge, gL'.apply_symm_apply, h]
    · rintro ⟨⟨l, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨(gL' l, s), ⟨trivial, hs⟩, (hge l s).symm⟩
  have hgO' : ∀ y, g y ∈ Uᶜ ∪ e '' (univ ×ˢ Set.Ioi a) ↔
      y ∈ Uᶜ ∪ e '' (univ ×ˢ Set.Ioi a) := fun y => by
    simp only [mem_union, mem_compl_iff, hgO, show g y ∈ U ↔ y ∈ U from Set.ext_iff.1 hgU y]
  refine ⟨_, hopen a, subset_union_left, ?_,
    ⟨fun y => ⟨g y, (Set.ext_iff.1 hgU y.1).2 y.2.1, (hgO' y).2 y.2.2⟩,
      (g.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl, hgO',
    fun k => ?_⟩
  · exact Set.disjoint_left.2 fun x hx h => h.elim (fun h' => h' (hKU hx)) fun h' =>
      ha.ne_of_mem hx (Set.image_mono (prod_mono subset_rfl Set.Ioi_subset_Ici_self) h') rfl
  -- the end is the product with the half-line
  let j : C(L × ↥(Set.Ioi a), ↥(U ∩ (Uᶜ ∪ e '' (univ ×ˢ Set.Ioi a)))) :=
    ⟨fun x => ⟨e (x.1, x.2), hUO.symm ▸ ⟨_, ⟨trivial, x.2.2⟩, rfl⟩⟩,
      (e.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        ).subtype_mk _⟩
  have hj : IsHomeomorph j := by
    have hemb : IsOpenEmbedding fun x : L × ↥(Set.Ioi a) => e (x.1, (x.2 : ℝ)) :=
      he.comp (IsOpenEmbedding.id.prodMap isOpen_Ioi.isOpenEmbedding_subtypeVal)
    refine isHomeomorph_iff_isEmbedding_surjective.2
      ⟨hemb.isEmbedding.codRestrict _ _, fun y => ?_⟩
    obtain ⟨⟨l, s⟩, ⟨-, hs⟩, h⟩ := hUO.subset y.2
    exact ⟨(l, ⟨s, hs⟩), Subtype.ext h⟩
  let sec : C(L, L × ↥(Set.Ioi a)) :=
    ⟨fun l => (l, ⟨a + 1, show a < a + 1 by linarith⟩), continuous_id.prodMk continuous_const⟩
  refine ⟨(singularCohomologyB.map ℚ ℚ k (j.comp sec)).restrict fun _ hx =>
    apply_mem_primitivePart _ (map_map_comm (fun y => Subtype.ext (hge y _).symm) k) hx, ?_⟩
  refine (injective_iff_map_eq_zero _).2 fun ⟨x, hx⟩ h => Subtype.ext ?_
  have h' : singularCohomologyB.map ℚ ℚ k (j.comp sec) x = 0 := congrArg Subtype.val h
  rw [singularCohomologyB.map_comp, LinearMap.comp_apply] at h'
  have h0 : singularCohomologyB.map ℚ ℚ k j x = 0 :=
    (injective_iff_map_eq_zero _).1 (injective_map_section a k) _ h'
  let j' : C(↥(U ∩ (Uᶜ ∪ e '' (univ ×ˢ Set.Ioi a))), L × ↥(Set.Ioi a)) :=
    ⟨hj.homeomorph.symm, hj.homeomorph.symm.continuous⟩
  have hinv := congrArg (singularCohomologyB.map ℚ ℚ k j') h0
  rw [map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at hinv
  rwa [show j.comp j' = ContinuousMap.id _ from
    ContinuousMap.ext fun y => hj.homeomorph.apply_symm_apply y, singularCohomologyB.map_id,
    LinearMap.id_apply] at hinv

/-- **An acyclic collar.**  If the base has no primitive cohomology in degrees one to three the
end is primitively acyclic. -/
theorem hasAcyclicEnd_of_collar {X : Type} [TopologicalSpace X] [T2Space X] (g : X ≃ₜ X)
    {U : Set X} (hgU : g ⁻¹' U = U) {e : C(L × ℝ, X)} (he : IsOpenEmbedding e)
    (heU : range e ⊆ U) (gL' : L ≃ₜ L) (hge : ∀ l t, g (e (l, t)) = e (gL' l, t))
    (hclosed : ∀ a, IsClosed (Uᶜ ∪ e '' (univ ×ˢ Set.Ici a)))
    (hopen : ∀ a, IsOpen (Uᶜ ∪ e '' (univ ×ˢ Set.Ioi a)))
    (hL : ∀ k, 1 ≤ k → k ≤ 3 →
      primitivePart N (singularCohomologyB.map ℚ ℚ k (gL' : C(L, L))) = ⊥) :
    HasAcyclicEnd g N U := fun K hK hKU => by
  obtain ⟨O, hO, hUO, hKO, gc, hgc, hgO, h⟩ :=
    exists_end_of_collar (N := N) g hgU he heU gL' hge hclosed hopen K hK hKU
  refine ⟨O, hO, hUO, hKO, gc, hgc, hgO, fun k hk hk' => (Submodule.eq_bot_iff _).2 fun x hx => ?_⟩
  obtain ⟨f, hf⟩ := h k
  have : (⟨x, hx⟩ : primitivePart N (singularCohomologyB.map ℚ ℚ k gc)) = 0 :=
    hf ((map_zero f).symm ▸ Subtype.ext ((Submodule.mem_bot ℚ).1 (hL k hk hk' ▸ (f ⟨x, hx⟩).2)))
  exact congrArg Subtype.val this

/-- **A collar with a defect.**  If the base has primitive cohomology of dimension at most `η` in
degree two and none in degree three, so has the end. -/
theorem hasPrimitiveEnd_of_collar {X : Type} [TopologicalSpace X] [T2Space X] (g : X ≃ₜ X)
    {U : Set X} (hgU : g ⁻¹' U = U) {e : C(L × ℝ, X)} (he : IsOpenEmbedding e)
    (heU : range e ⊆ U) (gL' : L ≃ₜ L) (hge : ∀ l t, g (e (l, t)) = e (gL' l, t))
    (hclosed : ∀ a, IsClosed (Uᶜ ∪ e '' (univ ×ˢ Set.Ici a)))
    (hopen : ∀ a, IsOpen (Uᶜ ∪ e '' (univ ×ˢ Set.Ioi a))) {η : ℕ}
    [FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 (gL' : C(L, L))))]
    (h2 : finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 (gL' : C(L, L)))) ≤ η)
    (h3 : primitivePart N (singularCohomologyB.map ℚ ℚ 3 (gL' : C(L, L))) = ⊥) :
    HasPrimitiveEnd g N η U := fun K hK hKU => by
  obtain ⟨O, hO, hUO, hKO, gc, hgc, hgO, h⟩ :=
    exists_end_of_collar (N := N) g hgU he heU gL' hge hclosed hopen K hK hKU
  obtain ⟨f, hf⟩ := h 2
  obtain ⟨f', hf'⟩ := h 3
  refine ⟨O, hO, hUO, hKO, gc, hgc, hgO, Module.Finite.of_injective f hf,
    (LinearMap.finrank_le_finrank_of_injective hf).trans h2, (Submodule.eq_bot_iff _).2 fun x hx => ?_⟩
  have : (⟨x, hx⟩ : primitivePart N (singularCohomologyB.map ℚ ℚ 3 gc)) = 0 :=
    hf' ((map_zero f').symm ▸ Subtype.ext ((Submodule.mem_bot ℚ).1 (h3 ▸ (f' ⟨x, hx⟩).2)))
  exact congrArg Subtype.val this

end CassonGordon

end
