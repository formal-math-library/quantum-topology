/-
All triangulations of a bordism have one value.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Collar.Proofs.Follows
import Canon.Lemmas.DefectTQFT.SmoothBord.Collar.Proofs.LinkedNumbers

/-!
# All triangulations of a bordism have one value

A monoidal functor that takes one value on the two balls of each Pachner move takes one value on the
duals of a triangulated bordism with and without the prism over one end. Hence it takes one value on
the duals of all triangulations of a bordism that agree on the ends.

## Main results

* `DefectTQFT.SmoothedBordism.map_prism_comp_dual`,
  `DefectTQFT.SmoothedBordism.map_dual_comp_prism`: the prism over one end.
* `DefectTQFT.SmoothedBordism.map_dual_eq_of_mk_eq`: all triangulations.
-/

open CategoryTheory hiding Injective
open Set Function TriangulationB

namespace DefectTQFT.SmoothedBordism

universe u v w

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} {L : Fin (m + 2) → Type u}
  {Λ : DualLabels L} {F : (adjacencyLevel.{u} (m + 1)).Maps L} {hΛ : Λ.HasDualModels F}
  {C : Type v} [Category.{w} C] [MonoidalCategory C] {Z : DecoratedClosed F ⥤ C} [Z.Monoidal]
  (hZ : DualLabels.IsInvariant hΛ Z)
  (u : SmoothedBordism W s t)

include hZ

/-- The prism over the source does not change the value. -/
theorem map_prism_comp_dual :
    Z.map ((s.prism.dual hΛ).toHom ≫ (u.dual hΛ).toHom) = Z.map (u.dual hΛ).toHom := by
  obtain ⟨v, j₁, j₂, g₁, g₂, hG, h, h₁, h₂⟩ := u.exists_isGlued_prism_left
  obtain ⟨e, E, he₁, he₂⟩ := h.exists_areNumbered_left
  have hρ₁ (k) : baseNumber (e (g₁ k)) = u.inVertex (prismProj _ k) :=
    (congrArg _ (he₁ k)).trans (baseNumber_prismNumber _ k)
  have hρ₂ (r) : baseNumber (e (g₂ r)) = r :=
    (congrArg _ (he₂ r)).trans (baseNumber_levelNumber r 1)
  have hne (i) (hi : e i ≠ endNumber u.inVertex 0 (baseNumber (e i))) :
      e i = levelNumber (baseNumber (e i)) 1 ∧ baseNumber (e i) ∈ range u.inVertex := by
    rcases h.isAmalgam.cover i with ⟨k, rfl⟩ | ⟨r, rfl⟩
    · rw [hρ₁, endNumber_apply, he₁] at hi
      rw [hρ₁, he₁]
      induction k using Fin.addCases with
      | left a => exact absurd (by rw [prismNumber_castAdd, prismProj_castAdd]) hi
      | right a => exact ⟨by rw [prismNumber_natAdd, prismProj_natAdd], mem_range_self _⟩
    · rw [hρ₂, he₂] at hi ⊢
      exact ⟨rfl, by_contra fun hr => hi (endNumber_of_notMem 0 hr).symm⟩
  rw [← h.toHom_dual hG hΛ]
  have hinj : InjOn (baseNumber ∘ e) {i | e i ≠ endNumber u.inVertex 0 (baseNumber (e i))} :=
    fun i hi k hk hik => E.injective ((hne i hi).1.trans ((congrArg (levelNumber · 1) hik).trans
      (hne k hk).1.symm))
  refine E.map_dual_eq_of_areLinked hZ (E.areLinked_of_followsAt (ρ := baseNumber ∘ e)
    (fun x hx => h.followsAt_left hG h₁ h₂ hρ₁ hρ₂ hx)
    (fun a => by rw [comp_apply, E.inVertex, baseNumber_endNumber])
    (fun b => by rw [comp_apply, E.outVertex, baseNumber_endNumber]) hinj
    (Fin.val_injective.comp_injOn hinj) fun i j k hi hk hij hjk => ?_)
  obtain ⟨a, ha⟩ := (hne i hi).2
  rw [comp_apply, ← ha, endNumber_apply] at hij
  rcases h.isAmalgam.exists_mem _ hjk with ⟨c, hc, hcj⟩ | ⟨c, -, hcj⟩
  · obtain ⟨j', hj, rfl⟩ := Finset.mem_image.1 (hcj ▸ Finset.mem_insert_self j {k})
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1
      (hcj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
    exact ha.symm.trans_le (le_of_prismNumber_eq u.strictMono_inVertex.monotone hc hj hk'
      ((he₁ j').symm.trans hij.symm) ((he₁ k').symm.trans (hne _ hk).1))
  · obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 (hcj ▸ Finset.mem_insert_self j {k})
    rw [he₂, levelNumber_inj] at hij
    exact absurd hij.2 zero_ne_one

/-- The prism over the target does not change the value. -/
theorem map_dual_comp_prism :
    Z.map ((u.dual hΛ).toHom ≫ (t.prism.dual hΛ).toHom) = Z.map (u.dual hΛ).toHom := by
  obtain ⟨v, j₁, j₂, g₁, g₂, hG, h, h₁, h₂⟩ := u.exists_isGlued_prism_right
  obtain ⟨e, E, he₁, he₂⟩ := h.exists_areNumbered_right
  have hρ₁ (r) : baseNumber (e (g₁ r)) = r :=
    (congrArg _ (he₁ r)).trans (baseNumber_levelNumber r 0)
  have hρ₂ (k) : baseNumber (e (g₂ k)) = u.outVertex (prismProj _ k) :=
    (congrArg _ (he₂ k)).trans (baseNumber_prismNumber _ k)
  have hne (i) (hi : e i ≠ endNumber u.outVertex 1 (baseNumber (e i))) :
      e i = levelNumber (baseNumber (e i)) 0 ∧ baseNumber (e i) ∈ range u.outVertex := by
    rcases h.isAmalgam.cover i with ⟨r, rfl⟩ | ⟨k, rfl⟩
    · rw [hρ₁, he₁] at hi ⊢
      exact ⟨rfl, by_contra fun hr => hi (endNumber_of_notMem 1 hr).symm⟩
    · rw [hρ₂, endNumber_apply, he₂] at hi
      rw [hρ₂, he₂]
      induction k using Fin.addCases with
      | left a => exact ⟨by rw [prismNumber_castAdd, prismProj_castAdd], mem_range_self _⟩
      | right a => exact absurd (by rw [prismNumber_natAdd, prismProj_natAdd]) hi
  rw [← h.toHom_dual hG hΛ]
  have hinj : InjOn (baseNumber ∘ e) {i | e i ≠ endNumber u.outVertex 1 (baseNumber (e i))} :=
    fun i hi k hk hik => E.injective ((hne i hi).1.trans ((congrArg (levelNumber · 0) hik).trans
      (hne k hk).1.symm))
  refine E.map_dual_eq_of_areLinked hZ (E.areLinked_of_followsAt (ρ := baseNumber ∘ e)
    (fun x hx => h.followsAt_right hG h₁ h₂ hρ₁ hρ₂ hx)
    (fun a => by rw [comp_apply, E.inVertex, baseNumber_endNumber])
    (fun b => by rw [comp_apply, E.outVertex, baseNumber_endNumber]) hinj
    ((Fin.val_injective.comp Fin.rev_injective).comp_injOn hinj) fun i j k hi hk hij hjk => ?_)
  obtain ⟨a, ha⟩ := (hne i hi).2
  rw [comp_apply, ← ha, endNumber_apply] at hij
  rcases h.isAmalgam.exists_mem _ hjk with ⟨c, -, hcj⟩ | ⟨c, hc, hcj⟩
  · obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 (hcj ▸ Finset.mem_insert_self j {k})
    rw [he₁, levelNumber_inj] at hij
    exact absurd hij.2 one_ne_zero
  · obtain ⟨j', hj, rfl⟩ := Finset.mem_image.1 (hcj ▸ Finset.mem_insert_self j {k})
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1
      (hcj ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
    exact Fin.rev_le_rev.2 ((le_of_prismNumber_eq u.strictMono_outVertex.monotone hc hk' hj
      ((he₂ k').symm.trans (hne _ hk).1) ((he₂ j').symm.trans hij.symm)).trans_eq ha)

/-- **All triangulations of a bordism** that agree on the ends have one value. -/
theorem map_dual_eq_of_mk_eq {W' : BordismB X Y} (u' : SmoothedBordism W' s t)
    (h : @Eq (X ⟶ Y) (BordismB.Hom.mk W) (BordismB.Hom.mk W')) :
    Z.map (u.dual hΛ).toHom = Z.map (u'.dual hΛ).toHom := by
  obtain ⟨A, a, ha, hA, hs⟩ := s.exists_isFull hΛ
  obtain ⟨B, b, hb, hB, ht⟩ := t.exists_isFull hΛ
  have hl {W : BordismB X Y} (u : SmoothedBordism W s t) := u.map_prism_comp_dual hZ
  have hr {W : BordismB X Y} (u : SmoothedBordism W s t) := u.map_dual_comp_prism hZ
  simp only [Functor.map_comp] at hl hr
  have key {W : BordismB X Y} (u : SmoothedBordism W s t) :
      Z.map (((a.dual hΛ).toHom ≫ (u.dual hΛ).toHom) ≫ (b.dual hΛ).toHom) =
        Z.map (u.dual hΛ).toHom := by
    rw [hs, ht]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (hr u), hr u, hl u, hl u]
  have full {W : BordismB X Y} (u : SmoothedBordism W s t) :
      ∃ (M : BordismB X Y) (μ : SmoothedBordism M s t), μ.toBordismTriangulation.IsFull ∧
        @Eq (X ⟶ Y) (BordismB.Hom.mk M) (BordismB.Hom.mk W) ∧
        Z.map (μ.dual hΛ).toHom = Z.map (u.dual hΛ).toHom := by
    obtain ⟨M, μ, hμ, hM, h⟩ := SmoothedBordism.exists_pad ha u hb hΛ
    exact ⟨M, μ, hμ, by rw [hM, hA, hB, Category.id_comp, Category.comp_id], by rw [h, key]⟩
  obtain ⟨M, μ, hμ, hM, hu⟩ := full u
  obtain ⟨M', μ', hμ', hM', hu'⟩ := full u'
  rw [← hu, ← hu', ← key μ, ← key μ']
  exact SmoothedBordism.map_dual_eq ha hb hZ μ μ' hμ hμ' (hM.trans (h.trans hM'.symm))

end DefectTQFT.SmoothedBordism
