import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Active
import Canon.Lemmas.FactorizationHomology.Properties.Exact

/-!
# Forgetting members of a family

The projection of a family to some of its members is exact; every exact morphism is the
projection to the members that it does not forget followed by an exact morphism that forgets
none.

## Main results

* `FactorizationHomology.FrFam.isExact_partProj`.
* `FactorizationHomology.FrFam.Hom.IsExact.exists_eq_partProj_comp`.
-/

universe w

open CategoryTheory

noncomputable section

namespace FactorizationHomology.FrFam

variable {n : ℕ} {X Y : FrFam.{w} n} {m : ℕ} {e : Fin m → Fin X.card} (he : Function.Injective e)

theorem index_partProj_eq_none {i : Fin X.card} (hi : ∀ k, e k ≠ i) :
    Hom.index (partProj X he) i = none :=
  congrArg Slot.index (partProj_apply_of_forall X he hi)

/-- A projection to some members is exact. -/
theorem isExact_partProj : Hom.IsExact (partProj X he) := fun k => by
  have hu : ∀ i : {i // Hom.index (partProj X he) i = some k}, e k = i.1 := fun i => by
    obtain ⟨k', hk'⟩ : ∃ k', e k' = i.1 := by
      by_contra h
      push Not at h
      exact Option.some_ne_none k (i.2.symm.trans (index_partProj_eq_none he h))
    obtain rfl : k' = k := Option.some_injective _
      ((congrArg Slot.index (partProj_apply X he k')).symm.trans
        ((congrArg (Hom.index (partProj X he)) hk').trans i.2))
    exact hk'
  have hid : ∀ i : {i // Hom.index (partProj X he) i = some k},
      ∀ h : Hom.index (partProj X he) (e k) = some k,
        Hom.emb (partProj X he) h = Emb1.id _ := fun _ _ => Hom.emb_eq _ (partProj_apply X he k)
  refine ⟨Hom.disjoint_emb _, fun q => ?_, fun i => ?_⟩
  · refine ⟨⟨e k, congrArg Slot.index (partProj_apply X he k)⟩, q, ?_⟩
    rw [hid ⟨e k, congrArg Slot.index (partProj_apply X he k)⟩]
    rfl
  · obtain ⟨i, hi⟩ := i
    obtain rfl := hu ⟨i, hi⟩
    rw [hid ⟨_, hi⟩]
    exact Emb1.hasSmoothInverse_id _

/-- An exact morphism is the projection to the members that it keeps followed by an exact
morphism that forgets no member. -/
theorem Hom.IsExact.exists_eq_partProj_comp {f : X ⟶ Y} (hf : Hom.IsExact f) :
    ∃ (m : ℕ) (e : Fin m → Fin X.card) (he : Function.Injective e) (g : of (X.piece ∘ e) ⟶ Y),
      f = partProj X he ≫ g ∧ Hom.IsExact g ∧ ∀ k, Hom.index g k ≠ none := by
  classical
  let K := {i : Fin X.card // Hom.index f i ≠ none}
  let σ := Fintype.equivFin K
  have he : Function.Injective fun k => (σ.symm k).1 :=
    Subtype.val_injective.comp σ.symm.injective
  have hval : ∀ k, (partIncl X he ≫ f).1 k = f.1 (σ.symm k).1 := fun k => by
    exact congrFun (congrArg Subtype.val (Category.id_comp f)) (σ.symm k).1
  refine ⟨_, _, he, partIncl X he ≫ f,
    ((Category.assoc _ _ _).symm.trans (partProj_comp_partIncl_comp X he f fun i hi =>
      by_contra fun h => hi (σ ⟨i, h⟩) (congrArg Subtype.val (σ.symm_apply_apply _)))).symm,
    fun j => ?_, fun k hk =>
      (σ.symm k).2 ((congrArg Slot.index (hval k)).symm.trans hk)⟩
  have hiff : ∀ k, Hom.index (partIncl X he ≫ f) k = some j ↔
      Hom.index f (σ.symm k).1 = some j := fun k => by
    change ((partIncl X he ≫ f).1 k).index = _ ↔ _
    rw [hval]
    rfl
  have hemb : ∀ (k : {k // Hom.index (partIncl X he ≫ f) k = some j}),
      Hom.emb (partIncl X he ≫ f) k.2 = Hom.emb f ((hiff k.1).1 k.2) := fun k =>
    Hom.emb_eq _ ((hval k.1).trans (Hom.emb_spec f ((hiff k.1).1 k.2)))
  refine ⟨Hom.disjoint_emb _, fun q => ?_, fun k => ?_⟩
  · obtain ⟨⟨i, hi⟩, p, hp⟩ := (hf j).exists_map_eq q
    obtain ⟨k, rfl⟩ : ∃ k, (σ.symm k).1 = i :=
      ⟨σ ⟨i, hi ▸ Option.some_ne_none j⟩, congrArg Subtype.val (σ.symm_apply_apply _)⟩
    exact ⟨⟨k, (hiff k).2 hi⟩, p, by rw [hemb]; exact hp⟩
  · rw [hemb]
    exact (hf j).hasSmoothInverse ⟨_, (hiff k.1).1 k.2⟩

end FactorizationHomology.FrFam
