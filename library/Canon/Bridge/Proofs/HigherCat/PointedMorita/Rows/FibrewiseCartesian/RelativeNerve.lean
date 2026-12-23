/-
Relative nerves of pullbacks and along isomorphisms of the base.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Relative nerves of pullbacks and of reindexed diagrams

The relative nerve of a levelwise pullback of diagrams is the pullback of the relative nerves, and
that of a diagram restricted along an isomorphism of categories is that of the diagram.

## Main results

* `Canon.RelativeNerve.isPullback_mapNat`
* `Canon.RelativeNerve.isIso_reindex`
-/

universe u v

open CategoryTheory Simplicial Opposite Limits

namespace Canon.RelativeNerve

/-- The relative nerve takes levelwise pullbacks to pullbacks. -/
theorem isPullback_mapNat {I : Type} [SmallCategory I] {P H Y Z : I ⥤ SSet.{u}} {a : P ⟶ H}
    {b : P ⟶ Y} {e : H ⟶ Z} {g : Y ⟶ Z}
    (sq : ∀ i, IsPullback (a.app i) (b.app i) (e.app i) (g.app i)) :
    IsPullback (mapNat a) (mapNat b) (mapNat e) (mapNat g) := by
  refine IsPullback.of_forall_isPullback_app fun m => (Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun s => ?_, ?_, ?_⟩
  · refine Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (sq (s.base.obj j)).w _) (s.fibre j)
  · rintro ⟨c, f, hf⟩ ⟨c', f', hf'⟩ ⟨ha, hb⟩
    obtain rfl : c = c' := congrArg Simplex.base ha
    refine Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
    exact Types.ext_of_isPullback ((sq _).app _) (congrFun (eq_of_heq (Simplex.ext_iff.1 ha).2) j)
      (congrFun (eq_of_heq (Simplex.ext_iff.1 hb).2) j)
  · rintro ⟨c, f, hf⟩ ⟨c', f', hf'⟩ h
    obtain rfl : c = c' := congrArg Simplex.base h
    choose s hs hs' using fun j => Types.exists_of_isPullback ((sq _).app _) (f j) (f' j)
      (congrFun (eq_of_heq (Simplex.ext_iff.1 h).2) j)
    have hc : ∀ (i j) (hij : i ≤ j), (P.map (c.map (homOfLE hij))).app _ (s i) =
        (P.obj (c.obj j)).map (initialIncl hij).op (s j) := fun i j hij => by
      refine Types.ext_of_isPullback ((sq _).app _) ?_ ?_
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality _) _) (s i)).trans
          (Eq.trans ?_ (NatTrans.naturality_apply (a.app _) (initialIncl hij).op (s j)).symm)
        show (H.map _).app _ ((a.app _).app _ (s i)) =
          (H.obj _).map _ ((a.app _).app _ (s j))
        rw [hs, hs]
        exact hf i j hij
      · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (b.naturality _) _) (s i)).trans
          (Eq.trans ?_ (NatTrans.naturality_apply (b.app _) (initialIncl hij).op (s j)).symm)
        show (Y.map _).app _ ((b.app _).app _ (s i)) =
          (Y.obj _).map _ ((b.app _).app _ (s j))
        rw [hs', hs']
        exact hf' i j hij
    exact ⟨⟨c, s, hc⟩, Simplex.ext rfl (heq_of_eq (funext hs)),
      Simplex.ext rfl (heq_of_eq (funext hs'))⟩

variable {I : Type} [SmallCategory I] {D : Type u} [Category.{0} D] (G : I ⥤ D)

/-- The map from the relative nerve of a restricted diagram. -/
def reindex (F : D ⥤ SSet.{u}) : relativeNerve (G ⋙ F) ⟶ relativeNerve F where
  app _ := ↾fun s =>
    { base := s.base ⋙ G
      fibre := s.fibre
      compat := s.compat }
  naturality _ _ _ := rfl

/-- The maps from the relative nerves of restricted diagrams are natural. -/
theorem mapNat_reindex {F F' : D ⥤ SSet.{u}} (α : F ⟶ F') :
    mapNat (Functor.whiskerLeft G α) ≫ reindex G F' = reindex G F ≫ mapNat α :=
  rfl

/-- Restriction along an isomorphism of categories does not change the relative nerve. -/
theorem isIso_reindex (F : D ⥤ SSet.{u}) {G' : D ⥤ I} (h₁ : G ⋙ G' = 𝟭 I) (h₂ : G' ⋙ G = 𝟭 D) :
    IsIso (reindex G F) := by
  have : ∀ m, IsIso ((reindex G F).app m) := fun m => by
    rw [isIso_iff_bijective]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, f, hf⟩ ⟨c', f', hf'⟩ h
      obtain rfl : c = c' := by
        have e := congrArg (fun s : Simplex F m.unop.len => s.base ⋙ G') h
        change (c ⋙ G) ⋙ G' = (c' ⋙ G) ⋙ G' at e
        rwa [Functor.assoc, Functor.assoc, h₁] at e
      exact Simplex.ext rfl (heq_of_eq (eq_of_heq (Simplex.ext_iff.1 h).2))
    · rintro ⟨c, f, hf⟩
      obtain ⟨c₀, rfl⟩ : ∃ c₀ : ComposableArrows I m.unop.len, c₀ ⋙ G = c :=
        ⟨c ⋙ G', by rw [Functor.assoc, h₂]; rfl⟩
      exact ⟨⟨c₀, f, hf⟩, rfl⟩
  exact NatIso.isIso_of_isIso_app _

end Canon.RelativeNerve
