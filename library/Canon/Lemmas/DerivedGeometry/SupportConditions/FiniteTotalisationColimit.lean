/-
Filtered colimits of totalisation towers.
-/
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteTotalisation
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Filtered colimits of totalisation towers

If the cochains of a cocone of towers are filtered colimits, so are the stages, by induction on
the stage. Groups that embed in stage `N` with the image of stage `N + 1`, as the limits do when
the cochains are exact above `N`, then form a filtered colimit too: only two stages enter, so the
limit commutes with the colimit.

## Main results

* `DerivedGeometry.SupportConditions.TotalisationTower.nonempty_isColimit_stage`
* `DerivedGeometry.SupportConditions.TotalisationTower.nonempty_isColimit_of_range_le`
-/

universe u

open CategoryTheory Limits

namespace DerivedGeometry.SupportConditions

variable {J : Type u} [SmallCategory J] [IsFiltered J]

/-- A cocone of abelian groups over a filtered category is a colimit exactly when every element
comes from some stage and what becomes zero is already zero at a later stage. -/
theorem nonempty_isColimit_iff_exists {G : J ⥤ AddCommGrpCat.{u}} (b : Cocone G) :
    Nonempty (IsColimit b) ↔ (∀ x : b.pt, ∃ j y, b.ι.app j y = x) ∧
      ∀ j y, b.ι.app j y = 0 → ∃ (k : J) (f : j ⟶ k), G.map f y = 0 := by
  refine ⟨fun ⟨hb⟩ => ⟨Concrete.isColimit_exists_rep G hb, fun j y hy => ?_⟩, fun ⟨hs, hz⟩ => ?_⟩
  · obtain ⟨k, f, g, h⟩ := Concrete.isColimit_exists_of_rep_eq G hb y 0 (hy.trans (map_zero _).symm)
    exact ⟨k, f, h.trans (map_zero _)⟩
  · have := reflectsColimit_of_reflectsIsomorphisms G (forget AddCommGrpCat.{u})
    refine ⟨isColimitOfReflects (forget AddCommGrpCat.{u}) (Types.FilteredColimit.isColimitOf' _ _
      (fun x => ?_) fun (j : J) (y y' : G.obj j) (h : b.ι.app j y = b.ι.app j y') => ?_)⟩
    · obtain ⟨j, y, hy⟩ := hs x
      exact ⟨j, y, hy.symm⟩
    · obtain ⟨k, f, hf⟩ := hz j (y - y') ((map_sub _ _ _).trans (sub_eq_zero.2 h))
      have hy : G.map f y = G.map f y' := sub_eq_zero.1 ((map_sub _ _ _).symm.trans hf)
      exact ⟨k, f, hy⟩

namespace TotalisationTower

/-- Maps of towers. -/
@[ext]
structure Hom (X Y : TotalisationTower.{u}) where
  /-- The map of cochains. -/
  onC : ∀ s i, X.C s i →+ Y.C s i
  /-- The map of stages. -/
  onT : ∀ s i, X.T s i →+ Y.T s i
  /-- The map commutes with restriction. -/
  r_onT : ∀ s i x, Y.r s i (onT (s + 1) i x) = onT s i (X.r s i x)
  /-- The map commutes with the inclusions of the fibres. -/
  a_onC : ∀ s i c, Y.a s i (onC s i c) = onT s i (X.a s i c)
  /-- The map commutes with the connecting maps. -/
  δ_onT : ∀ s i x, Y.δ s i (onT s i x) = onC (s + 1) (i + 1) (X.δ s i x)

instance : Category TotalisationTower.{u} where
  Hom := Hom
  id X :=
    { onC := fun _ _ => .id _
      onT := fun _ _ => .id _
      r_onT := fun _ _ _ => rfl
      a_onC := fun _ _ _ => rfl
      δ_onT := fun _ _ _ => rfl }
  comp {X Y Z} f g :=
    { onC := fun s i => (g.onC s i).comp (f.onC s i)
      onT := fun s i => (g.onT s i).comp (f.onT s i)
      r_onT := fun s i x => by simp [g.r_onT, f.r_onT]
      a_onC := fun s i c => by simp [g.a_onC, f.a_onC]
      δ_onT := fun s i x => by simp [g.δ_onT, f.δ_onT] }

/-- The groups of stage `s` in degree `i`. -/
def stageFunctor (s : ℕ) (i : ℤ) : TotalisationTower.{u} ⥤ AddCommGrpCat.{u} where
  obj X := X.T s i
  map f := AddCommGrpCat.ofHom (f.onT s i)

/-- The cochains of step `s` in degree `i`. -/
def cochainFunctor (s : ℕ) (i : ℤ) : TotalisationTower.{u} ⥤ AddCommGrpCat.{u} where
  obj X := X.C s i
  map f := AddCommGrpCat.ofHom (f.onC s i)

variable {F : J ⥤ TotalisationTower.{u}} (c : Cocone F)

/-- If all cochains are filtered colimits, so are all stages. -/
theorem nonempty_isColimit_stage
    (hc : ∀ s i, Nonempty (IsColimit ((cochainFunctor s i).mapCocone c)))
    (s : ℕ) (i : ℤ) : Nonempty (IsColimit ((stageFunctor s i).mapCocone c)) := by
  let ι : ∀ j, Hom (F.obj j) c.pt := fun j => c.ι.app j
  have hC : ∀ s i, (∀ x : c.pt.C s i, ∃ j y, (ι j).onC s i y = x) ∧
      ∀ j y, (ι j).onC s i y = 0 → ∃ (k : J) (f : j ⟶ k), (F.map f).onC s i y = 0 := fun s i =>
    (nonempty_isColimit_iff_exists _).1 (hc s i)
  have hw : ∀ {j k : J} (f : j ⟶ k) s i y,
      (ι k).onT s i ((F.map f).onT s i y) = (ι j).onT s i y := fun f s i y =>
    congrArg (fun g : Hom _ _ => g.onT s i y) (c.w f)
  have hwC : ∀ {j k : J} (f : j ⟶ k) s i y,
      (ι k).onC s i ((F.map f).onC s i y) = (ι j).onC s i y := fun f s i y =>
    congrArg (fun g : Hom _ _ => g.onC s i y) (c.w f)
  rw [nonempty_isColimit_iff_exists]
  change (∀ x : c.pt.T s i, ∃ j y, (ι j).onT s i y = x) ∧
    ∀ j y, (ι j).onT s i y = 0 → ∃ (k : J) (f : j ⟶ k), (F.map f).onT s i y = 0
  induction s generalizing i with
  | zero =>
    refine ⟨fun x => ?_, fun j y hy => ?_⟩
    · obtain ⟨z, rfl⟩ := (c.pt.bijective_a_zero i).2 x
      obtain ⟨j, w, rfl⟩ := (hC 0 i).1 z
      exact ⟨j, _, ((ι j).a_onC 0 i w).symm⟩
    · obtain ⟨w, rfl⟩ := ((F.obj j).bijective_a_zero i).2 y
      rw [← (ι j).a_onC] at hy
      obtain ⟨k, f, hf⟩ := (hC 0 i).2 j w ((c.pt.bijective_a_zero i).1 (hy.trans (map_zero _).symm))
      refine ⟨k, f, ?_⟩
      rw [← (F.map f).a_onC]
      exact (congrArg _ hf).trans (map_zero _)
  | succ s ih =>
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    refine ⟨fun x => ?_, fun j y hy => ?_⟩
    · obtain ⟨j, t, ht⟩ := (ih (i + 1)).1 (c.pt.r s (i + 1) x)
      obtain ⟨k, f, hf⟩ := (hC (s + 1) (i + 1 + 1)).2 j ((F.obj j).δ s (i + 1) t)
        (((ι j).δ_onT s (i + 1) t).symm.trans
          ((congrArg _ ht).trans ((c.pt.exact_r_δ s (i + 1)).apply_apply_eq_zero x)))
      obtain ⟨z, hz⟩ := ((F.obj k).exact_r_δ s (i + 1) ((F.map f).onT s (i + 1) t)).1
        (((F.map f).δ_onT s (i + 1) t).trans hf)
      obtain ⟨d, hd⟩ := (c.pt.exact_a_r s (i + 1) (x - (ι k).onT (s + 1) (i + 1) z)).1
        (by rw [map_sub, (ι k).r_onT, hz, hw, ht, sub_self])
      obtain ⟨l, d', rfl⟩ := (hC (s + 1) (i + 1)).1 d
      refine ⟨IsFiltered.max k l, (F.map (IsFiltered.leftToMax k l)).onT _ _ z +
        (F.map (IsFiltered.rightToMax k l)).onT _ _ ((F.obj l).a _ _ d'), ?_⟩
      rw [map_add, hw, hw, ← (ι l).a_onC]
      exact eq_add_of_sub_eq' hd.symm |>.symm
    · obtain ⟨k, f, hf⟩ := (ih (i + 1)).2 j ((F.obj j).r s (i + 1) y)
        (((ι j).r_onT s (i + 1) y).symm.trans ((congrArg _ hy).trans (map_zero _)))
      obtain ⟨d, hd⟩ := ((F.obj k).exact_a_r s (i + 1) ((F.map f).onT (s + 1) (i + 1) y)).1
        (((F.map f).r_onT s (i + 1) y).trans hf)
      obtain ⟨p, hp⟩ := (c.pt.exact_δ_a s i ((ι k).onC (s + 1) (i + 1) d)).1
        (by rw [(ι k).a_onC, hd, hw, hy])
      obtain ⟨l, q, rfl⟩ := (ih i).1 p
      rw [(ι l).δ_onT] at hp
      obtain ⟨m, g, hg⟩ := (hC (s + 1) (i + 1)).2 (IsFiltered.max k l)
        ((F.map (IsFiltered.leftToMax k l)).onC _ _ d -
          (F.map (IsFiltered.rightToMax k l)).onC _ _ ((F.obj l).δ s i q))
        ((map_sub ((ι _).onC _ _) _ _).trans (by rw [hwC, hwC, hp, sub_self]))
      refine ⟨m, f ≫ IsFiltered.leftToMax k l ≫ g, ?_⟩
      rw [F.map_comp, F.map_comp]
      change (F.map g).onT _ _ ((F.map _).onT _ _ ((F.map f).onT _ _ y)) = 0
      rw [← hd, ← (F.map _).a_onC, ← (F.map g).a_onC]
      have hg' := (map_sub ((F.map g).onC _ _) _ _).symm.trans hg
      rw [sub_eq_zero.1 hg', ← (F.map _).δ_onT, ← (F.map g).δ_onT]
      exact ((F.obj m).exact_δ_a s i).apply_apply_eq_zero _

/-- Groups that embed in stage `N`, with the image of the stage after, form a filtered colimit
when these two stages do. -/
theorem nonempty_isColimit_of_range_le {N : ℕ} {i : ℤ}
    (hN : Nonempty (IsColimit ((stageFunctor N i).mapCocone c)))
    (hN' : Nonempty (IsColimit ((stageFunctor (N + 1) i).mapCocone c)))
    {H : J ⥤ AddCommGrpCat.{u}} (b : Cocone H) (p : ∀ j, H.obj j →+ (F.obj j).T N i)
    (q : b.pt →+ c.pt.T N i)
    (hp : ∀ {j k : J} (f : j ⟶ k) g, p k (H.map f g) = (F.map f).onT N i (p j g))
    (hq : ∀ j g, q (b.ι.app j g) = (c.ι.app j).onT N i (p j g))
    (hp' : ∀ j, Function.Injective (p j)) (hq' : Function.Injective q)
    (hpr : ∀ j, ((F.obj j).r N i).range ≤ (p j).range) (hqr : q.range ≤ (c.pt.r N i).range) :
    Nonempty (IsColimit b) := by
  let ι : ∀ j, Hom (F.obj j) c.pt := fun j => c.ι.app j
  have hz : ∀ j y, (ι j).onT N i y = 0 → ∃ (k : J) (f : j ⟶ k), (F.map f).onT N i y = 0 :=
    ((nonempty_isColimit_iff_exists _).1 hN).2
  have hs : ∀ x : c.pt.T (N + 1) i, ∃ j y, (ι j).onT (N + 1) i y = x :=
    ((nonempty_isColimit_iff_exists _).1 hN').1
  rw [nonempty_isColimit_iff_exists]
  refine ⟨fun x => ?_, fun j g hg => ?_⟩
  · obtain ⟨w, hw⟩ := hqr ⟨x, rfl⟩
    obtain ⟨j, v, rfl⟩ := hs w
    obtain ⟨g, hg⟩ := hpr j ⟨v, rfl⟩
    refine ⟨j, g, hq' ?_⟩
    exact (hq j g).trans ((congrArg _ hg).trans (((ι j).r_onT N i v).symm.trans hw))
  · obtain ⟨k, f, hf⟩ := hz j (p j g) ((hq j g).symm.trans ((congrArg q hg).trans (map_zero q)))
    exact ⟨k, f, hp' k ((hp f g).trans (hf.trans (map_zero _).symm))⟩

end TotalisationTower

end DerivedGeometry.SupportConditions
