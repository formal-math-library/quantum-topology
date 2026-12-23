import Canon.FactorizationHomology.OpenFamilies
import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.InfinityOperad

/-!
# The open subsets of a space form an ∞-operad

A morphism of families of opens over an inert map is coCartesian when each member of the target is
the member of the source that is sent to it.  A family of opens is the relative product of its
members.

## Main results

* `Checks.OpenFam.isInfinityOperad_proj`: the nerve of the category of finite families of opens is
  an ∞-operad.
-/

universe u

open CategoryTheory SSet InfinityCat FactorizationHomology TopologicalSpace
open ComplementaryLemmas.OperatorNerve

namespace Checks.OpenFam

variable {X : Type u} [TopologicalSpace X]

variable (X) in
/-- The pointed set of the members of a family of opens, with pointed functions as maps. -/
abbrev toFinPointed : OpenFam X ⥤ FinPointed := OpenFam.index X ⋙ FinPtd.toFinPointed

/-- Every pointed function between the members of two families is given by a partial function. -/
theorem map_eq_iff {U V : OpenFam X} (f : U ⟶ V)
    (α : (toFinPointed X).obj U ⟶ (toFinPointed X).obj V) :
    (toFinPointed X).map f = α ↔ f.1 = FinPtd.ofFinPointed.{u}.map α :=
  ⟨fun h => congrArg FinPtd.ofFinPointed.{u}.map h, fun h =>
    (congrArg FinPtd.toFinPointed.{u}.map h).trans (FinPtd.toFinPointed_ofFinPointed_map α)⟩

/-- A morphism of families of opens is coCartesian when each member of the target is the only member
of the source that is sent to it. -/
theorem isCocartesianOver {U V : OpenFam X} (f : U ⟶ V) {s : Fin V.card → Fin U.card}
    (hs : ∀ a b, f.1 a = some b ↔ a = s b) (h : ∀ b, U.mem (s b) = V.mem b) :
    IsCocartesianOver (toFinPointed X) f := by
  intro W g w hw
  have hk : ∀ b, FinPtd.ofFinPointed.{u}.map w b = g.1 (s b) := fun b => by
    have := congrFun (congrArg FinPtd.ofFinPointed.{u}.map hw) (s b)
    rw [Functor.map_comp] at this
    refine (Eq.trans ?_ this)
    change _ = (f.1 (s b)).bind _
    rw [(hs _ b).2 rfl]
    rfl
  have hi : ∀ b b', b ≠ b' → s b ≠ s b' := fun b b' hne he =>
    hne (Option.some_injective _ (((hs _ b).2 rfl).symm.trans ((hs _ b').2 he)))
  refine ⟨⟨FinPtd.ofFinPointed.{u}.map w, fun b c hb => ?_, fun b b' c hb hb' hne => ?_⟩,
    ⟨(map_eq_iff _ _).2 rfl, Subtype.ext ?_⟩, fun h' hh' => Subtype.ext ((map_eq_iff _ _).1 hh'.1)⟩
  · rw [← h b]
    exact g.2.1 _ _ ((hk b).symm.trans hb)
  · rw [← h b, ← h b']
    exact g.2.2 _ _ c ((hk b).symm.trans hb) ((hk b').symm.trans hb') (hi b b' hne)
  · exact (Functor.map_comp _ _ _).symm.trans (congrArg FinPtd.ofFinPointed.{u}.map hw)

/-- The morphism from a family of opens to one of its members. -/
def toMember (U : OpenFam X) (i : Fin U.card) : U ⟶ ⟨1, fun _ => U.mem i⟩ :=
  ⟨fun a => if a = i then some 0 else none, fun a b h => by
    rw [(Option.ite_none_right_eq_some.1 h).1], fun a a' b h h' hne =>
    absurd ((Option.ite_none_right_eq_some.1 h).1.trans (Option.ite_none_right_eq_some.1 h').1.symm)
      hne⟩

/-- The morphism to a member is coCartesian. -/
theorem isCocartesianOver_toMember (U : OpenFam X) (i : Fin U.card) :
    IsCocartesianOver (toFinPointed X) (toMember U i) :=
  isCocartesianOver _ (s := fun _ => i) (fun a b => by
    obtain rfl := Subsingleton.elim b 0
    exact Option.ite_none_right_eq_some.trans (and_iff_left rfl)) fun _ => rfl

/-- A family of opens is the relative product of its members. -/
theorem isProductOver_toMember (U : OpenFam X) : IsProductOver (toFinPointed X) (toMember U) := by
  intro W α g hg
  have hk : ∀ a i, FinPtd.ofFinPointed.{u}.map α a = some i → (g i).1 a = some 0 := fun a i h => by
    have := congrFun (congrArg FinPtd.ofFinPointed.{u}.map (hg i)) a
    rw [Functor.map_comp] at this
    refine this.symm.trans ?_
    change (FinPtd.ofFinPointed.{u}.map α a).bind _ = _
    rw [h]
    exact if_pos rfl
  refine ⟨⟨FinPtd.ofFinPointed.{u}.map α, fun a i h => (g i).2.1 a 0 (hk a i h),
    fun a a' i h h' => (g i).2.2 a a' 0 (hk a i h) (hk a' i h')⟩,
    ⟨(map_eq_iff _ _).2 rfl, fun i => Subtype.ext ?_⟩, fun h' hh' =>
      Subtype.ext ((map_eq_iff _ _).1 hh'.1)⟩
  exact (Functor.map_comp _ _ _).symm.trans (congrArg FinPtd.ofFinPointed.{u}.map (hg i))

/-- **The open subsets of a space form an ∞-operad.** -/
theorem isInfinityOperad_proj : IsInfinityOperad (OpenFam.proj X) := by
  have w : (Iso.refl (nerve (OpenFam X))).hom ≫ projection (toFinPointed X) =
    OpenFam.proj X ≫ nfinIso.hom := rfl
  refine (and_congr (quasicategory_iff_innerFibrations _ w) (and_congr (inert_lift_iff _ w)
    (and_congr (relative_product_iff _ w) (segal_exists_iff _ w)))).2
      (isInfinityOperad_projection (fun U b α hα => ?_) (fun U => ⟨_, fun _ => rfl, toMember U,
        isProductOver_toMember U, fun i => ⟨isCocartesianOver_toMember U i, ?_⟩⟩) fun n V hV => ?_)
  · have : ∀ j : Fin b, ∃ i : Fin U.card, ∀ a, α.hom.toFun (some a) = some j ↔ a = i := fun j => by
      obtain ⟨i, hi, hu⟩ := hα j
      rcases i with _ | i
      · exact absurd (α.hom.map_point.symm.trans hi) nofun
      · exact ⟨i, fun a => ⟨fun h => Option.some_injective _ (hu _ h), fun h => h ▸ hi⟩⟩
    choose s hs using this
    let f : U ⟶ ⟨b, U.mem ∘ s⟩ := ⟨FinPtd.ofFinPointed.{u}.map α, fun a j h => by
      rw [(hs j a).1 h]; rfl, fun a a' j h h' hne => absurd (((hs j a).1 h).trans
        ((hs j a').1 h').symm) hne⟩
    exact ⟨_, rfl, f, ((map_eq_iff f α).2 rfl).trans (Category.comp_id _).symm,
      isCocartesianOver f (fun a j => hs j a) fun _ => rfl⟩
  · exact (Category.comp_id _).symm
  · have key : ∀ W : OpenFam X, W.card = 1 → ∃ O, W = ⟨1, fun _ => O⟩ := by
      rintro ⟨_, m⟩ rfl
      exact ⟨m 0, congrArg _ (funext fun a => congrArg m (Subsingleton.elim a 0))⟩
    choose O hO using fun i => key (V i) (hV i)
    obtain rfl : V = fun i => ⟨1, fun _ => O i⟩ := funext hO
    exact ⟨⟨n, O⟩, rfl, toMember ⟨n, O⟩, fun i => ⟨isCocartesianOver_toMember ⟨n, O⟩ i,
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩⟩

end Checks.OpenFam
