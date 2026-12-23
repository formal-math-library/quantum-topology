import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration

/-!
# Morphisms of families of colours of left modules

The morphisms under which every point of the target has one preimage are coCartesian; they
regroup the members of a family and drop members, so every pointed map of the indices lifts and
the envelope of the left module operad is a coCartesian fibration.  Under a
coCartesian morphism a member with a point, or with a marked point, receives such a member.

## Main definitions and results

* `ChainFactorization.ModuleFamily.isCoCartesianEdge_of_fibre_singleton`.
* `ChainFactorization.ModuleFamily.regroup`, with `isCoCartesianEdge_regroup`.
* `ChainFactorization.ModuleFamily.toPushforward`, with
  `ChainFactorization.ModuleFamily.isCoCartesianFibration_moduleEnvelope`.
* `ChainFactorization.ModuleFamily.algebraModule`, `ChainFactorization.ModuleFamily.actingPair`:
  the tensor product of an algebra and a module colour and the pair of the two.
* `ChainFactorization.ModuleFamily.exists_point_of_isCoCartesian`,
  `ChainFactorization.ModuleFamily.exists_marked`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace ChainFactorization

namespace ModuleFamily

/-- Two morphisms of families with the same points and indices are equal. -/
theorem hom_ext {X Y : ModuleFamily.{u}} {f g : X ⟶ Y} (h₁ : f.1.1.map = g.1.1.map)
    (h₂ : f.1.1.fibre = g.1.1.fibre) (h₃ : f.1.2 = g.1.2) : f = g :=
  Subtype.ext (Prod.ext (leftModuleOperad.Pair.Hom.ext h₁ h₂) h₃)

/-- A morphism of families under which every point of the target has exactly one preimage is
coCartesian: it may regroup the members and drop whole members, and it multiplies nothing. -/
theorem isCoCartesianEdge_of_fibre_singleton {X Y : ModuleFamily.{u}} (f : X ⟶ Y)
    (ι : Fin Y.points.1 → Fin X.points.1) (hf : ∀ j, f.1.1.fibre j = [ι j]) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff indexFunctor f).2 fun Z g w hw => ?_
  have hw' : ∀ a, (f.1.2 a).bind w = g.1.2 a := congrFun hw
  have hι : ∀ j, f.1.1.map (ι j) = some j := fun j =>
    (f.1.1.mem_fibre _ j).1 (hf j ▸ List.mem_singleton_self _)
  have hi : ∀ {i j}, f.1.1.map i = some j → i = ι j := fun {i j} h =>
    List.mem_singleton.1 (hf j ▸ (f.1.1.mem_fibre i j).2 h)
  have hkeep : ∀ {i z}, g.1.1.map i = some z → ∃ j, f.1.1.map i = some j := fun {i z} h => by
    cases hfi : f.1.1.map i with
    | some j => exact ⟨j, rfl⟩
    | none =>
      have h' := g.2 i
      rw [← hw' (X.index i), h] at h'
      rw [f.2 i, hfi] at h'
      exact absurd h' (Option.some_ne_none _).symm
  let hh : leftModuleOperad.Pair.Hom Y.points Z.points :=
    ⟨((fun j => g.1.1.map (ι j)), fun z => (g.1.1.fibre z).filterMap f.1.1.map),
      fun z => List.Nodup.filterMap (fun a a' b h h' => (hi h).trans (hi h').symm)
        (g.1.1.nodup_fibre z),
      fun j z => List.mem_filterMap.trans
        ⟨fun ⟨i, hz, hj⟩ => (congrArg g.1.1.map (hi hj).symm).trans ((g.1.1.mem_fibre i z).1 hz),
          fun h => ⟨ι j, (g.1.1.mem_fibre _ z).2 h, hι j⟩⟩,
      fun j hj z h => by
        obtain ⟨l, s, hl, hs, -⟩ := f.1.1.exists_fibre_eq hj
        obtain rfl : ι j = s := List.mem_singleton.1
          (hf j ▸ hl ▸ List.mem_append_right l List.mem_cons_self) |>.symm
        exact g.1.1.mem_of_map_eq hs h,
      fun z hz => by
        obtain ⟨l, s, hl, hs, hls⟩ := g.1.1.exists_fibre_eq hz
        obtain ⟨t, ht⟩ := hkeep
          ((g.1.1.mem_fibre s z).1 (hl ▸ List.mem_append_right l List.mem_cons_self))
        refine ⟨l.filterMap f.1.1.map, t, ?_, f.1.1.mem_of_map_eq hs ht, fun j hj hm => ?_⟩
        · change (g.1.1.fibre z).filterMap _ = _
          simp [hl, List.filterMap_append, ht]
        · obtain ⟨i, hil, hij⟩ := List.mem_filterMap.1 hj
          obtain ⟨l', s', hl', hs', -⟩ := f.1.1.exists_fibre_eq hm
          obtain rfl : s' = i := (List.mem_singleton.1
            (hf j ▸ hl' ▸ List.mem_append_right l' List.mem_cons_self)).trans (hi hij).symm
          exact hls _ hil hs'⟩
  have hc : ∀ j, w (Y.index j) = (hh.map j).map Z.index := fun j => by
    have h := g.2 (ι j)
    rw [← hw' (X.index (ι j))] at h
    rwa [f.2, hι j] at h
  refine ⟨(⟨(hh, w), hc⟩ : Y ⟶ Z), ⟨rfl, ?_⟩, ?_⟩
  · refine hom_ext (funext fun i => ?_) (funext fun z => ?_) hw
    · change (f.1.1.map i).bind (fun j => g.1.1.map (ι j)) = g.1.1.map i
      cases hfi : f.1.1.map i with
      | some j => rw [hi hfi]; rfl
      | none =>
        cases hgi : g.1.1.map i with
        | none => rfl
        | some z => exact absurd ((hkeep hgi).choose_spec ▸ hfi) (Option.some_ne_none _)
    · change ((g.1.1.fibre z).filterMap f.1.1.map).flatMap f.1.1.fibre = g.1.1.fibre z
      have key : ∀ l : List (Fin X.points.1), (∀ i ∈ l, ∃ j, f.1.1.map i = some j) →
          (l.filterMap f.1.1.map).flatMap f.1.1.fibre = l := fun l => by
        induction l with
        | nil => exact fun _ => rfl
        | cons i l ih =>
          intro h
          obtain ⟨j, hj⟩ := h i List.mem_cons_self
          rw [List.filterMap_cons_some hj, List.flatMap_cons,
            ih fun i' hi' => h i' (List.mem_cons_of_mem _ hi'), hf, hi hj]
          rfl
      exact key _ fun i hz => hkeep ((g.1.1.mem_fibre i z).1 hz)
  · rintro h ⟨rfl, rfl⟩
    refine hom_ext (funext fun j => ?_) (funext fun z => ?_) rfl
    · change h.1.1.map j = (f.1.1.map (ι j)).bind h.1.1.map
      rw [hι]
      rfl
    · change h.1.1.fibre z = ((h.1.1.fibre z).flatMap f.1.1.fibre).filterMap f.1.1.map
      induction h.1.1.fibre z with
      | nil => rfl
      | cons j l ih =>
        rw [List.flatMap_cons, hf, List.singleton_append, List.filterMap_cons_some (hι j), ← ih]

/-- The family with the points of `X` grouped along `α`. -/
def regroupped (X : ModuleFamily.{u}) {k : ℕ} (α : Fin X.card → Fin k) : ModuleFamily.{u} :=
  ⟨k, X.points, fun i => α (X.index i)⟩

/-- The morphism that only groups the points along `α`. -/
def regroup (X : ModuleFamily.{u}) {k : ℕ} (α : Fin X.card → Fin k) : X ⟶ regroupped X α :=
  ⟨(leftModuleOperad.Pair.Hom.id _, fun a => some (α a)), fun _ => rfl⟩

/-- Grouping points is coCartesian. -/
theorem isCoCartesianEdge_regroup (X : ModuleFamily.{u}) {k : ℕ} (α : Fin X.card → Fin k) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (regroup X α)) :=
  isCoCartesianEdge_of_fibre_singleton (regroup X α) id fun _ => rfl

/-- The family whose member is the algebra colour. -/
def algebra : ModuleFamily.{u} :=
  ⟨1, leftModuleOperad.Pair.mk 1 ∅, fun _ => 0⟩

/-- The pair of the algebra colour and the module colour, as two members. -/
def actingPair : ModuleFamily.{u} :=
  ⟨2, leftModuleOperad.Pair.mk 2 {1}, fun i => i⟩

/-- The tensor product of the algebra colour and the module colour. -/
abbrev algebraModule : ModuleFamily.{u} :=
  regroupped actingPair fun _ => (0 : Fin 1)

/-- The fold of an algebra and a module point into a module point is a morphism. -/
theorem isHom_act : leftModuleOperad.Pair.IsHom (leftModuleOperad.Pair.mk 2 {(1 : Fin 2)})
    (leftModuleOperad.Pair.mk 1 Set.univ)
    ((fun _ => some (0 : Fin 1) : Fin 2 → Option (Fin 1)),
      (fun _ => [0, 1] : Fin 1 → List (Fin 2))) := by
  refine ⟨fun _ => (by decide : ([0, 1] : List (Fin 2)).Nodup), fun (i : Fin 2) (j : Fin 1) => ?_,
    fun _ _ j _ => Set.mem_univ j,
    fun _ _ => ⟨[(0 : Fin 2)], (1 : Fin 2), rfl, rfl, fun (i : Fin 2) hi => ?_⟩⟩
  · revert i j
    decide
  · obtain rfl : i = (0 : Fin 2) := List.mem_singleton.1 hi
    exact fun h => absurd (Set.mem_singleton_iff.1 h) (by decide)

/-- The action, from the tensor product of algebra and module colour to the module colour. -/
def act : algebraModule.{u} ⟶ module :=
  ⟨(⟨_, isHom_act⟩, fun _ => some (0 : Fin 1)), fun _ => rfl⟩

/-- Keeping the first of two points, an algebra point, is a morphism. -/
theorem isHom_toAlgebra : leftModuleOperad.Pair.IsHom (leftModuleOperad.Pair.mk 2 {(1 : Fin 2)})
    (leftModuleOperad.Pair.mk 1 ∅)
    ((fun i => if i = 0 then some (0 : Fin 1) else none : Fin 2 → Option (Fin 1)),
      (fun _ => [0] : Fin 1 → List (Fin 2))) := by
  refine ⟨fun _ => List.nodup_singleton _, fun (i : Fin 2) (j : Fin 1) => ?_,
    fun (_ : Fin 2) hi (j : Fin 1) h => ?_, fun _ h => h.elim⟩
  · revert i j
    decide
  · cases (Set.mem_singleton_iff.1 hi : _ = (1 : Fin 2))
    revert j h
    decide

/-- The projection of the pair to its algebra colour. -/
def toAlgebra : actingPair.{u} ⟶ algebra :=
  ⟨(⟨_, isHom_toAlgebra⟩,
      (fun a => if a = 0 then some (0 : Fin 1) else none : Fin 2 → Option (Fin 1))),
    show ∀ _ : Fin 2, _ from Fin.forall_fin_two.2 ⟨rfl, rfl⟩⟩

/-- The projection to the algebra colour is coCartesian. -/
theorem isCoCartesianEdge_toAlgebra :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ toAlgebra.{u}) :=
  isCoCartesianEdge_of_fibre_singleton toAlgebra (fun _ : Fin 1 => (0 : Fin 2)) fun _ => rfl

/-- The points of the members that `α` keeps. -/
abbrev Kept (X : ModuleFamily.{u}) {k : ℕ} (α : Fin X.card → Option (Fin k)) : Type :=
  {i : Fin X.points.1 // (α (X.index i)).isSome}

/-- The family pushed forward along the pointed map `α` of the indices: the points of the
members that `α` keeps, each in the member to which `α` sends its own. -/
def pushforward (X : ModuleFamily.{u}) {k : ℕ} (α : Fin X.card → Option (Fin k)) :
    ModuleFamily.{u} :=
  ⟨k, leftModuleOperad.Pair.mk (Fintype.card (Kept X α))
      {t | ((Fintype.equivFin (Kept X α)).symm t).1 ∈ X.points.2},
    fun t => (α (X.index ((Fintype.equivFin (Kept X α)).symm t).1)).get
      ((Fintype.equivFin (Kept X α)).symm t).2⟩

/-- The morphism to the pushforward along `α`, which drops the other points. -/
def toPushforward (X : ModuleFamily.{u}) {k : ℕ} (α : Fin X.card → Option (Fin k)) :
    X ⟶ pushforward X α := by
  refine ⟨(⟨((fun i => if h : (α (X.index i)).isSome then
      some (Fintype.equivFin (Kept X α) ⟨i, h⟩) else none),
      fun t => [((Fintype.equivFin (Kept X α)).symm t).1]),
    fun t => List.nodup_singleton _, fun i t => ?_, fun i hi t ht => ?_,
    fun t ht => ⟨[], _, rfl, ht, fun _ h => absurd h List.not_mem_nil⟩⟩, α), fun i => ?_⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl := List.mem_singleton.1 h
      exact (dif_pos ((Fintype.equivFin (Kept X α)).symm t).2).trans
        (congrArg some (Equiv.apply_symm_apply _ t))
    · dsimp only at h
      split at h
      · next hk =>
        obtain rfl := Option.some.inj h
        exact List.mem_singleton.2 (congrArg Subtype.val
          (Equiv.symm_apply_apply (Fintype.equivFin (Kept X α)) ⟨i, hk⟩).symm)
      · exact absurd h.symm (Option.some_ne_none t)
  · dsimp only at ht
    split at ht
    · next hk =>
      obtain rfl := Option.some.inj ht
      exact (congrArg (fun m : Kept X α => m.1 ∈ X.points.2)
        (Equiv.symm_apply_apply (Fintype.equivFin (Kept X α)) ⟨i, hk⟩)).mpr hi
    · exact absurd ht.symm (Option.some_ne_none t)
  · change α (X.index i) = Option.map (pushforward X α).index (dite _ _ _)
    split
    · next hk =>
      change α (X.index i) = some (Option.get (α (X.index ((Fintype.equivFin (Kept X α)).symm
        (Fintype.equivFin (Kept X α) ⟨i, hk⟩)).1)) _)
      simp [Equiv.symm_apply_apply]
    · next hk => exact Option.not_isSome_iff_eq_none.1 hk

/-- Pushing forward along a pointed map is coCartesian. -/
theorem isCoCartesianEdge_toPushforward (X : ModuleFamily.{u}) {k : ℕ}
    (α : Fin X.card → Option (Fin k)) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ (toPushforward X α)) :=
  isCoCartesianEdge_of_fibre_singleton (toPushforward X α)
    (fun t => ((Fintype.equivFin (Kept X α)).symm t).1) fun _ => rfl

/-- The envelope of `LM` is a coCartesian fibration: every pointed map of the indices of a family
lifts, partial or not. -/
theorem isCoCartesianFibration_moduleEnvelope :
    IsCoCartesianFibration moduleEnvelope.{u} := by
  refine ⟨innerFibration_nerveMap indexFunctor.{u}, fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  have hc : c = indexFunctor.obj X :=
    congrArg (fun s : ComposableArrows FinPtd.{u} 0 => s.obj 0) hxf
  subst hc
  exact ⟨ComposableArrows.mk₁ (toPushforward X α), ComposableArrows.ext₀ rfl,
    nerveMap_app_mk₁ indexFunctor (toPushforward X α), isCoCartesianEdge_toPushforward X α⟩

/-- The family with one member and no points. -/
def unit : ModuleFamily.{u} :=
  ⟨1, leftModuleOperad.Pair.mk 0 ∅, fun i => i.elim0⟩

/-- Under a coCartesian morphism a member with a point receives a member with a point. -/
theorem exists_point_of_isCoCartesian {X Y : ModuleFamily.{u}} (f : X ⟶ Y)
    (hf : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f)) (j : Fin Y.points.1) :
    ∃ a, f.1.2 a = some (Y.index j) ∧ ∃ i, X.index i = a := by
  classical
  by_contra hcon
  push Not at hcon
  let β : Fin Y.card → Option (Fin 1) := fun b => if b = Y.index j then some (0 : Fin 1) else none
  let gh : leftModuleOperad.Pair.Hom X.points unit.{u}.points :=
    ⟨(fun _ => none, fun k => k.elim0), fun k => k.elim0, fun _ k => k.elim0,
      fun _ _ k => k.elim0, fun k => k.elim0⟩
  have hg : ∀ i, (f.1.2 (X.index i)).bind β = (gh.map i).map unit.{u}.index := fun i => by
    rcases hfi : f.1.2 (X.index i) with _ | b
    · rfl
    · exact if_neg fun hb => hcon _ (hfi.trans (congrArg some hb)) i rfl
  obtain ⟨h, ⟨hβ, -⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff indexFunctor f).1 hf
    (⟨(gh, fun a => (f.1.2 a).bind β), hg⟩ : X ⟶ unit) β rfl
  have hj := h.2 j
  rw [show h.1.2 (Y.index j) = some (0 : Fin 1) from (congrFun hβ _).trans (if_pos rfl)] at hj
  obtain ⟨k, -, -⟩ := Option.map_eq_some_iff.1 hj.symm
  exact k.elim0

/-- A member with a marked point receives such a member, under every morphism. -/
theorem exists_marked {X Y : ModuleFamily.{u}} (f : X ⟶ Y)
    {j : Fin Y.points.1} (hj : j ∈ Y.points.2) :
    ∃ a, f.1.2 a = some (Y.index j) ∧ ∃ i ∈ X.points.2, X.index i = a := by
  obtain ⟨l, s, hl, hs, -⟩ := f.1.1.exists_fibre_eq hj
  have h := (f.1.1.mem_fibre s j).1 (hl ▸ List.mem_append_right l List.mem_cons_self)
  exact ⟨X.index s, (f.2 s).trans (by rw [h]; rfl), s, hs, rfl⟩

end ModuleFamily

end ChainFactorization
