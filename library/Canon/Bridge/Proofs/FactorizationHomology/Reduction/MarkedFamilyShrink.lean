/-
Shrinks of families of unions of marked and unmarked planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CoveringClass
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShrink

/-!
# Maps of cocones on families of marked discs

A family of unions of marked and unmarked planes shrinks member by member, and the shrink covers
the marked points.  So every map of cocones on such families commutes with the actions of paths.

* `exists_shrinkFamily`: the shrink of a family, member by member.
* `FamPseudoOn.move_comp_app`, `FamPseudoOn.pathCoconeIso`: maps of cocones on these families.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve Set Topology TopologicalSpace

noncomputable section

namespace FactorizationHomology.Bridge

universe u w

/-- An embedding of marked surfaces factors through every one with a larger image. -/
theorem exists_markedFactor {X N Y : MarkedPointSurface.{u}} (g : N ⟶ Y) (f : X ⟶ Y)
    (h : range (Surface.Hom.toContinuousMap f.1) ⊆ range (Surface.Hom.toContinuousMap g.1)) :
    ∃ a : X ⟶ N, a ≫ g = f := by
  obtain ⟨a, ha⟩ := Surface.exists_comp_eq_of_range_subset _ _ h
  refine ⟨⟨a, fun x => ?_⟩, Subtype.ext ha⟩
  rw [← g.2, ← f.2]
  exact iff_of_eq (congrArg (· ∈ Y.marks) (((Surface.forget false).map_comp_apply a _ x).symm.trans
    (congrArg (fun φ => (Surface.forget false).map φ x) ha)))

theorem isInducing_markedVal (X Y : MarkedPointSurface.{u}) :
    IsInducing fun f : X ⟶ Y => f.1 :=
  IsInducing.induced _

/-- Maps that send the squares into the image of a map lift continuously after a shrink. -/
theorem exists_continuous_markedLift {D : CoveredSurface.{u}} {W M : MarkedPointSurface.{u}}
    (c : MarkedCover D.marked) (v : W ⟶ M) {T : Type u} [TopologicalSpace T]
    (φ : T → (D.marked ⟶ M)) (hφ : Continuous φ)
    (h : ∀ t, MapsTo (Surface.Hom.toContinuousMap (φ t).1)
      (c.cover.squares (1 * (Real.pi / 2))) (range (Surface.Hom.toContinuousMap v.1))) :
    ∃ l : C(T, D.marked ⟶ W), ∀ t, l t ≫ v = (c.shrinkHom one_pos).1 ≫ φ t := by
  choose l hl using fun t => exists_markedFactor v ((c.shrinkHom one_pos).1 ≫ φ t)
    (c.cover.range_shrinkHom_comp_subset one_pos (h t))
  refine ⟨⟨l, ?_⟩, hl⟩
  refine (IsInducing.subtypeVal.comp (isInducing_markedVal D.marked W)).continuous_iff.2 ?_
  refine (ContinuousMap.isInducing_postcomp (Surface.Hom.toContinuousMap v.1)
    (Surface.Hom.isOpenEmbedding v.1).isInducing).continuous_iff.2 ?_
  refine Continuous.congr (continuous_subtype_val.comp
    ((Surface.continuous_comp false D.marked.surface D.marked.surface M.surface).comp
      ((continuous_const (y := (c.shrinkHom one_pos).1.1)).prodMk
        ((isInducing_markedVal D.marked M).continuous.comp hφ)))) fun t => ?_
  exact congrArg (fun f => f.1.1) (hl t).symm

/-- The member by member morphisms of a family of marked surfaces to itself cover the marks. -/
theorem exists_markedMemberwise (X : coveringClass.{u}.Wide)
    (f : ∀ i, X.fam.2 i ⟶ X.fam.2 i) :
    ∃ F : X ⟶ X, Fam.Hom.index F.1 = some ∧
      ∀ i (hF : Fam.Hom.index F.1 i = some i), slot F.1 hF = f i := by
  obtain ⟨F, hF, hslot⟩ := exists_hom_of_slots (X := X.fam) (Y := X.fam) some
    (fun i j h => f i ≫ eqToHom (congrArg X.fam.2 (Option.some_injective _ h)))
    (fun i j h => Surface.injective_forget_false_map (f i ≫ eqToHom _).1)
    (fun i i' hne j h h' =>
      absurd ((Option.some_injective _ h).trans (Option.some_injective _ h').symm) hne)
  exact ⟨⟨F, (MarkedPointSurface.coversMarks_congr (G := 𝟙 X.fam) (hF.trans rfl)).2
      (MarkedPointSurface.coversMarks_id _)⟩, hF,
    fun i hi => (hslot i i rfl hi).trans (Category.comp_id _)⟩

/-- A family of marked discs shrinks member by member from the identity. -/
theorem exists_shrinkFamily (X : coveringClass.{u}.Wide) (c : ∀ i, MarkedCover (X.fam.2 i))
    (r : ∀ _ : Fin X.fam.1, {r : ℝ // 0 < r}) :
    ∃ φ : C(unitInterval, X ⟶ X), φ 0 = 𝟙 X ∧
      ∃ hφ : ∀ t, Fam.Hom.index (φ t).1 = some, ∀ t i,
        slot (φ t).1 (congrFun (hφ t) i) =
          ((c i).shrinkPath (X := ⟨X.fam.2 i⟩) (r i).2 t).1 := by
  choose φ hφ hφslot using fun t =>
    exists_markedMemberwise X fun i => ((c i).shrinkPath (X := ⟨X.fam.2 i⟩) (r i).2 t).1
  have hcont : Continuous φ := continuous_induced_rng.2 <|
    continuous_of_slots some hφ fun i j hi => by
      obtain rfl := Option.some_injective _ hi
      exact (continuous_induced_dom.comp
        ((c i).shrinkPath (X := ⟨X.fam.2 i⟩) (r i).2).continuous).congr
          fun t => (hφslot t i _).symm
  refine ⟨⟨φ, hcont⟩, FamClass.wide_ext (hom_ext_slots ((hφ 0).trans rfl) fun i j hF hG => ?_),
    hφ, fun t i => hφslot t i _⟩
  obtain rfl : i = j := Option.some_injective _ ((congrFun (hφ 0) i).symm.trans hF)
  refine (hφslot 0 i hF).trans ?_
  rw [Path.source]
  exact (slot_id hG).symm

namespace FamPseudoOn

variable {k : Type w} [CommRing k] (V : FamPseudoOn k coveringClass.{w + 1}
    MarkedPointSurface.IsDiskUnion) {X : coveringClass.{w + 1}.Wide}
  {D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion}

/-- A shrink of a family of marked discs acts by an equivalence. -/
theorem exists_shrink (c : ∀ i, MarkedCover (D.1.fam.2 i)) :
    ∃ s : D.1 ⟶ D.1, Fam.Hom.index s.1 = some ∧
      (∀ i (h : Fam.Hom.index s.1 i = some i), slot s.1 h =
        ((c i).shrinkHom (X := ⟨D.1.fam.2 i⟩) one_pos).1) ∧
      ((V.diskFunctor.map D D).obj ⟨s⟩).IsEquivalence := by
  obtain ⟨φ, h0, hφ, hφslot⟩ := exists_shrinkFamily D.1 c fun _ => ⟨1, one_pos⟩
  let γ : (⟨𝟙 D.1⟩ : FundamentalGroupoid (D.1 ⟶ D.1)) ⟶ ⟨φ 1⟩ := Path.Homotopic.Quotient.mk
    { toFun := φ, continuous_toFun := φ.continuous, source' := h0, target' := rfl }
  exact ⟨φ 1, hφ 1, fun i h => (hφslot 1 i).trans
      (congrArg Subtype.val ((c i).shrinkPath (X := ⟨D.1.fam.2 i⟩) one_pos).target),
    Functor.isEquivalence_of_iso
      ((V.diskFunctor.mapId D).symm ≪≫ (V.diskFunctor.map D D).mapIso (asIso γ))⟩

/-- Maps of cocones on families commute with the actions of paths. -/
theorem move_comp_app {E : Type*} [Category E] {G G' : V.diskFunctor.SliceCocone X E}
    (m : G ⟶ G') (A : G.PathAction) (A' : G'.PathAction) {f g : D.1 ⟶ X} (γ : Path f g) :
    A.move D γ ≫ m.app D g = m.app D f ≫ A'.move D γ := by
  have c : ∀ i, MarkedCover (D.1.fam.2 i) := fun i => (nonempty_markedCover (D.2 i)).some
  obtain ⟨s, hs, hsslot, _⟩ := V.exists_shrink c
  have hval : Continuous fun x : D.1 ⟶ X => x.1 := continuous_induced_dom
  let O (e : D.1 ⟶ X) : Opens (D.1 ⟶ X) :=
    ⟨{x | Fam.Hom.index x.1 = Fam.Hom.index e.1},
      ((Fam.isLocallyConstant_hom_index D.1.fam X.fam).isOpen_fiber _).preimage hval⟩
  let good (e : D.1 ⟶ X) : Set (O e) :=
    ⋂ i, ⋂ j, ⋂ h : Fam.Hom.index e.1 i = some j,
      {x : O e | MapsTo (Surface.Hom.toContinuousMap (slot x.1.1 ((congrFun x.2 i).trans h)).1)
        ((c i).cover.squares (1 * (Real.pi / 2))) (range (Surface.Hom.toContinuousMap (slot e.1 h).1))}
  have hgood : ∀ e, IsOpen (good e) := fun e => isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun h =>
      (ContinuousMap.isOpen_setOfPred_mapsTo ((c i).cover.isCompact_squares _)
        (Surface.Hom.isOpenEmbedding (slot e.1 h).1).isOpen_range).preimage
          (continuous_subtype_val.comp ((isInducing_markedVal _ _).continuous.comp
            (continuous_slot (φ := fun x : O e => x.1.1) (hval.comp continuous_subtype_val)
              fun x => (congrFun x.2 i).trans h)))
  let U (e : D.1 ⟶ X) : Opens (D.1 ⟶ X) :=
    ⟨Subtype.val '' good e, (O e).isOpen.isOpenMap_subtype_val _ (hgood e)⟩
  have hU : ∀ e, e ∈ U e := fun e => ⟨⟨e, rfl⟩,
    mem_iInter.2 fun i => mem_iInter.2 fun j => mem_iInter.2 fun h y _ => ⟨y, rfl⟩, rfl⟩
  have hidx : ∀ {e} (x : U e), Fam.Hom.index x.1.1 = Fam.Hom.index e.1 := by
    rintro e ⟨_, y, hy, rfl⟩
    exact y.2
  have hmaps : ∀ {e} (x : U e) i j (h : Fam.Hom.index e.1 i = some j),
      MapsTo (Surface.Hom.toContinuousMap (slot x.1.1 ((congrFun (hidx x) i).trans h)).1)
        ((c i).cover.squares (1 * (Real.pi / 2)))
        (range (Surface.Hom.toContinuousMap (slot e.1 h).1)) := by
    rintro e ⟨_, y, hy, rfl⟩ i j h
    exact mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hy i) j) h
  have key : ∀ e, ∃ l : C(U e, D.1 ⟶ D.1), ∀ x : U e, l x ≫ e = s ≫ x.1 := fun e => by
    have hU' : Continuous fun x : U e => x.1.1 := hval.comp continuous_subtype_val
    have hmem : ∀ i, ∃ l : C(U e, D.1.fam.2 i ⟶ D.1.fam.2 i),
        ∀ x j (h : Fam.Hom.index e.1 i = some j), l x ≫ slot e.1 h =
          ((c i).shrinkHom (X := ⟨D.1.fam.2 i⟩) one_pos).1 ≫
            slot x.1.1 ((congrFun (hidx x) i).trans h) := fun i => by
      rcases Option.eq_none_or_eq_some (Fam.Hom.index e.1 i) with hi | ⟨j, hi⟩
      · exact ⟨ContinuousMap.const _ (𝟙 _), fun x j h =>
          absurd (hi.symm.trans h) (Option.some_ne_none j).symm⟩
      · obtain ⟨l, hl⟩ := exists_continuous_markedLift (D := ⟨D.1.fam.2 i⟩) (c i) (slot e.1 hi)
          (fun x : U e => slot x.1.1 ((congrFun (hidx x) i).trans hi))
          (continuous_slot hU' _) fun x => hmaps x i j hi
        exact ⟨l, fun x j' h => by
          obtain rfl : j = j' := Option.some_injective _ (hi.symm.trans h)
          exact hl x⟩
    choose l hl using hmem
    choose L hL hLslot using fun x : U e => exists_markedMemberwise D.1 fun i => l i x
    refine ⟨⟨L, continuous_induced_rng.2 (continuous_of_slots some hL fun i j hi => ?_)⟩,
      fun x => FamClass.wide_ext ?_⟩
    · obtain rfl := Option.some_injective _ hi
      exact (l i).continuous.congr fun x => (hLslot x i _).symm
    · change (L x).1 ≫ e.1 = s.1 ≫ x.1.1
      have hl₁ : ∀ i, Fam.Hom.index ((L x).1 ≫ e.1) i = Fam.Hom.index e.1 i := fun i =>
        (Fam.Hom.index_comp _ _ i).trans (by rw [hL x]; rfl)
      have hs₁ : ∀ i, Fam.Hom.index (s.1 ≫ x.1.1) i = Fam.Hom.index x.1.1 i := fun i =>
        (Fam.Hom.index_comp _ _ i).trans (by rw [hs]; rfl)
      refine hom_ext_slots (funext fun i => (hl₁ i).trans
        ((congrFun (hidx x) i).symm.trans (hs₁ i).symm)) fun i j hF hG => ?_
      rw [slot_comp (L x).1 e.1 (congrFun (hL x) i) ((hl₁ i).symm.trans hF) hF,
        slot_comp s.1 x.1.1 (congrFun hs i) ((hs₁ i).symm.trans hG) hG, hLslot x i, hsslot i]
      exact hl i x j _
  choose l hl using key
  exact DiskFunctor.SliceCocone.move_comp_app_of_lifts m A A' D s U hU l hl γ

/-- An isomorphism of cocones on families is one of cocones with actions of paths. -/
def pathCoconeIso {E : Type*} [Category E] {G G' : V.diskFunctor.PathCocone X E}
    (e : G.cocone ≅ G'.cocone) : G ≅ G' where
  hom := ⟨e.hom, fun _ _ _ γ => V.move_comp_app e.hom G.action G'.action γ⟩
  inv := ⟨e.inv, fun _ _ _ γ => V.move_comp_app e.inv G'.action G.action γ⟩
  hom_inv_id := DiskFunctor.PathCocone.hom_ext fun D f => by
    rw [DiskFunctor.PathCocone.comp_app, ← DiskFunctor.SliceCocone.comp_app, e.hom_inv_id,
      DiskFunctor.SliceCocone.id_app, DiskFunctor.PathCocone.id_app]
  inv_hom_id := DiskFunctor.PathCocone.hom_ext fun D f => by
    rw [DiskFunctor.PathCocone.comp_app, ← DiskFunctor.SliceCocone.comp_app, e.inv_hom_id,
      DiskFunctor.SliceCocone.id_app, DiskFunctor.PathCocone.id_app]

end FamPseudoOn

end FactorizationHomology.Bridge

end
