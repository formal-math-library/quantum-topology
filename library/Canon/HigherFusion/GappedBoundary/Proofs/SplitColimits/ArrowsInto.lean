import Canon.HigherFusion.Condensation.Proofs.Fibration.Levels
import Canon.HigherFusion.Condensation.Proofs.Fibration.Slice
import Canon.HigherFusion.Condensation.Proofs.Fibration.MapsOver
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.ExponentialRestriction

/-!
# The arrows into an object

For an object `q` of a multi-simplicial space `G` the arrows into `q` are the maps of the
interval of the first index into `G` with final end constant at `q`; they lie over `G` by their
initial end. Maps into them are the maps of cylinders with constant final end, so the space of
maps over a base into them is the space of cylinders with both ends fixed.

## Main definitions

* `HigherFusion.SplitColimits.arrowsInto G q`, with `arrowSource G q`.
* `HigherFusion.SplitColimits.track G q X`: the cylinder of a map into the arrows.

## Main results

* `HigherFusion.SplitColimits.isPullback_track`
* `HigherFusion.SplitColimits.isInjectiveFibration_arrowSource`
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ}

/-- The two ends of the interval of the first index. -/
abbrev rowEnds : MultiSimplicialSpace.{u} (n + 1) :=
  (rowShape (fun _ => ⦋0⦌)).obj (∂Δ[1] : SSet.Subcomplex Δ[1])

/-- The inclusion of the two ends in the interval. -/
abbrev rowEndsIncl : rowEnds.{u} (n := n) ⟶ (rowShape (fun _ => ⦋0⦌)).obj Δ[1] :=
  (rowShape (fun _ => ⦋0⦌)).map (∂Δ[1] : SSet.Subcomplex Δ[1]).ι

/-- A simplex of the boundary of the interval is constant. -/
theorem boundary_asOrderHom {d : SimplexCategoryᵒᵖ}
    (s : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d) (i j : Fin (d.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom s.1 i = SSet.stdSimplex.asOrderHom s.1 j := by
  by_contra h
  refine s.2 fun v => ?_
  change Fin 2 at v
  have h2 : ∀ a b v : Fin 2, a ≠ b → a = v ∨ b = v := by decide
  exact (h2 _ _ v h).elim (fun e => ⟨i, e⟩) (fun e => ⟨j, e⟩)

/-- The end `v` as a map into the two ends. -/
def endPoint (v : Fin 2) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[1] : SSet.Subcomplex Δ[1]) :=
  SSet.Subcomplex.lift (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v)) (by
    rintro d _ ⟨x, rfl⟩ hs
    obtain ⟨i, hi⟩ := hs 0
    obtain ⟨j, hj⟩ := hs 1
    exact absurd (hi.symm.trans (Eq.trans rfl hj)) (by decide))

/-- The end `v` of a diagram in its two ends. -/
def splitEnd (X : MultiSimplicialSpace.{u} (n + 1)) (v : Fin 2) : X ⟶ rowEnds ⊗ X :=
  lift (rowPoint X ≫ (rowShape (fun _ => ⦋0⦌)).map (endPoint v)) (𝟙 X)

/-- The ends of a diagram lie in its cylinder. -/
@[reassoc]
theorem splitEnd_incl (X : MultiSimplicialSpace.{u} (n + 1)) (v : Fin 2) :
    splitEnd X v ≫ rowEndsIncl ▷ X = cylinderEnd X v := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext x
  rfl

/-- The ends cover the two ends of a diagram. -/
theorem exists_eq_splitEnd (X : MultiSimplicialSpace.{u} (n + 1))
    {b : (MultiSimplex (n + 1))ᵒᵖ} {m : SimplexCategoryᵒᵖ} (z : ((rowEnds ⊗ X).obj b).obj m) :
    ∃ v, ((splitEnd X v).app b).app m z.2 = z := by
  refine ⟨SSet.stdSimplex.asOrderHom z.1.2.1 0, Prod.ext (Prod.ext ?_ (Subtype.ext ?_)) rfl⟩
  · exact ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _)
  · refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => ?_)))
    exact boundary_asOrderHom z.1.2 0 i

/-- Maps into mapping spaces out of the two ends are determined by the ends. -/
theorem splitEnds_hom_ext {X Z : MultiSimplicialSpace.{u} (n + 1)} {T : SSet.{u}}
    {α β : T ⟶ mapSpace (rowEnds ⊗ X) Z}
    (h : ∀ v, α ≫ mapSpace.precomp (splitEnd X v) Z = β ≫ mapSpace.precomp (splitEnd X v) Z) :
    α = β := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun t =>
    NatTrans.ext (funext fun b => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  obtain ⟨v, hv⟩ := exists_eq_splitEnd X z.1
  have := congrArg (fun φ : T ⟶ mapSpace X Z => ((φ.app l t).app b).app m (z.1.2, z.2)) (h v)
  have e : z = (((splitEnd X v).app b).app m z.1.2, z.2) := Prod.ext hv.symm rfl
  rw [e]
  exact this

/-- Composition with restriction of exponentials is restriction along the product. -/
theorem postcomp_pre_diagramExpIso {V P : MultiSimplicialSpace.{u} (n + 1)} (c : V ⟶ P)
    (X Z : MultiSimplicialSpace.{u} (n + 1)) :
    mapSpace.postcomp X ((MonoidalClosed.pre c).app Z) ≫ (mapSpace.diagramExpIso V X Z).hom =
      (mapSpace.diagramExpIso P X Z).hom ≫ mapSpace.precomp (c ▷ X) Z := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  change (mapSpace.tensorAssocIso V X _).hom ≫ uncurry (φ ≫ (MonoidalClosed.pre c).app Z) = _
  refine (congrArg (_ ≫ ·) (uncurry_pre_app
    (f := (show X ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ diagramExp P Z from φ))
    (g := c))).trans ?_
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
  ext z
  rfl

variable (G : MultiSimplicialSpace.{u} (n + 1)) (q : (G.obj (op fun _ => ⦋0⦌)) _⦋0⦌)

/-- The map constant at an object. -/
def constMap (X : MultiSimplicialSpace.{u} (n + 1)) : X ⟶ G where
  app b :=
    { app := fun m => ↾fun _ => degenerateAt G q b m
      naturality := fun m m' f => by
        ext x
        exact (degenerateAt_simplexMap G q b f).symm }
  naturality b b' f := by
    refine SSet.hom_ext fun m => ?_
    ext x
    exact (degenerateAt_map G q f m).symm

/-- Restrictions of constant maps are constant. -/
@[reassoc (attr := simp)]
theorem comp_constMap {X Y : MultiSimplicialSpace.{u} (n + 1)} (f : X ⟶ Y) :
    f ≫ constMap G q Y = constMap G q X :=
  rfl

/-- The two ends of the diagram, the second collapsed to an object. -/
def splitMap : rowEnds ⊗ G ⟶ G where
  app b :=
    { app := fun m => ↾fun z =>
        if SSet.stdSimplex.asOrderHom z.1.2.1 0 = 0 then z.2 else degenerateAt G q b m
      naturality := fun m m' f => by
        ext z
        change (if SSet.stdSimplex.asOrderHom z.1.2.1 0 = 0 then (G.obj b).map f z.2 else
            degenerateAt G q b m') =
          (G.obj b).map f (if SSet.stdSimplex.asOrderHom z.1.2.1 0 = 0 then z.2 else
            degenerateAt G q b m)
        split_ifs
        · rfl
        · exact (degenerateAt_simplexMap G q b f).symm }
  naturality b b' f := by
    refine SSet.hom_ext fun m => ?_
    ext z
    change (if SSet.stdSimplex.asOrderHom z.1.2.1 ((f.unop 0).toOrderHom 0) = 0 then
          (G.map f).app m z.2 else degenerateAt G q b' m) =
        (G.map f).app m (if SSet.stdSimplex.asOrderHom z.1.2.1 0 = 0 then z.2 else
          degenerateAt G q b m)
    rw [boundary_asOrderHom z.1.2 ((f.unop 0).toOrderHom 0) 0]
    split_ifs
    · rfl
    · exact (degenerateAt_map G q f m).symm

/-- The second end collapsed to an object, as a section of restriction to the first. -/
def splitSection : G ⟶ diagramExp rowEnds G :=
  curry (splitMap G q)

/-- The arrows into an object. -/
def arrowsInto : MultiSimplicialSpace.{u} (n + 1) :=
  pullback ((MonoidalClosed.pre rowEndsIncl.{u}).app G) (splitSection G q)

/-- The source of an arrow into an object. -/
def arrowSource : arrowsInto G q ⟶ G :=
  pullback.snd _ _

/-- The cylinder of a map into the arrows. -/
def track (X : MultiSimplicialSpace.{u} (n + 1)) :
    mapSpace X (arrowsInto G q) ⟶ mapSpace (cylinder X) G :=
  mapSpace.postcomp X (pullback.fst _ _) ≫ (mapSpace.diagramExpIso _ X G).hom

/-- Cylinders of restrictions. -/
@[reassoc]
theorem precomp_track {X X' : MultiSimplicialSpace.{u} (n + 1)} (f : X ⟶ X') :
    mapSpace.precomp f (arrowsInto G q) ≫ track G q X =
      track G q X' ≫ mapSpace.precomp (cylinderMap f) G := by
  rw [track, track]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (postcomp_precomp _ f).symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (mapSpace.diagramExpIso_precomp f _ G)).trans
        (Category.assoc _ _ _).symm)))

variable (X : MultiSimplicialSpace.{u} (n + 1))

/-- The two ends of the section collapsing the second. -/
theorem splitSection_ends (v : Fin 2) :
    mapSpace.postcomp X (splitSection G q) ≫ (mapSpace.diagramExpIso rowEnds X G).hom ≫
      mapSpace.precomp (splitEnd X v) G =
        if v = 0 then 𝟙 _ else SSet.stdSimplex.isTerminalObj₀.from _ ≫
          mapPoint (constMap G q X) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ =>
    NatTrans.ext (funext fun b => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  have e : ((((mapSpace.postcomp X (splitSection G q) ≫
      (mapSpace.diagramExpIso rowEnds X G).hom ≫
        mapSpace.precomp (splitEnd X v) G).app l φ).app b).app m) z =
      ((splitMap G q).app b).app m ((((splitEnd X v).app b).app m z.1).1, (φ.app b).app m z) := by
    have h : ∀ (A : MultiSimplicialSpace.{u} (n + 1)) (ψ : A ⟶ G),
        uncurry (ψ ≫ curry (splitMap G q)) = rowEnds ◁ ψ ≫ splitMap G q := fun A ψ => by
      rw [uncurry_natural_left, uncurry_curry]
    refine (congrArg (fun ψ : _ ⟶ G => (ψ.app b).app m _)
      (h _ (show X ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ G from φ))).trans ?_
    rfl
  refine e.trans ?_
  have key : ∀ y : (G.obj b).obj m, ((splitMap G q).app b).app m
      ((((splitEnd X v).app b).app m z.1).1, y) = if v = 0 then y else degenerateAt G q b m :=
    fun _ => rfl
  refine (key _).trans ?_
  obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
  · rw [if_pos rfl, if_pos rfl]
    rfl
  · rw [if_neg (show ¬((1 : Fin 2) = 0) by decide), if_neg (show ¬((1 : Fin 2) = 0) by decide)]
    rfl

/-- The initial end of the cylinder of a map into the arrows is its source. -/
@[reassoc]
theorem track_cylinderEnd_zero :
    track G q X ≫ mapSpace.precomp (cylinderEnd X 0) G =
      mapSpace.postcomp X (arrowSource G q) := by
  have h := congrArg (fun φ => mapSpace.postcomp X φ ≫ (mapSpace.diagramExpIso rowEnds X G).hom ≫
      mapSpace.precomp (splitEnd X 0) G)
    (pullback.condition (f := (MonoidalClosed.pre rowEndsIncl.{u}).app G) (g := splitSection G q))
  simp only [mapSpace.postcomp_comp, Category.assoc, splitSection_ends, if_pos,
    reassoc_of% postcomp_pre_diagramExpIso, ← mapSpace.precomp_comp, splitEnd_incl,
    Category.comp_id] at h
  rwa [track, Category.assoc]

/-- The final end of the cylinder of a map into the arrows is constant. -/
@[reassoc]
theorem track_cylinderEnd_one :
    track G q X ≫ mapSpace.precomp (cylinderEnd X 1) G =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ mapPoint (constMap G q X) := by
  have h := congrArg (fun φ => mapSpace.postcomp X φ ≫ (mapSpace.diagramExpIso rowEnds X G).hom ≫
      mapSpace.precomp (splitEnd X 1) G)
    (pullback.condition (f := (MonoidalClosed.pre rowEndsIncl.{u}).app G) (g := splitSection G q))
  simp only [mapSpace.postcomp_comp, Category.assoc, splitSection_ends,
    if_neg (show ¬((1 : Fin 2) = 0) by decide), reassoc_of% postcomp_pre_diagramExpIso,
    ← mapSpace.precomp_comp, splitEnd_incl] at h
  rw [track, Category.assoc]
  exact h.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))

/-- Maps into the arrows are the cylinders with constant final end. -/
theorem isPullback_track :
    IsPullback (track G q X) (SSet.stdSimplex.isTerminalObj₀.from _)
      (mapSpace.precomp (cylinderEnd X 1) G) (mapPoint (constMap G q X)) := by
  have sq := (mapSpace.isPullback_postcomp
    (IsPullback.of_hasPullback ((MonoidalClosed.pre rowEndsIncl.{u}).app G) (splitSection G q)) X)
  refine ⟨⟨track_cylinderEnd_one G q X⟩, ⟨PullbackCone.isLimitAux' _ fun s => ?_⟩⟩
  have hs : s.fst ≫ mapSpace.precomp (cylinderEnd X 1) G =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ mapPoint (constMap G q X) :=
    s.condition.trans (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  let a := s.fst ≫ (mapSpace.diagramExpIso ((rowShape fun _ => ⦋0⦌).obj Δ[1]) X G).inv
  let x := s.fst ≫ mapSpace.precomp (cylinderEnd X 0) G
  have w : a ≫ mapSpace.postcomp X ((MonoidalClosed.pre rowEndsIncl.{u}).app G) =
      x ≫ mapSpace.postcomp X (splitSection G q) := by
    rw [← cancel_mono (mapSpace.diagramExpIso rowEnds X G).hom, Category.assoc, Category.assoc,
      postcomp_pre_diagramExpIso]
    simp only [x, Category.assoc, Iso.inv_hom_id_assoc]
    refine splitEnds_hom_ext fun v => ?_
    simp only [Category.assoc, splitSection_ends, ← mapSpace.precomp_comp, splitEnd_incl]
    fin_cases v
    · exact (congrArg (s.fst ≫ ·) (Category.comp_id _)).symm
    · refine hs.trans (Eq.symm ?_)
      refine (congrArg (fun t => s.fst ≫ mapSpace.precomp (cylinderEnd X 0) G ≫ t)
        (if_neg (show ¬((1 : Fin 2) = 0) by decide))).trans ?_
      simp only [← Category.assoc]
      exact congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨sq.lift a x w, ?_, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, fun {m} h₁ _ => ?_⟩
  · change sq.lift a x w ≫ track G q X = s.fst
    rw [track]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (sq.lift_fst a x w)).trans ?_)
    simp only [a, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · replace h₁ : m ≫ track G q X = s.fst := h₁
    refine sq.hom_ext ?_ ?_
    · rw [IsPullback.lift_fst]
      simp only [a, ← h₁, track]
      refine ((Category.assoc _ _ _).trans (congrArg (m ≫ ·) ?_)).symm
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (mapSpace.diagramExpIso _ X G).hom_inv_id).trans (Category.comp_id _))
    · rw [IsPullback.lift_snd]
      simp only [x, ← h₁]
      exact ((Category.assoc _ _ _).trans (congrArg (m ≫ ·) (track_cylinderEnd_zero G q X))).symm

/-- The source of the arrows into an object is an injective fibration. -/
theorem isInjectiveFibration_arrowSource (hG : IsInjectivelyFibrant G) :
    IsInjectiveFibration (arrowSource G q) :=
  haveI := mono_rowShape_map.{u} (fun _ : Fin (n + 1) => ⦋0⦌)
    (∂Δ[1] : SSet.Subcomplex Δ[1]).ι
  IsInjectiveFibration.of_isPullback
    (IsPullback.of_hasPullback ((MonoidalClosed.pre rowEndsIncl.{u}).app G) (splitSection G q))
    (isInjectiveFibration_pre rowEndsIncl hG)

end HigherFusion.SplitColimits
