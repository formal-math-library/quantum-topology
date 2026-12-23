/-
Cocones read on the tame planes of the surface of a gluing pattern.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Comparisons
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ExtendEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.LegComparison
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Essential
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.SmoothEquivalence
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothStraightening

/-!
# The cocone on the tame planes of the surface of a gluing pattern

A cocone on disks over the surface of a gluing pattern is read on its tame planes and extended to
all families of discs.  On the round discs it is the read cocone, so when the cocone on disks is
universal the extension exhibits factorization homology.  This form compares with joinings along
collars, under which tame planes are closed.

## Main definitions

* `FactorizationHomology.Bridge.smoothDiscCocone`: the extended cocone.
* `FactorizationHomology.Bridge.smoothComparison`: its operations at tame planes.

## Main results

* `FactorizationHomology.Bridge.isFactorizationHomology_smoothDiscCocone`.
-/

open CategoryTheory Limits MonoidalCategory
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w u uA vA uE vE v uY uZ vC uC

open DiskFunctor

namespace DiscSystem.Comparison

/-- A comparison along a map, as one over the identity with the pulled back operations. -/
def toPullback {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
    [MonoidalCategory A] {E : Type uE} [Category.{vE} E] {E' : Type v} [Category.{vC} E']
    {V : Value S A E} {V' : Value T A E'} {O : Ops V} {O' : Ops V'} {φ : Map S T} {Φ : E ⥤ E'}
    (κ : Comparison O O' φ Φ) : Comparison O (O'.pullback φ) (Map.id S) Φ where
  app r := κ.app r ≪≫ Value.idMapIso (V'.pullback φ) r
  relabel_comm τ e X := by
    refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (κ.relabel_comm τ e X)).trans
      (congrArg₂ (· ≫ ·) (Category.comp_id _).symm ?_)
    simp [Ops.pullback, Ops.relabelAt, Map.preIso, Value.cast, eqToHom_map, eqToHom_app]
    exact (Category.id_comp _).symm
  fuse_comm e X := by
    refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (κ.fuse_comm e X)).trans
      (congrArg₂ (· ≫ ·) (Category.comp_id _).symm ?_)
    simp [Ops.pullback, Ops.fuseAt, Map.preIso, Value.cast, eqToHom_map, eqToHom_app]
    exact (Category.id_comp _).symm
  unit_comm e X := by
    refine ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (κ.unit_comm e X)).trans
      (congrArg₂ (· ≫ ·) (Category.comp_id _).symm ?_)
    simp [Ops.pullback, Ops.unitAt, Map.preIso, Value.cast, eqToHom_map, eqToHom_app]
    exact (Category.id_comp _).symm

end DiscSystem.Comparison

namespace PlaneProducts

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : PlaneModel P} {M : C}
  {E : Type uE} [Category.{vE} E] {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  (Q : PlaneProducts F D A) (R : RoundModel.{vC, uC, uY} D M) {S : DiscSystem.{uZ}}
  (φ : DiscSystem.Map S R.system) (G : F.PathCocone M E)

/-- A round model on a system mapping to that of a given one. -/
@[reducible]
def _root_.FactorizationHomology.Bridge.RoundModel.reindex : RoundModel D M where
  system := S
  map r := (R.map r).comp (φ.toMap r)
  map_pre c y := (congrArg (R.map _) (φ.toMap_pre c y)).trans (R.map_pre c _)

/-- The values read along a map of systems. -/
def reindexIso (r : ℕ) :
    Q.value (R.reindex φ) G r ⋙ (Functor.whiskeringRight _ _ _).obj (𝟭 E) ≅
      FundamentalGroupoid.map (φ.toMap r) ⋙ Q.value R G r :=
  NatIso.ofComponents (fun y => NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm) <| by
    intro y y' q
    obtain ⟨p⟩ := q
    ext X
    exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem reindex_cell {s r : ℕ} (c : Canon.DiscConfiguration s r) (y : S.Y r) (x : F.obj (D.obj s))
    {z : E} (f : (G.cocone.leg (D.obj r) (R.map r (φ.toMap r y))).obj
      (((F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩).obj x) ⟶ z) :
    (G.cocone.cell (D.hom c) ((R.reindex φ).map r y) ((R.reindex φ).map s (S.pre c y))
        ((R.reindex φ).map_pre c y).symm).hom.app x ≫ f =
      eqToHom (congrArg (fun y => (G.cocone.leg (D.obj s) (R.map s y)).obj x) (φ.toMap_pre c y)) ≫
        (G.cocone.cell (D.hom c) (R.map r (φ.toMap r y)) (R.map s (R.system.pre c (φ.toMap r y)))
          (R.map_pre c _).symm).hom.app x ≫ f :=
  ((congrArg (· ≫ f) (G.cocone.eqToHom_cell (D.hom c) (R.map r (φ.toMap r y))
    (congrArg (R.map s) (φ.toMap_pre c y))
    ((R.reindex φ).map_pre c y).symm (R.map_pre c _).symm x)).symm.trans (Category.assoc _ _ _))

/-- The readings along a map of systems compare. -/
def reindexComparison : DiscSystem.Comparison (Q.ops (R.reindex φ) G) (Q.ops R G) φ (𝟭 E) where
  app := Q.reindexIso R φ G
  relabel_comm τ y X := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact reindex_cell R φ G _ y _ _
  fuse_comm y X := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact reindex_cell R φ G _ y _ _
  unit_comm y X := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact reindex_cell R φ G _ y _ _

end PlaneProducts

section Pattern

variable {k : Type w} [CommRing k] {n : ℕ} (P : Surface.GluingPattern n)
  {F : DiskFunctor.{w, w + 1} (Surface.continuous_comp.{u} false) (Surface.IsDiskUnion false)}
  {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [Canon.BalancedBraided A.carrier] {L : F.LinearStructure k}
  {Q : PlaneProducts F unionModel.{u} A.carrier}
  {D : Canon.PresentableLinearCategory.{w, w, w + 1} k} (hQ : Q.IsUniversal L) (hl : Q.Laws)
  (G : F.PathCocone (GluingPattern.markedInterval.surface.{u} P) D.carrier)
  (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f))

/-- The cocone read on tame planes, extended to all families of discs. -/
def smoothDiscCocone : Canon.DiscCocone k A.carrier D.carrier (ofPattern P).orientation :=
  (DiscSystem.discEquivalence _).functor.obj (DiscSystem.Cocone.extend
    (DiscSystem.smoothPatternMap.{u} P)
    (PlaneProducts.cocone (smoothUnionModel (GluingPattern.markedInterval.surface.{u} P))
      hQ hl G hG))

/-- The operations at tame planes are those of the cocone. -/
def smoothComparison :
    DiscSystem.Comparison
      (Q.ops (smoothUnionModel (GluingPattern.markedInterval.surface.{u} P)) G)
      (⟨(smoothDiscCocone P hQ hl G hG).relabel, (smoothDiscCocone P hQ hl G hG).fuse,
        (smoothDiscCocone P hQ hl G hG).unit⟩ : DiscSystem.Ops
          (S := DiscSystem.disc (ofPattern P).orientation) (smoothDiscCocone P hQ hl G hG).value)
      (DiscSystem.smoothPatternMap.{u} P) (𝟭 _) :=
  (Q.ops (smoothUnionModel (GluingPattern.markedInterval.surface.{u} P)) G).extendComparison
    (DiscSystem.smoothPatternMap.{u} P)

/-- The operations at round discs are those of the cocone. -/
def roundComparison :
    DiscSystem.Comparison (Q.ops (patternModel.{u} P) G)
      ((Q.ops (smoothUnionModel (GluingPattern.markedInterval.surface.{u} P)) G).extend
        (DiscSystem.smoothPatternMap.{u} P))
      (DiscSystem.roundMap (ofPattern P).orientation (planeDevelop P)) (𝟭 _ ⋙ 𝟭 _) :=
  roundTame_comp_smoothPatternMap P ▸
    (Q.reindexComparison (smoothUnionModel (GluingPattern.markedInterval.surface.{u} P))
      (roundTame P) G).comp
      ((Q.ops (smoothUnionModel (GluingPattern.markedInterval.surface.{u} P)) G).extendComparison
        (DiscSystem.smoothPatternMap.{u} P))

/-- On the round discs the cocone is the read one. -/
def smoothRoundIso :
    PlaneProducts.cocone (patternModel.{u} P) hQ hl G hG ≅
      DiscSystem.Cocone.comap (DiscSystem.roundMap (ofPattern P).orientation (planeDevelop P))
        ((DiscSystem.discEquivalence _).inverse.obj (smoothDiscCocone P hQ hl G hG)) :=
  DiscSystem.Cocone.toIso (DiscSystem.Cocone.homOfComparison
    (σ := PlaneProducts.cocone (patternModel.{u} P) hQ hl G hG)
    (σ' := DiscSystem.Cocone.comap (DiscSystem.roundMap (ofPattern P).orientation (planeDevelop P))
      ((DiscSystem.discEquivalence _).inverse.obj (smoothDiscCocone P hQ hl G hG)))
    (roundComparison P G).toPullback)

/-- A universal cocone on disks gives factorization homology through tame planes. -/
theorem isFactorizationHomology_smoothDiscCocone (hU : L.IsUniversal G) :
    (smoothDiscCocone P hQ hl G hU.isLinearLeg).IsFactorizationHomology :=
  PlaneProducts.isFactorizationHomology_of_isUniversal (hG₀ := hU.isLinearLeg)
    (smoothRoundIso P hQ hl G hU.isLinearLeg).symm hU (straightening_pattern P)
    (diskShrinkSystem F _) unionModel_covers (exists_iso_cocone_pattern P hQ hl)

end Pattern

end FactorizationHomology.Bridge

end
