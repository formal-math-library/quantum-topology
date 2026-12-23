import Canon.LanglandsStatement.DetRatio
import Canon.LanglandsStatement.CrossChain.Sanity
import Canon.LanglandsStatement.DetLine.Sanity
import Canon.LanglandsStatement.SatakeFunctor.RootSet.Sanity
import Canon.Lemmas.LanglandsTheory.ColourChains.GlobalMorphisms
import Canon.Lemmas.LanglandsTheory.DetRatio.DetCohomologyLine
import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.LanglandsSpectral.HK.CrossRestriction
import Canon.Lemmas.LanglandsStatement.CrossChain.TrivialGlobalMap
import Canon.Lemmas.LanglandsStatement.CrossCuts
import Canon.Lemmas.LanglandsStatement.CurveSteps
import Canon.Lemmas.LanglandsStatement.DetLine.Existence
import Canon.Lemmas.LanglandsStatement.DetRatioTrivialGroup
import Canon.Lemmas.LanglandsStatement.SurfaceBundles.Families
import Canon.Lemmas.LanglandsStatement.SurfaceBundles.SignLine
import Canon.Lemmas.FurtherNotions.CrossChains.RatioNormalised
import Canon.Lemmas.FurtherNotions.CrossChains.RatioUnique
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RatioUnits

/-!
# Tests for ratios of the determinant line along runs of modifications

* For reductive groups on curves the determinant line has a family that identifies its ratios, and
  two such families differ by units.
* On a surface, in place of a curve, a line that is not the determinant line has a family too.
* Where a run leads from a trivial bundle to `P`, such a family identifies
  `det Γ(X, g_P) ⊗ det Γ(X, g_{P⁰})⁻¹` with the relative determinant of the run.
* For a group with no Lie algebra the values of the trivial line at one are such a family, and only
  trivial lines have one.
* Over the rational point, in place of a curve, no family has the values zero, as they do not span,
  or twice the values at one, as two steps in succession would give four times; two to the power of
  the number of steps of a run, on the discs or on the curve, is no factor, as two steps fuse to
  one.
* The cuts before and after one Hecke step differ by the colour of the step.  If several colours act
  in their order on a bundle on a curve, the cuts before and after the step of one of them have the
  colours before it, and those up to it.
* Cuts follow restrictions of nodes and maps of chains, they determine the steps made at a node, and
  the bundle on a disc is restricted from the curve at its cut.
* Where the trivial line has a family, the maps of its ratios at a run are the multiples of that of
  the family.
* Isomorphisms of lines carry such families to such families.
-/

noncomputable section

namespace LanglandsStatement.DetRatioSanity

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands InfinityCat
  HopfAlgebra CrossChainSanity DetRatioTrivialGroup FurtherNotions.CrossChains
open HeckePointCrossing (orderedAction orderedCrossing partOf runOf mem_lift_partOf
  inputs_cut_before inputs_cut_after)
open LanglandsTheory.ColourChains (constantChain)
open LanglandsSpectral.CrossChain (toRestrict)
open scoped TensorProduct

/-- For the trivial group the values at one are a family. -/
theorem exists_isDetRatio {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] :
    ∃ χ : RatioFamily.{u, w} (StackLine.trivial (bunStack X (hopfGroup k k))), IsDetRatio χ :=
  ⟨family, isDetRatio_family⟩

/-- Law: for a group with no Lie algebra, as a finite one in characteristic zero, the bundles `g_P`
are zero, so a line with such a family is trivial. -/
theorem nonempty_iso_trivial {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L} (hχ : IsDetRatio χ) :
    Nonempty (StackLine.Iso L (StackLine.trivial _)) :=
  DetLineTests.nonempty_iso_of_isDetLine hχ.isDetLine isDetLine_trivial_of_subsingleton

/-- Law: whether a family is one of the determinant line depends on its line alone. -/
theorem isDetRatio_iff {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} (χ χ' : RatioFamily.{u, w} L) :
    IsDetRatio χ ↔ IsDetRatio χ' :=
  ⟨fun h => ⟨h.isDetLine⟩, fun h => ⟨h.isDetLine⟩⟩

/-- Over a surface, in place of a curve, and for the group of signs, some line that is not the
determinant line has a family. -/
theorem exists_not_isDetRatio :
    ∃ (L : StackLine (bunStack SurfaceBundles.surface (hopfGroup ℚ SurfaceBundles.signs)))
      (χ : RatioFamily.{0, w} L), ¬ IsDetRatio χ := by
  obtain ⟨L, hL⟩ := SurfaceBundles.exists_line
  have : ExtendsOverGraphs SurfaceBundles.surface :=
    ⟨fun x => (SurfaceBundles.isNormalMap_surface x).quasiCompact,
      fun x => (SurfaceBundles.isNormalMap_surface x).isIso⟩
  exact ⟨L, SurfaceBundles.extendedFamily L, fun h => hL (nonempty_iso_trivial h)⟩

/-! ## Two steps and one at the rational point -/

/-- The trivial group over the rationals is the point. -/
instance isIso_rationalGroup : IsIso (hopfGroup ℚ ℚ).hom := by
  change IsIso (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)))
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  infer_instance

/-- Two Hecke colours. -/
def twoColours : HeckeActionOperad.{w} where
  points := RootSetSanity.singles 1
  scalars := MarkedFin.of 0
  size := 0

/-- Their convolution at one point. -/
def merge : twoColours.{w} ⟶ colourObj (.whole 0 true) where
  points := RootSetSanity.steps 1
  scalars := fun i => Fin.elim0 i
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label i := i
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- Two colours act, in their order. -/
abbrev twoAction : ModuleOperation.{w} :=
  ⟨twoColours, moduleObj 1, merge ≫ acts 0 true⟩

/-- The convolution, with the colour as output. -/
abbrev mergeOperation : ColourOperation.{w} :=
  ⟨twoColours, colourObj (.whole 0 true), merge, (0 : Fin 1)⟩

/-- The convolution is a part of the action. -/
def mergePart : CrossMap twoAction.{w} mergeOperation where
  pre := 𝟙 _
  post := acts 0 true
  fac := by simp
  map_root := rfl

/-- The convolution, seen through one of its own parts. -/
def fuse : mergeOperation.{w} ⟶ colourOperation 0 true where
  pre := merge
  post := 𝟙 _
  fac := by simp
  map_root := congrFun (HeckeActionOperad.toFinPtd.map_id _) _

/-- The only tuple at the rational point. -/
abbrev points (ρ : FactorisationOperation.{w}) :
    FactorisationOperation.Label ρ → (testScheme rationalTest ⟶ point) :=
  theTuple _

/-- Trivial bundles on the discs of a part with one colour of one cluster as output. -/
abbrev discs (τ : ColourOperation.{w})
    (hτ : ∀ i j,
      (FactorisationOperation.colour (ColourOperation.toFactorisation.obj τ)).cluster i j) :
    ColourChain.{0, w} point (hopfGroup ℚ ℚ) :=
  trivialColourAt τ (points _) fun i j hn => absurd (hτ i j) hn

/-- Trivial bundles on the curve. -/
abbrev curve (ρ : ModuleOperation.{w}) : GlobalChain.{0, w} point (hopfGroup ℚ ℚ) :=
  trivialGlobal ρ (theTuple _)

/-- At the rational point the trivial bundles restrict to every part. -/
theorem nonempty_cross {ρ : ModuleOperation.{w}} {τ : ColourOperation.{w}} (f : CrossMap ρ τ)
    (hτ : ∀ i j,
      (FactorisationOperation.colour (ColourOperation.toFactorisation.obj τ)).cluster i j) :
    Nonempty (CrossChain (curve ρ) (discs τ hτ)) := by
  have hb : ∀ m : ChainNode (ColourOperation.toFactorisation.obj τ), Nonempty
      (testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc (points _))) ⟶
        (f.lift m).domain (theTuple ρ.tgt.size)) := fun m =>
    nonempty_base (m.disc (points _)) rfl _ fun ⟨p, hp⟩ => by
      obtain ⟨_, ⟨i, hi, rfl⟩, -⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
      exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩⟩
  let b := fun m => (hb m).some
  exact ⟨trivialCross f (theTuple _) (points _) (fun i j hn => absurd (hτ i j) hn) (fun _ => rfl) b
    (fun m => ⟨discToTest _ ≫ inv (pullback.snd (𝟙 _) _), fun _ => hom_point_unique _ _,
      hom_point_unique _ _⟩)
    fun _ _ => hom_complement_unique _ _⟩

/-- One colour on discs. -/
abbrev oneDisc : ColourChain.{0, w} point (hopfGroup ℚ ℚ) :=
  discs (colourOperation 0 true) fun _ _ => trivial

/-- Two colours on discs. -/
abbrev twoDiscs : ColourChain.{0, w} point (hopfGroup ℚ ℚ) :=
  discs mergeOperation fun _ _ => trivial

/-- Fusing two steps on discs. -/
def fuseDiscs : twoDiscs.{w} ⟶ oneDisc where
  operation := fuse
  chain := ChainPoint.Sanity.trivialHom (ColourOperation.toFactorisation.map fuse) (points _)
    (fun _ _ hn => absurd trivial hn) (fun _ _ hn => absurd trivial hn)
  operation_eq := (Category.id_comp _).trans (Category.comp_id _)

/-- The single step. -/
def single : RootSet oneDisc.{w}.chain.operation where
  carrier := Set.univ
  subset_heckeInputs _ _ := ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  nonempty := ⟨(0 : Fin 1), trivial⟩
  mem_of_between _ _ _ _ := trivial

/-- The earlier of the two steps. -/
def earlier : RootSet twoDiscs.{w}.chain.operation :=
  RootSetSanity.step 1 0

/-- The later of the two steps. -/
def later : RootSet twoDiscs.{w}.chain.operation :=
  RootSetSanity.step 1 1

/-- Both steps. -/
def bothSteps : RootSet twoDiscs.{w}.chain.operation :=
  RootSetSanity.both

/-- The two steps together lie over the single one. -/
theorem isComap_both :
    RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain fuseDiscs.{w}))
      bothSteps single := by
  refine (Set.eq_univ_of_forall fun a => ?_).symm
  exact ⟨rfl, (0 : Fin 1), trivial, congrArg some (Subsingleton.elim (α := Fin 1) _ _),
    congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩

section Values

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)}

/-- The identity of the trivial line. -/
abbrev idRatio (f : CrossChain A B) (n n' : ChainNode B.chain.operation) (hn : n.punctured = ∅)
    (hn' : n'.punctured = ∅) : f.LineRatio line n n' hn hn' :=
  (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra)

/-- A scalar family sends the identity to the multiple by its scalar. -/
theorem scaledMap_id (f : CrossChain A B) (D : RootSet B.chain.operation) (c : k) :
    scaledMap f D c (idRatio f D.before D.after rfl rfl) =
      runMultiple B.chain D (algebraMap k B.chain.algebra c) :=
  congrArg (runMultiple B.chain D) ((congrArg _ (map_one f.map.hom)).trans (mul_one _))

/-- The scalar zero gives zero. -/
theorem scaledMap_zero (f : CrossChain A B) (D : RootSet B.chain.operation)
    (a : f.LineRatio line D.before D.after rfl rfl) : scaledMap f D 0 a = 0 := by
  have e : coefficient f (0 : k) a = 0 :=
    show algebraMap k B.chain.algebra 0 * f.map.hom (value f a) = 0 by rw [map_zero, zero_mul]
  exact (congrArg (runMultiple B.chain D) e).trans (map_zero _)

end Values

/-- Under one Hecke step the colour is made at the cut after it and not at the cut before it. -/
theorem cut_crossing (G : Over (Spec (CommRingCat.of ℚ))) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    (0 : Fin 1) ∈
        ((HeckePointCrossing.crossing.{w} G).cut HeckePointCrossing.run.after rfl).1.inputs ∧
      (0 : Fin 1) ∉
        ((HeckePointCrossing.crossing.{w} G).cut HeckePointCrossing.run.before rfl).1.inputs := by
  refine ⟨Or.inl ⟨rfl, (0 : Fin 1), Or.inr trivial, rfl, rfl⟩, ?_⟩
  rintro (⟨-, a, ⟨ha, -⟩, -⟩ | ⟨hn, -⟩)
  · exact ha trivial
  · exact hn ⟨rfl, (0 : Fin 1), rfl, rfl⟩

/-- So the cuts before and after the step differ. -/
theorem cut_crossing_ne (G : Over (Spec (CommRingCat.of ℚ))) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] :
    (HeckePointCrossing.crossing.{w} G).cut HeckePointCrossing.run.before rfl ≠
      (HeckePointCrossing.crossing.{w} G).cut HeckePointCrossing.run.after rfl := fun e => by
  have h := cut_crossing.{w} G
  rw [← e] at h
  exact h.2 h.1

/-- The trivial bundle at the rational point. -/
def trivialBundle : (bunStack point (hopfGroup ℚ ℚ)).obj :=
  ⟨rationalTest, SchemeTorsor.trivial _ _⟩

/-- On the trivial line a map corresponds to itself along identities, and the identity does not
correspond to its negative. -/
theorem carries_identity :
    (StackLine.trivial (bunStack point (hopfGroup ℚ ℚ))).Carries (𝟙 trivialBundle)
        (𝟙 trivialBundle) (fun x => x) (fun x => x) ∧
      ¬ (StackLine.trivial (bunStack point (hopfGroup ℚ ℚ))).Carries (𝟙 trivialBundle)
        (𝟙 trivialBundle) (fun x => x) (fun x => -x) := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have e : -(1 : ℚ) = 1 := h (show rationalTest from (1 : ℚ))
  norm_num at e

/-- Over the rational point no family is zero: it would span nothing. -/
theorem not_hasScalars_zero (χ : RatioFamily.{0, w} (line (X := point) (H := ℚ))) :
    ¬ HasScalars χ fun _ _ => 0 := fun h => by
  obtain ⟨f⟩ := nonempty_cross.{w} (colourPart 0 true) fun _ _ => trivial
  have hs : Submodule.span oneDisc.{w}.chain.algebra (Set.range (scaledMap f single 0)) = ⊤ :=
    h f single ▸ χ.span_range f single
  have hz : Submodule.span oneDisc.{w}.chain.algebra (Set.range (scaledMap f single 0)) = ⊥ :=
    Submodule.span_eq_bot.2 (Set.forall_mem_range.2 fun a => scaledMap_zero f single a)
  have h1 : runMultiple oneDisc.{w}.chain single 1 ∈ (⊥ : Submodule _ _) :=
    (hz.symm.trans hs).ge trivial
  have h2 : (1 : oneDisc.{w}.chain.algebra) = 0 :=
    (map_eq_zero_iff _ (runMultiple _ _).injective).1 ((Submodule.mem_bot _).1 h1)
  exact one_ne_zero (show (1 : ℚ) = 0 from h2)

/-- Over the rational point no family is twice the values: it would not compose. -/
theorem not_hasScalars_twice (χ : RatioFamily.{0, w} (line (X := point) (H := ℚ))) :
    ¬ HasScalars χ fun _ _ => 2 := fun h => by
  obtain ⟨f⟩ := nonempty_cross.{w} mergePart fun _ _ => trivial
  have hs : RootSet.IsSplit earlier.{w} later bothSteps := RootSetSanity.split_iff.1
  have e := χ.split f hs (idRatio f _ _ rfl rfl) (idRatio f _ _ rfl rfl)
    (idRatio f _ _ rfl rfl) (idRatio f _ _ rfl rfl) (fun _ => rfl) (fun _ => rfl)
  rw [h f earlier, h f later, h f bothSteps] at e
  have e₂ : twoDiscs.{w}.chain.IsRunComposite hs
      (runMultiple twoDiscs.{w}.chain earlier (algebraMap ℚ twoDiscs.{w}.chain.algebra 2))
      (runMultiple twoDiscs.{w}.chain later (algebraMap ℚ twoDiscs.{w}.chain.algebra 2))
      (runMultiple twoDiscs.{w}.chain bothSteps (algebraMap ℚ twoDiscs.{w}.chain.algebra 2)) := by
    rw [← scaledMap_id f earlier, ← scaledMap_id f later, ← scaledMap_id f bothSteps]
    exact e
  have e' : (2 : ℚ) = 2 * 2 := (isRunComposite_runMultiple_iff hs).1 e₂
  norm_num at e'

/-- Over the rational point no family has two to the number of steps as factor: it would not commute
with fusing steps. -/
theorem not_hasScalars_steps (χ : RatioFamily.{0, w} (line (X := point) (H := ℚ))) :
    ¬ HasScalars χ fun _ D => 2 ^ D.carrier.ncard := fun h => by
  obtain ⟨f⟩ := nonempty_cross.{w} mergePart fun _ _ => trivial
  have e := χ.postcomp f fuseDiscs isComap_both (idRatio f _ _ rfl rfl)
    (idRatio (f.postcomp fuseDiscs) _ _ rfl rfl) fun _ => rfl
  rw [h f bothSteps, h (f.postcomp fuseDiscs) single] at e
  have e₂ : ChainPoint.IsRunPushed (ColourChain.Hom.chain fuseDiscs.{w}) isComap_both
      (runMultiple twoDiscs.{w}.chain bothSteps
        (algebraMap ℚ twoDiscs.{w}.chain.algebra (2 ^ (Set.univ : Set (Fin 2)).ncard)))
      (runMultiple oneDisc.{w}.chain single
        (algebraMap ℚ oneDisc.{w}.chain.algebra (2 ^ (Set.univ : Set (Fin 1)).ncard))) := by
    rw [← scaledMap_id f bothSteps, ← scaledMap_id (f.postcomp fuseDiscs) single]
    exact (e _).2 rfl
  have e' : (2 : ℚ) ^ (Set.univ : Set (Fin 1)).ncard = 2 ^ (Set.univ : Set (Fin 2)).ncard :=
    (isRunPushed_runMultiple_iff _ isComap_both).1 e₂
  norm_num [Set.ncard_univ] at e'

/-- The convolution of two colours that act. -/
def fuseAction : twoAction.{w} ⟶ actionOperation 0 true where
  pre := merge
  post := 𝟙 _
  fac := by simp
  map_root := rfl

/-- Fusing two steps on the curve. -/
def fuseCurve : curve twoAction.{w} ⟶ curve (actionOperation 0 true) :=
  trivialGlobalMap fuseAction (theTuple _) (theTuple _) fun _ => Over.mkIdTerminal.hom_ext _ _

/-- One step on the curve lies over the single step on discs, and two before fusing. -/
theorem ncard_curveSteps (f : CrossChain (curve (actionOperation.{w} 0 true)) oneDisc) :
    (f.curveSteps single).ncard = 1 ∧ ((f.precomp fuseCurve).curveSteps single).ncard = 2 := by
  have hs : oneDisc.{w}.runInputs single = Set.univ := RootSet.after_sdiff_before single
  obtain ⟨a, ha⟩ := f.operation.inputsBelow_nonempty rfl
  obtain rfl : a = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨-, x, hx, hxb⟩ := ha
  have h₁ : f.curveSteps single = (Set.univ : Set (Fin 1)) :=
    Set.eq_univ_of_forall fun (b : Fin 1) => by
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact ⟨rfl, x, hs ▸ trivial, hx, hxb⟩
  have h₂ : (f.precomp fuseCurve).curveSteps single = (Set.univ : Set (Fin 2)) :=
    Set.eq_univ_of_forall fun _ =>
      ⟨rfl, x, hs ▸ trivial, Option.bind_eq_some_iff.2 ⟨(0 : Fin 1), rfl, hx⟩, hxb⟩
  exact ⟨(congrArg Set.ncard h₁).trans ((Set.ncard_univ (Fin 1)).trans (Nat.card_fin 1)),
    (congrArg Set.ncard h₂).trans ((Set.ncard_univ (Fin 2)).trans (Nat.card_fin 2))⟩

/-- Over the rational point no family has two to the number of steps on the curve as factor: two
steps on the curve fuse to one. -/
theorem not_hasScalars_curveSteps (χ : RatioFamily.{0, w} (line (X := point) (H := ℚ))) :
    ¬ HasScalars χ fun f D => 2 ^ (f.curveSteps D).ncard := fun h => by
  obtain ⟨f⟩ := nonempty_cross.{w} (colourPart 0 true) fun _ _ => trivial
  have e := χ.precomp f fuseCurve single (idRatio (f.precomp fuseCurve) _ _ rfl rfl)
    (idRatio f _ _ rfl rfl) fun _ => rfl
  rw [h (f.precomp fuseCurve) single, h f single] at e
  have e₂ : runMultiple oneDisc.{w}.chain single (algebraMap ℚ oneDisc.{w}.chain.algebra
      (2 ^ ((f.precomp fuseCurve).curveSteps single).ncard)) =
        runMultiple oneDisc.{w}.chain single (algebraMap ℚ oneDisc.{w}.chain.algebra
          (2 ^ (f.curveSteps single).ncard)) := by
    rw [← scaledMap_id (f.precomp fuseCurve) single, ← scaledMap_id f single]
    exact e
  obtain ⟨h₁, h₂⟩ := ncard_curveSteps f
  rw [h₁, h₂] at e₂
  have e₃ : (2 : ℚ) ^ 2 = 2 ^ 1 := (runMultiple _ single).injective e₂
  norm_num at e₃

/-! ## Cuts of chains on curves -/

section Cut

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A A' : GlobalChain.{u, w} X G}
  {B B' : ColourChain.{u, w} X G} (f : CrossChain A B) {n n' : ChainNode B.chain.operation}

/-- Law: the bundle on the disc at a node is the inverse image, along the inclusion of the disc, of
the bundle on the curve at its cut. -/
theorem exists_restriction_cut (hn : n.punctured = ∅) :
    ∃ j : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc B.chain.points)) ⟶
        (f.cut n hn).1.domain A.points,
      IsDiscToCurve (n.disc B.chain.points) f.map (j ≫ graphsComplementι _) ∧
        Nonempty (SchemeTorsor.MapOver j (B.chain.torsor n) (A.torsor (f.cut n hn).1)) :=
  ⟨(f.restriction n).base, (f.restriction n).isDiscToCurve, ⟨(f.restriction n).torsor⟩⟩

/-- Law: where nodes on discs restrict, their cuts do. -/
theorem cut_mono (h : n ≤ n') (hs : n'.support.Nonempty) (hn : n.punctured = ∅)
    (hn' : n'.punctured = ∅) : (f.cut n hn).1 ≤ (f.cut n' hn').1 :=
  f.cut_mono h hs hn hn'

/-- Law: two nodes have the same cut exactly if the same steps are made at them. -/
theorem cut_eq_cut_iff (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) :
    f.cut n hn = f.cut n' hn' ↔ n.inputs = n'.inputs :=
  f.cut_eq_cut_iff hn hn'

/-- Law: after a map of chains on the curve the cut is the lifted one. -/
theorem precomp_cut (g : A' ⟶ A) (hn : n.punctured = ∅) :
    (f.precomp g).cut n hn = (f.cut n hn).lift (GlobalChain.Hom.operation g) :=
  f.precomp_cut g n hn

/-- Law: before a map of chains on discs the cut is that of the lifted node. -/
theorem postcomp_cut (h : B ⟶ B') {m : ChainNode B'.chain.operation} (hm : m.punctured = ∅)
    (hm' : (m.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h))).punctured = ∅) :
    (f.postcomp h).cut m hm =
      f.cut (m.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h))) hm' :=
  f.postcomp_cut h m hm hm'

/-- Law: the steps on the curve before those of the colour are made at every cut, and those after
them at none. -/
theorem mem_cut_of_before (hn : n.punctured = ∅) {a c : Fin A.operation.src.points.index.card}
    (ha : a ∉ f.operation.inputsBelow) (hc : c ∈ f.operation.inputsBelow) :
    (A.operation.hom.before a c → a ∈ (f.cut n hn).1.inputs) ∧
      (A.operation.hom.before c a → a ∉ (f.cut n hn).1.inputs) := by
  refine ⟨fun h => Or.inr ⟨ha, c, hc, h⟩, fun h => ?_⟩
  rintro (h' | ⟨-, c', hc', h'⟩)
  · exact ha (f.operation.inputsOver_subset _ h')
  · exact ha (f.operation.mem_inputsBelow_of_between hc hc' h h')

end Cut

/-- Example: several colours act in their order on a bundle on a curve, and one of them is seen on
discs.  The cut before its step has the colours before it, and the cut after the step this colour
too. -/
theorem cut_colour {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {R : CommAlgCat.{u} k} {n : ℕ} (x : Fin n → (testScheme R ⟶ X))
    (P : SchemeTorsor G (X ⊗ testScheme R)) (r : Fin n) :
    (((toRestrict (constantChain (orderedAction.{w} n) x P) (partOf r) (𝟙 R)).cut
        (runOf r).before rfl).1.inputs : Set (Fin n)) = Set.Iio r ∧
      (((toRestrict (constantChain (orderedAction.{w} n) x P) (partOf r) (𝟙 R)).cut
        (runOf r).after rfl).1.inputs : Set (Fin n)) = Set.Iic r :=
  ⟨Set.ext fun _ => mem_lift_partOf.trans (or_iff_left fun h => h.2.1 ⟨rfl, rfl⟩),
    Set.ext fun _ => mem_lift_partOf.trans
      ((or_congr_right (and_iff_left (Or.inr ⟨rfl, rfl⟩))).trans le_iff_lt_or_eq.symm)⟩

/-- Example: the same at the rational point. -/
theorem cut_colour_point (G : Over (Spec (CommRingCat.of ℚ))) [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] {n : ℕ} (r : Fin n) :
    (((orderedCrossing.{w} r G).cut (runOf r).before rfl).1.inputs : Set (Fin n)) = Set.Iio r ∧
      (((orderedCrossing.{w} r G).cut (runOf r).after rfl).1.inputs : Set (Fin n)) = Set.Iic r :=
  ⟨inputs_cut_before G r, inputs_cut_after G r⟩

/-! ## Reductive groups on curves -/

/-- The torsor `P` has a section. -/
def HasSection {S : Scheme.{u}} {G Y : Over S} [GrpObj G] (P : SchemeTorsor G Y) : Prop :=
  ∃ σ, σ ≫ P.proj = 𝟙 Y

/-- The modules `M` and `N` are the same over the ring `R`, which acts through `σ` and `τ`. -/
def AreSame {R S T : Type*} (M N : Type*) [CommRing R] [CommRing S] [CommRing T] [AddCommGroup M]
    [Module S M] [AddCommGroup N] [Module T N] (σ : R →+* S) (τ : R →+* T) : Prop :=
  ∃ e : M ≃+ N, ∀ r m, e (σ r • m) = τ r • e m

section Curve

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L L' : StackLine (bunStack X (hopfGroup k H))} {χ χ' : RatioFamily.{u, w} L}
  {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A B) (D : RootSet B.chain.operation)

/-- Law: a line with such a family is `P ↦ det Γ(X, g_P)`, up to a constant line. -/
theorem nonempty_iso_detCohomologyLine (hχ : IsDetRatio χ) : Nonempty (StackLine.Iso L
    (LanglandsTheory.DetRatioTransfer.detCohomologyLine H X)) :=
  LanglandsTheory.DetRatioTransfer.nonempty_iso_detCohomologyLine hχ.isDetLine

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  (hf : Function.Bijective f.map.hom.toRingHom)

include hH

variable (X) in
/-- Example: the determinant line on the stack of bundles has a family that identifies its ratios
with relative determinants. -/
theorem exists_isDetRatio_detLine :
    ∃ (L : StackLine (bunStack X (hopfGroup k H))) (χ : RatioFamily.{u, w} L),
      IsDetLine L ∧ IsDetRatio χ :=
  have ⟨_, hL⟩ := exists_isDetLine H X
  have ⟨χ, hχ⟩ := LanglandsTheory.exists_isDetRatio hH hL
  ⟨_, χ, hL, hχ⟩

/-- Law: two families that identify the ratios of a line differ by a unit at each run. -/
theorem ratioFamily_unique (hχ : IsDetRatio χ) (hχ' : IsDetRatio χ') :
    ∃ c : B.chain.algebraˣ, ∀ a, χ' f D a = c • χ f D a :=
  exists_eq_smul_ratio hH hχ hχ' f D

/-- Law: where two families agree at a run, they agree at every run to which maps of chains lead,
also those that change the algebra. -/
theorem ratio_eq_of_square (hχ : IsDetRatio χ) (hχ' : IsDetRatio χ')
    {A' : GlobalChain.{u, w} X (hopfGroup k H)} {B' : ColourChain.{u, w} X (hopfGroup k H)}
    {f' : CrossChain A' B'} {a : A ⟶ A'} {h : B ⟶ B'} (e : f.postcomp h = f'.precomp a)
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (hu : χ f D = χ' f D) : χ f' D' = χ' f' D' := by
  have h₁ (z : f.LineRatio L D.before D.after rfl rfl) :
      χ' f D z = (1 : (B.chain.algebra)ˣ) • χ f D z := by rw [one_smul, hu]
  refine LinearMap.ext fun z => ?_
  rw [SatakeTheory.CoarseFunctor.ratio_eq_smul_of_square hH hχ hχ' e hD h₁ z, Units.val_one, map_one,
    one_smul]

include hf

/-- Law: through the relative determinants, two lines with such families have the same ratios. -/
theorem exists_ratio_equiv {χ' : RatioFamily.{u, w} L'} (hχ : IsDetRatio χ) (hχ' : IsDetRatio χ') :
    ∃ e : f.LineRatio L D.before D.after rfl rfl ≃ₗ[A.algebra]
        f.LineRatio L' D.before D.after rfl rfl, ∀ a, χ' f D (e a) = χ f D a :=
  FurtherNotions.CrossChains.exists_ratio_equiv f D hH hf hχ hχ'

/-- Law, the determinant of the source: where a run leads from a trivial bundle to a bundle `P`, its
relative determinant is `det Γ(X, g_P) ⊗ det Γ(X, g_{P⁰})⁻¹`, for the trivial bundle `P⁰`. -/
theorem exists_runDet_equiv_adjointRatio (hχ : IsDetRatio χ)
    {σ : X ⊗ testScheme A.algebra ⟶ (f.cutPoint D.before rfl).torsor.tot}
    (hσ : σ ≫ (f.cutPoint D.before rfl).torsor.proj = 𝟙 _) :
    ∃ e : B.chain.RunDet D ≃+ Γ(adjointRatio X (bunFamily (f.cutPoint D.after rfl)), ⊤),
      ∀ (r : A.algebra) ω, e (f.map.hom r • ω) =
        (show Γ((bunFamily (f.cutPoint D.after rfl)).base.left, ⊤) from
          (Scheme.ΓSpecIso (CommRingCat.of A.algebra)).inv.hom r) • e ω :=
  FurtherNotions.CrossChains.exists_runDet_equiv_adjointRatio f D hH hf hχ hσ

/-- The same in short: the relative determinant is `det Γ(X, g_P) ⊗ det Γ(X, g_{P⁰})⁻¹`. -/
theorem areSame_adjointRatio (hχ : IsDetRatio @χ)
    (h : HasSection (f.cutPoint D.before rfl).torsor) :
    AreSame (B.chain.RunDet D) Γ(adjointRatio X (bunFamily (f.cutPoint D.after rfl)), ⊤)
      (T := Γ((bunFamily (f.cutPoint D.after rfl)).base.left, ⊤)) f.map.hom.toRingHom
      (Scheme.ΓSpecIso (CommRingCat.of A.algebra)).inv.hom :=
  have ⟨_, hσ⟩ := h
  exists_runDet_equiv_adjointRatio f D hH hf hχ hσ

end Curve

section Transport

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L L' : StackLine (bunStack X (hopfGroup k H))} (i : StackLine.Iso L L')
  {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}

/-- Isomorphic lines have isomorphic values at a cut. -/
def cutIso (f : CrossChain A B) (n : ChainNode B.chain.operation) (hn : n.punctured = ∅) :
    f.cutLine L n hn ≃ₗ[A.algebra] f.cutLine L' n hn :=
  i.app (f.cutPoint n hn)

/-- The ratios of isomorphic lines correspond. -/
def ratioIso (f : CrossChain A B) (n n' : ChainNode B.chain.operation) (hn : n.punctured = ∅)
    (hn' : n'.punctured = ∅) : f.LineRatio L' n n' hn hn' ≃ₗ[A.algebra] f.LineRatio L n n' hn hn' :=
  ((cutIso i f n hn).arrowCongr (cutIso i f n' hn')).symm

omit [Algebra.FiniteType k H] in
variable {i} in
/-- Ratios that correspond on a line correspond on an isomorphic one. -/
theorem carries_ratioIso {A' : GlobalChain.{u, w} X (hopfGroup k H)}
    {B' : ColourChain.{u, w} X (hopfGroup k H)} {f : CrossChain A B} {f' : CrossChain A' B'}
    {n n' : ChainNode B.chain.operation} {m m' : ChainNode B'.chain.operation}
    {hn : n.punctured = ∅} {hn' : n'.punctured = ∅} {hm : m.punctured = ∅} {hm' : m'.punctured = ∅}
    {φ : f.cutPoint n hn ⟶ f'.cutPoint m hm} {ψ : f.cutPoint n' hn' ⟶ f'.cutPoint m' hm'}
    {a : f.LineRatio L' n n' hn hn'} {b : f'.LineRatio L' m m' hm hm'} (h : L'.Carries φ ψ a b) :
    L.Carries φ ψ (ratioIso i f n n' hn hn' a) (ratioIso i f' m m' hm hm' b) := fun x => by
  refine (i.app (f'.cutPoint m' hm')).symm_apply_eq.2 ?_
  refine (congrArg b (i.naturality φ x)).trans ((h _).trans ?_)
  refine Eq.trans (congrArg (L'.map ψ) ?_) (i.naturality ψ _).symm
  exact ((i.app (f.cutPoint n' hn')).apply_symm_apply _).symm

omit [Algebra.FiniteType k H] in
/-- Ratios of isomorphic lines compose in the same way. -/
theorem ratioIso_comp (f : CrossChain A B) {n n' n'' : ChainNode B.chain.operation}
    (hn : n.punctured = ∅) (hn' : n'.punctured = ∅) (hn'' : n''.punctured = ∅)
    (a : f.LineRatio L' n n' hn hn') (b : f.LineRatio L' n' n'' hn' hn'') :
    ratioIso i f n' n'' hn' hn'' b ∘ₗ ratioIso i f n n' hn hn' a =
      ratioIso i f n n'' hn hn'' (b ∘ₗ a) :=
  LinearMap.ext fun x => congrArg (fun y => (cutIso i f n'' hn'').symm (b y))
    ((cutIso i f n' hn').apply_symm_apply (a (cutIso i f n hn x)))

/-- Law: an isomorphism of lines carries a family to a family, so a family is fixed at most up to
automorphisms of the line. -/
def transport (χ : RatioFamily.{u, w} L) : RatioFamily.{u, w} L' where
  ratio f D := (χ f D).comp (ratioIso i f D.before D.after rfl rfl).toLinearMap
  span_range {A B} f D := by
    refine (congrArg (Submodule.span B.chain.algebra) ?_).trans (χ.span_range f D)
    exact (ratioIso i f D.before D.after rfl rfl).surjective.range_comp (χ f D)
  precomp f g D a b h := χ.precomp f g D (ratioIso i _ _ _ rfl rfl a) (ratioIso i f _ _ rfl rfl b)
    (carries_ratioIso h)
  postcomp f h D D' hD a a' haa := χ.postcomp f h hD (ratioIso i f _ _ rfl rfl a)
    (ratioIso i (f.postcomp h) _ _ rfl rfl a') (carries_ratioIso haa)
  split {A B} f {D₁ D₂ D₃} h a₀ b₀ a b ha hb :=
    (congrArg (fun t => B.chain.IsRunComposite h _ _ (χ f D₃ t))
      (ratioIso_comp i f rfl rfl rfl a₀ b₀)).mp
        (χ.split f h (ratioIso i f _ _ rfl rfl a₀) (ratioIso i f _ _ rfl rfl b₀)
          (ratioIso i f _ _ rfl rfl a) (ratioIso i f _ _ rfl rfl b) (carries_ratioIso ha)
          (carries_ratioIso hb))

/-- Law: so it carries families of the determinant line to such families. -/
theorem isDetRatio_transport {χ : RatioFamily.{u, w} L} (hχ : IsDetRatio χ) :
    IsDetRatio (transport i χ) :=
  ⟨DetLineTests.isDetLine_of_iso i hχ.isDetLine⟩

end Transport

/-- Law: where the trivial line has a family, the maps of its ratios at a run are the multiples of
that of the family, so there are no more of them than functions on the test scheme. -/
theorem mk_ratioMap_le {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    (χ : RatioFamily.{u, w} (StackLine.trivial (bunStack X (hopfGroup k H))))
    {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A B) (D : RootSet B.chain.operation) :
    Cardinal.mk (f.RatioMap (StackLine.trivial (bunStack X (hopfGroup k H))) D) ≤
      Cardinal.mk B.chain.algebra := by
  let i : f.LineRatio (StackLine.trivial (bunStack X (hopfGroup k H))) D.before D.after rfl rfl :=
    (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra)
  have hi (a : A.algebra →ₗ[A.algebra] A.algebra) : a = a 1 • i :=
    LinearMap.ext_ring (mul_one (a 1)).symm
  have hs : Submodule.span B.chain.algebra {χ f D i} = ⊤ := by
    refine top_le_iff.1 ((χ.span_range f D).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨a, rfl⟩
    rw [hi a, map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine (Cardinal.mk_le_of_injective (f := fun m => m i) fun m m' h => LinearMap.ext fun a => ?_)
    |>.trans (Cardinal.mk_le_of_surjective (f := fun b : B.chain.algebra => b • χ f D i)
      (Submodule.span_singleton_eq_top_iff _ _ |>.1 hs))
  rw [hi a, map_smulₛₗ, map_smulₛₗ]
  exact congrArg _ h

end LanglandsStatement.DetRatioSanity

end
