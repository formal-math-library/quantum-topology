/-
Maps of diagrams over a second diagram as diagrams over the interval.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativeCylinders
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ResolvedCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PointedHomotopy

/-!
# Diagrams with a part

A map of diagrams is a diagram over the indices times the interval, and commuting squares are the
maps of these.  The components of the mapping space of such diagrams are homotopy classes
relative to the part.  When the target is fibrant the resolved cells over it form a fibrant pair,
so maps into it are moved to strict ones and homotopies between strict maps to homotopies which
carry the part into the given one, natural in the index.

## Main definitions and results

* `FusionFieldTheory.pairDiagram`, `FusionFieldTheory.pairMap`: maps of diagrams as diagrams.
* `FusionFieldTheory.isInjectivelyFibrant_pairResolved`: resolved cells are a fibrant pair.
* `FusionFieldTheory.exists_pairMap_sameClass`: **maps into resolved cells are strict up to
  homotopy.**
* `FusionFieldTheory.exists_pairHomotopy`: **classes of pairs as homotopies with the part.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J]

/-- The indices of a pair. -/
abbrev PairIndexing (J : Type) : Type := J × Fin 2

/-- A map of diagrams as a diagram over the indices times the interval. -/
def pairDiagram {U B : J ⥤ SSet.{0}} (i : U ⟶ B) : PairIndexing J ⥤ SSet.{0} :=
  Functor.uncurry.obj (ComposableArrows.mk₁ i).flip

/-- The part of a pair. -/
theorem pairDiagram_map_zero {U B : J ⥤ SSet.{0}} (i : U ⟶ B) {j j' : J} (f : j ⟶ j') :
    (pairDiagram i).map ((f, 𝟙 (0 : Fin 2)) : (j, (0 : Fin 2)) ⟶ (j', 0)) = U.map f := by
  change U.map f ≫ 𝟙 _ = U.map f
  exact Category.comp_id _

/-- The whole of a pair. -/
theorem pairDiagram_map_one {U B : J ⥤ SSet.{0}} (i : U ⟶ B) {j j' : J} (f : j ⟶ j') :
    (pairDiagram i).map ((f, 𝟙 (1 : Fin 2)) : (j, (1 : Fin 2)) ⟶ (j', 1)) = B.map f := by
  change B.map f ≫ 𝟙 _ = B.map f
  exact Category.comp_id _

/-- The part of the indices of a pair over one end of the interval. -/
abbrev pairEnd (J : Type) [SmallCategory J] (v : Fin 2) : J ⥤ PairIndexing J := Prod.sectL J v

/-- The map from the part to the whole. -/
def pairStep (Z : PairIndexing J ⥤ SSet.{0}) : pairEnd J 0 ⋙ Z ⟶ pairEnd J 1 ⋙ Z where
  app j := Z.map ((𝟙 j, homOfLE (Fin.zero_le _)) : (j, (0 : Fin 2)) ⟶ (j, 1))
  naturality j j' f := by
    refine (Z.map_comp _ _).symm.trans (Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _))
    exact Prod.ext ((Category.comp_id f).trans (Category.id_comp f).symm) (Subsingleton.elim _ _)

/-- A map between the ends of the interval runs through the step. -/
theorem map_eq_pairStep (Z : PairIndexing J ⥤ SSet.{0}) {j j' : J} (f : j ⟶ j')
    (g : (0 : Fin 2) ⟶ 1) :
    Z.map ((f, g) : (j, (0 : Fin 2)) ⟶ (j', 1)) =
      Z.map ((f, 𝟙 0) : (j, (0 : Fin 2)) ⟶ (j', 0)) ≫ (pairStep Z).app j' := by
  refine Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _)
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  exact (Category.comp_id f).symm

/-- A map of pairs from its two parts. -/
def homOfParts {A Z : PairIndexing J ⥤ SSet.{0}} (a : pairEnd J 0 ⋙ A ⟶ pairEnd J 0 ⋙ Z)
    (b : pairEnd J 1 ⋙ A ⟶ pairEnd J 1 ⋙ Z)
    (h : pairStep A ≫ b = a ≫ pairStep Z) : A ⟶ Z where
  app x := match x with
    | (j, 0) => a.app j
    | (j, 1) => b.app j
  naturality := by
    rintro ⟨j, v⟩ ⟨j', v'⟩ ⟨f, g⟩
    fin_cases v <;> fin_cases v'
    · obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      exact a.naturality f
    · refine (congrArg (· ≫ b.app j') (map_eq_pairStep A f g)).trans ?_
      refine Eq.trans ?_ (congrArg (a.app j ≫ ·) (map_eq_pairStep Z f g)).symm
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (NatTrans.congr_app h j')).trans ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (a.naturality f)).trans
        (Category.assoc _ _ _))
    · exact absurd (leOfHom g) (fun h : (1 : Fin 2) ≤ 0 ↦ absurd h (by decide))
    · obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
      exact b.naturality f

/-- The parts of a map of pairs. -/
abbrev pairPart {A Z : PairIndexing J ⥤ SSet.{0}} (h : A ⟶ Z) (v : Fin 2) :
    pairEnd J v ⋙ A ⟶ pairEnd J v ⋙ Z :=
  Functor.whiskerLeft _ h

/-- The parts of a map of pairs commute with the steps. -/
theorem pairStep_comp {A Z : PairIndexing J ⥤ SSet.{0}} (h : A ⟶ Z) :
    pairStep A ≫ pairPart h 1 = pairPart h 0 ≫ pairStep Z :=
  NatTrans.ext (funext fun _ ↦ h.naturality _)

/-- Maps of pairs agree when their parts do. -/
theorem pair_ext {A Z : PairIndexing J ⥤ SSet.{0}} {h h' : A ⟶ Z}
    (h₀ : pairPart h 0 = pairPart h' 0) (h₁ : pairPart h 1 = pairPart h' 1) : h = h' := by
  refine NatTrans.ext (funext fun ⟨j, v⟩ ↦ ?_)
  fin_cases v
  exacts [NatTrans.congr_app h₀ j, NatTrans.congr_app h₁ j]

section Maps

variable {U B U' B' U'' B'' : J ⥤ SSet.{0}} {i : U ⟶ B} {i' : U' ⟶ B'} {i'' : U'' ⟶ B''}

/-- The step of a pair is its map. -/
theorem pairStep_app (i : U ⟶ B) (j : J) : (pairStep (pairDiagram i)).app j = i.app j := by
  change U.map (𝟙 j) ≫ i.app j = i.app j
  rw [U.map_id, Category.id_comp]

/-- A part map as a map of the parts of pairs. -/
def partHom (a : U ⟶ U') (i : U ⟶ B) (i' : U' ⟶ B') :
    pairEnd J 0 ⋙ pairDiagram i ⟶ pairEnd J 0 ⋙ pairDiagram i' where
  app j := a.app j
  naturality j j' f :=
    (congrArg (· ≫ a.app j') (pairDiagram_map_zero i f)).trans ((a.naturality f).trans
      (congrArg (a.app j ≫ ·) (pairDiagram_map_zero i' f).symm))

/-- A map as a map of the wholes of pairs. -/
def wholeHom (b : B ⟶ B') (i : U ⟶ B) (i' : U' ⟶ B') :
    pairEnd J 1 ⋙ pairDiagram i ⟶ pairEnd J 1 ⋙ pairDiagram i' where
  app j := b.app j
  naturality j j' f :=
    (congrArg (· ≫ b.app j') (pairDiagram_map_one i f)).trans ((b.naturality f).trans
      (congrArg (b.app j ≫ ·) (pairDiagram_map_one i' f).symm))

/-- **A commuting square as a map of pairs.** -/
def pairMap (a : U ⟶ U') (b : B ⟶ B') (h : i ≫ b = a ≫ i') : pairDiagram i ⟶ pairDiagram i' :=
  homOfParts (partHom a i i') (wholeHom b i i') (NatTrans.ext (funext fun j ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, pairStep_app, pairStep_app]
    exact NatTrans.congr_app h j))

/-- Squares compose. -/
theorem pairMap_comp (a : U ⟶ U') (b : B ⟶ B') (h : i ≫ b = a ≫ i') (a' : U' ⟶ U'')
    (b' : B' ⟶ B'') (h' : i' ≫ b' = a' ≫ i'') :
    pairMap a b h ≫ pairMap a' b' h' = pairMap (a ≫ a') (b ≫ b')
      (by rw [reassoc_of% h, h', Category.assoc]) :=
  pair_ext (NatTrans.ext (funext fun _ ↦ rfl)) (NatTrans.ext (funext fun _ ↦ rfl))

/-- Squares with equal sides give equal maps. -/
theorem pairMap_congr {a a' : U ⟶ U'} {b b' : B ⟶ B'} (ha : a = a') (hb : b = b')
    (h : i ≫ b = a ≫ i') (h' : i ≫ b' = a' ≫ i') : pairMap a b h = pairMap a' b' h' := by
  subst ha hb
  rfl

/-- **Every map of pairs is a commuting square.** -/
theorem exists_pairMap (f : pairDiagram i ⟶ pairDiagram i') :
    ∃ (a : U ⟶ U') (b : B ⟶ B') (h : i ≫ b = a ≫ i'), f = pairMap a b h := by
  let a : U ⟶ U' :=
    { app := fun j ↦ f.app (j, 0)
      naturality := fun j j' g ↦ by
        have h := f.naturality ((g, 𝟙 (0 : Fin 2)) : (j, (0 : Fin 2)) ⟶ (j', 0))
        rw [pairDiagram_map_zero, pairDiagram_map_zero] at h
        exact h }
  let b : B ⟶ B' :=
    { app := fun j ↦ f.app (j, 1)
      naturality := fun j j' g ↦ by
        have h := f.naturality ((g, 𝟙 (1 : Fin 2)) : (j, (1 : Fin 2)) ⟶ (j', 1))
        rw [pairDiagram_map_one, pairDiagram_map_one] at h
        exact h }
  have h : i ≫ b = a ≫ i' := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    have := NatTrans.congr_app (pairStep_comp f) j
    rw [NatTrans.comp_app, NatTrans.comp_app, pairStep_app, pairStep_app] at this
    exact this
  exact ⟨a, b, h, pair_ext (NatTrans.ext (funext fun _ ↦ rfl))
    (NatTrans.ext (funext fun _ ↦ rfl))⟩

/-- A square of levelwise weak equivalences is one. -/
theorem isLevelwiseWeakEquivalence_pairMap {a : U ⟶ U'} {b : B ⟶ B'} (h : i ≫ b = a ≫ i')
    (ha : Canon.IsLevelwiseWeakEquivalence a) (hb : Canon.IsLevelwiseWeakEquivalence b) :
    Canon.IsLevelwiseWeakEquivalence (pairMap a b h) := by
  rintro ⟨j, v⟩
  fin_cases v
  exacts [ha j, hb j]

end Maps

section Resolved

variable {V R : J ⥤ SSet.{0}} (e : V ⟶ R)

/-- **The resolved cells over a diagram, as a pair.** -/
abbrev pairResolved : PairIndexing J ⥤ SSet.{0} := pairDiagram (resolvedImage e)

/-- The paths of resolved cells start at their cells. -/
theorem hoPullbackPaths_eval_zero :
    hoPullbackPaths e (𝟙 R) ≫ Canon.pathDiagram.eval R 0 = resolvedCell e ≫ e :=
  NatTrans.ext (funext fun _ ↦ (hoPullback.condition₀ _ _).symm)

/-- The paths of resolved cells end at their images. -/
theorem hoPullbackPaths_eval_one :
    hoPullbackPaths e (𝟙 R) ≫ Canon.pathDiagram.eval R 1 = resolvedImage e :=
  (show _ = resolvedImage e ≫ 𝟙 R from
    NatTrans.ext (funext fun _ ↦ (hoPullback.condition₁ _ _).symm)).trans (Category.comp_id _)

/-- A pair as one of resolved cells. -/
def pairResolve : pairDiagram e ⟶ pairResolved e :=
  pairMap (resolve e) (𝟙 R) (by rw [Category.comp_id, resolve_image])

variable (hV : Canon.IsInjectivelyFibrant V) (hR : Canon.IsInjectivelyFibrant R)

include hV hR in
/-- A pair of fibrant diagrams is equivalent to that of its resolved cells. -/
theorem isLevelwiseWeakEquivalence_pairResolve :
    Canon.IsLevelwiseWeakEquivalence (pairResolve e) :=
  isLevelwiseWeakEquivalence_pairMap _
    (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_resolve e hV hR j))
    fun j ↦ Canon.IsWeakEquivalence.id _

include hV hR in
/-- **Resolved cells over a fibrant diagram are a fibrant pair.** -/
theorem isInjectivelyFibrant_pairResolved : Canon.IsInjectivelyFibrant (pairResolved e) := by
  intro A A' i hi hw u
  have := hi
  have hm : ∀ x, Mono (i.app x) := fun x ↦
    (NatTrans.mono_iff_mono_app i).1 hi x
  let a₀ : pairEnd J 0 ⋙ A ⟶ resolved e :=
    { app := fun j ↦ u.app (j, 0)
      naturality := fun j j' g ↦ by
        have h := u.naturality ((g, 𝟙 (0 : Fin 2)) : (j, (0 : Fin 2)) ⟶ (j', 0))
        rw [pairDiagram_map_zero] at h
        exact h }
  let b₀ : pairEnd J 1 ⋙ A ⟶ R :=
    { app := fun j ↦ u.app (j, 1)
      naturality := fun j j' g ↦ by
        have h := u.naturality ((g, 𝟙 (1 : Fin 2)) : (j, (1 : Fin 2)) ⟶ (j', 1))
        rw [pairDiagram_map_one] at h
        exact h }
  have hu : pairStep A ≫ b₀ = a₀ ≫ resolvedImage e := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    have := NatTrans.congr_app (pairStep_comp u) j
    rw [NatTrans.comp_app, NatTrans.comp_app, pairStep_app] at this
    exact this
  have : Mono (pairPart i 0) := by
    have : ∀ j, Mono ((pairPart i 0).app j) := fun j ↦ hm (j, (0 : Fin 2))
    exact NatTrans.mono_of_mono_app _
  have : Mono (pairPart i 1) := by
    have : ∀ j, Mono ((pairPart i 1).app j) := fun j ↦ hm (j, (1 : Fin 2))
    exact NatTrans.mono_of_mono_app _
  obtain ⟨b, hb⟩ := hR (pairPart i 1) inferInstance (fun j ↦ hw _) b₀
  obtain ⟨a, ha, ha'⟩ := exists_resolved_extension e hV hR (pairPart i 0) (fun j ↦ hw _) a₀
    (v := pairStep A' ≫ b) (by
      rw [← Category.assoc, ← pairStep_comp, Category.assoc, hb, hu])
  let g : A' ⟶ pairResolved e := homOfParts
    { app := fun j ↦ a.app j
      naturality := fun j j' f ↦ (a.naturality f).trans
        (congrArg (a.app j ≫ ·) (pairDiagram_map_zero _ f).symm) }
    { app := fun j ↦ b.app j
      naturality := fun j j' f ↦ (b.naturality f).trans
        (congrArg (b.app j ≫ ·) (pairDiagram_map_one _ f).symm) }
    (NatTrans.ext (funext fun j ↦ by
      rw [NatTrans.comp_app, NatTrans.comp_app, pairStep_app]
      exact (NatTrans.congr_app ha' j).symm))
  refine ⟨g, pair_ext (NatTrans.ext (funext fun j ↦ ?_)) (NatTrans.ext (funext fun j ↦ ?_))⟩
  exacts [NatTrans.congr_app ha j, NatTrans.congr_app hb j]

variable {U B : J ⥤ SSet.{0}} (i : U ⟶ B) [Mono i]

include hV hR in
/-- **Maps into resolved cells are strict up to homotopy.** -/
theorem exists_pairMap_sameClass (f : pairDiagram i ⟶ pairResolved e) :
    ∃ (a : U ⟶ V) (b : B ⟶ R) (h : i ≫ b = a ≫ e),
      SameClass (pairMap a b h ≫ pairResolve e) f := by
  obtain ⟨a, b, h, rfl⟩ := exists_pairMap f
  obtain ⟨q, hq, hq₁⟩ := exists_paths_lift hR i (a ≫ hoPullbackPaths e (𝟙 R)) b 1 (by
    rw [Category.assoc, h]
    refine congrArg (a ≫ ·) ?_
    exact hoPullbackPaths_eval_one e)
  have hp : hoPullbackPaths e (𝟙 R) ≫ Canon.pathDiagram.eval R 0 = resolvedCell e ≫ e :=
    NatTrans.ext (funext fun j ↦ (hoPullback.condition₀ _ _).symm)
  have hb : i ≫ q ≫ Canon.pathDiagram.eval R 0 = (a ≫ resolvedCell e) ≫ e := by
    rw [reassoc_of% hq, hp, Category.assoc]
  refine ⟨a ≫ resolvedCell e, q ≫ Canon.pathDiagram.eval R 0, hb, ?_⟩
  -- both maps come from the pairs of resolved cells with their paths
  let mA : pairDiagram (hoPullbackPaths e (𝟙 R)) ⟶ pairResolved e :=
    pairMap (𝟙 _) (Canon.pathDiagram.eval R 1) (by
      rw [Category.id_comp]
      exact hoPullbackPaths_eval_one e)
  let mB : pairDiagram (hoPullbackPaths e (𝟙 R)) ⟶ pairResolved e :=
    pairMap (resolvedCell e ≫ resolve e) (Canon.pathDiagram.eval R 0) (by
      rw [Category.assoc, resolve_image, hp])
  let c : pairDiagram e ⟶ pairDiagram (hoPullbackPaths e (𝟙 R)) :=
    pairMap (resolve e) (constPaths R) (hoPullbackMk_path _ _ _ _ _).symm
  have hP := isInjectivelyFibrant_pairResolved e hV hR
  have hc : Canon.IsLevelwiseWeakEquivalence c := isLevelwiseWeakEquivalence_pairMap _
    (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_resolve e hV hR j))
    fun j ↦ (Canon.IsWeakEquivalence.comp_iff_left
      (Canon.pathDiagram.isLevelwiseWeakEquivalence_eval (fun j ↦ hR.kanComplex_obj j) 0 j)).1
        ((congrArg Canon.IsWeakEquivalence
          (NatTrans.congr_app (constPaths_eval R 0) j)).mpr (Canon.IsWeakEquivalence.id _))
  have hAB : SameClass mB mA := sameClass_of_precomp hP hc (by
    refine congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
      ((pairMap_comp _ _ _ _ _ _).trans
        ((pairMap_congr ?_ ?_ _ _).trans (pairMap_comp _ _ _ _ _ _).symm))
    · rw [Category.comp_id, reassoc_of% (resolve_cell e)]
    · rw [constPaths_eval, constPaths_eval])
  let t : pairDiagram i ⟶ pairDiagram (hoPullbackPaths e (𝟙 R)) := pairMap a q hq
  have key : SameClass (t ≫ mB) (t ≫ mA) := Canon.mapSpace.π₀_mk_ofHom_comp_left t hAB
  simp only [t, mA, mB, pairMap_comp] at key
  refine Eq.trans ?_ (key.trans ?_)
  · simp only [pairResolve, pairMap_comp]
    refine congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
      (pairMap_congr ?_ ?_ _ _)
    · rw [Category.assoc]
    · rw [Category.comp_id]
  · exact congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
      (pairMap_congr (Category.comp_id _) hq₁ _ _)

omit [Mono i] in
/-- The homotopy of paths followed by a map. -/
theorem homotopyOf_whiskerRight {Y Y' : J ⥤ SSet.{0}} (k : U ⟶ Canon.pathDiagram Y)
    (φ : Y ⟶ Y') :
    homotopyOf (k ≫ Functor.whiskerRight φ (ihom Δ[1])) = homotopyOf k ≫ φ :=
  NatTrans.ext (funext fun j ↦ ((congrArg ((β_ _ _).hom ≫ ·)
    (MonoidalClosed.uncurry_natural_right _ _)).trans (Category.assoc _ _ _).symm))

include hR in
/-- Paths conjugated by paths which are constant on a part keep their values there. -/
theorem exists_paths_conjugate (q : B ⟶ Canon.pathDiagram R)
    (c : Fin 2 → (B ⟶ Canon.pathDiagram R))
    (hc₀ : ∀ v, c v ≫ Canon.pathDiagram.eval R 0 = q ≫ Canon.pathDiagram.eval R v)
    (hc : ∀ v, i ≫ c v = (i ≫ c v ≫ Canon.pathDiagram.eval R 0) ≫ constPaths R) :
    ∃ q' : B ⟶ Canon.pathDiagram R,
      (∀ v, q' ≫ Canon.pathDiagram.eval R v = c v ≫ Canon.pathDiagram.eval R 1) ∧
        i ≫ q' = i ≫ q := by
  obtain ⟨ε, rfl⟩ := edgePaths_surjective q
  choose k hk using fun v ↦ edgePaths_surjective (c v)
  obtain rfl : c = fun v ↦ edgePaths (k v) := funext fun v ↦ (hk v).symm
  have := Canon.mapSpace.fibration_precomp i hR
  have hv : ∀ (v : Fin 2) (x : (Canon.mapSpace B R) _⦋1⦌),
      intervalEnd v ≫ SSet.yonedaEquiv.symm x = SSet.yonedaEquiv.symm
        (Canon.mapSpace.ofHom (edgePaths x ≫ Canon.pathDiagram.eval R v)) := fun v x ↦ by
    rw [intervalEnd, SSet.const_comp]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
      ← δ_eq_ofHom_edgePaths x v v.rev (by fin_cases v <;> decide)]
    refine congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ (Canon.mapSpace B R).map θ.op x)
      (?_ : SimplexCategory.const ⦋0⦌ ⦋1⦌ v = SimplexCategory.δ v.rev)
    fin_cases v <;> decide
  obtain ⟨d, hd, hdp⟩ := exists_edge_conjugate (Canon.mapSpace.precomp i R)
    (SSet.yonedaEquiv.symm ε) (fun v ↦ SSet.yonedaEquiv.symm (k v))
    (fun v ↦ by rw [hv, hv, hc₀])
    (fun v ↦ by
      rw [← Category.assoc (intervalEnd v), hv, ← hc₀ v, SSet.yonedaEquiv_symm_comp,
        SSet.yonedaEquiv_symm_comp, Canon.mapSpace.precomp_ofHom]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) rfl)
      have e := hc v
      rw [comp_edgePaths, ← edgePaths_degenerate] at e
      rw [edgePaths_injective e]
      rfl)
  obtain ⟨d', rfl⟩ := SSet.yonedaEquiv.symm.surjective d
  refine ⟨edgePaths d', fun v ↦ Canon.mapSpace.ofHom_injective (SSet.yonedaEquiv.symm.injective
    ((hv v d').symm.trans ((hd v).trans (hv 1 (k v))))), ?_⟩
  rw [comp_edgePaths, comp_edgePaths]
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hdp
  rw [SSet.yonedaEquiv.symm.injective hdp]

include hV hR in
/-- **Strict maps in one class of pairs are homotopic with the part carried along.** -/
theorem exists_pairHomotopy {a a' : U ⟶ V} {f f' : B ⟶ R} (h : i ≫ f = a ≫ e)
    (h' : i ≫ f' = a' ≫ e)
    (hs : SameClass (pairMap a f h ≫ pairResolve e) (pairMap a' f' h' ≫ pairResolve e)) :
    ∃ (H : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
      (K : U ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ V),
      Functor.whiskerRight i (tensorRight (Δ[1] : SSet.{0})) ≫ H = K ≫ e ∧
        (∀ j, SSet.ι₀ ≫ H.app j = f.app j) ∧ (∀ j, SSet.ι₁ ≫ H.app j = f'.app j) ∧
        (∀ j, SSet.ι₀ ≫ K.app j = a.app j) ∧ ∀ j, SSet.ι₁ ≫ K.app j = a'.app j := by
  obtain ⟨p, hp₀, hp₁⟩ :=
    exists_paths_of_sameClass (isInjectivelyFibrant_pairResolved e hV hR) hs
  let p₁ : B ⟶ Canon.pathDiagram R :=
    { app := fun j ↦ p.app (j, 1)
      naturality := fun j j' g ↦ by
        have h := p.naturality ((g, 𝟙 (1 : Fin 2)) : (j, (1 : Fin 2)) ⟶ (j', 1))
        rw [Functor.comp_map, pairDiagram_map_one, pairDiagram_map_one] at h
        exact h }
  let p₀ : U ⟶ Canon.pathDiagram (resolved e) :=
    { app := fun j ↦ p.app (j, 0)
      naturality := fun j j' g ↦ by
        have h := p.naturality ((g, 𝟙 (0 : Fin 2)) : (j, (0 : Fin 2)) ⟶ (j', 0))
        rw [Functor.comp_map, pairDiagram_map_zero, pairDiagram_map_zero] at h
        exact h }
  have hpi : i ≫ p₁ = p₀ ≫ Functor.whiskerRight (resolvedImage e) (ihom Δ[1]) := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    have := NatTrans.congr_app (pairStep_comp p) j
    rw [NatTrans.comp_app, NatTrans.comp_app, pairStep_app] at this
    exact this.trans
      (congrArg (p₀.app j ≫ ·) (congrArg (ihom Δ[1]).map (pairStep_app (resolvedImage e) j)))
  have e₀ : ∀ v, p₀ ≫ Canon.pathDiagram.eval _ v = ![a, a'] v ≫ resolve e := fun v ↦ by
    refine NatTrans.ext (funext fun j ↦ ?_)
    fin_cases v
    exacts [NatTrans.congr_app hp₀ (j, 0), NatTrans.congr_app hp₁ (j, 0)]
  have e₁ : ∀ v, p₁ ≫ Canon.pathDiagram.eval _ v = ![f, f'] v := fun v ↦ by
    refine NatTrans.ext (funext fun j ↦ ?_)
    fin_cases v
    exacts [(NatTrans.congr_app hp₀ (j, 1)).trans (Category.comp_id _),
      (NatTrans.congr_app hp₁ (j, 1)).trans (Category.comp_id _)]
  let T := tensorRight (Δ[1] : SSet.{0})
  let K₀ := homotopyOf p₀
  have := (NatTrans.mono_iff_mono_app i).1 inferInstance
  have : ∀ j, Mono ((Functor.whiskerRight i T).app j) := fun j ↦
    ⟨fun g g' w ↦ CartesianMonoidalCategory.hom_ext _ _
      ((cancel_mono (i.app j)).1 (by simpa [T] using w =≫ fst _ _))
      (by simpa [T] using w =≫ snd _ _)⟩
  have : Mono (Functor.whiskerRight i T) := NatTrans.mono_of_mono_app _
  obtain ⟨Q, hQ, hQ₁⟩ := exists_paths_lift hR (Functor.whiskerRight i T)
    (K₀ ≫ hoPullbackPaths e (𝟙 R)) (homotopyOf p₁) 1 (by
      rw [Category.assoc]
      refine (congrArg (K₀ ≫ ·) (hoPullbackPaths_eval_one e)).trans ?_
      rw [← homotopyOf_whiskerRight, ← hpi]
      exact NatTrans.ext (funext fun j ↦ (whiskerRight_homotopyOf i p₁ j).symm))
  let ends (A : J ⥤ SSet.{0}) (v : Fin 2) : A ⟶ A ⋙ T :=
    { app := fun j ↦ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v))
      naturality := fun j j' g ↦ by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [T, SSet.comp_const] }
  have hend : ∀ {A Y : J ⥤ SSet.{0}} (k : A ⟶ Canon.pathDiagram Y) (v : Fin 2),
      ends A v ≫ homotopyOf k = k ≫ Canon.pathDiagram.eval Y v := fun k v ↦
    NatTrans.ext (funext fun j ↦ homotopyOf_vertex k v j)
  have hi : ∀ v, i ≫ ends B v = ends U v ≫ Functor.whiskerRight i T := fun v ↦ by
    refine NatTrans.ext (funext fun j ↦ ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [ends, T, SSet.comp_const]
  have hcst : ∀ v, i ≫ ends B v ≫ Q = (![a, a'] v ≫ e) ≫ constPaths R := fun v ↦ by
    rw [reassoc_of% (hi v), hQ, ← Category.assoc, hend, e₀, Category.assoc, resolve,
      hoPullbackMk_path, ← Category.assoc]
  obtain ⟨q, hqv, hqi⟩ := exists_paths_conjugate hR i (pathsOf (Q ≫ Canon.pathDiagram.eval R 0))
    (fun v ↦ ends B v ≫ Q)
    (fun v ↦ NatTrans.ext (funext fun j ↦ (Category.assoc _ _ _).trans
      (pathsOf_eval (Q ≫ Canon.pathDiagram.eval R 0) v j).symm)) fun v ↦ by
      refine (hcst v).trans (congrArg (· ≫ constPaths R) ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _)
      rw [hcst, Category.assoc, constPaths_eval, Category.comp_id]
  let k := p₀ ≫ Functor.whiskerRight (resolvedCell e) (ihom Δ[1])
  refine ⟨homotopyOf q, homotopyOf k, ?_, ?_⟩
  · have hres : Functor.whiskerRight i T ≫ Q ≫ Canon.pathDiagram.eval R 0 =
        homotopyOf k ≫ e := by
      rw [reassoc_of% hQ, homotopyOf_whiskerRight, Category.assoc]
      exact congrArg (K₀ ≫ ·) (NatTrans.ext (funext fun j ↦ (hoPullback.condition₀ _ _).symm))
    rw [← hres]
    refine NatTrans.ext (funext fun j ↦ ?_)
    refine (whiskerRight_homotopyOf i q j).trans ?_
    rw [hqi, ← whiskerRight_homotopyOf]
    refine congrArg (_ ≫ ·) ?_
    simp [homotopyOf, pathsOf]
  have hk : ∀ v, k ≫ Canon.pathDiagram.eval V v = ![a, a'] v := fun v ↦ by
    rw [Category.assoc]
    refine ((congrArg (p₀ ≫ ·) (NatTrans.ext (funext fun j ↦ Canon.ihom_map_evalVertex _ _) :
      _ = Canon.pathDiagram.eval (resolved e) v ≫ resolvedCell e)).trans ?_)
    rw [← Category.assoc, e₀, Category.assoc, resolve_cell, Category.comp_id]
  have hf : ∀ v, q ≫ Canon.pathDiagram.eval R v = ![f, f'] v := fun v ↦ by
    rw [hqv, Category.assoc, hQ₁, hend, e₁]
  exact ⟨fun j ↦ (homotopyOf_vertex q 0 j).trans (NatTrans.congr_app (hf 0) j),
    fun j ↦ (homotopyOf_vertex q 1 j).trans (NatTrans.congr_app (hf 1) j),
    fun j ↦ (homotopyOf_vertex k 0 j).trans (NatTrans.congr_app (hk 0) j),
    fun j ↦ (homotopyOf_vertex k 1 j).trans (NatTrans.congr_app (hk 1) j)⟩

end Resolved

end FusionFieldTheory
