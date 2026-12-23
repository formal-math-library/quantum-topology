import Canon.CobordismProgram.SpectrumRealisation
import Canon.Lemmas.CobordismProgram.LoopLevelMap
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# The stabilisation of a spectrum

A spectrum of pointed spaces is read in simplicial sets through its singular complex, whose
levels are Kan complexes.  The stage `r` at the level `m` is the `r`-fold loop object of the
level `m + r`; the adjoint structure map leads from every stage to the next.  The colimits over
the stages form a spectrum whose adjoint structure maps send a class at a stage to the loops of
the classes of the level above: it is the Ω-spectrum of the given one.

## Main definitions

* `CobordismProgram.simplicialStabilisation`: the stabilisation, as a functor.
* `CobordismProgram.simplicialStabilisationUnit`: the inclusion of the stage `0`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace CobordismProgram

open SSet (loopLift loopEval loopLevel_hom_ext whiskerRight_loopLift_loopEval)

namespace SimplicialStabilisation

/-- The constant loop at the base point. -/
def baseLoop {L : SSet.{u}} (ℓ : 𝟙_ SSet.{u} ⟶ L) :
    𝟙_ SSet.{u} ⟶ SSet.SymmetricSpectrum.loopLevel L ℓ :=
  loopLift (toUnit _ ≫ ℓ) (by rw [← Category.assoc, comp_toUnit])

/-- The base loop stays at the base point. -/
theorem baseLoop_eval {L : SSet.{u}} (ℓ : 𝟙_ SSet.{u} ⟶ L) :
    (baseLoop ℓ ▷ Δ[1]) ≫ loopEval = toUnit _ ≫ ℓ :=
  whiskerRight_loopLift_loopEval _ _

/-- Maps of loops keep the base loop. -/
theorem baseLoop_map {L L' : SSet.{u}} {ℓ : 𝟙_ SSet.{u} ⟶ L} {ℓ' : 𝟙_ SSet.{u} ⟶ L'}
    (f : L ⟶ L') (hf : ℓ ≫ f = ℓ') : baseLoop ℓ ≫ LoopLevel.map f hf = baseLoop ℓ' :=
  loopLevel_hom_ext (by
    rw [LoopLevel.comp_map_loopEval, baseLoop_eval, baseLoop_eval, Category.assoc, hf])

variable (X : SSet.Spectrum.{u})

/-- Evaluating the adjoint structure map gives the structure map. -/
theorem adjointStructureMap_eval (n : ℕ) :
    (X.adjointStructureMap n ▷ Δ[1]) ≫ loopEval = X.σ n :=
  whiskerRight_loopLift_loopEval (X.σ n) (X.σ_boundary n)

/-- The adjoint structure map keeps the base point. -/
theorem base_adjointStructureMap (n : ℕ) :
    X.base n ≫ X.adjointStructureMap n = baseLoop (X.base (n + 1)) :=
  loopLevel_hom_ext (by
    rw [comp_whiskerRight, Category.assoc, adjointStructureMap_eval, X.σ_base, baseLoop_eval])

/-- The stage `r` at the level `m`, with its base point. -/
def stage (r m : ℕ) : Σ' A : SSet.{u}, (𝟙_ SSet.{u} ⟶ A) :=
  match r with
  | 0 => ⟨X.X m, X.base m⟩
  | r + 1 => ⟨SSet.SymmetricSpectrum.loopLevel (stage r (m + 1)).1 (stage r (m + 1)).2,
      baseLoop (stage r (m + 1)).2⟩

/-- The map of a stage to the next. -/
def step (r m : ℕ) : {t : (stage X r m).1 ⟶ (stage X (r + 1) m).1 //
    (stage X r m).2 ≫ t = (stage X (r + 1) m).2} :=
  match r with
  | 0 => ⟨X.adjointStructureMap m, base_adjointStructureMap X m⟩
  | r + 1 => ⟨LoopLevel.map (step r (m + 1)).1 (step r (m + 1)).2, baseLoop_map _ _⟩

/-- The sequence of stages at a level. -/
def system (m : ℕ) : ℕ ⥤ SSet.{u} :=
  Functor.ofSequence (X := fun r => (stage X r m).1) fun r => (step X r m).1

/-- The map from a stage to a later one. -/
def trans (m : ℕ) {r s : ℕ} (h : r ≤ s) : (stage X r m).1 ⟶ (stage X s m).1 :=
  (system X m).map (homOfLE h)

/-- The transitions of the system are the iterated steps. -/
theorem system_map_eq (m : ℕ) {r s : ℕ} (p : r ⟶ s) :
    (system X m).map p = trans X m (leOfHom p) :=
  congrArg (system X m).map (Subsingleton.elim _ _)

/-- The transition from a stage to itself is the identity. -/
theorem trans_refl (m r : ℕ) : trans X m (le_refl r) = 𝟙 _ :=
  (congrArg (system X m).map (Subsingleton.elim _ (𝟙 r))).trans ((system X m).map_id r)

/-- The transition to the next stage is the step. -/
theorem trans_succ (m r : ℕ) : trans X m r.le_succ = (step X r m).1 :=
  Functor.ofSequence_map_homOfLE_succ _ r

/-- Transitions compose. -/
theorem trans_trans (m : ℕ) {r s t : ℕ} (h : r ≤ s) (h' : s ≤ t) :
    trans X m h ≫ trans X m h' = trans X m (h.trans h') :=
  ((system X m).map_comp (homOfLE h) (homOfLE h')).symm

/-- Transitions keep the base points. -/
theorem base_trans (m : ℕ) {r s : ℕ} (h : r ≤ s) :
    (stage X r m).2 ≫ trans X m h = (stage X s m).2 := by
  induction s, h using Nat.le_induction with
  | base => exact (congrArg ((stage X r m).2 ≫ ·) (trans_refl X m r)).trans (Category.comp_id _)
  | succ s h ih =>
    rw [← trans_trans X m h s.le_succ, trans_succ, ← Category.assoc, ih]
    exact (step X s m).2

/-- The loops of the transition maps of a level are the transition maps of the level below. -/
theorem map_trans (m : ℕ) {r s : ℕ} (h : r ≤ s) :
    LoopLevel.map (trans X (m + 1) h) (base_trans X _ h) =
      trans X m (Nat.succ_le_succ h) := by
  induction s, h using Nat.le_induction with
  | base =>
    exact (LoopLevel.map_congr (trans_refl X (m + 1) r) _ (Category.comp_id _)).trans
      (LoopLevel.map_id.trans (trans_refl X m (r + 1)).symm)
  | succ s h ih =>
    refine (LoopLevel.map_map _ _ (base_trans X _ h) (step X s (m + 1)).2 ?_ _).symm.trans ?_
    · rw [← trans_succ]
      exact trans_trans X (m + 1) h s.le_succ
    · rw [← trans_trans X m (Nat.succ_le_succ h) (s + 1).le_succ, ih]
      exact congrArg (_ ≫ ·) (trans_succ X m (s + 1)).symm

/-- The level of the stabilisation. -/
abbrev level (m : ℕ) : SSet.{u} := colimit (system X m)

/-- The inclusion of a stage. -/
abbrev incl (r m : ℕ) : (stage X r m).1 ⟶ level X m := colimit.ι (system X m) r

/-- The base point of a level. -/
def base (m : ℕ) : 𝟙_ SSet.{u} ⟶ level X m := (stage X 0 m).2 ≫ incl X 0 m

/-- The inclusions commute with the transitions. -/
theorem trans_incl (m : ℕ) {r s : ℕ} (h : r ≤ s) : trans X m h ≫ incl X s m = incl X r m :=
  colimit.w (system X m) (homOfLE h)

/-- The inclusions keep the base points. -/
theorem base_incl (r m : ℕ) : (stage X r m).2 ≫ incl X r m = base X m := by
  unfold base
  rw [← trans_incl X m r.zero_le, ← Category.assoc, base_trans]

/-- The inclusions commute with the steps. -/
theorem step_incl (r m : ℕ) : (step X r m).1 ≫ incl X (r + 1) m = incl X r m :=
  (congrArg (· ≫ _) (trans_succ X m r).symm).trans (trans_incl X m r.le_succ)

/-- The loops of the inclusion of a stage at the level above. -/
abbrev inclLoop (r m : ℕ) : (stage X (r + 1) m).1 ⟶
    SSet.SymmetricSpectrum.loopLevel (level X (m + 1)) (base X (m + 1)) :=
  LoopLevel.map (incl X r (m + 1)) (base_incl X r (m + 1))

/-- The inclusions of loops commute with the steps. -/
theorem step_inclLoop (r m : ℕ) :
    (step X (r + 1) m).1 ≫ inclLoop X (r + 1) m = inclLoop X r m :=
  LoopLevel.map_map _ _ (step X r (m + 1)).2 _ (step_incl X r (m + 1)) _

/-- The cocone of the adjoint structure map. -/
def adjointCocone (m : ℕ) : Cocone (system X m) where
  pt := SSet.SymmetricSpectrum.loopLevel (level X (m + 1)) (base X (m + 1))
  ι := NatTrans.ofSequence (fun r => (step X r m).1 ≫ inclLoop X r m) fun r => by
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (congrArg (· ≫ _) (trans_succ X m r)).trans
      (congrArg (_ ≫ ·) (step_inclLoop X r m))

/-- The adjoint structure map of the stabilisation. -/
def adjoint (m : ℕ) : level X m ⟶
    SSet.SymmetricSpectrum.loopLevel (level X (m + 1)) (base X (m + 1)) :=
  colimit.desc _ (adjointCocone X m)

/-- The adjoint map on a stage is a step followed by the inclusion of loops. -/
theorem incl_adjoint (r m : ℕ) : incl X r m ≫ adjoint X m = (step X r m).1 ≫ inclLoop X r m :=
  colimit.ι_desc _ _

/-- The adjoint map on a later stage is the inclusion of loops. -/
theorem incl_succ_adjoint (r m : ℕ) : incl X (r + 1) m ≫ adjoint X m = inclLoop X r m :=
  (incl_adjoint X (r + 1) m).trans (step_inclLoop X r m)

/-- The stabilisation of a spectrum. -/
def spectrum : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (level X) (base X) (fun m => (adjoint X m ▷ Δ[1]) ≫ loopEval)
    (fun m => by
      have h : base X m ≫ adjoint X m = baseLoop (base X (m + 1)) :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (incl_adjoint X 0 m)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (step X 0 m).2).trans (baseLoop_map _ _))))
      rw [← comp_whiskerRight_assoc, h]
      exact baseLoop_eval _)
    (fun m => LoopLevel.boundary_eval _)

/-- The inclusion of the stage `0`. -/
def unit : X ⟶ spectrum X :=
  SSet.Spectrum.Hom.mk (fun m => incl X 0 m) (fun _ => rfl) fun m => by
    change _ = (incl X 0 m ▷ Δ[1]) ≫ (adjoint X m ▷ Δ[1]) ≫ loopEval
    rw [← comp_whiskerRight_assoc, incl_adjoint]
    exact Eq.trans (congrArg (· ≫ _) (adjointStructureMap_eval X m).symm)
      (LoopLevel.comp_map_loopEval (X.adjointStructureMap m) _ (base_incl X 0 (m + 1))).symm

variable {X} {Y Z : SSet.Spectrum.{u}}

/-- The adjoint structure maps are natural. -/
theorem adjointStructureMap_naturality (f : X ⟶ Y) (m : ℕ) :
    f.app m ≫ Y.adjointStructureMap m =
      X.adjointStructureMap m ≫ LoopLevel.map (f.app (m + 1)) (f.base (m + 1)) :=
  loopLevel_hom_ext (by
    rw [comp_whiskerRight, Category.assoc, adjointStructureMap_eval, LoopLevel.comp_map_loopEval,
      adjointStructureMap_eval, f.σ])

/-- The map of a stage. -/
def stageMap (f : X ⟶ Y) (r m : ℕ) : {t : (stage X r m).1 ⟶ (stage Y r m).1 //
    (stage X r m).2 ≫ t = (stage Y r m).2} :=
  match r with
  | 0 => ⟨f.app m, f.base m⟩
  | r + 1 => ⟨LoopLevel.map (stageMap f r (m + 1)).1 (stageMap f r (m + 1)).2,
      baseLoop_map _ _⟩

/-- Maps of stages commute with the steps. -/
theorem stageMap_step (f : X ⟶ Y) (r m : ℕ) :
    (stageMap f r m).1 ≫ (step Y r m).1 = (step X r m).1 ≫ (stageMap f (r + 1) m).1 :=
  match r with
  | 0 => adjointStructureMap_naturality f m
  | r + 1 =>
    (LoopLevel.map_map _ _ (stageMap f r (m + 1)).2 (step Y r (m + 1)).2
      (stageMap_step f r (m + 1)) (by
        rw [← Category.assoc, (step X r (m + 1)).2]
        exact (stageMap f (r + 1) (m + 1)).2)).trans
      (LoopLevel.map_map _ _ (step X r (m + 1)).2 (stageMap f (r + 1) (m + 1)).2 rfl _).symm

/-- The map of the sequences of stages. -/
def systemMap (f : X ⟶ Y) (m : ℕ) : system X m ⟶ system Y m :=
  NatTrans.ofSequence (fun r => (stageMap f r m).1) fun r => by
    exact (congrArg (· ≫ _) (trans_succ X m r)).trans
      ((stageMap_step f r m).symm.trans (congrArg (_ ≫ ·) (trans_succ Y m r).symm))

/-- The map of colimits on a stage. -/
theorem incl_colimMap (f : X ⟶ Y) (r m : ℕ) :
    incl X r m ≫ colimMap (systemMap f m) = (stageMap f r m).1 ≫ incl Y r m :=
  ι_colimMap _ r

/-- The map of colimits keeps the base point. -/
theorem base_colimMap (f : X ⟶ Y) (m : ℕ) : base X m ≫ colimMap (systemMap f m) = base Y m := by
  rw [base, Category.assoc, incl_colimMap, ← Category.assoc, (stageMap f 0 m).2]
  rfl

/-- The map of stabilisations. -/
def map (f : X ⟶ Y) : spectrum X ⟶ spectrum Y :=
  SSet.Spectrum.Hom.mk (fun m => colimMap (systemMap f m)) (base_colimMap f) fun m => by
    have e : adjoint X m ≫ LoopLevel.map (colimMap (systemMap f (m + 1))) (base_colimMap f _) =
        colimMap (systemMap f m) ≫ adjoint Y m := by
      refine colimit.hom_ext fun r => ?_
      have h : inclLoop X r m ≫ LoopLevel.map (colimMap (systemMap f (m + 1)))
          (base_colimMap f _) = (stageMap f (r + 1) m).1 ≫ inclLoop Y r m :=
        (LoopLevel.map_map _ _ _ _ (incl_colimMap f r (m + 1))
          (by rw [← Category.assoc, (stageMap f r (m + 1)).2, base_incl])).trans
          (LoopLevel.map_map _ _ (stageMap f r (m + 1)).2 _ rfl _).symm
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (incl_adjoint X r m))).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (stageMap_step f r m).symm)).trans ?_
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (incl_adjoint Y r m).symm)).trans ?_
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (incl_colimMap f r m).symm)).trans (Category.assoc _ _ _)
    change ((adjoint X m ▷ Δ[1]) ≫ loopEval) ≫ colimMap (systemMap f (m + 1)) =
      (colimMap (systemMap f m) ▷ Δ[1]) ≫ (adjoint Y m ▷ Δ[1]) ≫ loopEval
    rw [← comp_whiskerRight_assoc, ← e, LoopLevel.comp_map_loopEval]

/-- The identity induces the identity of stages. -/
theorem stageMap_id (r m : ℕ) : (stageMap (𝟙 X) r m).1 = 𝟙 _ :=
  match r with
  | 0 => rfl
  | r + 1 => (LoopLevel.map_congr (stageMap_id r (m + 1)) (stageMap (𝟙 X) r (m + 1)).2
      (Category.comp_id _)).trans LoopLevel.map_id

/-- Maps of stages compose. -/
theorem stageMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (r m : ℕ) :
    (stageMap (f ≫ g) r m).1 = (stageMap f r m).1 ≫ (stageMap g r m).1 :=
  match r with
  | 0 => rfl
  | r + 1 => (LoopLevel.map_map _ _ (stageMap f r (m + 1)).2 (stageMap g r (m + 1)).2
      (stageMap_comp f g r (m + 1)).symm (stageMap (f ≫ g) r (m + 1)).2).symm

/-- The stabilisations of spectra of simplicial sets, with their maps, form a functor. -/
def functor : SSet.Spectrum.{u} ⥤ SSet.Spectrum.{u} where
  obj := spectrum
  map := map
  map_id X := SSet.Spectrum.Hom.ext (funext fun m => colimit.hom_ext fun r => by
    refine (ι_colimMap _ r).trans ?_
    exact (congrArg (· ≫ _) (stageMap_id r m)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_comp {X Y Z} f g := SSet.Spectrum.Hom.ext (funext fun m => colimit.hom_ext fun r => by
    change incl X r m ≫ colimMap (systemMap (f ≫ g) m) =
      incl X r m ≫ colimMap (systemMap f m) ≫ colimMap (systemMap g m)
    exact ((incl_colimMap (f ≫ g) r m).trans
      ((congrArg (· ≫ _) (stageMap_comp f g r m)).trans (Category.assoc _ _ _))).trans
      ((congrArg (_ ≫ ·) (incl_colimMap g r m).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (incl_colimMap f r m).symm).trans (Category.assoc _ _ _)))))

/-- The inclusion of the stage `0`, natural in the spectrum of simplicial sets. -/
def unitNat : 𝟭 SSet.Spectrum.{u} ⟶ functor where
  app := unit
  naturality _ _ f := SSet.Spectrum.Hom.ext (funext fun m => (incl_colimMap f 0 m).symm)

end SimplicialStabilisation

/-- The **Ω-spectrum `LY` of a spectrum** `Y` of pointed spaces, as a functor: its `n`-th level is
the colimit over `k` of the `k`-fold loop spaces of the levels `Y_(n+k)` along the adjoint
structure maps, the structure map sending the stage `k + 1` of level `n` to the loops of the stage
`k` of level `n + 1`.  The loop objects are formed from the singular complexes of the spaces.

See more: freed-hopkins-reflection-positivity-invertible-phases p.41
Convention: spaces are singular complexes, Kan complexes, so simplicial loop objects have the homotopy type of loop spaces; the sequential homotopy colimit is the colimit, filtered colimits of simplicial sets keeping weak equivalences; the loop coordinate is the last one. -/
def simplicialStabilisation : SequentialSpectrum.{u} ⥤ SSet.Spectrum.{u} :=
  singularSpectrum ⋙ SimplicialStabilisation.functor

/-- The canonical map `Y ⟶ LY` from the singular complex, the inclusion of the stage `0`. -/
def simplicialStabilisationUnit :
    singularSpectrum.{u} ⟶ simplicialStabilisation.{u} where
  app Y := SimplicialStabilisation.unitNat.app (singularSpectrum.obj Y)
  naturality _ _ f := SimplicialStabilisation.unitNat.naturality (singularSpectrum.map f)

end CobordismProgram
