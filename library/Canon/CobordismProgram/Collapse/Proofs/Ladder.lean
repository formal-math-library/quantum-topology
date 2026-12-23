import Canon.CobordismLow.Structured.Proofs.Assembly.Glue
import Canon.CobordismProgram.Collapse.Proofs.Colours
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# The Γ-space of loops of closed submanifolds

The `q`-fold loops of the closed `d`-dimensional submanifolds of `ℝ^(d+q)` with a structure form
a sequence along stabilising and scanning along the new axis.  With coloured values their colimit
is a functor of the pointed set of colours; the simplices with values over a subset of the base
form a subdiagram.

## Main definitions

* `CobordismProgram.Collapse.closedStage`, `closedStep`, `closedLadder`: the sequence.
* `CobordismProgram.Collapse.loopGamma θ`: the colimit, on Segal's category.
* `CobordismProgram.Collapse.stageIncl`: the maps of the stages to the colimit.
* `CobordismProgram.Collapse.overSub θ T`: the simplices over a subset of the base.

## Main results

* `CobordismProgram.Collapse.overSub_inter`, `CobordismProgram.Collapse.overSub_mono`
-/

open Set CategoryTheory Limits Opposite CobordismProgram.Submanifolds CobordismProgram.Stages
open HigherCat (SegalGamma)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The `q`-fold loops of closed submanifolds of `ℝ^(d+q)`. -/
abbrev closedStage (q : ℕ) : SSet.{0} :=
  ((familyClass (kind θ (d + q)) d univ).loops q (emptyMember _)).space

/-- Stabilising and scanning along the new axis, on members. -/
def stepMember (N : ℕ) (u : I) (μ : Member (kind θ N)) : Member (kind θ (N + 1)) :=
  scan (axis (Fin.last N)) u (stabilise θ N μ)

/-- The step takes families to families over the interval. -/
theorem isFamily_stepMember (N : ℕ) {P : Type} [TopologicalSpace P] {v : P → Member (kind θ N)}
    (hv : IsFamily (kind θ N) d univ v) :
    IsFamily (kind θ (N + 1)) d univ fun p : P × I ↦ stepMember θ N p.2 (v p.1) :=
  isFamily_scan (isFamily_stabilise θ hv) _ (exists_bound_pushMember_axis_last _ v)

/-- The empty member stays empty. -/
theorem stepMember_emptyMember (N : ℕ) (u : I) :
    stepMember θ N u (emptyMember _) = emptyMember _ :=
  (congrArg _ (stabilise_emptyMember θ N)).trans (scan_emptyMember _ _)

/-- Stabilising and scanning along the new axis. -/
def closedStep (q : ℕ) : closedStage θ q ⟶ closedStage θ (q + 1) :=
  FamilyClass.suspendHom (F := familyClass (kind θ (d + q)) d univ)
    (G := familyClass (kind θ (d + q + 1)) d univ) q (stepMember θ (d + q))
    (fun _ hv ↦ isFamily_stepMember θ (d + q) hv)
    (fun _ ↦ scan_zero _ _) (fun _ ↦ scan_one _ _) (stepMember_emptyMember θ (d + q))

/-- The loops of closed submanifolds along the steps. -/
def closedLadder : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence (closedStep θ)

/-- The map of the ladder at a step. -/
theorem closedLadder_map_succ (q : ℕ) :
    (closedLadder θ).map (homOfLE q.le_succ) = closedStep θ q :=
  Functor.ofSequence_map_homOfLE_succ _ q

/-! ### Recolouring -/

/-- Steps commute with recolouring. -/
theorem recolour_stepMember {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (N : ℕ) (u : I)
    (μ : Member (kind (colours θ m) N)) :
    recolour θ α (stepMember (colours θ m) N u μ) =
      stepMember (colours θ m') N u (recolour θ α μ) :=
  (bindValue_scan _ _ _ _).trans (congrArg (scan _ _) (bindValue_stabilise _ N μ))

/-- Recolouring of loops. -/
def recolourStage {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (q : ℕ) :
    closedStage (colours θ m) q ⟶ closedStage (colours θ m') q :=
  FamilyClass.loopsHom q (recolour θ α) (recolour_emptyMember α) fun _ hv ↦
    isFamily_recolour α hv

/-- Recolouring of loops as a map of ladders. -/
def recolourLadder {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') :
    closedLadder (colours θ m) ⟶ closedLadder (colours θ m') :=
  NatTrans.ofSequence (recolourStage θ α) fun q ↦ by
    refine (congrArg (· ≫ recolourStage θ α (q + 1)) (closedLadder_map_succ _ q)).trans
      (Eq.trans ?_ (congrArg (recolourStage θ α q ≫ ·) (closedLadder_map_succ _ q)).symm)
    ext L v
    exact Subtype.ext (funext fun s ↦ funext fun y ↦ recolour_stepMember θ α (d + q) (y 0) _)

/-- The Γ-space of loops of closed submanifolds with coloured values. -/
def loopGamma : SegalGamma ⥤ SSet.{0} where
  obj m := colimit (closedLadder (colours θ (show ℕ from m)))
  map α := colimMap (recolourLadder θ α)
  map_id m := by
    refine colimit.hom_ext fun q ↦ ?_
    rw [ι_colimMap, Category.comp_id]
    refine Eq.trans (congrArg (· ≫ _) ?_) (Category.id_comp _)
    ext L v
    exact Subtype.ext (funext fun s ↦ funext fun y ↦ recolour_id (show ℕ from m) _)
  map_comp {m m' m''} α β := by
    refine colimit.hom_ext fun q ↦ ?_
    rw [ι_colimMap, ι_colimMap_assoc, ι_colimMap, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    ext L v
    exact Subtype.ext (funext fun s ↦ funext fun y ↦ recolour_comp α β _)

/-- A stage in the colimit. -/
def stageIncl (m q : ℕ) : closedStage (colours θ m) q ⟶ (loopGamma θ).obj m :=
  colimit.ι (closedLadder (colours θ m)) q

/-- The stages are compatible. -/
theorem closedStep_stageIncl (m q : ℕ) :
    closedStep (colours θ m) q ≫ stageIncl θ m (q + 1) = stageIncl θ m q :=
  (congrArg (· ≫ stageIncl θ m (q + 1)) (closedLadder_map_succ _ q).symm).trans
    (colimit.w (closedLadder (colours θ m)) (homOfLE q.le_succ))

/-- Stages and recolouring commute. -/
theorem recolourStage_stageIncl {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m') (q : ℕ) :
    recolourStage θ α q ≫ stageIncl θ m' q = stageIncl θ m q ≫ (loopGamma θ).map α :=
  (ι_colimMap (recolourLadder θ α) q).symm

/-- Every simplex of the colimit comes from a stage. -/
theorem exists_stageIncl_eq (m : ℕ) {l : SimplexCategoryᵒᵖ}
    (z : ((loopGamma θ).obj m).obj l) : ∃ q v, (stageIncl θ m q).app l v = z :=
  Types.jointly_surjective _ (isColimitOfPreserves ((evaluation _ _).obj l)
    (colimit.isColimit (closedLadder (colours θ m)))) z

/-! ### Values over a subset -/

variable {θ}

/-- All values of a member have their point in a subset. -/
def ValuesIn (T : Set X) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Member (thetaKind θ E)) : Prop :=
  ∀ e y, μ e = some y → y.1 ∈ T

/-- The values of translated members are those of the members. -/
theorem ValuesIn.scan {T : Set X} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Member (thetaKind θ E)} (h : ValuesIn T μ) (a : E) (u : I) :
    ValuesIn T (scan a u μ) := fun e y hy ↦ by
  unfold Stages.scan at hy
  split_ifs at hy
  · exact h _ y hy
  · exact absurd hy (by simp [emptyMember])

/-- The values of a stabilised member have the points of those of the member. -/
theorem ValuesIn.stabilise {T : Set X} {N : ℕ} {μ : Member (kind θ N)} (h : ValuesIn T μ) :
    ValuesIn T (stabilise θ N μ) := fun e y hy ↦ by
  simp only [Stages.stabilise, pushMember] at hy
  split_ifs at hy
  obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  exact h _ y' hy'

/-- Recolouring keeps the points over the base. -/
theorem ValuesIn.recolour {T : Set X} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m m' : ℕ} (α : @Quiver.Hom SegalGamma _ m m')
    {μ : Member (thetaKind (colours θ m) E)} (h : ValuesIn (Prod.fst ⁻¹' T) μ) :
    ValuesIn (Prod.fst ⁻¹' T) (recolour θ α μ) := fun e y hy ↦ by
  obtain ⟨y', hy', hc⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact h e y' hy'

/-- A simplex of loops has values over a subset of the base. -/
def StageOver (T : Set X) {m q : ℕ} {l : SimplexCategoryᵒᵖ}
    (v : (closedStage (colours θ m) q).obj l) : Prop :=
  ∀ s y, ValuesIn (Prod.fst ⁻¹' T) (v.1 s y)

/-- The step keeps simplices over a subset. -/
theorem StageOver.map_le {T : Set X} {m q q' : ℕ} (h : q ≤ q') {l : SimplexCategoryᵒᵖ}
    {v : (closedStage (colours θ m) q).obj l} (hv : StageOver T v) :
    StageOver T (((closedLadder (colours θ m)).map (homOfLE h)).app l v) := by
  induction q', h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl q) = 𝟙 q from rfl, CategoryTheory.Functor.map_id]
    exact hv
  | succ q' h ih =>
    rw [show homOfLE (h.trans q'.le_succ) = homOfLE h ≫ homOfLE q'.le_succ from rfl,
      Functor.map_comp, closedLadder_map_succ]
    exact fun s y ↦ ((ih s fun i ↦ y i.succ).stabilise).scan _ (y 0)

variable (θ)

/-- The simplices that have a representative with all values over a subset of the base. -/
def overSub (T : Set X) :
    CobordismLow.Local.Sub (CategoryTheory.Prod.fst _ (Fin 0 → SimplexCategory)ᵒᵖ ⋙ loopGamma θ) :=
  CobordismLow.Local.Sub.ofMem
    (fun {i l} z ↦ ∃ (q : ℕ) (v : (closedStage (colours θ (show ℕ from i.1)) q).obj l),
      StageOver T v ∧ (stageIncl θ (show ℕ from i.1) q).app l v = z)
    (fun {i l l'} f z ⟨q, v, hv, e⟩ ↦ ⟨q,
      (closedStage (colours θ (show ℕ from i.1)) q).map f v, fun s y ↦ hv _ y,
      (NatTrans.naturality_apply (stageIncl θ _ q) f v).trans (congrArg _ e)⟩)
    fun {i i'} a l z ⟨q, v, hv, e⟩ ↦ ⟨q,
      (recolourStage θ (m := show ℕ from i.1) (m' := show ℕ from i'.1) a.1 q).app l v,
      fun s y ↦ (hv s y).recolour _, by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          (recolourStage_stageIncl θ (m := show ℕ from i.1) (m' := show ℕ from i'.1) a.1 q) l)
            v).trans ?_
        exact congrArg (((loopGamma θ).map a.1).app l) e⟩

/-- Larger subsets have larger subdiagrams. -/
theorem overSub_mono : Monotone (overSub θ) := fun _ _ h _ _ _ ⟨q, v, hv, e⟩ ↦
  ⟨q, v, fun s y w y' hy ↦ h (hv s y w y' hy), e⟩

/-- The subdiagram over an intersection is the intersection. -/
theorem overSub_inter (S T : Set X) :
    overSub θ (S ∩ T) = CobordismLow.Local.Sub.inter (overSub θ S) (overSub θ T) := by
  ext i l z
  refine ⟨fun h ↦ ⟨overSub_mono θ inter_subset_left z h, overSub_mono θ inter_subset_right z h⟩,
    ?_⟩
  rintro ⟨⟨q, v, hv, e⟩, ⟨q', v', hv', e'⟩⟩
  have hc := isColimitOfPreserves ((evaluation _ _).obj l)
    (colimit.isColimit (closedLadder (colours θ (show ℕ from i.1))))
  obtain ⟨r, f, g, hr⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc).1 (e.trans e'.symm)
  have h₁ := hv.map_le (leOfHom f)
  have h₂ := hv'.map_le (leOfHom g)
  refine ⟨r, ((closedLadder _).map f).app l v, fun s y w y' hy ↦ ⟨h₁ s y w y' hy, ?_⟩, ?_⟩
  · exact h₂ s y w y'
      ((congrFun (congrFun (congrFun (congrArg Subtype.val hr) s) y) w).symm.trans hy)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (colimit.w (closedLadder (colours θ (show ℕ from i.1))) f) l) v).trans e

end CobordismProgram.Collapse
