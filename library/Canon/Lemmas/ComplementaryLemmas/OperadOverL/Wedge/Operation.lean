import Canon.Lemmas.ComplementaryLemmas.OperadOverL.SphereSection
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Composite
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Extend
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Laws

/-!
# The operations on the wedge of the powers of a spectrum

Let `R = ⋁ C(n) ⋉ X^(n) / Σₙ`. The composition `(c; (d₁; x₁), …, (dₖ; xₖ)) ↦ (c(d₁, …, dₖ); x)`
extends to maps `C(k) ⋉ R^(k) → R`. For a compact family of operations the values on points of `R`
form a section of the bundle of the spectra pulled back along the isometries of the family.

## Main statements

* `ComplementaryLemmas.Wedge.exists_extendsComp`: the maps.
-/

universe u

open CoordinateFree FoundationalLemmas
open ComplementaryLemmas.FunctionSpectrum (mem_piLevel mem_piLevel_orthogonal piLevel_mono)
open ComplementaryLemmas.LevelPoint (IsMulti IsShift)
open ComplementaryLemmas.Sphere
open CoordinateFree.IndexingSet (piLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.Wedge

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {C : OperadOverL.{u, u} U}
  {X : Spectrum.{u, u} (allLevels U)} {k : ℕ} {P : Type u} [TopologicalSpace P] [CompactSpace P]
  [T2Space P] (c : C(P, C.ops k))

/-- The values of a compact family of operations on families of points form a section. -/
theorem exists_section (χ : Fin k → Chart C X) {Q : Type*} [TopologicalSpace Q]
    (f : C(Q, ∀ i, OnePoint (χ i).Bundle)) :
    ∃ ζ : C(Q, (ThomSection.sections ((C.aug k).comp c) (wedge C X)).obj.space
        (piLevel fun i => (χ i).level)), ∀ q p,
      ThomSection.evalLevel ((C.aug k).comp c) (wedge C X) _ p (ζ q) =
        (Cell.comp (c p) fun i => (χ i).cell (f q i)).point := by
  have hS := ThomBundle.map_le_imageSpan ((C.aug k).comp c) (piLevel fun i => (χ i).level)
  have hc := (continuous_comp c χ hS).comp
    (continuous_snd.prodMk (f.continuous.comp continuous_fst))
  let g := ContinuousMap.curry ⟨_, hc⟩
  refine ⟨⟨fun q => ⟨g q, rfl⟩, g.continuous.subtype_mk _⟩, fun q p => ?_⟩
  refine ((wedge C X).property _ _ (hS p)).injective (Subtype.ext (ContinuousMap.ext fun w => ?_))
  refine (ThomSection.structureMap_evalLevel ((C.aug k).comp c) (wedge C X) _ p _ w).trans ?_
  induction w using OnePoint.rec with
  | infty => exact ((wedge C X).obj.structureMap_infty _ _ _ _).symm
  | coe w => rfl

/-- A compact family of operations on `k` points of the wedge, with values in the spectrum of
sections. -/
theorem exists_operation : ∃ F : (Fin k → LevelPoint (wedge C X).obj) →
      LevelPoint (ThomSection.sections ((C.aug k).comp c) (wedge C X)).obj,
    (∀ r i, (r i).2 = (wedge C X).obj.base _ → (F r).2 = (ThomSection.sections _ _).obj.base _) ∧
    (∀ r r' e, (∀ i, IsShift (r i) (e i) (r' i)) → IsShift (F r) (toLp 2 e) (F r')) ∧
    (∀ (Q : Type u) [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] (V : Fin k → allLevels U)
      (r : Q → Fin k → LevelPoint (wedge C X).obj), (∀ i, IsCont (V i) fun q => r q i) →
        IsCont (piLevel V) fun q => F (r q)) ∧
    ∀ γ : Fin k → Cell C X, ∃ s,
      F (fun i => ⟨(γ i).level, (γ i).point⟩) = ⟨piLevel fun i => (γ i).level, s⟩ ∧
        ∀ p, ThomSection.evalLevel ((C.aug k).comp c) (wedge C X) _ p s =
          (Cell.comp (c p) γ).point := by
  have hs (γ : Fin k → Cell C X) : ∃ s : (ThomSection.sections ((C.aug k).comp c)
      (wedge C X)).obj.space (piLevel fun i => (γ i).level), ∀ p,
        ThomSection.evalLevel ((C.aug k).comp c) (wedge C X) _ p s = (Cell.comp (c p) γ).point := by
    obtain ⟨ζ, hζ⟩ := exists_section c (fun i => Chart.const (γ i))
      (ContinuousMap.const Unit fun i => Chart.constPoint (γ i))
    exact ⟨ζ (), hζ ()⟩
  choose s hs using hs
  let φ (γ : Fin k → Cell C X) :
      LevelPoint (ThomSection.sections ((C.aug k).comp c) (wedge C X)).obj :=
    ⟨piLevel fun i => (γ i).level, s γ⟩
  obtain ⟨F, hb, hsh, hc, h⟩ := exists_extension (C := C) (X := X)
    (Z := ThomSection.sections ((C.aug k).comp c) (wedge C X))
    φ (fun γ i hi => ThomSection.level_ext _ _ fun p => (hs γ p).trans
      ((Cell.isBase_comp (c p) hi).point_eq.trans
        ((ThomSection.eval ((C.aug k).comp c) (wedge C X) p).map_base _).symm))
    (fun γ γ' e he => ⟨piLevel_mono fun i => (he i).le, ⟨mem_piLevel.2 fun i => (he i).mem.1,
      mem_piLevel_orthogonal.2 fun i => (he i).mem.2⟩, ThomSection.level_ext _ _ fun p => by
        obtain ⟨_, _, e'⟩ := (Cell.Shift.comp (c p) he).isShift
        refine ((ThomSection.eval ((C.aug k).comp c) (wedge C X) p).map_structureMap _ _ _ _).trans
          (Eq.trans ?_ (hs γ' p).symm)
        refine Eq.trans ?_ e'
        exact congrArg (fun y => (wedge C X).obj.structureMap _ _ _ (y, _)) (hs γ p)⟩)
    fun Q _ _ _ V γ hγ => by
      choose χ hχ f hf using hγ
      obtain rfl : V = fun i => (χ i).level := funext fun i => (hχ i).symm
      obtain ⟨ζ, hζ⟩ := exists_section c χ
        ⟨fun q i => f i q, continuous_pi fun i => (f i).continuous⟩
      exact ⟨ζ, fun q => (congrArg φ (funext fun i => hf i q)).trans (congrArg (Sigma.mk _)
        (ThomSection.level_ext _ _ fun p => (hs _ p).trans (hζ q p).symm))⟩
  exact ⟨F, hb, hsh, hc, fun γ => ⟨s γ, h γ, hs γ⟩⟩

/-- The values of a compact family of operations are functions of `k` points of the wedge. -/
theorem exists_isMulti : ∃ F : (Fin k → LevelPoint (wedge C X).obj) →
      LevelPoint (ThomSection.sections ((C.aug k).comp c) (wedge C X)).obj,
    (∀ (Q : Type u) [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] (V : Fin k → allLevels U)
      (r : Q → Fin k → LevelPoint (wedge C X).obj), (∀ i, IsCont (V i) fun q => r q i) →
        IsCont (piLevel V) fun q => F (r q)) ∧
    ∀ p, IsMulti (C.aug k (c p)).toLinearIsometry
        (fun r => value ((C.aug k).comp c) (wedge C X) p (F r)) ∧
      ∀ γ : Fin k → Cell C X, value ((C.aug k).comp c) (wedge C X) p
        (F fun i => ⟨(γ i).level, (γ i).point⟩) = ⟨_, (Cell.comp (c p) γ).point⟩ := by
  obtain ⟨F, hb, hs, hc, hF⟩ := exists_operation (X := X) c
  let ev p := ThomSection.eval ((C.aug k).comp c) (wedge C X) p
  refine ⟨F, hc, fun p => ⟨⟨fun r => ?_, fun r i hi => ?_, fun r a r' h => ?_⟩, fun γ => ?_⟩⟩
  · obtain ⟨ζ, hζ⟩ := hc PUnit (fun i => (r i).1) (fun _ => r) fun i => isCont_const (r i)
    exact congrArg (fun z => (value _ _ p z).1) (hζ PUnit.unit)
  · exact (congrArg ((ev p).map _) (hb r i hi)).trans ((ev p).map_base _)
  · exact IsShift.push _ ((hs r r' a h).map (ev p))
  · obtain ⟨s, hs, hs'⟩ := hF γ
    rw [hs]
    exact congrArg (Sigma.mk _) (hs' p)

theorem onPoints_unit {n : ℕ} (d : C.ops n) (x : Fin n → LevelPoint X.obj) :
    (unit C X n).onPoints d x = ⟨_, (Word.cell (⟨n, d, x⟩ : Word C X) _ rfl).point⟩ :=
  congrArg (Sigma.mk _) ((wedge C X).obj.structureMap_self _ _).symm

omit [TopologicalSpace P] [CompactSpace P] [T2Space P] in
variable (C X) in
/-- There are maps `C(k) ⋉ R^(k) → R` for the wedge `R` that extend the composition of `C`. -/
theorem exists_extendsComp :
    ∃ θ : ∀ k, SmashFamily (C.aug k) (fun _ => (wedge C X).obj) (wedge C X).obj, ExtendsComp θ := by
  have hM {k : ℕ} (c : C.ops k) :
      ∃ M : (Fin k → LevelPoint (wedge C X).obj) → LevelPoint (wedge C X).obj,
        IsMulti (C.aug k c).toLinearIsometry M ∧ ∀ γ : Fin k → Cell C X,
          M (fun i => ⟨(γ i).level, (γ i).point⟩) = ⟨_, (Cell.comp c γ).point⟩ := by
    obtain ⟨F, -, hF⟩ := exists_isMulti (X := X) (ContinuousMap.const PUnit c)
    exact ⟨_, hF PUnit.unit⟩
  choose M hM hγ using @hM
  refine ⟨fun k => .ofPoints (hM (k := k)) fun P _ _ _ t V W hW x y hy => ?_,
    fun {k} js c d x => ?_⟩
  · obtain ⟨F, hc, hF⟩ := exists_isMulti (X := X) t
    obtain ⟨ζ, hζ⟩ := hc P V (fun p i => ⟨V i, x p i⟩) fun i =>
      ⟨⟨fun p => x p i, (continuous_apply i).comp x.continuous⟩, fun _ => rfl⟩
    refine continuous_diagonal ((C.aug k).comp t) ζ hW fun p => ?_
    have h := congrFun (eq_of_unit (hF p).1 (hM (t p)) fun n d y => by
      simp only [onPoints_unit]
      exact ((hF p).2 _).trans (hγ (t p) _).symm) fun i => ⟨V i, x p i⟩
    exact (congrArg (value _ _ p) (hζ p).symm).trans (h.trans (hy p))
  · let γ i : Cell C X := Word.cell ⟨js i, d i, fun l => x (finSigmaFinEquiv ⟨i, l⟩)⟩ _ rfl
    have hw : (Cell.comp c γ).word = ⟨_, C.comp js c d, x⟩ :=
      congrArg (fun x => (⟨_, C.comp js c d, x⟩ : Word C X)) (funext fun m =>
        congrArg x (finSigmaFinEquiv.apply_symm_apply m))
    have h : (Word.cell (⟨_, C.comp js c d, x⟩ : Word C X) _ rfl).Shift 0 (Cell.comp c γ) :=
      .of_word hw (hw ▸ (Cell.comp c γ).le) (zero_mem _)
        ((add_zero _).trans (C.aug k c).toLinearIsometry.map_zero.symm)
    rw [SmashFamily.onPoints_ofPoints]
    refine (congrArg (M c) (funext fun i => onPoints_unit (d i) fun l =>
      x (finSigmaFinEquiv ⟨i, l⟩))).trans ((hγ c γ).trans ?_)
    exact (IsShift.eq_self h.isShift ((Word.level_comp c fun i => (γ i).word).symm.trans
      (congrArg Word.level hw))).trans (onPoints_unit _ x).symm

end ComplementaryLemmas.Wedge
