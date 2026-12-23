/-
Dimensions from which homotopy fibres fill boundaries.
-/
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.FusionFieldTheory.Proofs.Core.Truncation
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Section
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Truncated
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.BaseChange

/-!
# Truncation of homotopy fibres

The dimensions from which a Kan fibration lifts against boundaries depend only on the map up to
weak equivalence, they are those of the fibres, and they drop by one on passing from `g` to a map
`f` with `f ≫ g` a weak equivalence.

* `FusionFieldTheory.liftsFrom_iff_of_isWeakEquivalence`: invariance.
* `FusionFieldTheory.liftsFrom_hoPullback_snd_iff`: invariance for homotopy fibres.
* `FusionFieldTheory.liftsFrom_hoPullback_snd_of_comp`: the drop by one.
* `FusionFieldTheory.liftsFrom_hoPullback_snd_of_fillers`: maps of spaces that fill boundaries.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {E B E' B' X Y Y' R R' P : SSet.{u}}

/-- Lifting against boundaries passes to base changes. -/
theorem LiftsFrom.of_isPullback {s : E' ⟶ E} {t : E' ⟶ B'} {p : E ⟶ B} {k : B' ⟶ B}
    (h : IsPullback s t p k) {N : ℕ} (hp : LiftsFrom p N) : LiftsFrom t N := by
  intro m hm
  have := hp m hm
  refine ⟨fun {a σ} sq => ?_⟩
  have sq' : CommSq (a ≫ s) (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι p (σ ≫ k) :=
    ⟨by rw [Category.assoc, h.w, ← Category.assoc, sq.w, Category.assoc]⟩
  exact CommSq.HasLift.mk'
    { l := h.lift sq'.lift σ sq'.fac_right
      fac_left := h.hom_ext
        (by rw [Category.assoc, h.lift_fst, sq'.fac_left])
        (by rw [Category.assoc, h.lift_snd, sq.w])
      fac_right := h.lift_snd _ _ _ }

/-- Lifting against boundaries passes to composites. -/
theorem LiftsFrom.comp {p : E ⟶ B} {q : B ⟶ R} {N : ℕ} (hp : LiftsFrom p N)
    (hq : LiftsFrom q N) : LiftsFrom (p ≫ q) N := by
  intro m hm
  have := hp m hm
  have := hq m hm
  infer_instance

/-- Weakly equivalent Kan fibrations lift against boundaries from the same dimensions. -/
theorem liftsFrom_iff_of_isWeakEquivalence [SSet.KanComplex B] [SSet.KanComplex B']
    {p : E ⟶ B} {p' : E' ⟶ B'} [Fibration p] [Fibration p'] {a : E ⟶ E'} {b : B ⟶ B'}
    (w : p ≫ b = a ≫ p') (ha : HigherCat.IsWeakEquivalence a)
    (hb : HigherCat.IsWeakEquivalence b) {N : ℕ} : LiftsFrom p N ↔ LiftsFrom p' N := by
  have := kanComplex_stdSimplex_zero.{u}
  -- the fibres over corresponding points fill the same boundaries
  have key : ∀ (x : B _⦋0⦌) (m : ℕ),
      (∀ c : (∂Δ[m] : SSet.{u}) ⟶ E, c ≫ p = SSet.const x →
        ∃ l : Δ[m] ⟶ E, ∂Δ[m].ι ≫ l = c ∧ l ≫ p = SSet.const x) ↔
      (∀ c : (∂Δ[m] : SSet.{u}) ⟶ E', c ≫ p' = SSet.const (b.app _ x) →
        ∃ l : Δ[m] ⟶ E', ∂Δ[m].ι ≫ l = c ∧ l ≫ p' = SSet.const (b.app _ x)) := by
    intro x m
    have hx : SSet.const (X := (Δ[0] : SSet.{u})) x ≫ b = 𝟙 _ ≫ SSet.const (b.app _ x) := by
      rw [SSet.const_comp, Category.id_comp]
    have hφ := (Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.pullback_map w hx
      ((Bridge.isWeakEquivalence_iff _).2 ha) (.of_isIso _)
      ((Bridge.isWeakEquivalence_iff _).2 hb))
    have : Fibration (pullback.snd p (SSet.const (X := (Δ[0] : SSet.{u})) x)) :=
      fibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : Fibration (pullback.snd p' (SSet.const (X := (Δ[0] : SSet.{u})) (b.app _ x))) :=
      fibration_of_isPullback (IsPullback.of_hasPullback _ _)
    have : SSet.KanComplex (pullback p (SSet.const (X := (Δ[0] : SSet.{u})) x)) :=
      isFibrant_of_fibration (pullback.snd p (SSet.const (X := (Δ[0] : SSet.{u})) x))
    have : SSet.KanComplex (pullback p' (SSet.const (X := (Δ[0] : SSet.{u})) (b.app _ x))) :=
      isFibrant_of_fibration (pullback.snd p' (SSet.const (X := (Δ[0] : SSet.{u})) (b.app _ x)))
    have fillers : ∀ {T S : SSet.{u}} (q : T ⟶ S) (s : S _⦋0⦌),
        (∀ c : (∂Δ[m] : SSet.{u}) ⟶ T, c ≫ q = SSet.const s →
          ∃ l : Δ[m] ⟶ T, ∂Δ[m].ι ≫ l = c ∧ l ≫ q = SSet.const s) ↔
        ∀ c : (∂Δ[m] : SSet.{u}) ⟶ pullback q (SSet.const (X := (Δ[0] : SSet.{u})) s),
          ∃ l : Δ[m] ⟶ pullback q (SSet.const (X := (Δ[0] : SSet.{u})) s),
            ∂Δ[m].ι ≫ l = c := by
      intro T S q s
      constructor
      · intro h c
        obtain ⟨l, hl, hlq⟩ := h (c ≫ pullback.fst _ _)
          (by rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const])
        exact ⟨pullback.lift l (SSet.stdSimplex.isTerminalObj₀.from _)
            (by rw [hlq, SSet.comp_const]),
          pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hl])
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
      · intro h c hc
        obtain ⟨l, hl⟩ := h (pullback.lift c (SSet.stdSimplex.isTerminalObj₀.from _)
          (by rw [hc, SSet.comp_const]))
        exact ⟨l ≫ pullback.fst _ _, by rw [reassoc_of% hl, pullback.lift_fst],
          by rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]⟩
    rw [fillers p x, fillers p' (b.app _ x)]
    exact hφ.exists_comp_eq_iff _
  constructor <;> intro h m hm <;> refine ⟨fun {c σ} sq => ?_⟩
  · obtain ⟨x, hx⟩ := hb.bijective_mapπ₀.2
      (SSet.π₀.mk (σ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)))
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    obtain ⟨d, hd, hdp⟩ := Core.exists_boundary_lift c σ sq.w
      ((SSet.mapπ₀_mk b x).symm.trans hx) ((key x m).1 fun c' hc' => by
        have := h m hm
        have sq' : CommSq c' (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι p (SSet.const x) :=
          ⟨by rw [hc', SSet.comp_const]⟩
        exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩)
    exact CommSq.HasLift.mk' { l := d, fac_left := hd, fac_right := hdp }
  · obtain ⟨d, hd, hdp⟩ := Core.exists_boundary_lift c σ sq.w rfl
      ((key _ m).2 fun c' hc' => by
        have := h m hm
        have sq' : CommSq c' (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι p'
            (SSet.const (b.app _ (σ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)))) :=
          ⟨by rw [hc', SSet.comp_const]⟩
        exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩)
    exact CommSq.HasLift.mk' { l := d, fac_left := hd, fac_right := hdp }

/-- The homotopy fibres of weakly equivalent maps fill boundaries from the same dimensions. -/
theorem liftsFrom_hoPullback_snd_iff [SSet.KanComplex Y] [SSet.KanComplex Y'] [SSet.KanComplex R]
    [SSet.KanComplex R'] {f : Y ⟶ R} {f' : Y' ⟶ R'} {α : Y ⟶ Y'} {k : R ⟶ R'}
    (w : f ≫ k = α ≫ f') (hα : HigherCat.IsWeakEquivalence α)
    (hk : HigherCat.IsWeakEquivalence k) {N : ℕ} :
    LiftsFrom (hoPullback.snd f (𝟙 R)) N ↔ LiftsFrom (hoPullback.snd f' (𝟙 R')) N := by
  have := fibration_hoPullback_snd f (𝟙 R)
  have := fibration_hoPullback_snd f' (𝟙 R')
  let a := hoPullback.map (f := f) (g := 𝟙 R) (f' := f') (g' := 𝟙 R') α k k w (by simp)
  have e : hoPullback.lift (a := 𝟙 Y) (b := f) (f := f) (g := 𝟙 R) (by simp) ≫ a =
      α ≫ hoPullback.lift (a := 𝟙 Y') (b := f') (f := f') (g := 𝟙 R') (by simp) := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [a]
    · simp [a, w]
    · simp [a, hoPullback.lift_eq_mk, pathSpace.const_map, reassoc_of% w]
  exact liftsFrom_iff_of_isWeakEquivalence (a := a) (by simp [a])
    (HigherCat.IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id f)
      (e ▸ hα.comp (isWeakEquivalence_hoPullback_lift_id f'))) hk

/-- A Kan fibration fills the boundaries that the projection from its path fibration fills. -/
theorem liftsFrom_hoPullback_snd_iff_liftsFrom [SSet.KanComplex E] [SSet.KanComplex B] (p : E ⟶ B)
    [Fibration p] {N : ℕ} : LiftsFrom (hoPullback.snd p (𝟙 B)) N ↔ LiftsFrom p N := by
  have := fibration_hoPullback_snd p (𝟙 B)
  exact (liftsFrom_iff_of_isWeakEquivalence
    (a := hoPullback.lift (a := 𝟙 E) (b := p) (f := p) (g := 𝟙 B) (by simp)) (b := 𝟙 B)
    (by simp) (isWeakEquivalence_hoPullback_lift_id p) (isWeakEquivalence_of_isIso _)).symm

/-- **The homotopy fibres of a map with a homotopy retraction**: if `f ≫ g` is a weak equivalence
and the homotopy fibres of `g` fill the boundaries of dimension at least `N + 1`, those of `f`
fill the boundaries of dimension at least `N`. -/
theorem liftsFrom_hoPullback_snd_of_comp [SSet.KanComplex Y] [SSet.KanComplex R]
    [SSet.KanComplex P] (f : Y ⟶ R) (g : R ⟶ P) (h : HigherCat.IsWeakEquivalence (f ≫ g))
    {N : ℕ} (hg : LiftsFrom (hoPullback.snd g (𝟙 P)) (N + 1)) :
    LiftsFrom (hoPullback.snd f (𝟙 R)) N := by
  have := fibration_hoPullback_snd g (𝟙 P)
  have := kanComplex_hoPullback g (𝟙 P)
  let j : R ⟶ hoPullback g (𝟙 P) := hoPullback.lift (a := 𝟙 R) (b := g) (by simp)
  let R'' := pullback (hoPullback.snd g (𝟙 P)) (f ≫ g)
  let e : R'' ⟶ Y := pullback.snd _ _
  let k : R'' ⟶ hoPullback g (𝟙 P) := pullback.fst _ _
  have sq : IsPullback k e (hoPullback.snd g (𝟙 P)) (f ≫ g) := IsPullback.of_hasPullback _ _
  have : Fibration e := fibration_of_isPullback sq
  have : SSet.KanComplex R'' := isFibrant_of_fibration e
  let o : Y ⟶ R'' := pullback.lift (f ≫ j) (𝟙 Y) (by simp [j])
  have ho := LiftsFrom.hoPullback_snd_of_section (o := o) (e := e) (pullback.lift_snd _ _ _)
    (hg.of_isPullback sq)
  have hk : HigherCat.IsWeakEquivalence k := (Bridge.isWeakEquivalence_iff _).1
    (((Bridge.isWeakEquivalence_iff _).2 h).of_isPullback sq)
  rw [liftsFrom_hoPullback_snd_iff (f' := f ≫ j) (α := 𝟙 Y) (k := k)
    ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm) (isWeakEquivalence_of_isIso _) hk]
        at ho
  exact (liftsFrom_hoPullback_snd_iff (f := f) (α := 𝟙 Y) (k := j) (Category.id_comp _).symm
    (isWeakEquivalence_of_isIso _) (isWeakEquivalence_hoPullback_lift_id g)).2 ho

/-- A map from a Kan complex which fills the boundaries of dimension at least `N` to one which
fills those of dimension at least `N + 1` has homotopy fibres filling them from `N` on. -/
theorem liftsFrom_hoPullback_snd_of_fillers [SSet.KanComplex Y] [SSet.KanComplex R] (f : Y ⟶ R)
    {N : ℕ} (hY : ∀ n, N ≤ n → ∀ a : (∂Δ[n] : SSet.{u}) ⟶ Y, ∃ s, ∂Δ[n].ι ≫ s = a)
    (hR : ∀ n, N + 1 ≤ n → ∀ a : (∂Δ[n] : SSet.{u}) ⟶ R, ∃ s, ∂Δ[n].ι ≫ s = a) :
    LiftsFrom (hoPullback.snd f (𝟙 R)) N := by
  let K := pullback (terminal.from Y) (terminal.from R)
  let e : K ⟶ Y := pullback.fst _ _
  let q : K ⟶ R := pullback.snd _ _
  have sq : IsPullback e q (terminal.from Y) (terminal.from R) := IsPullback.of_hasPullback _ _
  have : Fibration e := fibration_of_isPullback sq.flip
  have : Fibration q := fibration_of_isPullback sq
  have : SSet.KanComplex K := isFibrant_of_fibration e
  let o : Y ⟶ K := pullback.lift (𝟙 Y) f (terminal.hom_ext _ _)
  have ho := LiftsFrom.hoPullback_snd_of_section (o := o) (e := e) (pullback.lift_fst _ _ _)
    (LiftsFrom.of_isPullback sq.flip (liftsFrom_terminal hR))
  have := fibration_hoPullback_snd o (𝟙 K)
  have := fibration_hoPullback_snd f (𝟙 R)
  have hcomp := ho.comp (LiftsFrom.of_isPullback sq (liftsFrom_terminal hY))
  let a : hoPullback o (𝟙 K) ⟶ hoPullback f (𝟙 R) :=
    hoPullback.map (𝟙 Y) q q ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm) (by simp)
  have hoq : o ≫ q = f := pullback.lift_snd _ _ _
  have e' : hoPullback.lift (a := 𝟙 Y) (b := o) (f := o) (g := 𝟙 K) (by simp) ≫ a =
      hoPullback.lift (a := 𝟙 Y) (b := f) (f := f) (g := 𝟙 R) (by simp) := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [a]
    · simp [a, hoq]
    · simp [a, reassoc_of% hoq, hoPullback.lift_eq_mk, pathSpace.const_map]
  exact (liftsFrom_iff_of_isWeakEquivalence (p := hoPullback.snd o (𝟙 K) ≫ q)
    (p' := hoPullback.snd f (𝟙 R)) (a := a) (b := 𝟙 R) (by simp [a])
    (HigherCat.IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id o)
      (e' ▸ isWeakEquivalence_hoPullback_lift_id f)) (isWeakEquivalence_of_isIso _)).1 hcomp

end FusionFieldTheory
