import Canon.CategoryTheory.Omega.Cell.StrictRealization
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.CubeComplex
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.TwoArrows
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The realizations of two composable arrows

The interval `[-1, 1]` with the vertices `-1`, `0` and `1` is a strict realization of two composable
arrows, and every strict realization of them is homeomorphic to it. So the circle is none.

## Main definitions

* `ComplementaryLemmas.OmegaCat.intervalRealization`

## Main results

* `ComplementaryLemmas.OmegaCat.nonempty_homeomorph_interval`
* `ComplementaryLemmas.OmegaCat.isEmpty_homeomorph_circle`
-/

universe u t

open Metric Set Topology CategoryTheory

namespace ComplementaryLemmas

/-- A map from the point follows an object exactly if it is the chosen point of this object. -/
theorem Follows.exists_eq {C : Type u} {X : Type t} {S : OmegaStructure C} {E : ℕ → Type*}
    {cell : ∀ n, E n → C} {glob : ∀ n, E n → (Fin n → ℝ) → X} {n : ℕ} {f : (Fin n → ℝ) → X} {a : C}
    (h : Follows S cell glob f a) (hn : n = 0) :
    ∃ e : E 0, cell 0 e = a ∧ ∀ (s : Fin n → ℝ) (t : Fin 0 → ℝ), f s = glob 0 e t := by
  induction h using Follows.induction with
  | atom e =>
    subst hn
    exact ⟨e, rfl, fun s t => congrArg _ (Subsingleton.elim s t)⟩
  | unit hf ih => exact absurd hn (Nat.succ_ne_zero _)
  | comp j hf hg hab hfg => subst hn; exact j.elim0
  | reparam hf φ hφ hg hgf ih =>
    subst hn
    obtain ⟨e, he, h⟩ := ih rfl
    refine ⟨e, he, fun s t => (hgf s ?_).trans (h _ t)⟩
    rw [Subsingleton.elim s 0]
    exact mem_closedBall_self zero_le_one

namespace OmegaCat

/-- The cells of the interval `[-1, 1]`, with parameters in `[-1, 1]`. -/
noncomputable def arrowPoint : TriCell.{0} → ℝ → ℝ
  | .v0, _ => -1
  | .v2, _ => 1
  | .fst, s => (s - 1) / 2
  | .snd, s => (1 + s) / 2
  | _, _ => 0

/-- The cells lie in the interval. -/
theorem arrowPoint_mem (a : TriCell.{0}) {s : ℝ} (hs : |s| ≤ 1) :
    arrowPoint a s ∈ Icc (-1 : ℝ) 1 := by
  have hs' := abs_le.1 hs
  cases a <;> refine ⟨?_, ?_⟩ <;> simp only [arrowPoint] <;> linarith

/-- The cells depend continuously on the parameter. -/
theorem continuous_arrowPoint (a : TriCell.{0}) : Continuous fun s => arrowPoint a s := by
  cases a <;> simp only [arrowPoint] <;> fun_prop

/-- The points of an arrow determine their parameters. -/
theorem injective_arrowPoint (e : TwoGen.{0} 1) : Function.Injective (arrowPoint e.1) := by
  obtain ⟨a, h₁, h, h₂, h₃⟩ := e
  intro s t hst
  cases a <;> simp only [arrowPoint] at hst
  exacts [absurd h (by decide), absurd h (by decide), absurd h (by decide), by linarith,
    by linarith, absurd rfl h₂, absurd rfl h₁, absurd rfl h₃]

/-- The characteristic maps of the interval. -/
noncomputable def arrowMap (n : ℕ) (e : TwoGen.{0} n) (x : Fin n → ℝ) : Icc (-1 : ℝ) 1 :=
  ⟨arrowPoint e.1 (coord x 0), arrowPoint_mem _ (abs_coord_le x 0)⟩

/-- The cell of the interval that contains a given point inside. -/
noncomputable def arrowLocate (p : ℝ) : TriCell.{0} :=
  if p = -1 then .v0 else if p = 1 then .v2 else if p = 0 then .v1 else if p < 0 then .fst else .snd

/-- An inner point of a cell lies in no other cell. -/
theorem arrowLocate_arrowPoint (a : TriCell.{0}) (ha : a ≠ .path ∧ a ≠ .long ∧ a ≠ .face) {s : ℝ}
    (hs : |s| < 1) : arrowLocate (arrowPoint a s) = a := by
  have hs' := abs_lt.1 hs
  cases a
  · simp [arrowLocate, arrowPoint]
  · simp [arrowLocate, arrowPoint]
  · simp [arrowLocate, arrowPoint]; norm_num
  · have h₁ : (s - 1) / 2 ≠ -1 := by linarith
    have h₂ : (s - 1) / 2 ≠ 1 := by linarith
    have h₃ : (s - 1) / 2 ≠ 0 := by linarith
    have h₄ : (s - 1) / 2 < 0 := by linarith
    simp only [arrowLocate, arrowPoint, h₁, h₂, h₃, h₄, if_false, if_true]
  · have h₁ : (1 + s) / 2 ≠ -1 := by linarith
    have h₂ : (1 + s) / 2 ≠ 1 := by linarith
    have h₃ : (1 + s) / 2 ≠ 0 := by linarith
    have h₄ : ¬ (1 + s) / 2 < 0 := by linarith
    simp only [arrowLocate, arrowPoint, h₁, h₂, h₃, h₄, if_false]
  · exact absurd rfl ha.2.1
  · exact absurd rfl ha.1
  · exact absurd rfl ha.2.2

/-- The dimension of a generating cell of two composable arrows is `0` or `1`. -/
theorem twoGen_le {n : ℕ} (e : TwoGen.{0} n) : n ≤ 1 := by
  obtain ⟨a, h₁, rfl, h₂⟩ := e
  exact (by decide : ∀ a : TriCell.{0}, a ≠ .path → a ≠ .long ∧ a ≠ .face → a.dim ≤ 1) a h₁ h₂

/-- The source and the target of an arrow, as vertices. -/
theorem exists_twoGen_bdry (e : TwoGen.{0} 1) :
    (∃ v : TwoGen.{0} 0, v.1 = TriCell.src 0 e.1 ∧ ∀ s, arrowPoint v.1 s = arrowPoint e.1 (-1)) ∧
      ∃ v : TwoGen.{0} 0, v.1 = TriCell.tgt 0 e.1 ∧ ∀ s, arrowPoint v.1 s = arrowPoint e.1 1 := by
  obtain ⟨a, h₁, h, h₂, h₃⟩ := e
  cases a
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨⟨⟨.v0, nofun, rfl, nofun, nofun⟩, rfl, fun _ => by norm_num [arrowPoint]⟩,
      ⟨.v1, nofun, rfl, nofun, nofun⟩, rfl, fun _ => by norm_num [arrowPoint]⟩
  · exact ⟨⟨⟨.v1, nofun, rfl, nofun, nofun⟩, rfl, fun _ => by norm_num [arrowPoint]⟩,
      ⟨.v2, nofun, rfl, nofun, nofun⟩, rfl, fun _ => by norm_num [arrowPoint]⟩
  · exact absurd rfl h₂
  · exact absurd rfl h₁
  · exact absurd rfl h₃

/-- A boundary point of the cube of dimension `1` is one of its two ends. -/
theorem eq_snoc_of_mem_sphere {s : Fin (0 + 1) → ℝ} (hs : s ∈ sphere 0 1) :
    s = Fin.snoc (0 : Fin 0 → ℝ) (-1) ∨ s = Fin.snoc (0 : Fin 0 → ℝ) 1 := by
  obtain ⟨i, hi⟩ := exists_abs_eq_one hs
  have e (r : ℝ) (hr : s i = r) : s = Fin.snoc (0 : Fin 0 → ℝ) r := funext fun j => by
    rw [Fin.fin_one_eq_zero j, ← hr, Fin.fin_one_eq_zero i]
    exact (Fin.snoc_last (α := fun _ => ℝ) _ _).symm
  exact (eq_or_eq_neg_of_abs_eq hi).symm.imp (e _) (e _)

/-- The ends of an arrow in the interval. -/
theorem arrowMap_snoc (e : TwoGen.{0} (0 + 1)) {r : ℝ} (hr : |r| ≤ 1) (t : Fin 0 → ℝ) :
    (arrowMap (0 + 1) e (Fin.snoc t r)).1 = arrowPoint e.1 r := by
  have hr' := abs_le.1 hr
  refine congrArg (arrowPoint e.1) ((coord_snoc t r).2.trans ?_)
  rw [min_eq_left hr'.2, max_eq_right hr'.1]

/-- The ends of an arrow in the interval are vertices. -/
theorem exists_arrowMap_eq (e : TwoGen.{0} (0 + 1)) :
    (∃ v : TwoGen.{0} 0, v.1 = TriCell.src 0 e.1 ∧
        ∀ t t', arrowMap (0 + 1) e (Fin.snoc t (-1)) = arrowMap 0 v t') ∧
      ∃ v : TwoGen.{0} 0, v.1 = TriCell.tgt 0 e.1 ∧
        ∀ t t', arrowMap (0 + 1) e (Fin.snoc t 1) = arrowMap 0 v t' := by
  obtain ⟨⟨v, hv, hv'⟩, w, hw, hw'⟩ := exists_twoGen_bdry e
  exact ⟨⟨v, hv, fun t t' => Subtype.ext ((arrowMap_snoc e (by norm_num) t).trans (hv' _).symm)⟩,
    w, hw, fun t t' => Subtype.ext ((arrowMap_snoc e (by norm_num) t).trans (hw' _).symm)⟩

/-- The interval is made of cubes. -/
theorem isCubeComplex_arrowMap : IsCubeComplex arrowMap where
  eventually_isEmpty := Filter.eventually_atTop.2 ⟨2, fun n hn => ⟨fun e => by
    have := twoGen_le e
    omega⟩⟩
  finite n := Subtype.finite
  continuousOn n e := (Continuous.subtype_mk
    ((continuous_arrowPoint e.1).comp (continuous_coord 0)) _).continuousOn
  eq_of_eq {n m} e e' s hs t ht h := by
    have h' : arrowPoint e.1 (coord s 0) = arrowPoint e'.1 (coord t 0) := congrArg Subtype.val h
    have he : e.1 = e'.1 := by
      rw [← arrowLocate_arrowPoint e.1 ⟨e.2.1, e.2.2.2⟩ (abs_coord_lt hs 0), h',
        arrowLocate_arrowPoint e'.1 ⟨e'.2.1, e'.2.2.2⟩ (abs_coord_lt ht 0)]
    obtain rfl : n = m := by rw [← e.2.2.1, he, e'.2.2.1]
    obtain rfl : e = e' := Subtype.ext he
    have hst : s = t := by
      funext i
      have hn := twoGen_le e
      obtain ⟨i, hi⟩ := i
      obtain rfl : n = 1 := by omega
      obtain rfl : i = 0 := by omega
      rw [← coord_of_mem (ball_subset_closedBall hs) ⟨0, hi⟩,
        ← coord_of_mem (ball_subset_closedBall ht) ⟨0, hi⟩]
      exact injective_arrowPoint e h'
    rw [hst]
  boundary n e s hs := by
    obtain ⟨i, -⟩ := exists_abs_eq_one hs
    obtain rfl : n = 0 + 1 := by have := twoGen_le e; have := i.2; omega
    obtain ⟨⟨v, -, hv⟩, w, -, hw⟩ := exists_arrowMap_eq e
    have h0 : (0 : Fin 0 → ℝ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
    obtain rfl | rfl := eq_snoc_of_mem_sphere hs
    exacts [⟨0, Nat.one_pos, v, 0, h0, (hv _ _).symm⟩, ⟨0, Nat.one_pos, w, 0, h0, (hw _ _).symm⟩]
  cover p := by
    obtain ⟨p, h₁, h₂⟩ := p
    have key (e : TwoGen.{0} 1) {s : ℝ} (hs : |s| ≤ 1) (h : arrowPoint e.1 s = p) :
        ∃ n, ∃ e : TwoGen.{0} n, (⟨p, h₁, h₂⟩ : Icc (-1 : ℝ) 1) ∈ arrowMap n e '' closedBall 0 1 :=
      ⟨1, e, fun _ => s, mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => hs), Subtype.ext (Eq.trans (by
          have hs' := abs_le.1 hs
          change arrowPoint e.1 (max (-1) (min s 1)) = arrowPoint e.1 s
          rw [min_eq_left hs'.2, max_eq_right hs'.1]) h)⟩
    obtain h | h := le_total p 0
    · exact key ⟨.fst, nofun, rfl, nofun, nofun⟩ (s := 2 * p + 1)
        (abs_le.2 ⟨by linarith, by linarith⟩) (by simp only [arrowPoint]; ring)
    · exact key ⟨.snd, nofun, rfl, nofun, nofun⟩ (s := 2 * p - 1)
        (abs_le.2 ⟨by linarith, by linarith⟩) (by simp only [arrowPoint]; ring)

/-- The maps of cubes to the interval are globes. -/
theorem isGlobe_arrowMap (n : ℕ) (e : TwoGen.{0} n) : IsGlobe (arrowMap n e) := by
  rintro ⟨i, hi⟩ s - t - - hst
  have hn := twoGen_le e
  refine congrArg (arrowMap n e) (funext fun j => hst j ?_)
  exact Fin.le_def.2 (by change j.1 ≤ i; omega)

/-- The ends of an arrow in the interval follow its source and its target. -/
theorem follows_arrowMap (n : ℕ) (e : TwoGen.{0} (n + 1)) :
    Follows twoArrows.str twoArrowsCell arrowMap
        (fun t => arrowMap (n + 1) e (Fin.snoc t (-1))) (twoArrows.str.src n (twoArrowsCell _ e)) ∧
      Follows twoArrows.str twoArrowsCell arrowMap
        (fun t => arrowMap (n + 1) e (Fin.snoc t 1)) (twoArrows.str.tgt n (twoArrowsCell _ e)) := by
  obtain rfl : n = 0 := by have := twoGen_le e; omega
  have key {f : (Fin 0 → ℝ) → Icc (-1 : ℝ) 1} {a : twoArrows.{0}.carrier} (v : TwoGen.{0} 0)
      (hv : v.1 = a.1) (hf : ∀ t t', f t = arrowMap 0 v t') :
      Follows twoArrows.str twoArrowsCell arrowMap f a := by
    rw [show a = twoArrowsCell 0 v from Subtype.ext hv.symm, funext fun t => hf t t]
    exact Follows.atom v
  obtain ⟨⟨v, hv, hv'⟩, w, hw, hw'⟩ := exists_arrowMap_eq e
  exact ⟨key v hv hv', key w hw hw'⟩

/-- **The interval is a strict realization of two composable arrows.** -/
noncomputable def intervalRealization :
    CategoryTheory.Polygraph.StrictRealization isFreeOn_twoArrows.{0}.cellComplex where
  space := TopCat.of (Icc (-1 : ℝ) 1)
  t2Space := inferInstanceAs (T2Space (Icc (-1 : ℝ) 1))
  cwComplex := isCubeComplex_arrowMap.cwComplex
  atomEquiv n := Equiv.refl (TwoGen n)
  isGlobe := isGlobe_arrowMap
  follows_src n e := by
    have h : CategoryTheory.Polygraph.atomCell isFreeOn_twoArrows.{0}.cellComplex = twoArrowsCell :=
      funext₂ isFreeOn_twoArrows.atomCell_cellComplex
    rw [h]
    exact (follows_arrowMap n e).1
  follows_tgt n e := by
    have h : CategoryTheory.Polygraph.atomCell isFreeOn_twoArrows.{0}.cellComplex = twoArrowsCell :=
      funext₂ isFreeOn_twoArrows.atomCell_cellComplex
    rw [h]
    exact (follows_arrowMap n e).2

/-- **Every strict realization of two composable arrows is an interval.** -/
theorem nonempty_homeomorph_interval (R :
    CategoryTheory.Polygraph.StrictRealization.{0, 0, t} isFreeOn_twoArrows.{0}.cellComplex) :
    Nonempty (Icc (-1 : ℝ) 1 ≃ₜ R.space) := by
  have h : CategoryTheory.Polygraph.atomCell isFreeOn_twoArrows.{0}.cellComplex = twoArrowsCell :=
    funext₂ isFreeOn_twoArrows.atomCell_cellComplex
  let := R.t2Space
  let := R.cwComplex
  refine isCubeComplex_arrowMap.nonempty_homeomorph R.atomEquiv fun n e s hs => ?_
  obtain ⟨i, -⟩ := exists_abs_eq_one hs
  obtain rfl : n = 0 + 1 := by have := twoGen_le e; have := i.2; omega
  have h0 : (0 : Fin 0 → ℝ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  obtain ⟨⟨v, hv, hv'⟩, w, hw, hw'⟩ := exists_arrowMap_eq e
  have h₁ := R.follows_src 0 e
  have h₂ := R.follows_tgt 0 e
  rw [h] at h₁ h₂
  obtain ⟨v₁, hv₁, h₁⟩ := h₁.exists_eq rfl
  obtain ⟨w₁, hw₁, h₂⟩ := h₂.exists_eq rfl
  obtain rfl : v = v₁ := Subtype.ext (hv.trans (congrArg Subtype.val hv₁).symm)
  obtain rfl : w = w₁ := Subtype.ext (hw.trans (congrArg Subtype.val hw₁).symm)
  obtain rfl | rfl := eq_snoc_of_mem_sphere hs
  exacts [⟨0, Nat.one_pos, v, 0, h0, hv' _ _, h₁ _ _⟩, ⟨0, Nat.one_pos, w, 0, h0, hw' _ _, h₂ _ _⟩]

/-- **The circle is no strict realization of two composable arrows.** -/
theorem isEmpty_homeomorph_circle (R :
    CategoryTheory.Polygraph.StrictRealization.{0, 0, t} isFreeOn_twoArrows.{0}.cellComplex) :
    IsEmpty (R.space ≃ₜ Circle) := by
  refine ⟨fun g => ?_⟩
  obtain ⟨h⟩ := nonempty_homeomorph_interval R
  let f := g.symm.trans h.symm
  have hf : Continuous fun z => (f z).1 := continuous_subtype_val.comp f.continuous
  have h₁ := (Circle.isPathConnected_compl_singleton
    (f.symm ⟨0, by norm_num⟩)).isConnected.isPreconnected.image _ hf.continuousOn
  have key {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) (hp' : p ≠ 0) :
      p ∈ (fun z => (f z).1) '' {f.symm ⟨0, by norm_num⟩}ᶜ :=
    ⟨f.symm ⟨p, hp⟩, fun h => hp' (congrArg Subtype.val (f.symm.injective h)),
      congrArg Subtype.val (f.apply_symm_apply _)⟩
  obtain ⟨z, hz, hz'⟩ := h₁.ordConnected.out (key (p := -1) (by norm_num) (by norm_num))
    (key (p := 1) (by norm_num) one_ne_zero) (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
  exact hz (f.injective ((Subtype.ext hz').trans (f.apply_symm_apply _).symm))

end OmegaCat

end ComplementaryLemmas
