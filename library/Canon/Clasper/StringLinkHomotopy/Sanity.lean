/-
Tests of `Clasper.StringLink.IsHomotopicallyTrivial`: the loops traced in the surface by the
arcs, the standard notion of homotopy of paths, string links in the thickened disc, sphere and
plane as examples, a string link running around the thickened torus as a non-example, and the
trivial string link.
-/
import Canon.Clasper.StringLinkHomotopy
import Canon.Clasper.TrivialStringLink.Sanity
import Canon.Lemmas.Clasper.TorusTurn
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Manifold.Models.ClosedBall

namespace Clasper.StringLinkHomotopySanity

open scoped Manifold ContDiff
open Set Clasper.StringLinkSanity Clasper.TrivialStringLinkSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-! ### The loops traced in the surface -/

/-- The point of the interval between `a` and `b` at the fraction `s`. -/
noncomputable def mix (s a b : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((1 - (s : ℝ)) * a + s * b)

theorem continuous_mix : Continuous fun p : unitInterval × unitInterval × unitInterval =>
    mix p.1 p.2.1 p.2.2 :=
  continuous_projIcc.comp (by fun_prop)

theorem mix_zero (a b : unitInterval) : mix 0 a b = a := by
  unfold mix
  have : (1 - ((0 : unitInterval) : ℝ)) * a + ((0 : unitInterval) : ℝ) * b = a := by simp
  rw [this]
  exact Set.projIcc_val zero_le_one a

theorem mix_one (a b : unitInterval) : mix 1 a b = b := by
  unfold mix
  have : (1 - ((1 : unitInterval) : ℝ)) * a + ((1 : unitInterval) : ℝ) * b = b := by simp
  rw [this]
  exact Set.projIcc_val zero_le_one b

theorem mix_self (s a : unitInterval) : mix s a a = a := by
  unfold mix
  have : (1 - (s : ℝ)) * a + s * a = a := by ring
  rw [this]
  exact Set.projIcc_val zero_le_one a

/-- A string link is homotopically trivial exactly when the loops traced in the surface by its
arcs are null-homotopic: the `i`-th arc, projected to `S`, is a loop based at `x i`, and the
string link is homotopically trivial if and only if each of these loops can be contracted to the
constant loop with its base point fixed.  The heights play no role. -/
theorem isHomotopicallyTrivial_iff_fst {x : Fin n → S} (γ : StringLink I x) :
    γ.IsHomotopicallyTrivial ↔
      ∀ i, ∃ G : unitInterval × unitInterval → S, Continuous G ∧
        (∀ t, G (0, t) = (γ.arc i t).1) ∧ (∀ t, G (1, t) = x i) ∧
        ∀ s, G (s, 0) = x i ∧ G (s, 1) = x i := by
  constructor
  · intro h i
    obtain ⟨F, hF, h0, h1, hs⟩ := h i
    exact ⟨fun p => (F p).1, continuous_fst.comp hF, fun t => congrArg Prod.fst (h0 t),
      fun t => congrArg Prod.fst (h1 t),
      fun s => ⟨congrArg Prod.fst (hs s).1, congrArg Prod.fst (hs s).2⟩⟩
  · intro h i
    obtain ⟨G, hG, h0, h1, hs⟩ := h i
    have hh : Continuous fun t => (γ.arc i t).2 :=
      continuous_snd.comp (γ.arc_contMDiff i).continuous
    refine ⟨fun p => (G p, mix p.1 (γ.arc i p.2).2 p.2), hG.prodMk ?_, fun t => ?_, fun t => ?_,
      fun s => ⟨?_, ?_⟩⟩
    · exact continuous_mix.comp
        (continuous_fst.prodMk ((hh.comp continuous_snd).prodMk continuous_snd))
    · exact Prod.ext (h0 t) (mix_zero _ _)
    · exact Prod.ext (h1 t) (mix_one _ _)
    · refine Prod.ext (hs s).1 ?_
      show mix s (γ.arc i 0).2 0 = 0
      rw [stringLink_arc_zero γ i]
      exact mix_self s 0
    · refine Prod.ext (hs s).2 ?_
      show mix s (γ.arc i 1).2 1 = 1
      rw [stringLink_arc_one γ i]
      exact mix_self s 1

/-- The standard notion: a string link is homotopically trivial exactly when each of its arcs,
as a path from `(x i, 0)` to `(x i, 1)` in the thickened surface, is homotopic in the sense of
Mathlib to the vertical path `t ↦ (x i, t)`. -/
theorem isHomotopicallyTrivial_iff_homotopic {x : Fin n → S} (γ : StringLink I x) :
    γ.IsHomotopicallyTrivial ↔
      ∀ i, Path.Homotopic
        (⟨⟨γ.arc i, (γ.arc_contMDiff i).continuous⟩, stringLink_arc_zero γ i,
          stringLink_arc_one γ i⟩ : Path (x i, (0 : unitInterval)) (x i, (1 : unitInterval)))
        ⟨⟨fun t => (x i, t), by fun_prop⟩, rfl, rfl⟩ := by
  constructor
  · intro h i
    obtain ⟨F, hF, h0, h1, hs⟩ := h i
    refine ⟨⟨⟨⟨F, hF⟩, fun t => h0 t, fun t => h1 t⟩, ?_⟩⟩
    rintro s t (rfl | rfl)
    · exact ((hs s).1).trans (stringLink_arc_zero γ i).symm
    · exact ((hs s).2).trans (stringLink_arc_one γ i).symm
  · intro h i
    obtain ⟨F⟩ := h i
    exact ⟨F, F.continuous, fun t => F.apply_zero t, fun t => F.apply_one t,
      fun s => ⟨F.source s, F.target s⟩⟩

/-! ### Examples -/

/-- A trivial string link is homotopically trivial. -/
theorem isHomotopicallyTrivial_of_isTrivial {x : Fin n → S} {γ : StringLink I x}
    (h : γ.IsTrivial) : γ.IsHomotopicallyTrivial :=
  (isHomotopicallyTrivial_iff_fst γ).2 fun i =>
    ⟨fun _ => x i, continuous_const, fun t => ((isTrivial_iff_fst γ).1 h i t).symm, fun _ => rfl,
      fun _ => ⟨rfl, rfl⟩⟩

/-- Over a simply connected surface every string link is homotopically trivial. -/
theorem isHomotopicallyTrivial_of_simplyConnected [SimplyConnectedSpace S] {x : Fin n → S}
    (γ : StringLink I x) : γ.IsHomotopicallyTrivial := by
  refine (isHomotopicallyTrivial_iff_fst γ).2 fun i => ?_
  let p : Path (x i) (x i) :=
    ⟨⟨fun t => (γ.arc i t).1, continuous_fst.comp (γ.arc_contMDiff i).continuous⟩,
      by show (γ.arc i 0).1 = x i; rw [stringLink_arc_zero γ i],
      by show (γ.arc i 1).1 = x i; rw [stringLink_arc_one γ i]⟩
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl (x i))
  exact ⟨F, F.continuous, fun t => F.apply_zero t, fun t => F.apply_one t,
    fun s => ⟨F.source s, F.target s⟩⟩

/-- Every string link in the thickened disc is homotopically trivial. -/
theorem isHomotopicallyTrivial_closedBall {x : Fin n → Manifold.ClosedBall 2}
    (γ : StringLink (𝓡∂ 2) x) : γ.IsHomotopicallyTrivial := by
  have : ContractibleSpace (Manifold.ClosedBall 2) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, by simp⟩
  exact isHomotopicallyTrivial_of_simplyConnected γ

/-- Every string link in the thickened sphere is homotopically trivial. -/
theorem isHomotopicallyTrivial_sphere
    {x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (γ : StringLink (𝓡 2) x) :
    γ.IsHomotopicallyTrivial := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact isHomotopicallyTrivial_of_simplyConnected γ

/-- Homotopically trivial pure braids: in the thickened plane the braid in which the points `-1`
and `1` make `m` full turns about the origin is homotopically trivial, although for `m = 1` it
is not the trivial string link. -/
theorem isHomotopicallyTrivial_turnBraid (m : ℤ) :
    StringLink.IsHomotopicallyTrivial (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid m) ∧
      ¬ StringLink.IsTrivial (I := 𝓘(ℝ, ℂ)) (x := basePoints) (turnBraid 1) :=
  ⟨isHomotopicallyTrivial_of_simplyConnected _, not_isTrivial_turnBraid_one⟩

/-- A string link on no strings is homotopically trivial. -/
theorem isHomotopicallyTrivial_zero (x : Fin 0 → S) (γ : StringLink I x) :
    γ.IsHomotopicallyTrivial :=
  fun i => i.elim0

/-! ### A non-example -/

/-- In the thickened torus the string link over the point `(1, 1)` that runs `m` times around
the first circle is homotopically trivial only for `m = 0`. -/
theorem isHomotopicallyTrivial_torusTurn_iff (m : ℤ) :
    StringLink.IsHomotopicallyTrivial (I := (𝓡 1).prod (𝓡 1))
      (x := fun _ : Fin 1 => ((1 : Circle), (1 : Circle))) (torusTurn m) ↔ m = 0 := by
  constructor
  · intro h
    obtain ⟨F, hF, h0, h1, hs⟩ := h 0
    refine eq_zero_of_circle_homotopy (G := fun p => (F p).1.1)
      (continuous_fst.comp (continuous_fst.comp hF)) (fun t => ?_) (fun t => ?_) (fun s => ⟨?_, ?_⟩)
    · show (F (0, t)).1.1 = _
      rw [h0 t, torusTurn_arc]
    · show (F (1, t)).1.1 = _
      rw [h1 t]
    · show (F (s, 0)).1.1 = _
      rw [(hs s).1]
    · show (F (s, 1)).1.1 = _
      rw [(hs s).2]
  · rintro rfl
    refine isHomotopicallyTrivial_of_isTrivial ((isTrivial_iff_fst _).2 fun i t => ?_)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show ((torusTurn 0).arc 0 t).1 = _
    rw [torusTurn_arc]
    simp

end Clasper.StringLinkHomotopySanity
