/-
Families of diffeomorphisms supported in one solid torus of a tube.
-/
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.Manifold3.SlamDunk.Move

/-!
# Moving one solid torus of a tube

A smooth family of invertible maps of `ℝ × ℂ` that respect the period of the circle coordinate
and are the identity far from the core gives a smooth family of diffeomorphisms of the manifold,
supported in one solid torus of a tube.

## Main definitions and results

* `Knot.IsSolidFamily R F`: the families of maps of the solid torus.
* `Knot.Tube.solidMove`: such a map as a map of the manifold.
* `Knot.Tube.exists_solidFamily`: the family of diffeomorphisms.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- A smooth family of maps of the solid torus `S¹ × ℂ`, written on `ℝ × ℂ`, which are the identity
outside the discs of radius `R`. -/
structure IsSolidFamily (R : ℝ) (F : ℝ → ℝ × ℂ → ℝ × ℂ) : Prop where
  /-- The family is smooth. -/
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => F p.1 p.2
  /-- It respects the period. -/
  add_period : ∀ s t z (k : ℤ), F s (t + k * (2 * Real.pi), z) =
    ((F s (t, z)).1 + k * (2 * Real.pi), (F s (t, z)).2)
  /-- It is supported near the core. -/
  of_lt : ∀ s t z, R < ‖z‖ → F s (t, z) = (t, z)

namespace IsSolidFamily

variable {R R' : ℝ} {F G : ℝ → ℝ × ℂ → ℝ × ℂ}

/-- The support may be taken larger. -/
theorem mono (h : IsSolidFamily R F) (hR : R ≤ R') : IsSolidFamily R' F :=
  ⟨h.contDiff, h.add_period, fun s t z hz => h.of_lt s t z (hR.trans_lt hz)⟩

/-- Composites of two families. -/
theorem comp (hG : IsSolidFamily R G) (hF : IsSolidFamily R F) :
    IsSolidFamily R fun s x => G s (F s x) where
  contDiff := hG.contDiff.comp (contDiff_fst.prodMk hF.contDiff)
  add_period s t z k := by rw [hF.add_period, hG.add_period]
  of_lt s t z hz := by rw [hF.of_lt s t z hz, hG.of_lt s t z hz]

/-- The times of a family may be changed. -/
theorem reparam (h : IsSolidFamily R F) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) :
    IsSolidFamily R fun s => F (u s) :=
  ⟨h.contDiff.comp ((hu.comp contDiff_fst).prodMk contDiff_snd), fun s => h.add_period (u s),
    fun s => h.of_lt (u s)⟩

end IsSolidFamily

namespace Tube

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {L : Link (𝓡 3) Y n}

open Classical in
/-- The map that applies `f` to the `j`-th solid torus and fixes all other points. -/
def solidMove (T : Tube L) (j : Fin n) (f : ℝ × ℂ → ℝ × ℂ) (y : Y) : Y :=
  if h : ∃ x, T j x = y then T j (f h.choose) else y

variable {R : ℝ} {F F' : ℝ → ℝ × ℂ → ℝ × ℂ}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The moved points. -/
theorem solidMove_apply (T : Tube L) (j : Fin n) (hF : IsSolidFamily R F) (s : ℝ) (x : ℝ × ℂ) :
    T.solidMove j (F s) (T j x) = T j (F s x) := by
  have h : ∃ x', T j x' = T j x := ⟨_, rfl⟩
  rw [solidMove, dif_pos h]
  obtain ⟨t, z⟩ := x
  obtain ⟨-, h2, k, h3⟩ := T.injective (s := h.choose.1) (w := h.choose.2) h.choose_spec
  have e : h.choose = (t + k * (2 * Real.pi), z) := Prod.ext
      (le_antisymm (sub_le_iff_le_add'.1 h3.le) (le_sub_iff_add_le'.1 h3.ge)) h2
  rw [e, hF.add_period]
  exact T.apply_add_int_mul j _ k _

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The points outside the moved discs are fixed. -/
theorem solidMove_of_forall_ne (T : Tube L) (j : Fin n) (hF : IsSolidFamily R F) (s : ℝ) {y : Y}
    (h : ∀ t z, ‖z‖ ≤ R → T j (t, z) ≠ y) : T.solidMove j (F s) y = y := by
  by_cases hy : ∃ x, T j x = y
  · obtain ⟨⟨t, z⟩, rfl⟩ := hy
    rw [solidMove_apply T j hF, hF.of_lt s t z (lt_of_not_ge fun hz => h t z hz rfl)]
  · exact dif_neg hy

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The other solid tori are fixed. -/
theorem solidMove_of_ne (T : Tube L) {j l : Fin n} (hF : IsSolidFamily R F) (s : ℝ) (hl : l ≠ j)
    (x : ℝ × ℂ) : T.solidMove j (F s) (T l x) = T l x :=
  solidMove_of_forall_ne T j hF s fun t _ _ e =>
    hl (T.injective (s := t) (t := x.1) (w' := x.2) e).1.symm

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The identity of the solid torus gives that of the manifold. -/
theorem solidMove_of_forall_eq (T : Tube L) (j : Fin n) (hF : IsSolidFamily R F) {s : ℝ}
    (hs : ∀ x, F s x = x) (y : Y) : T.solidMove j (F s) y = y := by
  by_cases hy : ∃ x, T j x = y
  · obtain ⟨x, rfl⟩ := hy
    exact (solidMove_apply T j hF s x).trans (congrArg (T j) (hs x))
  · exact dif_neg hy

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The maps of the manifold form a smooth family. -/
theorem contMDiff_solidMove (T : Tube L) (j : Fin n) (hF : IsSolidFamily R F) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => T.solidMove j (F p.1) p.2 := by
  rintro ⟨s, y⟩
  by_cases hy : ∃ t z, ‖z‖ ≤ R ∧ T j (t, z) = y
  · obtain ⟨t, z, -, rfl⟩ := hy
    obtain ⟨g, hg0, hg, hgr⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      (T.contMDiff_self j (t, z)) (T.mfderiv_self_bijective j (t, z))
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
        (fun p : ℝ × Y => (p.1, g p.2)) (s, T j (t, z)) :=
      contMDiffAt_fst.prodMk_space (hg.comp (s, T j (t, z)) contMDiffAt_snd)
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun p : ℝ × Y => T j (F p.1 (g p.2))) (s, T j (t, z)) :=
      ((T.contMDiff_self j).comp hF.contDiff.contMDiff).contMDiffAt.comp _ h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hgr] with p hp
    conv_lhs => rw [← hp]
    exact solidMove_apply T j hF p.1 (g p.2)
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually ((T.isClosed_image_disc j R).isOpen_compl.mem_nhds
      hy)] with p hp
    exact solidMove_of_forall_ne T j hF p.1 fun t z hz h => hp ⟨t, z, hz, h⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- **Moving one solid torus.**  Two families of maps of the solid torus inverse to each other give
a smooth family of diffeomorphisms of the manifold, whose inverses form a smooth family too. -/
theorem exists_solidFamily (T : Tube L) (j : Fin n) (hF : IsSolidFamily R F)
    (hF' : IsSolidFamily R F') (h : ∀ s x, F' s (F s x) = x) (h' : ∀ s x, F s (F' s x) = x) :
    ∃ Ψ : ℝ → Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × Y => Ψ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × Y => (Ψ p.1).symm p.2) ∧
      ∀ s y, Ψ s y = T.solidMove j (F s) y := by
  have hinv : ∀ {G G' : ℝ → ℝ × ℂ → ℝ × ℂ}, IsSolidFamily R G → IsSolidFamily R G' →
      (∀ s x, G' s (G s x) = x) → ∀ s y, T.solidMove j (G' s) (T.solidMove j (G s) y) = y := by
    intro G G' hG hG' hGG s y
    by_cases hy : ∃ x, T j x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [solidMove_apply T j hG, solidMove_apply T j hG', hGG]
    · have h : ∀ t z, ‖z‖ ≤ R → T j (t, z) ≠ y := fun t z _ e => hy ⟨_, e⟩
      rw [solidMove_of_forall_ne T j hG s h, solidMove_of_forall_ne T j hG' s h]
  have hsm : ∀ {G : ℝ → ℝ × ℂ → ℝ × ℂ}, IsSolidFamily R G → ∀ s,
      ContMDiff (𝓡 3) (𝓡 3) ∞ (T.solidMove j (G s)) := fun hG s =>
    (T.contMDiff_solidMove j hG).comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨fun s =>
    { toFun := T.solidMove j (F s)
      invFun := T.solidMove j (F' s)
      left_inv := hinv hF hF' h s
      right_inv := hinv hF' hF h' s
      contMDiff_toFun := hsm hF s
      contMDiff_invFun := hsm hF' s }, T.contMDiff_solidMove j hF, T.contMDiff_solidMove j hF',
    fun _ _ => rfl⟩

end Tube

end Knot

end
