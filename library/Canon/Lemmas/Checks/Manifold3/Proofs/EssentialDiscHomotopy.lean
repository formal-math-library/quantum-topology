/-
Essential discs and homotopies.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.HierarchySurfaces
import Canon.Lemmas.Manifold3.EmbeddedDisc
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Manifold3.EssentialDisc

/-!
# Essential discs and homotopies

A surface that is properly embedded in a 3-manifold is essential when no homotopy that fixes its
boundary carries it into the boundary of the manifold and its fundamental group injects.  In an
irreducible manifold the discs with the first property, the only one that matters for them, are
those of `Manifold3.IsEssentialDisc`: the discs whose boundary circle bounds no disc in the boundary
of the manifold.

## Main results

* `Checks.EssentialDisc.isEssentialDisc_iff_forall_homotopicRel`: the two properties agree.
-/

open Set Metric Topology TopManifold Manifold3
open scoped unitInterval

namespace Checks.EssentialDisc

variable {M : Type} [TopologicalSpace M] {f : C(closedBall (0 : ℂ) 1, M)}

/-- The points of a properly embedded disc on the boundary of the manifold are those of its
boundary circle. -/
lemma apply_mem_boundary_iff (hf : IsEmbedding f) (hD : IsProperSubmanifold 3 2 (range f))
    (z : closedBall (0 : ℂ) 1) : f z ∈ boundary 3 M ↔ ‖(z : ℂ)‖ = 1 := by
  rw [← hD.mem_boundary_subtype_iff ⟨f z, mem_range_self z⟩, boundary_range_closedBall hf]
  exact hf.injective.mem_set_image

/-- A disc that moves into the boundary with its boundary circle in the boundary is homotopic,
relative to that circle, to a map into the boundary. -/
lemma exists_homotopicRel_of_isIsotopicIntoBoundary (hf : IsEmbedding f)
    (hD : IsProperSubmanifold 3 2 (range f)) (h : IsIsotopicIntoBoundary (range f)) :
    ∃ g : C(closedBall (0 : ℂ) 1, M),
      f.HomotopicRel g {z | ‖(z : ℂ)‖ = 1} ∧ range g ⊆ boundary 3 M := by
  obtain ⟨k, hk, -, hk0, hk1, hkb⟩ := h
  have hz : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  let r : I × closedBall (0 : ℂ) 1 → ℝ := fun p => max (1 - (p.1 : ℝ) / 2) ‖(p.2 : ℂ)‖
  have hr : ∀ p, 0 < r p := fun p => lt_max_of_lt_left (by linarith [p.1.2.2])
  have hrc : Continuous r := by fun_prop
  let a : I × closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun p =>
    ⟨(p.2 : ℂ) / r p, mem_closedBall_zero_iff.2 (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr p).le]
      exact div_le_one_of_le₀ (le_max_right _ _) (hr p).le)⟩
  have ha : Continuous a := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_snd).div (Complex.continuous_ofReal.comp hrc)
      fun p => Complex.ofReal_ne_zero.2 (hr p).ne') _
  let s : I × closedBall (0 : ℂ) 1 → I := fun p =>
    ⟨min (p.1 : ℝ) (2 * (1 - ‖(p.2 : ℂ)‖)), le_min p.1.2.1 (by linarith [hz p.2]),
      (min_le_left _ _).trans p.1.2.2⟩
  have hs : Continuous s := Continuous.subtype_mk (by fun_prop) _
  let H : C(I × closedBall (0 : ℂ) 1, M) :=
    ⟨fun p => k (⟨f (a p), mem_range_self _⟩, s p),
      hk.comp (((f.continuous.comp ha).subtype_mk _).prodMk hs)⟩
  have hH0 : ∀ p : I × closedBall (0 : ℂ) 1, p.1 = 0 ∨ ‖(p.2 : ℂ)‖ = 1 → H p = f p.2 := by
    intro p hp
    have h1 : r p = 1 := by
      rcases hp with hp | hp
      · simp [r, hp, hz p.2]
      · simp only [r, hp]
        exact max_eq_right (by linarith [p.1.2.1])
    have h2 : s p = 0 := by
      rcases hp with hp | hp
      · exact Subtype.ext (by simp [s, hp, hz p.2])
      · exact Subtype.ext (by simp [s, hp, p.1.2.1])
    have h3 : a p = p.2 := Subtype.ext (by simp [a, h1])
    change k (⟨f (a p), _⟩, s p) = _
    rw [h2, hk0, h3]
  refine ⟨H.comp ((ContinuousMap.const _ 1).prodMk (.id _)),
    ⟨⟨⟨H, fun z => hH0 (0, z) (.inl rfl), fun z => rfl⟩, fun t z hz => hH0 (t, z) (.inr hz)⟩⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  change k (⟨f (a (1, z)), _⟩, s (1, z)) ∈ _
  rcases le_total ‖(z : ℂ)‖ (1 / 2) with h | h
  · have : s (1, z) = 1 := Subtype.ext (min_eq_left (by
      change (1 : ℝ) ≤ 2 * (1 - ‖(z : ℂ)‖)
      linarith))
    rw [this]
    exact hk1 _
  · refine hkb _ ?_ _
    rw [hD.mem_boundary_subtype_iff, apply_mem_boundary_iff hf hD]
    have hr1 : r (1, z) = ‖(z : ℂ)‖ := max_eq_right (by
      change 1 - (1 : ℝ) / 2 ≤ _
      linarith)
    change ‖(z : ℂ) / r (1, z)‖ = 1
    rw [norm_div, Complex.norm_real, hr1, norm_norm, div_self (by linarith)]

/-- **In an irreducible 3-manifold a properly embedded disc is essential exactly when no homotopy
that fixes its boundary circle carries it into the boundary of the manifold.** -/
theorem isEssentialDisc_iff_forall_homotopicRel (hM : IsTopologicalManifold 3 M)
    (hirr : Manifold3.IsIrreducible M) (hf : IsEmbedding f)
    (hD : IsProperSubmanifold 3 2 (range f)) :
    IsEssentialDisc (range f) ↔ ∀ g : C(closedBall (0 : ℂ) 1, M),
      f.HomotopicRel g {z | ‖(z : ℂ)‖ = 1} → ¬ range g ⊆ boundary 3 M := by
  have := hM.t2Space
  have hb := apply_mem_boundary_iff hf hD
  constructor
  · rintro ⟨-, h⟩ g ⟨H⟩ hg
    refine h (Surface.IsContractibleCurve.boundsDisk_of_hasPlaneCharts (fun x => ?_) ?_)
    · obtain ⟨Ψ, hx⟩ := TopManifold.exists_chart_boundary (n := 2) x
      exact ⟨Ψ.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
        by simpa using hx⟩
    · have hgf : ∀ u : Circle, g (Circle.toClosedBall u) = f (Circle.toClosedBall u) := fun u =>
        (H.apply_one _).symm.trans (H.eq_fst 1 (Circle.norm_coe u))
      let G : C(closedBall (0 : ℂ) 1, boundary 3 M) :=
        ⟨fun z => ⟨g z, hg (mem_range_self z)⟩, g.continuous.subtype_mk _⟩
      refine ⟨G.comp Circle.toClosedBall, ?_, ?_, ?_⟩
      · refine IsEmbedding.of_comp (by fun_prop) continuous_subtype_val ?_
        convert hf.comp Circle.isEmbedding_toClosedBall using 1
        exact funext hgf
      · ext y
        constructor
        · rintro ⟨u, rfl⟩
          exact ⟨_, (hgf u).symm⟩
        · rintro ⟨z, hz⟩
          have h1 : ‖(z : ℂ)‖ = 1 := (hb z).1 (hz ▸ y.2)
          exact ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, Subtype.ext ((hgf _).trans hz)⟩
      · exact Circle.nullhomotopic_of_extends_closedBall G
  · intro h
    refine ⟨⟨f, hf, rfl, Set.ext hb⟩, fun hd => ?_⟩
    obtain ⟨g, hg, hgb⟩ := exists_homotopicRel_of_isIsotopicIntoBoundary hf hD
      ((HierarchySurfaces.isIsotopicIntoBoundary_iff hM hirr hD hf.toHomeomorph.symm).2 hd)
    exact h g hg hgb

end Checks.EssentialDisc
