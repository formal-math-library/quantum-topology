/-
Isotopies of the sphere with marked points and the paths on which they move the other points.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Turned
import Canon.Lemmas.Topology.SphereIsotopyLocalSign
import Canon.Lemmas.Topology.SphereReflectionIsotopy

/-!
# Tracks of isotopies

An isotopy of the sphere that keeps the marked points moves every other point along its track, and
it moves paths along the tracks of their ends.

## Main results

* `DefectTQFT.RTDefect.exists_track`
* `DefectTQFT.RTDefect.isotopicThrough_of_translate`: homeomorphisms that translate a small disc are
  isotopic to the identity.
-/

open CategoryTheory Set Filter Topology Metric
open scoped OnePoint unitInterval

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-- Isotopies move paths along the tracks of their ends. -/
theorem exists_track {H : I → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hH : Continuous fun x : I × OnePoint ℂ => H x.1 x.2) (h0 : H 0 = Homeomorph.refl _)
    (hfix : ∀ s (j : Fin N), H s ((j : ℂ) : OnePoint ℂ) = ((j : ℂ) : OnePoint ℂ)) :
    ∃ (g : C(Unmarked N, Unmarked N)) (τ : ∀ a, Path.Homotopic.Quotient a (g a)),
      (∀ a, (g a : OnePoint ℂ) = H 1 a) ∧
      (∀ a, ∃ p : Path a (g a), .mk p = τ a ∧ ∀ s, (p s : OnePoint ℂ) = H s a) ∧
      ∀ {a b} (γ : Path.Homotopic.Quotient a b), γ.trans (τ b) = (τ a).trans (γ.map g) := by
  have hne (s : I) (a : Unmarked N) (j : Fin N) : H s a ≠ ((j : ℂ) : OnePoint ℂ) := fun h =>
    a.2 j ((H s).injective (h.trans (hfix s j).symm))
  let G : C(I × Unmarked N, Unmarked N) := ⟨fun x => ⟨H x.1 x.2, hne x.1 x.2⟩,
    (hH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let g : C(Unmarked N, Unmarked N) := ⟨fun a => G (1, a), by fun_prop⟩
  let F : (ContinuousMap.id (Unmarked N)).Homotopy g :=
    ⟨G, fun a => Subtype.ext (by simp [G, h0]), fun a => rfl⟩
  refine ⟨g, fun a => .mk (F.evalAt a), fun a => rfl, fun a => ⟨F.evalAt a, rfl, fun s => rfl⟩,
    fun {a b} γ => ?_⟩
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F p)

/-- The image of a path under a map that is followed by an isotopy, continued by the track of the
end of the image. -/
theorem trans_map_comp {g' g : C(Unmarked N, Unmarked N)}
    {τ : ∀ a, Path.Homotopic.Quotient a (g' a)}
    (h : ∀ {a b} (γ : Path.Homotopic.Quotient a b), γ.trans (τ b) = (τ a).trans (γ.map g'))
    {a b : Unmarked N} (η : Path.Homotopic.Quotient a (g a)) (γ : Path.Homotopic.Quotient a b) :
    (η.trans (τ (g a))).trans (γ.map (g'.comp g)) = (η.trans (γ.map g)).trans (τ (g b)) := by
  have hcomp : γ.map (g'.comp g) = (γ.map g).map g' := by
    induction γ using Path.Homotopic.Quotient.ind
    rfl
  rw [hcomp, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc, h]

/-- A homeomorphism of the sphere that translates a small disc is isotopic to the identity. -/
theorem isotopicThrough_of_translate {F : OnePoint ℂ ≃ₜ OnePoint ℂ} {a b : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ < r → F ((a + z : ℂ) : OnePoint ℂ) = ((b + z : ℂ) : OnePoint ℂ)) :
    Homeomorph.IsotopicThrough ⊤ 1 F := by
  have h0 : F a = b := by simpa using h 0 (by simpa using hr)
  have h1 {w : ℂ} (hw : w ∈ ball a r) : (F w).elim 0 id = b + (w - a) := by
    have := h (w - a) (mem_ball_iff_norm.1 hw)
    rw [add_sub_cancel] at this
    rw [this]
    rfl
  refine (Sphere.isotopicThrough_top_iff.2
    ((Homeomorph.isotopicB_refl_iff_isOrientationPreservingAt F (z := a)
      (h0 ▸ OnePoint.coe_ne_infty b)).2 ⟨?_, r, hr, ⟨fun y => ⟨y.1 - a, sub_ne_zero.2 y.2.2⟩,
        by fun_prop⟩, _, fun y => ?_, fun y => rfl, .refl _⟩)).symm
  · exact ContinuousAt.congr (f := fun w => b + (w - a)) (by fun_prop)
      (eventually_of_mem (ball_mem_nhds a hr) fun w hw => (h1 hw).symm)
  · change y.1 - a = (F y.1).elim 0 id - (F a).elim 0 id
    rw [h1 y.2.1, h1 (mem_ball_self hr)]
    ring

end DefectTQFT.RTDefect

end
