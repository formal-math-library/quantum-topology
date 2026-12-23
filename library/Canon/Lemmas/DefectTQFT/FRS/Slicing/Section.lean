/-
Centred sections of planar diagrams at cuts.
-/
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network
import Canon.Lemmas.RibbonGraph.Surface.Locality.Cut

/-!
# Centred sections

At a cut a diagram in the plane of the centres whose framing is the normal of the plane, up to the
velocity, has a centred section.

## Main definitions

* `RibbonGraphB.Diagram.IsPlanarFramed`: the framing is the normal, up to the velocity.

## Main results

* `RibbonGraphB.Diagram.exists_centred_section`: the section.
-/

universe v u

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped Manifold

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The framing vectors are positive multiples of the first coordinate direction, up to multiples
of the velocity. -/
def IsPlanarFramed (D : Diagram A B) : Prop :=
  ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ b > (0 : ℝ), ∃ c : ℝ,
    D.framing r s = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (D.strand r) s

variable {D : Diagram A B}

/-- **The centred section at a cut.** -/
theorem exists_centred_section (hplane : D.InCentrePlane) (hfr : D.IsPlanarFramed) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hcut : D.toSurface.IsCut t) :
    ∃ Y : Boundary C, Y.IsCentred ∧ Y.toSurface.IsSection D.toSurface.figure t := by
  obtain ⟨X₀, δ, hδ, h1, -⟩ := hcut
  have hpt : ∀ a ∈ X₀.pts, a.1.proj.1 = 1 / 2 ∧ 0 < (a.1.snd : ℝ × ℝ).1 ∧
      (a.1.snd : ℝ × ℝ).2 = 0 := by
    intro a ha
    have hz := (h1 ((a.1.proj, t), (0, 0, 1 * outward a.2.2),
      (1 * (a.1.snd : ℝ × ℝ).1, 1 * (a.1.snd : ℝ × ℝ).2, 0), a.2.1)
      (by simp [hδ.le])).2 ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [D.figure_toSurface] at hz
    obtain ⟨_, ⟨r, s, hs, x, hx, y, hy, w, rfl⟩, e⟩ := hz
    obtain ⟨b, hb, c, hc⟩ := hfr r s hs
    simp only [Prod.mk.injEq, hc] at e
    obtain ⟨⟨e1, -⟩, e2, e3, -⟩ := e
    obtain ⟨hd1, hd2⟩ : (deriv (D.strand r) s).1 = 0 ∧ (deriv (D.strand r) s).2.1 = 0 := by
      have hne : x * outward (D.graph.dir r) ≠ 0 := mul_ne_zero hx.ne' (outward_ne_zero _)
      have u1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) e2
      have u2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) e2
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at u1 u2
      exact ⟨(mul_eq_zero.1 u1).resolve_left hne, (mul_eq_zero.1 u2).resolve_left hne⟩
    have v1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) e3
    have v2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) e3
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hd1, hd2,
      mul_zero, add_zero, mul_one, one_mul] at v1 v2
    refine ⟨?_, v1 ▸ mul_pos hy hb, v2.symm⟩
    rw [← show (D.strand r s).1 = a.1.proj.1 from congrArg Prod.fst e1]
    exact (hplane r s hs).1
  refine ⟨
    { pts := (fun a => ((a.1.proj, ((1 : ℝ), (0 : ℝ)), a.2) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) '' X₀.pts
      finite := X₀.finite.image _
      mem_openSquare := by
        rintro _ ⟨a, ha, rfl⟩
        exact X₀.mem_surface a ha
      framing_ne_zero := by
        rintro _ ⟨a, -, rfl⟩
        simp
      position_injective := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
        rw [X₀.position_injective a ha b hb h] }, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨(hpt a ha).1, rfl⟩
  · ext z
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hz, rfl⟩
      obtain ⟨a, ha, s, -, x, hx, y, hy, w, rfl⟩ := (h1 z (by simp [hδ.le])).1 hz
      obtain ⟨-, hfx, hfy⟩ := hpt a ha
      refine ⟨(⟨a.1.proj, ((1 : ℝ), (0 : ℝ))⟩, a.2), ⟨_, ⟨a, ha, rfl⟩, rfl⟩, s, rfl, x, hx,
        y * (a.1.snd : ℝ × ℝ).1, mul_pos hy hfx, w, ?_⟩
      simp only [hfy, mul_zero, mul_one]
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, s, rfl, x, hx, y, hy, w, rfl⟩
      obtain ⟨-, hfx, hfy⟩ := hpt a ha
      refine ⟨(h1 _ (by simp [hδ.le])).2 ⟨a, ha, s, ht, x, hx, y / (a.1.snd : ℝ × ℝ).1,
        div_pos hy hfx, w, ?_⟩, rfl⟩
      simp only [hfy, mul_zero, mul_one, div_mul_cancel₀ _ hfx.ne']

end RibbonGraphB.Diagram

end
