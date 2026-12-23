/-
Mirror images of births, deaths and saddles.
-/
import Canon.Lemmas.Knot.SkeinTriple.Column
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Region

/-!
# Mirror images of births, deaths and saddles

The reflection of space that turns the heights round keeps the vertical projection, so it takes a
birth to a birth over the same disc, a death to a death and a saddle to a saddle, whatever codes are
read off the mirrored links.

## Main results

* `KhRTwo.exists_isBirthStep_mirror`, `KhRTwo.exists_isDeathStep_mirror`,
  `KhRTwo.exists_isSaddleStep_mirror`: a cobordism that is, level by level, the mirror image of a
  step is a step of the same kind.
-/

open Knot Set

namespace KhRTwo

/-- The reflection keeps the cylinders over parts of the plane. -/
theorem mirrorMap_mem_vertCylinder_iff {U : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 3)} : mirrorMap x ∈ vertCylinder U ↔ x ∈ vertCylinder U := by
  show Diagram.vertProj (mirrorMap x) ∈ U ↔ Diagram.vertProj x ∈ U
  rw [vertProj_mirrorMap]

variable {P Q P' Q' : Σ P : Diagram.PD, P.Orientation} {F : Frame P} {G : Frame Q} {F' : Frame P'}
  {G' : Frame Q'} {E : LinkCobordism F.link G.link} {E' : LinkCobordism F'.link G'.link}
  {s : MovieStep P Q}

section

variable {U : Set (EuclideanSpace ℝ (Fin 2))} {h : ℝ} {p : EuclideanSpace ℝ (Fin 2) → ℝ → Prop}

/-- What is a product outside a cylinder and lies at one height inside it has a mirror image with
the same properties. -/
theorem mirror_levels (hF : ∀ x, x ∈ F'.link.carrier ↔ mirrorMap x ∈ F.link.carrier)
    (hE : ∀ x t, (x, t) ∈ E'.carrier ↔ (mirrorMap x, t) ∈ E.carrier)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder U →
      ((x, t) ∈ E.carrier ↔ x ∈ F.link.carrier))
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ vertCylinder U →
      ((x, t) ∈ E.carrier ↔ x 2 = h ∧ p (Diagram.vertProj x) t)) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∉ vertCylinder U →
      ((x, t) ∈ E'.carrier ↔ x ∈ F'.link.carrier)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, x ∈ vertCylinder U →
      ((x, t) ∈ E'.carrier ↔ x 2 = -h ∧ p (Diagram.vertProj x) t) := by
  refine ⟨fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  · rw [hE, hF, hout t ht _ (mt mirrorMap_mem_vertCylinder_iff.1 hx)]
  · rw [hE, hin t ht _ (mirrorMap_mem_vertCylinder_iff.2 hx), vertProj_mirrorMap,
      mirrorMap_apply_two, neg_eq_iff_eq_neg]

end

/-- The mirror image of a birth is a birth. -/
theorem exists_isBirthStep_mirror
    (hF : ∀ x, x ∈ F'.link.carrier ↔ mirrorMap x ∈ F.link.carrier)
    (hE : ∀ x t, (x, t) ∈ E'.carrier ↔ (mirrorMap x, t) ∈ E.carrier)
    (hs : IsBirthStep F G E s) : ∃ s', s'.kind = .birth ∧ IsBirthStep F' G' E' s' := by
  obtain ⟨c, r, h, τ, ρ, hr, h0, h1, hout, hin, hρ, -⟩ := hs
  obtain ⟨s', hk, hs'⟩ := FurtherTheorems.TangleCobordism.exists_tracksStatic .birth F' G'
  obtain ⟨hout', hin'⟩ := mirror_levels (p := fun y t => ‖y - c‖ ^ 2 = ρ t) hF hE hout hin
  exact ⟨s', hk, c, r, -h, τ, ρ, hr, h0, h1, hout', hin', hρ, hs'⟩

/-- The mirror image of a death is a death. -/
theorem exists_isDeathStep_mirror
    (hF : ∀ x, x ∈ F'.link.carrier ↔ mirrorMap x ∈ F.link.carrier)
    (hE : ∀ x t, (x, t) ∈ E'.carrier ↔ (mirrorMap x, t) ∈ E.carrier)
    (hs : IsDeathStep F G E s) : ∃ s', s'.kind = .death ∧ IsDeathStep F' G' E' s' := by
  obtain ⟨c, r, h, τ, ρ, hr, h0, h1, hout, hin, hρ, -⟩ := hs
  obtain ⟨s', hk, hs'⟩ := FurtherTheorems.TangleCobordism.exists_tracksStatic .death F' G'
  obtain ⟨hout', hin'⟩ := mirror_levels (p := fun y t => ‖y - c‖ ^ 2 = ρ t) hF hE hout hin
  exact ⟨s', hk, c, r, -h, τ, ρ, hr, h0, h1, hout', hin', hρ, hs'⟩

/-- The mirror image of a saddle is a saddle. -/
theorem exists_isSaddleStep_mirror
    (hF : ∀ x, x ∈ F'.link.carrier ↔ mirrorMap x ∈ F.link.carrier)
    (hE : ∀ x t, (x, t) ∈ E'.carrier ↔ (mirrorMap x, t) ∈ E.carrier)
    (hs : IsSaddleStep F G E s) : ∃ s', s'.kind = .saddle ∧ IsSaddleStep F' G' E' s' := by
  obtain ⟨e, h, τ, γ, h0, h1, hout, hin, hγ, hρ, -⟩ := hs
  obtain ⟨s', hk, hs'⟩ := FurtherTheorems.TangleCobordism.exists_tracksStatic .saddle F' G'
  obtain ⟨hout', hin'⟩ := mirror_levels
    (p := fun y t => ∃ z, e z = y ∧ z 0 ^ 2 = γ (z 1) t) hF hE hout hin
  exact ⟨s', hk, e, -h, τ, γ, h0, h1, hout', hin', hγ, hρ, hs'⟩

end KhRTwo
