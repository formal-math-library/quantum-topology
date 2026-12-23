import Canon.Knot.Complement
import Canon.Knot.StateSurface
import Canon.Lemmas.ComplementaryLemmas.StateSurface.DiscsAndBands
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.SkeinStructure.StateSurface.LiftHomeo

/-!
# An all-A state surface is a surface whose boundary is the link

An all-`A` state surface is made of the discs under the state circles and of the bands at the
crossings, which are glued to the discs along the corner segments. What is left of the rims of the
discs and of the sides of the bands is the link.

## Main results

* `ComplementaryLemmas.StateSurface.nonempty_discsAndBands`: the discs and the bands.
* `ComplementaryLemmas.StateSurface.exists_edgeChart_allAStateSurface`: the surface has charts to the half
  plane, in which the link is the edge.
-/

open Set Diagram Diagram.PlaneDiagram SkeinStructure.StateSurface
open scoped Manifold ContDiff

namespace ComplementaryLemmas.StateSurface

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The parametrisation of a band by the strip. -/
def bandPoint (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ) (q : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  lift (φ ((1 - q.2) * q.1, -(q.2 * q.1))) ((1 - q.2) * a q.1 + q.2 * b (-q.1))

/-- The band is the image of the strip. -/
theorem band_eq_image (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ → ℝ) :
    band φ a b = bandPoint φ a b '' strip := by
  ext p
  exact ⟨fun ⟨s, hs, u, hu, h⟩ => ⟨(s, u), ⟨hs, hu⟩, h.symm⟩,
    fun ⟨q, hq, h⟩ => ⟨q.1, hq.1, q.2, hq.2, h.symm⟩⟩

/-- The vertical projection of a lifted point. -/
theorem vertProj_lift_eq (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : vertProj (lift q z) = q :=
  congrArg Prod.fst (liftHomeo.symm_apply_apply (q, z))

/-- The height of a lifted point. -/
theorem lift_two (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : lift q z 2 = z :=
  congrArg Prod.snd (liftHomeo.symm_apply_apply (q, z))

/-- A point is the lift of its projection. -/
theorem lift_vertProj_eq (p : EuclideanSpace ℝ (Fin 3)) : lift (vertProj p) (p 2) = p :=
  liftHomeo.apply_symm_apply p

/-- The strip lies over the square. -/
theorem model_mem {q : ℝ × ℝ} (hq : q ∈ strip) :
    ((1 - q.2) * q.1, -(q.2 * q.1)) ∈ square := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> nlinarith

/-- **The discs and the bands of a state surface.** -/
theorem nonempty_discsAndBands (h : D.IsAllAStateSurface L F) :
    ∃ m, Nonempty (DiscsAndBands F L.carrier m D.crossings) := by
  obtain ⟨hproj, φ, a, b, hbox, hdisj, hflat, m, Δ, hemb, -, hΔ, hpl, hrim, hband, hF⟩ := h
  have harc := fun x => (hbox x).2.2.2.2.2.2.2.2.2.2.2
  have hover : ∀ x, ∀ q ∈ strip, vertProj (bandPoint (φ x) (a x) (b x) q) ∈ φ x '' square :=
    fun x q hq => ⟨_, model_mem hq, (vertProj_lift_eq _ _).symm⟩
  have hinj : ∀ {x y p q}, p ∈ strip → q ∈ strip →
      bandPoint (φ x) (a x) (b x) p = bandPoint (φ y) (a y) (b y) q → x = y ∧ p = q := by
    intro x y p q hp hq h
    obtain rfl : x = y := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) (hover x p hp) (h ▸ hover y q hq)
    refine ⟨rfl, ?_⟩
    have h1 := congrArg vertProj h
    simp only [bandPoint, vertProj_lift_eq] at h1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 ((hbox x).2.2.1 (model_mem hp) (model_mem hq) h1)
    simp only at h2 h3
    have h4 : p.1 = q.1 := by linarith
    refine Prod.ext h4 ?_
    by_cases h0 : q.1 = 0
    · have h5 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      simp only [bandPoint, lift_two, h4, h0, neg_zero] at h5
      obtain ⟨ha, hb⟩ := (hbox x).2.2.2.2.2.2.2.2.2.2.1 0 ⟨by norm_num, by norm_num⟩
      have h6 : (p.2 - q.2) * (b x 0 - a x 0) = 0 := by linear_combination h5
      exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right (by linarith))
    · rw [h4] at h3
      exact mul_right_cancel₀ h0 (neg_injective h3)
  have hend : ∀ x, ∀ q ∈ strip, q.1 = 1 ∨ q.1 = -1 → bandPoint (φ x) (a x) (b x) q =
      lift (φ x ((1 - q.2) * q.1, -(q.2 * q.1))) 0 := by
    intro x q _ h
    obtain ⟨-, -, -, -, -, -, ha₁, ha₂, hb₁, hb₂, -, -⟩ := hbox x
    have h1 : a x q.1 = 0 ∧ b x (-q.1) = 0 := by
      rcases h with h | h <;> rw [h] <;> norm_num [ha₁, ha₂, hb₁, hb₂]
    rw [bandPoint, h1.1, h1.2, mul_zero, mul_zero, add_zero]
  have hmeet : ∀ {j z x q}, q ∈ strip → Δ j z = bandPoint (φ x) (a x) (b x) q →
      ‖(z : ℂ)‖ = 1 ∧ (q.1 = 1 ∨ q.1 = -1) := by
    intro j z x q hq h
    obtain ⟨_, ⟨r, ⟨σ, u, hσ, hu, rfl⟩, rfl⟩, hr⟩ := hband j x
      ⟨mem_range_self z, band_eq_image (φ x) (a x) (b x) ▸ ⟨q, hq, h.symm⟩⟩
    refine ⟨(hpl j z).2.1 (by rw [← hr, lift_two]), ?_⟩
    have hσu : (σ, u) ∈ strip := ⟨by rcases hσ with rfl | rfl <;> norm_num, hu⟩
    have h1 := hinj hσu hq ((hend x _ hσu hσ).trans (hr.trans h))
    rwa [← h1.2]
  have hlink : ∀ {x p}, p ∈ L.carrier → vertProj p ∈ φ x '' square →
      ∃ q ∈ strip, p = bandPoint (φ x) (a x) (b x) q ∧ (q.2 = 0 ∨ q.2 = 1) := by
    intro x p hp hx
    rcases (harc x).le ⟨hp, hx⟩ with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact ⟨(s, 0), ⟨hs, by norm_num⟩, by simp [bandPoint], Or.inl rfl⟩
    · exact ⟨(-s, 1), ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, by norm_num⟩,
        by simp [bandPoint], Or.inr rfl⟩
  refine ⟨m, ⟨{
    disc := Δ
    band := fun x => bandPoint (φ x) (a x) (b x)
    continuous_disc := fun j => (hemb j).continuous
    continuous_band := fun x => ?_
    disc_inj := fun {i j z w} hzw => ?_
    band_inj := fun hp hq hpq => hinj hp hq hpq
    eq_union := by simp only [hF, band_eq_image]
    isClosed := L.isClosed_carrier
    meet := fun hq hzq => hmeet hq hzq
    seam := fun x q hq hq1 => ?_
    norm_eq_one := fun {j z} hz => ?_
    rim := fun {j z} hz => ?_
    band_mem := fun {x q} hq => ⟨fun hqL => ?_, fun hq2 => ?_⟩ }⟩⟩
  · obtain ⟨-, hφ, -, -, ha, hb, -⟩ := hbox x
    have hφ := hφ.continuous
    exact liftHomeo.continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
  · obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (hΔ hne) (mem_range_self z) (hzw ▸ mem_range_self w)
    exact ⟨rfl, (hemb i).injective hzw⟩
  · obtain ⟨j, z, -, hz⟩ := mem_iUnion.1 (hrim.ge ⟨φ x ((1 - q.2) * q.1, -(q.2 * q.1)),
      Or.inr (mem_iUnion.2 ⟨x, mem_image_of_mem _ ⟨q.1, q.2, hq1, hq.2, rfl⟩⟩), rfl⟩)
    exact ⟨j, z, hz.trans (hend x q hq hq1).symm⟩
  · by_cases hx : ∃ x, vertProj (Δ j z) ∈ φ x '' square
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨q, hq, h, -⟩ := hlink hz hx
      exact (hmeet hq h).1
    · exact (hpl j z).2.1 (hflat _ hz (not_exists.1 hx))
  · obtain ⟨p, hp, hpz⟩ := hrim.le (mem_iUnion.2 ⟨j, z, hz, rfl⟩)
    dsimp only at hpz
    rcases hp with ⟨hp, hout⟩ | hp
    · left
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      have hmem : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, mem_range_self t⟩
      have h0 := hflat _ hmem fun x hx => hout (mem_iUnion.2 ⟨x, (hproj.1 i t).symm ▸ hx⟩)
      rwa [← hpz, hproj.1 i t, ← h0, lift_vertProj_eq]
    · right
      obtain ⟨x, _, ⟨σ, u, hσ, hu, rfl⟩, rfl⟩ := mem_iUnion.1 hp
      have hσu : (σ, u) ∈ strip := ⟨by rcases hσ with rfl | rfl <;> norm_num, hu⟩
      exact ⟨x, _, hσu, hpz.symm.trans (hend x _ hσu hσ).symm⟩
  · obtain ⟨r, hr, h, h'⟩ := hlink hqL (hover x q hq)
    rwa [(hinj hq hr h).2]
  · have h1 := (harc x).ge
    refine (h1 ?_).1
    rcases hq2 with h | h
    · exact Or.inl ⟨q.1, hq.1, by simp [bandPoint, h]⟩
    · exact Or.inr ⟨-q.1, ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, by simp [bandPoint, h]⟩

/-- **The boundary of a state surface is the link.** At each of its points an all-`A` state surface
of the link `L` has a chart to the half plane, and the points of `L` are those of the edge. -/
theorem exists_edgeChart_allAStateSurface (h : D.IsAllAStateSurface L F) (x : F) :
    ∃ e : OpenPartialHomeomorph F (EuclideanHalfSpace 2), x ∈ e.source ∧
      ∀ q ∈ e.source, (q : EuclideanSpace ℝ (Fin 3)) ∈ L.carrier ↔ (e q).1 0 = 0 := by
  have : Finite D.crossings := (finite_crossings D).to_subtype
  obtain ⟨m, ⟨S⟩⟩ := nonempty_discsAndBands h
  exact S.exists_edgeChart x

end ComplementaryLemmas.StateSurface
