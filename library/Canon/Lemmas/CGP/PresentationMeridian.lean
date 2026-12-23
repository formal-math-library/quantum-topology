/-
Meridians of the ribbons of a surgery presentation, and admissibility of a triple with a value.
-/
import Canon.CGP.SurgeryInvariant
import Canon.Lemmas.CGP.SpherePresentation
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapClosed
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonGraph.MeridianDisc

/-!
# Meridians of a surgery presentation

Every ribbon of the drawing `Λ` of a surgery presentation, a component of the link or a ribbon
of the graph, has a meridian disc; the boundary of the disc, read in the 3-sphere and carried by
the surgery map, is a closed curve in the complement of the graph `T`.  So the colour that a
class induces on a ribbon is a value of the class on a closed curve, and a computable
presentation with a non-empty link asks for a class which is not integral.

## Main results

* `CGP.IsSurgeryPresentation.exists_meridian`: the meridian of a ribbon of the drawing, as a
  closed curve in the complement of the graph.
* `CGP.IsPresentationColouring.exists_evalLoop_eq`: an induced colour is a value of the class on
  a closed curve.
* `CGP.IsComputablePresentation.exists_loop_not_integral`: with a non-empty link the class has a
  value outside `ℤ / 2ℤ` on a closed curve.
* `CGP.IsSurgeryValue.exists_loop_not_integral_or_projective`: a triple with a value of `N`
  computed from a surgery presentation has a class which is not integral or a graph with a
  ribbon of projective colour.
* `CGP.IsSurgeryValue.nonempty_homeomorph_sphere_of_integral`: for an integral class a value of
  `N` is computed from a surgery presentation only on a manifold homeomorphic to the 3-sphere.
-/

open CategoryTheory MonoidalCategory Set Metric AlgebraicTopology RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

universe u

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Meridians of a surgery presentation.**  Every ribbon `ρ` of the drawing `Λ` of a surgery
presentation has a meridian disc whose boundary, read in the 3-sphere through the inverse
stereographic projection and carried by the surgery map `φ`, is a closed curve in the complement
of the graph `T`. -/
theorem IsSurgeryPresentation.exists_meridian {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} (hP : IsSurgeryPresentation Tb φ Λ κ T) (ρ : Fin Λ.graph.ribbons) :
    ∃ (p a b : ℝ × ℝ × ℝ) (μ : C(Circle, ↥(T.support)ᶜ)), Λ.IsMeridianDisc ρ p a b ∧
      ∀ z : Circle, (μ z : M) = φ (sphereChart (p + (z : ℂ).re • a + (z : ℂ).im • b)) := by
  obtain ⟨p, u, v, hd, -⟩ := Λ.exists_isMeridianDisc ρ isOpen_univ (subset_univ _)
  have hdisc : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ Λ.support →
      x = 0 ∧ y = 0 := by
    obtain ⟨s, -, -, hd', -⟩ := hd
    exact hd'
  have hz : ∀ z : Circle, (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    intro z
    have h1 := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h1
    linarith
  -- the boundary of the disc is off the drawing
  have hoff : ∀ z : Circle, p + (z : ℂ).re • u + (z : ℂ).im • v ∉ Λ.support := by
    intro z hzm
    obtain ⟨hx, hy⟩ := hdisc _ _ (hz z).le hzm
    have h1 := hz z
    rw [hx, hy] at h1
    norm_num at h1
  -- the annuli over the link are closed curves of the drawing
  have hfract : ∀ i s, Λ.strand (κ i) (Int.fract s) = Λ.strand (κ i) s := by
    intro i s
    have hper := (Λ.annular_periodic (κ i) (hP.2.2.1 i).1).1
    have h1 := hper.sub_int_mul_eq (x := s) ⌊s⌋
    rwa [mul_one] at h1
  have hstrand : ∀ i s, Λ.strand (κ i) s ∈ Λ.support := fun i s =>
    Or.inl (mem_iUnion.2 ⟨κ i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      hfract i s⟩)
  -- a point of space on none of the annuli over the link goes to the complement of the link
  have hlink : ∀ q : ℝ × ℝ × ℝ, (∀ i s, q ≠ Λ.strand (κ i) s) →
      sphereChart q ∈ (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    intro q hq
    rw [SetLike.mem_coe, Knot.Link.mem_complement]
    intro i t ht
    obtain ⟨-, -, ε, hε, hA⟩ := hP.2.2.1 i
    have h1 := hA (t / (2 * Real.pi)) 0 ⟨le_rfl, zero_le_one⟩
    have h2 : 2 * Real.pi * (t / (2 * Real.pi)) = t := by
      field_simp
    simp only [zero_mul, zero_smul, add_zero, Complex.ofReal_zero, h2] at h1
    rw [Tb.core' i, ht] at h1
    exact hq i _ (sphereChart_injective h1).symm
  have hcompl : ∀ z : Circle, sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v) ∈
      (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := fun z =>
    hlink _ fun i s hq => hoff z (hq ▸ hstrand i s)
  -- the image of the boundary of the disc is off the graph
  have hmem : ∀ z : Circle,
      φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v)) ∈ (T.support)ᶜ := by
    intro z hzm
    have hfig := hP.2.2.2
    have hzm' : φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v)) ∈ (φ ∘ sphereChart) ''
        (Prod.fst '' {z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s} ∪
          ⋃ w ∈ Λ.figure.2, range w.1) := by
      rw [← Figure.image_fst_union_iUnion_range (I := I) (φ ∘ sphereChart)
        ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2), ← hfig]
      exact (InManifold.support_eq_figure T).le hzm
    obtain ⟨p', hp', hp₁z⟩ := hzm'
    have hp'supp : p' ∈ Λ.support := by
      rw [Diagram.support_eq_figure]
      rcases hp' with ⟨z', hz', rfl⟩ | hp'
      · exact Or.inl ⟨z', hz'.1, rfl⟩
      · exact Or.inr hp'
    have hp'link : ∀ i s, p' ≠ Λ.strand (κ i) s := by
      rcases hp' with ⟨z', hz', rfl⟩ | hp'
      · exact hz'.2
      · intro i s hps
        simp only [mem_iUnion, exists_prop] at hp'
        obtain ⟨w', ⟨c, rfl⟩, q, rfl⟩ := hp'
        have h3 : Λ.strand (κ i) (Int.fract s) = Λ.plaque c q := (hfract i s).trans hps.symm
        obtain ⟨e, top, hleg, -⟩ := Λ.strand_plaque (κ i) c (Int.fract s) q
          ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ q.2 h3
        exact Λ.graph.annular_not_leg _ _ _ _ (hP.2.2.1 i).1 hleg
    have hinj := hP.1.injOn (hlink _ hp'link) (hcompl z) hp₁z
    exact hoff z (sphereChart_injective hinj ▸ hp'supp)
  have hcont : Continuous fun z : Circle =>
      φ (sphereChart (p + (z : ℂ).re • u + (z : ℂ).im • v)) := by
    refine hP.1.continuousOn.comp_continuous ?_ hcompl
    rw [sphereChart_eq]
    exact RibbonGraphB.contMDiff_stereoInv_ofCoords3.continuous.comp (by fun_prop)
  exact ⟨p, u, v, ⟨fun z => ⟨_, hmem z⟩, Continuous.subtype_mk hcont _⟩, hd, fun z => rfl⟩

/-- The colour that a class induces on a ribbon of a surgery presentation is the value of the
class on a closed curve of the complement of the graph, a meridian of the ribbon. -/
theorem IsPresentationColouring.exists_evalLoop_eq {G : Type*} [AddCommGroup G]
    {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o} {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1}
    {g : Fin Λ.graph.ribbons → G} (h : IsPresentationColouring Tb φ Λ κ T w g)
    (ρ : Fin Λ.graph.ribbons) :
    ∃ (y : ↥(T.support)ᶜ) (γ : Path y y), singularCohomologyB.evalLoop ℤ G γ w = g ρ := by
  obtain ⟨p, a, b, μ, hd, hμ⟩ := h.1.exists_meridian ρ
  exact ⟨_, FundamentalGroup.circleLoop μ, h.2 ρ p a b hd μ hμ⟩

/-- A computable surgery presentation with a non-empty link asks for a class which is not
integral: the class has a value outside `ℤ / 2ℤ` on a closed curve, a meridian of a component of
the link. -/
theorem IsComputablePresentation.exists_loop_not_integral {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
    {T : InManifold C o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (h : IsComputablePresentation T w Tb φ Λ κ g) (hn : n ≠ 0) :
    ∃ (y : ↥(T.support)ᶜ) (γ : Path y y), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
        ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨hcol, ⟨-, hg⟩ | ⟨h0, -⟩⟩ := h
  · obtain ⟨y, γ, hγ⟩ := hcol.exists_evalLoop_eq (κ ⟨0, Nat.pos_of_ne_zero hn⟩)
    exact ⟨y, γ, fun k hk => hg ⟨0, Nat.pos_of_ne_zero hn⟩ k (hγ.symm.trans hk)⟩
  · exact absurd h0 hn

/-- With an empty link, a ribbon of projective colour of the drawing of a surgery presentation
gives a ribbon of projective colour of the graph: a coloured point of the graph whose colour is
projective. -/
theorem IsSurgeryPresentation.exists_projective_of_emptyLink
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin 0 → Fin Λ.graph.ribbons}
    {T : InManifold C o} (hP : IsSurgeryPresentation Tb φ Λ κ T)
    (hΛ : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) :
    ∃ z ∈ T.strands, Projective z.2.2.2 := by
  obtain ⟨ρ, hρ⟩ := hΛ
  have hfig := hP.2.2.2
  have hz : (Λ.strand ρ 0,
      ((1 : ℝ) * RibbonGraphB.outward (Λ.graph.dir ρ)) • deriv (Λ.strand ρ) 0,
      (1 : ℝ) • Λ.framing ρ 0 + (0 : ℝ) • deriv (Λ.strand ρ) 0, Λ.colouring.ribbon ρ) ∈
      Λ.figure.1 := ⟨ρ, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
  have hz' : (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
      (⟨(φ ∘ sphereChart) z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (φ ∘ sphereChart) z.1 z.2.1,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (φ ∘ sphereChart) z.1 z.2.2.1, z.2.2.2⟩ :
        Σ x : M, TangentSpace I x × TangentSpace I x × C))
      (Λ.strand ρ 0, ((1 : ℝ) * RibbonGraphB.outward (Λ.graph.dir ρ)) • deriv (Λ.strand ρ) 0,
        (1 : ℝ) • Λ.framing ρ 0 + (0 : ℝ) • deriv (Λ.strand ρ) 0, Λ.colouring.ribbon ρ) ∈
      T.figure.1 := by
    rw [hfig]
    exact mem_image_of_mem _ ⟨hz, fun i => i.elim0⟩
  exact ⟨_, hz', hρ⟩

/-- **A triple with a value is admissible.**  If a value of the invariant `N` is computed from a
surgery presentation of the triple `(M, T, ω)`, then the class `ω` has a value outside `ℤ / 2ℤ`
on a closed curve, or the graph `T` has a ribbon of projective colour: a coloured point whose
colour is projective. -/
theorem IsSurgeryValue.exists_loop_not_integral_or_projective {r : ℕ} [NeZero r]
    {T : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x) :
    (∃ (y : ↥(T.support)ᶜ) (γ : Path y y), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
        ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      ∃ z ∈ T.strands, Projective z.2.2.2 := by
  obtain ⟨-, -, n, L, Tb, φ, Λ, κ, g, α, v, hP, -⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inr (hP.1.1.exists_projective_of_emptyLink
      ((hP.2.resolve_left fun h' => h'.1 rfl).2))
  · exact Or.inl (hP.exists_loop_not_integral hn.ne')

/-- **An integral class has no computable surgery presentation, unless the manifold is the
3-sphere.**  If the class `ω` takes its values on closed curves in `ℤ / 2ℤ` and a value of `N`
is computed from a surgery presentation of the triple `(M, T, ω)`, then the link is empty and
`M` is homeomorphic to the 3-sphere. -/
theorem IsSurgeryValue.nonempty_homeomorph_sphere_of_integral {r : ℕ} [NeZero r]
    {T : InManifold (QuantumGroup.UnrolledSl2.WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1} {x : ℂ}
    (h : IsSurgeryValue r T w x)
    (hint : ∀ (y : ↥(T.support)ᶜ) (γ : Path y y), ∃ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w =
        ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ M) := by
  obtain ⟨-, -, n, L, Tb, φ, Λ, κ, g, α, v, hP, -⟩ := h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hP.1.1.1.nonempty_homeomorph_of_emptyLink
  · obtain ⟨y, γ, hγ⟩ := hP.exists_loop_not_integral hn.ne'
    obtain ⟨k, hk⟩ := hint y γ
    exact (hγ k hk).elim

end CGP
