import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerAnalysis.Diagram.CarriedFamilies
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Lemmas.FloerAnalysis.Diagram.ConcentricCircles
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOne
import Canon.Lemmas.FloerAnalysis.Diagram.GenusTwoSlide
import Canon.Lemmas.FloerAnalysis.Diagram.ParallelCircles
import Canon.Lemmas.FloerAnalysis.Diagram.SphereHalfTwist
import Canon.Lemmas.FloerAnalysis.Diagram.SphereSymmetries
import Canon.Lemmas.FloerAnalysis.Diagram.StabilisedSphereDiagram
import Canon.Lemmas.FloerAnalysis.Diagram.TorusSymmetries
import Canon.Lemmas.FloerAnalysis.Grid.PresentedDiagram
import Canon.Lemmas.FloerAnalysis.Grid.TorusAdmissible
import Canon.Lemmas.FloerAnalysis.ISO.DualDiagram
import Canon.Lemmas.FloerAnalysis.SphereCircle.CoreKnot
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.HeegaardFloer.Exchange
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Manifold.Orientation.Sphere
import Canon.Models.FurtherTheory.TrefoilDiagram.Domains
import Mathlib.LinearAlgebra.Complex.Determinant
import Canon.Lemmas.FloerAnalysis.Diagram.SphereTwistMove
import Canon.Lemmas.FloerAnalysis.Diagram.StabilisationCircles

/-!
# Tests for moves between pointed diagrams

* An isotopy of circles may stand still, may be run backwards and sees neither numbering nor
  parametrisation; it keeps the number of circles, and the circles stay embedded all the time.
* A handleslide may be undone, changes the family, needs two circles and is a handleslide for the
  topological notion of the library; its new circle is smoothly embedded, and it sees neither
  numbering nor parametrisation.
* Diffeomorphisms, isotopies, handleslides and moves of diagrams may be undone; a diagram is
  diffeomorphic and isotopic to itself; these moves keep the genus and numbers of circles and
  basepoints except stabilisation, which raises genus and number of circles by one.
* The Clifford diagram presents the three-sphere and, with a second basepoint, the round
  unknot; a manifold with a diagram is compact, and no knot has a diagram in which the two
  families of basepoints are the same.
* Two parallel circles present `S² × S¹` and not the three-sphere.  A second basepoint on the other
  side of the lower circle gives a diagram of a knot around the circle factor; with both basepoints
  between the same two circles they present no such knot.
* Two waves on the torus are an admissible diagram of the trefoil, and a grid diagram gives one of
  every knot that it presents.  Trading the two families of circles reverses the orientation.
* In a diagram of a manifold the complex orientation is read from the handlebody in which the
  lower circles bound; in a diagram of a knot the knot leaves that handlebody at the points `w`,
  and trading the two families of basepoints reverses the knot.
* Replacing the point `∞` of a diagram on the sphere by a torus is a stabilisation and a move in
  both directions; the mirror image of the further points is not, and the point of the sum is
  no further point.
* Further points only add a condition: a stabilisation or a move that respects some of them is one
  of the diagrams with their basepoints alone, and such a stabilisation carries any set of points
  along that misses the point of the sum.
* On the Riemann sphere: examples, and non-examples detected by winding numbers and by a cusp.
* On the torus the reflection and the half turn keep both circles of a crossed diagram, but the
  first reverses orientation and the second moves the basepoint: neither is a diffeomorphism of it.
* Diagrams: a handleslide on the sphere and an isotopy on the torus, both off a further point, and
  a handleslide of genus two; no isotopy has a further point on a circle, no handleslide has one
  circle in each family, and no move changes the number of basepoints.
* The identification of the surfaces: where the identity alone keeps the marked points, as on the
  sphere with `0`, `1`, `5` and `∞`, isotopies and handleslides are those of the circles on the one
  surface, and a half twist is neither; everywhere it is a diffeomorphism of diagrams.
-/

namespace FloerAnalysis

open Set Topology
open HeegaardFloer.SmoothEmbedding (contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp)
open scoped Manifold ContDiff

section Families

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {avoid : Set S} {n m : ℕ}
  {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}

/-- Property. Disjoint smooth circles off the avoided set are isotopic to themselves, standing
still. -/
theorem isSmoothCircleIsotopy_refl
    (h : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (ha : ∀ i, Disjoint (range (γ i)) avoid) : IsSmoothCircleIsotopy avoid γ γ :=
  ⟨fun i p => γ i p.2, fun i => (h i).contMDiff.comp contMDiff_snd, rfl, rfl,
    fun _ _ => ⟨fun i => ⟨h i, ha i⟩, hd⟩⟩

/-- Property. An isotopy that avoids a set avoids every smaller one. -/
theorem IsSmoothCircleIsotopy.mono {avoid' : Set S} (h : IsSmoothCircleIsotopy avoid γ γ')
    (hsub : avoid' ⊆ avoid) : IsSmoothCircleIsotopy avoid' γ γ' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨F, hF, h0, h1, fun t hts =>
    ⟨fun i => ⟨((ht t hts).1 i).1, ((ht t hts).1 i).2.mono_right hsub⟩, (ht t hts).2⟩⟩

/-- Property. An isotopy of circles may be run backwards. -/
theorem IsSmoothCircleIsotopy.exists_reverse (h : IsSmoothCircleIsotopy avoid γ γ') :
    ∃ δ : Fin n → Circle → S, range (range ∘ δ) = range (range ∘ γ') ∧
      IsSmoothCircleIsotopy avoid δ γ := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      fun p : ℝ × Circle => (1 - p.1, p.2) :=
    ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨fun i u => F i (1, u), h1, fun i p => F i (1 - p.1, p.2), fun i => (hF i).comp hc,
    ?_, ?_, fun t hts => ?_⟩
  · simp only [sub_zero]; rfl
  · simp only [sub_self]; exact h0
  · exact ht (1 - t) ⟨by linarith [hts.2], by linarith [hts.1]⟩

/-- Property. Only the set of the images of the circles enters an isotopy, at either end. -/
theorem isSmoothCircleIsotopy_congr {p q : ℕ} {δ : Fin p → Circle → S} {δ' : Fin q → Circle → S}
    (hp : p = n) (h0 : range (range ∘ δ) = range (range ∘ γ))
    (h1 : range (range ∘ δ') = range (range ∘ γ')) (h : IsSmoothCircleIsotopy avoid γ γ') :
    IsSmoothCircleIsotopy avoid δ δ' := by
  subst hp
  obtain ⟨F, hF, e0, e1, ht⟩ := h
  exact ⟨F, hF, e0.trans h0.symm, e1.trans h1.symm, ht⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A family of pairwise disjoint circles has as many images as members. -/
theorem ncard_range_range {p : ℕ} {δ : Fin p → Circle → S}
    (hd : Pairwise fun i j => Disjoint (range (δ i)) (range (δ j))) :
    (range (range ∘ δ)).ncard = p := by
  rw [ncard_range_of_injective fun i j h => ?_, Nat.card_fin]
  by_contra hij
  have h' := hd hij
  rw [Function.comp_apply, Function.comp_apply] at h
  simp only [h, disjoint_self] at h'
  exact (range_nonempty (δ j)).ne_empty h'

/-- Property. An isotopy keeps the number of circles. -/
theorem IsSmoothCircleIsotopy.card_eq (h : IsSmoothCircleIsotopy avoid γ γ')
    (hd : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j))) : n = m := by
  obtain ⟨F, -, -, h1, ht⟩ := h
  have h := ncard_range_range (δ := fun i u => F i (1, u)) (ht 1 (by norm_num)).2
  rw [show range (range ∘ fun i u => F i (1, u)) = range (range ∘ γ') from h1,
    ncard_range_range hd] at h
  exact h.symm

/-- Property. An isotopy of circles is one of the topological notion, on the whole surface, after
renumbering. -/
theorem IsSmoothCircleIsotopy.isCircleIsotopy (h : IsSmoothCircleIsotopy avoid γ γ')
    (hd : Pairwise fun i j => Disjoint (range (γ' i)) (range (γ' j))) :
    ∃ σ : Fin n ≃ Fin m, Manifold3.IsCircleIsotopy univ avoid γ (γ' ∘ σ) := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  have inj {p : ℕ} {δ : Fin p → Circle → S}
      (hδ : Pairwise fun i j => Disjoint (range (δ i)) (range (δ j))) {i j : Fin p}
      (e : range (δ i) = range (δ j)) : i = j := by
    by_contra hij
    have h : Disjoint (range (δ i)) (range (δ j)) := hδ hij
    rw [e, disjoint_self] at h
    exact (range_nonempty (δ j)).ne_empty h
  have hd0 := (ht 0 (by norm_num)).2
  have hd1 := (ht 1 (by norm_num)).2
  choose a ha using fun i => (h0.symm ▸ mem_range_self i : range (γ i) ∈ _)
  choose b hb using fun j => (h1 ▸ mem_range_self j : (range fun u => F j (1, u)) ∈ _)
  have hasurj : Function.Surjective a := fun j => by
    obtain ⟨i, hi⟩ := (h0 ▸ mem_range_self j : (range fun u => F j (0, u)) ∈ _)
    exact ⟨i, inj hd0 ((ha i).trans hi)⟩
  have hbij : Function.Bijective b := by
    refine ⟨fun i j e => inj hd1 ((hb i).symm.trans ((congrArg (range ∘ γ') e).trans (hb j))),
      fun q => ?_⟩
    obtain ⟨j, hj⟩ := (h1.symm ▸ mem_range_self q : range (γ' q) ∈ _)
    exact ⟨j, inj hd ((hb j).trans hj)⟩
  let A := Equiv.ofBijective a (Finite.surjective_iff_bijective.1 hasurj)
  refine ⟨A.trans (Equiv.ofBijective b hbij), fun i p => F (a i) ((p.1 : ℝ), p.2),
    fun i => (hF _).continuous.comp (by fun_prop), ha, fun i => (hb (a i)).symm, fun t => ?_⟩
  obtain ⟨h2, h3⟩ := ht t t.2
  exact ⟨fun i => ⟨(h2 (a i)).1.isEmbedding, fun x hx =>
    ⟨mem_univ x, disjoint_left.1 (h2 (a i)).2 hx⟩⟩, fun i j hij => h3 (A.injective.ne hij)⟩

/-- Non-example. Two copies of one circle are isotopic to nothing. -/
theorem not_isSmoothCircleIsotopy_copies (c : Circle → S) :
    ¬ IsSmoothCircleIsotopy avoid ![c, c] γ' := by
  rintro ⟨F, -, h0, -, ht⟩
  have h := ncard_range_range (δ := fun i u => F i (0, u)) (ht 0 (by norm_num)).2
  have e : range (range ∘ ![c, c]) = {range c} := by
    ext A
    simp [Fin.exists_fin_two, eq_comm]
  rw [show range (range ∘ fun i u => F i (0, u)) = range (range ∘ ![c, c]) from h0, e,
    ncard_singleton] at h
  exact absurd h (by norm_num)

/-- The three boundary circles of the disc with two holes lie on it. -/
theorem mem_discWithHoles_two_of_mem_sphere {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) 3 ∨
    ζ ∈ Metric.sphere (0 : ℂ) (1 / 4) ∨ ζ ∈ Metric.sphere (1 : ℂ) (1 / 4)) :
    ζ ∈ Manifold3.discWithHoles 2 := by
  simp only [mem_sphere_iff_norm, sub_zero] at hζ
  have h1 := norm_sub_norm_le ζ 1
  have h2 := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one] at h1 h2
  rw [norm_sub_rev] at h2
  rcases hζ with e | e | e <;>
    exact Manifold3.mem_discWithHoles_two_iff.2 ⟨by linarith, by linarith, by linarith⟩

/-- Property. A handleslide is one of the topological notion, on the whole surface, after
renumbering. -/
theorem IsSmoothHandleslide.isCircleHandleslide [T2Space S] (h : IsSmoothHandleslide avoid γ γ') :
    ∃ σ : Fin n ≃ Fin m,
      Manifold3.IsCircleHandleslide univ avoid γ (γ' ∘ σ) := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, -, hav, hothers, hset⟩ := h
  have : CompactSpace (Manifold3.discWithHoles 2) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_discWithHoles 2)
  let Q : C(Manifold3.discWithHoles 2, S) :=
    ⟨fun z => P z, (hP.continuousOn.mono hsub).comp_continuous continuous_subtype_val fun z => z.2⟩
  have hQ : range Q = P '' Manifold3.discWithHoles 2 := (image_eq_range P _).symm
  have himg : ∀ (c : ℂ) (r : ℝ), (∀ z : ℂ, ‖z - c‖ = r → z ∈ Manifold3.discWithHoles 2) →
      Q '' {z | ‖(z : ℂ) - c‖ = r} = P '' Metric.sphere c r := fun c r hmem => by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_sphere_iff_norm.2 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hmem z (mem_sphere_iff_norm.1 hz)⟩, mem_sphere_iff_norm.1 hz, rfl⟩
  have e₁ : Q '' {z | ‖(z : ℂ)‖ = 3} = P '' Metric.sphere 0 3 := by
    simpa using himg 0 3 fun z hz =>
      mem_discWithHoles_two_of_mem_sphere (Or.inl (mem_sphere_iff_norm.2 hz))
  have e₂ : Q '' {z | ‖(z : ℂ)‖ = 1 / 4} = P '' Metric.sphere 0 (1 / 4) := by
    simpa using himg 0 (1 / 4) fun z hz =>
      mem_discWithHoles_two_of_mem_sphere (Or.inr (Or.inl (mem_sphere_iff_norm.2 hz)))
  have e₃ : Q '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = P '' Metric.sphere 1 (1 / 4) :=
    himg 1 (1 / 4) fun z hz =>
      mem_discWithHoles_two_of_mem_sphere (Or.inr (Or.inr (mem_sphere_iff_norm.2 hz)))
  refine ⟨σ, i, j, hij, hl, Q, ?_, ?_, fun l h1 h2 => hQ ▸ hothers l h1 h2, ?_⟩
  · exact (Q.continuous.isClosedEmbedding fun x y e =>
      Subtype.ext (hinj (hsub x.2) (hsub y.2) e)).isEmbedding
  · rw [hQ]
    exact fun x hx => ⟨mem_univ x, disjoint_left.1 hav hx⟩
  · rw [e₁, e₂, e₃]
    exact hset

/-- Property. A handleslide that avoids a set avoids every smaller one. -/
theorem IsSmoothHandleslide.mono {avoid' : Set S} (h : IsSmoothHandleslide avoid γ γ')
    (hsub : avoid' ⊆ avoid) : IsSmoothHandleslide avoid' γ γ' := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hD, hinj, hP, hd, hav, h⟩ := h
  exact ⟨σ, i, j, hij, hl, U, P, hU, hD, hinj, hP, hd, hav.mono_right hsub, h⟩

/-- Property. A handleslide may be undone. -/
theorem IsSmoothHandleslide.symm (h : IsSmoothHandleslide avoid γ γ') :
    IsSmoothHandleslide avoid γ' γ := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, hav, hothers, hset⟩ := h
  refine ⟨σ.symm, σ i, σ j, σ.injective.ne hij, fun l hne => ?_, U, P, hU, hsub, hinj, hP, hd, hav,
    fun l h1 h2 => ?_, ?_⟩
  · have := hl (σ.symm l) fun e => hne (by rw [← e, σ.apply_symm_apply])
    rw [σ.apply_symm_apply] at this
    exact this.symm
  · have h1' : σ.symm l ≠ i := fun e => h1 (by rw [← e, σ.apply_symm_apply])
    have h2' : σ.symm l ≠ j := fun e => h2 (by rw [← e, σ.apply_symm_apply])
    have hd' := hothers (σ.symm l) h1' h2'
    rwa [← hl _ h2', σ.apply_symm_apply] at hd'
  · rw [hset, σ.symm_apply_apply, hl i hij, pair_comm (range (γ j))]

/-- Property. The numbering of the circles and their parametrisations enter a handleslide neither
before it nor after it. -/
theorem IsSmoothHandleslide.renumber {p q : ℕ} {δ : Fin p → Circle → S} {δ' : Fin q → Circle → S}
    (h : IsSmoothHandleslide avoid γ γ') (τ : Fin n ≃ Fin p) (τ' : Fin m ≃ Fin q)
    (hδ : ∀ l, range (δ (τ l)) = range (γ l)) (hδ' : ∀ l, range (δ' (τ' l)) = range (γ' l)) :
    IsSmoothHandleslide avoid δ δ' := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, hav, hothers, hset⟩ := h
  refine ⟨τ.symm.trans (σ.trans τ'), τ i, τ j, τ.injective.ne hij, fun l hne => ?_, U, P, hU, hsub,
    hinj, hP, hd, hav, fun l h1 h2 => ?_, ?_⟩
  · obtain ⟨l, rfl⟩ := τ.surjective l
    simpa [hδ, hδ'] using hl l fun e => hne (congrArg τ e)
  · obtain ⟨l, rfl⟩ := τ.surjective l
    exact (hδ l).symm ▸ hothers l (fun e => h1 (congrArg τ e)) fun e => h2 (congrArg τ e)
  · simpa [hδ, hδ'] using hset

/-- Property. A handleslide needs two circles in the family. -/
theorem IsSmoothHandleslide.two_le (h : IsSmoothHandleslide avoid γ γ') : 2 ≤ n := by
  obtain ⟨-, i, j, hij, -⟩ := h
  by_contra h2
  exact hij (Fin.ext (by omega))

/-- Property. The new circle of a handleslide is disjoint from all the old ones, as the pair of
pants meets no further circle and its three boundary circles are disjoint. -/
theorem IsSmoothHandleslide.exists_disjoint [T2Space S] (h : IsSmoothHandleslide avoid γ γ') :
    ∃ l' : Fin m, ∀ l, Disjoint (range (γ' l')) (range (γ l)) := by
  obtain ⟨σ, i, j, hij, -, P, hP, -, hothers, hset⟩ := h.isCircleHandleslide
  obtain ⟨-, hiz, hjz⟩ := Manifold3.SphereSlide.disjoint_of_boundary_eq hP.injective hset
  refine ⟨σ j, fun l => ?_⟩
  by_cases hi : l = i
  · exact hi ▸ hiz.symm
  by_cases hj : l = j
  · exact hj ▸ hjz.symm
  refine (hothers l hi hj).mono_left ?_
  have hmem : range (γ' (σ j)) ∈
      ({range (γ i), range (γ j), range (γ' (σ j))} : Set (Set S)) := by simp
  simp only [Function.comp_apply] at hset
  rw [← hset] at hmem
  rcases hmem with e | e | e <;> exact e.trans_subset (image_subset_range P _)

/-- Property. A handleslide changes the family. -/
theorem IsSmoothHandleslide.range_ne [T2Space S] (h : IsSmoothHandleslide avoid γ γ') :
    range (range ∘ γ') ≠ range (range ∘ γ) := fun e => by
  obtain ⟨l', hl'⟩ := h.exists_disjoint
  obtain ⟨l, hl⟩ := (e ▸ mem_range_self l' : range (γ' l') ∈ range (range ∘ γ))
  have h' := hl' l
  rw [← hl, Function.comp_apply, disjoint_self] at h'
  exact (range_nonempty (γ l)).ne_empty h'

/-- Non-example. No family is obtained from itself by a handleslide. -/
theorem not_isSmoothHandleslide_self [T2Space S] (δ : Fin n → Circle → S) :
    ¬ IsSmoothHandleslide avoid δ δ := fun h => h.range_ne rfl

/-- Property. An isotopy ends with circles off the avoided set. -/
theorem IsSmoothCircleIsotopy.disjoint_avoid (h : IsSmoothCircleIsotopy avoid γ γ') (q : Fin m) :
    Disjoint (range (γ' q)) avoid := by
  obtain ⟨F, -, -, h1, ht⟩ := h
  obtain ⟨i, hi⟩ := (h1.symm ▸ mem_range_self q : range (γ' q) ∈ _)
  exact hi ▸ ((ht 1 (by norm_num)).1 i).2

/-- Property. A handleslide leaves one of the circles where it was. -/
theorem IsSmoothHandleslide.exists_common (h : IsSmoothHandleslide avoid γ γ') :
    ∃ q, range (γ' q) ∈ range (range ∘ γ) := by
  obtain ⟨σ, i, j, hij, hl, -⟩ := h
  exact ⟨σ i, i, (hl i hij).symm⟩

/-- Property. A handleslide of circles off the avoided set ends with circles off it, the new one
lying on the pair of pants. -/
theorem IsSmoothHandleslide.disjoint_avoid (h : IsSmoothHandleslide avoid γ γ')
    (ha : ∀ l, Disjoint (range (γ l)) avoid) (q : Fin m) : Disjoint (range (γ' q)) avoid := by
  obtain ⟨σ, i, j, -, hl, U, P, -, -, -, -, -, hav, -, hset⟩ := h
  obtain ⟨l, rfl⟩ := σ.surjective q
  by_cases hj : l = j
  · subst hj
    refine hav.mono_left ?_
    have hmem : range (γ' (σ l)) ∈ ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4),
        P '' Metric.sphere 1 (1 / 4)} : Set (Set S)) := by
      rw [hset]
      simp
    rcases hmem with e | e | e <;> rw [e] <;>
      exact image_mono fun ζ hζ => mem_discWithHoles_two_of_mem_sphere (by tauto)
  · exact hl l hj ▸ ha l

/-- Property. The new circle of a handleslide, which is disjoint from all the old ones, is smoothly
embedded: it bounds a smoothly embedded pair of pants. -/
theorem IsSmoothHandleslide.exists_isSmoothEmbedding [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    (h : IsSmoothHandleslide avoid γ γ') :
    ∃ (q : Fin m) (δ : Circle → S), (∀ l, Disjoint (range (γ' q)) (range (γ l))) ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ ∧ range δ = range (γ' q) := by
  obtain ⟨q, hq⟩ := h.exists_disjoint
  obtain ⟨σ, i, j, -, hl, U, P, hU, hsub, hinj, hP, hd, -, -, hset⟩ := h
  have hqj : q = σ j := by
    obtain ⟨l, rfl⟩ := σ.surjective q
    by_contra hne
    have h' := hq l
    rw [hl l fun e => hne (e ▸ rfl), disjoint_self] at h'
    exact (range_nonempty (γ l)).ne_empty h'
  -- the image of a round circle on the pair of pants is smoothly embedded
  have key (c : ℂ) (r : ℝ) (hr : 0 < r) (hcr : Metric.sphere c r ⊆ Manifold3.discWithHoles 2) :
      ∃ δ : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ ∧
        range δ = P '' Metric.sphere c r := by
    have hmem (u : Circle) : c + r * u ∈ Metric.sphere c r := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.le]
    have hU' (u : Circle) : c + r * u ∈ U := hsub (hcr (hmem u))
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle => c + r * (u : ℂ) := by
      have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => c + r * z :=
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
      exact h1.comp Manifold.contMDiff_circle_coe
    have hPu (u : Circle) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P (c + r * u) :=
      (hP _ (hU' u)).contMDiffAt (hU.mem_nhds (hU' u))
    refine ⟨fun u => P (c + r * u), Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
      (fun u => (hPu u).comp u (hcoe u)) (fun u v huv => ?_) fun u => ?_, ?_⟩
    · have := hinj (hU' u) (hU' v) huv
      exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel this))
    · have hexp : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun u : Circle => P (c + r * u)) u :=
        ((hPu u).comp u (hcoe u)).mdifferentiableAt (by simp)
      rw [← Circle.exp_arg u] at hexp ⊢
      refine Manifold.injective_mfderiv_of_comp_circleExp hexp ?_
      have hγ : HasDerivAt (fun θ : ℝ => c + r * (Circle.exp θ : ℂ))
          (r * (Complex.exp (Complex.arg u * Complex.I) * Complex.I)) (Complex.arg u) := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := Complex.arg u)).mul_const Complex.I).cexp
        simpa [Circle.coe_exp] using (this.const_mul (r : ℂ)).const_add c
      refine HeegaardFloer.SmoothEmbedding.mfderiv_comp_ne_zero_of_injective (f := P)
        (γ := fun θ : ℝ => c + r * (Circle.exp θ : ℂ)) ((hPu _).mdifferentiableAt (by simp))
        hγ.differentiableAt.mdifferentiableAt (hd _ (hU' _)) ?_
      rw [mfderiv_eq_fderiv]
      intro h0
      have h1 := congrArg (fun L => L 1) (hγ.hasFDerivAt.fderiv.symm.trans h0)
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
        (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero) h1
    · ext x
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨_, hmem u, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have hz' : ‖(z - c) / r‖ = 1 := by
          rw [norm_div, mem_sphere_iff_norm.1 hz, Complex.norm_real, Real.norm_of_nonneg hr.le,
            div_self hr.ne']
        exact ⟨⟨(z - c) / r, mem_sphere_zero_iff_norm.2 hz'⟩, congrArg P (by
          change c + r * ((z - c) / r) = z
          rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel])⟩
  have hmem : range (γ' q) ∈ ({range (γ i), range (γ j), range (γ' (σ j))} : Set (Set S)) := by
    simp [hqj]
  rw [← hset] at hmem
  obtain ⟨δ, hδ, hr⟩ : ∃ δ : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ ∧
      range δ = range (γ' q) := by
    rcases hmem with e | e | e <;> rw [e] <;> refine key _ _ (by norm_num) fun ζ hζ =>
      mem_discWithHoles_two_of_mem_sphere (by tauto)
  exact ⟨q, δ, hq, hδ, hr⟩

end Families

section Presentations

open PointedDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}
  {z : Fin D.k → D.Surface} {K : Knot.Link (𝓡 3) M 1}

/-- Example. The meridian and the longitude on the Clifford torus with one basepoint are a
diagram of the three-sphere. -/
theorem isDiagramOf_cliffordDiagram :
    CliffordDiagram.diagram.IsDiagramOf (Manifold.sphereOrientation 3) :=
  ⟨CliffordDiagram.lowerBody, CliffordDiagram.upperBody, CliffordDiagram.inclusion,
    CliffordDiagram.isComplexHeegaardDiagram⟩

/-- Example. With a second basepoint they are a diagram of the round unknot. -/
theorem isKnotDiagramOf_cliffordDiagram :
    CliffordDiagram.diagram.IsKnotDiagramOf (Manifold.sphereOrientation 3)
      (fun _ => CliffordDiagram.zPoint) Knot.cliffordUnknot :=
  ⟨CliffordDiagram.lowerBody, CliffordDiagram.upperBody, CliffordDiagram.inclusion,
    CliffordDiagram.isComplexHeegaardDiagram, CliffordDiagram.isKnotDiagram⟩

/-- Property. A diagram of a knot is a diagram of the manifold, with either family of basepoints
off all circles, and with two families of distinct points. -/
theorem PointedDiagram.IsKnotDiagramOf.isDiagramOf_and_basepoints (h : D.IsKnotDiagramOf o z K) :
    D.IsDiagramOf o ∧ Function.Injective z ∧ Disjoint (range D.w) (range z) ∧
      ∀ i, z i ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper := by
  obtain ⟨H₁, H₂, ι, hc, hk⟩ := h
  refine ⟨⟨H₁, H₂, ι, hc⟩, fun i j e => hk.isPointed.2.basepoint_injective (congrArg ι e),
    disjoint_left.2 ?_, fun i hi => ?_⟩
  · rintro _ ⟨i, rfl⟩ ⟨j, e⟩
    exact disjoint_left.1 hk.disjoint_basepoints ⟨i, rfl⟩ ⟨j, congrArg ι e⟩
  · refine (hk.isPointed.2.basepoint_mem i).2 ?_
    simp only [mem_union, Manifold3.mem_circleSet] at hi ⊢
    refine hi.imp ?_ ?_ <;> rintro ⟨j, u, e⟩ <;>
      exact ⟨Fin.cast D.genus_add_k_sub_one.symm j, u, congrArg ι (by simpa using e)⟩

/-- Non-example. With the basepoints themselves as the second family a diagram is a diagram of
no knot. -/
theorem not_isKnotDiagramOf_w : ¬ D.IsKnotDiagramOf o D.w K := by
  rintro ⟨H₁, H₂, ι, hc, hk⟩
  exact disjoint_left.1 hk.disjoint_basepoints
    ⟨⟨0, hc.isPointed.basepoint_pos⟩, rfl⟩ ⟨_, rfl⟩

/-- Property. A manifold with a diagram is compact. -/
theorem PointedDiagram.IsDiagramOf.compactSpace (h : D.IsDiagramOf o) : CompactSpace M := by
  obtain ⟨H₁, H₂, ι, hc⟩ := h
  obtain ⟨hu, ⟨e₁, -⟩, ⟨e₂, -⟩⟩ := hc.isPointed.isHeegaardSplitting
  have : CompactSpace (Manifold3.handlebody D.genus) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody _)
  have := (isCompact_iff_compactSpace.2 e₁.symm.compactSpace).union
    (isCompact_iff_compactSpace.2 e₂.symm.compactSpace)
  exact ⟨hu ▸ this⟩

/-- Non-example. Euclidean space has no diagram. -/
theorem not_isDiagramOf_euclideanSpace (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ D.IsDiagramOf o := fun h =>
  haveI := h.compactSpace
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) isCompact_univ

/-- Non-example. Two parallel circles on the torus with one basepoint are no diagram of the
three-sphere. -/
theorem not_isDiagramOf_parallelDiagram :
    ¬ GenusOneDiagrams.parallelDiagram.IsDiagramOf (Manifold.sphereOrientation 3) := by
  rintro ⟨H₁, H₂, ι, h⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨D₁, hD₁, hs₁, -, hb₁⟩ := h.isPointed.lower_bounds ⟨0, Nat.one_pos⟩
  obtain ⟨D₂, hD₂, hs₂, -, hb₂⟩ := h.isPointed.upper_bounds ⟨0, Nat.one_pos⟩
  exact ParallelCircles.false_of_discs h.isPointed.isHeegaardSplitting
    h.complexStructure.isEmbedding h.complexStructure.range_eq (c := 1) (c' := Circle.exp Real.pi)
    hD₁.continuous hs₁ hb₁ hD₂.continuous hs₂ hb₂

/-- Property. The complex orientation is the boundary orientation of the handlebody in which the
lower circles bound discs: where a lower and an upper circle cross, their velocities make a
positive frame of the surface exactly when, with a normal pointing out of that handlebody
appended, they make one of the manifold. -/
theorem PointedDiagram.IsDiagramOf.exists_oriented_crossings (h : D.IsDiagramOf o) :
    ∃ (H₁ H₂ : Set M) (ι : D.Surface → M), range ι = H₁ ∩ H₂ ∧
      (∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, range F ⊆ H₁ ∧ Continuous F ∧
        ∀ (x : Metric.closedBall (0 : ℂ) 1) (u : Circle), (x : ℂ) = u →
          F x = ι (D.lower i u)) ∧
      ∀ i j s t, D.lower i s = D.upper j t → ∃ ε : ℤˣ,
        Manifold3.IsHeegaardCrossing o H₁ H₂ (ι ∘ D.lower i) (ι ∘ D.upper j) s t ε ∧
          0 < ((ε : ℤ) : ℝ) * ((starRingEnd ℂ) (HeegaardFloer.velocity (D.lower i) s) *
            HeegaardFloer.velocity (D.upper j) t).im := by
  obtain ⟨H₁, H₂, ι, hc⟩ := h
  refine ⟨H₁, H₂, ι, hc.complexStructure.range_eq, fun i => ?_, fun i j s t e => ?_⟩
  · obtain ⟨F, hF, hs, -, hb⟩ := hc.isPointed.lower_bounds (Fin.cast D.genus_add_k_sub_one.symm i)
    exact ⟨F, hs, hF.continuous, fun x u hx => by simpa using hb x u hx⟩
  · obtain ⟨ε, hε⟩ := hc.exists_crossing (Fin.cast D.genus_add_k_sub_one.symm i)
      (Fin.cast D.genus_add_k_sub_one.symm j) s t (by simpa using congrArg ι e)
    simp only [Fin.cast_cast, Fin.cast_eq_self] at hε
    refine ⟨ε, hε, hc.complexStructure.frame _ _ _ _ ε (fun h0 => ?_) (fun h0 => ?_) hε⟩ <;>
      exact D.transverse i j s t e (by simp [h0])

/-- Property. A knot leaves the handlebody in which the lower circles bound at every point of `w`
and returns to it at every point of `z`. -/
theorem PointedDiagram.IsKnotDiagramOf.exists_leaves_lower (h : D.IsKnotDiagramOf o z K) :
    ∃ (H₁ : Set M) (ι : D.Surface → M), Function.Injective ι ∧
      (∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, range F ⊆ H₁ ∧ Continuous F ∧
        ∀ (x : Metric.closedBall (0 : ℂ) 1) (u : Circle), (x : ℂ) = u →
          F x = ι (D.lower i u)) ∧
      ∀ m, ∃ s t δ : ℝ, 0 < δ ∧ K 0 s = ι (D.w m) ∧ K 0 t = ι (z m) ∧ ∀ u ∈ Ioo 0 δ,
        K 0 (s - u) ∈ H₁ ∧ K 0 (s + u) ∉ H₁ ∧ K 0 (t - u) ∉ H₁ ∧ K 0 (t + u) ∈ H₁ := by
  obtain ⟨H₁, H₂, ι, hc, hk⟩ := h
  have hu : H₁ ∪ H₂ = univ := hk.isPointed.1.isHeegaardSplitting.1
  have hin : ∀ x, x ∉ H₂ → x ∈ H₁ := fun x hx =>
    (eq_univ_iff_forall.1 hu x).resolve_right hx
  refine ⟨H₁, ι, hc.complexStructure.isEmbedding.injective, fun i => ?_, fun m => ?_⟩
  · obtain ⟨F, hF, hs, -, hb⟩ := hc.isPointed.lower_bounds (Fin.cast D.genus_add_k_sub_one.symm i)
    exact ⟨F, hs, hF.continuous, fun x u hx => by simpa using hb x u hx⟩
  · obtain ⟨s, t, δ, hδ, hs, ht, hK⟩ := hk.crosses m
    exact ⟨s, t, δ, hδ, hs, ht, fun u hu' =>
      ⟨hin _ (hK u hu').1, (hK u hu').2.1, (hK u hu').2.2.1, hin _ (hK u hu').2.2.2⟩⟩

/-- Property. Trading the two families of basepoints reverses the knot. -/
theorem PointedDiagram.IsKnotDiagramOf.reverse (h : D.IsKnotDiagramOf o z K)
    (h₁ : Function.Injective z)
    (h₂ : ∀ m, z m ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j))
    (h₃ : ∀ p ∉ ⋃ i, range (D.lower i),
      ∃! m, z m ∈ connectedComponentIn (⋃ i, range (D.lower i))ᶜ p)
    (h₄ : ∀ p ∉ ⋃ j, range (D.upper j),
      ∃! m, z m ∈ connectedComponentIn (⋃ j, range (D.upper j))ᶜ p) :
    PointedDiagram.IsKnotDiagramOf { D with
      w := z, w_injective := h₁, w_notMem := h₂, lower_component := h₃, upper_component := h₄ }
      o D.w K.reverse := by
  obtain ⟨H₁, H₂, ι, hc, hk⟩ := h
  refine ⟨H₁, H₂, ι, { hc with isPointed := hk.isPointed.2 }, ?_⟩
  refine ⟨hk.isPointed.symm, fun m => ?_, hk.disjoint_basepoints.symm, ?_, ?_, ?_⟩
  · obtain ⟨s, t, δ, hδ, hs, ht, hK⟩ := hk.crosses m
    refine ⟨-t, -s, δ, hδ, ?_, ?_, fun u hu => ?_⟩
    · rw [Knot.Link.reverse_apply, neg_neg]; exact ht
    · rw [Knot.Link.reverse_apply, neg_neg]; exact hs
    · obtain ⟨a, b, c, d⟩ := hK u hu
      simp only [Knot.Link.reverse_apply, neg_sub, sub_neg_eq_add, neg_add_rev, neg_neg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rwa [add_comm]
      · rwa [neg_add_eq_sub]
      · rwa [add_comm]
      · rwa [neg_add_eq_sub]
  · rw [Knot.Link.carrier_reverse, union_comm]; exact hk.carrier_inter
  · rw [Knot.Link.carrier_reverse]; exact hk.lower_arcs
  · rw [Knot.Link.carrier_reverse]; exact hk.upper_arcs

/-- Property. With the two families of circles traded a diagram presents the manifold with the
opposite orientation. -/
theorem PointedDiagram.IsDiagramOf.dual (h : D.IsDiagramOf o) : (Duality.dual D).IsDiagramOf (-o) :=
  let ⟨H₁, H₂, ι, hc⟩ := h
  ⟨H₂, H₁, ι, hc.exchange⟩

/-- Example. **A diagram of the trefoil.** Two waves on the torus that cross three times, with one
basepoint of each kind, are an admissible diagram of a knot isotopic to the torus knot with the
angles `2 t` and `3 t`. -/
theorem exists_isKnotDiagramOf_trefoil :
    ∃ K, (Knot.torusKnot 3 2 (by decide)).IsotopicB K ∧
      FurtherTheory.TrefoilDiagram.diagram.IsAdmissible ∧
      FurtherTheory.TrefoilDiagram.diagram.IsKnotDiagramOf (Manifold.sphereOrientation 3)
        (fun _ => FurtherTheory.TrefoilDiagram.zPoint) K := by
  have e : ∀ p, ![FurtherTheory.TrefoilDiagram.embedding p] =
      fun _ => FurtherTheory.TrefoilDiagram.embedding p :=
    fun p => funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have hc := FurtherTheory.TrefoilDiagram.isComplexHeegaardDiagram
  have hk := FurtherTheory.TrefoilDiagram.isKnotDiagram
  rw [e] at hc
  rw [e, e] at hk
  exact ⟨_, Manifold3.TrefoilDiagram.isotopic_torusKnot_knot,
    FurtherTheory.TrefoilDiagram.isAdmissible_diagram, _, _, _, hc, hk⟩

/-- Example. The torus with the horizontal and vertical lines of a grid diagram, with its `O`s and
`X`s as basepoints, is an admissible diagram of every knot that the grid presents. -/
theorem isKnotDiagramOf_grid {n : ℕ} (hn : n ≠ 0) {G : Grid.Diagram n}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : G.Presents K) :
    (Grid.torusDiagram G.transpose hn).IsAdmissible ∧
      (Grid.torusDiagram G.transpose hn).IsKnotDiagramOf (Manifold.sphereOrientation 3)
        (fun i => Grid.squareCentre n i (G.transpose.X i)) K :=
  let ⟨φ, _, hc, hd⟩ := Grid.exists_knotDiagram_of_presents hn hK
  ⟨Grid.isAdmissible_torusDiagram _ hn, _, _, φ ∘ Grid.cliffordInclusion, hc, hd⟩

section SphereCircle

open HeegaardFloer (SphereCircleModel.Space SphereCircleModel.orientation)

attribute [local instance] HeegaardFloer.SphereCircleModel.fact_finrank
  HeegaardFloer.SphereCircleModel.chartedSpace HeegaardFloer.SphereCircleModel.isManifold

/-- Example. Two parallel circles on the torus with one basepoint are a diagram of `S² × S¹`.  With
a second basepoint on the other side of the lower circle they are a diagram of a knot that runs once
around the circle. -/
theorem exists_isKnotDiagramOf_parallelDiagram :
    GenusOneDiagrams.parallelDiagram.IsDiagramOf SphereCircleModel.orientation ∧
      ∃ K : Knot.Link (𝓡 3) SphereCircleModel.Space 1, (∀ t, (K 0 t).2 = Circle.exp (-t)) ∧
        GenusOneDiagrams.parallelDiagram.IsKnotDiagramOf SphereCircleModel.orientation
          (fun _ => HeegaardFloer.AngleTorus.mk (Circle.exp (-(Real.pi / 2))) 1) K :=
  ⟨⟨_, _, _, SphereCircleKnot.isComplexHeegaardDiagram⟩,
    SphereCircleKnot.core 0 (Real.pi / 2), fun _ => rfl, _, _, _,
    SphereCircleKnot.isComplexHeegaardDiagram,
    SphereCircleKnot.isKnotDiagram_core Real.pi_div_two_pos (by linarith [Real.pi_pos])⟩

/-- Non-example. With both basepoints between the same two circles they are a diagram of no knot
that winds around the circle. -/
theorem not_isKnotDiagramOf_parallelDiagram {K : Knot.Link (𝓡 3) SphereCircleModel.Space 1} {n : ℤ}
    (hn : n ≠ 0) (hK : ∀ t, (K 0 t).2 = Circle.exp (n * t)) {z : HeegaardFloer.AngleTorus}
    (hz : 0 < (z.1 : ℂ).im) (o : Manifold.Orientation (𝓡 3) SphereCircleModel.Space) :
    ¬ GenusOneDiagrams.parallelDiagram.IsKnotDiagramOf o (fun _ => z) K :=
  fun ⟨_, _, _, hc, hk⟩ => SphereCircleKnot.not_isKnotDiagram_of_winding
    hc.complexStructure.isEmbedding hc.complexStructure.range_eq
    (p := GenusOneDiagrams.secondPoint) (by
      simp [GenusOneDiagrams.secondPoint, HeegaardFloer.AngleTorus.mk, Circle.coe_exp]) hz hn hK hk

end SphereCircle

end Presentations

section Maps

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S']

/-- Example. The identity preserves orientation. -/
theorem isOrientationPreservingOn_id (s : Set S) : IsOrientationPreservingOn (id : S → S) s :=
  fun x _ => by
    rw [mfderiv_id]
    change (0 : ℝ) < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]

/-- Property. The inverse of an orientation-preserving diffeomorphism preserves orientation. -/
theorem isOrientationPreservingOn_symm (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (h : IsOrientationPreservingOn e univ) : IsOrientationPreservingOn e.symm univ := by
  intro y _
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e ∘ e.symm) y =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm y)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm y) :=
    mfderiv_comp y ((e.contMDiff _).mdifferentiableAt (by simp))
      ((e.symm.contMDiff _).mdifferentiableAt (by simp))
  have he : (e ∘ e.symm : S' → S') = id := funext e.apply_symm_apply
  rw [he, mfderiv_id] at h1
  set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm y) with hA
  set B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm y with hB
  have h2 : A.det * B.det = 1 := by
    rw [show A.det * B.det = (A.comp B).det from (LinearMap.det_comp _ _).symm]
    have h3 : A.comp B = ContinuousLinearMap.id ℝ ℂ := h1.symm
    rw [h3]
    simp [ContinuousLinearMap.det]
  have hpos : 0 < A.det := h _ (mem_univ _)
  change 0 < B.det
  nlinarith

/-- A diffeomorphism carries an isotopy of circles to an isotopy of circles. -/
theorem IsSmoothCircleIsotopy.comp_diffeomorph [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S'] {avoid : Set S} {n m : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (h : IsSmoothCircleIsotopy avoid γ γ') :
    IsSmoothCircleIsotopy (e '' avoid) (fun i => e ∘ γ i) fun i => e ∘ γ' i := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  have key : ∀ {p q : ℕ} (δ : Fin p → Circle → S) (δ' : Fin q → Circle → S),
      range (range ∘ δ) = range (range ∘ δ') →
        range (range ∘ fun i => e ∘ δ i) = range (range ∘ fun i => e ∘ δ' i) := by
    intro p q δ δ' hd
    have he : ∀ {r : ℕ} (ε : Fin r → Circle → S),
        range (range ∘ fun i => e ∘ ε i) = image e '' range (range ∘ ε) := fun ε => by
      rw [← range_comp]
      exact congrArg range (funext fun i => range_comp e (ε i))
    rw [he, he, hd]
  refine ⟨fun i => e ∘ F i, fun i => e.contMDiff.comp (hF i),
    key (fun i u => F i (0, u)) γ h0, key (fun i u => F i (1, u)) γ' h1, fun t hts =>
      ⟨fun i => ⟨((ht t hts).1 i).1.diffeomorph_comp e, ?_⟩, fun i j hij => ?_⟩⟩
  · rw [show (range fun u => (e ∘ F i) (t, u)) = e '' range fun u => F i (t, u) from
      range_comp e _]
    exact disjoint_image_of_injective e.injective ((ht t hts).1 i).2
  · change Disjoint (range fun u => (e ∘ F i) (t, u)) (range fun u => (e ∘ F j) (t, u))
    rw [show (range fun u => (e ∘ F i) (t, u)) = e '' range fun u => F i (t, u) from
        range_comp e _,
      show (range fun u => (e ∘ F j) (t, u)) = e '' range fun u => F j (t, u) from range_comp e _]
    exact disjoint_image_of_injective e.injective ((ht t hts).2 hij)

/-- A diffeomorphism carries a handleslide to a handleslide. -/
theorem IsSmoothHandleslide.comp_diffeomorph {avoid : Set S} {n m : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (h : IsSmoothHandleslide avoid γ γ') :
    IsSmoothHandleslide (e '' avoid) (fun i => e ∘ γ i) fun i => e ∘ γ' i := by
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, hav, hothers, hset⟩ := h
  refine ⟨σ, i, j, hij, fun l hne => ?_, U, e ∘ P, hU, hsub,
    fun z hz w hw he => hinj hz hw (e.injective he), e.contMDiff.comp_contMDiffOn hP,
    fun ζ hζ => ?_, ?_, fun l h1 h2 => ?_, ?_⟩
  · rw [range_comp, range_comp, hl l hne]
  · have hPd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ :=
      ((hP ζ hζ).contMDiffAt (hU.mem_nhds hζ)).mdifferentiableAt (by simp)
    rw [mfderiv_comp ζ ((e.contMDiff _).mdifferentiableAt (by simp)) hPd]
    exact ((e.mfderivToContinuousLinearEquiv (by simp) (P ζ)).injective).comp (hd ζ hζ)
  · rw [image_comp]
    exact disjoint_image_of_injective e.injective hav
  · rw [image_comp, range_comp]
    exact disjoint_image_of_injective e.injective (hothers l h1 h2)
  · have := congrArg (fun T : Set (Set S) => image e '' T) hset
    simp only [image_insert_eq, image_singleton] at this
    simpa only [image_comp, range_comp] using this

/-- A biholomorphism as a diffeomorphism of the underlying real surfaces. -/
def realDiffeo (e : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S') : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S' where
  toEquiv := e.toEquiv
  contMDiff_toFun x := ⟨(e.contMDiff x).1, (e.contMDiff x).2.restrict_scalars ℝ⟩
  contMDiff_invFun x := ⟨(e.symm.contMDiff x).1, (e.symm.contMDiff x).2.restrict_scalars ℝ⟩

end Maps

namespace PointedDiagram

variable (D : PointedDiagram) (z : Set D.Surface) (D' : PointedDiagram) (z' : Set D'.Surface)

instance : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface :=
  HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface

/-- Example. A diagram is diffeomorphic to itself, by the identity. -/
theorem areDiffeomorphic_self : AreDiffeomorphic D z D z :=
  ⟨Diffeomorph.refl _ _ _, ⟨by simpa using isOrientationPreservingOn_id univ, by simp; rfl,
    by simp; rfl, by simp⟩, by simp⟩

/-- Property. The inverse of a diffeomorphism of diagrams is one. -/
theorem IsPointedDiffeomorphism.symm {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    (h : IsPointedDiffeomorphism D D' e) : IsPointedDiffeomorphism D' D e.symm := by
  obtain ⟨ho, hl, hu, hw⟩ := h
  refine ⟨isOrientationPreservingOn_symm e ho, ?_, ?_, by rw [← hw, image_image]; simp⟩
  all_goals
    rw [show ∀ (p : ℕ) (δ : Fin p → Circle → D'.Surface),
      (range fun i => range (e.symm ∘ δ i)) = image e.symm '' range (range ∘ δ) from fun p δ => by
        rw [← range_comp]; exact congrArg range (funext fun i => range_comp e.symm (δ i))]
  · rw [← hl, ← range_comp]
    exact congrArg range (funext fun i => by simp [← range_comp, Function.comp_def])
  · rw [← hu, ← range_comp]
    exact congrArg range (funext fun i => by simp [← range_comp, Function.comp_def])

/-- Property. Being diffeomorphic is symmetric. -/
theorem AreDiffeomorphic.symm (h : AreDiffeomorphic D z D' z') : AreDiffeomorphic D' z' D z := by
  obtain ⟨e, he, hz⟩ := h
  exact ⟨e.symm, IsPointedDiffeomorphism.symm D D' he, by rw [← hz, image_image]; simp⟩

/-- Property. Diffeomorphic diagrams have the same numbers of basepoints and of circles. -/
theorem AreDiffeomorphic.card_eq (h : AreDiffeomorphic D z D' z') :
    D'.k = D.k ∧ D'.d = D.d ∧ D'.genus = D.genus := by
  obtain ⟨e, ⟨-, hl, -, hw⟩, -⟩ := h
  have hk : D'.k = D.k := by
    have h1 := congrArg Set.ncard hw
    rwa [ncard_image_of_injective _ (show Function.Injective e from e.injective),
      ncard_range_of_injective D.w_injective,
      ncard_range_of_injective D'.w_injective, Nat.card_fin, Nat.card_fin, eq_comm] at h1
  have hd : D'.d = D.d := by
    have h1 := ncard_range_range (δ := fun i => e ∘ D.lower i) fun i j hij => by
      change Disjoint (range (e ∘ D.lower i)) (range (e ∘ D.lower j))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective e.injective (D.lower_disjoint hij)
    rw [show range (range ∘ fun i => e ∘ D.lower i) = range (range ∘ D'.lower) from hl,
      ncard_range_range D'.lower_disjoint] at h1
    exact h1
  have := D.d_add_one
  have := D'.d_add_one
  exact ⟨hk, hd, by omega⟩

/-- Example. A diagram whose further points lie off its circles is isotopic to itself. -/
theorem isIsotopic_self (hz : ∀ x ∈ z, x ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) :
    IsIsotopic D z D z := by
  have key : ∀ δ : Fin D.d → Circle → D.Surface,
      (∀ i, range (δ i) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) →
        ∀ i, Disjoint (range (δ i)) (range D.w ∪ z) := fun δ hδ i =>
    disjoint_left.2 fun x hx hm => hm.elim
      (fun hm => by
        obtain ⟨m, rfl⟩ := hm
        exact D.w_notMem m (hδ i hx))
      fun hm => hz x hm (hδ i hx)
  refine ⟨Diffeomorph.refl _ _ _, by simp, by simp, ?_, ?_⟩
  · exact isSmoothCircleIsotopy_refl D.lower_isSmoothEmbedding D.lower_disjoint
      (key _ fun i => subset_union_of_subset_left (subset_iUnion (fun i => range (D.lower i)) i) _)
  · exact isSmoothCircleIsotopy_refl D.upper_isSmoothEmbedding D.upper_disjoint
      (key _ fun i => subset_union_of_subset_right (subset_iUnion (fun i => range (D.upper i)) i) _)

/-- Property. An isotopy of diagrams may be run backwards. -/
theorem IsIsotopic.symm (h : IsIsotopic D z D' z') : IsIsotopic D' z' D z := by
  obtain ⟨e, hw, hz, hl, hu⟩ := h
  have key : ∀ (δ : Fin D.d → Circle → D.Surface) (δ' : Fin D'.d → Circle → D'.Surface),
      Pairwise (fun i j => Disjoint (range (δ' i)) (range (δ' j))) →
      IsSmoothCircleIsotopy (range D'.w ∪ z') (fun i => e ∘ δ i) δ' →
        IsSmoothCircleIsotopy (range D.w ∪ z) (fun i => e.symm ∘ δ' i) δ := by
    intro δ δ' hdis hiso
    have hn := hiso.card_eq hdis
    obtain ⟨ε, hε, hrev⟩ := hiso.exists_reverse
    have h1 := (isSmoothCircleIsotopy_congr hn.symm hε.symm rfl hrev).comp_diffeomorph
      (realDiffeo e.symm)
    have hset : realDiffeo e.symm '' (range D'.w ∪ z') = range D.w ∪ z := by
      change e.symm '' (range D'.w ∪ z') = _
      rw [← hw, ← hz, image_union, image_image, image_image]
      simp
    have hδ : (fun i => realDiffeo e.symm ∘ e ∘ δ i) = δ := by
      funext i u
      exact e.symm_apply_apply (δ i u)
    rw [hset, hδ] at h1
    exact h1
  exact ⟨e.symm, by rw [← hw, image_image]; simp, by rw [← hz, image_image]; simp,
    key _ _ D'.lower_disjoint hl, key _ _ D'.upper_disjoint hu⟩

/-- Property. An isotopy keeps the numbers of circles and basepoints and the genus. -/
theorem IsIsotopic.card_eq (h : IsIsotopic D z D' z') :
    D'.k = D.k ∧ D'.d = D.d ∧ D'.genus = D.genus := by
  obtain ⟨e, hw, -, hl, -⟩ := h
  have hk : D'.k = D.k := by
    have h1 := congrArg Set.ncard hw
    rwa [ncard_image_of_injective _ (show Function.Injective e from e.injective),
      ncard_range_of_injective D.w_injective,
      ncard_range_of_injective D'.w_injective, Nat.card_fin, Nat.card_fin, eq_comm] at h1
  have hd := hl.card_eq D'.lower_disjoint
  have := D.d_add_one
  have := D'.d_add_one
  exact ⟨hk, hd.symm, by omega⟩

/-- Property. A stabilisation adds one circle to each family and a handle to the surface and keeps
the basepoints. -/
theorem IsStabilisation.card_eq (h : IsStabilisation D z D' z') :
    D'.k = D.k ∧ D'.d = D.d + 1 ∧ D'.genus = D.genus + 1 := by
  obtain ⟨p, a, b, c, f, hp, -, hs, ht, -, -, -, hl, -, hw, -⟩ := h
  simp only [mem_union, not_or, mem_iUnion, not_exists] at hp
  have hinj : InjOn f {p}ᶜ := hs ▸ f.injOn
  have hk : D'.k = D.k := by
    have h1 := congrArg Set.ncard hw
    have hsub : range D.w ⊆ {p}ᶜ := fun x hx e =>
      hp.1.2 ((mem_singleton_iff.1 e) ▸ hx)
    rwa [(hinj.mono hsub).ncard_image, ncard_range_of_injective D.w_injective,
      ncard_range_of_injective D'.w_injective, Nat.card_fin, Nat.card_fin, eq_comm] at h1
  have hsub : ∀ i, range (D.lower i) ⊆ {p}ᶜ := fun i x hx e =>
    hp.1.1.1 i ((mem_singleton_iff.1 e) ▸ hx)
  have hd : D'.d = D.d + 1 := by
    have hdis : Pairwise fun i j => Disjoint (range (f ∘ D.lower i)) (range (f ∘ D.lower j)) :=
      fun i j hij => by
        change Disjoint (range (f ∘ D.lower i)) (range (f ∘ D.lower j))
        rw [range_comp, range_comp, disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
        exact disjoint_left.1 (D.lower_disjoint hij) hx
          (hinj (hsub j hy) (hsub i hx) hyx ▸ hy)
    have hnot : range (D'.lower a) ∉ range fun i => range (f ∘ D.lower i) := by
      rintro ⟨i, hi⟩
      have hx : f (D.lower i 1) ∈ range (D'.lower a) := hi ▸ mem_range_self (1 : Circle)
      have hy : f (D.lower i 1) ∈ f.target :=
        f.map_source (hs.symm ▸ hsub i (mem_range_self 1))
      rw [ht] at hy
      exact hy (Or.inl hx)
    have h1 := congrArg Set.ncard hl
    rw [ncard_range_range D'.lower_disjoint, ncard_insert_of_notMem hnot (finite_range _)] at h1
    rw [h1]
    exact congrArg (· + 1) (ncard_range_range hdis)
  have := D.d_add_one
  have := D'.d_add_one
  exact ⟨hk, hd, by omega⟩

/-- Non-example. No diagram is a stabilisation of itself. -/
theorem not_isStabilisation_self : ¬ IsStabilisation D z D z := fun h => by
  have := (IsStabilisation.card_eq D z D z h).2.1
  omega

/-- Property. A stabilisation carries the basepoints to the basepoints. -/
theorem IsStabilisation.eq_range_w (h : IsStabilisation D (range D.w) D' z') :
    z' = range D'.w := by
  obtain ⟨p, a, b, c, f, -, -, -, -, -, -, -, -, -, hw, hz⟩ := h
  exact hz.symm.trans hw

/-- Property. In a stabilised diagram one lower and one upper circle meet each other in one point
and the other circles of the two families not at all. -/
theorem IsStabilisation.exists_inter_iUnion_eq (h : IsStabilisation D z D' z') :
    ∃ a b c, range (D'.lower a) ∩ ⋃ j, range (D'.upper j) = {c} ∧
      (⋃ i, range (D'.lower i)) ∩ range (D'.upper b) = {c} := by
  obtain ⟨a, b, c, hc, ha, hb⟩ := h.exists_new_circles
  have hc' : c ∈ range (D'.lower a) ∩ range (D'.upper b) := hc ▸ mem_singleton c
  refine ⟨a, b, c, subset_antisymm ?_ ?_, subset_antisymm ?_ ?_⟩
  · rintro x ⟨hx, hx'⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    obtain rfl : j = b := of_not_not fun hne => disjoint_left.1 (ha j hne) hx hj
    exact hc ▸ ⟨hx, hj⟩
  · exact singleton_subset_iff.2 ⟨hc'.1, mem_iUnion.2 ⟨b, hc'.2⟩⟩
  · rintro x ⟨hx', hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    obtain rfl : i = a := of_not_not fun hne => disjoint_left.1 (hb i hne) hi hx
    exact hc ▸ ⟨hi, hx⟩
  · exact singleton_subset_iff.2 ⟨mem_iUnion.2 ⟨a, hc'.1⟩, hc'.2⟩

/-- Property. In a stabilisation further points that are off the old curves are off all the new
ones. -/
theorem IsStabilisation.notMem_curves (h : IsStabilisation D z D' z')
    (hz : ∀ x ∈ z, x ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) :
    ∀ x ∈ z', x ∉ (⋃ i, range (D'.lower i)) ∪ ⋃ j, range (D'.upper j) := by
  obtain ⟨p, a, b, c, f, hp, -, hs, ht, -, -, -, hl, hu, -, hzz⟩ := h
  simp only [mem_union, not_or, mem_iUnion, not_exists] at hp hz
  rw [← hzz]
  rintro _ ⟨x, hx, rfl⟩ hmem
  have hxs : x ∈ f.source := by
    rw [hs]
    exact fun e => hp.2 ((mem_singleton_iff.1 e) ▸ hx)
  have hft := f.map_source hxs
  rw [ht] at hft
  have old : ∀ (δ : Fin D.d → Circle → D.Surface), (∀ i, p ∉ range (δ i)) →
      ∀ i, f x ∈ range (f ∘ δ i) → x ∈ range (δ i) := by
    rintro δ hδ i ⟨u, hu'⟩
    refine ⟨u, f.injOn ?_ hxs hu'⟩
    rw [hs]
    exact fun e => hδ i ⟨u, e⟩
  simp only [mem_union, mem_iUnion] at hmem
  rcases hmem with ⟨i, hi⟩ | ⟨i, hi⟩
  · have : range (D'.lower i) ∈
        insert (range (D'.lower a)) (range fun i => range (f ∘ D.lower i)) :=
      hl ▸ mem_range_self i
    rcases this with e | ⟨l, e⟩
    · exact hft (Or.inl (e ▸ hi))
    · exact (hz x hx).1 l (old D.lower hp.1.1.1 l
        (show f x ∈ range (f ∘ D.lower l) from (Set.ext_iff.1 e.symm (f x)).1 hi))
  · have : range (D'.upper i) ∈
        insert (range (D'.upper b)) (range fun i => range (f ∘ D.upper i)) :=
      hu ▸ mem_range_self i
    rcases this with e | ⟨l, e⟩
    · exact hft (Or.inr (e ▸ hi))
    · exact (hz x hx).2 l (old D.upper hp.1.1.2 l
        (show f x ∈ range (f ∘ D.upper l) from (Set.ext_iff.1 e.symm (f x)).1 hi))

/-- Property. A handleslide of diagrams may be undone. -/
theorem IsHandleslide.symm (h : IsHandleslide D z D' z') : IsHandleslide D' z' D z := by
  obtain ⟨e, hw, hz, h⟩ := h
  have same : ∀ (δ : Fin D.d → Circle → D.Surface) (δ' : Fin D'.d → Circle → D'.Surface),
      (range fun i => range (e ∘ δ i)) = range (range ∘ δ') →
        (range fun i => range (e.symm ∘ δ' i)) = range (range ∘ δ) := by
    intro δ δ' hδ
    rw [show (range fun i => range (e.symm ∘ δ' i)) = image e.symm '' range (range ∘ δ') by
        rw [← range_comp]; exact congrArg range (funext fun i => range_comp e.symm (δ' i)),
      ← hδ, ← range_comp]
    exact congrArg range (funext fun i => by simp [← range_comp, Function.comp_def])
  have slid : ∀ (δ : Fin D.d → Circle → D.Surface) (δ' : Fin D'.d → Circle → D'.Surface),
      IsSmoothHandleslide (range D'.w ∪ z') (fun i => e ∘ δ i) δ' →
        IsSmoothHandleslide (range D.w ∪ z) (fun i => e.symm ∘ δ' i) δ := by
    intro δ δ' hδ
    have h1 := hδ.symm.comp_diffeomorph (realDiffeo e.symm)
    have hset : realDiffeo e.symm '' (range D'.w ∪ z') = range D.w ∪ z := by
      change e.symm '' (range D'.w ∪ z') = _
      rw [← hw, ← hz, image_union, image_image, image_image]
      simp
    have hcomp : (fun i => realDiffeo e.symm ∘ e ∘ δ i) = δ := by
      funext i u
      exact e.symm_apply_apply (δ i u)
    rw [hset, hcomp] at h1
    exact h1
  refine ⟨e.symm, by rw [← hw, image_image]; simp, by rw [← hz, image_image]; simp, ?_⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨same _ _ h1, slid _ _ h2⟩
  · exact Or.inr ⟨same _ _ h1, slid _ _ h2⟩

/-- Property. Every move may be undone. -/
theorem IsMove.symm (h : IsMove D z D' z') : IsMove D' z' D z := by
  rcases h with h | h | h | h | h
  · exact Or.inl (AreDiffeomorphic.symm D z D' z' h)
  · exact Or.inr (Or.inl (IsIsotopic.symm D z D' z' h))
  · exact Or.inr (Or.inr (Or.inl (IsHandleslide.symm D z D' z' h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- Property. An isotopy of diagrams ends with circles off the further points. -/
theorem IsIsotopic.notMem_curves (h : IsIsotopic D z D' z') :
    ∀ x ∈ z', x ∉ (⋃ i, range (D'.lower i)) ∪ ⋃ j, range (D'.upper j) := by
  obtain ⟨e, -, -, ⟨F, -, -, hl, htl⟩, ⟨G, -, -, hu, htu⟩⟩ := h
  rintro x hx (hm | hm) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  · obtain ⟨q, hq⟩ := (hl.symm ▸ mem_range_self i : range (D'.lower i) ∈ _)
    exact disjoint_left.1 ((htl 1 (by norm_num)).1 q).2 ((Set.ext_iff.1 hq x).2 hi) (Or.inr hx)
  · obtain ⟨q, hq⟩ := (hu.symm ▸ mem_range_self i : range (D'.upper i) ∈ _)
    exact disjoint_left.1 ((htu 1 (by norm_num)).1 q).2 ((Set.ext_iff.1 hq x).2 hi) (Or.inr hx)

/-- Property. A handleslide puts no further point on the new circle: points off the circles stay
off them. -/
theorem IsHandleslide.notMem_curves (h : IsHandleslide D z D' z')
    (hz : ∀ x ∈ z, x ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) :
    ∀ x ∈ z', x ∉ (⋃ i, range (D'.lower i)) ∪ ⋃ j, range (D'.upper j) := by
  obtain ⟨e, -, rfl, h⟩ := h
  have slid : ∀ (δ : Fin D.d → Circle → D.Surface) (δ' : Fin D'.d → Circle → D'.Surface),
      (∀ y ∈ z, ∀ i, y ∉ range (δ i)) →
        IsSmoothHandleslide (range D'.w ∪ e '' z) (fun i => e ∘ δ i) δ' →
          ∀ x ∈ e '' z, ∀ i, x ∉ range (δ' i) := by
    intro δ δ' hδ h x hx q hq
    obtain ⟨σ, i, j, -, hl, U, P, -, -, -, -, -, hav, -, hset⟩ := h
    obtain ⟨y, hy, rfl⟩ := hx
    by_cases hj : σ.symm q = j
    · have hmem : range (δ' (σ j)) ∈ ({P '' Metric.sphere 0 3, P '' Metric.sphere 0 (1 / 4),
          P '' Metric.sphere 1 (1 / 4)} : Set (Set D'.Surface)) := by
        rw [hset]
        simp
      have hq' : e y ∈ range (δ' (σ j)) := by rwa [← hj, σ.apply_symm_apply]
      rcases hmem with e' | e' | e' <;> obtain ⟨ζ, hζ, hζe⟩ := (Set.ext_iff.1 e' (e y)).1 hq' <;>
        exact disjoint_left.1 hav
          (mem_image_of_mem P (mem_discWithHoles_two_of_mem_sphere (ζ := ζ) (by tauto)))
          (hζe ▸ Or.inr ⟨y, hy, rfl⟩)
    · have h1 := hl _ hj
      rw [σ.apply_symm_apply, range_comp] at h1
      obtain ⟨v, hv, hve⟩ := h1 ▸ hq
      exact hδ y hy _ (e.injective hve ▸ hv)
  have same : ∀ (δ : Fin D.d → Circle → D.Surface) (δ' : Fin D'.d → Circle → D'.Surface),
      (∀ y ∈ z, ∀ i, y ∉ range (δ i)) →
        (range fun i => range (e ∘ δ i)) = range (range ∘ δ') →
          ∀ x ∈ e '' z, ∀ i, x ∉ range (δ' i) := by
    rintro δ δ' hδ h x ⟨y, hy, rfl⟩ q hq
    obtain ⟨i, hi⟩ := (h.symm ▸ mem_range_self q : range (δ' q) ∈ _)
    obtain ⟨u, hu⟩ := (Set.ext_iff.1 hi (e y)).2 hq
    exact hδ y hy i ⟨u, e.injective hu⟩
  have hzl : ∀ y ∈ z, ∀ i, y ∉ range (D.lower i) := fun y hy i hm =>
    hz y hy (Or.inl (mem_iUnion.2 ⟨i, hm⟩))
  have hzu : ∀ y ∈ z, ∀ i, y ∉ range (D.upper i) := fun y hy i hm =>
    hz y hy (Or.inr (mem_iUnion.2 ⟨i, hm⟩))
  rintro x hx (hm | hm) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hm <;>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact same _ _ hzl h1 x hx i hi
  · exact slid _ _ hzl h2 x hx i hi
  · exact slid _ _ hzu h2 x hx i hi
  · exact same _ _ hzu h1 x hx i hi

/-- Property. Further points only add a condition: a stabilisation of diagrams with their
basepoints alone is one that respects some further points. -/
theorem isStabilisation_iff_exists {D D' : PointedDiagram} :
    IsStabilisation D (D' := D') ↔
      ∃ (z : Set D.Surface) (z' : Set D'.Surface), IsStabilisation D z D' z' := by
  refine ⟨fun h => ⟨∅, ∅, h⟩, ?_⟩
  rintro ⟨z, z', p, a, b, c, f, hp, hab, hs, ht, hf, hf', ho, hl, hu, hw, -⟩
  exact ⟨p, a, b, c, f, fun h => hp (h.elim Or.inl fun h => absurd h (notMem_empty p)), hab, hs, ht,
    hf, hf', ho, hl, hu, hw, image_empty f⟩

/-- Property. A stabilisation of diagrams with their basepoints alone carries any further points
along, if the point of the connected sum is none of them. -/
theorem IsStabilisation.exists_forall {D D' : PointedDiagram} (h : IsStabilisation D (D' := D')) :
    ∃ p, ∀ z : Set D.Surface, p ∉ z → ∃ z' : Set D'.Surface, IsStabilisation D z D' z' := by
  obtain ⟨p, a, b, c, f, hp, hab, hs, ht, hf, hf', ho, hl, hu, hw, -⟩ := h
  exact ⟨p, fun z hz => ⟨f '' z, p, a, b, c, f, fun h => h.elim (fun h => hp (Or.inl h)) hz, hab,
    hs, ht, hf, hf', ho, hl, hu, hw, rfl⟩⟩

/-- Property. The same for moves: one between diagrams with their basepoints alone is one that
respects some further points. -/
theorem isMove_iff_exists {D D' : PointedDiagram} :
    IsMove D (D' := D') ↔ ∃ (z : Set D.Surface) (z' : Set D'.Surface), IsMove D z D' z' := by
  refine ⟨fun h => ⟨∅, ∅, h⟩, ?_⟩
  have hsub : ∀ {X : Type} (w z : Set X), w ∪ ∅ ⊆ w ∪ z := fun w z =>
    union_subset_union_right w (empty_subset z)
  rintro ⟨z, z', ⟨e, he, -⟩ | ⟨e, hw, -, hl, hu⟩ | ⟨e, hw, -, h⟩ | h | h⟩
  · exact Or.inl ⟨e, he, image_empty e⟩
  · exact Or.inr (Or.inl ⟨e, hw, image_empty e, hl.mono (hsub _ _), hu.mono (hsub _ _)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, hw, image_empty e,
      h.imp (And.imp_right (·.mono (hsub _ _))) (And.imp_right (·.mono (hsub _ _)))⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (isStabilisation_iff_exists.2 ⟨z, z', h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (isStabilisation_iff_exists.2 ⟨z', z, h⟩))))

end PointedDiagram

section Stabilised

open PointedDiagram StabilisedSphere

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- Example. The torus diagram is a stabilisation of the diagram on the sphere, with any further
points other than the point `∞` of the connected sum. -/
theorem isStabilisation_stabilisedSphere {z : Set (OnePoint ℂ)} (hz : OnePoint.infty ∉ z) :
    IsStabilisation baseDiagram z stabilisedDiagram (sumMap '' z) :=
  ⟨OnePoint.infty, (1 : Fin 2), (1 : Fin 2), HeegaardFloer.AngleTorus.mk (Circle.exp Real.pi)
    (Circle.exp Real.pi), sumMap, fun h => h.elim infty_notMem_baseDiagram hz,
    range_firstCircle_inter, rfl, rfl, contMDiffOn_sumMap, contMDiffOn_sumMap_symm,
    fun _ hx => det_mfderiv_sumMap_pos hx, range_lower_stabilisedDiagram,
    range_upper_stabilisedDiagram, image_sumMap_w, rfl⟩

/-- Example. The torus diagram is a stabilisation of the diagram on the sphere with its basepoints
alone. -/
theorem isStabilisation_stabilisedSphere_empty :
    IsStabilisation baseDiagram (D' := stabilisedDiagram) := by
  have h := isStabilisation_stabilisedSphere (notMem_empty OnePoint.infty)
  have e : sumMap '' (∅ : Set (OnePoint ℂ)) = ∅ := image_empty _
  exact e ▸ h

/-- Example. A segment through a crossing is carried along by the stabilisation. -/
theorem isStabilisation_segment :
    IsStabilisation baseDiagram (segmentAt 1) stabilisedDiagram (sumMap '' segmentAt 1) :=
  isStabilisation_stabilisedSphere (infty_notMem_segmentAt 1)

/-- Example. A stabilisation and a destabilisation are moves. -/
theorem isMove_stabilisedSphere : IsMove baseDiagram ∅ stabilisedDiagram ∅ ∧
    IsMove stabilisedDiagram ∅ baseDiagram ∅ :=
  have h := isStabilisation_stabilisedSphere_empty
  ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h)))⟩

/-- Non-example. The torus diagram with the mirror image of the segment in place of the segment
is not a stabilisation, although only the orientation is against it. -/
theorem not_isStabilisation_mirror :
    ¬ IsStabilisation baseDiagram (segmentAt 1) stabilisedDiagram (sumMap '' segmentAt (-1)) := by
  rintro ⟨p, a, b, c, f, hp, hab, hs, ht, hf, -, hor, hl, hu, -, hz⟩
  obtain ⟨x, hx, hsign⟩ := exists_sign_det_nonneg (σ := -1) (by norm_num)
    (fun h => hp (Or.inr h)) (fun h => hp (Or.inl (Or.inl h))) hab hs ht hf hl hu hz
  exact lt_irrefl (0 : ℝ)
    ((hor x hx).trans_le (neg_nonneg.1 (hsign.trans_eq (neg_one_mul _))))

/-- Non-example. The point of the connected sum is no further point, so there is no stabilisation
of a diagram all whose points are further points. -/
theorem not_isStabilisation_univ (D D' : PointedDiagram) (z' : Set D'.Surface) :
    ¬ IsStabilisation D univ D' z' := by
  rintro ⟨p, a, b, c, f, hp, -⟩
  exact hp (Or.inr (mem_univ p))

end Stabilised

/-- Non-example. A circle stays embedded during an isotopy: one in the plane cannot pass from one side
of the imaginary axis to the other through the gap that a single point leaves, where it would have to
shrink to this point. -/
theorem not_isSmoothCircleIsotopy_gap :
    ¬ IsSmoothCircleIsotopy {z : ℂ | z.re = 0 ∧ z ≠ 0}
      (fun (_ : Fin 1) (u : Circle) => (-1 + u / 2 : ℂ))
      fun (_ : Fin 1) (u : Circle) => (1 + u / 2 : ℂ) := by
  rintro ⟨F, hF, h0, h1, ht⟩
  have hc : Continuous fun p => (F 0 p).re := Complex.continuous_re.comp (hF 0).continuous
  have hz (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) (u : Circle) (hu : (F 0 (t, u)).re = 0) :
      F 0 (t, u) = 0 := by
    by_contra hne
    exact disjoint_left.1 ((ht t h).1 0).2 (mem_range_self u) ⟨hu, hne⟩
  have hend (t c : ℝ) (h : (range fun i => range fun u => F i (t, u)) =
      range (range ∘ fun (_ : Fin 1) (u : Circle) => (c + u / 2 : ℂ))) (u : Circle) :
      |(F 0 (t, u)).re - c| ≤ 1 / 2 := by
    obtain ⟨i, hi⟩ := h ▸ mem_range_self (f := fun i => range fun u => F i (t, u)) 0
    obtain ⟨v, hv⟩ := hi.symm ▸ mem_range_self (f := fun u => F 0 (t, u)) u
    have := (Complex.abs_re_le_norm v).trans_eq (Circle.norm_coe v)
    rw [← show (c + v / 2 : ℂ) = F 0 (t, u) from hv]
    simp [abs_div]
    linarith
  obtain ⟨t, h, h', h''⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    {t | ∀ u, (F 0 (t, u)).re ≤ 0} {t | ∀ u, 0 ≤ (F 0 (t, u)).re}
    (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun u => isClosed_le (hc.comp (by fun_prop)) continuous_const)
    (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun u => isClosed_le continuous_const (hc.comp (by fun_prop)))
    (fun t h => by
      by_contra! hn
      simp only [mem_union, mem_ofPred_eq, not_or, not_forall, not_le] at hn
      obtain ⟨⟨u, hu⟩, v, hv⟩ := hn
      obtain ⟨s, hs, hus, hvs, hne⟩ : ∃ s : Set Circle, IsPreconnected s ∧ u ∈ s ∧ v ∈ s ∧
          ∀ w ∈ s, (F 0 (t, w)).re ≠ 0 := by
        by_cases h' : ∃ w, (F 0 (t, w)).re = 0
        · obtain ⟨w, hw⟩ := h'
          exact ⟨{w}ᶜ, (Circle.isPathConnected_compl_singleton w).isConnected.isPreconnected,
            fun e => hu.ne' (e ▸ hw), fun e => hv.ne (e ▸ hw), fun w' h' e =>
              h' (((ht t h).1 0).1.isEmbedding.injective ((hz t h w' e).trans (hz t h w hw).symm))⟩
        · exact ⟨univ, isPreconnected_univ, trivial, trivial, fun w _ e => h' ⟨w, e⟩⟩
      obtain ⟨w, hw, e⟩ := hs.intermediate_value hvs hus (f := fun w => (F 0 (t, w)).re)
        (hc.comp (by fun_prop)).continuousOn ⟨hv.le, hu.le⟩
      exact hne w hw e)
    ⟨0, by norm_num, fun u => by
      have := abs_le.1 (hend 0 (-1) (by simpa using h0) u)
      linarith⟩
    ⟨1, by norm_num, fun u => by
      have := abs_le.1 (hend 1 1 (by simpa using h1) u)
      linarith⟩
  have hzero (u : Circle) : F 0 (t, u) = 0 := hz t h u ((h' u).antisymm (h'' u))
  have := congrArg (fun u : Circle => (u : ℂ).re)
    (((ht t h).1 0).1.isEmbedding.injective ((hzero 1).trans (hzero (-1)).symm))
  norm_num at this

section Sphere

open Canon.Models.RiemannSphereOnePoint PlaneCircles SphereDiagrams

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A family of one moving round circle. -/
theorem isSmoothCircleIsotopy_planeCircle {avoid : Set (OnePoint ℂ)} {c : ℝ → ℂ} {r : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hr : ContDiff ℝ ∞ r) (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r t)
    (hav : ∀ t ∈ Icc (0 : ℝ) 1, Disjoint (range (planeCircle (c t) (r t))) avoid) :
    IsSmoothCircleIsotopy avoid (fun _ : Fin 1 => planeCircle (c 0) (r 0))
      fun _ : Fin 1 => planeCircle (c 1) (r 1) :=
  ⟨fun _ p => planeCircle (c p.1) (r p.1) p.2, fun _ => contMDiff_movingCircle hc hr, rfl, rfl,
    fun t ht => ⟨fun _ => ⟨isSmoothEmbedding_planeCircle (c t) (hpos t ht).ne', hav t ht⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩

/-- Example. A circle about `0` grows by an isotopy off `0` and `∞`. -/
theorem isSmoothCircleIsotopy_grow :
    IsSmoothCircleIsotopy ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ))
      (fun _ : Fin 1 => planeCircle 0 1) fun _ : Fin 1 => planeCircle 0 (3 / 2) := by
  have h := isSmoothCircleIsotopy_planeCircle (c := fun _ => 0) (r := fun t : ℝ => 1 + t / 2)
    (avoid := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}) contDiff_const (by fun_prop)
    (fun t ht => by linarith [ht.1]) fun t ht => by
      rw [disjoint_right]
      rintro _ (rfl | rfl) hm
      · have := (coe_mem_range_planeCircle (by linarith [ht.1] : (0 : ℝ) < 1 + t / 2)).1 hm
        simp at this
        linarith [ht.1]
      · exact infty_notMem_range_planeCircle _ _ hm
  norm_num at h
  norm_num
  exact h

/-- Example. Without points to avoid a circle about `4` moves to a circle about `0`. -/
theorem isSmoothCircleIsotopy_shift :
    IsSmoothCircleIsotopy (∅ : Set (OnePoint ℂ)) (fun _ : Fin 1 => planeCircle 4 1)
      fun _ : Fin 1 => planeCircle 0 1 := by
  have h := isSmoothCircleIsotopy_planeCircle (c := fun t : ℝ => ((4 - 4 * t : ℝ) : ℂ))
    (r := fun _ => 1) (avoid := ∅)
    (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 4 - 4 * t))
    contDiff_const (fun _ _ => one_pos) fun _ _ => disjoint_empty _
  simpa using h

/-- The finite point `0` and the pole, as a point missed by a moving circle. -/
theorem mem_compl_pair {a : ℂ} {S : Set (OnePoint ℂ)} {x : OnePoint ℂ}
    (hS : ({(a : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ)) ⊆ S) (hx : x ∉ S) :
    x ∈ ({(a : OnePoint ℂ), OnePoint.infty}ᶜ : Set (OnePoint ℂ)) := fun h => hx (hS h)

/-- Non-example. A circle that does not go round `0` is not isotopic to one that does, in the
plane without `0`: the avoided points are in the way. -/
theorem not_isSmoothCircleIsotopy_shift :
    ¬ IsSmoothCircleIsotopy ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ))
      (fun _ : Fin 1 => planeCircle 4 1) fun _ : Fin 1 => planeCircle 0 1 := by
  rintro ⟨F, hF, h0, h1, ht⟩
  have e0 : range (fun u => F 0 (0, u)) = range (planeCircle 4 1) := by
    obtain ⟨i, hi⟩ := (h0 ▸ mem_range_self (0 : Fin 1) :
      range (fun u => F 0 (0, u)) ∈ range (range ∘ fun _ : Fin 1 => planeCircle 4 1))
    exact hi.symm
  have e1 : range (fun u => F 0 (1, u)) = range (planeCircle 0 1) := by
    obtain ⟨i, hi⟩ := (h1 ▸ mem_range_self (0 : Fin 1) :
      range (fun u => F 0 (1, u)) ∈ range (range ∘ fun _ : Fin 1 => planeCircle 0 1))
    exact hi.symm
  refine false_of_family (a := 0) (c := 4) (c' := 0) (r := 1) (R := 1) one_pos (by norm_num)
    (by norm_num)
    (F := fun p : unitInterval × Circle => F 0 ((p.1 : ℝ), p.2))
    ((hF 0).continuous.comp (by fun_prop)) (fun p => ?_) ?_ ?_ ?_ ?_
  · exact mem_compl_pair subset_rfl
      (disjoint_left.1 ((ht _ p.1.2).1 0).2 (mem_range_self p.2))
  · simpa using e0
  · simpa using ((ht 0 (by norm_num)).1 0).1.isEmbedding
  · simpa using e1
  · simpa using ((ht 1 (by norm_num)).1 0).1.isEmbedding

/-- Non-example. Circles keep apart during an isotopy: two unnested circles of the plane do not
become nested, although each of them alone could move to its new place. -/
theorem not_isSmoothCircleIsotopy_nest :
    ¬ IsSmoothCircleIsotopy ({OnePoint.infty} : Set (OnePoint ℂ))
      ![planeCircle 0 2, planeCircle 5 1] ![planeCircle 0 2, planeCircle (1 / 2) (1 / 2)] := by
  rintro ⟨F, hF, h0, h1, ht⟩
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hfin : ∀ (i : Fin 2) (t : unitInterval) (u : Circle), F i ((t : ℝ), u) ≠ OnePoint.infty :=
    fun i t u e => disjoint_left.1 ((ht _ t.2).1 i).2 ⟨u, rfl⟩ (by simpa using e)
  choose G hG using fun (i : Fin 2) (p : unitInterval × Circle) =>
    OnePoint.ne_infty_iff_exists.1 (hfin i p.1 p.2)
  have hGc : ∀ i, Continuous (G i) := fun i => by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
    exact ((hF i).continuous.comp (by fun_prop : Continuous fun p : unitInterval × Circle =>
      ((p.1 : ℝ), p.2))).congr fun p => (hG i p).symm
  have hmem : ∀ {t : unitInterval} {i : Fin 2} {c : ℂ} {r : ℝ}, 0 < r →
      range (fun u => F i ((t : ℝ), u)) = range (planeCircle c r) → ∀ z : ℂ,
        (‖z - c‖ = r ↔ ∃ u, G i (t, u) = z) := by
    intro t i c r hr he z
    rw [← coe_mem_range_planeCircle hr, ← he]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, OnePoint.coe_injective ((hG i (t, u)).trans hu)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, (hG i (t, u)).symm⟩
  obtain ⟨b, hb⟩ := (h1.symm ▸ mem_range_self (0 : Fin 2) :
    range (planeCircle 0 2) ∈ range fun i => range fun u => F i (1, u))
  obtain ⟨l, hl⟩ := (h1.symm ▸ mem_range_self (1 : Fin 2) :
    range (planeCircle (1 / 2) (1 / 2)) ∈ range fun i => range fun u => F i (1, u))
  have hbl : b ≠ l := by
    rintro rfl
    have h2 : ((2 : ℂ) : OnePoint ℂ) ∈ range (planeCircle (1 / 2) (1 / 2)) := by
      rw [← hl, hb]
      exact (coe_mem_range_planeCircle two_pos).2 (by norm_num)
    have := (coe_mem_range_planeCircle (by norm_num)).1 h2
    norm_num at this
  obtain ⟨u₁, hu₁⟩ := (hmem (t := 1) (i := l) (c := 1 / 2) (r := 1 / 2) (by norm_num)
    (by simpa using hl) 0).1
    (by norm_num)
  have key : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      (∀ u, 0 < ε * (G b (0, u) - G l (0, u₁)).re) → False := by
    intro ε hε hre
    have hne : ∀ p : unitInterval × Circle, G b p - G l (p.1, u₁) ≠ 0 := fun p e => by
      have hd := (ht _ p.1.2).2 hbl
      refine disjoint_left.1 hd ⟨p.2, rfl⟩ ⟨u₁, ?_⟩
      change F l ((p.1 : ℝ), u₁) = F b ((p.1 : ℝ), p.2)
      rw [← hG l (p.1, u₁), ← hG b p, sub_eq_zero.1 e]
    have hεC : (ε : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    refine Circle.false_of_homotopy_punctured
      (G := fun p => (ε : ℂ) * (G b p - G l (p.1, u₁))) (a := 0) (b := 1)
      (continuous_const.mul ((hGc b).sub ((hGc l).comp (continuous_fst.prodMk continuous_const))))
      (fun p => mul_ne_zero hεC (hne p)) (fun u => ?_) (R := 2) two_pos (fun u v e => ?_) ?_
    · rw [Complex.re_ofReal_mul]
      exact hre u
    · have e' : G b (1, u) = G b (1, v) := by simpa [hu₁, hεC] using e
      refine ((ht 1 (by norm_num)).1 b).1.isEmbedding.injective ?_
      have := congrArg (fun z : ℂ => (z : OnePoint ℂ)) e'
      simpa [hG] using this
    · ext ζ
      have hnε : ‖(ε : ℂ)‖ = 1 := by rcases hε with rfl | rfl <;> norm_num
      constructor
      · rintro ⟨u, rfl⟩
        have := (hmem (t := 1) (i := b) two_pos (by simpa using hb) _).2 ⟨u, rfl⟩
        change ‖(ε : ℂ) * (G b (1, u) - G l (1, u₁))‖ = 2
        rw [hu₁, norm_mul, hnε, one_mul]
        exact this
      · intro hζ
        obtain ⟨u, hu⟩ := (hmem (t := 1) (i := b) two_pos (by simpa using hb) (ζ / ε)).1 (by
          rw [sub_zero, norm_div, hnε, div_one]
          exact hζ)
        exact ⟨u, by change (ε : ℂ) * (G b (1, u) - G l (1, u₁)) = ζ; rw [hu₁, hu, sub_zero,
          mul_div_cancel₀ ζ hεC]⟩
  have hstart : ∀ i, range (fun u => F i (0, u)) = range (planeCircle 0 2) ∨
      range (fun u => F i (0, u)) = range (planeCircle 5 1) := fun i => by
    obtain ⟨q, hq⟩ := (h0 ▸ mem_range_self i :
      range (fun u => F i (0, u)) ∈ range (range ∘ ![planeCircle 0 2, planeCircle 5 1]))
    fin_cases q
    · exact Or.inl hq.symm
    · exact Or.inr hq.symm
  have far : ∀ i j u v, range (fun u => F i (0, u)) = range (planeCircle 5 1) →
      range (fun u => F j (0, u)) = range (planeCircle 0 2) →
      0 < (G i (0, u) - G j (0, v)).re := by
    intro i j u v hi hj
    have a1 := (hmem (t := 0) (i := i) one_pos (by simpa using hi) _).2 ⟨u, rfl⟩
    have a2 := (hmem (t := 0) (i := j) two_pos (by simpa using hj) _).2 ⟨v, rfl⟩
    have b1 := Complex.abs_re_le_norm (G i (0, u) - 5)
    have b2 := Complex.abs_re_le_norm (G j (0, v) - 0)
    rw [a1] at b1
    rw [a2] at b2
    simp at b1 b2
    rw [Complex.sub_re]
    linarith [(abs_le.1 b1).1, (abs_le.1 b2).2]
  rcases hstart b with hb0 | hb0 <;> rcases hstart l with hl0 | hl0
  · have hd : Disjoint (range fun u => F b (0, u)) (range fun u => F l (0, u)) :=
      (ht 0 (by norm_num)).2 hbl
    rw [hb0, hl0] at hd
    exact (range_nonempty _).ne_empty (disjoint_self.1 hd)
  · refine key (-1) (Or.inr rfl) fun u => ?_
    have := far l b u₁ u hl0 hb0
    simp only [Complex.sub_re] at this ⊢
    linarith
  · exact key 1 (Or.inl rfl) fun u => by simpa using far b l u u₁ hb0 hl0
  · have hd : Disjoint (range fun u => F b (0, u)) (range fun u => F l (0, u)) :=
      (ht 0 (by norm_num)).2 hbl
    rw [hb0, hl0] at hd
    exact (range_nonempty _).ne_empty (disjoint_self.1 hd)

/-- Non-example. No isotopy ends at a cusped curve, although this is a simple closed curve: at
every time the circles have a non-zero velocity.  The curve is `x + i y ↦ x + i y (1 - x)`. -/
theorem not_isSmoothCircleIsotopy_cusp {n : ℕ} (avoid : Set (OnePoint ℂ))
    (γ : Fin n → Circle → OnePoint ℂ) :
    ¬ IsSmoothCircleIsotopy avoid γ fun (_ : Fin 1) (u : Circle) =>
      (((u : ℂ).re + (u : ℂ).im * (1 - (u : ℂ).re) * Complex.I : ℂ) : OnePoint ℂ) := by
  set ψ : Circle → OnePoint ℂ := fun u =>
    (((u : ℂ).re + (u : ℂ).im * (1 - (u : ℂ).re) * Complex.I : ℂ) : OnePoint ℂ) with hψ
  rintro ⟨F, hF, -, h1, ht⟩
  obtain ⟨i, hi⟩ := (h1.symm ▸ mem_range_self (0 : Fin 1) :
    range ψ ∈ range fun i => range fun u => F i (1, u))
  obtain ⟨hemb, -⟩ := (ht 1 (by norm_num)).1 i
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (OnePoint ℂ) := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hsm, hv⟩ := contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    (ι := id) IsEmbedding.id contMDiff_id (fun x => by rw [mfderiv_id]; exact fun _ _ h => h)
    (a := fun u => F i (1, u)) (fun _ => rfl) hemb
  have htip : ((1 : ℂ) : OnePoint ℂ) ∈ range fun u => F i (1, u) :=
    (Set.ext_iff.1 hi _).2 ⟨1, by simp [hψ]⟩
  obtain ⟨s, hs⟩ := htip
  refine hv s ?_
  set g : ℝ → ℂ := fun θ => chartAt ℂ (F i (1, s)) (F i (1, s * Circle.exp θ)) with hg
  have hval : ∀ θ, (g θ).re ≤ 1 ∧ |(g θ).im| ≤ 1 - (g θ).re := fun θ => by
    obtain ⟨u, hu⟩ := (Set.ext_iff.1 hi (F i (1, s * Circle.exp θ))).1 ⟨_, rfl⟩
    have he : g θ = (u : ℂ).re + (u : ℂ).im * (1 - (u : ℂ).re) * Complex.I := by
      change chartAt ℂ (F i (1, s)) (F i (1, s * Circle.exp θ)) = _
      rw [show F i (1, s) = ((1 : ℂ) : OnePoint ℂ) from hs, ← hu]
      exact chartZero_coe _
    have h1' : (u : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans_eq (Circle.norm_coe u)
    have h2' : |(u : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe u)
    rw [he]
    constructor
    · simpa using h1'
    · simp [abs_mul, abs_of_nonneg (sub_nonneg.2 h1')]
      nlinarith
  have hg0 : g 0 = 1 := by
    change chartAt ℂ (F i (1, s)) (F i (1, s * Circle.exp 0)) = 1
    rw [Circle.exp_zero, mul_one, show F i (1, s) = ((1 : ℂ) : OnePoint ℂ) from hs]
    exact chartZero_coe _
  change deriv g 0 = 0
  by_cases hd : DifferentiableAt ℝ g 0
  swap
  · exact deriv_zero_of_not_differentiableAt hd
  have hre : HasDerivAt (fun θ => (g θ).re) (deriv g 0).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
  have him : HasDerivAt (fun θ => (g θ).im) (deriv g 0).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
  have hre0 : (deriv g 0).re = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun θ => by
      simpa [hg0] using (hval θ).1) hre
  have him0 : (deriv g 0).re + (deriv g 0).im = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun θ => by
      have := (abs_le.1 (hval θ).2).2
      change (g θ).re + (g θ).im ≤ (g 0).re + (g 0).im
      rw [hg0]
      simp
      linarith) (hre.add him)
  exact Complex.ext hre0 (by simpa [hre0] using him0)

/-- The image in the sphere of a circle of the plane is the round circle. -/
theorem image_sphere_eq {c : ℂ} {r : ℝ} (hr : 0 < r) :
    ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere c r = range (planeCircle c r) := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    refine ⟨?_, fun h => absurd h (infty_notMem_range_planeCircle c r)⟩
    rintro ⟨z, -, hz⟩
    exact absurd hz (OnePoint.coe_ne_infty z)
  | coe z =>
    rw [OnePoint.coe_injective.mem_set_image, mem_sphere_iff_norm, coe_mem_range_planeCircle hr]

/-- The inclusion of the plane in the sphere has an injective derivative. -/
theorem injective_mfderiv_coe (ζ : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) ζ) := by
  have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) ζ
      (ContinuousLinearMap.id ℝ ℂ) := by
    refine ⟨OnePoint.continuous_coe.continuousAt, ?_⟩
    refine (hasFDerivWithinAt_id _ _).congr (fun w _ => ?_) ?_
    · change chartZero ((w : ℂ) : OnePoint ℂ) = w
      rw [chartZero_coe]
    · change chartZero ((ζ : ℂ) : OnePoint ℂ) = ζ
      rw [chartZero_coe]
  rw [h.mfderiv]
  exact fun _ _ h => h

/-- Example. On the sphere without `0`, `1` and `∞` the circle about `1` slides over the circle
about `0` to the circle of radius `3`. -/
theorem isSmoothHandleslide_sphere :
    IsSmoothHandleslide ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} :
      Set (OnePoint ℂ)) slideLower slideLower' := by
  refine ⟨Equiv.refl _, 0, 1, by decide, fun l hl => ?_, univ, ((↑) : ℂ → OnePoint ℂ),
    isOpen_univ, subset_univ _, OnePoint.coe_injective.injOn, contMDiff_coe.contMDiffOn,
    fun ζ _ => injective_mfderiv_coe ζ, ?_, fun l h1 h2 => ?_, ?_⟩
  · fin_cases l
    · rfl
    · exact absurd rfl hl
  · rw [disjoint_right]
    rintro _ (rfl | rfl | rfl) ⟨z, hz, hz'⟩
    · rw [OnePoint.coe_injective hz', Manifold3.mem_discWithHoles_two_iff] at hz
      norm_num at hz
    · rw [OnePoint.coe_injective hz', Manifold3.mem_discWithHoles_two_iff] at hz
      norm_num at hz
    · exact OnePoint.coe_ne_infty z hz'
  · fin_cases l <;> simp_all
  · rw [image_sphere_eq (by norm_num), image_sphere_eq (by norm_num),
      image_sphere_eq (by norm_num)]
    simp only [slideLower, slideLower', Equiv.refl_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext A
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto

/-- A handleslide moves the winding numbers: with `φ` continuous off the avoided set, the winding
numbers of `φ` along the slid circles cannot be zero, zero and one. -/
theorem IsSmoothHandleslide.false_of_degree {avoid : Set (OnePoint ℂ)} {n : ℕ}
    {γ γ' : Fin n → Circle → OnePoint ℂ} (h : IsSmoothHandleslide avoid γ γ')
    (hγ : ∀ l, IsEmbedding (γ l)) (hγ' : ∀ l, IsEmbedding (γ' l)) {φ : OnePoint ℂ → Circle}
    (hφ : ContinuousOn φ avoidᶜ)
    (hold : ∀ l, ∃ D : C(Circle, Circle), (∀ u, D u = φ (γ l u)) ∧ Circle.degree D = 0)
    (hnew : ∀ l, range (γ' l) ∈ range (range ∘ γ) ∨
      ∃ D : C(Circle, Circle), (∀ u, D u = φ (γ' l u)) ∧ Circle.degree D = 1) : False := by
  obtain ⟨σ, hσ⟩ := h.isCircleHandleslide
  obtain ⟨l', hl'⟩ := h.exists_disjoint
  obtain ⟨i, j, -, hl, hdeg⟩ := hσ.exists_units_degree hγ (fun l => hγ' (σ l))
    (hφ.mono fun x hx => hx.2)
  obtain ⟨A, hA, hA0⟩ := hold i
  obtain ⟨B, hB, hB0⟩ := hold j
  rcases hnew (σ j) with hin | ⟨C, hC, hC1⟩
  · have hall : ∀ q, range (γ' q) ∈ range (range ∘ γ) := fun q => by
      by_cases hq : σ.symm q = j
      · rwa [← σ.apply_symm_apply q, hq]
      · have := hl _ hq
        simp only [Function.comp_apply, σ.apply_symm_apply] at this
        exact this ▸ mem_range_self _
    obtain ⟨q, hq⟩ := hall l'
    have hd := hl' q
    rw [← hq, Function.comp_apply, disjoint_self] at hd
    exact (range_nonempty (γ q)).ne_empty hd
  · obtain ⟨ε₁, ε₂, ε₃, he⟩ := hdeg A B C hA hB (fun u => hC u)
    rw [hA0, hB0, hC1] at he
    simp at he

/-- The hypothesis on the old and new circles of the two non-examples below. -/
theorem exists_degree_of_far {a : ℂ} (ha : 2 ≤ a.re) (ha' : ‖a‖ < 3) :
    (∀ l, ∃ D : C(Circle, Circle), (∀ u, D u = sphereDirection a (slideLower l u)) ∧
      Circle.degree D = 0) ∧
    ∀ l, range (slideLower' l) ∈ range (range ∘ slideLower) ∨
      ∃ D : C(Circle, Circle), (∀ u, D u = sphereDirection a (slideLower' l u)) ∧
        Circle.degree D = 1 := by
  have hzero : ∀ c : ℂ, c.re ≤ 1 → ∃ D : C(Circle, Circle),
      (∀ u, D u = sphereDirection a (planeCircle c (1 / 4) u)) ∧ Circle.degree D = 0 := by
    intro c hc
    refine exists_degree_sphereDirection (by norm_num) ?_
    have h' := (neg_le_abs (c - a).re).trans (Complex.abs_re_le_norm (c - a))
    rw [Complex.sub_re] at h'
    linarith
  refine ⟨fun l => ?_, fun l => ?_⟩
  · fin_cases l
    · exact hzero 0 (by simp)
    · exact hzero 1 (by simp)
  · fin_cases l
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr (exists_degree_sphereDirection_inside (by simpa using ha'))

/-- Non-example. The pair of pants may not contain an avoided point: with `2` avoided as well the
slide over the circle about `0` to the circle of radius `3` is impossible. -/
theorem not_isSmoothHandleslide_avoid :
    ¬ IsSmoothHandleslide ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      ((2 : ℂ) : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ)) slideLower slideLower' :=
  fun h => by
    obtain ⟨hold, hnew⟩ := exists_degree_of_far (a := 2) (by simp) (by norm_num)
    refine h.false_of_degree (fun l => (slideBefore.lower_isSmoothEmbedding l).isEmbedding)
      (fun l => (slideAfter.lower_isSmoothEmbedding l).isEmbedding)
      ((continuousOn_sphereDirection 2).mono (compl_subset_compl.2 ?_)) hold hnew
    rintro _ (rfl | rfl) <;> simp

/-- The circles of radius `1 / 4` about `0`, `1` and of radius `1 / 8` about `2`. -/
noncomputable abbrev threeCircles : Fin 3 → Circle → OnePoint ℂ :=
  ![planeCircle 0 (1 / 4), planeCircle 1 (1 / 4), planeCircle 2 (1 / 8)]

/-- The circles of radius `1 / 4` about `0`, of radius `3` about `0` and of radius `1 / 8` about
`2`. -/
noncomputable abbrev threeCircles' : Fin 3 → Circle → OnePoint ℂ :=
  ![planeCircle 0 (1 / 4), planeCircle 0 3, planeCircle 2 (1 / 8)]

/-- Non-example. The pair of pants may not contain a further circle of the family: with a small
circle about `2` in the family the slide of the circle about `1` to the circle of radius `3` is
impossible, although it would avoid `0`, `1` and `∞`. -/
theorem not_isSmoothHandleslide_further :
    ¬ IsSmoothHandleslide ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} :
      Set (OnePoint ℂ)) threeCircles threeCircles' := by
  rintro ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hd, hav, hothers, hset⟩
  have h14 : (0 : ℝ) < 1 / 4 := by norm_num
  have h18 : (0 : ℝ) < 1 / 8 := by norm_num
  have hj1 : j = 1 := by
    by_contra hne
    have hm : ((5 / 4 : ℂ) : OnePoint ℂ) ∈ range (threeCircles' (σ 1)) :=
      hl 1 (Ne.symm hne) ▸ (coe_mem_range_planeCircle h14).2 (by norm_num)
    generalize σ 1 = q at hm
    fin_cases q
    · exact absurd ((coe_mem_range_planeCircle h14).1 hm) (by norm_num)
    · exact absurd ((coe_mem_range_planeCircle three_pos).1 hm) (by norm_num)
    · exact absurd ((coe_mem_range_planeCircle h18).1 hm) (by norm_num)
  subst hj1
  have hσ : σ 1 = 1 := by
    by_contra hne
    have hne' : σ.symm 1 ≠ 1 := fun e => hne ((σ.symm_apply_eq.1 e).symm)
    have hm : ((3 : ℂ) : OnePoint ℂ) ∈ range (threeCircles (σ.symm 1)) := by
      rw [← hl _ hne', σ.apply_symm_apply]
      exact (coe_mem_range_planeCircle three_pos).2 (by norm_num)
    generalize σ.symm 1 = q at hm
    fin_cases q
    · exact absurd ((coe_mem_range_planeCircle h14).1 hm) (by norm_num)
    · exact absurd ((coe_mem_range_planeCircle h14).1 hm) (by norm_num)
    · exact absurd ((coe_mem_range_planeCircle h18).1 hm) (by norm_num)
  have key : ∀ (l : Fin 3) (a : ℂ), l ≠ i → l ≠ 1 →
      (a : OnePoint ℂ) ∈ range (threeCircles l) → ‖a‖ < 3 →
      (∀ m : Fin 3, m ≠ l → ∃ D : C(Circle, Circle),
        (∀ u, D u = sphereDirection a (threeCircles m u)) ∧ Circle.degree D = 0) → False := by
    intro l a hli hl1 ha ha3 hdeg
    have h2 : IsSmoothHandleslide ({(a : OnePoint ℂ), OnePoint.infty} : Set (OnePoint ℂ))
        ![threeCircles i, threeCircles 1] ![threeCircles i, threeCircles' (σ 1)] := by
      refine ⟨Equiv.refl _, 0, 1, by decide, fun m hm => ?_, U, P, hU, hsub, hinj, hP, hd, ?_,
        fun m h1 h2 => ?_, ?_⟩
      · fin_cases m
        · rfl
        · exact absurd rfl hm
      · rw [disjoint_right]
        rintro _ (rfl | rfl) hm
        · exact disjoint_left.1 (hothers l hli hl1) hm ha
        · exact disjoint_left.1 hav hm (by simp)
      · fin_cases m <;> simp_all
      · simpa using hset
    refine h2.false_of_degree (fun m => ?_) (fun m => ?_)
      (continuousOn_sphereDirection a) (fun m => ?_) fun m => ?_
    · fin_cases m
      · fin_cases i <;> exact isEmbedding_planeCircle _ (by norm_num)
      · exact isEmbedding_planeCircle _ (by norm_num)
    · fin_cases m
      · fin_cases i <;> exact isEmbedding_planeCircle _ (by norm_num)
      · simpa [hσ] using isEmbedding_planeCircle 0 (by norm_num : (3 : ℝ) ≠ 0)
    · fin_cases m
      · exact hdeg i (Ne.symm hli)
      · exact hdeg 1 (Ne.symm hl1)
    · fin_cases m
      · exact Or.inl ⟨0, rfl⟩
      · refine Or.inr ?_
        simpa [hσ] using exists_degree_sphereDirection_inside (c := 0) (r := 3)
          (a := a) (by simpa using ha3)
  fin_cases i
  · refine key 2 (17 / 8) (by decide) (by decide)
      ((coe_mem_range_planeCircle h18).2 (by norm_num)) (by norm_num) fun m hm => ?_
    fin_cases m
    · exact exists_degree_sphereDirection h14 (by norm_num)
    · exact exists_degree_sphereDirection h14 (by norm_num)
    · exact absurd rfl hm
  · exact hij rfl
  · refine key 0 (1 / 4) (by decide) (by decide)
      ((coe_mem_range_planeCircle h14).2 (by norm_num)) (by norm_num) fun m hm => ?_
    fin_cases m
    · exact absurd rfl hm
    · exact exists_degree_sphereDirection h14 (by norm_num)
    · exact exists_degree_sphereDirection h18 (by norm_num)

/-- Non-example. A handleslide moves only one circle: it cannot also shrink the circle it slides
over. -/
theorem not_isSmoothHandleslide_both :
    ¬ IsSmoothHandleslide ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty} :
      Set (OnePoint ℂ)) slideLower ![planeCircle 0 (1 / 8), planeCircle 0 3] := by
  rintro ⟨σ, i, j, hij, hl, -⟩
  have hm := hl i hij
  have hi : ∀ q, ∃ z : ℂ, ((z : OnePoint ℂ) ∈ range (slideLower q)) ∧ ‖z‖ ≠ 1 / 8 ∧ ‖z‖ ≠ 3 := by
    intro q
    fin_cases q
    · exact ⟨1 / 4, (coe_mem_range_planeCircle (by norm_num)).2 (by norm_num), by norm_num,
        by norm_num⟩
    · exact ⟨5 / 4, (coe_mem_range_planeCircle (by norm_num)).2 (by norm_num), by norm_num,
        by norm_num⟩
  obtain ⟨z, hz, h8, h3⟩ := hi i
  rw [← hm] at hz
  generalize σ i = q at hz
  fin_cases q
  · exact h8 (by simpa using (coe_mem_range_planeCircle (by norm_num)).1 hz)
  · exact h3 (by simpa using (coe_mem_range_planeCircle three_pos).1 hz)

/-- Non-example. Complex conjugation of the sphere reverses orientation. -/
theorem not_isOrientationPreservingOn_conjSphere :
    ¬ IsOrientationPreservingOn SphereSymmetries.conjSphere univ := fun h => by
  have h' := h ((0 : ℂ) : OnePoint ℂ) (mem_univ _)
  change 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (SphereSymmetries.extend Complex.conjCLE)
    ((0 : ℂ) : OnePoint ℂ) : ℂ →L[ℝ] ℂ).det at h'
  rw [SphereSymmetries.mfderiv_extend _ fun z => map_inv₀ (starRingEnd ℂ) z] at h'
  have e : ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
  exact absurd (lt_of_lt_of_eq h' e) (by norm_num)

/-- Example. The half turn `z ↦ -z` preserves orientation. -/
theorem isOrientationPreservingOn_negSphere :
    IsOrientationPreservingOn SphereSymmetries.negSphere univ := fun x _ => by
  change 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (SphereSymmetries.extend (ContinuousLinearEquiv.neg ℝ))
    x : ℂ →L[ℝ] ℂ).det
  rw [SphereSymmetries.mfderiv_extend _ fun z => by simp]
  change 0 < LinearMap.det (-LinearMap.id : ℂ →ₗ[ℝ] ℂ)
  rw [← neg_one_smul ℝ LinearMap.id, LinearMap.det_smul, LinearMap.det_id]
  simp [Complex.finrank_real_complex]

namespace PointedDiagram

open SphereSymmetries

/-- Example. The identity is a diffeomorphism of every pointed diagram. -/
theorem isPointedDiffeomorphism_refl (D : PointedDiagram) :
    IsPointedDiffeomorphism D D (Diffeomorph.refl _ _ _) :=
  ⟨isOrientationPreservingOn_id univ, rfl, rfl, by simp⟩

/-- Non-example. Conjugation keeps both circles and both basepoints of `crossedDiagram` but is no
diffeomorphism of the diagram, as it reverses orientation. -/
theorem not_isPointedDiffeomorphism_conjSphere :
    ¬ IsPointedDiffeomorphism crossedDiagram crossedDiagram conjSphere :=
  fun h => not_isOrientationPreservingOn_conjSphere h.1

/-- Non-example. The identity is no diffeomorphism between diagrams with different basepoints. -/
theorem not_isPointedDiffeomorphism_basepoint :
    ¬ IsPointedDiffeomorphism crossedDiagram shiftedBasepointDiagram
      (Diffeomorph.refl 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞) := fun h => by
  obtain ⟨m, hm⟩ := (h.2.2.2 ▸ mem_image_of_mem _ (mem_range_self (1 : Fin 2)) :
    ((3 : ℂ) : OnePoint ℂ) ∈ range shiftedBasepointDiagram.w)
  have hm' := OnePoint.coe_injective hm
  fin_cases m <;> norm_num at hm'

/-- Example. The half turn carries `crossedDiagram` to `mirroredDiagram`, fixing `∞`. -/
theorem areDiffeomorphic_mirrored :
    AreDiffeomorphic crossedDiagram {OnePoint.infty} mirroredDiagram {OnePoint.infty} := by
  have hcirc : ∀ c : ℂ, range (negSphere ∘ planeCircle c 1) = range (planeCircle (-c) 1) :=
    fun c => range_sphereExtend_comp _ _ (fun z => norm_neg z) c one_pos
  refine ⟨negSphere, ⟨isOrientationPreservingOn_negSphere, ?_, ?_, ?_⟩, ?_⟩
  · simpa [Function.comp_def] using hcirc 0
  · simpa [Function.comp_def] using hcirc (1 / 2)
  · rw [← range_comp]
    refine congrArg range (funext fun m => ?_)
    fin_cases m <;> rfl
  · exact image_singleton

/-- Non-example. A diagram with one further point is not diffeomorphic to itself with none: the
further points are carried along. -/
theorem not_areDiffeomorphic_empty (D : PointedDiagram) (x : D.Surface) :
    ¬ AreDiffeomorphic D {x} D ∅ :=
  fun ⟨e, _, he⟩ => (he ▸ mem_image_of_mem e (mem_singleton x) : e x ∈ (∅ : Set D.Surface))

/-- Property. A diffeomorphism of diagrams carries points of upper circles to points of upper
circles. -/
theorem AreDiffeomorphic.subset_upper {D D' : PointedDiagram} {z : Set D.Surface}
    {z' : Set D'.Surface} (h : AreDiffeomorphic D z D' z') (hz : z ⊆ ⋃ i, range (D.upper i)) :
    z' ⊆ ⋃ i, range (D'.upper i) := by
  obtain ⟨e, ⟨-, -, hu, -⟩, rfl⟩ := h
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 (hz hx)
  obtain ⟨j, hj⟩ := (hu ▸ mem_range_self i :
    range (e ∘ D.upper i) ∈ range (range ∘ D'.upper))
  simp only [Function.comp_apply] at hj
  exact mem_iUnion.2 ⟨j, hj ▸ mem_range_self u⟩

/-- Property. The same for lower circles. -/
theorem AreDiffeomorphic.subset_lower {D D' : PointedDiagram} {z : Set D.Surface}
    {z' : Set D'.Surface} (h : AreDiffeomorphic D z D' z') (hz : z ⊆ ⋃ i, range (D.lower i)) :
    z' ⊆ ⋃ i, range (D'.lower i) := by
  obtain ⟨e, ⟨-, hl, -, -⟩, rfl⟩ := h
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 (hz hx)
  obtain ⟨j, hj⟩ := (hl ▸ mem_range_self i :
    range (e ∘ D.lower i) ∈ range (range ∘ D'.lower))
  simp only [Function.comp_apply] at hj
  exact mem_iUnion.2 ⟨j, hj ▸ mem_range_self u⟩

/-- Non-example. The pair of pants of a handleslide holds no further point, so nothing can be
slid when every point of the surface is one. -/
theorem not_isHandleslide_univ (D D' : PointedDiagram) (z' : Set D'.Surface) :
    ¬ IsHandleslide D univ D' z' := by
  rintro ⟨e, -, rfl, h⟩
  have hz : (3 : ℂ) ∈ Manifold3.discWithHoles 2 :=
    Manifold3.mem_discWithHoles_two_iff.2 (by norm_num)
  rcases h with ⟨-, _, _, _, -, -, _, P, -, -, -, -, -, hd, -⟩ |
      ⟨-, _, _, _, -, -, _, P, -, -, -, -, -, hd, -⟩ <;>
    exact disjoint_left.1 hd (mem_image_of_mem P hz)
      (Or.inr ⟨e.symm (P 3), mem_univ _, e.apply_symm_apply _⟩)

end PointedDiagram

end Sphere

section Symmetries

open GenusOneDiagrams TorusSymmetries TorusCircles

/-- Non-example. The reflection `(u, v) ↦ (u⁻¹, v)` keeps both circles and the basepoint of the
crossed diagram on the torus but is no diffeomorphism of the diagram, as it reverses orientation. -/
theorem not_isPointedDiffeomorphism_reflection :
    ¬ PointedDiagram.IsPointedDiffeomorphism (crossDiagram Real.pi exp_pi_ne_one)
      (crossDiagram Real.pi exp_pi_ne_one) reflection := fun h => by
  have h' := lt_of_lt_of_eq (h.1 (HeegaardFloer.AngleTorus.mk 1 1) (mem_univ _))
    (det_mfderiv_reflection _)
  norm_num at h'

/-- Non-example. The half turn keeps both circles and preserves orientation but moves the
basepoint of the crossed diagram, so it is no diffeomorphism of the diagram either. -/
theorem not_isPointedDiffeomorphism_halfTurn :
    ¬ PointedDiagram.IsPointedDiffeomorphism (crossDiagram Real.pi exp_pi_ne_one)
      (crossDiagram Real.pi exp_pi_ne_one) halfTurn := fun h => by
  obtain ⟨m, hm⟩ := (h.2.2.2 ▸ mem_image_of_mem _ (mem_range_self (0 : Fin 1)) :
    halfTurn ((crossDiagram Real.pi exp_pi_ne_one).w 0) ∈
      range (crossDiagram Real.pi exp_pi_ne_one).w)
  have h' : Circle.exp (-(Real.pi / 2)) = (Circle.exp (-(Real.pi / 2)))⁻¹ := congrArg Prod.snd hm
  have := congrArg (fun u : Circle => (u : ℂ).im) h'
  rw [← Circle.exp_neg] at this
  simp [Circle.coe_exp] at this
  norm_num at this

end Symmetries

section Diagrams

open scoped Real
open PointedDiagram
open Canon.Models.RiemannSphereOnePoint PlaneCircles SphereDiagrams GenusOneDiagrams

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- Example. On the sphere with basepoints `0`, `1`, `5` and the further point `∞` the lower
circle about `1` slides over the lower circle about `0` to the one of radius `3`. -/
theorem isHandleslide_slide :
    IsHandleslide slideBefore {OnePoint.infty} slideAfter {OnePoint.infty} := by
  refine ⟨Diffeomorph.refl _ _ _, image_id _, image_id _, Or.inr ⟨rfl, Equiv.refl _, 0, 1,
    by decide, fun l hl => ?_, univ, ((↑) : ℂ → OnePoint ℂ), isOpen_univ, subset_univ _,
    OnePoint.coe_injective.injOn, contMDiff_coe.contMDiffOn, fun ζ _ => injective_mfderiv_coe ζ,
    ?_, fun l h1 h2 => ?_, ?_⟩⟩
  · fin_cases l
    · rfl
    · exact absurd rfl hl
  · rw [disjoint_right]
    rintro x (⟨m, rfl⟩ | hx) ⟨z, hz, hz'⟩
    · rw [OnePoint.coe_injective hz', Manifold3.mem_discWithHoles_two_iff] at hz
      fin_cases m <;> norm_num [threePoints] at hz
    · exact OnePoint.coe_ne_infty z (hz'.trans (mem_singleton_iff.1 hx))
  · fin_cases l <;> simp_all
  · rw [image_sphere_eq (by norm_num), image_sphere_eq (by norm_num),
      image_sphere_eq (by norm_num)]
    ext A
    simp [slideLower, slideLower']
    tauto

/-- Example. In genus two, with one basepoint: the lower circles of a diagram of the three-sphere
meet the upper ones in pairs, and after a slide one lower circle meets both upper circles. -/
theorem exists_isHandleslide_genus_two :
    ∃ D D' : PointedDiagram, D.genus = 2 ∧ D.k = 1 ∧
      (∀ i j, (range (D.lower i) ∩ range (D.upper j)).ncard = if i = j then 1 else 0) ∧
      IsHandleslide D ∅ D' ∅ ∧
      ∃ l, ∀ m, (range (D'.lower l) ∩ range (D'.upper m)).Nonempty := by
  obtain ⟨D', h, hm⟩ := GenusTwoSlide.exists_isHandleslide
  exact ⟨GenusTwoSlide.diagram, D', rfl, rfl, GenusTwoSlide.ncard_inter, h, hm⟩

/-- Example. A handleslide is a move, and so is undoing it. -/
theorem isMove_slide :
    IsMove slideBefore {OnePoint.infty} slideAfter {OnePoint.infty} ∧
      IsMove slideAfter {OnePoint.infty} slideBefore {OnePoint.infty} :=
  have h : IsMove slideBefore {OnePoint.infty} slideAfter {OnePoint.infty} :=
    Or.inr (Or.inr (Or.inl isHandleslide_slide))
  ⟨h, IsMove.symm _ _ _ _ h⟩

/-- Example. On the torus the longitude at the angle `π` moves off the two basepoints of the
unknot to a different circle, at `3π / 4`: an isotopy of diagrams, and a move. -/
theorem isIsotopic_cross :
    IsIsotopic (crossDiagram π exp_pi_ne_one) {secondPoint}
        (crossDiagram (3 * π / 4) exp_three_quarters_ne_one) {secondPoint} ∧
      IsMove (crossDiagram π exp_pi_ne_one) {secondPoint}
        (crossDiagram (3 * π / 4) exp_three_quarters_ne_one) {secondPoint} ∧
      range ((crossDiagram π exp_pi_ne_one).upper 0) ≠
        range ((crossDiagram (3 * π / 4) exp_three_quarters_ne_one).upper 0) := by
  refine ⟨isIsotopic_crossDiagram, Or.inr (Or.inl isIsotopic_crossDiagram), fun h => ?_⟩
  obtain ⟨u, hu⟩ := h ▸ mem_range_self (f := (crossDiagram π exp_pi_ne_one).upper 0) 1
  exact exp_ne_exp (x := 3 * π / 4) (y := π) (by linarith [Real.pi_pos])
    (by rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith [Real.pi_pos]) (congrArg Prod.fst hu)

open SphereSymmetries in
/-- Example. A move may take crossings away: an isotopy off the basepoints pulls apart two circles
of the sphere that meet. -/
theorem isMove_apart :
    IsMove crossedDiagram (D' := concentricDiagram) ∧
      (range (crossedDiagram.lower 0) ∩ range (crossedDiagram.upper 0)).Nonempty ∧
      Disjoint (range (concentricDiagram.lower 0)) (range (concentricDiagram.upper 0)) := by
  refine ⟨Or.inr (Or.inl ⟨Diffeomorph.refl _ _ _, by simp, by simp, ?_, ?_⟩),
    nonempty_crossedDiagram, disjoint_concentricDiagram⟩
  · exact isSmoothCircleIsotopy_refl (fun i => concentricDiagram.lower_isSmoothEmbedding i)
      concentricDiagram.lower_disjoint fun i => disjoint_right.2 <| by
        rw [union_empty]
        rintro _ ⟨m, rfl⟩ hm
        exact concentricDiagram.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, hm⟩))
  have h := isSmoothCircleIsotopy_planeCircle (c := fun t : ℝ => (((1 - t) / 2 : ℝ) : ℂ))
    (r := fun t : ℝ => 1 + t) (avoid := range concentricDiagram.w ∪ ∅)
    (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (1 - t) / 2))
    (by fun_prop) (fun t ht => by linarith [ht.1]) fun t ht => by
      rw [union_empty, disjoint_right]
      rintro _ ⟨m, rfl⟩ hm
      have h := (coe_mem_range_planeCircle (by linarith [ht.1] : (0 : ℝ) < 1 + t)).1 hm
      have e (x : ℝ) : ‖(x : ℂ) - (((1 - t) / 2 : ℝ) : ℂ)‖ = |x - (1 - t) / 2| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      fin_cases m
      · have h' := (e (1 / 4)).symm.trans (by simpa using h)
        rcases abs_cases (1 / 4 - (1 - t) / 2) with h'' | h'' <;> linarith [ht.1, ht.2]
      · have h' := (e 3).symm.trans (by simpa using h)
        rcases abs_cases (3 - (1 - t) / 2) with h'' | h'' <;> linarith [ht.1, ht.2]
  simpa [one_add_one_eq_two] using h

/-- Non-example. No diagram is isotopic to itself with a further point on a circle. -/
theorem not_isIsotopic_self_of_mem {D : PointedDiagram} {z : Set D.Surface} {x : D.Surface}
    (hx : x ∈ z) (h : x ∈ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) :
    ¬ IsIsotopic D z D z := fun hi =>
  IsIsotopic.notMem_curves D z D z hi x hx h

/-- Property. A handleslide needs two circles in each family. -/
theorem PointedDiagram.IsHandleslide.two_le {D D' : PointedDiagram} {z : Set D.Surface}
    {z' : Set D'.Surface}
    (h : IsHandleslide D z D' z') : 2 ≤ D.d := by
  obtain ⟨e, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := h <;> exact h.two_le

/-- Non-example. Moving the one longitude of the unknot is no handleslide. -/
theorem not_isHandleslide_cross :
    ¬ IsHandleslide (crossDiagram π exp_pi_ne_one) {secondPoint}
      (crossDiagram (3 * π / 4) exp_three_quarters_ne_one) {secondPoint} := fun h => by
  have := h.two_le
  norm_num at this

/-- Property. A handleslide keeps the numbers of circles and basepoints and the genus. -/
theorem PointedDiagram.IsHandleslide.card_eq {D D' : PointedDiagram} {z : Set D.Surface}
    {z' : Set D'.Surface}
    (h : IsHandleslide D z D' z') : D'.k = D.k ∧ D'.d = D.d ∧ D'.genus = D.genus := by
  obtain ⟨e, hw, -, h⟩ := h
  have hk : D'.k = D.k := by
    have h1 := congrArg Set.ncard hw
    rwa [ncard_image_of_injective _ (show Function.Injective e from e.injective),
      ncard_range_of_injective D.w_injective,
      ncard_range_of_injective D'.w_injective, Nat.card_fin, Nat.card_fin, eq_comm] at h1
  have hd : D'.d = D.d := by
    rcases h with ⟨-, σ, -⟩ | ⟨-, σ, -⟩ <;> simpa using (Fintype.card_congr σ).symm
  have := D.d_add_one
  have := D'.d_add_one
  exact ⟨hk, hd, by omega⟩

/-- Property. No move changes the number of basepoints. -/
theorem PointedDiagram.IsMove.k_eq {D D' : PointedDiagram} {z : Set D.Surface}
    {z' : Set D'.Surface}
    (h : IsMove D z D' z') : D'.k = D.k := by
  rcases h with h | h | h | h | h
  · exact (AreDiffeomorphic.card_eq D z D' z' h).1
  · exact (IsIsotopic.card_eq D z D' z' h).1
  · exact h.card_eq.1
  · exact (IsStabilisation.card_eq D z D' z' h).1
  · exact (IsStabilisation.card_eq D' z' D z h).1.symm

/-- Property. A move neither creates further points out of none nor loses all of them. -/
theorem PointedDiagram.IsMove.eq_empty_iff {D D' : PointedDiagram} {z : Set D.Surface}
    {z' : Set D'.Surface}
    (h : IsMove D z D' z') : z' = ∅ ↔ z = ∅ := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> simp

/-- Non-example. The diagram of the unknot of genus one and the diagram on the sphere with three
basepoints differ by no move and are not isotopic. -/
theorem not_isMove_cross_slide :
    ¬ IsMove (crossDiagram π exp_pi_ne_one) ∅ slideBefore ∅ ∧
      ¬ IsIsotopic (crossDiagram π exp_pi_ne_one) ∅ slideBefore ∅ :=
  ⟨fun h => absurd h.k_eq (by norm_num), fun h =>
    absurd (IsIsotopic.card_eq _ _ _ _ h).1 (by norm_num)⟩

end Diagrams

section Identification

open PointedDiagram
open HeegaardFloer.CurveFamily (Crosses)
open Isotopy (IsDiagramFamily withCircles)
open Canon.Models.RiemannSphereOnePoint PlaneCircles SphereDiagrams SphereHalfTwist

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}
  {l u : Fin D.d → Circle → D.Surface}

/-- Property. On one surface an isotopy of the lower and one of the upper circles, off the marked
points, make the two diagrams isotopic.  If no other biholomorphism of the surface than the
identity keeps the marked points, nothing else does: this is the notion of the source. -/
theorem isIsotopic_withCircles (hl : IsDiagramFamily D l) (hu : IsDiagramFamily D u)
    (hx : Crosses l u) :
    (IsSmoothCircleIsotopy (range D.w ∪ z) D.lower l →
      IsSmoothCircleIsotopy (range D.w ∪ z) D.upper u → IsIsotopic D z (withCircles hl hu hx) z) ∧
    ((∀ e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface, e '' range D.w = range D.w → e '' z = z →
        ∀ x, e x = x) →
      IsIsotopic D z (withCircles hl hu hx) z →
        IsSmoothCircleIsotopy (range D.w ∪ z) D.lower l ∧
          IsSmoothCircleIsotopy (range D.w ∪ z) D.upper u) := by
  refine ⟨fun h h' => ⟨Diffeomorph.refl _ _ _, image_id _, image_id _, h, h'⟩, ?_⟩
  rintro hD ⟨e, hw, hz, h, h'⟩
  have he : (e : D.Surface → D.Surface) = id := funext (hD e hw hz)
  exact ⟨by simpa [he] using h, by simpa [he] using h'⟩

/-- Property. The same for handleslides. -/
theorem isHandleslide_withCircles (hl : IsDiagramFamily D l) (hu : IsDiagramFamily D u)
    (hx : Crosses l u)
    (hD : ∀ e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface, e '' range D.w = range D.w → e '' z = z →
      ∀ x, e x = x) :
    IsHandleslide D z (withCircles hl hu hx) z ↔
      (range (range ∘ D.lower) = range (range ∘ l) ∧
        IsSmoothHandleslide (range D.w ∪ z) D.upper u) ∨
      (range (range ∘ D.upper) = range (range ∘ u) ∧
        IsSmoothHandleslide (range D.w ∪ z) D.lower l) := by
  constructor
  · rintro ⟨e, hw, hz, h⟩
    have he : (e : D.Surface → D.Surface) = id := funext (hD e hw hz)
    simpa [he, Function.comp_def] using h
  · exact fun h => ⟨Diffeomorph.refl _ _ _, image_id _, image_id _, h⟩

/-- Property. The identification is a diffeomorphism of diagrams: an isotopy leads from a diagram
to a diffeomorphic one on the surface of `D'`, and from there moves the circles on this surface. -/
theorem PointedDiagram.IsIsotopic.exists_areDiffeomorphic (h : IsIsotopic D z D' z') :
    ∃ (a b : Fin D'.d → Circle → D'.Surface) (ha : IsDiagramFamily D' a)
      (hb : IsDiagramFamily D' b) (hx : Crosses a b),
      AreDiffeomorphic D z (withCircles ha hb hx) z' ∧
        IsSmoothCircleIsotopy (range D'.w ∪ z') a D'.lower ∧
        IsSmoothCircleIsotopy (range D'.w ∪ z') b D'.upper := by
  have hd := (IsIsotopic.card_eq D z D' z' h).2.1
  obtain ⟨e, hw, rfl, hl, hu⟩ := h
  obtain ⟨ha, hb, hx, he⟩ := exists_carriedFamilies e hd hw z
  have hr : ∀ c : Fin D.d → Circle → D.Surface,
      range (range ∘ fun i => e ∘ c (Fin.cast hd i)) = range (range ∘ fun i => e ∘ c i) :=
    fun c => (finCongr hd).surjective.range_comp fun i => range (e ∘ c i)
  exact ⟨_, _, ha, hb, hx, he, isSmoothCircleIsotopy_congr hd (hr D.lower) rfl hl,
    isSmoothCircleIsotopy_congr hd (hr D.upper) rfl hu⟩

/-- Property. The same for handleslides. -/
theorem PointedDiagram.IsHandleslide.exists_areDiffeomorphic (h : IsHandleslide D z D' z') :
    ∃ (a b : Fin D'.d → Circle → D'.Surface) (ha : IsDiagramFamily D' a)
      (hb : IsDiagramFamily D' b) (hx : Crosses a b),
      AreDiffeomorphic D z (withCircles ha hb hx) z' ∧
        (range (range ∘ a) = range (range ∘ D'.lower) ∧
            IsSmoothHandleslide (range D'.w ∪ z') b D'.upper ∨
          range (range ∘ b) = range (range ∘ D'.upper) ∧
            IsSmoothHandleslide (range D'.w ∪ z') a D'.lower) := by
  have hd := h.card_eq.2.1
  have hcast : ∀ {n : ℕ} (_ : D'.d = n) {γ : Fin n → Circle → D'.Surface}
      {γ' : Fin D'.d → Circle → D'.Surface}, IsSmoothHandleslide (range D'.w ∪ z') γ γ' →
        IsSmoothHandleslide (range D'.w ∪ z') (fun i => γ (Fin.cast ‹_› i)) γ' := by
    rintro n rfl γ γ' h
    exact h
  obtain ⟨e, hw, rfl, h⟩ := h
  obtain ⟨ha, hb, hx, he⟩ := exists_carriedFamilies e hd hw z
  have hr : ∀ c : Fin D.d → Circle → D.Surface,
      range (range ∘ fun i => e ∘ c (Fin.cast hd i)) = range fun i => range (e ∘ c i) :=
    fun c => (finCongr hd).surjective.range_comp fun i => range (e ∘ c i)
  exact ⟨_, _, ha, hb, hx, he, h.imp (fun h => ⟨(hr D.lower).trans h.1, hcast hd h.2⟩)
    fun h => ⟨(hr D.upper).trans h.1, hcast hd h.2⟩⟩

/-- Example. On the sphere with the basepoints `0`, `1`, `5` and the further point `∞` only the
identity keeps the marked points, so the isotopies are those of the circles on the sphere. -/
theorem isIsotopic_sphere_iff {l u : Fin 2 → Circle → OnePoint ℂ}
    (hl : IsDiagramFamily slideBefore l) (hu : IsDiagramFamily slideBefore u)
    (hx : Crosses l u) :
    IsIsotopic slideBefore {OnePoint.infty} (withCircles hl hu hx) {OnePoint.infty} ↔
      IsSmoothCircleIsotopy (range slideBefore.w ∪ {OnePoint.infty}) slideBefore.lower l ∧
        IsSmoothCircleIsotopy (range slideBefore.w ∪ {OnePoint.infty}) slideBefore.upper u :=
  ⟨(isIsotopic_withCircles hl hu hx).2 eq_self_of_threePoints,
    fun h => (isIsotopic_withCircles hl hu hx).1 h.1 h.2⟩

/-- Example. A half twist of the sphere, which exchanges the basepoints `0` and `1`, carries the
lower circles of radii `1 / 4` and `3` about `0` to one about `1` and the second, and exchanges
the upper circles. -/
theorem areDiffeomorphic_twistedDiagram :
    AreDiffeomorphic nestedDiagram {OnePoint.infty} twistedDiagram {OnePoint.infty} := by
  refine ⟨halfTwist, ⟨FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy sphereTurn
    contMDiff_sphereTurn sphereTurn_zero _, congrArg range (funext range_halfTwist_lower), ?_, ?_⟩,
    image_singleton⟩
  · exact (congrArg range (funext range_halfTwist_upper)).trans
      ((Equiv.swap (0 : Fin 2) 1).surjective.range_comp (range ∘ nestedDiagram.upper))
  · rw [← range_comp]
    exact (congrArg range (funext halfTwist_threePoints)).trans
      ((Equiv.swap (0 : Fin 3) 1).surjective.range_comp nestedDiagram.w)

/-- Non-example. These two diagrams, which differ by a mapping class, are not isotopic. -/
theorem not_isIsotopic_twistedDiagram :
    ¬ IsIsotopic twistedDiagram {OnePoint.infty} nestedDiagram {OnePoint.infty} := by
  rintro ⟨e, hw, hz, ⟨F, hF, h0, h1, ht⟩, -⟩
  have he : (e : OnePoint ℂ → OnePoint ℂ) = id := funext (eq_self_of_threePoints e hw hz)
  obtain ⟨i, hi⟩ := (h0.symm ▸ mem_range_self (0 : Fin 2) :
    range (e ∘ twistedDiagram.lower 0) ∈ range fun i => range fun u => F i (0, u))
  obtain ⟨j, hj⟩ := (h1 ▸ mem_range_self i :
    range (fun u => F i (1, u)) ∈ range (range ∘ nestedDiagram.lower))
  have hstart : range (fun u => F i (0, u)) = range (planeCircle 1 (1 / 4)) := by
    rw [he] at hi
    exact hi
  have key : ∀ R : ℝ, 0 < R → range (planeCircle 0 R) = range (fun u => F i (1, u)) → False :=
    fun R hR h => by
      refine false_of_family (a := 0) (c := 1) (c' := 0) (r := 1 / 4) (R := R) (by norm_num)
        (by norm_num) (by simpa using hR)
        (F := fun p : unitInterval × Circle => F i ((p.1 : ℝ), p.2))
        ((hF i).continuous.comp (by fun_prop)) (fun p => ?_) hstart
        ((ht 0 (by norm_num)).1 i).1.isEmbedding h.symm ((ht 1 (by norm_num)).1 i).1.isEmbedding
      refine mem_compl_pair (a := 0) ?_
        (disjoint_left.1 ((ht _ p.1.2).1 i).2 (mem_range_self p.2))
      rintro _ (rfl | rfl)
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr rfl
  fin_cases j
  · exact key (1 / 4) (by norm_num) hj
  · exact key 3 (by norm_num) hj

/-- Example. The circle about `1` slides over the one of radius `3` to the circle about `0`. -/
theorem isHandleslide_twistedDiagram :
    IsHandleslide twistedDiagram {OnePoint.infty} nestedDiagram {OnePoint.infty} := by
  refine ⟨Diffeomorph.refl _ _ _, image_id _, image_id _,
    Or.inr ⟨rfl, Equiv.refl _, 1, 0, by decide, fun l hl => ?_, univ,
      ((↑) : ℂ → OnePoint ℂ), isOpen_univ, subset_univ _, OnePoint.coe_injective.injOn,
      contMDiff_coe.contMDiffOn, fun ζ _ => injective_mfderiv_coe ζ, ?_, fun l h1 h2 => ?_, ?_⟩⟩
  · obtain rfl : l = 1 := (by decide : ∀ l : Fin 2, l ≠ 0 → l = 1) l hl
    rfl
  · rw [disjoint_right]
    rintro x (⟨m, rfl⟩ | hx) ⟨z, hz, hz'⟩
    · rw [OnePoint.coe_injective hz', Manifold3.mem_discWithHoles_two_iff] at hz
      fin_cases m <;> norm_num [threePoints] at hz
    · exact OnePoint.coe_ne_infty z (hz'.trans (mem_singleton_iff.1 hx))
  · exact absurd ((by decide : ∀ l : Fin 2, l ≠ 0 → l = 1) l h2) h1
  · rw [image_sphere_eq (by norm_num), image_sphere_eq (by norm_num),
      image_sphere_eq (by norm_num)]
    ext A
    simp
    tauto

/-- Non-example. That handleslide followed by the half twist leads back to `twistedDiagram`, and
this is no handleslide: a handleslide followed by a mapping class is none. -/
theorem not_isHandleslide_twistedDiagram :
    ¬ IsHandleslide twistedDiagram {OnePoint.infty} twistedDiagram {OnePoint.infty} := by
  rintro ⟨e, hw, hz, h⟩
  have he : (e : OnePoint ℂ → OnePoint ℂ) = id := funext (eq_self_of_threePoints e hw hz)
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact not_isSmoothHandleslide_self twistedDiagram.upper (by simpa [he] using h)
  · exact not_isSmoothHandleslide_self twistedDiagram.lower (by simpa [he] using h)

/-- Example. Some diffeomorphism of diagrams does what no other move does: a half twist of the
sphere that moves a circle of each family. -/
theorem exists_isMove_of_areDiffeomorphic :
    ∃ (D D' : PointedDiagram) (z : Set D.Surface) (z' : Set D'.Surface), IsMove D z D' z' ∧
      ¬ IsIsotopic D z D' z' ∧ ¬ IsHandleslide D z D' z' ∧ ¬ IsStabilisation D z D' z' ∧
      ¬ IsStabilisation D' z' D z :=
  ⟨movedDiagram, coaxialDiagram, {OnePoint.infty}, {OnePoint.infty},
    Or.inl areDiffeomorphic_movedDiagram, not_isIsotopic_movedDiagram,
    not_isHandleslide_movedDiagram,
    fun h => absurd (IsStabilisation.card_eq _ _ _ _ h).2.2 (by norm_num),
    fun h => absurd (IsStabilisation.card_eq _ _ _ _ h).2.2 (by norm_num)⟩

end Identification

end FloerAnalysis
