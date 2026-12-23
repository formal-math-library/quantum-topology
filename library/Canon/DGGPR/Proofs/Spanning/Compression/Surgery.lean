/-
Surgery on a band in the middle of the cylinder over a decorated surface.
-/
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.DGGPR.DecoratedSurface
import Canon.DGGPR.Proofs.Spanning.Compression.CylinderModel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CylinderBandTube

/-!
# Surgery on a band in the middle of the cylinder

A band of a decorated surface beside a marked point, off the other marked points, gives a framed
knot in the middle of the cylinder and, by surgery on it, a bordism of the surface with itself,
into which the cylinder is glued off the knot.

## Main definitions

* `DGGPR.Spanning.BandSurgery S`.
* `DGGPR.Spanning.BandSurgery.manifold`, `DGGPR.Spanning.BandSurgery.carry`: the surgered
  cylinder and the gluing map into it.

## Main results

* `DGGPR.Spanning.BandSurgery.exists_of_band`.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

universe u

namespace DGGPR.Spanning

variable {C : Type u}

/-- A band beside a marked point and off the others, its tube at time `1 / 2` of the cylinder, and
surgery along that tube, with the collars carried over from times that the tube misses. -/
structure BandSurgery (S : DecoratedSurface C) where
  /-- The band. -/
  band : ℝ × ℝ → S.surface.carrier
  isAnnularBand : Canon.IsAnnularBand (𝓡 2) band
  /-- The marked point beside the core. -/
  mark : MarkedPoint C S.surface
  mark_mem : mark ∈ S.marks
  band_mark : band (0, 1 / 2) = mark.pt
  /-- The framing of the marked point points away from the core. -/
  vec_mark : ∃ c > (0 : ℝ),
    mark.vec = c • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) band (0, 1 / 2) ((0 : ℝ), (1 : ℝ))
  notMem_range : ∀ q ∈ S.marks, q ≠ mark → q.pt ∉ range band
  /-- The tube. -/
  tube : Circle × ℂ → S.surface.carrier × Icc (0 : ℝ) 1
  /-- The sense of the time in the tube. -/
  sign : ℤˣ
  tube_apply : ∀ p : ℝ × ℂ, tube (Canon.Link.tubeCover p) =
    (band (p.1, p.2.re), Canon.middleTime (((sign : ℤ) : ℝ) * p.2.im))
  /-- The surgered cylinder, in the collared model. -/
  surgered : Canon.Bordism S.surface.toOther S.surface.toOther
  /-- The new tube. -/
  newTube : Fin 1 → Circle × ℂ → surgered.carrier
  /-- The gluing map off the core. -/
  glue : S.surface.carrier × Icc (0 : ℝ) 1 → surgered.carrier
  isSurgery :
    (productCylinder S.surface).IsSurgeryAlong surgered (fun _ => tube) newTube glue
  /-- How far the collars of the cylinder are shrunk before they are carried over. -/
  shrink : ℝ
  shrink_pos : 0 < shrink
  shrink_le : shrink ≤ 1 / 16
  inCollar_eq : surgered.inCollar = glue ∘ (productCylinder S.surface).inCollar ∘
    Prod.map id (Canon.Manifold.shrinkCoord shrink)
  outCollar_eq : surgered.outCollar = glue ∘ (productCylinder S.surface).outCollar ∘
    Prod.map id (Canon.Manifold.shrinkCoord shrink)

namespace BandSurgery

variable {S : DecoratedSurface C}

/-- Every band beside a marked point and off the others has a surgery. -/
theorem exists_of_band {e : ℝ × ℝ → S.surface.carrier} (he : Canon.IsAnnularBand (𝓡 2) e)
    {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) (hep : e (0, 1 / 2) = p.pt)
    (hv : ∃ c > (0 : ℝ),
      p.vec = c • mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 1 / 2) ((0 : ℝ), (1 : ℝ)))
    (hoff : ∀ q ∈ S.marks, q ≠ p → q.pt ∉ range e) :
    ∃ B : BandSurgery S, B.band = e ∧ B.mark = p := by
  obtain ⟨τ, hτ, hint, -, ε, hε⟩ := Canon.exists_cylinderBandTube (X := S.surface.toOther) he
  obtain ⟨δ₀, hδ₀, hex⟩ := (productCylinder S.surface).exists_isSurgeryAlong hτ fun _ => hint
  obtain ⟨X, σ, ψ, h, hi, ho⟩ := hex (min δ₀ (1 / 16)) ⟨by positivity, min_le_left _ _⟩
  exact ⟨⟨e, he, p, hp, hep, hv, hoff, τ, ε, hε, X, σ, ψ, h, _, by positivity,
    min_le_right _ _, hi, ho⟩, rfl, rfl⟩

variable (B : BandSurgery S)

/-- The surgered cylinder. -/
@[reducible]
def manifold : BordismB S.surface S.surface :=
  ofOther B.surgered

/-- The tube of the band in the cylinder. -/
def knotTube (q : Circle × ℂ) : (cylinder S.surface).carrier :=
  (cylinderSwap S.surface) (B.tube q)

/-- The tube of the new core. -/
def coreTube (q : Circle × ℂ) : B.manifold.carrier :=
  ofOtherDiffeomorph B.surgered (B.newTube 0 q)

/-- The gluing map of the cylinder into the surgered one, to be used off the knot. -/
def carry (x : (cylinder S.surface).carrier) : B.manifold.carrier :=
  ofOtherDiffeomorph B.surgered (B.glue ((cylinderSwap S.surface).symm x))

/-- The complement of the knot in the cylinder. -/
def exterior : Set (cylinder S.surface).carrier :=
  (range fun z : Circle => B.knotTube (z, 0))ᶜ

theorem swap_symm_mem_iff {x : (cylinder S.surface).carrier} :
    (cylinderSwap S.surface).symm x ∈ (⋃ _ : Fin 1, Canon.coreCircle B.tube)ᶜ ↔
      x ∈ B.exterior := by
  simp only [iUnion_const, mem_compl_iff, exterior, Canon.coreCircle, mem_range, knotTube]
  exact not_congr (exists_congr fun z =>
    ⟨fun hz => ((cylinderSwap S.surface).symm_apply_eq.1 hz.symm).symm,
      fun hz => ((cylinderSwap S.surface).symm_apply_eq.2 hz.symm).symm⟩)

theorem isOpen_exterior : IsOpen B.exterior :=
  (isCompact_range ((cylinderSwap S.surface).continuous.comp
    ((B.isSurgery.gluing.link.tube 0).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)))).isClosed.isOpen_compl

theorem injOn_carry : InjOn B.carry B.exterior := fun _ hx _ hy h =>
  (cylinderSwap S.surface).symm.injective (B.isSurgery.gluing.injOn
    (B.swap_symm_mem_iff.2 hx) (B.swap_symm_mem_iff.2 hy)
    ((ofOtherDiffeomorph B.surgered).injective h))

theorem isLocalDiffeomorphAt_carry {x : (cylinder S.surface).carrier} (hx : x ∈ B.exterior) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ B.carry x :=
  (((cylinderSwap S.surface).symm.isLocalDiffeomorph x).comp _ _
    (B.isSurgery.isLocalDiffeomorphAt (B.swap_symm_mem_iff.2 hx))).comp _ _
      ((ofOtherDiffeomorph B.surgered).isLocalDiffeomorph _)

/-- The image of the cylinder off the knot is everything but the new core. -/
theorem image_carry : B.carry '' B.exterior = (range fun z : Circle => B.coreTube (z, 0))ᶜ := by
  have e : B.exterior = (cylinderSwap S.surface).symm ⁻¹'
      (⋃ _ : Fin 1, Canon.coreCircle B.tube)ᶜ := Set.ext fun x => B.swap_symm_mem_iff.symm
  have h : (cylinderSwap S.surface).symm '' B.exterior =
      (⋃ _ : Fin 1, Canon.coreCircle B.tube)ᶜ := by
    rw [e]
    exact Surjective.image_preimage (cylinderSwap S.surface).symm.surjective _
  show (ofOtherDiffeomorph B.surgered ∘ B.glue ∘ (cylinderSwap S.surface).symm) ''
    B.exterior = _
  rw [image_comp, image_comp, h]
  refine (congrArg (image (ofOtherDiffeomorph B.surgered))
    B.isSurgery.gluing.image_compl).trans ?_
  rw [image_compl_eq (f := ⇑(ofOtherDiffeomorph B.surgered))
      (ofOtherDiffeomorph B.surgered).bijective]
  congr 1
  rw [(iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _),
    Canon.coreCircle, ← range_comp]
  rfl

/-- A point of the band off height `0` is not on the core. -/
theorem band_ne_core {t s : ℝ} (hs : s ≠ 0) (u : ℝ) : B.band (t, s) ≠ B.band (u, 0) := fun h =>
  hs (B.isAnnularBand.injective_mod _ _ h).1

/-- The knot lies over the core of the band at time `1 / 2`. -/
theorem knotTube_core (t : ℝ) :
    B.knotTube (Circle.exp (2 * Real.pi * t), 0) =
      cylinderSwap S.surface (B.band (t, 0), Canon.middleTime 0) := by
  have h := B.tube_apply (t, 0)
  simp only [Complex.zero_re, Complex.zero_im, mul_zero] at h
  rw [knotTube, show ((Circle.exp (2 * Real.pi * t), 0) : Circle × ℂ) =
    Canon.Link.tubeCover (t, 0) from rfl, h]

/-- The exterior holds every point over a point off the core of the band. -/
theorem mem_exterior {t : Icc (0 : ℝ) 1} {x : S.surface.carrier}
    (hx : ∀ u : ℝ, x ≠ B.band (u, 0)) :
    cylinderSwap S.surface (x, t) ∈ B.exterior := by
  rintro ⟨z, hz⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, Circle.exp (2 * Real.pi * u) = z :=
    ⟨Complex.arg (z : ℂ) / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  rw [← hu] at hz
  simp only [B.knotTube_core] at hz
  exact hx u (congrArg Prod.fst ((cylinderSwap S.surface).injective hz)).symm

/-- The exterior holds every point at a time other than the middle. -/
theorem mem_exterior_of_ne {t : Icc (0 : ℝ) 1} {x : S.surface.carrier}
    (ht : t ≠ Canon.middleTime 0) :
    cylinderSwap S.surface (x, t) ∈ B.exterior := by
  rintro ⟨z, hz⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, Circle.exp (2 * Real.pi * u) = z :=
    ⟨Complex.arg (z : ℂ) / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  rw [← hu] at hz
  simp only [B.knotTube_core] at hz
  exact ht (congrArg Prod.snd ((cylinderSwap S.surface).injective hz)).symm

/-- The vertical segments over the marked points miss the knot. -/
theorem mark_mem_exterior {q : MarkedPoint C S.surface} (hq : q ∈ S.marks)
    (t : Icc (0 : ℝ) 1) : cylinderSwap S.surface (q.pt, t) ∈ B.exterior := by
  refine B.mem_exterior fun u hu => ?_
  by_cases hqm : q = B.mark
  · exact B.band_ne_core (by norm_num : (1 / 2 : ℝ) ≠ 0) u
      (B.band_mark.trans ((congrArg MarkedPoint.pt hqm).symm.trans hu))
  · exact B.notMem_range q hq hqm ⟨(u, 0), hu.symm⟩

end BandSurgery

end DGGPR.Spanning

end
