/-
The figures of straight ribbons over the marked points of a surface.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.DGGPR.Operations.CoreFigure

/-!
# Straight ribbons over marked points

For a map `Ψ` of `ℝ × F` into a 3-manifold the ribbons along the lines `v ↦ Ψ (v, x)` over a set
of marked points form a figure.  A map which carries such lines to such lines with increasing
parameter carries these figures onto each other.  The vertical ribbons of a cylinder are of this
kind.

## Main definitions

* `DGGPR.ribbonsOver Ψ P I`: the straight ribbons over `P` at the parameters in `I`.

## Main results

* `DGGPR.image_ribbonsOver`: maps carrying lines to lines carry ribbons to ribbons.
* `DGGPR.verticalFigure_map`: the image of the vertical ribbons of a cylinder.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} {F : BordismB.ClosedOrientedManifold 2} {X Y : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- The straight ribbons over the marked points in `P` along the lines of `Ψ`, at the parameters
in `I`. -/
def ribbonsOver (Ψ : ℝ × F.carrier → X) (P : Set (MarkedPoint C F)) (I : Set ℝ) :
    Set (Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  ⋃ p ∈ P, ⋃ v ∈ I, coreFigure Ψ p v

variable {Ψ : ℝ × F.carrier → X} {P : Set (MarkedPoint C F)} {I J : Set ℝ}

/-- A point of straight ribbons is over a marked point at a parameter. -/
theorem mem_ribbonsOver_iff
    {z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C} :
    z ∈ ribbonsOver Ψ P I ↔ ∃ p ∈ P, ∃ v ∈ I, z ∈ coreFigure Ψ p v := by
  simp only [ribbonsOver, mem_iUnion, exists_prop]

/-- The point of a figure over a marked point. -/
theorem fst_of_mem_coreFigure {p : MarkedPoint C F} {v : ℝ}
    {z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ coreFigure Ψ p v) : z.1 = Ψ (v, p.pt) := by
  obtain ⟨a, -, b, -, c, rfl⟩ := hz
  rfl

/-- Straight ribbons over a union of sets of parameters. -/
theorem ribbonsOver_union : ribbonsOver Ψ P (I ∪ J) = ribbonsOver Ψ P I ∪ ribbonsOver Ψ P J := by
  ext z
  simp only [mem_ribbonsOver_iff, mem_union]
  constructor
  · rintro ⟨p, hp, v, hv | hv, hz⟩
    exacts [Or.inl ⟨p, hp, v, hv, hz⟩, Or.inr ⟨p, hp, v, hv, hz⟩]
  · rintro (⟨p, hp, v, hv, hz⟩ | ⟨p, hp, v, hv, hz⟩)
    exacts [⟨p, hp, v, Or.inl hv, hz⟩, ⟨p, hp, v, Or.inr hv, hz⟩]

/-- The part of straight ribbons over a set of points met at the parameters in `J` only. -/
theorem sep_ribbonsOver {A : Set X} (h : ∀ p ∈ P, ∀ v ∈ I, (Ψ (v, p.pt) ∈ A ↔ v ∈ J)) :
    {z ∈ ribbonsOver Ψ P I | z.1 ∈ A} = ribbonsOver Ψ P (I ∩ J) := by
  ext z
  simp only [mem_ribbonsOver_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, hp, v, hv, hz⟩, hA⟩
    exact ⟨p, hp, v, ⟨hv, (h p hp v hv).1 (fst_of_mem_coreFigure hz ▸ hA)⟩, hz⟩
  · rintro ⟨p, hp, v, ⟨hv, hJ⟩, hz⟩
    exact ⟨⟨p, hp, v, hv, hz⟩, (fst_of_mem_coreFigure hz).symm ▸ (h p hp v hv).2 hJ⟩

/-- **A map carrying a line to a line carries the figure over a point to the figure over it.** -/
theorem image_coreFigure {Ψ' : ℝ × F.carrier → Y} {j : X → Y} {f : ℝ → ℝ} {d v : ℝ}
    {p : MarkedPoint C F} (hj : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (v, p.pt)))
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (v, p.pt))
    (hΨ' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ' (f v, p.pt))
    (hf : HasDerivAt f d v) (hd : 0 < d)
    (he : ∀ᶠ q in 𝓝 (v, p.pt), j (Ψ q) = Ψ' (f q.1, q.2)) :
    (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : Y, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      coreFigure Ψ p v = coreFigure Ψ' p (f v) := by
  set L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (v, p.pt))
  set D : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) v 1
  set D' : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ' (t, p.pt)) (f v) 1
  set S : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (v, y)) p.pt p.vec
  set S' : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ' (f v, y)) p.pt p.vec
  have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) v :=
    hΨ.comp v (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hline' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ' (t, p.pt)) (f v) :=
    hΨ'.comp (f v) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hsurf : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (v, y)) p.pt :=
    hΨ.comp p.pt (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hpt : j (Ψ (v, p.pt)) = Ψ' (f v, p.pt) := he.self_of_nhds
  have htan : L D = d • D' := by
    have e : j ∘ (fun t => Ψ (t, p.pt)) =ᶠ[𝓝 v] (fun t => Ψ' (t, p.pt)) ∘ f :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually he
    have h := e.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ (2 + 1))
    rw [mfderiv_comp v hj hline, mfderiv_comp v hline' hf.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, hf.hasFDerivAt.fderiv] at h
    set A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ' (t, p.pt)) (f v) with hA
    refine (congrArg (fun M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => M 1) h).trans ?_
    show A (ContinuousLinearMap.toSpanSingleton ℝ d 1) = d • A 1
    rw [ContinuousLinearMap.toSpanSingleton_apply_one, ← map_smul, smul_eq_mul, mul_one]
  have hnor : L S = S' := by
    have e : j ∘ (fun y => Ψ (v, y)) =ᶠ[𝓝 p.pt] fun y => Ψ' (f v, y) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually he
    have h := e.mfderiv_eq (I := 𝓡 2) (I' := 𝓡∂ (2 + 1))
    rw [mfderiv_comp p.pt hj hsurf] at h
    exact congrArg
      (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => M p.vec) h
  ext z
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, c, rfl⟩, rfl⟩
    refine ⟨α * d, mul_pos hα hd, β, hβ, c * d, figurePoint_ext hpt ?_ ?_ _⟩
    · show L ((α * outward p.positive) • D) = (α * d * outward p.positive) • D'
      rw [map_smul, htan, smul_smul]
      exact congrArg (· • D') (by ring)
    · show L (β • S + c • D) = β • S' + (c * d) • D'
      rw [map_add, map_smul, map_smul, htan, hnor, smul_smul]
  · rintro ⟨α, hα, β, hβ, c, rfl⟩
    refine ⟨_, ⟨α / d, div_pos hα hd, β, hβ, c / d, rfl⟩, figurePoint_ext hpt ?_ ?_ _⟩
    · show L ((α / d * outward p.positive) • D) = (α * outward p.positive) • D'
      rw [map_smul, htan, smul_smul]
      exact congrArg (· • D') (by field_simp)
    · show L (β • S + (c / d) • D) = β • S' + c • D'
      rw [map_add, map_smul, map_smul, htan, hnor, smul_smul, div_mul_cancel₀ _ hd.ne']

/-- **A map carrying lines to lines carries straight ribbons onto straight ribbons.** -/
theorem image_ribbonsOver {Ψ' : ℝ × F.carrier → Y} {j : X → Y} {f : ℝ → ℝ}
    (hj : ∀ p ∈ P, ∀ v ∈ I, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (v, p.pt)))
    (hΨ : ∀ v ∈ I, ∀ x, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (v, x))
    (hΨ' : ∀ v ∈ I, ∀ x, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ' (f v, x))
    (hf : ∀ v ∈ I, ∃ d > (0 : ℝ), HasDerivAt f d v) (hI : IsOpen I)
    (he : ∀ v ∈ I, ∀ x, j (Ψ (v, x)) = Ψ' (f v, x)) :
    (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : Y, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      ribbonsOver Ψ P I = ribbonsOver Ψ' P (f '' I) := by
  have key : ∀ p ∈ P, ∀ v ∈ I, _ = coreFigure Ψ' p (f v) := fun p hp v hv => by
    obtain ⟨d, hd, hfd⟩ := hf v hv
    exact image_coreFigure (hj p hp v hv) (hΨ v hv p.pt) (hΨ' v hv p.pt) hfd hd
      (eventually_of_mem ((hI.prod isOpen_univ).mem_nhds ⟨hv, mem_univ p.pt⟩)
        fun q hq => he q.1 hq.1 q.2)
  rw [ribbonsOver, ribbonsOver, image_iUnion₂]
  refine iUnion_congr fun p => iUnion_congr fun hp => ?_
  rw [image_iUnion₂, biUnion_image]
  exact iUnion_congr fun v => iUnion_congr fun hv => key p hp v hv

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (S : DecoratedSurface C)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons are the straight ribbons at the heights strictly between the ends. -/
theorem verticalFigure_fst (j : ℝ → S.surface.carrier → X) :
    (verticalFigure S j).1 =
      ribbonsOver (fun q => j q.1 q.2) S.marks (Ioo (0 : ℝ) 1) := by
  have hs : ∀ b : Bool, (if b then (1 : ℝ) else -1) = outward b := fun b => by
    cases b <;> simp [outward]
  ext z
  simp only [verticalFigure, mem_ribbonsOver_iff, coreFigure, mem_ofPred_eq, hs]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of the vertical ribbons. -/
theorem verticalFigure_map (j : ℝ → S.surface.carrier → X) (g : X → Y)
    (hg : ∀ p ∈ S.marks, ∀ t ∈ Ioo (0 : ℝ) 1,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) g (j t p.pt))
    (hj : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (fun q => j q.1 q.2) (t, x))
    (hgj : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (fun q => g (j q.1 q.2)) (t, x)) :
    (verticalFigure S j).map g = verticalFigure S fun t x => g (j t x) := by
  refine Prod.ext ?_ (image_empty _)
  show _ '' (verticalFigure S j).1 = _
  rw [verticalFigure_fst, verticalFigure_fst,
    image_ribbonsOver (f := id) (Ψ' := fun q => g (j q.1 q.2)) hg hj hgj
      (fun v _ => ⟨1, one_pos, hasDerivAt_id v⟩) isOpen_Ioo fun _ _ _ => rfl, image_id]

end DGGPR

end
