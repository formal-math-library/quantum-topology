/-
The crossing of the disjoint union with a torus and that of a long neck model.
-/
import Canon.HeegaardFloer.Invariance.Proofs.NeckHomotopy

/-!
# The crossings on the two sides of a neck

The map of the torus into the model is holomorphic near the cross.  So directions along the two
circles of the model pull back to directions along those of the disjoint union, straightened by
the pulled back coordinates, and a crossing coordinate of the model to one of the disjoint union.

## Main definitions

* `HeegaardFloer.NeckSigns.pulledDirection k η`: a direction pulled back by a local biholomorphism.

## Main results

* `HeegaardFloer.NeckSigns.exists_neckCrossings`: the two flat crossings with their coordinate.
-/

open Set Metric Topology Filter Function SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.Stab
open FarFloer.Signs (IsFlatCrossing exists_crossingFields exists_mfderiv_eq_mul)

open scoped Manifold ContDiff NNReal

noncomputable section

namespace HeegaardFloer.NeckSigns

section Pull

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- A field of directions of the second surface, divided by the derivative of the map at the
point. -/
def pulledDirection (k : OpenPartialHomeomorph X Y) (η : Y → ℂ) (q : X) : ℂ :=
  η (k q) / (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k q (1 : ℂ))

variable {k : OpenPartialHomeomorph X Y}

/-- The derivative carries the pulled direction to the direction. -/
theorem mfderiv_pulledDirection (hk : k.MDifferentiable 𝓘(ℂ) 𝓘(ℂ)) (η : Y → ℂ) {q : X}
    (hq : q ∈ k.source) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k q (pulledDirection k η q * v : ℂ) = (η (k q) * v : ℂ) := by
  obtain ⟨a, ha0, ha⟩ := exists_mfderiv_eq_mul hk hq
  rw [ha, pulledDirection, ha 1]
  show a * (η (k q) / (a * 1) * v) = η (k q) * v
  field_simp

/-- **Straightened directions pull back.** -/
theorem exists_straightening_pulledDirection
    (hk : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω k k.source) (hk' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω k.symm k.target)
    {A : Set X} {B : Set Y} {η : Y → ℂ} (hAB : ∀ q ∈ k.source, q ∈ A ↔ k q ∈ B)
    (hB : ∀ p ∈ B, ∃ ψ : OpenPartialHomeomorph Y ℂ, p ∈ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source ∩ B, ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (η q * v : ℂ) = v) ∧
      ∀ q ∈ ψ.source, q ∈ B ↔ (ψ q).im = 0)
    {p : X} (hp : p ∈ A) (hps : p ∈ k.source) :
    ∃ ψ : OpenPartialHomeomorph X ℂ, p ∈ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ψ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm ψ.target ∧
      (∀ q ∈ ψ.source ∩ A, ∀ v : ℂ,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q (pulledDirection k η q * v : ℂ) = v) ∧
      ∀ q ∈ ψ.source, q ∈ A ↔ (ψ q).im = 0 := by
  obtain ⟨ψ, hpψ, hψ, hψ', hd, hmem⟩ := hB _ ((hAB p hps).1 hp)
  have hkR := contMDiffOn_real hk
  refine ⟨k.trans ψ, ⟨hps, hpψ⟩, hψ.comp (hkR.mono fun q hq => hq.1) fun q hq => hq.2,
    (contMDiffOn_real hk').comp (hψ'.mono fun q hq => hq.1) fun q hq => hq.2,
    fun q hq v => ?_, fun q hq => (hAB q hq.1).trans (hmem _ hq.2)⟩
  obtain ⟨⟨hqk, hqψ⟩, hqA⟩ := hq
  have hkd : k.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨hk.mdifferentiableOn (by simp), hk'.mdifferentiableOn (by simp)⟩
  have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ k) q = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (k q)).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k q) :=
    mfderiv_comp q ((hψ.contMDiffAt (ψ.open_source.mem_nhds hqψ)).mdifferentiableAt (by simp))
      ((hkR.contMDiffAt (k.open_source.mem_nhds hqk)).mdifferentiableAt (by simp))
  refine (DFunLike.congr_fun hcomp _).trans ?_
  exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (k q))
    (mfderiv_pulledDirection hkd η hqk v)).trans (hd _ ⟨hqψ, (hAB q hqk).1 hqA⟩ v)

/-- The derivative of the inverse of the composite coordinate is the pulled direction. -/
theorem mfderiv_symm_pulledDirection (hk : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω k k.source)
    (hk' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω k.symm k.target) {φ : OpenPartialHomeomorph Y ℂ}
    (hφ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm φ.target) (hz : (0 : ℂ) ∈ φ.target) {η : Y → ℂ}
    (hd : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm 0 v = (η (φ.symm 0) * v : ℂ))
    (hzk : φ.symm 0 ∈ k.target) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (k.trans φ).symm 0 v =
      (pulledDirection k η (k.symm (φ.symm 0)) * v : ℂ) := by
  have hkd : k.MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨(contMDiffOn_real hk).mdifferentiableOn (by simp),
      (contMDiffOn_real hk').mdifferentiableOn (by simp)⟩
  have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (k.symm ∘ φ.symm) 0 =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k.symm (φ.symm 0)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm 0) :=
    mfderiv_comp 0 (hkd.mdifferentiableAt_symm hzk)
      ((hφ.contMDiffAt (φ.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
  refine (DFunLike.congr_fun hcomp v).trans ?_
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k.symm (φ.symm 0) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm 0 v) = _
  rw [hd]
  have hq := k.map_target hzk
  have h := DFunLike.congr_fun (hkd.symm_comp_deriv hq)
    (pulledDirection k η (k.symm (φ.symm 0)) * v : ℂ)
  replace h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k.symm (k (k.symm (φ.symm 0)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (k.symm (φ.symm 0))
        (pulledDirection k η (k.symm (φ.symm 0)) * v : ℂ)) =
      (pulledDirection k η (k.symm (φ.symm 0)) * v : ℂ) := h
  rw [mfderiv_pulledDirection
    ⟨hk.mdifferentiableOn (by simp), hk'.mdifferentiableOn (by simp)⟩ η hq, k.right_inv hzk] at h
  exact h

end Pull

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))

/-- The sum map is holomorphic both ways. -/
theorem contMDiffOn_sumToModel :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (sumToModel D c) (sumToModel D c).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (sumToModel D c).symm (sumToModel D c).target :=
  ⟨(contMDiffOn_newMap c).1.comp ((contMDiffOn_sumNew D.Surface).2.mono fun _ hq => hq.1)
      fun _ hq => hq.2,
    (contMDiffOn_sumNew D.Surface).1.comp ((contMDiffOn_newMap c).2.mono fun _ hq => hq.1)
      fun _ hq => hq.2⟩

/-- Its domain. -/
theorem mem_sumToModel_source {p : D.Surface ⊕ AngleTorus} :
    p ∈ (sumToModel D c).source ↔ ∃ e ∈ (newMap c).source, p = Sum.inr e := by
  have hinv : ∀ e : AngleTorus, (sumNew D.Surface).symm (Sum.inr e) = e := fun e => by
    have h := (sumNew D.Surface).left_inv (x := e) ((sumNew_spec D.Surface).2.1 ▸ mem_univ e)
    rwa [(sumNew_spec D.Surface).1] at h
  show p ∈ (sumNew D.Surface).target ∩ (sumNew D.Surface).symm ⁻¹' (newMap c).source ↔ _
  rw [(sumNew_spec D.Surface).2.2]
  constructor
  · rintro ⟨⟨e, rfl⟩, he⟩
    exact ⟨e, by rwa [mem_preimage, hinv] at he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨mem_range_self e, by rwa [mem_preimage, hinv]⟩

include hc hdis

/-- The two circles of the torus in the model are smooth, simple and without stationary points. -/
theorem modelCircles_spec :
    (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => (newMap c ∘ torusLower) (Circle.exp θ)) ∧
      Injective (newMap c ∘ torusLower) ∧ ∀ s, velocity (newMap c ∘ torusLower) s ≠ 0) ∧
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => (newMap c ∘ torusUpper) (Circle.exp θ)) ∧
      Injective (newMap c ∘ torusUpper) ∧ ∀ s, velocity (newMap c ∘ torusUpper) s ≠ 0 := by
  have hl :=
    ((modelDiagram D c hc hdis).lower_isSmoothEmbedding (Fin.last D.d)).isEmbedding.injective
  have hu :=
    ((modelDiagram D c hc hdis).upper_isSmoothEmbedding (Fin.last D.d)).isEmbedding.injective
  have hls' := (modelDiagram D c hc hdis).contMDiff_lower (Fin.last D.d)
  have hus' := (modelDiagram D c hc hdis).contMDiff_upper (Fin.last D.d)
  have hlv := (modelDiagram D c hc hdis).isCurveFamily_lower.velocity_ne_zero (Fin.last D.d)
  have huv := (modelDiagram D c hc hdis).isCurveFamily_upper.velocity_ne_zero (Fin.last D.d)
  simp only [modelDiagram, modelCircles, Fin.snoc_last] at hl hu hls' hus' hlv huv
  exact ⟨⟨hls', hl, hlv⟩, hus', hu, huv⟩

/-- **The two crossings.**  Directions along the circles of the model and along those of the
disjoint union make both tori flat crossings, a coordinate at the crossing of the disjoint union
has the first direction as derivative of its inverse, and the map of the torus carries the
directions at that crossing to those at the crossing of the model.  The directions along the circles
of the model are constant real multiples of their velocities. -/
theorem exists_neckCrossings :
    ∃ (ξ η : D.Surface ⊕ AngleTorus → ℂ) (ξ' η' : ModelSurface c → ℂ)
      (φ : OpenPartialHomeomorph (D.Surface ⊕ AngleTorus) ℂ),
      IsFlatCrossing (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
        (range (newMap c ∘ torusUpper)) (newMap c (AngleTorus.mk 1 1)) (range ∘ D.lower)
        (range ∘ D.upper) (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) ξ' η' ∧
      IsFlatCrossing (sumOld D.Surface) (Sum.inr '' crossNbhd 1) (Sum.inr '' range torusLower)
        (Sum.inr '' range torusUpper) (Sum.inr (AngleTorus.mk 1 1)) (range ∘ D.lower)
        (range ∘ D.upper) (torus (sumCurves D D.lower torusLower))
        (torus (sumCurves D D.upper torusUpper)) ξ η ∧
      IsCrossingCoord φ (Sum.inr '' crossNbhd 1 : Set (D.Surface ⊕ AngleTorus))
        (Sum.inr '' range torusLower) (Sum.inr '' range torusUpper)
        (Sum.inr (AngleTorus.mk 1 1)) ∧
      (∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm 0 v =
        (ξ (Sum.inr (AngleTorus.mk 1 1)) * v : ℂ)) ∧
      (∀ a : ℂ, (∀ b : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (sumToModel D c)
          (Sum.inr (AngleTorus.mk 1 1)) b = (a * b : ℂ)) →
        a * ξ (Sum.inr (AngleTorus.mk 1 1)) = ξ' (newMap c (AngleTorus.mk 1 1)) ∧
        a * η (Sum.inr (AngleTorus.mk 1 1)) = η' (newMap c (AngleTorus.mk 1 1))) ∧
      ∃ r r' : ℝ, r ≠ 0 ∧ r' ≠ 0 ∧
        (∀ s, ξ' ((newMap c ∘ torusLower) s) = (r : ℂ) * velocity (newMap c ∘ torusLower) s) ∧
        ∀ s, η' ((newMap c ∘ torusUpper) s) = (r' : ℂ) * velocity (newMap c ∘ torusUpper) s := by
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have hcross := torusCircles_subset_crossNbhd (η := 1) one_pos
  have hnew : ∀ e ∈ crossNbhd 1, e ∈ (newMap c).source := fun e he =>
    (mem_newMap_source_crossNbhd hc he).1
  set y₀ := AngleTorus.mk (1 : Circle) 1
  have hy₀ : y₀ ∈ crossNbhd 1 := hcross.1 ⟨1, rfl⟩
  set k := sumToModel D c
  obtain ⟨hk, hk'⟩ := contMDiffOn_sumToModel (D := D) (c := c)
  have hks : ∀ e ∈ crossNbhd 1, Sum.inr e ∈ k.source := fun e he =>
    mem_sumToModel_source.2 ⟨e, hnew e he, rfl⟩
  have hband : ∀ {δ : Circle → AngleTorus}, (∀ t, δ t ∉ (torusCoordinates.coord 0).source) →
      range (newMap c ∘ δ) ⊆ torusBand c := fun hδ =>
    range_subset_iff.2 fun t => newMap_mem_torusBand c hc (hδ t)
  have hcirc : range (newMap c ∘ torusLower) ∩ range (newMap c ∘ torusUpper) = {newMap c y₀} := by
    rw [range_comp, range_comp, ← (newMap c).injOn.image_inter
      ((subset_union_left).trans (torusCircles_subset_source c hc))
      ((subset_union_right).trans (torusCircles_subset_source c hc)),
      range_torusLower_inter_range_torusUpper, image_singleton]
  obtain ⟨⟨hls', hl, hlv⟩, hus', hu, huv⟩ := modelCircles_spec hc hdis
  obtain ⟨φ', hφ', hφO⟩ := exists_crossingCoord_model (hc := hc)
    ((newMap c).isOpen_image_of_subset_source (isOpen_crossNbhd 1) hnew)
    (mem_image_of_mem _ hy₀)
  obtain ⟨ξ', η', hη', hA', hB', hd', hv'⟩ := exists_crossingFields hls' hus' hl hu
    hlv huv hφ'
  -- membership in the circles
  have hiff : ∀ {δ : Circle → AngleTorus}, range δ ⊆ crossNbhd 1 →
      ∀ q ∈ k.source, (q ∈ Sum.inr '' range δ ↔ k q ∈ range (newMap c ∘ δ)) := by
    intro δ hδ q hq
    obtain ⟨e, he, rfl⟩ := mem_sumToModel_source.1 hq
    rw [Sum.inr_injective.mem_set_image, show k (Sum.inr e) = newMap c e from sumToModel_inr e,
      range_comp]
    exact ((newMap c).injOn.mem_image_iff (fun _ h => hnew _ (hδ h)) he).symm
  have hkc : k (Sum.inr y₀) = newMap c y₀ := sumToModel_inr y₀
  have hkd : k.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨hk.mdifferentiableOn (by simp), hk'.mdifferentiableOn (by simp)⟩
  have hsrc : ∀ q ∈ (k.trans φ').source, q ∈ Sum.inr '' crossNbhd 1 := by
    rintro q ⟨hq, hq'⟩
    obtain ⟨e, he, rfl⟩ := mem_sumToModel_source.1 hq
    obtain ⟨e', he', hee⟩ := hφO hq'
    obtain rfl : e' = e := (newMap c).injOn (hnew _ he') he (hee.trans (sumToModel_inr e))
    exact mem_image_of_mem _ he'
  have hφ : IsCrossingCoord (k.trans φ') (Sum.inr '' crossNbhd 1) (Sum.inr '' range torusLower)
      (Sum.inr '' range torusUpper) (Sum.inr y₀) :=
    { mem_source := ⟨hks _ hy₀, show k (Sum.inr y₀) ∈ φ'.source from hkc ▸ hφ'.mem_source⟩
      apply_self := (congrArg φ' hkc).trans hφ'.apply_self
      source_subset := hsrc
      contMDiffOn := hφ'.contMDiffOn.comp (hk.mono fun _ hq => hq.1) fun _ hq => hq.2
      contMDiffOn_symm := hk'.comp (hφ'.contMDiffOn_symm.mono fun _ hq => hq.1) fun _ hq => hq.2
      mem_left_iff := fun q hq => (hiff hcross.1 q hq.1).trans (hφ'.mem_left_iff _ hq.2)
      mem_right_iff := fun q hq => (hiff hcross.2 q hq.1).trans (hφ'.mem_right_iff _ hq.2) }
  have hzk : φ'.symm 0 ∈ k.target := by rw [hφ'.symm_zero, ← hkc]; exact k.map_source (hks _ hy₀)
  refine ⟨pulledDirection k ξ', pulledDirection k η', ξ', η', k.trans φ', ?_, ?_, hφ, fun v => ?_,
    fun a ha => ⟨?_, ?_⟩, hv'⟩
  · exact
      { contMDiffOn := (contMDiffOn_oldPiece c).1
        contMDiffOn_symm := (contMDiffOn_oldPiece c).2
        isOpen := isOpen_torusBand c
        disjoint := disjoint_oldPiece_torusBand c
        lower_new := hband fun t => (mk_notMem_torusCoord_source t).1
        upper_new := hband fun t => (mk_notMem_torusCoord_source t).2
        inter_eq := hcirc
        lower_source := hls
        upper_source := hus
        torus_lower := torus_modelCircles D.lower torusLower
        torus_upper := torus_modelCircles D.upper torusUpper
        cross := hη'
        flat_lower := hA'
        flat_upper := hB' }
  · exact
      { contMDiffOn := (contMDiffOn_sumOld D.Surface).1
        contMDiffOn_symm := (contMDiffOn_sumOld D.Surface).2
        isOpen := IsOpenEmbedding.inr.isOpenMap _ (isOpen_crossNbhd 1)
        disjoint := (disjoint_sumOld _).mono_right (image_subset_range _ _)
        lower_new := image_mono hcross.1
        upper_new := image_mono hcross.2
        inter_eq := by
          rw [← image_inter Sum.inr_injective, range_torusLower_inter_range_torusUpper,
            image_singleton]
        lower_source := fun _ _ _ => mem_sumOld_source _
        upper_source := fun _ _ _ => mem_sumOld_source _
        torus_lower := rfl
        torus_upper := rfl
        cross := by
          show pulledDirection k η' _ = Complex.I * pulledDirection k ξ' _
          rw [pulledDirection, pulledDirection, hkc, hη', mul_div_assoc]
        flat_lower := fun p hp =>
          exists_straightening_pulledDirection hk hk' (hiff hcross.1) hA' hp
            (by obtain ⟨e, he, rfl⟩ := hp; exact hks e (hcross.1 he))
        flat_upper := fun p hp =>
          exists_straightening_pulledDirection hk hk' (hiff hcross.2) hB' hp
            (by obtain ⟨e, he, rfl⟩ := hp; exact hks e (hcross.2 he)) }
  · have h := mfderiv_symm_pulledDirection hk hk' hφ'.contMDiffOn_symm_real hφ'.zero_mem_target
      (η := ξ') (fun w => by rw [hφ'.symm_zero]; exact hd' w) hzk v
    rwa [hφ'.symm_zero, ← hkc, k.left_inv (hks _ hy₀)] at h
  all_goals
    have h := fun η => (ha _).symm.trans (mfderiv_pulledDirection hkd η (hks _ hy₀) 1)
    simp only [mul_one, hkc] at h
    exact h _

end HeegaardFloer.NeckSigns

end
