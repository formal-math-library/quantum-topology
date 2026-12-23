/-
Maps that are products with collars along a track, near a segment over a marked point.
-/
import Canon.DGGPR.DecoratedSurface
import Canon.Lemmas.CGP.EndFlow
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# Segments of collars along a track

A track on the end of a decorated surface starts at the identity and keeps the marked points with
their framings.  A map that is a product with collars along a track is, on the segment over a
marked point, a local diffeomorphism which carries the framed segment to the framed segment.

## Main definitions

* `DefectTQFT.IsEndTrack`: tracks on a decorated surface.

## Main results

* `DefectTQFT.isLocalDiffeomorphAt_of_shear`, `DefectTQFT.tangentMap_collarFlow_of_slice`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open BordismB DGGPR Manifold

noncomputable section

universe u

namespace DefectTQFT

variable {C : Type u}

/-- A family of bijections of a surface which is the identity up to time `1 / 3`, constant from
time `2 / 3`, keeps the marked points with their framings, and is smooth with smooth inverses
near them, jointly in the time. -/
structure IsEndTrack (S : DecoratedSurface C) (q : ℝ → S.surface.carrier → S.surface.carrier) :
    Prop where
  continuous : Continuous fun z : ℝ × S.surface.carrier => q z.1 z.2
  bijective : ∀ t, Bijective (q t)
  eq_id : ∀ t, t ≤ 1 / 3 → ∀ y, q t y = y
  eq_one : ∀ t, 2 / 3 ≤ t → q t = q 1
  apply_pt : ∀ p ∈ S.marks, ∀ t, q t p.pt = p.pt
  mfderiv_vec : ∀ p ∈ S.marks, ∀ t, mfderiv (𝓡 2) (𝓡 2) (q t) p.pt p.vec = p.vec
  regular : ∀ p ∈ S.marks, ∀ t, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
    (fun z : ℝ × S.surface.carrier => (z.1, q z.1 z.2)) (t, p.pt)

/-- The identity is a track. -/
theorem IsEndTrack.refl (S : DecoratedSurface C) : IsEndTrack S fun _ y => y where
  continuous := continuous_snd
  bijective _ := bijective_id
  eq_id _ _ _ := rfl
  eq_one _ _ := rfl
  apply_pt _ _ _ := rfl
  mfderiv_vec p _ _ := by
    rw [show (fun y : S.surface.carrier => y) = id from rfl, mfderiv_id]
    rfl
  regular p _ t :=
    (Diffeomorph.refl (𝓘(ℝ).prod (𝓡 2)) (ℝ × S.surface.carrier) ∞).isLocalDiffeomorph (t, p.pt)

theorem IsEndTrack.mdifferentiableAt {S : DecoratedSurface C}
    {q : ℝ → S.surface.carrier → S.surface.carrier} (hq : IsEndTrack S q)
    {p : MarkedPoint C S.surface}
    (hp : p ∈ S.marks) (t : ℝ) : MDifferentiableAt (𝓡 2) (𝓡 2) (q t) p.pt :=
  (mdifferentiableAt_snd.comp p.pt (((hq.regular p hp t).mdifferentiableAt (by simp)).comp p.pt
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) :)

section Segment

variable {F : ClosedOrientedManifold 2} {X X' : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X']
  {c : EuclideanHalfSpace 1 × F.carrier → X} {c' : EuclideanHalfSpace 1 × F.carrier → X'}
  {f : X → X'}

/-- Where a map carries a collar to a collar it is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_collar
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c')
    {z : EuclideanHalfSpace 1 × F.carrier} (h : ∀ᶠ w in 𝓝 z, f (c w) = c' w) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f (c z) :=
  (hc z).of_comp_right ((hc' z).congr_of_eventuallyEq h)

/-- Inside a collar, along a track that is regular at a point, a product with the collars is a
local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_shear
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c') {q : ℝ → F.carrier → F.carrier}
    {δ : ℝ} (hδ : 0 < δ) {s : ℝ} (hs : 0 < s) {y : F.carrier}
    (hreg : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
      (fun z : ℝ × F.carrier => (z.1, q z.1 z.2)) (s / δ, y))
    (h : ∀ᶠ w in 𝓝 (halfLineMk s, y), f (c w) = c' (w.1, q (halfLineCoord w.1 / δ) w.2)) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f (c (halfLineMk s, y)) := by
  let σ : (ℝ × F.carrier) ≃ₘ⟮𝓘(ℝ).prod (𝓡 2), 𝓘(ℝ).prod (𝓡 2)⟯ ℝ × F.carrier :=
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 δ⁻¹ (by positivity))
      ).toDiffeomorph).prodCongr (Diffeomorph.refl (𝓡 2) F.carrier ∞)
  have hσ : ∀ z, σ z = (z.1 / δ, z.2) := fun z => Prod.ext (by
    show δ⁻¹ • z.1 = z.1 / δ
    rw [smul_eq_mul]; ring) rfl
  set ι : ℝ × F.carrier → EuclideanHalfSpace 1 × F.carrier := fun z => (halfLineMk (0 + z.1), z.2)
    with hι
  have hz : ι (s, y) = (halfLineMk s, y) := by simp [hι]
  have hιd : ∀ z : ℝ × F.carrier, 0 < z.1 →
      IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ ι z := fun z hz =>
    isLocalDiffeomorphAt_prod_halfLineMk_add (by simpa using hz)
  have hG : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
      (σ.symm ∘ (fun z : ℝ × F.carrier => (z.1, q z.1 z.2)) ∘ σ) (s, y) :=
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (σ.isLocalDiffeomorph (s, y))
      (by rw [hσ]; exact hreg)) (σ.symm.isLocalDiffeomorph _)
  set G := σ.symm ∘ (fun z : ℝ × F.carrier => (z.1, q z.1 z.2)) ∘ σ with hGdef
  have hGv : ∀ z, G z = (z.1, q (z.1 / δ) z.2) := fun z => σ.injective (by
    show σ (σ.symm ((σ z).1, q (σ z).1 (σ z).2)) = σ (z.1, q (z.1 / δ) z.2)
    rw [σ.apply_symm_apply, hσ, hσ])
  have hG1 : (G (s, y)).1 = s := by rw [hGv]
  have h₂ : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (c' ∘ ι ∘ G) (s, y) :=
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ hG (hιd _ (hG1.symm ▸ hs))) (hc' _)
  have h₁ : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (c ∘ ι) (s, y) :=
    IsLocalDiffeomorphAt.comp _ _ (hιd _ hs) (hc _)
  have e : f ∘ c ∘ ι =ᶠ[𝓝 (s, y)] c' ∘ ι ∘ G := by
    have ht : Tendsto ι (𝓝 (s, y)) (𝓝 (halfLineMk s, y)) := hz ▸
      (((continuous_halfLineMk.comp (continuous_const.add continuous_fst)).prodMk
        continuous_snd).tendsto (s, y))
    filter_upwards [ht.eventually h, (isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (0 : ℝ) < (s, y).1 from hs)] with z hz hz0
    simp only [Function.comp_apply]
    rw [hz, hGv, hι]
    simp only
    rw [halfLineCoord_mk_of_nonneg (by linarith [show (0 : ℝ) < z.1 from hz0]), zero_add]
  exact hz ▸ h₁.of_comp_right (h₂.congr_of_eventuallyEq e)

/-- A map that carries parallel surfaces of one collar to those of another through a map of the
surface which keeps a vector carries the pushed vector to the pushed vector. -/
theorem tangentMap_collarFlow_of_slice
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c') {x : F.carrier}
    {w : TangentSpace (𝓡 2) x} {s : ℝ} (hf : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f
      (c (halfLineMk s, x))) {g : F.carrier → F.carrier}
    (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g x) (hgx : g x = x)
    (hgw : (mfderiv (𝓡 2) (𝓡 2) g x w : EuclideanSpace ℝ (Fin 2)) = w)
    (h : ∀ᶠ y in 𝓝 x, f (c (halfLineMk s, y)) = c' (halfLineMk s, g y)) :
    tangentMap (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f (CGP.collarFlow c x w s) =
      CGP.collarFlow c' x w s := by
  have hd : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
      {d : EuclideanHalfSpace 1 × F.carrier → Y},
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ d → ∀ y : F.carrier,
        MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => d (halfLineMk s, y)) y := fun hd y =>
    (hd.mdifferentiable (by simp) _).comp y (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  refine Bundle.TotalSpace.ext (h.self_of_nhds.trans (by rw [hgx]; rfl)) (heq_of_eq ?_)
  have key : ((fun y => f (c (halfLineMk s, y))) : F.carrier → X') =ᶠ[𝓝 x]
      (fun y => c' (halfLineMk s, y)) ∘ g := h
  have h1 := mfderiv_comp x hf (hd hc x)
  have h2 := mfderiv_comp x (hd hc' (g x)) hg
  have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L w)
    (h1.symm.trans (key.mfderiv_eq.trans h2))
  show (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f _ (CGP.collarFlow c x w s).2 :
    EuclideanSpace ℝ (Fin (2 + 1))) = (CGP.collarFlow c' x w s).2
  rw [CGP.collarFlow_snd hc, CGP.collarFlow_snd hc']
  refine h3.trans ?_
  show (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => c' (halfLineMk s, y)) (g x) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) (mfderiv (𝓡 2) (𝓡 2) g x w) = _
  rw [hgw, hgx]

end Segment

end DefectTQFT
