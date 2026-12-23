/-
Flat graphs on a thickened surface are ribbon graphs of the bordism.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Basic
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Immersion
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Normal
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Thickened
import Canon.Lemmas.DefectTQFT.RTDefect.FlatGraph.Transition
import Canon.Lemmas.RibbonGraph.GermStraighten
import Canon.RibbonGraph.EmptyBoundary

/-!
# Flat graphs in a bordism

A thickening of a surface in a bordism makes a flat graph on it a ribbon graph of the bordism: a
neighbourhood of the graph is placed in space by a map in general position, widened along a normal
field, and so drawn in the cube.

## Main definitions

* `FieldTheoryResults.RTDefect.FlatGraph.diagram`: the drawing in the cube.

## Main results

* `FieldTheoryResults.RTDefect.FlatGraph.exists_thickenedGraph`: the ribbon graph of the bordism.
-/

open Set Filter Topology CategoryTheory MonoidalCategory DefectTQFT.RTDefect DGGPR
open RibbonGraphB (level outward unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect.FlatGraph

variable {F : BordismB.ClosedOrientedManifold 2} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- A flat graph has a map to space. -/
theorem exists_map (P : FlatGraph F C) :
    ∃ f n : F.carrier → ℝ × ℝ × ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ n ∧ InjOn f P.points ∧
      (∀ x ∈ P.points, f x ∈ RibbonGraphB.openCube) ∧
      (∀ x ∈ P.points, (thickOrientation F.orientation).PreservesAt spaceOr (widened f n) (x, 0)) ∧
      ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (f ∘ P.square c) q (0, 1)).2.2 := by
  obtain ⟨f, hf, hfi, hfK, hup⟩ := exists_immersion P.square_smooth P.square_injective
    (fun c q hq => (P.square_positive c q hq).bijective_mfderiv) P.curve_smooth
  obtain ⟨n, hn, hno⟩ := exists_normal F.orientation hf P.isCompact_points.isClosed
    fun x hx => (hfK x hx).2
  exact ⟨f, n, hf, hn, hfi, fun x hx => (hfK x hx).1, hno, hup⟩

/-- Maps of space that keep the orientation have positive frames. -/
theorem det3_pos {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hp : spaceOr.PreservesAt spaceOr h p) :
    0 < RibbonGraphB.det3 (fderiv ℝ h p (1, 0, 0)) (fderiv ℝ h p (0, 1, 0))
      (fderiv ℝ h p (0, 0, 1)) := by
  have h1 := RibbonGraphB.det_spaceBasis fun i =>
    fderiv ℝ h p (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord i)
  rw [RibbonGraphB.spaceBasis_apply.1, RibbonGraphB.spaceBasis_apply.2.1,
    RibbonGraphB.spaceBasis_apply.2.2] at h1
  have h2 := (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord).det_comp
    (fderiv ℝ h p : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) (Module.Basis.ofEquivFun RibbonGraphB.spaceCoord)
  rw [Module.Basis.det_self, mul_one] at h2
  rw [← h1]
  exact (RibbonGraphB.det_fderiv_pos_of_preservesAt hp).trans_eq h2.symm

/-- The widened map on the surface. -/
theorem widened_zero {M : Type*} (f n : M → ℝ × ℝ × ℝ) (x : M) : widened f n (x, 0) = f x := by
  simp [widened]

/-- The widened map across the surface. -/
theorem mfderiv_widened_fibre {M : Type*} (f n : M → ℝ × ℝ × ℝ) (x : M) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t => widened f n (x, t)) (0 : ℝ) (1 : ℝ) = n x := by
  have h : HasFDerivAt (fun t : ℝ => f x + t • n x) _ 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const (n x)).const_add (f x)
  rw [mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun h.fderiv (1 : ℝ)).trans (one_smul ℝ _)

/-- The velocity of a curve placed in space. -/
theorem deriv_placed_curve {f n : F.carrier → ℝ × ℝ × ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f)
    (hn : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ n) {γ : ℝ → F.carrier} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ s) :
    deriv (fun u => f (γ u)) s = mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (widened f n) (γ s, 0)
      (mfderiv 𝓘(ℝ) (𝓡 2) γ s (1 : ℝ), (0 : ℝ)) := by
  rw [← mfderiv_thickened_curve ((contMDiff_widened hf hn).mdifferentiableAt (by simp)) hγ,
    mfderiv_eq_fderiv]
  simp only [widened_zero]
  rfl

/-- The derivative of a square placed in space. -/
theorem fderiv_placed_square {f n : F.carrier → ℝ × ℝ × ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f) (hn : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ n)
    {κ : ℝ × ℝ → F.carrier} {q : ℝ × ℝ} (hκ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q) (v : ℝ × ℝ) :
    fderiv ℝ (fun u => f (κ u)) q v =
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (widened f n) (κ q, 0)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) κ q v, (0 : ℝ)) := by
  rw [← mfderiv_thickened_square ((contMDiff_widened hf hn).mdifferentiableAt (by simp)) hκ,
    mfderiv_eq_fderiv]
  simp only [widened_zero]
  rfl

/-- The drawing of a flat graph in the cube. -/
def diagram (P : FlatGraph F C) {f n : F.carrier → ℝ × ℝ × ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f) (hn : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ n)
    (hi : InjOn f P.points) (hc : ∀ x ∈ P.points, f x ∈ RibbonGraphB.openCube)
    (ho : ∀ x ∈ P.points, (thickOrientation F.orientation).PreservesAt spaceOr (widened f n) (x, 0))
    (hu : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (f ∘ P.square c) q (0, 1)).2.2) :
    RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅ :=
  have hcm : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, P.curve r s ∈ P.points := fun r s hs =>
    Or.inr (mem_iUnion.2 ⟨r, s, hs, rfl⟩)
  have hsm : ∀ c, ∀ q ∈ unitSquare, P.square c q ∈ P.points := fun c q hq =>
    Or.inl (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  have hΨ : ∀ x, MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (widened f n) (x, 0) :=
    fun x => (contMDiff_widened hf hn).mdifferentiableAt (by simp)
  have hcd : ∀ r s, MDifferentiableAt 𝓘(ℝ) (𝓡 2) (P.curve r) s := fun r s =>
    (P.curve_smooth r).mdifferentiableAt (by simp)
  have hsd : ∀ c q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (P.square c) q := fun c q =>
    (P.square_smooth c).mdifferentiableAt (by simp)
  have hcurve := fun r s => deriv_placed_curve hf hn (hcd r s)
  have hsquare := fun c q => fderiv_placed_square hf hn (hsd c q)
  { graph := P.graph
    colouring := P.colouring
    strand := fun r s => f (P.curve r s)
    framing := fun r s => n (P.curve r s)
    plaque := fun c q => f (P.square c q)
    boundary_covered := fun top a ha => by cases top <;> exact (notMem_empty _ ha).elim
    plaque_upward := hu
    strand_contDiff := fun r => (hf.comp (P.curve_smooth r)).contDiff
    framing_contDiff := fun r => (hn.comp (P.curve_smooth r)).contDiff
    plaque_contDiff := fun c => (hf.comp (P.square_smooth c)).contDiff
    framing_independent := fun r s hs => by
      have h := linearIndependent_thickened (hΨ _) (ho _ (hcm r s hs)).bijective_mfderiv.1
        (hcd r s) (P.curve_regular r s hs)
      rw [mfderiv_thickened_curve (hΨ _) (hcd r s), mfderiv_widened_fibre] at h
      rw [hcurve]
      exact h
    plaque_immersion := fun c q hq v w h => by
      have h' := (ho _ (hsm c q hq)).bijective_mfderiv.1
        ((hsquare c q v).symm.trans (h.trans (hsquare c q w)))
      exact (P.square_positive c q hq).bijective_mfderiv.1 (congrArg Prod.fst h')
    annular_periodic := fun r hr => absurd (P.annular_eq r) (by simp [hr])
    strand_injective := fun r r' s s' hs hs' h => by
      obtain ⟨h1, h2⟩ := P.curve_injective r r' s hs s' hs' (hi (hcm r s hs) (hcm r' s' hs') h)
      exact ⟨h1, Or.inl h2⟩
    plaque_injective := fun c c' q q' hq hq' h =>
      P.square_injective c c' q hq q' hq' (hi (hsm c q hq) (hsm c' q' hq') h)
    strand_plaque := fun r c s q hs hq h =>
      P.curve_square r c s hs q hq (hi (hcm r s hs) (hsm c q hq) h)
    legs_attached := fun c top => by
      obtain ⟨xs, hsort, hxs, hall⟩ := P.legs_attached c top
      refine ⟨xs, hsort, hxs, List.forall₂_iff_get.2 ⟨hall.length_eq, fun i h h' => ?_⟩⟩
      obtain ⟨hb, he, a, β, hβ, hv⟩ := hall.get h h'
      have hx := hxs _ (List.get_mem xs ⟨i, h'⟩)
      set x := xs.get ⟨i, h'⟩
      generalize (P.graph.legs c top).get ⟨i, h⟩ = p at hb he hv
      obtain ⟨r, b⟩ := p
      have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
        ⟨Ioo_subset_Icc_self hx, level_mem top⟩
      refine ⟨congrArg f he, ⟨-outward b * a, β, hβ, ?_⟩, ?_⟩
      · have hlin : ∀ L L' : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ × ℝ × ℝ,
            L = L' → ∀ (u v w : EuclideanSpace ℝ (Fin 2)) (V V₁ V₂ : ℝ × ℝ × ℝ),
            w = a • u + β • v → V = L (w, (0 : ℝ)) → V₁ = L' (u, (0 : ℝ)) →
            V₂ = L' (v, (0 : ℝ)) →
            (-outward b) • V = (-outward b * a) • V₁ + (β * outward top) • V₂ := by
          rintro L _ rfl u v _ _ _ _ rfl rfl rfl rfl
          rw [← map_smul, ← map_smul, ← map_smul, ← map_add]
          refine congrArg L (Prod.ext ?_ (by simp))
          have hβb : β * outward top = -outward b * β := by
            dsimp only at hb
            subst hb
            cases top <;> simp [outward]
          simp only [Prod.smul_fst, Prod.fst_add, smul_add, smul_smul, hβb]
        exact hlin _ _ (congrArg (fun y => (mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (widened f n) (y, (0 : ℝ)) : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) he)
          _ _ _ _ _ _ hv (hcurve r _) (hsquare c _ _) (hsquare c _ _)
      · obtain ⟨φ, -, hφo, hφ1, hφ2, hφ3⟩ := exists_thickenedBox (hΨ _) (ho _ (hsm c _ hq))
          (hsd c _) (P.square_positive c _ hq)
        rw [mfderiv_widened_fibre] at hφ3
        simp only [widened_zero, mfderiv_eq_fderiv] at hφ1 hφ2 hφ3
        exact (det3_pos hφo).trans_eq (congr (congr (congrArg RibbonGraphB.det3 hφ1) hφ2)
          (hφ3.trans (congrArg n he).symm))
    strand_mem_openCube := fun r s hs _ => hc _ (hcm r s hs)
    plaque_mem_openCube := fun c q hq => hc _ (hsm c q hq)
    free_end := fun b hb => by
      obtain ⟨c, top, h⟩ := P.attached b.1 b.2
      exact absurd h (hb.2 c top) }

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {Φ : F.carrier × ℝ → W.carrier}

/-- **A flat graph on a thickened surface is a ribbon graph of the bordism**, with its coupons. -/
theorem exists_thickenedGraph_legs (P : FlatGraph F C) (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (hΦ : IsThickening W.orientation Φ) :
    ∃ G : CobordismGraph (S := S) (S' := S') W, G.figure = P.thickenedFigure Φ ∧
      ∀ c : Fin G.diagram.graph.coupons, ∃ c' : Fin P.graph.coupons,
        Arrow.mk (G.diagram.colouring.coupon c) = Arrow.mk (P.colouring.coupon c') ∧
        ∀ top, (G.diagram.graph.legs c top).map
            (fun b => (G.diagram.colouring.ribbon b.1, G.diagram.graph.upward b !top)) =
          (P.graph.legs c' top).map fun b => (P.colouring.ribbon b.1, P.graph.upward b !top) := by
  obtain ⟨f, n, hf, hn, hi, hc, ho, hu⟩ := P.exists_map
  obtain ⟨N, j, hN, hsub, hj⟩ := exists_transition (o := thickOrientation F.orientation)
    (o' := spaceOr) (o'' := W.orientation) (contMDiff_widened hf hn) hΦ.1
    (K := P.points ×ˢ {0}) (P.isCompact_points.prod isCompact_singleton)
    (by
      rintro ⟨x, _⟩ ⟨hx, rfl⟩ ⟨y, _⟩ ⟨hy, rfl⟩ e
      rw [widened_zero, widened_zero] at e
      exact congrArg (·, (0 : ℝ)) (hi hx hy e))
    (by
      rintro ⟨x, _⟩ ⟨hx, rfl⟩ ⟨y, _⟩ ⟨hy, rfl⟩ e
      exact congrArg (·, (0 : ℝ)) (hΦ.2.1 e))
    (by
      rintro ⟨x, _⟩ ⟨hx, rfl⟩
      exact ho x hx)
    (by
      rintro ⟨x, _⟩ ⟨hx, rfl⟩
      exact hΦ.2.2 x)
  have hcm : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, P.curve r s ∈ P.points := fun r s hs =>
    Or.inr (mem_iUnion.2 ⟨r, s, hs, rfl⟩)
  have hsm : ∀ c, ∀ q ∈ unitSquare, P.square c q ∈ P.points := fun c q hq =>
    Or.inl (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  have hmem : ∀ x ∈ P.points, f x ∈ N := fun x hx => hsub ⟨(x, 0), ⟨hx, rfl⟩, widened_zero f n x⟩
  have hval : ∀ h, ∀ x ∈ P.points, j h (f x) = Φ (x, 0) := fun h x hx =>
    (congrArg (j h) (widened_zero f n x)).symm.trans ((hj h).2.2.2 (x, 0) ⟨hx, rfl⟩).self_of_nhds
  let G : CobordismGraph (S := S) (S' := S') W :=
    { bottom := ∅
      top := ∅
      diagram := P.diagram hf hn hi hc ho hu
      nhd := N
      chart := j
      isOpen_nhd := hN
      support_subset_nhd := by
        rintro _ ⟨h | h, -⟩
        · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 h
          exact hmem _ (hcm r s hs)
        · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 h
          exact hmem _ (hsm c q hq)
      contMDiffOn_chart := fun h => (hj h).1
      injOn_chart := fun h => (hj h).2.1
      preservesAt_chart := fun h => (hj h).2.2.1
      bottom_end := fun a ha => (notMem_empty a ha).elim
      marks_bottom := fun p hp => by simp [hS] at hp
      top_end := fun a ha => (notMem_empty a ha).elim
      marks_top := fun p hp => by simp [hS'] at hp }
  have hder : ∀ h, ∀ x ∈ P.points, ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j h) (f x)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (widened f n) (x, 0) v) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) Φ (x, 0) v := fun h x hx v => by
    have e := mfderiv_comp (x, (0 : ℝ)) (I := (𝓡 2).prod 𝓘(ℝ)) (g := j h) (f := widened f n)
      (((hj h).1.contMDiffAt (hN.mem_nhds
        ((widened_zero f n x).symm ▸ hmem x hx))).mdifferentiableAt (by simp))
      ((contMDiff_widened hf hn).mdifferentiableAt (by simp))
    rw [((hj h).2.2.2 (x, 0) ⟨hx, rfl⟩).mfderiv_eq, widened_zero] at e
    exact (DFunLike.congr_fun e v).symm
  have hpush : ∀ h r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b c : ℝ,
      pushPoint (j h) (f (P.curve r s),
        (a * outward (P.graph.dir r)) • deriv (fun u => f (P.curve r u)) s,
        b • n (P.curve r s) + c • deriv (fun u => f (P.curve r u)) s, P.colouring.ribbon r) =
      ⟨Φ (P.curve r s, 0), a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (P.curve r u, 0)) s 1,
        b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Φ (P.curve r s, t)) 0 1 +
          c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (P.curve r u, 0)) s 1,
        P.colouring.ribbon r⟩ := fun h r s hs a b c => by
    let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j h) (f (P.curve r s))
    have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (P.curve r) s :=
      (P.curve_smooth r).mdifferentiableAt (by simp)
    have hΦd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) Φ (P.curve r s, 0) :=
      hΦ.1.mdifferentiableAt (by simp)
    have h1 : L (deriv (fun u => f (P.curve r u)) s) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (P.curve r u, 0)) s (1 : ℝ) := by
      rw [deriv_placed_curve hf hn hd]
      exact (hder h _ (hcm r s hs) _).trans (mfderiv_thickened_curve hΦd hd).symm
    have h2 : L (n (P.curve r s)) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Φ (P.curve r s, t)) (0 : ℝ) (1 : ℝ) := by
      have e := mfderiv_thickened_fibre
        ((contMDiff_widened hf hn).mdifferentiableAt (x := (P.curve r s, (0 : ℝ))) (by simp))
      rw [mfderiv_widened_fibre] at e
      rw [e]
      exact (hder h _ (hcm r s hs) _).trans (mfderiv_thickened_fibre hΦd).symm
    refine figurePoint_ext (hval h _ (hcm r s hs)) ?_ ?_ _
    · simp only [P.dir_eq, outward, if_true, mul_one]
      exact (map_smul L _ _).trans (congrArg (a • ·) h1)
    · exact (map_add L _ _).trans (congrArg₂ (· + ·) ((map_smul L _ _).trans (congrArg (b • ·) h2))
        ((map_smul L _ _).trans (congrArg (c • ·) h1)))
  have hplaque : ∀ h c, (j h ∘ unitSquare.domRestrict fun q => f (P.square c q)) =
      fun q : unitSquare => Φ (P.square c q, 0) := fun h c => funext fun q => hval h _ (hsm c q q.2)
  refine ⟨G, Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_), fun c => ⟨c, rfl, fun _ => rfl⟩⟩
  · rw [G.mem_figure_fst_iff]
    constructor
    · rintro ⟨h, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, -, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, c, hpush h r s hs a b c⟩
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      exact ⟨⟨_, hmem _ (hcm r s hs)⟩, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hc _ (hcm r s hs),
        hpush _ r s hs a b c⟩
  · rw [G.mem_figure_snd_iff]
    constructor
    · rintro ⟨h, _, ⟨c, rfl⟩, hw, hsame⟩
      exact ⟨c, hw, hplaque h c ▸ hsame⟩
    · rintro ⟨c, hw, hsame⟩
      have hq : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
      exact ⟨⟨_, hmem _ (hsm c _ hq)⟩, _, ⟨c, rfl⟩, hw, (hplaque _ c).symm ▸ hsame⟩

/-- **A flat graph on a thickened surface is a ribbon graph of the bordism.** -/
theorem exists_thickenedGraph (P : FlatGraph F C) (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (hΦ : IsThickening W.orientation Φ) :
    ∃ G : CobordismGraph (S := S) (S' := S') W, G.figure = P.thickenedFigure Φ :=
  (P.exists_thickenedGraph_legs hS hS' hΦ).imp fun _ h => h.1

end FieldTheoryResults.RTDefect.FlatGraph

end
