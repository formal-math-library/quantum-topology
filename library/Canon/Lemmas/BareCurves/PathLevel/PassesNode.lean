/-
Curves that pass a node, in another parametrisation.
-/
import Canon.Lemmas.BareCurves.PathLevel.NodeCurves
import Canon.Lemmas.BareCurves.Value.RestrictValue
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Nodes of reparametrised curves

A curve passes a node if it does so in another parametrisation.

## Main definitions

* `BareCurves.Band.comp`, `BareCurves.Hole.comp`: smoothings of nodes, in another parametrisation.

## Main result

* `BareCurves.PassesNode.of_isIsomorphic`: isomorphic curves pass a node at the same times.
-/

open BorderedRiemannSurface (IsBiholomorphism apply_mem_boundary_iff apply_mem_interior_iff)
open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {u v : BareMap (range i)}
  {e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier}

section Smoothing

/-- Equality with a value of a reparametrisation. -/
private theorem apply_eq_iff (x : u.carrier) (y : v.carrier) : e x = y ↔ x = e.symm y :=
  e.toEquiv.eq_symm_apply.symm

/-- Preimages are images under the inverse. -/
private theorem preimage_image (A : Set v.carrier) : e ⁻¹' A = e.symm '' A :=
  (e.toEquiv.image_symm_eq_preimage A).symm

/-- The surface without two half discs, in another parametrisation. -/
private theorem preimage_offDiscs (ρ r : ℝ) (α β : ℂ → v.carrier) :
    e ⁻¹' offDiscs ρ r α β = offDiscs ρ r (e.symm ∘ α) (e.symm ∘ β) := by
  ext x
  refine forall₃_congr fun a _ _ => ?_
  rw [comp_apply, comp_apply, ne_eq, ne_eq, apply_eq_iff, apply_eq_iff]

/-- Half discs, in another parametrisation. -/
theorem IsEdgeDisc.comp_symm {ρ : ℝ} {α : ℂ → v.carrier} (h : IsEdgeDisc ρ α) :
    IsEdgeDisc ρ (e.symm ∘ α) where
  isOpenEmbedding := e.symm.toHomeomorph.isOpenEmbedding.comp h.isOpenEmbedding
  contMDiffOn := e.symm.contMDiff.comp_contMDiffOn h.contMDiffOn
  mem_boundary_iff a ha := (apply_mem_boundary_iff e.symm _).trans (h.mem_boundary_iff a ha)

/-- A map that preserves the orientation does so in another parametrisation. -/
private theorem preservesAt_comp {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {f : v.carrier → S}
    (he : IsBiholomorphism e) {x : u.carrier}
    (h : (BorderedRiemannSurface.orientation v.carrier).PreservesAt
      (BorderedRiemannSurface.orientation S) f (e x)) :
    (BorderedRiemannSurface.orientation u.carrier).PreservesAt
      (BorderedRiemannSurface.orientation S) (f ∘ e) x := by
  refine h.comp (preserves_orientation he x) ?_ (e.mdifferentiable (by simp) x)
  by_contra h1
  obtain ⟨A, hA, -⟩ := h
  have h2 : A (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) = 0 :=
    (hA _).trans (DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt h1) _)
  have h3 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) = 0 := A.map_eq_zero_iff.1 h2
  simpa using congrFun (congrArg WithLp.ofLp h3) 0

/-- Smooth families, in another parametrisation. -/
private theorem eventually_contMDiffAt_comp {f : ℝ → v.carrier → X} {x : u.carrier}
    (h : ∀ᶠ q in 𝓝 ((0 : ℝ), e x), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × v.carrier => f q.1 q.2) q) :
    ∀ᶠ q in 𝓝 ((0 : ℝ), x), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × u.carrier => f q.1 (e q.2)) q := by
  have h1 : Continuous fun q : ℝ × u.carrier => (q.1, e q.2) :=
    continuous_fst.prodMk (e.continuous.comp continuous_snd)
  refine (h1.tendsto ((0 : ℝ), x)).eventually h |>.mono fun q hq => ?_
  exact ContMDiffAt.comp q (f := fun q : ℝ × u.carrier => (q.1, e q.2)) hq
    (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd) q)

variable {J' : ℝ → EndoField E X} {t : ℝ}

/-- A band of a curve, in another parametrisation of the curve. -/
def Band.comp (B : Band J' i t v) (he : IsBiholomorphism e) (hve : v.toFun ∘ e = u.toFun) :
    Band J' i t u where
  time := B.time
  curve := B.curve
  chart := B.chart
  region := B.region
  radius := B.radius
  left := e.symm ∘ B.left
  right := e.symm ∘ B.right
  path r := B.path r ∘ e
  map r := B.map r ∘ e
  radius_pos := B.radius_pos
  time_zero := B.time_zero
  contDiffOn_time := B.contDiffOn_time
  isFlatChart := B.isFlatChart
  isEdgeDisc_left := B.isEdgeDisc_left.comp_symm
  isEdgeDisc_right := B.isEdgeDisc_right.comp_symm
  disjoint := by
    rw [image_comp, image_comp]
    exact (disjoint_image_iff e.symm.injective).2 B.disjoint
  path_zero := by rw [B.path_zero, hve]
  eventually_contMDiffAt_path x hx hx' := eventually_contMDiffAt_comp
    (B.eventually_contMDiffAt_path (e x) (fun h => hx ((apply_eq_iff _ _).1 h))
      fun h => hx' ((apply_eq_iff _ _).1 h))
  path_left r hr a ha har := by
    simpa only [comp_apply, e.apply_symm_apply] using B.path_left r hr a ha har
  path_right r hr a ha har := by
    simpa only [comp_apply, e.apply_symm_apply] using B.path_right r hr a ha har
  isClean := B.isClean
  isEdgeHolomorphic := B.isEdgeHolomorphic
  contMDiffOn_map r hr := by
    rw [← preimage_offDiscs]
    exact (B.contMDiffOn_map r hr).comp e.contMDiff.contMDiffOn Subset.rfl
  preservesAt_map r hr x hx := by
    rw [← preimage_offDiscs] at hx
    exact preservesAt_comp he (B.preservesAt_map r hr _ hx)
  map_mem_boundary_iff r hr x hx := by
    rw [← preimage_offDiscs] at hx
    exact (B.map_mem_boundary_iff r hr _ hx).trans (apply_mem_boundary_iff e x)
  curve_map r hr x hx := by
    rw [← preimage_offDiscs] at hx
    exact B.curve_map r hr _ hx
  surjOn_map r hr := by
    rw [← preimage_offDiscs]
    exact (B.surjOn_map r hr).comp fun y hy =>
      ⟨e.symm y, by rwa [mem_preimage, e.apply_symm_apply], e.apply_symm_apply y⟩
  map_eq_map_iff r hr x hx y hy := by
    rw [← preimage_offDiscs] at hx hy
    refine (B.map_eq_map_iff r hr _ hx _ hy).trans (or_congr e.injective.eq_iff ?_)
    simp only [comp_apply, Sym2.eq_iff, apply_eq_iff]

/-- A hole of a curve, in another parametrisation of the curve. -/
def Hole.comp (B : Hole J' i t v) (he : IsBiholomorphism e) (hve : v.toFun ∘ e = u.toFun) :
    Hole J' i t u where
  time := B.time
  curve := B.curve
  chart := B.chart
  region := B.region
  radius := B.radius
  disc := e.symm ∘ B.disc
  path r := B.path r ∘ e
  map r := B.map r ∘ e
  radius_pos := B.radius_pos
  time_zero := B.time_zero
  contDiffOn_time := B.contDiffOn_time
  isFlatChart := B.isFlatChart
  isOpenEmbedding_disc := e.symm.toHomeomorph.isOpenEmbedding.comp B.isOpenEmbedding_disc
  contMDiffOn_disc := e.symm.contMDiff.comp_contMDiffOn B.contMDiffOn_disc
  disc_mem_interior a ha := (apply_mem_interior_iff e.symm _).2 (B.disc_mem_interior a ha)
  path_zero := by rw [B.path_zero, hve]
  eventually_contMDiffAt_path x hx := eventually_contMDiffAt_comp
    (B.eventually_contMDiffAt_path (e x) fun h => hx ((apply_eq_iff _ _).1 h))
  path_disc r hr a ha har := by
    simpa only [comp_apply, e.apply_symm_apply] using B.path_disc r hr a ha har
  isClean := B.isClean
  isEdgeHolomorphic := B.isEdgeHolomorphic
  contMDiffOn_map r hr := by
    rw [image_comp, ← preimage_image]
    exact (B.contMDiffOn_map r hr).comp e.contMDiff.contMDiffOn Subset.rfl
  preservesAt_map r hr x hx := by
    rw [image_comp, ← preimage_image] at hx
    exact preservesAt_comp he (B.preservesAt_map r hr _ hx)
  map_mem_boundary_iff r hr x hx := by
    rw [image_comp, ← preimage_image] at hx ⊢
    exact (B.map_mem_boundary_iff r hr _ hx).trans (or_congr (apply_mem_boundary_iff e x) .rfl)
  curve_map r hr x hx := by
    rw [image_comp, ← preimage_image] at hx
    exact B.curve_map r hr _ hx
  bijOn_map r hr := by
    rw [image_comp, ← preimage_image]
    exact (B.bijOn_map r hr).comp (e.toEquiv.bijOn fun x => Iff.rfl)

end Smoothing

/-- Motions, in another parametrisation. -/
theorem IsMotion.comp {J' : ℝ → EndoField E X} {t : ℝ} {w : ℝ → v.carrier → X}
    (h : IsMotion J' t v w) (hve : v.toFun ∘ e = u.toFun) :
    IsMotion J' t u fun s => w s ∘ e :=
  ⟨h.1.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)),
    (congrArg (· ∘ e) h.2.1).trans hve,
    h.2.2.mono fun _ ⟨v', hv', e', he'⟩ => ⟨v', hv', e.trans e', congrArg (· ∘ e) he'⟩⟩

/-- The differential of a curve in another parametrisation. -/
private theorem curveDeriv_eq (hve : v.toFun ∘ e = u.toFun) (p : u.carrier)
    (a : EuclideanSpace ℝ (Fin 2)) : curveDeriv (E := E) u.toFun p a =
      curveDeriv (E := E) v.toFun (e p) (surfaceDeriv e p a) := by
  rw [← hve, curveDeriv_comp]
  rfl

/-- The first kind of nodes, in another parametrisation. -/
theorem IsHyperbolic.comp {t : ℝ} {w : ℝ → v.carrier → X} (h : IsHyperbolic E t v w)
    (he : IsBiholomorphism e) (hve : v.toFun ∘ e = u.toFun) :
    IsHyperbolic E t u fun s => w s ∘ e := by
  have hs : Surjective e := e.surjective
  obtain ⟨h1, p, hp, q, hq, hpq, h2, h3⟩ := h
  obtain ⟨p, rfl⟩ := hs p
  obtain ⟨q, rfl⟩ := hs q
  rw [apply_mem_boundary_iff] at hp hq
  refine ⟨fun x hx => hve ▸ h1 _ ((apply_mem_interior_iff e x).2 hx), p, hp, q, hq,
    fun h => hpq (congrArg e h), fun x y => ?_, ?_⟩
  · rw [← hve]
    refine (h2 (e x) (e y)).trans (or_congr e.injective.eq_iff ?_)
    simp only [Sym2.eq_iff, apply_eq_iff, e.symm_apply_apply]
  · have h4 (x : u.carrier) (hx : x ∈ (𝓡∂ 2).boundary u.carrier) : ∃ c : ℝˣ,
        curveDeriv (E := E) u.toFun x (EuclideanSpace.single 1 1) =
          c • curveDeriv (E := E) v.toFun (e x) (EuclideanSpace.single 1 1) := by
      obtain ⟨c, hc, h5⟩ := exists_surfaceDeriv_single_one he hx
      refine ⟨Units.mk0 c hc.ne', (curveDeriv_eq hve x _).trans ?_⟩
      have h6 : EuclideanSpace.single 1 c = c • (EuclideanSpace.single 1 1 :
          EuclideanSpace ℝ (Fin 2)) := by
        ext k
        fin_cases k <;> simp
      rw [h5, Units.smul_mk0, h6, map_smul]
    obtain ⟨c, hc⟩ := h4 p hp
    obtain ⟨d, hd⟩ := h4 q hq
    have h5 := h3.units_smul ![c, d, 1]
    refine (congrArg (fun f : Fin 3 → E => LinearIndependent ℝ f) (funext fun k => ?_)).mp h5
    fin_cases k
    exacts [hc.symm, hd.symm, one_smul _ _]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The second kind of nodes, in another parametrisation. -/
theorem IsElliptic.comp {t : ℝ} {w : ℝ → v.carrier → X} (h : IsElliptic E t v w)
    (hve : v.toFun ∘ e = u.toFun) : IsElliptic E t u fun s => w s ∘ e := by
  have hs : Surjective e := e.surjective
  obtain ⟨h1, p, hp, h2, h3⟩ := h
  obtain ⟨p, rfl⟩ := hs p
  rw [apply_mem_interior_iff] at hp
  refine ⟨hve ▸ h1.comp e.injective, p, hp, fun q hq => ?_, fun m hm => ?_⟩
  · rw [← hve]
    exact (h2 (e q) ((apply_mem_interior_iff e q).2 hq)).trans e.injective.eq_iff
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m
  have h4 := (linearIndependent_threefold_iff (L := L.toLinearMap)).1
    (h3 m (hm.trans (congrFun hve p).symm))
  refine (linearIndependent_threefold_iff (L := L.toLinearMap)).2 fun s t r η h5 => ?_
  have h6 (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (z : EuclideanSpace ℝ (Fin 2)) :
      D z = z 0 • D (EuclideanSpace.single 0 1) + z 1 • D (EuclideanSpace.single 1 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext k
    fin_cases k <;> simp
  have h7 := (h6 (curveDeriv u.toFun p) !₂[s, t]).symm.trans ((curveDeriv_eq hve p _).trans
    (h6 (curveDeriv v.toFun (e p)) (surfaceDeriv e p !₂[s, t])))
  obtain ⟨h8, h9, h10, h11⟩ := h4 _ _ r η
    ((congrArg (fun a : E => a + L η + r • _) h7.symm).trans h5)
  have h12 : surfaceDeriv e p !₂[s, t] = 0 := by
    ext k
    fin_cases k
    exacts [h8, h9]
  have h13 := DFunLike.congr_fun (surfaceDeriv_symm_comp e p) !₂[s, t]
  rw [ContinuousLinearMap.comp_apply, h12, map_zero] at h13
  exact ⟨congrFun (congrArg WithLp.ofLp h13.symm) 0, congrFun (congrArg WithLp.ofLp h13.symm) 1,
    h10, h11⟩

variable {J' : ℝ → EndoField E X} {t : ℝ}

/-- **Isomorphic curves** pass a node at the same times. -/
theorem PassesNode.of_isIsomorphic (h : PassesNode J' t u) (huv : u.IsIsomorphic v) :
    PassesNode J' t v := by
  obtain ⟨e, he, hve⟩ := huv
  obtain ⟨w, hw, h⟩ := h
  have h1 : u.toFun ∘ e.symm = v.toFun := by
    rw [← hve]
    exact funext fun x => congrArg v.toFun (e.apply_symm_apply x)
  refine ⟨fun s => w s ∘ e.symm, hw.comp h1, h.imp (fun h => ⟨h.1.comp he.symm h1, fun B hB => ?_⟩)
    fun h => ⟨h.1.comp h1, fun B hB => ?_⟩⟩
  · exact h.2 (B.comp he hve) hB
  · exact h.2 (B.comp he hve) hB

end BareCurves
