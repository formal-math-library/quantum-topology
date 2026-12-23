/-
The ends of a disoriented surface, with collars in the surface cut open.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.EndCollar
import Canon.Lemmas.Manifold.KleinBottle

/-!
# Collars of the ends

The ends of a smooth disoriented surface are finitely many intervals and circles.  In the surface
cut open they have collars.

## Main definitions

* `ClarkMorrisonWalker.SmoothCobordism.EndCollars`: the collars.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.exists_endCollars`: they exist.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing}

/-- Collars of the ends of `M` in the surface cut open.  The circles of the source are parametrised
as in `M`, those of the target backwards. -/
structure EndCollars (M : SmoothCobordism S T) where
  /-- The collars of the intervals. -/
  interval : EndInterval S T → EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → M.piece.Surface
  /-- The collars of the circles. -/
  circle : S.Circle ⊕ T.Circle → EuclideanHalfSpace 1 × OverHalfSpace 1 Circle → M.piece.Surface
  isLocalDiffeomorph_interval : ∀ i, IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ (interval i)
  isLocalDiffeomorph_circle : ∀ c, IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ (circle c)
  injective : Injective (Sum.elim (fun p : EndInterval S T × _ => interval p.1 p.2)
    fun p : (S.Circle ⊕ T.Circle) × _ => circle p.1 p.2)
  preserves_interval : ∀ i, (BordismB.halfLine.prod (Manifold.Orientation.icc 0 1)).Preserves
    (if i.isRight then -M.piece.orientation Cover.orientation else
      M.piece.orientation Cover.orientation) (interval i)
  preserves_circle : ∀ c, (BordismB.halfLine.prod
    (OverHalfSpace.orientation 1 Surface.circleOrientation)).Preserves
      (M.piece.orientation Cover.orientation) (circle c)
  proj_interval : ∀ i s,
    Cover.proj (M.piece.val (interval i (halfLineMk 0, s))) = M.interval i s
  proj_circle : ∀ c z, Cover.proj (M.piece.val (circle c
    (halfLineMk 0, OverHalfSpace.diffeomorph 1 Circle ∞ z))) =
      M.circle c (if c.isRight then z⁻¹ else z)
  interval_mem_edgeFace_iff : ∀ i p, interval i p ∈ M.piece.edgeFace ↔ p.2 = 0 ∨ p.2 = 1

variable {M : SmoothCobordism S T}

open OneManifold in
/-- **The ends have collars**, those of the circles in any neighbourhood of the circles. -/
theorem exists_endCollars {V : Set M.piece.Surface} (hV : IsOpen V)
    (hVc : ∀ x c z, Cover.proj (M.piece.val x) = M.circle c z → x ∈ V) :
    ∃ C : M.EndCollars, ∀ c p, C.circle c p ∈ V := by
  obtain ⟨P, e, f, j, he, hf, hef, hj, hji, hjd, hjr, hjb, hje, hjf⟩ := exists_endCurve (M := M)
  obtain ⟨c, hc, hci, hc0⟩ := NeatPiece.exists_boundaryCollar hj hji hjd hjr hjb
  have hc0' : (range fun z => c (halfLineMk 0, z)) = M.piece.boundaryFace := by
    rw [← hjr]
    exact congrArg range (funext hc0)
  have hprod : ∀ {Y : CompactOrientedCurve} {g : Y.carrier → P.carrier},
      IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ g →
        IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ (c ∘ Prod.map id g) := fun hg p =>
    IsLocalDiffeomorphAt.comp _ _ (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1)
      ∞).isLocalDiffeomorph.prodMap hg) p) (hc _)
  have hcirc : ∀ k z, Cover.proj (M.piece.val (j (f k (OverHalfSpace.diffeomorph 1 Circle ∞ z)))) =
      M.circle k z := fun k z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    have h := hjf k (θ / (2 * Real.pi))
    rwa [circlePoint, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h
  have hshort : ∀ k, ∃ c' : EuclideanHalfSpace 1 × OverHalfSpace 1 Circle → M.piece.Surface,
      IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c' ∧ Injective c' ∧
      (∀ z, c' (halfLineMk 0, z) = j (f k z)) ∧ (∀ p, c' p ∈ V) ∧
      ∀ p, ∃ t, c' p = c (t, f k p.2) := fun k => by
    obtain ⟨c', h1, h2, h3, h4, h5⟩ := exists_shortCollar (hprod (hf k).isLocalDiffeomorph)
      (hci.comp (injective_id.prodMap (hf k).injective)) hV fun z => by
        obtain ⟨w, rfl⟩ := (OverHalfSpace.diffeomorph 1 Circle ∞).surjective z
        exact hVc _ k w ((congrArg (fun x => Cover.proj (M.piece.val x)) (hc0 _)).trans (hcirc k w))
    exact ⟨c', h1, h2, fun z => (h3 z).trans (hc0 _), h4, h5⟩
  choose c' hc' hci' hc0'' hcV' hcc' using hshort
  let R : Manifold.Orientation (𝓡∂ 1) (OverHalfSpace 1 Circle) :=
    OverHalfSpace.orientation 1 Surface.circleOrientation
  let τ : Bool → OverHalfSpace 1 Circle → OverHalfSpace 1 Circle := fun b =>
    if b then CircleOverHalfSpace.reflection else id
  have hτ : ∀ b, IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (τ b) := fun b => by
    cases b
    exacts [(Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph,
      CircleOverHalfSpace.reflection.isLocalDiffeomorph]
  have hτi : ∀ b, Injective (τ b) := fun b => by
    cases b
    exacts [injective_id, CircleOverHalfSpace.reflection.injective]
  have hτo : ∀ b, R.Preserves (if b then -R else R) (τ b) := fun b => by
    cases b
    exacts [Manifold.Orientation.Preserves.id _, CircleOverHalfSpace.reverses_reflection]
  have hτz : ∀ b z, τ b (OverHalfSpace.diffeomorph 1 Circle ∞ z) =
      OverHalfSpace.diffeomorph 1 Circle ∞ (if b then z⁻¹ else z) := fun b z => by
    cases b
    exacts [rfl, CircleOverHalfSpace.reflection_ofCircle z]
  refine ⟨{
    interval := fun i => c ∘ Prod.map id (e i)
    circle := fun k => c' k ∘ Prod.map id (τ k.isRight)
    isLocalDiffeomorph_interval := fun i => hprod (he i).isLocalDiffeomorph
    isLocalDiffeomorph_circle := fun k p => IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap
        (hτ k.isRight)) p) (hc' k _)
    injective := ?_
    preserves_interval := ?_
    preserves_circle := ?_
    proj_interval := fun i s =>
      (congrArg (fun x => Cover.proj (M.piece.val x)) (hc0 _)).trans (hje i s)
    proj_circle := ?_
    interval_mem_edgeFace_iff := ?_ }, fun k p => hcV' k _⟩
  · refine Injective.sumElim ?_ ?_ ?_
    · rintro ⟨i, t, s⟩ ⟨i', t', s'⟩ h
      obtain ⟨rfl, h1⟩ := Prod.mk.inj (hci h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (inl_injective (hef (a₁ := inl (i, s)) (a₂ := inl (i', s')) h1))
      rfl
    · rintro ⟨k, p⟩ ⟨k', p'⟩ h
      obtain ⟨u, hu⟩ := hcc' k (p.1, τ k.isRight p.2)
      obtain ⟨u', hu'⟩ := hcc' k' (p'.1, τ k'.isRight p'.2)
      obtain ⟨-, h1⟩ := Prod.mk.inj (hci (hu.symm.trans (h.trans hu')))
      obtain ⟨rfl, -⟩ := Prod.mk.inj (inr_injective (hef (a₁ := inr (k, _)) (a₂ := inr (k', _)) h1))
      obtain ⟨h2, h3⟩ := Prod.mk.inj (hci' k h)
      exact congrArg (Prod.mk k) (Prod.ext h2 (hτi _ h3))
    · rintro ⟨i, t, s⟩ ⟨k, p⟩ h
      obtain ⟨u, hu⟩ := hcc' k (p.1, τ k.isRight p.2)
      obtain ⟨-, h1⟩ := Prod.mk.inj (hci (h.trans hu))
      exact inl_ne_inr (hef (a₁ := inl (i, s)) (a₂ := inr (k, _)) h1)
  · intro i
    have : PreconnectedSpace CompactOrientedCurve.interval.carrier :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds ht.1 ht.2
    refine preserves_of_directedAlong (Y := CompactOrientedCurve.interval) (γ := M.interval i)
      (p := projIcc 0 1 zero_le_one) (t := 1 / 2) (hprod (he i).isLocalDiffeomorph)
      (fun y => hc0'.subset ⟨_, rfl⟩) ?_ (Manifold.Orientation.preservesAt_projIcc ht.1 ht.2) ?_ ?_
    · exact ((contMDiffOn_projIcc _ (mem_of_mem_nhds hI)).contMDiffAt hI).mdifferentiableAt
        one_ne_zero
    · filter_upwards [hI] with s hs
      refine (congrArg (fun x => Cover.proj (M.piece.val x)) (hc0 _)).trans ((hje i _).trans ?_)
      rw [projIcc_of_mem _ hs]
    · have h := M.directedAlong_interval i _ ht
      rwa [curveVelocity, mfderivWithin_of_mem_nhds hI] at h
  · intro k
    have : PreconnectedSpace CompactOrientedCurve.circle.carrier :=
      ((Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace :
        PreconnectedSpace Circle)
    have : IsManifold (𝓡∂ 1) 1 (OverHalfSpace 1 Circle) := .of_le (n := ∞) (by simp)
    have hp : lineOrientation.PreservesAt R
        (fun s => OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp s)) 0 :=
      Manifold.Orientation.PreservesAt.comp (g := OverHalfSpace.diffeomorph 1 Circle ∞)
        (CircleOverHalfSpace.preserves_ofCircle _) (Surface.preserves_circleExp 0)
        ((OverHalfSpace.diffeomorph 1 Circle ∞).contMDiff.mdifferentiable (by simp) _)
        (contMDiff_circleExp.mdifferentiable (n := ∞) (by simp) _)
    have h : (BordismB.halfLine.prod R).Preserves (if k.isRight then
        -M.piece.orientation Cover.orientation else M.piece.orientation Cover.orientation)
          (c' k) := by
      refine preserves_of_directedAlong (Y := CompactOrientedCurve.circle)
        (γ := fun s => M.circle k (Circle.exp s)) (t := 0)
        (p := fun s => OverHalfSpace.diffeomorph 1 Circle ∞ (Circle.exp s)) (hc' k)
        (fun y => hjr.subset ⟨_, (hc0'' k y).symm⟩) ?_ ?_ ?_ (M.directedAlong_circle k 0)
      · exact ((OverHalfSpace.diffeomorph 1 Circle ∞).contMDiff.comp
          contMDiff_circleExp).mdifferentiable (by simp) _
      · exact hp
      · exact .of_forall fun s => (congrArg (fun x => Cover.proj (M.piece.val x)) (hc0'' k _)).trans
          (hcirc k _)
    cases hk : k.isRight
    · rw [hk] at h
      exact h
    · rw [hk, if_pos rfl] at h
      have h1 := (Manifold.Orientation.Preserves.id BordismB.halfLine).prodMap
        CircleOverHalfSpace.reverses_reflection mdifferentiable_id
        (CircleOverHalfSpace.reflection.isLocalDiffeomorph.mdifferentiable (by simp))
      rw [Manifold.Orientation.prod_neg] at h1
      exact fun p => Manifold.Orientation.PreservesAt.comp (g := c' k)
        (Manifold.Orientation.neg_preserves_iff.2 h _) (h1 p) ((hc' k).mdifferentiable (by simp) _)
        (((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph.prodMap
          CircleOverHalfSpace.reflection.isLocalDiffeomorph).mdifferentiable (by simp) p)
  · intro k z
    exact (congrArg (fun x => Cover.proj (M.piece.val x)) ((congrArg
      (fun z => c' k (halfLineMk 0, z)) (hτz k.isRight z)).trans (hc0'' k _))).trans (hcirc k _)
  · rintro i ⟨t, s⟩
    refine (NeatPiece.collar_mem_edgeFace_iff hc hci hc0' t (e i s)).trans ?_
    refine (((he i).isLocalDiffeomorph s).isBoundaryPoint_iff (by simp)).symm.trans ?_
    exact isBoundaryPoint_interval_iff.trans
      ⟨fun h => h.imp (fun h => Subtype.ext h) fun h => Subtype.ext h,
        fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

end ClarkMorrisonWalker.SmoothCobordism
