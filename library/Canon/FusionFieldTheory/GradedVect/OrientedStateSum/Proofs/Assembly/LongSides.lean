/-
The shifted motion from a level of the tower to the middle of a seam as a single band.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.SurfaceVectors
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StandardLevels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelBand
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelFamily
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SeamChain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.UpperChain
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandComposite
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandTransport
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PlanarBands

/-!
# The long sides of the top level

A surface in space shifted to a level of the tower, moved to the surface at the middle of a seam
and shifted there is a row of four bands: the retimed band of the level, the band of the moving
embedding of the level, the stabilised motion and the edge at the seam.  So its morphism is that of
every band between the two ends with the same points.  So the long side of the chain below the
level, followed by the shifted motion, is the lower cell of the bordism, and that of the reversed
chain is the shifted motion followed by the upper cell, up to isomorphisms at the units.

## Main results

* `FusionFieldTheory.pathHom_eq_shiftedPathHom`: **the shifted motion as one band.**
* `FusionFieldTheory.exists_shiftedPath_comp_lowerCell`: **the long side of the chain.**
* `FusionFieldTheory.exists_shiftedPath_comp_upperCell`: **the long side of the reversed chain.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory

open Stabilise Handles.Tower BordismB

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr' : Q' → X'} {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- Edges of closed cells with a common vertex have the same last interval there. -/
theorem lastInterval_eq_of_intervalVertex
    {σ σ' : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    {γ γ' : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E')).obj (op (zeroIndex 1))}
    (hγ : γ ≫ closedCells.toCell 2 (n := 1) (oriented E') (zeroIndex 1) =
      SSet.yonedaEquiv.symm σ)
    (hγ' : γ' ≫ closedCells.toCell 2 (n := 1) (oriented E') (zeroIndex 1) =
      SSet.yonedaEquiv.symm σ')
    {a : (closedCells 2 (n := 1) (oriented E')).Obj} {i j : Fin 2}
    (hi : intervalVertex i ≫ γ = SSet.const a) (hj : intervalVertex j ≫ γ' = SSet.const a)
    {x y : ℝ} (hx : ((i : ℕ) : ℝ) = x) (hy : ((j : ℕ) : ℝ) = y) :
    (σ.1.1 2).a 0 (timePoint fun _ => x) = (σ'.1.1 2).a 0 (timePoint fun _ => y) ∧
      (σ.1.1 2).b (Fin.last _) (timePoint fun _ => x) =
        (σ'.1.1 2).b (Fin.last _) (timePoint fun _ => y) := by
  subst hx hy
  have key : intervalVertex i ≫ SSet.yonedaEquiv.symm σ =
      intervalVertex j ≫ SSet.yonedaEquiv.symm σ' := by
    rw [← hγ, ← hγ', ← Category.assoc, ← Category.assoc, hi, hj]
  have hm : ∀ k : Fin 2, (intervalVertex k : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k) := fun k => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  rw [hm, hm, SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left,
    SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero] at key
  have hs : StableStrTuple.spatial (fun _ : Fin 1 => i) σ =
      StableStrTuple.spatial (fun _ : Fin 1 => j) σ' := eq_of_const_eq key
  constructor
  · have := congrArg (fun p => (p.1.1 2).a 0 (timePoint (0 : Fin 0 → ℝ))) hs
    simpa only [StableStrTuple.spatial, IntSimplex.spatial, map_const_timePoint] using this
  · have := congrArg (fun p => (p.1.1 2).b (Fin.last _) (timePoint (0 : Fin 0 → ℝ))) hs
    simpa only [StableStrTuple.spatial, IntSimplex.spatial, map_const_timePoint] using this

variable {L S : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) L]
  [IsManifold (𝓡 2) ∞ L] [CompactSpace L]
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S]
  {oL : Manifold.Orientation (𝓡 2) L} {o : Manifold.Orientation (𝓡 2) S}
  {T : EuclideanSpace ℝ (Fin 3) → ℝ} {c ρ δ : ℝ}
  {Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {Ψ : S → EuclideanSpace ℝ (Fin 3)}
  {rS : ℕ} {eS : S → (Fin rS → ℝ) × (Fin 2 → ℝ)}
  {pS : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {qS : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  {hqS : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) qS}
  {x₀ : (closedCells 2 (n := 1) (oriented E')).Obj}
  {r : ℕ} {e : L → (Fin r → ℝ) × (Fin 2 → ℝ)}
  {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {g : L → X'} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g y)}
  {m : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  {τ : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}

/-- A function that a flow raises at unit speed near a level is regular there. -/
theorem fderiv_ne_zero_of_flow (hT : ContDiff ℝ ∞ T)
    (hΘ : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => Θ z.1 z.2)
    (hΘ0 : ∀ z, Θ 0 z = z)
    (hΘT : ∀ s z, abs (T z - c) < δ → abs (T z + s - c) < δ → T (Θ s z) = T z + s)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : abs (T z - c) < δ) : fderiv ℝ T z ≠ 0 := by
  intro h0
  have h1 : DifferentiableAt ℝ (fun s => Θ s z) 0 :=
    (hΘ.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const z)) 0
  have h2 : HasDerivAt (fun s => T (Θ s z)) 0 0 := by
    have hT' : HasFDerivAt T (fderiv ℝ T z) (Θ 0 z) := by
      rw [hΘ0]
      exact (hT.differentiable (by simp) z).hasFDerivAt
    exact (hT'.comp_hasDerivAt (0 : ℝ) h1.hasDerivAt).congr_deriv (by simp [h0])
  have h3 : HasDerivAt (fun s => T (Θ s z)) 1 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).const_add (T z)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (((continuous_const.add continuous_id).sub continuous_const).abs)
      continuous_const).mem_nhds (show abs (T z + (0 : ℝ) - c) < δ by rwa [add_zero])] with s hs
    exact hΘT s z hz hs
  exact zero_ne_one (h2.unique h3)

/-- **The shifted motion as one band.** A band from the object of a level to the middle of a seam
whose points at the ends are the level moved by the flow and the surface at the seam has the
morphism of the shifted motion. -/
theorem pathHom_eq_shiftedPathHom
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    -- the level
    (hT : ContDiff ℝ ∞ T) (hρ : 0 < ρ) (hρδ : 4 * ρ ≤ δ)
    (hΘ : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => Θ z.1 z.2)
    (hΘ0 : ∀ z, Θ 0 z = z) (hadd : ∀ s t z, Θ (s + t) z = Θ s (Θ t z))
    (hΘT : ∀ s z, abs (T z - c) < δ → abs (T z + s - c) < δ → T (Θ s z) = T z + s)
    (hside : ∀ z, abs (T z - c) < δ → abs (z 0) < 2 ∧ abs (z 1) < 2)
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨd : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hΨr : range Ψ = {z | T z = c})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    (hpS : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) pS)
    (hpqS : (stabiliseLevel hΦ).app (op ⦋0⦌) pS = qS)
    {sS : hoCat.mk (surfaceObj qS hqS) ≅ hoCat.mk x₀}
    (hs : IsLevelShift φ' o T c ρ Ψ eS sS)
    -- the seam and the motion
    (h : IsPlanarSeam Φ φ φ' oL e p g A m τ)
    (hm : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) m)
    (γ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ L) (hγ : o.Preserves oL γ)
    {σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))}
    (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
    (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = pS)
    (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p)
    {R : ℕ} {H : (Fin 1 → ℝ) → S → (Fin R → ℝ) × (Fin 2 → ℝ)} {gH : (Fin 1 → ℝ) × S → X}
    {AH : ∀ q, ((Fin R → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (gH q)}
    (hG : (SSet.yonedaEquiv σ).1.2 0 = surfaceGraph H gH AH)
    (hH : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) ∞
      (fun q : (Fin 1 → ℝ) × S => H q.1 q.2))
    (hHi : ∀ t, Function.Injective (H t))
    (hbtw : ∀ t y i, ((SSet.yonedaEquiv σ).1.1 i).b 0 (timePoint t) < (H t y).2 i ∧
      (H t y).2 i < ((SSet.yonedaEquiv σ).1.1 i).a (Fin.last _) (timePoint t))
    (hH₀ : ∀ y, extendZeroProd R 2 (H (fun _ => 0) y) = extendZeroProd rS 2 (eS y))
    (hH₁ : ∀ y, extendZeroProd R 2 (H (fun _ => 1) y) = extendZeroProd r 2 (e (γ y)))
    (hgH : Continuous gH)
    (hAH : Continuous fun z : ((Fin 1 → ℝ) × S) × ((Fin R → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (gH z.1) (AH z.1 z.2))
    (hpos : ∀ t y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) y)),
      b.orientation = o.toFun y → ∃ w : PositiveFrame φ, ∀ l,
        (⟨gH (t, y), AH (t, y) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H t) y
          (b (Fin.cast finrank_euclideanSpace_fin.symm l)))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨w.proj, w.vec l⟩)
    -- the band between the ends
    {Rl : ℕ} {Il : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 1}
    {Jl : (Fin 1 → ℝ) → L × ℝ → (Fin Rl → ℝ) × (Fin 3 → ℝ)} {gl : (Fin 1 → ℝ) × (L × ℝ) → X'}
    {Al : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E' (gl q)}
    (hl : IsBand φ' oL Il Jl gl Al)
    {σl : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (sl : IsBandRestriction Il Jl gl Al id σl)
    {β : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E')).obj (op (zeroIndex 1))}
    (hβ : ∀ hu, β = familyLift 2 (n := 1) (oriented E') (zeroIndex 1)
      (SSet.yonedaEquiv.symm σl) hu)
    (kl : intervalVertex 0 ≫ β = SSet.const x₀)
    (kl' : intervalVertex 1 ≫ β = SSet.const (surfaceObj m hm))
    (hl₀ : ∀ y u, u ∈ Ioo (0 : ℝ) 1 → extendZeroProd Rl 3 (Jl (fun _ => 0) (γ y, u)) =
      extendZeroProd 1 3 (levelCoords T (Θ (ρ * (2 * u - 1)) (Ψ y))))
    (hl₁ : ∀ y u, u ∈ Ioo (0 : ℝ) 1 → ∃ z : ℝ, extendZeroProd Rl 3 (Jl (fun _ => 1) (y, u)) =
      extendZeroProd r 3 (withHeight r (e y, z))) :
    pathHom β kl kl' = shiftedPathHom hΦ hpS h.hasUnitFaces_planar hpqS rfl hqS
      (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σ hσ sS (asIso (shiftHom hΦ h hm))
      hσ₀ hσ₁ := by
  obtain ⟨P, hP, σ₁, σ₂, h₁, h₂, R₂, H₂, g₂, A₂, a₀, a₁, b₀, b₁, hinv, -, hI₁, hside₁, -, ⟨f, hf, hG₁⟩,
    hB₂, hG₂, -, hH₂₀, hH₂₁⟩ := hs
  obtain ⟨J₁, g₁, A₁, hB₁, hG₁', hJ₁⟩ := exists_isBand_retimeGraph hT hρ hρδ hΘ hΘ0 hadd hΘT
    (fun z hz => fderiv_ne_zero_of_flow hT hΘ hΘ0 hΘT hz)
    hΨ hΨi hΨd hΨr hor f hf σ₁.1.1 hI₁
    fun t z hz => hside₁ t z (hside z hz).1 (hside z hz).2
  obtain ⟨hI₃, g₃, A₃, hB₃, s₃⟩ :=
    exists_isBand_stabilised hΦ hframe hG hH hHi hbtw hgH hAH hpos
  obtain ⟨g₄, A₄, hB₄, s₄⟩ := h.exists_isBand
  obtain ⟨g₄', A₄', hB₄', hG₄⟩ := hB₄.exists_comp_diffeomorph γ hγ
  obtain ⟨gl', Al', hBl', hGl⟩ := hl.exists_comp_diffeomorph γ hγ
  have hγ₃ : ∀ hu, familyLift 2 (n := 1) (oriented E') (zeroIndex 1) (σ ≫ stabiliseLevel hΦ)
      (hasUnitFaceFamily_stabiliseLevel hΦ hσ) = familyLift 2 (n := 1) (oriented E') (zeroIndex 1)
        (SSet.yonedaEquiv.symm ((stabiliseLevel hΦ).app (op ⦋1⦌) (SSet.yonedaEquiv σ))) hu :=
    fun hu => eq_familyLift_of_eq (SSet.yonedaEquiv.symm_apply_eq.2
      (SSet.yonedaEquiv_comp σ (stabiliseLevel hΦ)).symm).symm (fun _ => rfl) hu
  have c₀ := intervalVertex_comp_stabilisedLift hΦ hpS hpqS hqS σ hσ 0 hσ₀
  have c₁ := intervalVertex_comp_stabilisedLift hΦ h.hasUnitFaces_planar rfl
    (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σ hσ 1 hσ₁
  have d₀ := intervalVertex_comp_familyLift_symm
    (hasUnitFaceFamily_of_between h.2.2.2.2.2.2.2) 0 (h.ends hΦ).1
    (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar)
  have d₁ := intervalVertex_comp_familyLift_symm
    (hasUnitFaceFamily_of_between h.2.2.2.2.2.2.2) 1 (h.ends hΦ).2 hm
  have tl : β ≫ closedCells.toCell 2 (n := 1) (oriented E') (zeroIndex 1) =
      SSet.yonedaEquiv.symm σl := by
    have hb := hasUnitFaceFamily_of_between (hl.isBetween_of_isBandRestriction sl)
    rw [hβ hb, familyLift_comp_toCell]
  have t₁ := familyLift_comp_toCell 2 (n := 1) (oriented E') (zeroIndex 1) _
    (hasUnitFaceFamily_of_between h₁)
  have t₂ := familyLift_comp_toCell 2 (n := 1) (oriented E') (zeroIndex 1) _
    (hasUnitFaceFamily_of_between h₂)
  have t₄ := familyLift_comp_toCell 2 (n := 1) (oriented E') (zeroIndex 1) _
    (hasUnitFaceFamily_of_between h.2.2.2.2.2.2.2)
  have t₃ := (familyLift_comp_toCell 2 (n := 1) (oriented E') (zeroIndex 1) _
    (hasUnitFaceFamily_stabiliseLevel hΦ hσ)).trans (SSet.yonedaEquiv.symm_apply_eq.2
      (SSet.yonedaEquiv_comp σ (stabiliseLevel hΦ)).symm).symm
  obtain ⟨h12a, h12b⟩ := lastInterval_eq_of_intervalVertex t₁ t₂ a₁ b₀ Nat.cast_one Nat.cast_zero
  obtain ⟨h23a, h23b⟩ := lastInterval_eq_of_intervalVertex t₂ t₃ b₁ c₀ Nat.cast_one Nat.cast_zero
  obtain ⟨h34a, h34b⟩ := lastInterval_eq_of_intervalVertex t₃ t₄ c₁ d₀ Nat.cast_one Nat.cast_zero
  obtain ⟨h4la, h4lb⟩ := lastInterval_eq_of_intervalVertex t₄ tl d₁ kl' Nat.cast_one Nat.cast_one
  refine Eq.symm ?_
  show sS.inv ≫ pathHom _ c₀ c₁ ≫ pathHom _ d₀ d₁ = _
  rw [hinv, Category.assoc]
  refine pathHom_comp_four_band hφ' hB₁ hB₂ hB₃ hB₄' hBl'
    (isBandRestriction_id rfl (hG₁.trans hG₁'.symm)) (isBandRestriction_id rfl hG₂) s₃
    ⟨s₄.choose, s₄.choose_spec.1, s₄.choose_spec.2.trans hG₄.symm⟩
    ⟨sl.choose, sl.choose_spec.1, sl.choose_spec.2.trans hGl.symm⟩
    (fun _ => rfl) (fun _ => rfl) hγ₃ (fun _ => rfl) hβ a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ kl kl'
    (fun q hq => ?_) (fun q hq => ?_) (fun q _ => ?_) (fun q _ => ?_) (fun q hq => ?_)
  · have hc : T (Ψ q.1) = c := hΨr.le (mem_range_self q.1)
    have hlt : abs (ρ * (2 * q.2 - 1)) < δ := by
      rw [abs_mul, abs_of_pos hρ]
      have : abs (2 * q.2 - 1) < 1 := abs_lt.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩
      nlinarith
    rw [hJ₁ _ q (Ioo_subset_Icc_self hq), hl₀ q.1 q.2 hq, Real.smoothTransition.zero, sub_zero,
      one_mul]
    refine congrArg (extendZeroProd 1 3) ?_
    have hTΘ := hΘT (ρ * (2 * q.2 - 1)) (Ψ q.1)
      (by rw [hc, sub_self, abs_zero]; linarith) (by rw [hc]; simpa using hlt)
    refine Prod.ext ((withHeight_fst _ _).trans rfl) ((withHeight_snd _ _).trans ?_)
    simp only [levelCoords, heightPoint, planeCoords]
    rw [hTΘ, hc]
    funext i
    fin_cases i <;> simp; ring
  · obtain ⟨hIa, hIb⟩ := hI₁ fun _ => 1
    rw [hJ₁ _ q (Ioo_subset_Icc_self hq), Real.smoothTransition.one, sub_self, zero_mul, hΘ0,
      ← hIa, ← hIb]
    exact (extendZeroProd_lineBand_congr (H := fun _ x => planeCoords (Ψ x)) (hH₂₀ q.1).symm
      h12a h12b :)
  · exact extendZeroProd_lineBand_congr ((hH₂₁ q.1).trans (hH₀ q.1).symm) h23a h23b
  · exact (extendZeroProd_lineBand_congr (H' := fun _ x => e (γ x)) (hH₁ q.1) h34a h34b :)
  · obtain ⟨z, hz⟩ := hl₁ (γ q.1) q.2 hq
    have hI : σl.1.1 = comapIntervals Il id contDiff_id := sl.choose_spec.1
    have e3 : z = (1 - q.2) * (σl.1.1 2).a 0 (timePoint fun _ => 1) +
        q.2 * (σl.1.1 2).b (Fin.last _) (timePoint fun _ => 1) := by
      have h2 : (Jl (fun _ => 1) (γ q.1, q.2)).2 = (withHeight r (e (γ q.1), z)).2 :=
        (congrArg Prod.snd hz :)
      rw [hI]
      refine (?_ : z = (Jl (fun _ => 1) (γ q.1, q.2)).2 2).trans ((hl.height _ _ _).trans ?_)
      · rw [h2, withHeight_snd]
        rfl
      · simp [comapIntervals, timePoint]
    rw [e3] at hz
    exact ((extendZeroProd_lineBand_congr (p := (γ q.1, q.2)) (H := fun _ => e) (H' := fun _ => e)
      rfl h4la h4lb).trans hz.symm :)

section LongSides

variable {L : ClosedOrientedManifold 2} {W : BordismB (ClosedOrientedManifold.empty 2) L}
  {T : EuclideanSpace ℝ (Fin 3) → ℝ}
  {r : ℕ} {e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ)}
  {p : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {g : L.carrier → X'} {A : ∀ y, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g y)}
  {m : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  {τ : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}

/-- **The long side of the chain.** For a small radius, the long side of a chain of the height
below its top level, followed by the shifted motion of a surface at that level to the middle of a
seam, is the lower cell of a bordism that lies in space onto the points below the level, up to an
isomorphism at the unit. -/
theorem exists_shiftedPath_comp_lowerCell
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (h : IsPlanarSeam Φ φ φ' L.orientation e p g A m τ)
    (hm : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) m)
    {a : hoCat.mk (unitObject (oriented E') (seamUnit E' 0)) ⟶ hoCat.mk (surfaceObj m hm)}
    (ha : IsLowerCell (x := surfaceObj m hm) φ' e g A (BordismB.Hom.mk W) a)
    (hT : ContDiff ℝ ∞ T) {η : ℝ} (hη : 0 < η) (hK : IsCompact {z | T z ≤ η})
    (hside : ∀ z, T z ≤ η → abs (z 0) < 2 ∧ abs (z 1) < 2)
    (hreg : ∀ z, T z = 0 → fderiv ℝ T z ≠ 0)
    {Φ₁ : W.carrier → EuclideanSpace ℝ (Fin 3)} (hΦ₁ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ₁)
    (hΦi : Function.Injective Φ₁) (hΦd : ∀ w, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ₁ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ₁ w)
    (hrange : range Φ₁ = {z | T z ≤ 0}) (hend : ∀ y, T (Φ₁ (W.outEnd y)) = 0)
    (ef : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E'))
    (hef : ∀ z, ∃ y : PositiveFrame φ', ∀ i,
      (⟨(ef z).proj, (ef z).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        ⟨y.proj, y.vec i⟩) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {n : ℕ} {ts : Fin (n + 1) → ℝ} {ε : ℝ} {hts : Monotone ts} (hε : 0 < ε),
      ε ≤ ρ → ts (Fin.last n) = 0 → ts 0 + ε < -ε → (∀ z, T z ≤ η → ts 0 + ε < T z) →
      ∀ {t : (((oriented E').obj (1 : ℕ)).obj
          (op (loopIndex 2 ((consFunctor 0).obj (⦋n⦌, zeroIndex 0))))) _⦋0⦌}
        (e₁ : C({z // ts 0 - ε < T z ∧ T z < ts (Fin.last n) + ε}, OrthonormalFrameB 3 E')),
      t.1.1 = chainIntervals ts hts hε → t.1.2 0 = heightGraph T e₁ →
      (∀ z hz, e₁ ⟨z, hz⟩ = ef z) →
      ∀ (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
          ((consFunctor 0).obj (⦋n⦌, zeroIndex 0)) t)
        {x₀ y₀ : (closedCells 2 (n := 1) (oriented E')).Obj} {a₀ : hoCat.mk x₀ ⟶ hoCat.mk y₀},
      (∃ hs hd, a₀ = loopedHom
        (chainFace (SimplexCategory.mkOfLe 0 (Fin.last n) (Fin.zero_le _)) t)
        (ht.map_loopIndexMap _) hs hd) →
      ∀ {S : ClosedOrientedManifold 2} {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)}
        (_ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (_ : Function.Injective Ψ)
        (_ : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (_ : range Ψ = {z | T z = 0})
        (_ : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
            (TangentSpace (𝓡 2) x)),
          b.orientation = S.orientation.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
            mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
            mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
            ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
        {rS : ℕ} {eS : S.carrier → (Fin rS → ℝ) × (Fin 2 → ℝ)}
        {pS : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
        {qS : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
        {hqS : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) qS}
        (hpS : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) pS)
        (hpqS : (stabiliseLevel hΦ).app (op ⦋0⦌) pS = qS)
        (γ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ L.carrier) (_ : S.orientation.Preserves L.orientation γ)
        (_ : ∀ y, Φ₁ (W.outEnd (γ y)) = Ψ y)
        {sS : hoCat.mk (surfaceObj qS hqS) ≅ hoCat.mk y₀},
      IsLevelShift φ' S.orientation T (ts (Fin.last n)) ε Ψ eS sS →
      ∀ {σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))}
        (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
        (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = pS)
        (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p)
        {R : ℕ} {H : (Fin 1 → ℝ) → S.carrier → (Fin R → ℝ) × (Fin 2 → ℝ)}
        {gH : (Fin 1 → ℝ) × S.carrier → X}
        {AH : ∀ q, ((Fin R → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (gH q)},
      (SSet.yonedaEquiv σ).1.2 0 = surfaceGraph H gH AH →
      ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) ∞
        (fun q : (Fin 1 → ℝ) × S.carrier => H q.1 q.2) →
      (∀ t, Function.Injective (H t)) →
      (∀ t y i, ((SSet.yonedaEquiv σ).1.1 i).b 0 (timePoint t) < (H t y).2 i ∧
        (H t y).2 i < ((SSet.yonedaEquiv σ).1.1 i).a (Fin.last _) (timePoint t)) →
      (∀ y, extendZeroProd R 2 (H (fun _ => 0) y) = extendZeroProd rS 2 (eS y)) →
      (∀ y, extendZeroProd R 2 (H (fun _ => 1) y) = extendZeroProd r 2 (e (γ y))) →
      Continuous gH →
      Continuous (fun z : ((Fin 1 → ℝ) × S.carrier) × ((Fin R → ℝ) × (Fin 2 → ℝ)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (gH z.1) (AH z.1 z.2)) →
      (∀ t y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) y)),
        b.orientation = S.orientation.toFun y → ∃ w : PositiveFrame φ, ∀ l,
          (⟨gH (t, y), AH (t, y) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H t) y
            (b (Fin.cast finrank_euclideanSpace_fin.symm l)))⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨w.proj, w.vec l⟩) →
      ∃ α : hoCat.mk x₀ ⟶ hoCat.mk (unitObject (oriented E') (seamUnit E' 0)), IsIso α ∧
        a₀ ≫ shiftedPathHom hΦ hpS h.hasUnitFaces_planar hpqS rfl hqS
          (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σ hσ sS
          (asIso (shiftHom hΦ h hm)) hσ₀ hσ₁ = α ≫ a := by
  obtain ⟨ρ, hρ, H₀⟩ := exists_chainHom_comp_lowerCell hφ' ha hT hη hK hside hreg hΦ₁ hΦi hΦd hΦo
    hrange hend ef hef
  refine ⟨ρ, hρ, fun {n ts ε hts} hε hερ hlast hs0 hbelow {t} e₁
    htI htG he₁ ht {x₀ y₀ a₀} ha₀
    {S Ψ} hΨ hΨi hΨd hΨr hor {rS eS pS qS hqS} hpS hpqS γ hγ hΦγ {sS} hsS {σ}
    hσ hσ₀ hσ₁ {R H gH AH} hG hH hHi hbtw hH₀ hH₁ hgH
    hAH hpos => ?_⟩
  obtain ⟨α, β, kl, kl', R', -, σl, c, Θ, hα, heq, -, hβ, -, -, -, hΘ0, -, -,
    ⟨δ, hcδ, hδη, hΘ, hadd, hΘT, -⟩, h4, J, gJ, AJ, hJ, hJG, hJv⟩ :=
    H₀ hε hερ hlast hs0 hbelow e₁ htI htG he₁ ht ha₀
  rw [hlast] at hsS
  refine ⟨α, hα, Eq.trans (congrArg (a₀ ≫ ·) (Eq.symm ?_)) heq⟩
  refine pathHom_eq_shiftedPathHom hφ' hΦ hframe (δ := δ) hT hε
    (h4.trans hcδ.le) hΘ hΘ0 hadd (fun s z h₁ h₂ => ?_) (fun z hz => ?_)
    hΨ hΨi hΨd hΨr hor hpS hpqS hsS h hm γ hγ hσ hσ₀ hσ₁ hG hH hHi hbtw hH₀ hH₁ hgH hAH hpos hJ
    (isBandRestriction_id rfl hJG) hβ kl kl' (fun y v hv => ?_)
    (fun y v hv => ⟨_, (hJv y v (Ioo_subset_Icc_self hv)).2⟩)
  · simp only [sub_zero] at h₁ h₂
    exact hΘT s z h₁ h₂
  · rw [sub_zero] at hz
    exact hside z ((le_abs_self _).trans (hz.trans hδη).le)
  · rw [(hJv (γ y) v (Ioo_subset_Icc_self hv)).1, hΦγ]

/-- **The long side of the reversed chain.** For a small radius, the shifted motion of a surface at
the first level of a chain of minus the height to the middle of a seam, followed by the upper cell
of the reversed bordism, is the long side of the chain, up to an isomorphism at the unit. -/
theorem exists_shiftedPath_comp_upperCell
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hΦ : IsStabilisingIso Φ) (hframe : ∀ y, IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (h : IsPlanarSeam Φ φ φ' L.orientation e p g A m τ)
    (hm : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) m)
    {b : hoCat.mk (surfaceObj m hm) ⟶ hoCat.mk (unitObject (oriented E') (seamUnit E' 2))}
    (hb : IsUpperCell (x := surfaceObj m hm) φ' e g A (BordismB.Hom.mk W.reverse) b)
    (hT : ContDiff ℝ ∞ T) (heven : ∀ q, T (reflectZ q) = T q)
    {η : ℝ} (hη : 0 < η) (hK : IsCompact {z | T z ≤ η})
    (hside : ∀ z, T z ≤ η → abs (z 0) < 2 ∧ abs (z 1) < 2)
    (hreg : ∀ z, T z = 0 → fderiv ℝ T z ≠ 0)
    {Φ₁ : W.carrier → EuclideanSpace ℝ (Fin 3)} (hΦ₁ : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ Φ₁)
    (hΦi : Function.Injective Φ₁) (hΦd : ∀ w, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) Φ₁ w))
    (hΦo : ∀ w, W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) Φ₁ w)
    (hrange : range Φ₁ = {z | T z ≤ 0}) (hend : ∀ y, T (Φ₁ (W.outEnd y)) = 0)
    (ef : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E'))
    (hef : ∀ z, ∃ y : PositiveFrame φ', ∀ i,
      (⟨(ef z).proj, (ef z).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        ⟨y.proj, y.vec i⟩) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {n : ℕ} {ts : Fin (n + 1) → ℝ} {ε : ℝ} {hts : Monotone ts} (hε : 0 < ε),
      ε ≤ ρ → ts 0 = 0 → ε < ts (Fin.last n) - ε →
      (∀ z, T z ≤ η → ε - ts (Fin.last n) < T z) →
      ∀ {t : (((oriented E').obj (1 : ℕ)).obj
          (op (loopIndex 2 ((consFunctor 0).obj (⦋n⦌, zeroIndex 0))))) _⦋0⦌}
        (e₁ : C({z // ts 0 - ε < -T z ∧ -T z < ts (Fin.last n) + ε}, OrthonormalFrameB 3 E')),
      t.1.1 = chainIntervals ts hts hε → t.1.2 0 = heightGraph (fun z => -T z) e₁ →
      (∀ z hz, e₁ ⟨z, hz⟩ = ef z) →
      ∀ (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
          ((consFunctor 0).obj (⦋n⦌, zeroIndex 0)) t)
        {x₀ y₀ : (closedCells 2 (n := 1) (oriented E')).Obj} {a₀ : hoCat.mk x₀ ⟶ hoCat.mk y₀},
      (∃ hs hd, a₀ = loopedHom
        (chainFace (SimplexCategory.mkOfLe 0 (Fin.last n) (Fin.zero_le _)) t)
        (ht.map_loopIndexMap _) hs hd) →
      ∀ {S : ClosedOrientedManifold 2} {Ψ : S.carrier → EuclideanSpace ℝ (Fin 3)}
        (_ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (_ : Function.Injective Ψ)
        (_ : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (_ : range Ψ = {z | T z = 0})
        (_ : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
            (TangentSpace (𝓡 2) x)),
          b.orientation = S.orientation.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
            mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
            mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
            ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
        {rS : ℕ} {eS : S.carrier → (Fin rS → ℝ) × (Fin 2 → ℝ)}
        {pS : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
        {qS : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
        {hqS : closedCells.HasUnitFaces 2 (n := 1) (oriented E') (zeroIndex 1) qS}
        (hpS : closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) pS)
        (hpqS : (stabiliseLevel hΦ).app (op ⦋0⦌) pS = qS)
        (γ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ L.carrier) (_ : S.orientation.Preserves L.orientation γ)
        (_ : ∀ y, Φ₁ (W.outEnd (γ y)) = Ψ y)
        {sS : hoCat.mk (surfaceObj qS hqS) ≅ hoCat.mk x₀},
      IsLevelShift φ' S.orientation (fun z => -T z) (ts 0) ε (reflectZ ∘ Ψ) eS sS →
      ∀ {σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))}
        (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
        (hσ₀ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = pS)
        (hσ₁ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p)
        {R : ℕ} {H : (Fin 1 → ℝ) → S.carrier → (Fin R → ℝ) × (Fin 2 → ℝ)}
        {gH : (Fin 1 → ℝ) × S.carrier → X}
        {AH : ∀ q, ((Fin R → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (gH q)},
      (SSet.yonedaEquiv σ).1.2 0 = surfaceGraph H gH AH →
      ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) ∞
        (fun q : (Fin 1 → ℝ) × S.carrier => H q.1 q.2) →
      (∀ t, Function.Injective (H t)) →
      (∀ t y i, ((SSet.yonedaEquiv σ).1.1 i).b 0 (timePoint t) < (H t y).2 i ∧
        (H t y).2 i < ((SSet.yonedaEquiv σ).1.1 i).a (Fin.last _) (timePoint t)) →
      (∀ y, extendZeroProd R 2 (H (fun _ => 0) y) = extendZeroProd rS 2 (eS y)) →
      (∀ y, extendZeroProd R 2 (H (fun _ => 1) y) = extendZeroProd r 2 (e (γ y))) →
      Continuous gH →
      Continuous (fun z : ((Fin 1 → ℝ) × S.carrier) × ((Fin R → ℝ) × (Fin 2 → ℝ)) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (gH z.1) (AH z.1 z.2)) →
      (∀ t y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) y)),
        b.orientation = S.orientation.toFun y → ∃ w : PositiveFrame φ, ∀ l,
          (⟨gH (t, y), AH (t, y) (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H t) y
            (b (Fin.cast finrank_euclideanSpace_fin.symm l)))⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨w.proj, w.vec l⟩) →
      ∃ α : hoCat.mk y₀ ⟶ hoCat.mk (unitObject (oriented E') (seamUnit E' 2)), IsIso α ∧
        shiftedPathHom hΦ hpS h.hasUnitFaces_planar hpqS rfl hqS
          (hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar) σ hσ sS
          (asIso (shiftHom hΦ h hm)) hσ₀ hσ₁ ≫ b = a₀ ≫ α := by
  have hflip : ∀ q : EuclideanSpace ℝ (Fin 3), reflectZ q = !₂[q 0, q 1, -q 2] := fun q => by
    ext i
    fin_cases i <;> simp [Surface.coordFlip_apply]
  obtain ⟨Φ', hΦ', hΦ'i, hΦ'd, hΦ'o, hrange', hend', hΦ'v⟩ := exists_reflectedImmersion
    (fun x y z => (congrArg T (show !₂[x, y, -z] = reflectZ !₂[x, y, z] by
      rw [hflip]; simp)).trans (heven _)) hΦ₁ hΦi hΦd hΦo hrange hend
  obtain ⟨ρ, hρ, H₀⟩ := exists_chainHom_comp_upperCell hφ' (V := W.reverse) hb hT hη hK hside hreg
    hΦ' hΦ'i hΦ'd hΦ'o hrange' hend' ef hef
  refine ⟨ρ, hρ, fun {n ts ε hts} hε hερ h0 hlen hbelow {t} e₁
    htI htG he₁ ht {x₀ y₀ a₀} ha₀
    {S Ψ} hΨ hΨi hΨd hΨr hor {rS eS pS qS hqS} hpS hpqS γ hγ hΦγ {sS} hsS {σ}
    hσ hσ₀ hσ₁ {R H gH AH} hG hH hHi hbtw hH₀ hH₁ hgH
    hAH hpos => ?_⟩
  obtain ⟨α, β, kl, kl', R', -, σl, c, Θ, hα, heq, -, hβ, -, -, -, hΘ0, -, -,
    ⟨δ, hcδ, hδη, hΘ, hadd, hΘT, -⟩, h4, J, gJ, AJ, hJ, hJG, hJv⟩ :=
    H₀ hε hερ h0 hlen hbelow e₁ htI htG he₁ ht ha₀
  obtain ⟨hΨ', hΨi', hΨd', hΨr', -, hor'⟩ := level_reflect hT heven hΨ hΨi hΨd hΨr hor
  rw [h0] at hsS
  rw [neg_zero] at hΨr'
  refine ⟨α, hα, Eq.trans (congrArg (· ≫ b) (Eq.symm ?_)) heq⟩
  refine pathHom_eq_shiftedPathHom hφ' hΦ hframe (Θ := fun s => Θ (-s)) (δ := δ) hT.neg hε
    (h4.trans hcδ.le) (hΘ.comp (contDiff_fst.neg.prodMk contDiff_snd))
    (fun z => by simp [hΘ0]) (fun s t z => by rw [neg_add, hadd]) (fun s z h₁ h₂ => ?_)
    (fun z hz => ?_) hΨ' hΨi' hΨd' hΨr' hor' hpS hpqS hsS h hm γ hγ hσ hσ₀ hσ₁ hG hH hHi hbtw hH₀
    hH₁ hgH hAH hpos hJ (isBandRestriction_id rfl hJG) hβ kl kl' (fun y v hv => ?_)
    (fun y v hv => ⟨_, (hJv y v (Ioo_subset_Icc_self hv)).2⟩)
  · simp only [sub_zero] at h₁ h₂
    have := hΘT (-s) z (by rw [← abs_neg]; exact h₁)
      (by rw [← abs_neg, neg_add, neg_neg]; exact h₂)
    show -T (Θ (-s) z) = -T z + s
    linarith
  · rw [sub_zero, abs_neg] at hz
    exact hside z ((le_abs_self _).trans (hz.trans hδη).le)
  · rw [(hJv (γ y) v (Ioo_subset_Icc_self hv)).1]
    refine congrArg (fun z => extendZeroProd 1 3 (levelCoords (fun z => -T z) (Θ _ z))) ?_
    exact (hΦ'v _).trans (((hflip _).symm).trans (congrArg reflectZ (hΦγ y)))

end LongSides

end FusionFieldTheory
