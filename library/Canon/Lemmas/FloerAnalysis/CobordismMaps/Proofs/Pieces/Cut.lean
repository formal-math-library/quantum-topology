/-
Cuts of pieces at regular values: existence, restriction and uniqueness.
-/
import Canon.Bordism.Morse
import Canon.Lemmas.Analysis.MorseReparam
import Canon.Lemmas.Bordism.LevelCut
import Canon.Lemmas.Bordism.OutEndOrientation
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Reparam
import Canon.Lemmas.Manifold.HalfSpaceImageUnique
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Cuts of pieces at regular values

A height cuts a piece at a regular value whose level and two sides are connected, once the class
of the arc is split by a path through a point of the level.  The parts are heights with the
critical points and indices of the sides.  Two cuts of diffeomorphic pieces at corresponding
values, with corresponding middle base points and half arcs, differ by diffeomorphisms of the
parts over one based diffeomorphism of the middles, up to increasing changes of the values.

## Main definitions

* `FloerAnalysis.Piece.IsSideVia`: a piece immersed onto a side, its function reparametrised;
* `FloerAnalysis.Piece.IsCutVia`: a cut with the two maps named.

## Main results

* `Piece.IsHeight.of_adaptedMorseFunction`: heights from adapted Morse functions;
* `Piece.IsHeight.exists_isCutVia`: the cut exists;
* `Piece.IsCutVia.isCriticalPoint_left`, `isCriticalPoint_right`: the critical points;
* `Piece.IsCutVia.hasIndices_left`, `hasIndices_right`: the indices;
* `Piece.IsCutVia.exists_isReparamIso`: uniqueness.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Manifold

noncomputable section

namespace FloerAnalysis.Piece

variable {X X' X'' Y Y' Y'' Z Z' : BasedThreeManifold}

/-- An adapted Morse function is a height. -/
theorem IsHeight.of_adaptedMorseFunction (W : BasedCobordism X X')
    (F : BordismB.AdaptedMorseFunction W.bordism) : IsHeight ⟨W, F.toFun⟩ where
  contMDiff := F.contMDiff_toFun
  mem_Icc := F.mem_Icc
  eq_zero_iff x := by
    refine (Set.ext_iff.1 F.preimage_zero x).trans ⟨?_, ?_⟩
    · rintro ⟨⟨t, y⟩, ht, rfl⟩
      obtain rfl : t = halfLineMk 0 := (halfLineMk_coord t).symm.trans (congrArg _ ht)
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  eq_one_iff x := by
    refine (Set.ext_iff.1 F.preimage_one x).trans ⟨?_, ?_⟩
    · rintro ⟨⟨t, y⟩, ht, rfl⟩
      obtain rfl : t = halfLineMk 0 := (halfLineMk_coord t).symm.trans (congrArg _ ht)
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  isInteriorPoint := F.isInteriorPoint
  nondegenerate := F.nondegenerate

namespace IsHeight

variable {P : Piece X X'} (h : P.IsHeight)
include h

/-- A height vanishes on the incoming end. -/
theorem apply_inEnd (x : X.carrier) : P.fn (P.cob.bordism.inEnd x) = 0 :=
  (h.eq_zero_iff _).2 ⟨x, rfl⟩

/-- A height is one on the outgoing end. -/
theorem apply_outEnd (y : X'.carrier) : P.fn (P.cob.bordism.outEnd y) = 1 :=
  (h.eq_one_iff _).2 ⟨y, rfl⟩

end IsHeight

/-- The piece `Q` is immersed by `j` onto the set `S`, preserving orientation, and the function
pulls back to an increasing change of that of `Q`. -/
structure IsSideVia (P : Piece Z Z') (Q : Piece X X')
    (j : Q.cob.bordism.carrier → P.cob.bordism.carrier) (S : Set P.cob.bordism.carrier) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j
  /-- The map is injective. -/
  injective : Injective j
  /-- The differentials are injective. -/
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x)
  /-- The orientation is preserved. -/
  preserves : Q.cob.bordism.orientation.Preserves P.cob.bordism.orientation j
  /-- The image. -/
  range_eq : range j = S
  /-- The functions. -/
  reparam : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
    ∀ x, P.fn (j x) = φ (Q.fn x)

/-- A cut, as in `IsCut`, with the two maps named. -/
structure IsCutVia (P : Piece X X'') (Q₁ : Piece X X') (Q₂ : Piece X' X'') (v : ℝ)
    (j₁ : Q₁.cob.bordism.carrier → P.cob.bordism.carrier)
    (j₂ : Q₂.cob.bordism.carrier → P.cob.bordism.carrier) : Prop where
  /-- The lower part. -/
  left : P.IsSideVia Q₁ j₁ {x | P.fn x ≤ v}
  /-- The upper part. -/
  right : P.IsSideVia Q₂ j₂ {x | v ≤ P.fn x}
  /-- The incoming end is that of the lower part. -/
  apply_inEnd : ∀ x, j₁ (Q₁.cob.bordism.inEnd x) = P.cob.bordism.inEnd x
  /-- The outgoing end is that of the upper part. -/
  apply_outEnd : ∀ y, j₂ (Q₂.cob.bordism.outEnd y) = P.cob.bordism.outEnd y
  /-- The middle ends agree. -/
  seam : ∀ z, j₁ (Q₁.cob.bordism.outEnd z) = j₂ (Q₂.cob.bordism.inEnd z)
  /-- The arcs follow one another in the class of the arc. -/
  homotopic : ∃ (a : Path (P.cob.bordism.inEnd X.basepoint)
      (j₁ (Q₁.cob.bordism.outEnd X'.basepoint)))
    (b : Path (j₁ (Q₁.cob.bordism.outEnd X'.basepoint)) (P.cob.bordism.outEnd X''.basepoint)),
    (∀ t, a t = j₁ (Q₁.cob.arc t)) ∧ (∀ t, b t = j₂ (Q₂.cob.arc t)) ∧
      (a.trans b).Homotopic P.cob.arc

/-- A cut is a cut by some pair of maps. -/
theorem isCut_iff {P : Piece X X''} {Q₁ : Piece X X'} {Q₂ : Piece X' X''} {v : ℝ} :
    P.IsCut Q₁ Q₂ v ↔ ∃ j₁ j₂, P.IsCutVia Q₁ Q₂ v j₁ j₂ :=
  ⟨fun ⟨j₁, j₂, φ₁, φ₂, a, b, ⟨h₁, h₁', h₁''⟩, ⟨h₂, h₂', h₂''⟩, ⟨o₁, o₂⟩, ⟨r₁, r₂⟩,
      ⟨hi, ho, hs⟩, hf₁, hf₂, ha, hb, hab⟩ =>
    ⟨j₁, j₂, ⟨h₁, h₁', h₁'', o₁, r₁, φ₁, hf₁⟩, ⟨h₂, h₂', h₂'', o₂, r₂, φ₂, hf₂⟩, hi, ho, hs,
      a, b, ha, hb, hab⟩,
    fun ⟨j₁, j₂, ⟨h₁, h₁', h₁'', o₁, r₁, φ₁, hf₁⟩, ⟨h₂, h₂', h₂'', o₂, r₂, φ₂, hf₂⟩, hi, ho, hs,
      a, b, ha, hb, hab⟩ =>
    ⟨j₁, j₂, φ₁, φ₂, a, b, ⟨h₁, h₁', h₁''⟩, ⟨h₂, h₂', h₂''⟩, ⟨o₁, o₂⟩, ⟨r₁, r₂⟩,
      ⟨hi, ho, hs⟩, hf₁, hf₂, ha, hb, hab⟩⟩

namespace IsSideVia

variable {P : Piece Z Z'} {Q : Piece X X'} {j : Q.cob.bordism.carrier → P.cob.bordism.carrier}
  {S : Set P.cob.bordism.carrier} (h : P.IsSideVia Q j S)
include h

/-- The differentials are bijective. -/
theorem bijective_mfderiv (x : Q.cob.bordism.carrier) :
    Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x) := by
  refine ⟨h.injective_mfderiv x, ?_⟩
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡∂ 4) (𝓡∂ 4) j x
  exact (LinearMap.injective_iff_surjective (K := ℝ) (f := D.toLinearMap)).1
    (h.injective_mfderiv x)

/-- A critical point goes to one; the points on the boundary go to the level or to the ends, so
the critical points are interior and keep their indices. -/
theorem isCriticalPoint (hP : P.IsHeight) (hQ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ Q.fn) {v : ℝ}
    (hreg : ∀ x, P.fn x = v → ¬IsCriticalPoint (𝓡∂ 4) P.fn x)
    (hbd : ∀ x ∈ (𝓡∂ 4).boundary Q.cob.bordism.carrier,
      P.fn (j x) = v ∨ j x ∈ (𝓡∂ 4).boundary P.cob.bordism.carrier)
    (x : Q.cob.bordism.carrier) :
    (IsCriticalPoint (𝓡∂ 4) Q.fn x ↔ IsCriticalPoint (𝓡∂ 4) P.fn (j x)) ∧
      (IsCriticalPoint (𝓡∂ 4) Q.fn x → (𝓡∂ 4).IsInteriorPoint x ∧ P.fn (j x) ≠ v ∧
        IsNondegenerateCriticalPointB (𝓡∂ 4) Q.fn x ∧
        morseIndexB (𝓡∂ 4) Q.fn x = morseIndexB (𝓡∂ 4) P.fn (j x)) := by
  obtain ⟨φ, hφ, hd, hf⟩ := h.reparam
  have hcomp : φ ∘ Q.fn = P.fn ∘ j := funext fun y => (hf y).symm
  have hjd : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) j x := h.contMDiff.mdifferentiable (by simp) x
  have hPd : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) P.fn (j x) :=
    hP.contMDiff.mdifferentiable (by simp) _
  have hcrit : IsCriticalPoint (𝓡∂ 4) Q.fn x ↔ IsCriticalPoint (𝓡∂ 4) P.fn (j x) := by
    rw [← isCriticalPoint_postcomp_iff (g := φ) (hQ.mdifferentiable (by simp) x)
      (hφ.differentiable (by simp) _) (hd _).ne', hcomp, IsCriticalPoint, IsCriticalPoint,
      mfderiv_comp x hPd hjd]
    refine ⟨fun ⟨_, h0⟩ => ⟨hPd, ContinuousLinearMap.ext fun v => ?_⟩,
      fun ⟨_, h0⟩ => ⟨hPd.comp x hjd, ?_⟩⟩
    · obtain ⟨w, rfl⟩ := (h.bijective_mfderiv x).2 v
      exact DFunLike.congr_fun h0 w
    · rw [h0]
      exact ContinuousLinearMap.zero_comp _
  refine ⟨hcrit, fun hx => ?_⟩
  have hc := hcrit.1 hx
  have hne : P.fn (j x) ≠ v := fun e => hreg _ e hc
  have hint : (𝓡∂ 4).IsInteriorPoint x :=
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => (hbd x hb).elim hne fun hb' =>
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hP.isInteriorPoint _ hc) hb'
  have hloc : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j x :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hint
      (Filter.Eventually.of_forall fun y => h.contMDiff y) (h.bijective_mfderiv x)
  have h2 : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) 2 Q.fn x := (hQ x).of_le (WithTop.coe_le_coe.2 le_top)
  have hφ2 : ContDiffAt ℝ 2 φ (Q.fn x) := hφ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  refine ⟨hint, hne, ?_, ?_⟩
  · rw [← isNondegenerateCriticalPointB_postcomp_iff h2 hφ2 (hd _).ne', hcomp,
      isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt hloc
        (Filter.Eventually.of_forall fun y => hP.contMDiff y) hint (hP.isInteriorPoint _ hc)]
    exact hP.nondegenerate _ hc
  · rw [← morseIndexB_postcomp h2 hφ2 (hd _) hx, hcomp,
      morseIndex_comp_of_isLocalDiffeomorphAt hloc (hP.contMDiff _) hc hint
        (hP.isInteriorPoint _ hc)]

/-- **Uniqueness of a side.**  Sides of diffeomorphic pieces onto corresponding sets differ by a
diffeomorphism over the given one, with the function changed increasingly; it carries homotopic
half arcs to homotopic ones. -/
theorem exists_diffeomorph {Y₀ Y₁ : BasedThreeManifold} {P' : Piece Y₀ Y₁} {Q' : Piece Y Y'}
    {j' : Q'.cob.bordism.carrier → P'.cob.bordism.carrier} {S' : Set P'.cob.bordism.carrier}
    (h' : P'.IsSideVia Q' j' S')
    (ψ : P.cob.bordism.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ P'.cob.bordism.carrier)
    (hψ : P.cob.bordism.orientation.Preserves P'.cob.bordism.orientation ψ) (hS : ψ '' S = S')
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hf : ∀ x, P'.fn (ψ x) = φ (P.fn x)) (hQ : Q.IsHeight) (hQ' : Q'.IsHeight)
    (hin : ∃ x y, P'.fn (j' (Q'.cob.bordism.inEnd y)) =
      φ (P.fn (j (Q.cob.bordism.inEnd x))))
    (hout : ∃ x y, P'.fn (j' (Q'.cob.bordism.outEnd y)) =
      φ (P.fn (j (Q.cob.bordism.outEnd x)))) :
    ∃ (D : Q.cob.bordism.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Q'.cob.bordism.carrier) (θ : ℝ → ℝ),
      (∀ x, j' (D x) = ψ (j x)) ∧
      Q.cob.bordism.orientation.Preserves Q'.cob.bordism.orientation D ∧
      (ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ θ 0 = 0 ∧ θ 1 = 1 ∧
        ∀ x, Q'.fn (D x) = θ (Q.fn x)) ∧
      ∀ (γ : C(I, Q.cob.bordism.carrier)) (γ' : C(I, Q'.cob.bordism.carrier)),
        (∃ H : ContinuousMap.HomotopyRel
            ((⟨ψ, ψ.continuous⟩ : C(_, P'.cob.bordism.carrier)).comp
              ((⟨j, h.contMDiff.continuous⟩ : C(_, P.cob.bordism.carrier)).comp γ))
            ((⟨j', h'.contMDiff.continuous⟩ : C(_, P'.cob.bordism.carrier)).comp γ')
            ({0, 1} : Set I), ∀ p, H p ∈ S') →
          ((⟨D, D.continuous⟩ : C(_, Q'.cob.bordism.carrier)).comp γ).HomotopicRel γ' {0, 1} := by
  obtain ⟨φ₁, hφ₁, hd₁, hf₁⟩ := h.reparam
  obtain ⟨φ₂, hφ₂, hd₂, hf₂⟩ := h'.reparam
  have : IsManifold (𝓡∂ 4) 1 P'.cob.bordism.carrier := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨D, hDo, hD⟩ := HalfSpace.exists_diffeomorph_of_range_eq
    (oX := P'.cob.bordism.orientation) (j := ψ ∘ j) (ψ.contMDiff.comp h.contMDiff)
    (ψ.injective.comp h.injective) (fun x => by
      rw [mfderiv_comp x (ψ.mdifferentiable (by simp) _) (h.contMDiff.mdifferentiable (by simp) x)]
      exact (ψ.mfderivToContinuousLinearEquiv (by simp) (j x)).injective.comp
        (h.injective_mfderiv x))
    (fun x => Orientation.PreservesAt.comp (hψ (j x)) (h.preserves x)
      (ψ.mdifferentiable (by simp) _) (h.contMDiff.mdifferentiable (by simp) x))
    h'.contMDiff h'.injective h'.injective_mfderiv h'.preserves
    (by rw [range_comp, h.range_eq, hS, h'.range_eq])
  -- the change of the values
  have hc : ∀ t, HasDerivAt (φ ∘ φ₁) (deriv φ (φ₁ t) * deriv φ₁ t) t := fun t =>
    ((hφ.differentiable (by simp) _).hasDerivAt).comp t (hφ₁.differentiable (by simp) t).hasDerivAt
  obtain ⟨θ, ⟨hθ, hθd, -⟩, hθ0, hθ1, hθeq⟩ := MorseReparam.exists_isIncrDiffeo_comp_eq_of_deriv_pos
    (f := φ ∘ φ₁) (g := φ₂) (hφ.comp hφ₁) hφ₂ (p := 0) (q := 1) (p' := 0) (q' := 1) zero_le_one
    zero_le_one (fun t _ => by rw [(hc t).deriv]; exact mul_pos (hd _) (hd₁ t)) (fun t _ => hd₂ t)
    (by
      obtain ⟨x, y, e⟩ := hin
      rw [hf₁, hf₂, hQ.apply_inEnd, hQ'.apply_inEnd] at e
      exact e.symm)
    (by
      obtain ⟨x, y, e⟩ := hout
      rw [hf₁, hf₂, hQ.apply_outEnd, hQ'.apply_outEnd] at e
      exact e.symm)
  refine ⟨D, θ, hD, hDo, ⟨hθ, hθd, hθ0, hθ1, fun x => ?_⟩, fun γ γ' ⟨H, hH⟩ => ?_⟩
  · refine (strictMono_of_deriv_pos hd₂).injective ?_
    rw [← hf₂, hD, comp_apply, hf, hf₁]
    exact hθeq _ (hQ.mem_Icc x)
  have hH' : ∀ p, ∃ q, j' q = H p := fun p => h'.range_eq.ge (hH p)
  choose G hG using hH'
  have hemb : Topology.IsEmbedding j' :=
    (h'.contMDiff.continuous.isClosedEmbedding h'.injective).isEmbedding
  have hGc : Continuous G := hemb.continuous_iff.2
    (show Continuous (j' ∘ G) by rw [show j' ∘ G = H from funext hG]; exact H.continuous)
  refine ⟨{ toFun := G, continuous_toFun := hGc, map_zero_left := fun t => h'.injective ?_,
            map_one_left := fun t => h'.injective ?_, prop' := fun s t ht => h'.injective ?_ }⟩
  · exact (hG _).trans ((H.map_zero_left t).trans (hD (γ t)).symm)
  · exact (hG _).trans (H.map_one_left t)
  · exact (hG _).trans ((H.eq_fst s ht).trans (hD (γ t)).symm)

end IsSideVia

namespace IsCutVia

variable {P : Piece X X''} {Q₁ : Piece X X'} {Q₂ : Piece X' X''} {v : ℝ}
  {j₁ : Q₁.cob.bordism.carrier → P.cob.bordism.carrier}
  {j₂ : Q₂.cob.bordism.carrier → P.cob.bordism.carrier} (h : P.IsCutVia Q₁ Q₂ v j₁ j₂)
include h

/-- The middle end lies in the level. -/
theorem fn_seam (z : X'.carrier) : P.fn (j₁ (Q₁.cob.bordism.outEnd z)) = v :=
  le_antisymm (h.left.range_eq.subset ⟨_, rfl⟩)
    (h.right.range_eq.subset ⟨_, (h.seam z).symm⟩)

/-- The boundary of the lower part goes to the level or to the boundary. -/
theorem boundary_left (x : Q₁.cob.bordism.carrier)
    (hx : x ∈ (𝓡∂ 4).boundary Q₁.cob.bordism.carrier) :
    P.fn (j₁ x) = v ∨ j₁ x ∈ (𝓡∂ 4).boundary P.cob.bordism.carrier := by
  rw [Q₁.cob.bordism.boundary_eq] at hx
  rcases hx with ⟨⟨t, z⟩, ht, rfl⟩ | ⟨⟨t, z⟩, ht, rfl⟩ <;>
    obtain rfl : t = halfLineMk 0 := (halfLineMk_coord t).symm.trans (congrArg _ ht)
  · right
    rw [P.cob.bordism.boundary_eq]
    exact .inl ⟨_, ht, (h.apply_inEnd z).symm⟩
  · exact .inl (h.fn_seam z)

/-- The boundary of the upper part goes to the level or to the boundary. -/
theorem boundary_right (x : Q₂.cob.bordism.carrier)
    (hx : x ∈ (𝓡∂ 4).boundary Q₂.cob.bordism.carrier) :
    P.fn (j₂ x) = v ∨ j₂ x ∈ (𝓡∂ 4).boundary P.cob.bordism.carrier := by
  rw [Q₂.cob.bordism.boundary_eq] at hx
  rcases hx with ⟨⟨t, z⟩, ht, rfl⟩ | ⟨⟨t, z⟩, ht, rfl⟩ <;>
    obtain rfl : t = halfLineMk 0 := (halfLineMk_coord t).symm.trans (congrArg _ ht)
  · left
    rw [show j₂ (Q₂.cob.bordism.inCollar (halfLineMk 0, z)) = _ from (h.seam z).symm]
    exact h.fn_seam z
  · right
    rw [P.cob.bordism.boundary_eq]
    exact .inr ⟨_, ht, (h.apply_outEnd z).symm⟩

variable (hP : P.IsHeight) (hreg : ∀ x, P.fn x = v → ¬IsCriticalPoint (𝓡∂ 4) P.fn x)
include hP hreg

/-- **The lower part**: its critical points are those below the value, with their indices. -/
theorem isCriticalPoint_left (hQ : Q₁.IsHeight) (x : Q₁.cob.bordism.carrier) :
    (IsCriticalPoint (𝓡∂ 4) Q₁.fn x ↔ IsCriticalPoint (𝓡∂ 4) P.fn (j₁ x)) ∧
      (IsCriticalPoint (𝓡∂ 4) Q₁.fn x → P.fn (j₁ x) < v ∧
        morseIndexB (𝓡∂ 4) Q₁.fn x = morseIndexB (𝓡∂ 4) P.fn (j₁ x)) :=
  have hc := h.left.isCriticalPoint hP hQ.contMDiff hreg h.boundary_left x
  ⟨hc.1, fun hx => ⟨lt_of_le_of_ne (h.left.range_eq.subset ⟨x, rfl⟩) (hc.2 hx).2.1,
    (hc.2 hx).2.2.2⟩⟩

/-- **The upper part**: its critical points are those above the value, with their indices. -/
theorem isCriticalPoint_right (hQ : Q₂.IsHeight) (x : Q₂.cob.bordism.carrier) :
    (IsCriticalPoint (𝓡∂ 4) Q₂.fn x ↔ IsCriticalPoint (𝓡∂ 4) P.fn (j₂ x)) ∧
      (IsCriticalPoint (𝓡∂ 4) Q₂.fn x → v < P.fn (j₂ x) ∧
        morseIndexB (𝓡∂ 4) Q₂.fn x = morseIndexB (𝓡∂ 4) P.fn (j₂ x)) :=
  have hc := h.right.isCriticalPoint hP hQ.contMDiff hreg h.boundary_right x
  ⟨hc.1, fun hx => ⟨lt_of_le_of_ne (h.right.range_eq.subset ⟨x, rfl⟩) (hc.2 hx).2.1.symm,
    (hc.2 hx).2.2.2⟩⟩

/-- The lower part has the indices of the critical points below the value. -/
theorem hasIndices_left (hQ : Q₁.IsHeight) {s : Set ℕ}
    (hs : ∀ y, IsCriticalPoint (𝓡∂ 4) P.fn y → P.fn y < v → morseIndexB (𝓡∂ 4) P.fn y ∈ s) :
    Q₁.HasIndices s :=
  ⟨hQ, fun x hx => by
    obtain ⟨hc, hi⟩ := h.isCriticalPoint_left hP hreg hQ x
    rw [(hi hx).2]
    exact hs _ (hc.1 hx) (hi hx).1⟩

/-- The upper part has the indices of the critical points above the value. -/
theorem hasIndices_right (hQ : Q₂.IsHeight) {s : Set ℕ}
    (hs : ∀ y, IsCriticalPoint (𝓡∂ 4) P.fn y → v < P.fn y → morseIndexB (𝓡∂ 4) P.fn y ∈ s) :
    Q₂.HasIndices s :=
  ⟨hQ, fun x hx => by
    obtain ⟨hc, hi⟩ := h.isCriticalPoint_right hP hreg hQ x
    rw [(hi hx).2]
    exact hs _ (hc.1 hx) (hi hx).1⟩

end IsCutVia

/-- **Cuts exist.**  A height cuts its piece at a regular value with connected level and sides,
through any point of the level over which the class of the arc splits. -/
theorem IsHeight.exists_isCutVia {P : Piece X X''} (hP : P.IsHeight) {v : ℝ} (h0 : 0 < v)
    (h1 : v < 1) (hreg : ∀ x, P.fn x = v → ¬IsCriticalPoint (𝓡∂ 4) P.fn x)
    (hL : IsConnected {x | P.fn x = v}) (hS₁ : IsConnected {x | P.fn x ≤ v})
    (hS₂ : IsConnected {x | v ≤ P.fn x}) {y : P.cob.bordism.carrier} (hy : P.fn y = v)
    (a : Path (P.cob.bordism.inEnd X.basepoint) y) (ha : ∀ t, P.fn (a t) ≤ v)
    (b : Path y (P.cob.bordism.outEnd X''.basepoint)) (hb : ∀ t, v ≤ P.fn (b t))
    (hab : (a.trans b).Homotopic P.cob.arc) :
    ∃ (X' : BasedThreeManifold) (Q₁ : Piece X X') (Q₂ : Piece X' X'')
      (j₁ : Q₁.cob.bordism.carrier → P.cob.bordism.carrier)
      (j₂ : Q₂.cob.bordism.carrier → P.cob.bordism.carrier),
      P.IsCutVia Q₁ Q₂ v j₁ j₂ ∧ Q₁.IsHeight ∧ Q₂.IsHeight ∧
      j₁ (Q₁.cob.bordism.outEnd X'.basepoint) = y ∧
      (∀ t, j₁ (Q₁.cob.arc t) = a t) ∧ ∀ t, j₂ (Q₂.cob.arc t) = b t := by
  obtain ⟨L, W₁, W₂, j₁, j₂, hG, ⟨hj₁, hd₁⟩, ⟨hj₂, hd₂⟩, ⟨ho₁, ho₂⟩, ⟨hr₁, hr₂⟩, ⟨hin, hout, hseam⟩,
      hv⟩ :=
    BordismB.exists_cut_of_regular_level (W := P.cob.bordism) P.fn hP.contMDiff hP.apply_inEnd
      hP.apply_outEnd h0 h1 hreg
  have hlevel : range (fun z => j₁ (W₁.outEnd z)) = {x | P.fn x = v} := by
    refine Subset.antisymm (range_subset_iff.2 hv) fun x (hx : P.fn x = v) => ?_
    obtain ⟨w₁, hw₁⟩ : x ∈ range j₁ := hr₁ ▸ hx.le
    obtain ⟨w₂, hw₂⟩ : x ∈ range j₂ := hr₂ ▸ hx.ge
    obtain ⟨z, rfl, -⟩ := (hG.eq_iff w₁ w₂).1 (hw₁.trans hw₂.symm)
    exact ⟨z, hw₁⟩
  have he₁ : Topology.IsEmbedding j₁ :=
    (hj₁.continuous.isClosedEmbedding hG.injective_left).isEmbedding
  have he₂ : Topology.IsEmbedding j₂ :=
    (hj₂.continuous.isClosedEmbedding hG.injective_right).isEmbedding
  have hconn : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → IsConnected (range f) → ConnectedSpace A :=
    fun {A B} _ _ {f} hf hc => connectedSpace_iff_univ.2
      ⟨(range_nonempty_iff_nonempty.1 hc.1).elim fun a => ⟨a, trivial⟩,
      hf.isInducing.isPreconnected_image.1 (by rw [image_univ]; exact hc.2)⟩
  have : ConnectedSpace W₁.carrier := hconn he₁ (hr₁ ▸ hS₁)
  have : ConnectedSpace W₂.carrier := hconn he₂ (hr₂ ▸ hS₂)
  have hLe : Topology.IsEmbedding fun z => j₁ (W₁.outEnd z) :=
    ((hj₁.continuous.comp W₁.outEnd.continuous).isClosedEmbedding (hG.injective_left.comp
      fun z z' e => congrArg Prod.snd (W₁.injective_outCollar e))).isEmbedding
  have : ConnectedSpace L.carrier := hconn hLe (hlevel ▸ hL)
  obtain ⟨z₀, hz₀⟩ : y ∈ range fun z => j₁ (W₁.outEnd z) := hlevel ▸ hy
  let X' : BasedThreeManifold :=
    { carrier := L.carrier, orientation := L.orientation, basepoint := z₀ }
  -- the half arcs
  have ha' : ∀ t, ∃ w, j₁ w = a t := fun t => hr₁.ge (ha t)
  have hb' : ∀ t, ∃ w, j₂ w = b t := fun t => hr₂.ge (hb t)
  choose α hα using ha'
  choose β hβ using hb'
  let α' : Path (W₁.inEnd X.basepoint) (W₁.outEnd z₀) :=
    { toFun := α
      continuous_toFun := he₁.continuous_iff.2
        (show Continuous (j₁ ∘ α) by rw [show j₁ ∘ α = a from funext hα]; exact a.continuous)
      source' := hG.injective_left (by rw [hα, a.source, hin])
      target' := hG.injective_left (by rw [hα, a.target, ← hz₀]) }
  let β' : Path (W₂.inEnd z₀) (W₂.outEnd X''.basepoint) :=
    { toFun := β
      continuous_toFun := he₂.continuous_iff.2
        (show Continuous (j₂ ∘ β) by rw [show j₂ ∘ β = b from funext hβ]; exact b.continuous)
      source' := hG.injective_right (by rw [hβ, b.source]; exact hz₀.symm.trans (hseam z₀))
      target' := hG.injective_right (by rw [hβ, b.target, hout]) }
  let Q₁ : Piece X X' := ⟨⟨W₁, α'⟩, fun w => v⁻¹ * P.fn (j₁ w)⟩
  let Q₂ : Piece X' X'' := ⟨⟨W₂, β'⟩, fun w => (1 - v)⁻¹ * (P.fn (j₂ w) + -v)⟩
  have hv' : 0 < 1 - v := sub_pos.2 h1
  have hf₁ : ∀ w, P.fn (j₁ w) = v * Q₁.fn w := fun w => by
    show _ = v * (v⁻¹ * P.fn (j₁ w))
    field_simp
  have hf₂ : ∀ w, P.fn (j₂ w) = v + (1 - v) * Q₂.fn w := fun w => by
    show _ = v + (1 - v) * ((1 - v)⁻¹ * (P.fn (j₂ w) + -v))
    field_simp
    ring
  have hcut : P.IsCutVia Q₁ Q₂ v j₁ j₂ :=
    { left := ⟨hj₁, hG.injective_left, hd₁, ho₁, hr₁, fun t => v * t,
        contDiff_const.mul contDiff_id, fun t => by rw [deriv_const_mul_field]; simpa using h0,
        hf₁⟩
      right := ⟨hj₂, hG.injective_right, hd₂, ho₂, hr₂, fun t => v + (1 - v) * t,
        contDiff_const.add (contDiff_const.mul contDiff_id),
        fun t => by rw [deriv_const_add, deriv_const_mul_field]; simpa using hv', hf₂⟩
      apply_inEnd := hin
      apply_outEnd := hout
      seam := hseam
      homotopic := ⟨a.cast rfl hz₀, b.cast hz₀ rfl, fun t => (hα t).symm, fun t => (hβ t).symm, by
        convert hab using 1
        ext t
        simp [Path.trans_apply]⟩ }
  have hs₁ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ Q₁.fn :=
    contMDiff_const.mul (hP.contMDiff.comp hj₁)
  have hs₂ : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ Q₂.fn :=
    contMDiff_const.mul ((hP.contMDiff.comp hj₂).add contMDiff_const)
  refine ⟨X', Q₁, Q₂, j₁, j₂, hcut, ?_, ?_, hz₀, hα, hβ⟩
  · refine ⟨hs₁, fun w => ?_, fun w => ?_, fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · have h2 : P.fn (j₁ w) ≤ v := hr₁.subset ⟨w, rfl⟩
      exact ⟨nonneg_of_mul_nonneg_right (hf₁ w ▸ (hP.mem_Icc _).1) h0,
        le_of_mul_le_mul_left (by linarith [hf₁ w]) h0⟩
    · rw [show Q₁.fn w = 0 ↔ P.fn (j₁ w) = 0 by simp [hf₁, h0.ne'], hP.eq_zero_iff]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, hG.injective_left ((hin x).trans hx)⟩,
        fun ⟨x, hx⟩ => ⟨x, hx ▸ (hin x).symm⟩⟩
    · rw [show Q₁.fn w = 1 ↔ P.fn (j₁ w) = v by rw [hf₁, mul_eq_left₀ h0.ne']]
      refine ⟨fun hw => ?_, fun ⟨z, hz⟩ => hz ▸ hv z⟩
      obtain ⟨z, hz⟩ : j₁ w ∈ range fun z => j₁ (W₁.outEnd z) := hlevel ▸ hw
      exact ⟨z, hG.injective_left hz⟩
    · exact ((hcut.left.isCriticalPoint hP hs₁ hreg hcut.boundary_left w).2 hw).1
    · exact ((hcut.left.isCriticalPoint hP hs₁ hreg hcut.boundary_left w).2 hw).2.2.1
  · refine ⟨hs₂, fun w => ?_, fun w => ?_, fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · have h2 : v ≤ P.fn (j₂ w) := hr₂.subset ⟨w, rfl⟩
      exact ⟨nonneg_of_mul_nonneg_right (by linarith [hf₂ w] : 0 ≤ (1 - v) * Q₂.fn w) hv',
        le_of_mul_le_mul_left (by linarith [hf₂ w, (hP.mem_Icc (j₂ w)).2]) hv'⟩
    · rw [show Q₂.fn w = 0 ↔ P.fn (j₂ w) = v by simp [hf₂, hv'.ne']]
      refine ⟨fun hw => ?_, fun ⟨z, hz⟩ => hz ▸ (hseam z ▸ hv z :)⟩
      obtain ⟨z, hz⟩ : j₂ w ∈ range fun z => j₁ (W₁.outEnd z) := hlevel ▸ hw
      exact ⟨z, hG.injective_right ((hseam z).symm.trans hz)⟩
    · rw [show Q₂.fn w = 1 ↔ P.fn (j₂ w) = 1 by
        rw [hf₂]
        exact ⟨fun e => by rw [e]; ring, fun e => mul_left_cancel₀ hv'.ne' (by linarith)⟩,
        hP.eq_one_iff]
      exact ⟨fun ⟨x, hx⟩ => ⟨x, hG.injective_right ((hout x).trans hx)⟩,
        fun ⟨x, hx⟩ => ⟨x, hx ▸ (hout x).symm⟩⟩
    · exact ((hcut.right.isCriticalPoint hP hs₂ hreg hcut.boundary_right w).2 hw).1
    · exact ((hcut.right.isCriticalPoint hP hs₂ hreg hcut.boundary_right w).2 hw).2.2.1

/-- The middle end of a cut with height parts fills the level. -/
theorem IsCutVia.range_seam {P : Piece X X''} {Q₁ : Piece X X'} {Q₂ : Piece X' X''} {v : ℝ}
    {j₁ : Q₁.cob.bordism.carrier → P.cob.bordism.carrier}
    {j₂ : Q₂.cob.bordism.carrier → P.cob.bordism.carrier} (h : P.IsCutVia Q₁ Q₂ v j₁ j₂)
    (hQ : Q₁.IsHeight) :
    range (fun z => j₁ (Q₁.cob.bordism.outEnd z)) = {x | P.fn x = v} := by
  refine Subset.antisymm (range_subset_iff.2 h.fn_seam) fun x (hx : P.fn x = v) => ?_
  obtain ⟨w, rfl⟩ : x ∈ range j₁ := h.left.range_eq ▸ hx.le
  obtain ⟨φ, -, hd, hf⟩ := h.left.reparam
  obtain ⟨z, rfl⟩ := (hQ.eq_one_iff w).1 <| (strictMono_of_deriv_pos hd).injective <| by
    rw [← hf, hx, ← hQ.apply_outEnd X'.basepoint, ← hf, h.fn_seam]
  exact ⟨z, rfl⟩

namespace IsCutVia

variable {P : Piece X X''} {Q₁ : Piece X X'} {Q₂ : Piece X' X''} {v : ℝ}
  {j₁ : Q₁.cob.bordism.carrier → P.cob.bordism.carrier}
  {j₂ : Q₂.cob.bordism.carrier → P.cob.bordism.carrier} (h : P.IsCutVia Q₁ Q₂ v j₁ j₂)
include h

/-- The value of a cut into heights of a height lies strictly between the ends. -/
theorem mem_Ioo (hP : P.IsHeight) (hQ₁ : Q₁.IsHeight) (hQ₂ : Q₂.IsHeight) :
    v ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨φ₁, -, hd₁, hf₁⟩ := h.left.reparam
  obtain ⟨φ₂, -, hd₂, hf₂⟩ := h.right.reparam
  have h0 := hf₁ (Q₁.cob.bordism.inEnd X.basepoint)
  have h1 := hf₁ (Q₁.cob.bordism.outEnd X'.basepoint)
  have h2 := hf₂ (Q₂.cob.bordism.inEnd X'.basepoint)
  have h3 := hf₂ (Q₂.cob.bordism.outEnd X''.basepoint)
  rw [h.apply_inEnd, hP.apply_inEnd, hQ₁.apply_inEnd] at h0
  rw [h.fn_seam, hQ₁.apply_outEnd] at h1
  rw [← h.seam, h.fn_seam, hQ₂.apply_inEnd] at h2
  rw [h.apply_outEnd, hP.apply_outEnd, hQ₂.apply_outEnd] at h3
  constructor
  · rw [h0, h1]
    exact strictMono_of_deriv_pos hd₁ one_pos
  · rw [h2, h3]
    exact strictMono_of_deriv_pos hd₂ one_pos

variable (hP : P.IsHeight) (hreg : ∀ x, P.fn x = v → ¬IsCriticalPoint (𝓡∂ 4) P.fn x)
include hP hreg

/-- Every critical point below the value is one of the lower part, with the same index. -/
theorem exists_isCriticalPoint_left (hQ : Q₁.IsHeight) {y : P.cob.bordism.carrier}
    (hy : IsCriticalPoint (𝓡∂ 4) P.fn y) (hv : P.fn y ≤ v) :
    ∃ x, j₁ x = y ∧ IsCriticalPoint (𝓡∂ 4) Q₁.fn x ∧
      morseIndexB (𝓡∂ 4) Q₁.fn x = morseIndexB (𝓡∂ 4) P.fn y := by
  obtain ⟨x, rfl⟩ := h.left.range_eq.ge hv
  obtain ⟨hc, hi⟩ := h.isCriticalPoint_left hP hreg hQ x
  exact ⟨x, rfl, hc.2 hy, (hi (hc.2 hy)).2⟩

/-- Every critical point above the value is one of the upper part, with the same index. -/
theorem exists_isCriticalPoint_right (hQ : Q₂.IsHeight) {y : P.cob.bordism.carrier}
    (hy : IsCriticalPoint (𝓡∂ 4) P.fn y) (hv : v ≤ P.fn y) :
    ∃ x, j₂ x = y ∧ IsCriticalPoint (𝓡∂ 4) Q₂.fn x ∧
      morseIndexB (𝓡∂ 4) Q₂.fn x = morseIndexB (𝓡∂ 4) P.fn y := by
  obtain ⟨x, rfl⟩ := h.right.range_eq.ge hv
  obtain ⟨hc, hi⟩ := h.isCriticalPoint_right hP hreg hQ x
  exact ⟨x, rfl, hc.2 hy, (hi (hc.2 hy)).2⟩

end IsCutVia

/-- **Uniqueness of cuts.**  Cuts of diffeomorphic pieces at corresponding values with
corresponding middle base points, and half arcs homotopic within the sides, differ by
diffeomorphisms of the parts over one based diffeomorphism of the middles. -/
theorem IsCutVia.exists_isReparamIso {P : Piece X X''} {A : Piece X X'} {B : Piece X' X''}
    {P' : Piece Y Y''} {A' : Piece Y Y'} {B' : Piece Y' Y''} {v : ℝ}
    {j₁ : A.cob.bordism.carrier → P.cob.bordism.carrier}
    {j₂ : B.cob.bordism.carrier → P.cob.bordism.carrier}
    {k₁ : A'.cob.bordism.carrier → P'.cob.bordism.carrier}
    {k₂ : B'.cob.bordism.carrier → P'.cob.bordism.carrier} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (h : P.IsCutVia A B v j₁ j₂) (h' : P'.IsCutVia A' B' (φ v) k₁ k₂)
    (hA : A.IsHeight) (hB : B.IsHeight) (hA' : A'.IsHeight) (hB' : B'.IsHeight)
    {d : BasedDiffeomorphism X Y} {d' : BasedDiffeomorphism X'' Y''}
    (ψ : P.cob.bordism.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ P'.cob.bordism.carrier)
    (hψ : P.cob.bordism.orientation.Preserves P'.cob.bordism.orientation ψ)
    (hψin : ∀ x, ψ (P.cob.bordism.inEnd x) = P'.cob.bordism.inEnd (d x))
    (hψout : ∀ y, ψ (P.cob.bordism.outEnd y) = P'.cob.bordism.outEnd (d' y))
    (hf : ∀ x, P'.fn (ψ x) = φ (P.fn x))
    (hbase : ψ (j₁ (A.cob.bordism.outEnd X'.basepoint)) =
      k₁ (A'.cob.bordism.outEnd Y'.basepoint))
    (ha : ∃ H : ContinuousMap.HomotopyRel
        ((⟨ψ, ψ.continuous⟩ : C(_, P'.cob.bordism.carrier)).comp
          ((⟨j₁, h.left.contMDiff.continuous⟩ : C(_, P.cob.bordism.carrier)).comp
            A.cob.arc.toContinuousMap))
        ((⟨k₁, h'.left.contMDiff.continuous⟩ : C(_, P'.cob.bordism.carrier)).comp
          A'.cob.arc.toContinuousMap) ({0, 1} : Set I), ∀ p, P'.fn (H p) ≤ φ v)
    (hb : ∃ H : ContinuousMap.HomotopyRel
        ((⟨ψ, ψ.continuous⟩ : C(_, P'.cob.bordism.carrier)).comp
          ((⟨j₂, h.right.contMDiff.continuous⟩ : C(_, P.cob.bordism.carrier)).comp
            B.cob.arc.toContinuousMap))
        ((⟨k₂, h'.right.contMDiff.continuous⟩ : C(_, P'.cob.bordism.carrier)).comp
          B'.cob.arc.toContinuousMap) ({0, 1} : Set I), ∀ p, φ v ≤ P'.fn (H p)) :
    ∃ e : BasedDiffeomorphism X' Y', A.IsReparamIso A' d e ∧ B.IsReparamIso B' e d' := by
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  have hS₁ : ψ '' {x | P.fn x ≤ v} = {x | P'.fn x ≤ φ v} := by
    ext x
    refine ⟨?_, fun hx => ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hf x).trans_le (hm.monotone hx)
    · exact hm.le_iff_le.1 (by rw [← hf, ψ.apply_symm_apply]; exact hx)
  have hS₂ : ψ '' {x | v ≤ P.fn x} = {x | φ v ≤ P'.fn x} := by
    ext x
    refine ⟨?_, fun hx => ⟨ψ.symm x, ?_, ψ.apply_symm_apply x⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hm.monotone hx).trans (hf x).ge
    · exact hm.le_iff_le.1 (by rw [← hf, ψ.apply_symm_apply]; exact hx)
  obtain ⟨D₁, θ₁, hD₁, hD₁o, ⟨hθ₁, hθ₁d, h10, h11, hD₁f⟩, hD₁a⟩ :=
    h.left.exists_diffeomorph h'.left ψ hψ hS₁ hφ hd hf hA hA'
      ⟨X.basepoint, d X.basepoint, by rw [h'.apply_inEnd, ← hψin, hf, h.apply_inEnd]⟩
      ⟨X'.basepoint, Y'.basepoint, by rw [h'.fn_seam, h.fn_seam]⟩
  obtain ⟨D₂, θ₂, hD₂, hD₂o, ⟨hθ₂, hθ₂d, h20, h21, hD₂f⟩, hD₂a⟩ :=
    h.right.exists_diffeomorph h'.right ψ hψ hS₂ hφ hd hf hB hB'
      ⟨X'.basepoint, Y'.basepoint, by rw [← h'.seam, ← h.seam, h'.fn_seam, h.fn_seam]⟩
      ⟨X''.basepoint, d' X''.basepoint, by rw [h'.apply_outEnd, ← hψout, hf, h.apply_outEnd]⟩
  -- the middles
  have hsm : ∀ {X₀ X₁ : BasedThreeManifold} {Q : Piece X₀ X₁} {Z₀ Z₁ : BasedThreeManifold}
      {P₀ : Piece Z₀ Z₁} {j : Q.cob.bordism.carrier → P₀.cob.bordism.carrier}
      {S : Set P₀.cob.bordism.carrier}, P₀.IsSideVia Q j S →
      ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (fun z => j (Q.cob.bordism.outEnd z)) ∧
      Topology.IsEmbedding (fun z => j (Q.cob.bordism.outEnd z)) ∧
      ∀ z, Injective (mfderiv (𝓡 3) (𝓡∂ 4) (fun z => j (Q.cob.bordism.outEnd z)) z) := by
    intro X₀ X₁ Q Z₀ Z₁ P₀ j S hs
    have ho : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun z => Q.cob.bordism.outEnd z :=
      Q.cob.bordism.isLocalDiffeomorph_outCollar.contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id)
    refine ⟨hs.contMDiff.comp ho, ((hs.contMDiff.comp ho).continuous.isClosedEmbedding
      (hs.injective.comp fun z z' e =>
        congrArg Prod.snd (Q.cob.bordism.injective_outCollar e))).isEmbedding, fun z => ?_⟩
    rw [show (fun z => j (Q.cob.bordism.outEnd z)) = j ∘ fun z => Q.cob.bordism.outEnd z from rfl,
      mfderiv_comp z (hs.contMDiff.mdifferentiable (by simp) _) (ho.mdifferentiable (by simp) z)]
    refine (hs.injective_mfderiv _).comp ?_
    rw [show (fun z : X₁.carrier => Q.cob.bordism.outEnd z) = Q.cob.bordism.outCollar ∘
        fun z : X₁.carrier => ((halfLineMk 0, z) : EuclideanHalfSpace 1 × X₁.carrier) from rfl,
      mfderiv_comp
        (f := fun z : X₁.carrier => ((halfLineMk 0, z) : EuclideanHalfSpace 1 × X₁.carrier))
        (I' := (𝓡∂ 1).prod (𝓡 3)) z
        ((Q.cob.bordism.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)]
    refine (((Q.cob.bordism.isLocalDiffeomorph_outCollar _).mfderivToContinuousLinearEquiv
      (by simp)).injective).comp ?_
    rw [show (fun z : X₁.carrier => ((halfLineMk 0, z) : EuclideanHalfSpace 1 × X₁.carrier)) =
      Prod.mk (halfLineMk 0) from rfl, mfderiv_prod_right]
    exact fun a b e => congrArg Prod.snd e
  obtain ⟨hA₁, hA₂, hA₃⟩ := hsm h.left
  obtain ⟨hA'₁, hA'₂, hA'₃⟩ := hsm h'.left
  obtain ⟨e, he⟩ := Manifold.exists_diffeomorph_of_range_eq
    (ι := ψ ∘ fun z => j₁ (A.cob.bordism.outEnd z)) (ι' := fun z => k₁ (A'.cob.bordism.outEnd z))
    (ψ.contMDiff.comp hA₁) hA'₁ (ψ.toHomeomorph.isEmbedding.comp hA₂) hA'₂
    (fun z => by
      rw [mfderiv_comp z (ψ.mdifferentiable (by simp) _) (hA₁.mdifferentiable (by simp) z)]
      exact (ψ.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hA₃ z))
    hA'₃ (by
      rw [range_comp, h.range_seam hA, h'.range_seam hA']
      ext x
      refine ⟨?_, fun hx => ⟨ψ.symm x, hm.injective ?_, ψ.apply_symm_apply x⟩⟩
      · rintro ⟨x, hx, rfl⟩
        exact (hf x).trans (congrArg φ hx)
      · rw [← hf, ψ.apply_symm_apply]
        exact hx)
  have heA : ∀ z, D₁ (A.cob.bordism.outEnd z) = A'.cob.bordism.outEnd (e z) := fun z =>
    h'.left.injective ((hD₁ _).trans (he z).symm)
  let e' : BasedDiffeomorphism X' Y' :=
    { toDiffeomorph := e
      preserves := BordismB.preserves_of_outEnd_comp_eq D₁ hD₁o e heA
      map_basepoint := congrArg Prod.snd (A'.cob.bordism.injective_outCollar
        (h'.left.injective ((he _).trans hbase))) }
  refine ⟨e', ⟨θ₁, hθ₁, hθ₁d, h10, h11, D₁, hD₁o, fun x => ?_, heA, hD₁f, hD₁a _ _ ha⟩,
    θ₂, hθ₂, hθ₂d, h20, h21, D₂, hD₂o, fun z => ?_, fun y => ?_, hD₂f, hD₂a _ _ hb⟩
  · exact h'.left.injective (by rw [hD₁, h.apply_inEnd, hψin, h'.apply_inEnd])
  · refine h'.right.injective ?_
    show k₂ (D₂ (B.cob.bordism.inEnd z)) = k₂ (B'.cob.bordism.inEnd (e z))
    rw [hD₂, ← h.seam, ← h'.seam]
    exact (he z).symm
  · exact h'.right.injective (by rw [hD₂, h.apply_outEnd, hψout, h'.apply_outEnd])

end FloerAnalysis.Piece

end
