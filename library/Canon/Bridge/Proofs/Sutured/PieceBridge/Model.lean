/-
A sutured manifold as a piece in a manifold without boundary.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.HalfLineDeriv
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece

/-!
# A sutured manifold as a piece

A connected sutured manifold without tori is pushed along a collar into its interior, which is a
manifold without boundary.  The image is a piece with nothing to fill: its height is the distance
to the pushed boundary inside the collar, and its sign is the coordinate across the annuli, so the
sutures go to the sutures and `R±` to the part of the edge where the sign is at least `1` in
absolute value.

## Main definitions

* `Sutured.SuturedManifold.IsPieceModel`: a map exhibits a piece as a copy of `(M, γ)`.

## Main results

* `Sutured.SuturedManifold.exists_pieceModel`: there is such a piece.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Real
open Manifold (halfLineCoord halfLineMk halfLineMap)

noncomputable section

namespace Sutured

attribute [local instance] boundaryCharts isManifold_boundaryCharts

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : X → F}

/-- The velocity of a map along a curve is a value of its differential. -/
theorem mem_range_mfderiv_of_curve {γ : ℝ → X} {x : X} {v : F}
    (hG : MDifferentiableAt I 𝓘(ℝ, F) G x) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0)
    (hx : γ 0 = x) (h : HasDerivAt (G ∘ γ) v 0) :
    ∃ w, mfderiv I 𝓘(ℝ, F) G x w = v := by
  subst hx
  refine ⟨mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ), ?_⟩
  have hc := mfderiv_comp_apply (x := (0 : ℝ)) hG hγ (1 : ℝ)
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv] at hc
  exact hc.symm.trans (one_smul ℝ v)

/-- A linear map into the plane that takes both unit values is onto. -/
theorem surjective_of_unit_values {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ × ℝ) (h₁ : ∃ w, L w = (1, 0)) (h₂ : ∃ w, L w = (0, 1)) : Surjective L := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact fun v => ⟨v.1 • a + v.2 • b, by
    rw [map_add, map_smul, map_smul, ha, hb]
    ext <;> simp⟩

end Calculus

/-- Twisting a collar by the shift by one is an immersion at the boundary of the collar. -/
theorem injective_mfderiv_twist {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {B : Type} [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] {c : EuclideanHalfSpace 1 × B → M}
    (hcl : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (hinj : Injective c)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t) (hΦ1 : ∀ t, t ≤ 1 → Φ t = t + 1)
    (htw : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (Manifold.collarTwist c Φ))
    (q : EuclideanHalfSpace 1 × B) (hq : halfLineCoord q.1 = 0) :
    Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Manifold.collarTwist c Φ) (c q)) := by
  let S : EuclideanHalfSpace 1 × B → EuclideanHalfSpace 1 × B :=
    Prod.map (halfLineMap Φ) id
  have hS : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ S :=
    (Manifold.contMDiff_halfLineMap Φ.contMDiff.contDiff hnn).prodMap contMDiff_id
  have hX : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun r : EuclideanHalfSpace 1 × B => (halfLineCoord r.1, r.2) :=
    (Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).prodMk contMDiff_snd
  have hSinj : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) S q) := by
    have hd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun r : EuclideanHalfSpace 1 × B => (halfLineCoord r.1 + 1, r.2)) q
        (((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)))).prod
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)))) := by
      have hsnd : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) (Prod.snd : EuclideanHalfSpace 1 × B → B)
          q (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) :=
        hasMFDerivAt_snd q
      have hfst : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 1)
          (Prod.fst : EuclideanHalfSpace 1 × B → EuclideanHalfSpace 1) q
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) :=
        hasMFDerivAt_fst q
      refine HasMFDerivAt.prodMk ?_ hsnd
      exact (hasMFDerivAt_iff_hasFDerivAt.2
        ((hasFDerivAt_id (𝕜 := ℝ) (halfLineCoord q.1)).add_const 1)).comp q
          ((Manifold.hasMFDerivAt_halfLineCoord q.1).comp q hfst)
    have heq : (fun r : EuclideanHalfSpace 1 × B => (halfLineCoord r.1, r.2)) ∘ S =ᶠ[𝓝 q]
        fun r => (halfLineCoord r.1 + 1, r.2) := by
      filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).mem_nhds (show halfLineCoord q.1 < 1 from hq.trans_lt zero_lt_one)]
        with r hr
      have hr' : halfLineCoord r.1 ≤ 1 := le_of_lt hr
      refine Prod.ext ?_ rfl
      show halfLineCoord (halfLineMap Φ r.1) = halfLineCoord r.1 + 1
      rw [Manifold.halfLineCoord_map (hnn _ (Manifold.halfLineCoord_nonneg _)), hΦ1 _ hr']
    have hcomp := mfderiv_comp q ((hX _).mdifferentiableAt (by simp))
      ((hS q).mdifferentiableAt (by simp))
    rw [heq.mfderiv_eq, hd.mfderiv] at hcomp
    refine Injective.of_comp (f := mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun r : EuclideanHalfSpace 1 × B => (halfLineCoord r.1, r.2)) (S q)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hcomp]
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine Prod.ext ?_ h2
    ext j
    rw [Subsingleton.elim j 0]
    exact h1
  have hcomp : Manifold.collarTwist c Φ ∘ c = c ∘ S :=
    funext fun r => Manifold.collarTwist_apply hinj Φ r
  have hc : ∀ r, MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c r := fun r =>
    hcl.mdifferentiable (by simp) r
  have hleft := mfderiv_comp q ((htw _).mdifferentiableAt (by simp)) (hc q)
  rw [hcomp, mfderiv_comp q (hc _) ((hS q).mdifferentiableAt (by simp))] at hleft
  refine Injective.of_comp_right ?_
    ((hcl q).mfderivToContinuousLinearEquiv (by simp)).surjective
  show Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Manifold.collarTwist c Φ) (c q) ∘
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c q)
  intro u v h
  exact hSinj (((hcl (S q)).mfderivToContinuousLinearEquiv (by simp)).injective
    ((DFunLike.congr_fun hleft u).trans (h.trans (DFunLike.congr_fun hleft v).symm)))

namespace SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The map `e` exhibits the piece `P` as a copy of the sutured manifold: it is a smooth embedding
onto the piece that takes the boundary to the edge, the coordinate across each annulus to the
sign and `R±` beyond `±1`. -/
structure IsPieceModel (γ : SuturedManifold o) {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (P : Canon.Sutured.Piece N) (e : M → N) :
    Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ e
  /-- It is an immersion, also at the boundary. -/
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡∂ 3) (𝓡 3) e x)
  /-- It is an embedding. -/
  isEmbedding : Topology.IsEmbedding e
  /-- Its image is the piece. -/
  range_eq : range e = P.side
  /-- The boundary goes to the edge. -/
  image_boundary : e '' (𝓡∂ 3).boundary M = P.edge
  /-- In the collars the sign is the saturated coordinate. -/
  sign_collar : ∀ i p, P.sign (e (γ.collar i p)) = Profile.saturate p.2
  /-- On `R₊` the sign is at least one. -/
  one_le_sign : ∀ x ∈ γ.rPlus, 1 ≤ P.sign (e x)
  /-- On `R₋` the sign is at most minus one. -/
  sign_le_neg_one : ∀ x ∈ γ.rMinus, P.sign (e x) ≤ -1
  /-- Nothing is to be filled. -/
  filled_eq : P.filled = ∅

variable (γ : SuturedManifold o)

/-- Without tori, a boundary point where the coordinate across the annuli is at most one in
absolute value is in an annulus. -/
theorem exists_eq_collarToBoundary_of_abs_le (hT : γ.tori = ∅) {T : (𝓡∂ 3).boundary M → ℝ}
    (hTc : ∀ i p, T (γ.collarToBoundary i p) = Profile.saturate p.2)
    (hTp : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rPlus → 1 ≤ T y)
    (hTm : ∀ y : (𝓡∂ 3).boundary M, (y : M) ∈ γ.rMinus → T y ≤ -1)
    (hT1 : ∀ y, |T y| = 1 → ∃ i z, (y : M) = γ.collar i (z, -1) ∨ (y : M) = γ.collar i (z, 1))
    {y : (𝓡∂ 3).boundary M} (hy : |T y| ≤ 1) :
    ∃ i z t, |t| ≤ 1 ∧ y = γ.collarToBoundary i (z, t) := by
  have hedge : |T y| = 1 → ∃ i z t, |t| ≤ 1 ∧ y = γ.collarToBoundary i (z, t) := fun h => by
    obtain ⟨i, z, h | h⟩ := hT1 y h
    · exact ⟨i, z, -1, by norm_num, Subtype.ext h⟩
    · exact ⟨i, z, 1, by norm_num, Subtype.ext h⟩
  have h := γ.boundary_eq.subset y.2
  rw [hT, union_empty] at h
  rcases h with (h | h) | h
  · exact hedge (le_antisymm hy ((hTp y h).trans (le_abs_self _)))
  · exact hedge (le_antisymm hy (by linarith [hTm y h, neg_abs_le (T y)]))
  · obtain ⟨i, ⟨z, t⟩, ht, hp⟩ := mem_iUnion.1 h
    obtain rfl : y = γ.collarToBoundary i (z, t) := Subtype.ext hp.symm
    rw [hTc] at hy
    rw [Profile.eq_of_abs_saturate_le hy] at hy
    exact ⟨i, z, t, hy, rfl⟩

open Classical in
/-- **The piece of a sutured manifold.**  A connected sutured manifold without tori is a piece,
with nothing to fill, in a connected oriented manifold without boundary; the identification
preserves the orientation in the interior. -/
theorem exists_pieceModel [ConnectedSpace M] (hT : γ.tori = ∅) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o₀ : Manifold.Orientation (𝓡 3) N)
      (P : Canon.Sutured.Piece N) (e : M → N),
      γ.IsPieceModel P e ∧ Nonempty (N ≃ₜ Canon.manifoldInterior 3 M) ∧
        ∀ x, (𝓡∂ 3).IsInteriorPoint x → o.PreservesAt o₀ e x := by
  have hbc : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hcl, hce, hc0, hci⟩ : ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c ∧ Topology.IsOpenEmbedding c ∧
      (∀ y, c (halfLineMk 0, y) = y) ∧
      ∀ t y, 0 < halfLineCoord t → (𝓡∂ 3).IsInteriorPoint (c (t, y)) :=
    Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  obtain ⟨T, -, hTs, -, hTc, -, -, hTp, hTm, hT1, -, -⟩ := γ.exists_boundaryCoordinate hT
  obtain ⟨Φ, hΦm, hΦ1, hΦ3⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  replace hΦ3 : ∀ t, 3 ≤ t → Φ t = t := fun t ht => hΦ3 t (by linarith)
  have hΦ0 : Φ 0 = 1 := by rw [hΦ1 0 zero_le_one, zero_add]
  have hinj : Injective c := hce.injective
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => by linarith [hΦm.monotone ht]
  let tw : M → M := Manifold.collarTwist c Φ
  have htw : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ tw :=
    Manifold.contMDiff_collarTwist hcl hinj Φ.contMDiff.contDiff hnn hΦ3
  have htwc : ∀ q, tw (c q) = c (halfLineMap Φ q.1, q.2) :=
    fun q => Manifold.collarTwist_apply hinj Φ q
  have htw0 : ∀ y : (𝓡∂ 3).boundary M, tw y = c (halfLineMk 1, y) := fun y => by
    conv_lhs => rw [← hc0 y]
    rw [htwc, Manifold.halfLineMap_mk Φ le_rfl, hΦ0]
  have hrtw : range tw = (c '' {q | halfLineCoord q.1 < 1})ᶜ := by
    rw [← hΦ0]
    exact Manifold.range_collarTwist_of_strictMono hinj Φ hΦm (by rw [hΦ0]; exact zero_le_one)
  -- the height and the sign on `M`
  let ρ : ℝ → ℝ := fun X => 1 - smoothTransition (X - 2)
  have hρs : ContDiff ℝ ∞ ρ :=
    contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hρ1 : ∀ {X : ℝ}, X ≤ 2 → ρ X = 1 := fun {X} hX => by
    simp only [ρ, smoothTransition.zero_of_nonpos (x := X - 2) (by linarith), sub_zero]
  have hρ0 : ∀ {X : ℝ}, 3 ≤ X → ρ X = 0 := fun {X} hX => by
    simp only [ρ, smoothTransition.one_of_one_le (x := X - 2) (by linarith), sub_self]
  have hρnn : ∀ X, 0 ≤ ρ X := fun X => sub_nonneg.2 (smoothTransition.le_one _)
  let K : Set (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) :=
    {p | halfLineCoord p ≤ 3} ×ˢ univ
  have hK : IsCompact K := (Manifold.isCompact_halfLineCoord_le 3).prod isCompact_univ
  have hX : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => halfLineCoord q.1 :=
    Manifold.contMDiff_halfLineCoord.comp contMDiff_fst
  let h₀ : M → ℝ := fun w => 1 + extend c
    (fun q => ρ (halfLineCoord q.1) * (halfLineCoord q.1 - 2)) 0 w
  let s₀ : M → ℝ := extend c (fun q => ρ (halfLineCoord q.1) * T q.2) 0
  have hh₀ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h₀ := contMDiff_const.add
    (Manifold.contMDiff_extend_zero hcl hinj
      ((hρs.mul (contDiff_id.sub contDiff_const)).contMDiff.comp hX) hK fun q hq => by
        show ρ _ * _ = 0
        rw [hρ0 (not_le.1 fun h => hq ⟨h, mem_univ _⟩).le, zero_mul])
  have hs₀ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ s₀ :=
    Manifold.contMDiff_extend_zero hcl hinj
      ((hρs.contMDiff.comp hX).mul (hTs.comp contMDiff_snd)) hK fun q hq => by
        show ρ _ * _ = 0
        rw [hρ0 (not_le.1 fun h => hq ⟨h, mem_univ _⟩).le, zero_mul]
  have hh₀c : ∀ q, h₀ (c q) = 1 + ρ (halfLineCoord q.1) * (halfLineCoord q.1 - 2) :=
    fun q => congrArg (1 + ·) (hinj.extend_apply _ _ q)
  have hs₀c : ∀ q, s₀ (c q) = ρ (halfLineCoord q.1) * T q.2 := fun q => hinj.extend_apply _ _ q
  have hh₀o : ∀ w ∉ range c, h₀ w = 1 := fun w hw => by
    show 1 + extend c _ 0 w = 1
    rw [extend_apply' _ _ _ hw, Pi.zero_apply, add_zero]
  have hlow : ∀ q, halfLineCoord q.1 < 1 → h₀ (c q) < 0 := fun q hq => by
    rw [hh₀c, hρ1 (by linarith)]
    linarith
  have hhigh : ∀ q, 1 < halfLineCoord q.1 → 0 < h₀ (c q) := fun q hq => by
    rw [hh₀c]
    rcases le_or_gt (halfLineCoord q.1) 2 with h | h
    · rw [hρ1 h]
      linarith
    · nlinarith [hρnn (halfLineCoord q.1)]
  have hone : ∀ y, h₀ (c (halfLineMk 1, y)) = 0 ∧ s₀ (c (halfLineMk 1, y)) = T y := fun y => by
    rw [hh₀c, hs₀c, Manifold.halfLineCoord_mk_of_nonneg zero_le_one, hρ1 one_le_two]
    norm_num
  have hside : ∀ w, 0 ≤ h₀ w ↔ w ∈ range tw := fun w => by
    rw [hrtw]
    refine ⟨fun h ⟨q, hq, hqw⟩ => absurd h (not_le.2 (hqw ▸ hlow q hq)), fun (h : ¬w ∈ _) => ?_⟩
    by_cases hw : w ∈ range c
    · obtain ⟨q, rfl⟩ := hw
      rcases eq_or_lt_of_le (not_lt.1 fun hq : halfLineCoord q.1 < 1 => h ⟨q, hq, rfl⟩) with hq | hq
      · rw [show q = (halfLineMk 1, q.2) from Prod.ext
          (by rw [hq, Manifold.halfLineMk_coord]) rfl, (hone q.2).1]
      · exact (hhigh q hq).le
    · rw [hh₀o w hw]
      exact zero_le_one
  have hedge : ∀ w, h₀ w = 0 ↔ ∃ y : (𝓡∂ 3).boundary M, w = c (halfLineMk 1, y) := fun w => by
    refine ⟨fun h => ?_, fun ⟨y, hy⟩ => hy ▸ (hone y).1⟩
    by_cases hw : w ∈ range c
    · obtain ⟨q, rfl⟩ := hw
      refine ⟨q.2, congrArg c (Prod.ext ?_ rfl)⟩
      rcases lt_trichotomy (halfLineCoord q.1) 1 with hq | hq | hq
      · exact absurd h (hlow q hq).ne
      · show q.1 = halfLineMk 1
        rw [← hq, Manifold.halfLineMk_coord]
      · exact absurd h (hhigh q hq).ne'
    · exact absurd h (by rw [hh₀o w hw]; exact one_ne_zero)
  have hint : ∀ w, 0 ≤ h₀ w → (𝓡∂ 3).IsInteriorPoint w := fun w h => by
    refine ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun hb => ?_
    refine absurd h (not_le.2 ?_)
    rw [show w = c (halfLineMk 0, ⟨w, hb⟩) from (hc0 ⟨w, hb⟩).symm]
    exact hlow _ (by rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; exact zero_lt_one)
  -- the interior
  obtain ⟨N, _, _, _, _, o₁, ι, hι, hιe, hιr, hιo⟩ :=
    Canon.exists_interiorModel_of_equiv (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      o.toOther
  have hιd : ∀ n, MDifferentiableAt (𝓡 3) (𝓡∂ 3) ι n := fun n => hι.mdifferentiable (by simp) n
  have hmem : ∀ x, tw x ∈ range ι := fun x => by
    rw [hιr]
    exact hint _ ((hside _).2 (mem_range_self x))
  choose e he using hmem
  have heq : ι ∘ e = tw := funext he
  have hes : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ e :=
    Canon.contMDiff_of_comp_isOpenEmbedding hι hιe (heq ▸ htw)
  have hed : ∀ x, MDifferentiableAt (𝓡∂ 3) (𝓡 3) e x := fun x =>
    (hes x).mdifferentiableAt (by simp)
  have heinj : Injective e := fun a b h =>
    Manifold.injective_collarTwist hinj hnn hΦm.injective.injOn
      (show tw a = tw b by rw [← he, ← he, h])
  have hemb : Topology.IsEmbedding e := (hes.continuous.isClosedEmbedding heinj).isEmbedding
  have hrange : range e = {n | 0 ≤ h₀ (ι n)} := by
    ext n
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨x, rfl⟩
      exact (hside _).2 ⟨x, (he x).symm⟩
    · obtain ⟨x, hx⟩ := (hside _).1 h
      exact ⟨x, hιe.injective ((he x).trans hx)⟩
  -- the two curves at the edge
  have hmk : ∀ u : ℝ, -1 < u → halfLineCoord (halfLineMk (1 + u)) = 1 + u :=
    fun u hu => Manifold.halfLineCoord_mk_of_nonneg (by linarith)
  have hline : ∀ y : (𝓡∂ 3).boundary M, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun u : ℝ => c (halfLineMk (1 + u), y)) 0 := fun y => by
    refine MDifferentiableAt.comp (I' := (𝓡∂ 1).prod (𝓡 2)) (f := fun u : ℝ =>
      ((halfLineMk (1 + u), y) : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M)) (0 : ℝ)
      (hcl.mdifferentiable (by simp) _) ?_
    refine MDifferentiableAt.prodMk ?_ mdifferentiableAt_const
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    rw [Manifold.contMDiffAt_iff_halfLineCoord_comp]
    refine ContMDiffAt.congr_of_eventuallyEq
      (((contDiff_const (c := (1 : ℝ))).add contDiff_id).contMDiff (0 : ℝ)) ?_
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
    exact hmk u hu
  have hline0 : ∀ y : (𝓡∂ 3).boundary M, c (halfLineMk (1 + 0), y) = c (halfLineMk 1, y) :=
    fun y => by rw [add_zero]
  have hregular : ∀ n, h₀ (ι n) = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (h₀ ∘ ι) n ≠ 0 := by
    intro n hn hzero
    obtain ⟨y, hy⟩ := (hedge _).1 hn
    obtain ⟨w, hw⟩ := mem_range_mfderiv_of_curve (G := h₀)
      ((hh₀ (ι n)).mdifferentiableAt (by simp)) (hline y) ((hline0 y).trans hy.symm) (v := 1) (by
        refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with u hu
        show h₀ (c _) = u
        rw [hh₀c, hmk u hu.1, hρ1 (by linarith [hu.2])]
        ring)
    obtain ⟨v, hv⟩ := (hι.mfderivToContinuousLinearEquiv (by simp) n).surjective w
    have hchain := mfderiv_comp_apply n ((hh₀ (ι n)).mdifferentiableAt (by simp)) (hιd n) v
    rw [hzero, show mfderiv (𝓡 3) (𝓡∂ 3) ι n v = w from hv, hw] at hchain
    exact (zero_ne_one (α := ℝ)) hchain
  have htrans : ∀ n, h₀ (ι n) = 0 → |s₀ (ι n)| ≤ 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun m => (h₀ (ι m), s₀ (ι m))) n) := by
    intro n hn hs
    obtain ⟨y, hy⟩ := (hedge _).1 hn
    rw [hy, (hone y).2] at hs
    obtain ⟨i, z, t, ht, rfl⟩ :=
      γ.exists_eq_collarToBoundary_of_abs_le hT hTc hTp hTm hT1 hs
    let G : M → ℝ × ℝ := fun w => (h₀ w, s₀ w)
    have hG : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) G (ι n) :=
      ((hh₀.prodMk_space hs₀) (ι n)).mdifferentiableAt (by simp)
    have hsurj : Surjective (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) G (ι n)) := by
      refine surjective_of_unit_values
        (V := EuclideanSpace ℝ (Fin 3)) (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × ℝ) G (ι n)).toLinearMap
        (mem_range_mfderiv_of_curve hG (hline _) ((hline0 _).trans hy.symm) ?_)
        (mem_range_mfderiv_of_curve (γ := fun u : ℝ =>
          c (halfLineMk 1, γ.collarToBoundary i (z, t + u))) hG ?_
          (by rw [add_zero]; exact hy.symm) ?_)
      · have hd : HasDerivAt (fun u : ℝ => (u, T (γ.collarToBoundary i (z, t))))
            ((1, 0) : ℝ × ℝ) 0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with u hu
        show (h₀ (c _), s₀ (c _)) = _
        rw [hh₀c, hs₀c, hmk u hu.1, hρ1 (by linarith [hu.2])]
        exact Prod.ext (by ring) (one_mul _)
      · refine MDifferentiableAt.comp (I' := (𝓡∂ 1).prod (𝓡 2)) (f := fun u : ℝ =>
          ((halfLineMk 1, γ.collarToBoundary i (z, t + u)) :
            EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M)) (0 : ℝ)
          (hcl.mdifferentiable (by simp) _) (mdifferentiableAt_const.prodMk ?_)
        refine MDifferentiableAt.comp (I' := (𝓡 1).prod 𝓘(ℝ, ℝ)) (f := fun u : ℝ =>
          ((z, t + u) : Circle × ℝ)) (0 : ℝ)
          ((γ.contMDiff_collarToBoundary i _).mdifferentiableAt (by simp)) ?_
        exact mdifferentiableAt_const.prodMk
          (mdifferentiableAt_iff_differentiableAt.2 ((differentiableAt_id).const_add t))
      · have hd : HasDerivAt (fun u : ℝ => ((0 : ℝ), t + u)) ((0, 1) : ℝ × ℝ) 0 :=
          (hasDerivAt_const _ _).prodMk ((hasDerivAt_id (0 : ℝ)).const_add t)
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num) one_half_pos] with u hu
        show (h₀ (c _), s₀ (c _)) = _
        rw [(hone _).1, (hone _).2, hTc, Profile.saturate_of_abs_le (abs_le.2
          ⟨by linarith [(abs_le.1 ht).1, hu.1], by linarith [(abs_le.1 ht).2, hu.2]⟩)]
    rw [show (fun m => (h₀ (ι m), s₀ (ι m))) = G ∘ ι from rfl, mfderiv_comp n hG (hιd n)]
    exact hsurj.comp (hι.mfderivToContinuousLinearEquiv (by simp) n).surjective
  have hconn : ConnectedSpace N := by
    have hne : Nonempty N := ‹ConnectedSpace M›.toNonempty.map e
    refine { toNonempty := hne, isPreconnected_univ := ?_ }
    obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
    refine isPreconnected_of_forall (e x₀) fun n _ => ?_
    by_cases hn : n ∈ range e
    · exact ⟨range e, subset_univ _, mem_range_self _, hn, isPreconnected_range hes.continuous⟩
    rw [hrange, mem_ofPred_eq, hside, hrtw, notMem_compl_iff] at hn
    obtain ⟨⟨p, y⟩, hp, hpn⟩ := hn
    let L : Set (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) :=
      (fun r : ℝ => (halfLineMk r, y)) '' Icc (halfLineCoord p) 1
    have hL : IsPreconnected L := isPreconnected_Icc.image _
      (Manifold.continuous_halfLineMk.prodMk continuous_const).continuousOn
    have hpos : 0 < halfLineCoord p := by
      refine lt_of_le_of_ne (Manifold.halfLineCoord_nonneg p) fun h => ?_
      have hb : (𝓡∂ 3).IsBoundaryPoint (ι n) := by
        rw [← hpn, show p = halfLineMk 0 by rw [h, Manifold.halfLineMk_coord], hc0]
        exact y.2
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (ι n)).1
        (hιr.subset (mem_range_self n)) hb
    have hsub : c '' L ⊆ range ι := by
      rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      rw [hιr]
      exact hci _ _ (by
        rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith [hr.1])]
        linarith [hr.1])
    have hpre : IsPreconnected (ι ⁻¹' (c '' L)) := by
      rw [← hιe.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
      exact hL.image _ hce.continuous.continuousOn
    refine ⟨ι ⁻¹' (c '' L) ∪ range e, subset_univ _, Or.inr (mem_range_self _),
      Or.inl ⟨(p, y), ⟨halfLineCoord p, ⟨le_rfl, le_of_lt hp⟩,
        Prod.ext (Manifold.halfLineMk_coord p) rfl⟩, hpn⟩, ?_⟩
    refine IsPreconnected.union (e y) ?_ (mem_range_self _) hpre
      (isPreconnected_range hes.continuous)
    exact ⟨(halfLineMk 1, y), ⟨1, ⟨le_of_lt hp, le_rfl⟩, rfl⟩, (htw0 y).symm.trans (he y).symm⟩
  have hsc : SecondCountableTopology M :=
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let P : Canon.Sutured.Piece N :=
    { height := h₀ ∘ ι
      sign := s₀ ∘ ι
      filled := ∅
      isCompactSide :=
        { contMDiff := hh₀.comp hι.contMDiff
          regular := hregular
          isCompact := by
            show IsCompact {n | 0 ≤ h₀ (ι n)}
            rw [← hrange]
            exact isCompact_range hes.continuous }
      contMDiff_sign := hs₀.comp hι.contMDiff
      transverse := htrans
      isConnected := by
        show IsConnected {n | 0 ≤ h₀ (ι n)}
        rw [← hrange]
        exact isConnected_range hes.continuous
      filled_subset := empty_subset _
      filled_components := fun x hx => hx.elim }
  have hsign : ∀ y : (𝓡∂ 3).boundary M, P.sign (e y) = T y := fun y => by
    show s₀ (ι (e y)) = T y
    rw [he, htw0, (hone y).2]
  refine ⟨N, inferInstance, inferInstance, hιe.toIsEmbedding.secondCountableTopology, hconn,
    inferInstance, inferInstance, Manifold.Orientation.ofOther o₁, P, e,
    { contMDiff := hes
      injective_mfderiv := fun x => ?_
      isEmbedding := hemb
      range_eq := hrange
      image_boundary := ?_
      sign_collar := fun i p => (hsign (γ.collarToBoundary i p)).trans (hTc i p)
      one_le_sign := fun x hx => ?_
      sign_le_neg_one := fun x hx => ?_
      filled_eq := rfl },
    ⟨hιe.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩, fun x hx => ?_⟩
  · have hi : Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) tw x) := by
      by_cases hx : x ∈ c '' {q | halfLineCoord q.1 = 0}
      · obtain ⟨q, hq, rfl⟩ := hx
        exact injective_mfderiv_twist hcl hinj Φ hnn hΦ1 htw q hq
      · exact ((Manifold.isLocalDiffeomorphAt_collarTwist_of_notMem_zero hcl hinj Φ hΦm
          (by rw [hΦ0]; exact zero_le_one) hΦ3 hx).mfderivToContinuousLinearEquiv
            (by simp)).injective
    rw [← heq, mfderiv_comp x (hιd _) (hed x)] at hi
    exact Injective.of_comp hi
  · ext n
    constructor
    · rintro ⟨x, hx, rfl⟩
      show h₀ (ι (e x)) = 0
      rw [he, htw0 ⟨x, hx⟩, (hone _).1]
    · intro hn
      obtain ⟨y, hy⟩ := (hedge _).1 (show h₀ (ι n) = 0 from hn)
      exact ⟨y, y.2, hιe.injective ((he y).trans ((htw0 y).trans hy.symm))⟩
  · rw [hsign ⟨x, γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx)))⟩]
    exact hTp _ hx
  · rw [hsign ⟨x, γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx)))⟩]
    exact hTm _ hx
  · rw [hιr, ← compl_compl (Canon.manifoldInterior 3 M), ← ModelWithCorners.compl_boundary,
      ← Canon.manifoldBoundary_eq_boundary]
    rfl
  · have hnot : x ∉ c '' {q | halfLineCoord q.1 = 0} := by
      rintro ⟨⟨p, y⟩, hp, rfl⟩
      refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx ?_
      rw [show p = halfLineMk 0 by rw [← Manifold.halfLineMk_coord p, show _ = (0 : ℝ) from hp],
        hc0]
      exact y.2
    have htwo := Manifold.Orientation.preservesAt_collarTwist_of_notMem_zero o hcl hinj Φ hΦm
      (by rw [hΦ0]; exact zero_le_one) hΦ3 hnot
    refine Manifold.Orientation.PreservesAt.of_comp_left
      (((Manifold.Orientation.ofOther o₁).preserves_toOther_iff o ι).1 hιo (e x)) ?_
      (hιd _) (hed x)
    rw [heq]
    exact htwo

end SuturedManifold

end Sutured
