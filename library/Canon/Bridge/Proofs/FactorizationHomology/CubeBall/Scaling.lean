import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Ball
import Canon.Lemmas.FactorizationHomology.FramedEmbedding
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Open parts of `ℝ^n` as pieces equivalent to the cube

An open part of `ℝ^n` with its standard framing that is mapped into itself by the homotheties
with factor at most one, lies in the cube and contains a smaller cube is equivalent to the piece
of one cube: there are framed embeddings both ways whose composites are joined to the identities
by paths of framed embeddings.  The open unit ball is such a part.

## Main definitions and results

* `FactorizationHomology.linPart W hW`: the part of `ℝ^n` over an open set `W`.
* `FactorizationHomology.Emb1.ofRectOn`: a rectilinear map as a framed embedding between parts
  of `ℝ^n`, with its path of diagonal matrices.
* `FactorizationHomology.Emb1.joined_cubeToPart`: a scalable part is equivalent to the cube.
* `FactorizationHomology.Emb1.cubeToBall`, with `joined_cubeToBall` and `exists_ball_equiv_cube`:
  the cube shrunk into the ball is an equivalence.
-/

open Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {W W' : Set (Inf n)} {hW : IsOpen W} {hW' : IsOpen W'}

/-- The part of `ℝ^n`, at the origin of `ℝ^∞` and with its standard framing, over an open set. -/
abbrev linPart (W : Set (Inf n)) (hW : IsOpen W) : FramedManifold n :=
  (FramedManifold.lin (1 : GLn n)).restrict W hW

/-- The points of a part of `ℝ^n` are the points of `ℝ^n` in the open set. -/
theorem mem_support_linPart_iff {y : Inf n} :
    y ∈ (linPart W hW).support ↔ y.1 = 0 ∧ y ∈ W :=
  (FramedManifold.mem_support_restrict_iff _ hW y).trans
    (and_congr_left' FrGraph.mem_support_lin_iff)

/-- A rectilinear map sends `W` into `W'`. -/
def RectMap.MapsPart (ρ : RectMap n) (W W' : Set (Inf n)) : Prop :=
  ∀ x : Fin n → ℝ, ((0 : ℕ → ℝ), x) ∈ W → ((0 : ℕ → ℝ), ρ.affine x) ∈ W'

/-- A rectilinear map between parts of `ℝ^n`, on their points. -/
def partMap (ρ : RectMap n) (h : ρ.MapsPart W W') :
    C((linPart W hW).support, (linPart W' hW').support) where
  toFun p := ⟨(0, ρ.affine p.1.2), mem_support_linPart_iff.2 ⟨rfl, h p.1.2 (by
    obtain ⟨h0, hp⟩ := mem_support_linPart_iff.1 p.2
    rwa [← h0])⟩⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk
    (ρ.affineHomeomorph.continuous.comp (continuous_snd.comp continuous_subtype_val))) _

/-- The path of diagonal matrices of a rectilinear map on a part of `ℝ^n`. -/
def partPath (ρ : RectMap n) : C((linPart W hW).support × I, GLn n) where
  toFun p := ρ.twist p.2
  continuous_toFun := RectMap.continuous_twist.comp
    (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))

/-- The coordinates in `ℝ^n` embed a part of `ℝ^n` as an open set. -/
theorem isOpenEmbedding_linPart_snd :
    IsOpenEmbedding fun p : (linPart W hW).support => (p : Inf n).2 := by
  let S : Set (Fin n → ℝ) := (fun x => ((0 : ℕ → ℝ), x)) ⁻¹' W
  have hS : IsOpen S := hW.preimage (continuous_const.prodMk continuous_id)
  have hmem : ∀ p : (linPart W hW).support, (p : Inf n).2 ∈ S := fun p => by
    obtain ⟨h0, hp⟩ := mem_support_linPart_iff.1 p.2
    change ((0 : ℕ → ℝ), p.1.2) ∈ W
    rwa [← h0]
  have hmem' : ∀ x : S, ((0 : ℕ → ℝ), (x : Fin n → ℝ)) ∈ (linPart W hW).support := fun x =>
    mem_support_linPart_iff.2 ⟨rfl, x.2⟩
  let e : (linPart W hW).support ≃ₜ S :=
    { toFun := fun p => ⟨p.1.2, hmem p⟩
      invFun := fun x => ⟨(0, x.1), hmem' x⟩
      left_inv := fun p => Subtype.ext (Prod.ext (mem_support_linPart_iff.1 p.2).1.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk hmem
      continuous_invFun := (continuous_const.prodMk continuous_subtype_val).subtype_mk hmem' }
  exact hS.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- A rectilinear map between parts of `ℝ^n` is an open embedding. -/
theorem isOpenEmbedding_partMap (ρ : RectMap n) (h : ρ.MapsPart W W') :
    IsOpenEmbedding (partMap ρ h : C((linPart W hW).support, (linPart W' hW').support)) :=
  IsOpenEmbedding.of_comp (g := fun p : (linPart W' hW').support => (p : Inf n).2) _
    isOpenEmbedding_linPart_snd
    (ρ.affineHomeomorph.isOpenEmbedding.comp isOpenEmbedding_linPart_snd)

/-- A rectilinear map between parts of `ℝ^n` is a framed embedding with its path. -/
theorem isEmb1_partMap (ρ : RectMap n) (h : ρ.MapsPart W W') :
    IsEmb1 (Sum.inr (linPart W hW)) (Sum.inr (linPart W' hW')) (partMap ρ h) (partPath ρ) := by
  refine ⟨isOpenEmbedding_partMap ρ h, fun _ => RectMap.twist_zero ρ, fun r U f g hU hf hg => ?_⟩
  have hd : ∀ y ∈ U, HasFDerivAt (fun y => ((0 : Fin 0 → ℝ), ρ.affine (f y).2))
      ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod ((RectMap.diagCLM ρ.scale).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y)))) y := fun y hy =>
    (hasFDerivAt_const _ y).prodMk ((ρ.hasFDerivAt_affine _).comp y
      ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.snd)
  refine ⟨0, fun y => (0, ρ.affine (f y).2), contDiffOn_const.prodMk
    ((contDiff_snd.comp (contDiff_linChart ρ)).comp_contDiffOn hf.snd),
    fun y => ⟨?_, fun v w hw => ?_⟩⟩
  · rw [toInf_zero]
    change ((0 : ℕ → ℝ), ρ.affine ((g y : Inf n)).2) = _
    rw [show ((g y : Inf n)).2 = (f y).2 from congrArg Prod.snd (hg y)]
  · rw [(hd y y.2).fderiv, toInf_zero]
    have hv : w = (fderiv ℝ f y v).2 := hw.1.2.2
    refine ⟨⟨rfl, rfl, ?_⟩, ((mem_support_linPart_iff (hW := hW')).1 (partMap ρ h (g y)).2).2⟩
    change ((partPath ρ (g y, 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w =
      RectMap.diagCLM ρ.scale (fderiv ℝ f y v).2
    rw [hv]
    exact funext fun i => RectMap.twist_apply_one ρ _ i

namespace Emb1

/-- A rectilinear map as a framed embedding between parts of `ℝ^n`. -/
def ofRectOn (ρ : RectMap n) (h : ρ.MapsPart W W') :
    Emb1 (Sum.inr (linPart W hW) : Piece n) (Sum.inr (linPart W' hW')) :=
  ⟨(partMap ρ h, partPath ρ), isEmb1_partMap ρ h⟩

/-- The embedding of the identity rectilinear map is the identity. -/
theorem ofRectOn_one (h : (RectMap.one : RectMap n).MapsPart W W) :
    (ofRectOn RectMap.one h : Emb1 (Sum.inr (linPart W hW) : Piece n) _) = Emb1.id _ :=
  Emb1.ext (ContinuousMap.ext fun p => Subtype.ext (Prod.ext
      (mem_support_linPart_iff.1 p.2).1.symm (funext fun i => by
        change (RectMap.one : RectMap n).scale i * p.1.2 i + (RectMap.one : RectMap n).shift i = _
        simp [RectMap.one, RectMap.scale, RectMap.shift])))
    (ContinuousMap.ext fun _ => RectMap.twist_one _)

/-- Equal rectilinear maps give equal embeddings. -/
theorem ofRectOn_congr {ρ τ : RectMap n} (e : ρ = τ) (h : ρ.MapsPart W W')
    (h' : τ.MapsPart W W') :
    ofRectOn (hW := hW) (hW' := hW') ρ h = ofRectOn (hW := hW) (hW' := hW') τ h' := by
  subst e
  rfl

/-- The embedding of a rectilinear map depends continuously on it. -/
theorem continuous_ofRectOn {T : Type*} [TopologicalSpace T] {ρ : T → RectMap n}
    (hρ : Continuous ρ) (h : ∀ t, (ρ t).MapsPart W W') :
    Continuous fun t => ofRectOn (hW := hW) (hW' := hW') (ρ t) (h t) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.subtype_mk ?_ _)
    refine continuous_const.prodMk (continuous_pi fun i => ?_)
    have h1 : Continuous fun q : T × (linPart W hW).support => (ρ q.1).1 :=
      continuous_subtype_val.comp (hρ.comp continuous_fst)
    exact (((continuous_apply i).comp (continuous_fst.comp h1)).mul
      ((continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp
        continuous_snd)))).add ((continuous_apply i).comp (continuous_snd.comp h1))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact RectMap.continuous_twist.comp
      ((hρ.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-- The inclusion of a part in the cube, followed by the cube as a piece of one cube. -/
def partToCube (h : (RectMap.one : RectMap n).MapsPart W {y | y.2 ∈ Cube n}) :
    Emb1 (Sum.inr (linPart W hW) : Piece n) (Sum.inl 1) :=
  (Emb1.manifoldToCube n).comp (ofRectOn RectMap.one h)

/-- The piece of one cube, sent into a part by a rectilinear map. -/
def cubeToPart (ρ : RectMap n) (h : ρ.MapsPart {y | y.2 ∈ Cube n} W) :
    Emb1 (Sum.inl 1 : Piece n) (Sum.inr (linPart W hW)) :=
  (ofRectOn ρ h).comp (Emb1.cubeToManifold n)

/-- If the homotheties with factor at most one map a part in the cube into itself, the homothety
that sends the cube into it is inverted up to paths by the inclusion. -/
theorem joined_cubeToPart
    (hstar : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ x : Fin n → ℝ, ((0 : ℕ → ℝ), x) ∈ W →
      ((0 : ℕ → ℝ), s • x) ∈ W)
    (hone : (RectMap.one : RectMap n).MapsPart W {y | y.2 ∈ Cube n}) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1)
    (hρ : (RectMap.homothety c 0 hc0 (by simpa using hc1) : RectMap n).MapsPart
      {y | y.2 ∈ Cube n} W) :
    Joined ((cubeToPart (hW := hW) _ hρ).comp (partToCube hone)) (Emb1.id _) ∧
      Joined ((partToCube hone).comp (cubeToPart (hW := hW) _ hρ)) (Emb1.id _) := by
  let ρ : RectMap n := RectMap.homothety c 0 hc0 (by simpa using hc1)
  constructor
  · have hl : ∀ t : I, (RectMap.lerp ρ RectMap.one t).MapsPart W W := by
      intro t x hx
      have h : (RectMap.lerp ρ RectMap.one t).affine x = ((1 - (t : ℝ)) * c + t) • x :=
        funext fun i => by
          simp [ρ, RectMap.affine, RectMap.lerp, RectMap.one, RectMap.homothety, RectMap.scale,
            RectMap.shift]
      rw [h]
      refine hstar _ ?_ ?_ x hx
      · rcases eq_or_lt_of_le t.2.2 with ht | ht
        · rw [ht]; simp
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht) hc0) t.2.1
      · nlinarith [mul_le_mul_of_nonneg_left hc1 (sub_nonneg.2 t.2.2)]
    have e : (cubeToPart (hW := hW) ρ hρ).comp (partToCube (hW := hW) hone) =
        ofRectOn (hW := hW) (hW' := hW) _ (hl 0) := by
      refine Emb1.ext (ContinuousMap.ext fun p => Subtype.ext (Prod.ext rfl (funext fun i => ?_)))
        (ContinuousMap.ext fun p => ?_)
      · change ρ.affine ((RectMap.one : RectMap n).affine p.1.2) i =
          (RectMap.lerp ρ RectMap.one 0).affine p.1.2 i
        rw [RectMap.lerp_zero]
        simp [RectMap.affine, RectMap.one, RectMap.scale, RectMap.shift]
      · change (ρ.twist (p.2 : ℝ) * 1) * (1 * (RectMap.one : RectMap n).twist (p.2 : ℝ)) =
          (RectMap.lerp ρ RectMap.one 0).twist (p.2 : ℝ)
        rw [RectMap.twist_one, RectMap.lerp_zero, mul_one, mul_one, mul_one]
    have e1 : ofRectOn (hW := hW) (hW' := hW) _ (hl 1) = Emb1.id _ :=
      (ofRectOn_congr (RectMap.lerp_one ρ RectMap.one) (hl 1)
        (RectMap.lerp_one ρ RectMap.one ▸ hl 1)).trans (ofRectOn_one _)
    rw [e, ← e1]
    exact ⟨⟨⟨fun t => ofRectOn (hW := hW) (hW' := hW) _ (hl t),
      continuous_ofRectOn (RectMap.continuous_lerp ρ _) hl⟩, rfl, rfl⟩⟩
  · have e : (partToCube hone).comp (cubeToPart (hW := hW) ρ hρ) = Emb1.ofRect ρ := by
      refine Emb1.ext (ContinuousMap.ext fun p => Prod.ext (Subsingleton.elim _ _)
        (Subtype.ext (funext fun i => ?_))) (ContinuousMap.ext fun p => ?_)
      · change (RectMap.one : RectMap n).affine (ρ.affine p.2.1) i = ρ.affine p.2.1 i
        simp [RectMap.affine, RectMap.one, RectMap.scale, RectMap.shift]
      · change (1 * (RectMap.one : RectMap n).twist (p.2 : ℝ)) * (ρ.twist (p.2 : ℝ) * 1) = _
        rw [RectMap.twist_one, one_mul, one_mul, mul_one]
        rfl
    rw [e, ← Emb1.ofRect_one]
    exact Joined.map ⟨⟨⟨RectMap.lerp ρ RectMap.one, RectMap.continuous_lerp _ _⟩,
      RectMap.lerp_zero _ _, RectMap.lerp_one _ _⟩⟩ Emb1.continuous_ofRect

/-- The inclusion of the ball in the cube. -/
theorem mapsPart_one_ball (n : ℕ) :
    (RectMap.one : RectMap n).MapsPart {y | y.2 ∈ flatBall n} {y | y.2 ∈ Cube n} := fun x hx => by
  rw [Set.mem_ofPred_eq, RectMap.affine_one]
  have hx : ‖WithLp.toLp 2 x‖ < 1 := mem_ball_zero_iff.1 hx
  exact fun i => (PiLp.norm_apply_le (WithLp.toLp 2 x) i).trans_lt hx

/-- The homothety with factor `1 / (n + 1)`. -/
def shrink (n : ℕ) : RectMap n :=
  RectMap.homothety ((n : ℝ) + 1)⁻¹ 0 (by positivity)
    (by simpa using inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))

/-- The homothety with factor `1 / (n + 1)` sends the cube into the ball. -/
theorem mapsPart_shrink (n : ℕ) :
    (shrink n).MapsPart {y | y.2 ∈ Cube n} {y | y.2 ∈ flatBall n} := fun x hx => by
  have h : (shrink n).affine x = ((n : ℝ) + 1)⁻¹ • x := funext fun i => by
    simp [shrink, RectMap.affine, RectMap.homothety, RectMap.scale, RectMap.shift]
  rw [Set.mem_ofPred_eq, h]
  refine (mem_ball_zero_iff (E := EuclideanSpace ℝ (Fin n))).2 ?_
  change ‖WithLp.toLp 2 (((n : ℝ) + 1)⁻¹ • x)‖ < 1
  rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ (by positivity), mul_one, EuclideanSpace.norm_eq,
    Real.sqrt_lt' (by positivity)]
  refine lt_of_le_of_lt (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun i _ => ?_) ?_
  · simpa using pow_le_one₀ (n := 2) (abs_nonneg _) ((hx i).le : |x i| ≤ 1)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- The cube shrunk into the ball. -/
def cubeToBall (n : ℕ) : Emb1 (Sum.inl 1 : Piece n) (Sum.inr (FramedManifold.ball n)) :=
  cubeToPart (shrink n) (mapsPart_shrink n)

/-- The cube shrunk into the ball is inverted up to paths by the inclusion of the ball. -/
theorem joined_cubeToBall (n : ℕ) :
    Joined ((cubeToBall n).comp (partToCube (mapsPart_one_ball n))) (Emb1.id _) ∧
      Joined ((partToCube (mapsPart_one_ball n)).comp (cubeToBall n)) (Emb1.id _) := by
  refine joined_cubeToPart (fun s hs hs1 x hx => ?_) (mapsPart_one_ball n)
    (c := ((n : ℝ) + 1)⁻¹) _ (inv_le_one_of_one_le₀ (by simp)) (mapsPart_shrink n)
  have hx : ‖WithLp.toLp 2 x‖ < 1 := mem_ball_zero_iff.1 hx
  refine (mem_ball_zero_iff (E := EuclideanSpace ℝ (Fin n))).2 ?_
  change ‖WithLp.toLp 2 (s • x)‖ < 1
  rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hs.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans_lt hx

/-- The open unit ball is equivalent to the piece of one cube. -/
theorem exists_ball_equiv_cube (n : ℕ) :
    ∃ (f : Emb1 (Sum.inr (FramedManifold.ball n) : Piece n) (Sum.inl 1))
      (g : Emb1 (Sum.inl 1 : Piece n) (Sum.inr (FramedManifold.ball n))),
      Joined (g.comp f) (Emb1.id _) ∧ Joined (f.comp g) (Emb1.id _) :=
  ⟨partToCube (mapsPart_one_ball n), cubeToBall n, joined_cubeToBall n⟩

end Emb1

end FactorizationHomology
