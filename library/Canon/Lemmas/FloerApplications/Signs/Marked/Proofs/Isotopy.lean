/-
Lemmas only: isotopic marked diagrams are joined by triangles, from small translates and small
fingers.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Chain
import Canon.Lemmas.FloerApplications.Signs.Marked.CircleIsotopy
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance
import Canon.Lemmas.FloerAnalysis.ISO.Segment
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.JoinedByTriangles
import Canon.Lemmas.FloerAnalysis.BP.LiftMoves.Core
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance.Basic

/-!
# Isotopies and triangles

An isotopy of both families is, up to a diffeomorphism, an isotopy of the upper one: the ambient
isotopy that carries the lower circles is composed with the identification.  An isotopy of the
upper circles against fixed lower ones is a chain of small translates and small fingers.  Every
diagram along it is isotopic to the last, so rigid, and the ends are joined by triangles once the
ends of one small translate and of one small finger are.

## Main results

* `FarFloer.Signs.HasJoinedTranslates`, `FarFloer.Signs.HasJoinedFingers`: the two steps.
* `FarFloer.Signs.areJoinedByTriangles_of_isIsotopic`: the isotopies.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Isotopy
  Manifold3 PointedDiagram FurtherNotions.SignedKnotFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FarFloer.Signs

/-- A small translate of the upper circles by the sine in bands off the marked points is joined to
the diagram by triangles. -/
def HasJoinedTranslates : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface), IsRigid D z →
    ∀ G : Fin D.d → ℝ × ℝ → D.Surface, IsBandFamily (range D.w ∪ ↑z) G →
      (∀ i, range (D.upper i) = range fun u => G i (u, 0)) →
      (∀ i j σ u, Real.sin u = 0 → D.lower j (Circle.exp σ) ≠ G i (u, 0)) →
      ∀ᶠ c in 𝓝[≠] (0 : ℝ), ∀ (Y : Fin D.d → Circle → D.Surface) (hY : IsDiagramFamily D Y)
        (hx : CurveFamily.Crosses D.lower Y),
        (∀ i, range (Y i) = range (bandGraph G (fun _ => Real.sin) c i)) →
        IsRigid (withCircles (isDiagramFamily_lower D) hY hx) z →
          AreJoinedByTriangles ⟨D, z⟩ ⟨withCircles (isDiagramFamily_lower D) hY hx, z⟩

/-- The two sides of a small finger at a tangency of bands off the marked points with the lower
circles are joined by triangles. -/
def HasJoinedFingers : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface), IsRigid D z →
    ∀ (G : Fin D.d → ℝ × ℝ → D.Surface) (a : ℝ) (i₀ : Fin D.d) (u₀ : ℝ)
      (q : ℝ → ℝ) (ρ : ℝ), IsBandFamily (range D.w ∪ ↑z) G →
      IsTangencyAt G (fun _ u => a * Real.sin u) (fun j => D.lower j ∘ Circle.exp) i₀ u₀ q ρ →
      ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (X Y : Fin D.d → Circle → D.Surface) (hX : IsDiagramFamily D X)
        (hY : IsDiagramFamily D Y) (hxX : CurveFamily.Crosses D.lower X)
        (hxY : CurveFamily.Crosses D.lower Y),
        (∀ i, range (X i) = range (bandGraph G (fun _ u => a * Real.sin u) (-c) i)) →
        (∀ i, range (Y i) = range (bandGraph G (fun _ u => a * Real.sin u) c i)) →
        IsRigid (withCircles (isDiagramFamily_lower D) hX hxX) z →
        IsRigid (withCircles (isDiagramFamily_lower D) hY hxY) z →
          AreJoinedByTriangles ⟨withCircles (isDiagramFamily_lower D) hX hxX, z⟩
            ⟨withCircles (isDiagramFamily_lower D) hY hxY, z⟩

section Circles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {A : Set S}

/-- An isotopy whose first family is numbered by an equal number. -/
theorem isSmoothCircleIsotopy_cast_left {m k : ℕ} {γ : Fin n → Circle → S}
    {γ' : Fin m → Circle → S} (h : IsSmoothCircleIsotopy A γ γ') (hkn : k = n) :
    IsSmoothCircleIsotopy A (fun i => γ (Fin.cast hkn i)) γ' := by
  subst hkn
  simpa using h

/-- An isotopy depends on its last family only through the set of its circles. -/
theorem isSmoothCircleIsotopy_range_eq_right {m : ℕ} {γ : Fin n → Circle → S}
    {γ' γ'' : Fin m → Circle → S} (h : IsSmoothCircleIsotopy A γ γ')
    (hr : range (range ∘ γ') = range (range ∘ γ'')) : IsSmoothCircleIsotopy A γ γ'' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨F, hF, h0, h1.trans hr, ht⟩

variable [RiemannSurface S] [SigmaCompactSpace S]

/-- Crossing a family depends only on the set of its circles. -/
theorem crosses_of_range_eq {a b b' : Fin n → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hbd' : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j)))
    (h : CurveFamily.Crosses a b) (hr : range (range ∘ b') = range (range ∘ b)) :
    CurveFamily.Crosses a b' := by
  have hexp : ∀ (c : Circle → S), range (c ∘ Circle.exp) = range c :=
    fun c => Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩) c
  have hα := isCircleSystem_comp_exp (K := ∅) ha had fun i => disjoint_empty _
  have hγ := isCircleSystem_comp_exp (K := ∅) hb' hbd' fun i => disjoint_empty _
  have ht := (isTransverse_comp_exp ha hb h).of_range_eq
    (isCircleSystem_comp_exp (K := ∅) hb hbd fun i => disjoint_empty _) hγ fun i => by
      obtain ⟨j, hj⟩ := hr.le (mem_range_self i)
      exact ⟨j, (hexp _).trans (hj.symm.trans (hexp _).symm)⟩
  intro i j s u hsu
  have := ht.velocity_circleDescent hα hγ i j s u
    (by simpa [Manifold.circleDescent_comp_exp] using hsu)
  simpa [Manifold.circleDescent_comp_exp] using this

end Circles

section Bands

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {K : Set S} {G : Fin n → ℝ × ℝ → S} {h : Fin n → ℝ → ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The multiple zero gives the cores. -/
theorem bandGraph_zero (G : Fin n → ℝ × ℝ → S) (h : Fin n → ℝ → ℝ) :
    bandGraph G h 0 = fun i u => G i (u, 0) :=
  funext₂ fun i u => by simp [bandGraph]

/-- Small multiples of smooth waves are small and have small slopes. -/
theorem eventually_small (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hp : ∀ i, Periodic (h i) (2 * π)) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ i v, |c * h i v| < 1 ∧ |c * deriv (h i) v| < 1 := by
  have hd : ∀ i, Periodic (deriv (h i)) (2 * π) := fun i v => by
    rw [← deriv_comp_add_const, funext (hp i)]
  exact eventually_all.2 fun i =>
    ((eventually_abs_mul_lt (hh i).continuous (hp i) one_pos).and
      (eventually_abs_mul_lt ((hh i).continuous_deriv (by simp)) (hd i) one_pos)).mono
      fun c hc v => ⟨hc.1 v, hc.2 v⟩

/-- **The levels of waves in bands are isotopic** off what the bands avoid, as long as they are
small. -/
theorem isSmoothCircleIsotopy_bandGraph (hG : IsBandFamily K G)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hp : ∀ i, Periodic (h i) (2 * π)) {a b : ℝ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i v, |(a + t * (b - a)) * h i v| < 1 ∧
      |(a + t * (b - a)) * deriv (h i) v| < 1) :
    IsSmoothCircleIsotopy K (fun i => Manifold.circleDescent (bandGraph G h a i))
      fun i => Manifold.circleDescent (bandGraph G h b i) := by
  set c : Fin n → ℝ × ℝ → S := fun i p => G i (p.2, (a + p.1 * (b - a)) * h i p.2) with hcdef
  have hper : ∀ i t, Periodic (fun θ => c i (t, θ)) (2 * π) := fun i t θ => by
    simp only [c]
    rw [hp i θ, (hG.isBand i).periodic]
  refine ⟨fun i p => Manifold.circleDescent (fun θ => c i (p.1, θ)) p.2,
    fun i => contMDiff_circleDescent_family ((hG.isBand i).contMDiff.comp
      (contDiff_snd.prodMk ((contDiff_const.add (contDiff_fst.mul contDiff_const)).mul
        ((hh i).comp contDiff_snd))).contMDiff) (hper i), ?_, ?_, fun t ht => ?_⟩
  · refine congrArg range (funext fun i => ?_)
    simp [c]
    rfl
  · refine congrArg range (funext fun i => ?_)
    simp [c]
    rfl
  · have hs' : IsCircleSystem K fun i θ => c i (t, θ) := by
      refine hG.isCircleSystem le_rfl fun i => ⟨id, fun θ => (a + t * (b - a)) * h i θ,
        contDiff_id, fun θ => by simp, fun θ => rfl, contDiff_const.mul (hh i),
        fun θ => by simp only [hp i θ], fun θ => (hs t ht i θ).1, fun θ => ?_, fun θ => rfl⟩
      rw [deriv_const_mul_field]
      exact (hs t ht i θ).2
    exact ⟨fun i => ⟨hs'.isSmoothEmbedding_circleDescent i, by
        rw [Manifold.range_circleDescent (hper i t)]
        exact disjoint_left.2 fun x ⟨θ, hθ⟩ => hθ ▸ hs'.notMem i θ⟩,
      fun i j hij => by
        simpa only [Manifold.range_circleDescent (hper _ t)] using hs'.disjoint hij⟩

end Bands

section Chain

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- The diagrams of two families are joined by triangles. -/
private def Same (z : Finset D.Surface) (X Y : Fin D.d → Circle → D.Surface) : Prop :=
  ∀ (hX : IsDiagramFamily D X) (hY : IsDiagramFamily D Y)
    (hxX : CurveFamily.Crosses D.lower X) (hxY : CurveFamily.Crosses D.lower Y),
    AreJoinedByTriangles ⟨withCircles (isDiagramFamily_lower D) hX hxX, z⟩
      ⟨withCircles (isDiagramFamily_lower D) hY hxY, z⟩

/-- Circles off the marked points, transverse to the lower ones, isotopic to the upper ones. -/
private def IsNode (z : Finset D.Surface) (X : Fin D.d → ℝ → D.Surface) : Prop :=
  IsCircleSystem (range D.w ∪ ↑z) X ∧ IsTransverse (fun j => D.lower j ∘ Circle.exp) X ∧
    IsSmoothCircleIsotopy (range D.w ∪ ↑z) D.upper fun i => Manifold.circleDescent (X i)

/-- Periodic curves and the circles of their descents. -/
private theorem range_node {X : Fin D.d → ℝ → D.Surface}
    (hX : IsCircleSystem (range D.w ∪ ↑z) X) (i : Fin D.d) :
    range (Manifold.circleDescent (X i)) = range (X i) :=
  Manifold.range_circleDescent (hX.periodic i)

/-- A node gives a family that can be the upper circles. -/
private theorem IsNode.isDiagramFamily {X : Fin D.d → ℝ → D.Surface} (h : IsNode z X) :
    IsDiagramFamily D fun i => Manifold.circleDescent (X i) :=
  (isDiagramFamily_upper D).move ((finite_range D.w).union z.finite_toSet).isClosed
    subset_union_left h.2.2 (fun i => h.1.isSmoothEmbedding_circleDescent i) fun i j hij => by
      simpa only [range_node h.1] using h.1.disjoint hij

/-- A node crosses the lower circles. -/
private theorem IsNode.crosses {X : Fin D.d → ℝ → D.Surface} (h : IsNode z X) :
    CurveFamily.Crosses D.lower fun i => Manifold.circleDescent (X i) := by
  intro i j s u hsu
  have := h.2.1.velocity_circleDescent (isCircleSystem_comp_exp (K := ∅) D.lower_isSmoothEmbedding
    D.lower_disjoint fun i => disjoint_empty _) h.1 i j s u
    (by simpa [Manifold.circleDescent_comp_exp] using hsu)
  simpa [Manifold.circleDescent_comp_exp] using this

/-- A diagram with upper circles isotopic to those of a rigid one is rigid. -/
theorem isRigid_withUpper (hR : IsRigid D z)
    (hzl : ∀ i, Disjoint (range (D.lower i)) (range D.w ∪ ↑z)) {Y : Fin D.d → Circle → D.Surface}
    (hY : IsDiagramFamily D Y) (hx : CurveFamily.Crosses D.lower Y)
    (hi : IsSmoothCircleIsotopy (range D.w ∪ ↑z) D.upper Y) :
    IsRigid (withCircles (isDiagramFamily_lower D) hY hx) z :=
  hR.of_isIsotopic ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_id _,
    ⟨fun i p => D.lower i p.2, fun i => (D.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_snd,
      rfl, rfl, fun _ _ => ⟨fun i => ⟨D.lower_isSmoothEmbedding i, hzl i⟩, D.lower_disjoint⟩⟩, hi⟩

/-- The marked points lie off the lower circles of a rigid diagram. -/
theorem disjoint_lower_of_isRigid (hR : IsRigid D z) (i : Fin D.d) :
    Disjoint (range (D.lower i)) (range D.w ∪ ↑z) :=
  disjoint_left.2 fun x hx hx' => hx'.elim
    (fun ⟨k, hk⟩ => D.w_notMem k (Or.inl (mem_iUnion.2 ⟨i, hk ▸ hx⟩)))
    fun hz => hR.notMem_range x hz i (Or.inl hx)

/-- The diagrams of the same circles are joined. -/
theorem areJoinedByTriangles_of_range_eq (hR : IsRigid D z)
    {X Y : Fin D.d → Circle → D.Surface}
    (hi : IsSmoothCircleIsotopy (range D.w ∪ ↑z) D.upper X)
    (hr : range (range ∘ X) = range (range ∘ Y)) (hX : IsDiagramFamily D X)
    (hY : IsDiagramFamily D Y) (hxX : CurveFamily.Crosses D.lower X)
    (hxY : CurveFamily.Crosses D.lower Y) :
    AreJoinedByTriangles ⟨withCircles (isDiagramFamily_lower D) hX hxX, z⟩
      ⟨withCircles (isDiagramFamily_lower D) hY hxY, z⟩ :=
  .diffeomorphic (isRigid_withUpper hR (disjoint_lower_of_isRigid hR) hX hxX hi)
    (isRigid_withUpper hR (disjoint_lower_of_isRigid hR) hY hxY
      (isSmoothCircleIsotopy_range_eq_right hi hr))
    ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞,
      ⟨MOV.isOrientationPreservingOn_refl D, rfl, hr, image_id _⟩, image_id _⟩

/-- The relation carried along the chain. -/
private def Related (z : Finset D.Surface) (X Y : Fin D.d → ℝ → D.Surface) : Prop :=
  (IsNode z X ↔ IsNode z Y) ∧ (IsNode z X →
    Same z (fun i => Manifold.circleDescent (X i)) fun i => Manifold.circleDescent (Y i))

private theorem Related.symm {X Y : Fin D.d → ℝ → D.Surface} (h : Related z X Y) :
    Related z Y X :=
  ⟨h.1.symm, fun hY hA hB hxA hxB => (h.2 (h.1.2 hY) hB hA hxB hxA).symm⟩

private theorem Related.trans {X Y W : Fin D.d → ℝ → D.Surface} (h : Related z X Y)
    (h' : Related z Y W) : Related z X W := by
  refine ⟨h.1.trans h'.1, fun hX hA hB hxA hxB => ?_⟩
  have hY := h.1.1 hX
  exact (h.2 hX hA hY.isDiagramFamily hxA hY.crosses).trans
    (h'.2 hY hY.isDiagramFamily hB hY.crosses hxB)

/-- **Small translates and fingers** keep the relation. -/
private theorem hasSmallMoves_related (hR : IsRigid D z) (hT : HasJoinedTranslates)
    (hF : HasJoinedFingers) :
    HasSmallMoves (range D.w ∪ ↑z) (fun j => D.lower j ∘ Circle.exp) (Related z) where
  range_eq X Y hX hY htX htY hr := by
    have hN : range (range ∘ fun i => Manifold.circleDescent (X i)) =
        range (range ∘ fun i => Manifold.circleDescent (Y i)) :=
      congrArg range (funext fun i => ((range_node hX i).trans (hr i)).trans (range_node hY i).symm)
    exact ⟨⟨fun h => ⟨hY, htY, isSmoothCircleIsotopy_range_eq_right h.2.2 hN⟩,
      fun h => ⟨hX, htX, isSmoothCircleIsotopy_range_eq_right h.2.2 hN.symm⟩⟩,
      fun h => areJoinedByTriangles_of_range_eq hR h.2.2 hN⟩
  translate G hG hz ht := by
    have hcore := isCircleSystem_core hG
    -- the translates are isotopic to the cores
    have hiso : ∀ᶠ c in 𝓝 (0 : ℝ), IsSmoothCircleIsotopy (range D.w ∪ ↑z)
        (fun i => Manifold.circleDescent fun u => G i (u, 0))
        fun i => Manifold.circleDescent (bandGraph G (fun _ => Real.sin) c i) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with c hc
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hc
      have := isSmoothCircleIsotopy_bandGraph (h := fun _ => Real.sin) (a := 0) (b := c) hG
        (fun _ => Real.contDiff_sin) (fun _ => Real.sin_periodic) fun t ht i v => by
          have hb : |0 + t * (c - 0)| < 1 := by
            rw [zero_add, sub_zero, abs_mul, abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (abs_nonneg c) ht.2).trans_lt hc
          rw [Real.deriv_sin, abs_mul, abs_mul]
          exact ⟨(mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one v)).trans_lt hb,
            (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one v)).trans_lt hb⟩
      rwa [bandGraph_zero] at this
    by_cases hN : IsNode z fun i u => G i (u, 0)
    · filter_upwards [hT (withCircles (isDiagramFamily_lower D) hN.isDiagramFamily hN.crosses) z
        (isRigid_withUpper hR (disjoint_lower_of_isRigid hR) _ _ hN.2.2) G hG
        (fun i => range_node hcore i)
        hz, nhdsWithin_le_nhds hiso] with c hc hi hs htr
      have hN' : IsNode z (bandGraph G (fun _ => Real.sin) c) :=
        ⟨hs, htr, MOV.isSmoothCircleIsotopy_trans hN.2.2 hi⟩
      refine ⟨iff_of_true hN hN', fun _ hA hB hxA hxB => ?_⟩
      exact hc _ ⟨hB.isSmoothEmbedding, hB.disjoint, hB.w_notMem, hB.component⟩ hxB
        (fun i => range_node hs i)
        (isRigid_withUpper hR (disjoint_lower_of_isRigid hR) hB hxB hN'.2.2)
    · filter_upwards [nhdsWithin_le_nhds hiso] with c hi hs htr
      exact ⟨iff_of_false hN fun h => hN ⟨hcore, ht,
        MOV.isSmoothCircleIsotopy_trans h.2.2 (MOV.isSmoothCircleIsotopy_symm hi)⟩,
        fun h => absurd h hN⟩
  finger G a i₀ u₀ q ρ hG htan := by
    have hh : ContDiff ℝ ∞ (fun u => a * Real.sin u) := contDiff_const.mul Real.contDiff_sin
    have hp : Periodic (fun u => a * Real.sin u) (2 * π) := fun u => by simp
    obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1
      (eventually_small (h := fun _ : Fin D.d => fun u => a * Real.sin u) (fun _ => hh) fun _ => hp)
    filter_upwards [hF D z hR G a i₀ u₀ q ρ hG htan, Ioo_mem_nhdsGT hδ]
      with c hc hc' hs hs' htr htr'
    have hi : IsSmoothCircleIsotopy (range D.w ∪ ↑z)
        (fun i => Manifold.circleDescent (bandGraph G (fun _ u => a * Real.sin u) (-c) i))
        fun i => Manifold.circleDescent (bandGraph G (fun _ u => a * Real.sin u) c i) := by
      refine isSmoothCircleIsotopy_bandGraph hG (fun _ => hh) (fun _ => hp)
        fun t ht => hsmall ?_
      rw [Real.dist_0_eq_abs, abs_lt]
      constructor <;> nlinarith [hc'.1, hc'.2, ht.1, ht.2]
    refine ⟨⟨fun hX => ⟨hs, htr, MOV.isSmoothCircleIsotopy_trans hX.2.2 hi⟩, fun hY =>
      ⟨hs', htr', MOV.isSmoothCircleIsotopy_trans hY.2.2 (MOV.isSmoothCircleIsotopy_symm hi)⟩⟩,
      fun hX hA hB hxA hxB => ?_⟩
    exact hc _ _ hA hB hxA hxB (fun i => range_node hs' i) (fun i => range_node hs i)
      (isRigid_withUpper hR (disjoint_lower_of_isRigid hR) hA hxA hX.2.2)
      (isRigid_withUpper hR (disjoint_lower_of_isRigid hR) hB hxB
        (MOV.isSmoothCircleIsotopy_trans hX.2.2 hi))

/-- **An isotopy of the upper circles** of a rigid diagram joins its ends. -/
private theorem same_of_isotopy (hR : IsRigid D z) (hT : HasJoinedTranslates)
    (hF : HasJoinedFingers) {X : Fin D.d → Circle → D.Surface} (hX : IsDiagramFamily D X)
    (hxX : CurveFamily.Crosses D.lower X)
    (hiso : IsSmoothCircleIsotopy (range D.w ∪ ↑z) X D.upper) :
    AreJoinedByTriangles ⟨withCircles (isDiagramFamily_lower D) hX hxX, z⟩ ⟨D, z⟩ := by
  set K : Set D.Surface := range D.w ∪ ↑z with hKdef
  have hK : IsClosed K := ((finite_range D.w).union z.finite_toSet).isClosed
  set α : Fin D.d → ℝ → D.Surface := fun j => D.lower j ∘ Circle.exp
  have hα : IsCircleSystem ∅ α := isCircleSystem_comp_exp D.lower_isSmoothEmbedding
    D.lower_disjoint fun i => disjoint_empty _
  have hexp : ∀ (b : Circle → D.Surface), range (b ∘ Circle.exp) = range b :=
    fun b => Surjective.range_comp (f := Circle.exp) (fun u => ⟨_, Circle.exp_arg u⟩) b
  obtain ⟨γ, hγ, hγp, hsys, h0, h1⟩ := exists_periodic_isotopy hiso
  have hend : ∀ (b : Fin D.d → Circle → D.Surface) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      IsDiagramFamily D b → CurveFamily.Crosses D.lower b →
      (range fun i => range fun θ => γ i (t, θ)) = range (range ∘ b) →
      IsTransverse α fun i θ => γ i (t, θ) := by
    intro b t ht hb hbx heq
    refine (isTransverse_comp_exp D.lower_isSmoothEmbedding hb.isSmoothEmbedding hbx).of_range_eq
      (isCircleSystem_comp_exp (K := ∅) hb.isSmoothEmbedding hb.disjoint fun i => disjoint_empty _)
      (hsys t ht) fun i => ?_
    obtain ⟨j, hj⟩ := heq.le (mem_range_self i)
    exact ⟨j, hj.symm.trans (hexp (b j)).symm⟩
  have ht0 := hend X 0 (by simp) hX hxX h0
  have ht1 := hend D.upper 1 (by simp) (isDiagramFamily_upper D) D.transverse h1
  have hE := eqvGen_of_isotopy (hasSmallMoves_related hR hT hF) hK
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) hα hγ hsys hγp ht0 ht1
  have hrel : ∀ {A B : Fin D.d → ℝ → D.Surface},
      Relation.EqvGen (Related z) A B → IsNode z A → Related z A B := fun h hA => by
    suffices ∀ {A B : Fin D.d → ℝ → D.Surface}, Relation.EqvGen (Related z) A B →
        (IsNode z A ↔ IsNode z B) ∧ (IsNode z A → Related z A B) ∧
          (IsNode z B → Related z B A) from (this h).2.1 hA
    intro A B h
    induction h with
    | rel A B h => exact ⟨h.1, fun _ => h, fun _ => h.symm⟩
    | refl A =>
      exact ⟨Iff.rfl,
        fun hA => ⟨Iff.rfl, fun _ => areJoinedByTriangles_of_range_eq hR hA.2.2 rfl⟩,
        fun hA => ⟨Iff.rfl, fun _ => areJoinedByTriangles_of_range_eq hR hA.2.2 rfl⟩⟩
    | symm A B _ ih => exact ⟨ih.1.symm, ih.2.2, ih.2.1⟩
    | trans A B C _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hA => (ih.2.1 hA).trans (ih'.2.1 (ih.1.1 hA)),
        fun hC => (ih'.2.2 hC).trans (ih.2.2 (ih'.1.2 hC))⟩
  -- the ends of the chain
  have hi0 : IsSmoothCircleIsotopy K D.upper
      fun i => Manifold.circleDescent fun θ => γ i (0, θ) := by
    refine isSmoothCircleIsotopy_range_eq_right (MOV.isSmoothCircleIsotopy_symm hiso) ?_
    rw [← h0]
    exact congrArg range (funext fun i => (range_node (hsys 0 (by simp)) i).symm)
  have hN0 : IsNode z fun i θ => γ i (0, θ) := ⟨hsys 0 (by simp), ht0, hi0⟩
  obtain ⟨hiff, hsame⟩ := hrel hE hN0
  have hN1 := hiff.1 hN0
  have hr0 : range (range ∘ fun i => Manifold.circleDescent fun θ => γ i (0, θ)) =
      range (range ∘ X) := by
    rw [← h0]
    exact congrArg range (funext fun i => range_node hN0.1 i)
  have hr1 : range (range ∘ fun i => Manifold.circleDescent fun θ => γ i (1, θ)) =
      range (range ∘ D.upper) := by
    rw [← h1]
    exact congrArg range (funext fun i => range_node hN1.1 i)
  have e0 := areJoinedByTriangles_of_range_eq hR hN0.2.2 hr0 hN0.isDiagramFamily hX hN0.crosses hxX
  have e1 := areJoinedByTriangles_of_range_eq hR hN1.2.2 hr1 hN1.isDiagramFamily
    (isDiagramFamily_upper D) hN1.crosses D.transverse
  exact (e0.symm.trans (hsame hN0 hN0.isDiagramFamily hN1.isDiagramFamily hN0.crosses
    hN1.crosses)).trans e1

end Chain

/-- **Isotopic marked diagrams are joined by triangles** once small translates and small fingers
are. -/
theorem areJoinedByTriangles_of_isIsotopic (hT : HasJoinedTranslates) (hF : HasJoinedFingers)
    {P Q : MarkedDiagram} (hP : IsRigid P.1 P.2) (hQ : IsRigid Q.1 Q.2)
    (h : IsIsotopic P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    AreJoinedByTriangles P Q := by
  obtain ⟨D, z⟩ := P
  obtain ⟨D', z'⟩ := Q
  obtain ⟨e, hw, hz, hl, hu⟩ := h
  have hd := MOV.d_eq_of_equiv e.toHomeomorph hw
  set A : Set D'.Surface := range D'.w ∪ ↑z' with hAdef
  have hA : IsClosed A := ((finite_range D'.w).union z'.finite_toSet).isClosed
  obtain ⟨Φ, hΦ, -, hid, hfix, hcarry⟩ :=
    exists_diffeotopy_of_isSmoothCircleIsotopy hA isCompact_univ (subset_univ _) hl
  set φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface := (MOV.realDiffeomorph e).trans (Φ 1)
  set u : Fin D'.d → Circle → D'.Surface := fun i => e ∘ D.upper (Fin.cast hd.symm i) with hudef
  have hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (u i) := fun i =>
    (D.upper_isSmoothEmbedding _).diffeomorph_comp (MOV.realDiffeomorph e)
  have hdis : Pairwise fun i j => Disjoint (range (u i)) (range (u j)) := fun i j hij => by
    simp only [u, range_comp]
    exact disjoint_image_of_injective e.injective
      (D.upper_disjoint fun hc => hij (Fin.cast_injective _ hc))
  have hu' : IsSmoothCircleIsotopy A u D'.upper := isSmoothCircleIsotopy_cast_left hu hd.symm
  have huA : ∀ i, Disjoint (range (u i)) A := fun i =>
    ((Isotopy.disjoint_of_isotopy (MOV.isSmoothCircleIsotopy_symm hu')).mono_right
      (subset_iUnion (fun i => range (u i)) i)).symm
  -- the upper circles carried by the ambient isotopy
  set c : Fin D'.d → Circle → D'.Surface := fun i => φ ∘ D.upper (Fin.cast hd.symm i) with hcdef
  have hcu : IsSmoothCircleIsotopy A D'.upper c :=
    MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hu')
      (isSmoothCircleIsotopy_of_diffeotopy hemb hdis huA Φ hΦ hid hfix)
  have hce : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i) := fun i =>
    (D.upper_isSmoothEmbedding _).diffeomorph_comp φ
  have hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := fun i j hij => by
    simp only [c, range_comp]
    exact disjoint_image_of_injective φ.injective
      (D.upper_disjoint fun hc => hij (Fin.cast_injective _ hc))
  have hc : IsDiagramFamily D' c :=
    (isDiagramFamily_upper D').move hA subset_union_left hcu hce hcd
  -- the lower circles carried to those of the second diagram
  have hlow : range (fun i => range (φ ∘ D.lower i)) = range (range ∘ D'.lower) := by
    rw [← hcarry]
    exact congrArg range (funext fun i => range_comp (Φ 1) (e ∘ D.lower i))
  have hx : CurveFamily.Crosses D'.lower c := by
    set a : Fin D'.d → Circle → D'.Surface := fun i => φ ∘ D.lower (Fin.cast hd.symm i)
    have had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)) := fun i j hij => by
      simp only [a, range_comp]
      exact disjoint_image_of_injective φ.injective
        (D.lower_disjoint fun hc => hij (Fin.cast_injective _ hc))
    have hac : CurveFamily.Crosses a c := fun i j s t => MOV.crosses_comp φ
      (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
      (fun i => (D.upper_isSmoothEmbedding i).contMDiff) D.transverse _ _ s t
    refine crosses_swap (crosses_of_range_eq hce hcd
      (fun i => (D.lower_isSmoothEmbedding _).diffeomorph_comp φ) had
      D'.lower_isSmoothEmbedding D'.lower_disjoint (crosses_swap hac) ?_)
    rw [← hlow]
    exact ((finCongr hd.symm).surjective.range_comp fun i => range (φ ∘ D.lower i)).symm
  have hE := isRigid_withUpper hQ (disjoint_lower_of_isRigid hQ) hc hx hcu
  refine (AreJoinedByTriangles.diffeomorphic (P := ⟨D, z⟩)
    (Q := ⟨withCircles (isDiagramFamily_lower D') hc hx, z'⟩) hP hE
    ⟨φ, ⟨fun x _ => ?_, hlow, ?_, ?_⟩, ?_⟩).trans
    (same_of_isotopy hQ hT hF hc hx (MOV.isSmoothCircleIsotopy_symm hcu))
  · show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⇑(Φ 1) ∘ ⇑(MOV.realDiffeomorph e)) x :
      ℂ →L[ℝ] ℂ).det
    rw [det_mfderiv_comp ((Φ 1).mdifferentiable (by simp) _)
      ((MOV.realDiffeomorph e).mdifferentiable (by simp) _)]
    exact mul_pos (isOrientationPreservingOn_of_diffeotopy Φ hΦ hid 1 _ (mem_univ _))
      (isOrientationPreservingOn_biholomorphism e x (mem_univ x))
  · exact ((finCongr hd.symm).surjective.range_comp fun i => range (φ ∘ D.upper i)).symm
  · show (⇑(Φ 1) ∘ ⇑e) '' range D.w = range D'.w
    rw [image_comp, hw]
    exact (image_congr fun y hy => hfix 1 y (Or.inl hy)).trans (image_id' _)
  · show (⇑(Φ 1) ∘ ⇑e) '' (z : Set D.Surface) = z'
    rw [image_comp, hz]
    exact (image_congr fun y hy => hfix 1 y (Or.inr hy)).trans (image_id' _)

end FarFloer.Signs

end
