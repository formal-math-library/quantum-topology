import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Coframe
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetSurface
import Canon.Lemmas.CobordismLow.Reframe
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace

/-!
# The coframing of a framed surface

The coordinates of a tangent vector in the framing of a surface form a coframing of the surface
as a manifold. An equivalence of framed surfaces gives a diffeomorphism of the manifolds that
pulls the coframing of the one back to a coframing homotopic to that of the other.

## Main definitions

* `CobordismLow.FramedSurface.coframe`

## Main results

* `CobordismLow.FramedSurface.isCoframing_coframe`
* `CobordismLow.FramedSurface.IsEquivalent.exists_coframesHomotopic`
-/

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace CobordismLow

/-- The sum of the products of the coordinates of two vectors of `ℝ × (ℝ × ℓ²)`. -/
def dotProd (x y : SurfaceSpace) : ℝ := x.1 * y.1 + x.2.1 * y.2.1 + ⟪x.2.2, y.2.2⟫

/-- The coordinates, as a complex number, of a vector in a pair of vectors that span it. -/
def frameCoord (v : Fin 2 → SurfaceSpace) (w : SurfaceSpace) : ℂ :=
  ⟨(dotProd (v 1) (v 1) * dotProd (v 0) w - dotProd (v 0) (v 1) * dotProd (v 1) w) /
      (dotProd (v 0) (v 0) * dotProd (v 1) (v 1) - dotProd (v 0) (v 1) * dotProd (v 0) (v 1)),
    (dotProd (v 0) (v 0) * dotProd (v 1) w - dotProd (v 0) (v 1) * dotProd (v 0) w) /
      (dotProd (v 0) (v 0) * dotProd (v 1) (v 1) - dotProd (v 0) (v 1) * dotProd (v 0) (v 1))⟩

/-- The product of coordinates is linear in its second argument. -/
theorem dotProd_combination (x y z : SurfaceSpace) (a b : ℝ) :
    dotProd x (a • y + b • z) = a * dotProd x y + b * dotProd x z := by
  simp only [dotProd, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    inner_add_right, inner_smul_right]
  ring

/-- The product of coordinates is symmetric. -/
theorem dotProd_comm (x y : SurfaceSpace) : dotProd x y = dotProd y x := by
  simp only [dotProd, real_inner_comm]
  ring

/-- A vector whose product with itself vanishes is zero. -/
theorem eq_zero_of_dotProd_self {x : SurfaceSpace} (h : dotProd x x = 0) : x = 0 := by
  simp only [dotProd, real_inner_self_eq_norm_sq] at h
  have h1 : x.1 = 0 := mul_self_eq_zero.1
    (by nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2.1, sq_nonneg ‖x.2.2‖])
  have h2 : x.2.1 = 0 := mul_self_eq_zero.1
    (by nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2.1, sq_nonneg ‖x.2.2‖])
  have h3 : x.2.2 = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
    (by nlinarith [mul_self_nonneg x.1, mul_self_nonneg x.2.1, sq_nonneg ‖x.2.2‖]))
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The determinant of the products of two independent vectors is nonzero. -/
theorem gram_ne_zero {v : Fin 2 → SurfaceSpace} (hv : LinearIndependent ℝ v) :
    dotProd (v 0) (v 0) * dotProd (v 1) (v 1) - dotProd (v 0) (v 1) * dotProd (v 0) (v 1) ≠ 0 := by
  intro h
  set x := dotProd (v 1) (v 1) • v 0 + (-dotProd (v 0) (v 1)) • v 1
  have hx : dotProd x x = 0 := by
    rw [dotProd_combination, dotProd_comm x, dotProd_comm x, dotProd_combination,
      dotProd_combination, dotProd_comm (v 1) (v 0)]
    linear_combination dotProd (v 1) (v 1) * h
  have := Fintype.linearIndependent_iff.1 hv ![dotProd (v 1) (v 1), -dotProd (v 0) (v 1)]
    (by simpa [Fin.sum_univ_two, x] using eq_zero_of_dotProd_self hx)
  exact hv.ne_zero 1 (eq_zero_of_dotProd_self (this 0))

/-- The coordinates of a combination are its coefficients. -/
theorem frameCoord_combination {v : Fin 2 → SurfaceSpace} (hv : LinearIndependent ℝ v) (a b : ℝ) :
    frameCoord v (a • v 0 + b • v 1) = ⟨a, b⟩ := by
  have h := gram_ne_zero hv
  unfold frameCoord
  congr 1 <;> rw [dotProd_combination, dotProd_combination, dotProd_comm (v 1) (v 0),
    div_eq_iff h] <;> ring

/-- The coordinates are additive in the vector. -/
theorem frameCoord_add (v : Fin 2 → SurfaceSpace) (w w' : SurfaceSpace) :
    frameCoord v (w + w') = frameCoord v w + frameCoord v w' := by
  have h : ∀ x, dotProd x (w + w') = dotProd x w + dotProd x w' := fun x ↦ by
    simpa using dotProd_combination x w w' 1 1
  apply Complex.ext <;> simp [frameCoord, h] <;> ring

/-- The coordinates are homogeneous in the vector. -/
theorem frameCoord_smul (v : Fin 2 → SurfaceSpace) (c : ℝ) (w : SurfaceSpace) :
    frameCoord v (c • w) = c • frameCoord v w := by
  have h : ∀ x, dotProd x (c • w) = c * dotProd x w := fun x ↦ by
    simpa using dotProd_combination x w w c 0
  apply Complex.ext <;> simp [frameCoord, h] <;> ring

/-- The coordinates depend continuously on an independent pair and a vector. -/
theorem continuousOn_frameCoord :
    ContinuousOn (fun x : (Fin 2 → SurfaceSpace) × SurfaceSpace ↦ frameCoord x.1 x.2)
      {x | LinearIndependent ℝ x.1} := by
  have hd : Continuous fun x : SurfaceSpace × SurfaceSpace ↦ dotProd x.1 x.2 := by
    unfold dotProd
    fun_prop
  have hd' : ∀ i j, Continuous fun x : (Fin 2 → SurfaceSpace) × SurfaceSpace ↦
      dotProd (x.1 i) (x.1 j) := fun i j ↦
    hd.comp (f := fun x : (Fin 2 → SurfaceSpace) × SurfaceSpace ↦ (x.1 i, x.1 j)) (by fun_prop)
  have hw : ∀ i, Continuous fun x : (Fin 2 → SurfaceSpace) × SurfaceSpace ↦
      dotProd (x.1 i) x.2 := fun i ↦
    hd.comp (f := fun x : (Fin 2 → SurfaceSpace) × SurfaceSpace ↦ (x.1 i, x.2)) (by fun_prop)
  have hden := ((hd' 0 0).mul (hd' 1 1)).sub ((hd' 0 1).mul (hd' 0 1))
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    (((((hd' 1 1).mul (hw 0)).sub ((hd' 0 1).mul (hw 1))).continuousOn.div hden.continuousOn
      fun x hx ↦ gram_ne_zero hx).prodMk
    ((((hd' 0 0).mul (hw 1)).sub ((hd' 0 1).mul (hw 0))).continuousOn.div hden.continuousOn
      fun x hx ↦ gram_ne_zero hx))

namespace FramedSurface

variable {S T : FramedSurface}

/-- The coordinates of tangent vectors in pairs of vectors given at the points of the surface. -/
def coframeOf (S : FramedSurface) (A : SurfaceSpace → Fin 2 → SurfaceSpace) :
    TangentBundle (𝓡 2) S.orientation.Space → ℂ :=
  fun w ↦ frameCoord (A (S.orientation.incl w.proj)) (S.orientation.tangentMap w.proj w.2)

/-- The coframing of a framed surface: the coordinates in its framing. -/
def coframe (S : FramedSurface) : TangentBundle (𝓡 2) S.orientation.Space → ℂ :=
  S.coframeOf S.frame

/-- The inclusion with the differential is continuous on the tangent bundle. -/
theorem continuous_incl_tangentMap (S : FramedSurface) :
    Continuous fun w : TangentBundle (𝓡 2) S.orientation.Space ↦
      (S.orientation.incl w.proj, S.orientation.tangentMap w.proj w.2) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, SurfaceSpace)).continuous.comp
    (S.orientation.contMDiff_incl.continuous_tangentMap (by simp))

/-- A tangent vector is a combination of a tangent frame. -/
theorem exists_eq_combination {q : SurfaceSpace} {A : Fin 2 → SurfaceSpace}
    (hA : IsTangentFrame S.carrier q A) {w : SurfaceSpace}
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier q)) :
    ∃ a b : ℝ, w = a • A 0 + b • A 1 := by
  obtain ⟨c, hc⟩ := S.isSubmanifold q hA.1
  have h := congrFun (c.recombine_mul_inv_coordArray ⟨hA.1, hc⟩ hA (w := fun _ ↦ w) fun _ ↦ hw) 0
  rw [recombine, Fin.sum_univ_two] at h
  exact ⟨_, _, h.symm⟩

/-- A field of tangent frames gives a coframing. -/
theorem isCoframing_coframeOf {A : SurfaceSpace → Fin 2 → SurfaceSpace}
    (hA : ContinuousOn A S.carrier) (hA' : ∀ q ∈ S.carrier, IsTangentFrame S.carrier q (A q)) :
    IsCoframing (S.coframeOf A) where
  continuous := continuousOn_frameCoord.comp_continuous
    ((hA.comp_continuous S.continuous_incl_tangentMap.fst fun w ↦ S.orientation.incl_mem _).prodMk
      S.continuous_incl_tangentMap.snd) fun w ↦ (hA' _ (S.orientation.incl_mem _)).2.1
  map_add p v w := (congrArg (frameCoord _) ((S.orientation.tangentMap p).map_add v w)).trans
    (frameCoord_add _ _ _)
  map_smul p c v := (congrArg (frameCoord _) ((S.orientation.tangentMap p).map_smul c v)).trans
    (frameCoord_smul _ _ _)
  eq_zero p v hv := by
    have hfr := hA' _ (S.orientation.incl_mem p)
    obtain ⟨x, y, hxy⟩ := S.exists_eq_combination hfr (S.orientation.tangentMap_mem_span p v)
    change frameCoord _ (S.orientation.tangentMap p v) = 0 at hv
    rw [hxy, frameCoord_combination hfr.2.1] at hv
    have h0 : x = 0 := congrArg Complex.re hv
    have h1 : y = 0 := congrArg Complex.im hv
    refine S.orientation.injective_tangentMap p ?_
    rw [hxy, h0, h1, zero_smul, zero_smul, add_zero]
    exact (map_zero (S.orientation.tangentMap p)).symm

/-- The coframing of a framed surface is one. -/
theorem isCoframing_coframe (S : FramedSurface) : IsCoframing S.coframe :=
  isCoframing_coframeOf S.contDiffOn_frame.continuousOn S.isTangentFrame

/-- An equivalence of framed surfaces, of which the first is compact over compact parts of the
plane, gives an orientation-preserving diffeomorphism that is the identity over the outside of a
compact part of the plane and pulls the coframing of the second back to one homotopic to that of
the first. -/
theorem IsEquivalent.exists_coframesHomotopic (h : S.IsEquivalent T)
    (hS : ∀ K, IsCompact K → IsCompact (S.carrier ∩ heightTime ⁻¹' K)) :
    ∃ (φ : S.orientation.Space → T.orientation.Space)
      (ψ : T.orientation.Space → S.orientation.Space),
      ContMDiff (𝓡 2) (𝓡 2) ∞ φ ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ ψ ∧ LeftInverse ψ φ ∧
      RightInverse ψ φ ∧
      (∃ K, IsCompact K ∧ ∀ p, heightTime (S.orientation.incl p) ∉ K →
        T.orientation.incl (φ p) = S.orientation.incl p) ∧
      Canon.IsOrientationPreserving S.orientation.orientation T.orientation.orientation φ ∧
      CoframesHomotopic S.coframe (T.coframe ∘ tangentMap (𝓡 2) (𝓡 2) φ) := by
  obtain ⟨K, hK, f, g, hfg⟩ := h
  have hsigned := (IsFramedDiffeo.isSignedMap hfg).1
  obtain ⟨⟨hf, hg, hinv⟩, ⟨hfd, hgd⟩, ⟨hfix, -⟩, H, ⟨hHc, hHd, hHt, hHo⟩, hH0, hH1⟩ := hfg
  let φ : S.orientation.Space → T.orientation.Space := fun p ↦
    T.orientation.point (f (S.orientation.incl p)) (hf (S.orientation.incl_mem p))
  let ψ : T.orientation.Space → S.orientation.Space := fun p ↦
    S.orientation.point (g (T.orientation.incl p)) (hg (T.orientation.incl_mem p))
  have hφ : ContMDiff (𝓡 2) (𝓡 2) ∞ φ :=
    T.orientation.contMDiff_of_incl (S.orientation.contMDiff_comp_incl hfd)
  have hψ : ContMDiff (𝓡 2) (𝓡 2) ∞ ψ :=
    S.orientation.contMDiff_of_incl (T.orientation.contMDiff_comp_incl hgd)
  have hψφ : LeftInverse ψ φ := fun p ↦
    S.orientation.incl_injective (hinv.1 (S.orientation.incl_mem p))
  have hφψ : RightInverse ψ φ := fun p ↦
    T.orientation.incl_injective (hinv.2 (T.orientation.incl_mem p))
  refine ⟨φ, ψ, hφ, hψ, hψφ, hφψ, ⟨K, hK, fun p hp ↦ hfix _ (S.orientation.incl_mem p) hp⟩,
    hsigned.isOrientationPreserving (g := φ) fun _ ↦ rfl, ?_⟩
  have hcar : IsCompact (S.orientation.incl ⁻¹' (S.carrier ∩ heightTime ⁻¹' K)) :=
    S.orientation.isEmbedding_incl.isInducing.isCompact_preimage' (hS K hK)
      (inter_subset_left.trans S.orientation.range_incl.symm.subset)
  refine CoframesHomotopic.trans (Θ' := T.coframeOf (H 0) ∘ tangentMap (𝓡 2) (𝓡 2) φ) ?_ ?_
  · convert CoframesHomotopic.refl S.isCoframing_coframe using 1
    funext w
    obtain ⟨p, v⟩ := w
    have hd := Canon.SignedSubmanifold.fderivWithin_comp_tangentMap (M := S.orientation)
      (M' := T.orientation) hfd (g := φ) (fun _ ↦ rfl) p
    change frameCoord (H 0 (f (S.orientation.incl p)))
        (T.orientation.tangentMap (φ p) (Canon.differential (𝓡 2) (𝓡 2) φ p v)) =
      frameCoord (S.frame (S.orientation.incl p)) (S.orientation.tangentMap p v)
    rw [hH0 _ (hf (S.orientation.incl_mem p)), ← hd v]
    have hfr := S.isTangentFrame _ (S.orientation.incl_mem p)
    obtain ⟨x, y, hv'⟩ := S.exists_eq_combination hfr (S.orientation.tangentMap_mem_span p v)
    have hpush : S.pushFrame f g (f (S.orientation.incl p)) =
        fun i ↦ fderivWithin ℝ f S.carrier (S.orientation.incl p)
          (S.frame (S.orientation.incl p) i) := by
      funext i
      rw [pushFrame, hinv.1 (S.orientation.incl_mem p)]
    have hli' : LinearIndependent ℝ (S.pushFrame f g (f (S.orientation.incl p))) := by
      rw [← hH0 _ (hf (S.orientation.incl_mem p))]
      exact (hHt 0 _ (hf (S.orientation.incl_mem p))).2.1
    rw [hpush] at hli' ⊢
    rw [hv', frameCoord_combination hfr.2.1]
    refine Eq.trans (congrArg _ ?_) (frameCoord_combination hli' x y)
    simp only [map_add, map_smul]
    rfl
  · refine ⟨_, hcar, fun τ ↦ T.coframeOf (H τ) ∘ tangentMap (𝓡 2) (𝓡 2) φ, ?_, fun τ ↦
      (isCoframing_coframeOf (hHd τ).continuousOn (hHt τ)).comp_tangentMap hφ
        (injective_mfderiv_of_leftInverse hφ hψ hψφ), fun τ w hw ↦ ?_, rfl, ?_⟩
    · have ht := T.continuous_incl_tangentMap.comp (hφ.continuous_tangentMap (by simp))
      exact continuousOn_frameCoord.comp_continuous
        ((hHc.comp_continuous (continuous_fst.prodMk (ht.fst.comp continuous_snd))
          fun x ↦ ⟨trivial, T.orientation.incl_mem _⟩).prodMk (ht.snd.comp continuous_snd))
        fun x ↦ (hHt _ _ (T.orientation.incl_mem _)).2.1
    · have hout : heightTime (S.orientation.incl w.proj) ∉ K :=
        fun h' ↦ hw ⟨S.orientation.incl_mem _, h'⟩
      have : heightTime (f (S.orientation.incl w.proj)) ∉ K := by
        rwa [hfix _ (S.orientation.incl_mem _) hout]
      simp only [comp_apply, coframeOf, tangentMap]
      change frameCoord (H τ (f _)) _ = frameCoord (H 0 (f _)) _
      rw [hHo τ _ (hf (S.orientation.incl_mem _)) this,
        hHo 0 _ (hf (S.orientation.incl_mem _)) this]
    · funext w
      change frameCoord (H 1 _) _ = frameCoord (T.frame _) _
      rw [hH1 _ (T.orientation.incl_mem _)]

end FramedSurface

end CobordismLow
