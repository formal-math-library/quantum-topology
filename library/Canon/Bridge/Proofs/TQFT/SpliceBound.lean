/-
Two exteriors of tubes glued along their tori: the value is bounded by the norms of the two.
-/
import Canon.Bridge.Proofs.TQFT.ExteriorNorm
import Canon.Bridge.Proofs.TuraevViro.ToriDimension

/-!
# The value of a splice is bounded by the norms of its sides

At an odd level the coloured cores of the solid tori form an orthonormal basis of the space of
finitely many tori for its invariant form. So by Cauchy–Schwarz the squared norm of the value of a
closed manifold made of two exteriors of tubes, with a skein in the second, is at most the product
of the sums, over the colourings of the cores, of the squared norms of the values of the sides.

## Main results

* `Canon.bhmvSpace.conj_apply`: the invariant form is hermitian.
* `Canon.TubeExterior.norm_sq_splice_le`: the bound.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Polynomial
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

/-- The invariant form of a surface is hermitian, as reversal conjugates the values. -/
theorem bhmvSpace.conj_apply {p : ℕ} {a : ℂˣ} (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) {S : ExtendedSurface}
    {B : bhmvSpace θ S →ₗ[ℂ] bhmvSpace θ S →ₗ⋆[ℂ] ℂ}
    (hB : ∀ x y, B (bhmvSpace.vector θ x) (bhmvSpace.vector θ y) = θ (x.comp y.reverse))
    (u v : bhmvSpace θ S) : conj (B u v) = B v u := by
  induction u using bhmvSpace.induction_vector with
  | h x =>
    induction v using bhmvSpace.induction_vector with
    | h y =>
      rw [hB, hB, ← LinkedBordism.thetaValue_reverse ha hp hθ (fun W x y =>
        LinkedBordism.IsThetaValue.unique fun A hA L s t hs ht => by
          obtain ⟨Φ, hΦ, -⟩ := A.exists_pairFunctional hp ha
          exact (hΦ L s hs).trans (hΦ L t ht).symm),
        LinkedBordism.thetaValue_congr hp ha hθ ((LinkedBordism.reverse_comp _ _).trans
          (LinkedBordism.IsEquivalent.comp (LinkedBordism.reverse_reverse _) (.refl _)))]
    | zero => simp
    | add _ _ h₁ h₂ => simp [h₁, h₂]
    | smul c _ h => simp [h]
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | smul c _ h => simp [h]

namespace TubeExterior

/-- The Cauchy–Schwarz inequality for a hermitian form with a finite orthonormal basis. -/
theorem norm_sq_apply_le_of_orthonormal {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (ε : ι → V)
    (hδ : ∀ i j, B (ε i) (ε j) = if i = j then 1 else 0)
    (hspan : ⊤ ≤ Submodule.span ℂ (range ε)) (u v : V) :
    ‖B u v‖ ^ 2 ≤ (∑ i, ‖B u (ε i)‖ ^ 2) * ∑ i, ‖B v (ε i)‖ ^ 2 := by
  obtain ⟨γ, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan (Submodule.mem_top (x := u)))
  obtain ⟨η, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan (Submodule.mem_top (x := v)))
  have h : ∀ (g : ι → ℂ) d, B (∑ i, g i • ε i) (ε d) = g d := fun g d => by
    simp [map_sum, LinearMap.sum_apply, hδ]
  have he : B (∑ i, γ i • ε i) (∑ i, η i • ε i) = ∑ i, conj (η i) * γ i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smulₛₗ, smul_eq_mul, h]
  simp only [h, he]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp only [norm_mul, RCLike.norm_conj]
  exact (Finset.sum_mul_sq_le_sq_mul_sq ..).trans_eq (mul_comm _ _)

variable {k : ℕ} [Nonempty (Fin k)]
  (l : Submodule ℝ (RealFirstCohomology (tori k).carrier)) (hl : IsLagrangian (tori k).cupForm l)
  {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  {A : ClosedOrientedManifold 3} {t : Fin k → Circle × ℂ → A.carrier} {U : Opens A.carrier}

omit [Nonempty (Fin k)] in
/-- The far open tubes carried to a manifold stay apart from what is off its closed tubes. -/
theorem disjoint_range_capMap_val_of_notMem
    (hU : ∀ z ∈ U, ∀ i, z ∉ t i '' {q | ‖q.2‖ ≤ 1}) :
    Disjoint (range (capMap t ∘ Subtype.val : farOpen k → A.carrier))
      (range (Subtype.val : U → A.carrier)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨⟨_, hz⟩, rfl⟩ ⟨⟨x, hx⟩, e⟩
  obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hz
  obtain rfl : x = t i q := e.trans (capMap_farTubes t i q)
  exact hU _ hx i ⟨q, le_of_lt (show ‖q.2‖ < 1 from hq), rfl⟩

/-- The vector of the exterior of tubes with a link, turned round. -/
abbrev tubesVector (θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ)
    (h : IsFramedLinkTubes A.orientation t)
    (L : FramedLink (collarModel 2) (tubesWeighted h l hl).bordism.carrier)
    (hL : ∀ i u, (L.band i u).proj ∈
      (collarModel 2).interior (tubesWeighted h l hl).bordism.carrier) :
    bhmvSpace θ ⟨tori k, l, hl⟩ :=
  bhmvSpace.vector θ ((tubesWeighted h l hl).withLink L hL).reverse

variable {A₁ N : ClosedOrientedManifold 3} {t₁ : Fin k → Circle × ℂ → A₁.carrier}

include hl in
/-- **A skein in an exterior of tubes gives a vector of the tori**, which pairs with the capped
vectors as the functional of the manifold, and with another exterior as that of the splice. -/
theorem exists_vector_pairings (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {B : bhmvSpace θ ⟨tori k, l, hl⟩ →ₗ[ℂ] bhmvSpace θ ⟨tori k, l, hl⟩ →ₗ⋆[ℂ] ℂ}
    (hB : ∀ x y, B (bhmvSpace.vector θ x) (bhmvSpace.vector θ y) = θ (x.comp y.reverse))
    {E : SkeinModule ((capUnion k).orientation.restrict (farOpen k)) ℂ a →ₗ[ℂ]
      bhmvSpace θ ⟨tori k, l, hl⟩}
    (hE : ∀ (L : FramedLink (𝓡 3) (farOpen k)) (hL : ∀ i u,
        ((L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
            (isOrientationPreserving_capLift l hl).injective_mfderiv).band i u).proj ∈
          (collarModel 2).interior (capWeighted k l hl).bordism.carrier),
        E (SkeinModule.mk _ ℂ a L) = bhmvSpace.vector θ ((capWeighted k l hl).withLink
          (L.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
            (isOrientationPreserving_capLift l hl).injective_mfderiv) hL).reverse)
    (h₁ : IsFramedLinkTubes A₁.orientation t₁) (h : IsFramedLinkTubes A.orientation t)
    (hU : ∀ z ∈ U, ∀ i, z ∉ t i '' {q | ‖q.2‖ ≤ 1})
    {f₁ : A₁.carrier → N.carrier} {f : A.carrier → N.carrier}
    (hd₁ : ∀ z, (∀ i, z ∉ coreCircle (t₁ i)) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₁ z)
    (hd : ∀ z, (∀ i, z ∉ coreCircle (t i)) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f z)
    (ho₁ : ∀ z, (∀ i, z ∉ coreCircle (t₁ i)) →
      PreservesOrientationAt A₁.orientation (-N.orientation) f₁ z)
    (ho : ∀ z, (∀ i, z ∉ coreCircle (t i)) → PreservesOrientationAt A.orientation N.orientation f z)
    (hi₁ : InjOn f₁ {z | ∀ i, z ∉ coreCircle (t₁ i)})
    (hi : InjOn f {z | ∀ i, z ∉ coreCircle (t i)})
    (hseam : ∀ i (q : Circle × ℂ), q.2 ≠ 0 →
      f₁ (t₁ i q) = f (t i (q.1, (‖q.2‖ ^ 2)⁻¹ • q.2)))
    (hmeet : ∀ x y, (∀ i, x ∉ coreCircle (t₁ i)) → (∀ i, y ∉ coreCircle (t i)) →
      f₁ x = f y → ∃ i, x ∈ range (t₁ i))
    (hcover : ∀ z, (∃ x, (∀ i, x ∉ coreCircle (t₁ i)) ∧ f₁ x = z) ∨
      ∃ x, (∀ i, x ∉ coreCircle (t i)) ∧ f x = z)
    {Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ} (hΦ : IsClosedFunctional θ p Φ)
    {ΦN : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ} (hΦN : IsClosedFunctional θ p ΦN)
    (hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ (f ∘ Subtype.val : U → N.carrier))
    (hfi : Injective (f ∘ Subtype.val : U → N.carrier))
    (hfo : IsOrientationPreserving (A.orientation.restrict U) N.orientation
      (f ∘ Subtype.val : U → N.carrier))
    (hy) (s : SkeinModule (A.orientation.restrict U) ℂ a) :
    ∃ v, (∀ u, B (E u) v = LinkDiagram.bhmvKappa p a ^
        ((capWeighted k l hl).reverse.comp (tubesWeighted h l hl)).weight *
        Φ (SkeinModule.union₂ ℂ a (isLocalDiffeomorph_capMap_val h).contMDiff
          (capMap_val_injective h) (isOrientationPreserving_capMap_val h) contMDiff_subtype_val
          Subtype.val_injective (A.orientation.isOrientationPreserving_restrict U)
          (disjoint_range_capMap_val_of_notMem hU) u s)) ∧
      B (tubesVector l hl θ h₁ (FramedLink.emptyLink _ _) hy) v = LinkDiagram.bhmvKappa p a ^
        ((tubesWeighted h₁ l hl).reverse.comp (tubesWeighted h l hl)).weight *
        ΦN (SkeinModule.map ℂ a hfs hfi hfo s) := by
  induction s using SkeinModule.induction_on with
  | h0 => exact ⟨0, fun u => by simp, by simp⟩
  | hadd x y hx hy' =>
    obtain ⟨v, hv, hv'⟩ := hx
    obtain ⟨w, hw, hw'⟩ := hy'
    exact ⟨v + w, fun u => by simp [hv, hw, mul_add], by simp [hv', hw', mul_add]⟩
  | hmk r L =>
    have hL : ∀ i u, ((L.map (isLocalDiffeomorph_tubesLift h hU).contMDiff
        (tubesLift_injective h hU)
        (isOrientationPreserving_tubesLift h hU).injective_mfderiv).band i u).proj ∈
        (collarModel 2).interior (tubesWeighted h l hl).bordism.carrier :=
      fun i u => tubesLift_mem_interior h hU _
    set v := tubesVector l hl θ h _ hL
    refine ⟨conj r • v, fun u => ?_, ?_⟩
    · simp only [LinearMap.map_smulₛₗ, map_smul, smul_eq_mul, Complex.conj_conj]
      rw [mul_left_comm]
      congr 1
      suffices e : (B.flip v) ∘ₗ E = (LinkDiagram.bhmvKappa p a ^
          ((capWeighted k l hl).reverse.comp (tubesWeighted h l hl)).weight) •
          Φ ∘ₗ (SkeinModule.union₂ ℂ a (isLocalDiffeomorph_capMap_val h).contMDiff
            (capMap_val_injective h) (isOrientationPreserving_capMap_val h) contMDiff_subtype_val
            Subtype.val_injective (A.orientation.isOrientationPreserving_restrict U)
            (disjoint_range_capMap_val_of_notMem hU)).flip (SkeinModule.mk _ ℂ a L) from
        LinearMap.congr_fun e u
      refine SkeinModule.hom_ext fun K => ?_
      have hK : ∀ i u, ((K.map isLocalDiffeomorph_capLift.contMDiff capLift_injective
          (isOrientationPreserving_capLift l hl).injective_mfderiv).band i u).proj ∈
          (collarModel 2).interior (capWeighted k l hl).bordism.carrier :=
        fun i u => capLift_mem_interior l hl _
      refine ((congrArg (fun w => B w v) (hE K hK)).trans (hB _ _)).trans ?_
      refine (LinkedBordism.thetaValue_congr hp ha hθ
        (LinkedBordism.IsEquivalent.comp (.refl _) (LinkedBordism.reverse_reverse _))).trans ?_
      rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        SkeinModule.union₂_mk, smul_eq_mul]
      refine thetaValue_capCopies h l hl hΦ _ hK _ hL _ ?_
      rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map]
      refine congrArg₂ (· ∪ ·) (Eq.symm ?_) (Eq.symm ?_)
      · exact image_support_map_tubesLift (M := (capUnion k).reverse)
          (isFramedLinkTubes_nearTubes k).reverse_tubes farOpen_notMem (f := capMap t)
          (fun z hz => by
            obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hz
            exact (isLocalDiffeomorphAt_capMap h i q).mdifferentiableAt (by simp)) K
      · exact image_support_map_tubesLift h hU (f := id) (fun z _ => mdifferentiableAt_id) L
    · simp only [LinearMap.map_smulₛₗ, map_smul, smul_eq_mul, Complex.conj_conj]
      rw [mul_left_comm]
      congr 1
      refine (hB _ _).trans ((LinkedBordism.thetaValue_congr hp ha hθ
        (LinkedBordism.IsEquivalent.comp (.refl _) (LinkedBordism.reverse_reverse _))).trans ?_)
      set φ₁ := closedBordismDiffeomorph 2 A₁
      set φ := closedBordismDiffeomorph 2 A
      have ho' := (isOrientationPreserving_closedBordismDiffeomorph 2 A).symm_diffeomorph
      have ho₁' := (isOrientationPreserving_closedBordismDiffeomorph 2 A₁).symm_diffeomorph
      obtain ⟨Ψ, hΨ, hΨ₁, hΨ₂⟩ := exists_diffeomorph_tubesBlowup_splice
        (isFramedLinkTubes_closedTubes h₁) (isFramedLinkTubes_closedTubes h)
        (f₁ := f₁ ∘ φ₁.symm) (f₂ := f ∘ φ.symm) (oN := N.orientation)
        (fun u hu => (φ₁.symm.isLocalDiffeomorph u).comp _ _ (hd₁ _ (symm_notMem_coreCircle hu)))
        (fun u hu => (φ.symm.isLocalDiffeomorph u).comp _ _ (hd _ (symm_notMem_coreCircle hu)))
        (fun u hu => (ho₁ _ (symm_notMem_coreCircle hu)).comp (ho₁' u)
          ((hd₁ _ (symm_notMem_coreCircle hu)).mdifferentiableAt (by simp))
          ((φ₁.symm.isLocalDiffeomorph u).mdifferentiableAt (by simp)))
        (fun u hu => (ho _ (symm_notMem_coreCircle hu)).comp (ho' u)
          ((hd _ (symm_notMem_coreCircle hu)).mdifferentiableAt (by simp))
          ((φ.symm.isLocalDiffeomorph u).mdifferentiableAt (by simp)))
        (fun u hu u' hu' e => φ₁.symm.injective
          (hi₁ (symm_notMem_coreCircle hu) (symm_notMem_coreCircle hu') e))
        (fun u hu u' hu' e => φ.symm.injective
          (hi (symm_notMem_coreCircle hu) (symm_notMem_coreCircle hu') e))
        (fun i q hq => by
          show f₁ (φ₁.symm (φ₁ (t₁ i q))) = f (φ.symm (φ (t i _)))
          rw [φ₁.symm_apply_apply, φ.symm_apply_apply]
          exact hseam i q hq)
        (fun u hu u' hu' e => by
          obtain ⟨i, q, hq⟩ :=
            hmeet _ _ (symm_notMem_coreCircle hu) (symm_notMem_coreCircle hu') e
          exact ⟨i, q, (congrArg φ₁ hq).trans (φ₁.apply_symm_apply u)⟩)
        (eq_univ_of_forall fun z => by
          rcases hcover z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
          · exact .inl ⟨φ₁ x, mem_coresExterior_closedTubes_iff.2 hx,
              congrArg f₁ (φ₁.symm_apply_apply x)⟩
          · exact .inr ⟨φ x, mem_coresExterior_closedTubes_iff.2 hx,
              congrArg f (φ.symm_apply_apply x)⟩)
      rw [SkeinModule.map_mk]
      refine hΦN (((tubesWeighted h₁ l hl).withLink (FramedLink.emptyLink _ _) hy).reverse.comp
        ((tubesWeighted h l hl).withLink _ hL)) Ψ hΨ _ ?_
      refine (tangentMap_image_support_comp
        (((tubesWeighted h₁ l hl).withLink (FramedLink.emptyLink _ _) hy).reverse)
        ((tubesWeighted h l hl).withLink _ hL) Ψ hΨ₁
        (f₂ := f ∘ tubesStretching h) fun w => (hΨ₂ w).trans
          ((stretchedTubesMap_apply _ _ _).trans (congrArg f (stretchedTubesMap_apply _ _ _).symm))
        ).trans ?_
      rw [show ((tubesWeighted h₁ l hl).withLink (FramedLink.emptyLink _ _) hy).reverse.link.support
          = ∅ from iUnion_eq_empty.2 fun i => Fin.elim0 i, image_empty, empty_union,
        FramedLink.support_map]
      exact image_support_map_tubesLift h hU (f := f)
        (fun z hz => (hd z fun i hc => hU z hz i (by
          obtain ⟨x, rfl⟩ := hc
          exact ⟨(x, 0), by simp, rfl⟩)).mdifferentiableAt (by simp)) L

omit l hl in
/-- **The value of a splice is bounded by the norms of the sides.** -/
theorem norm_sq_splice_le {m : ℕ} (hm : 1 ≤ m) (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    (hθ : ∀ W, LinkedBordism.IsThetaValue (2 * m + 1) a W (θ W))
    (h₁ : IsFramedLinkTubes A₁.orientation t₁) (h : IsFramedLinkTubes A.orientation t)
    (hU : ∀ z ∈ U, ∀ i, z ∉ t i '' {q | ‖q.2‖ ≤ 1})
    {f₁ : A₁.carrier → N.carrier} {f : A.carrier → N.carrier}
    (hd₁ : ∀ z, (∀ i, z ∉ coreCircle (t₁ i)) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₁ z)
    (hd : ∀ z, (∀ i, z ∉ coreCircle (t i)) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f z)
    (ho₁ : ∀ z, (∀ i, z ∉ coreCircle (t₁ i)) →
      PreservesOrientationAt A₁.orientation (-N.orientation) f₁ z)
    (ho : ∀ z, (∀ i, z ∉ coreCircle (t i)) → PreservesOrientationAt A.orientation N.orientation f z)
    (hi₁ : InjOn f₁ {z | ∀ i, z ∉ coreCircle (t₁ i)})
    (hi : InjOn f {z | ∀ i, z ∉ coreCircle (t i)})
    (hseam : ∀ i (q : Circle × ℂ), q.2 ≠ 0 →
      f₁ (t₁ i q) = f (t i (q.1, (‖q.2‖ ^ 2)⁻¹ • q.2)))
    (hmeet : ∀ x y, (∀ i, x ∉ coreCircle (t₁ i)) → (∀ i, y ∉ coreCircle (t i)) →
      f₁ x = f y → ∃ i, x ∈ range (t₁ i))
    (hcover : ∀ z, (∃ x, (∀ i, x ∉ coreCircle (t₁ i)) ∧ f₁ x = z) ∨
      ∃ x, (∀ i, x ∉ coreCircle (t i)) ∧ f x = z)
    {Φ₁ : SkeinModule A₁.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ₁ : IsClosedFunctional θ (2 * m + 1) Φ₁)
    {Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ} (hΦ : IsClosedFunctional θ (2 * m + 1) Φ)
    {ΦN : SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ} (hΦN : IsClosedFunctional θ (2 * m + 1) ΦN)
    (C : FramedLink (𝓡 3) (farOpen k)) (e : Fin k ≃ Fin C.numComponents)
    (hC : ∀ j u, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : farOpen k → (capUnion k).carrier)
          (C.band (e j) u) =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (farTubes k j ∘ Link.tubeCover)
          ⟨(u, 0), ((0 : ℝ), 1)⟩)
    (hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ (f ∘ Subtype.val : U → N.carrier))
    (hfi : Injective (f ∘ Subtype.val : U → N.carrier))
    (hfo : IsOrientationPreserving (A.orientation.restrict U) N.orientation
      (f ∘ Subtype.val : U → N.carrier))
    (s : SkeinModule (A.orientation.restrict U) ℂ a) :
    ‖ΦN (SkeinModule.map ℂ a hfs hfi hfo s)‖ ^ 2 ≤
      (∑ c : Fin k → Fin m, ‖Φ₁ (SkeinModule.map ℂ a (isLocalDiffeomorph_capMap_val h₁).contMDiff
        (capMap_val_injective h₁) (isOrientationPreserving_capMap_val h₁)
        (SkeinModule.threadEach _ a C fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ)))‖ ^ 2) *
      ∑ c : Fin k → Fin m, ‖Φ (SkeinModule.union₂ ℂ a (isLocalDiffeomorph_capMap_val h).contMDiff
        (capMap_val_injective h) (isOrientationPreserving_capMap_val h) contMDiff_subtype_val
        Subtype.val_injective (A.orientation.isOrientationPreserving_restrict U)
        (disjoint_range_capMap_val_of_notMem hU)
        (SkeinModule.threadEach _ a C fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ)) s)‖ ^ 2 := by
  classical
  have hp : 3 ≤ 2 * m + 1 := by omega
  obtain ⟨l, hl, -, hdim⟩ := exists_finrank_bhmvSpace_tori_le hm ha hθ k
  obtain ⟨-, htqft⟩ := exists_bhmv_tqft_proved (2 * m + 1) hp a ha
  obtain ⟨hfin, -, -, hform⟩ := htqft θ hθ
  have := hfin ⟨tori k, l, hl⟩
  obtain ⟨B, hB⟩ := hform ⟨tori k, l, hl⟩
  obtain ⟨E, hE⟩ := exists_capVector l hl hp ha hθ
  set ε : (Fin k → Fin m) → bhmvSpace θ ⟨tori k, l, hl⟩ := fun c =>
    E (SkeinModule.threadEach _ a C fun i => Chebyshev.S ℂ ((c (e.symm i) : ℕ) : ℤ))
  have hδ : ∀ c d, B (ε c) (ε d) = if c = d then 1 else 0 :=
    apply_capVector_colours l hl hm ha hθ hB hE C e hC
  have hind : LinearIndependent ℂ ε := by
    refine Fintype.linearIndependent_iff.2 fun g hg d => ?_
    have := congrArg (fun u => B u (ε d)) hg
    simpa [map_sum, LinearMap.sum_apply, hδ, Finset.sum_ite_eq'] using this
  have hcard : Fintype.card (Fin k → Fin m) = Module.finrank ℂ (bhmvSpace θ ⟨tori k, l, hl⟩) := by
    have := hind.fintype_card_le_finrank
    simp only [Fintype.card_fun, Fintype.card_fin] at this ⊢
    omega
  have hy : ∀ i u, ((FramedLink.emptyLink (collarModel 2)
      (tubesWeighted h₁ l hl).bordism.carrier).band i u).proj ∈
        (collarModel 2).interior (tubesWeighted h₁ l hl).bordism.carrier := fun i => i.elim0
  obtain ⟨v, hv, hv'⟩ := exists_vector_pairings l hl hp ha hθ hB hE h₁ h hU hd₁ hd ho₁ ho hi₁ hi
    hseam hmeet hcover hΦ hΦN hfs hfi hfo hy s
  have hκ : ∀ n : ℤ, ‖LinkDiagram.bhmvKappa (2 * m + 1) a ^ n‖ = 1 := fun n => by
    have hc : conj (LinkDiagram.bhmvKappa (2 * m + 1) a) * LinkDiagram.bhmvKappa (2 * m + 1) a =
        1 := by
      rw [conj_bhmvKappa ha hp, inv_mul_cancel₀ (LinkDiagram.bhmvKappa_ne_zero ha hp)]
    have h1 := congrArg norm hc
    rw [norm_mul, RCLike.norm_conj, norm_one, ← sq] at h1
    rw [norm_zpow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero |>.1 h1, one_zpow]
  have hcs := norm_sq_apply_le_of_orthonormal B ε hδ
    (hind.span_eq_top_of_card_eq_finrank' hcard).ge
    (tubesVector l hl θ h₁ (FramedLink.emptyLink _ _) hy) v
  simp only [← bhmvSpace.conj_apply hp ha hθ hB (ε _), RCLike.norm_conj, ε, hv,
    apply_capVector_exterior l hl hp ha hθ h₁ hΦ₁ hB hE hy, hv', norm_mul, hκ, one_mul] at hcs
  exact hcs

end TubeExterior

end Canon

end
