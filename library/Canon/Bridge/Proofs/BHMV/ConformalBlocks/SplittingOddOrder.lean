/-
The space of a Heegaard splitting at a root of unity of odd order.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.RadicalTwist
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.StateSignTwist
import Canon.Bridge.Proofs.BHMV.EmptyLinkClass
import Canon.Bridge.Proofs.BHMV.SplittingSpace
import Canon.Lemmas.WRT.EmptyVector

/-!
# The space of a splitting at an odd order

At a root of unity `A` of odd order the state space of the standard handlebody is that at `-A`
twisted by a flip sign, so the operators of a boundary collar still generate all endomorphisms.
The parametrisation of the first handlebody of a splitting, twisted by the difference of two flip
signs, identifies the state space with the space of the splitting, and the operators of the
curves that are trivial modulo two in the handlebody correspond.

## Main results

* `Canon.eq_bot_or_top_of_invariant_of_odd`: the state space is irreducible at an odd order;
* `WRT.HeegaardSplitting.exists_stateSpace_equiv_of_odd`: the identification.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Canon.Skein (IsFlipSign IsTrivialCircleExtension)

/-- A flip sign is one on a link without components. -/
theorem Skein.IsFlipSign.eq_one_of_numComponents {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {ε : FramedLink I M → ℤˣ}
    (hε : IsFlipSign o ε) (L : FramedLink I M) (h : L.numComponents = 0) : ε L = 1 := by
  have : IsEmpty (Fin L.numComponents) := h ▸ Fin.isEmpty'
  have him : L.image = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨i, -, -⟩ := FramedLink.mem_image.1 hx
    exact isEmptyElim i
  have hd : Disjoint L.image L.image := by rw [him]; exact disjoint_empty _
  have hiso : (L.union L hd).IsIsotopic L :=
    FramedLink.isIsotopic_of_support_eq (by rw [FramedLink.support_union, union_self])
  have h' := hε.isotopic hiso
  rw [hε.union] at h'
  exact mul_left_cancel (h'.trans (mul_one _).symm)

variable {genera : List ℕ}

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] {o : ManifoldOrientation (𝓡 2) F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation o)
    (standardHandlebodyOrientation genera) c)

omit [T2Space F] in
include hc in
/-- A property of the vectors of the links that miss the upper half of a collar determines a
linear map of the state space. -/
theorem bhmvStateSpace.hom_ext_disjoint {R : Type*} [CommRing R] {A : Rˣ} {Y : Type*}
    [AddCommGroup Y] [Module R Y] {f f' : bhmvStateSpace R A genera →ₗ[R] Y}
    (h : ∀ K, Disjoint K.image (c '' (univ ×ˢ Ici middleHeight)) →
      f (bhmvStateSpace.vector R A K) = f' (bhmvStateSpace.vector R A K)) : f = f' := by
  refine Submodule.linearMap_qext _ (SkeinModule.hom_ext fun K => ?_)
  obtain ⟨K', hK', hdis⟩ := hc.exists_vector_eq_disjoint (R := R) (A := A) middleHeight K
  show f (bhmvStateSpace.vector R A K) = f' (bhmvStateSpace.vector R A K)
  rw [hK']
  exact h K' hdis

omit [T2Space F] [CompactSpace F] in
/-- The upper half of the thickened surface. -/
theorem image_map_raise_subset (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)) :
    (L.map Skein.contMDiff_raise Skein.raise_injective Skein.injective_mfderiv_raise).image ⊆
      univ ×ˢ Ioi middleHeight := by
  rw [FramedLink.image_map]
  rintro _ ⟨q, -, rfl⟩
  refine ⟨mem_univ _, ?_⟩
  show (1 / 2 : ℝ) < (1 + q.2) / 2
  linarith [q.2.2.1]

omit [T2Space F] [CompactSpace F] in
/-- A link and its copy in the upper half have one class. -/
theorem SkeinAlgebra.mk_map_raise {R : Type*} [CommRing R] {A : Rˣ}
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)) :
    SkeinAlgebra.mk o R A
        (L.map Skein.contMDiff_raise Skein.raise_injective Skein.injective_mfderiv_raise) =
      SkeinAlgebra.mk o R A L := by
  refine SkeinAlgebra.mk_eq_of_isIsotopic _ R A ?_
  rw [L.map_congr Skein.raise_eq_vmap]
  exact FramedLink.isIsotopic_map_vmap Skein.upperHalf L

omit [T2Space F] in
/-- **The state space at an odd order is irreducible** under the operators of a boundary
collar. -/
theorem eq_bot_or_top_of_invariant_of_odd {A : ℂˣ} {N : ℕ} (hA : IsPrimitiveRoot (A : ℂ) N)
    (hN : Odd N) (hN3 : 3 ≤ N) {Φ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ
        (bhmvStateSpace ℂ A genera)}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o ℂ A L)))
    (W : Submodule ℂ (bhmvStateSpace ℂ A genera))
    (hW : ∀ L, ∀ w ∈ W, Φ (SkeinAlgebra.mk o ℂ A L) w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  obtain ⟨ε, hε, hcirc⟩ := Skein.exists_isFlipSign (standardOrientation 3)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hB : IsPrimitiveRoot ((-A : ℂˣ) : ℂ) (2 * N) := by
    rw [Units.val_neg]; exact isPrimitiveRoot_neg_of_odd hA hN
  have hB' : IsPrimitiveRoot (-A) (2 * N) := IsPrimitiveRoot.coe_units_iff.1 hB
  have : Module.Finite ℂ (bhmvStateSpace ℂ (-A) genera) := BHMVPlanar.finite_bhmvStateSpace
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * N, by omega, hB'.pow_eq_one⟩)
    (hB'.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)) genera
  obtain ⟨Ψ, hΨs, hΨ⟩ := BHMVPlanar.exists_surjective_algHom_isTQFTOperator hN3 hB hc
  obtain ⟨T, hTs, hT⟩ := bhmvStateSpace.exists_signTwist (genera := genera) hε hcirc
    (A := -A) (B := A) (neg_neg A).symm
  have hv := isOrientationPreserving_standardHandlebodyOrientation genera
  set sgn : FramedLink (𝓡 3) (standardHandlebodyUnion genera) → ℂ := fun K =>
    ((ε (K.map contMDiff_subtype_val Subtype.val_injective hv.injective_mfderiv) : ℤ) : ℂ)
  have hε' := hε.comap (o := standardHandlebodyOrientation genera) finrank_euclideanSpace_fin
    contMDiff_subtype_val Subtype.val_injective hv.injective_mfderiv
  have hTΨ : ∀ L, ∀ w ∈ W.comap T, Ψ (SkeinAlgebra.mk o ℂ (-A) L) w ∈ W.comap T := by
    intro L w hw
    set L₁ := L.map Skein.contMDiff_raise Skein.raise_injective Skein.injective_mfderiv_raise
    have hL₁ := image_map_raise_subset L
    have key : T.comp (Ψ (SkeinAlgebra.mk o ℂ (-A) L)) =
        sgn (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv) •
          (Φ (SkeinAlgebra.mk o ℂ A L)).comp T := by
      refine bhmvStateSpace.hom_ext_disjoint hc fun K hK => ?_
      have h : Disjoint (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).image K.image := by
        rw [FramedLink.image_map]
        exact hK.symm.mono_left
          (image_mono (hL₁.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hT, map_smul]
      rw [← SkeinAlgebra.mk_map_raise L, ← SkeinAlgebra.mk_map_raise L, hΦ L₁ _ K hL₁ hK h,
        hΨ L₁ _ K hL₁ hK h, hT, smul_smul]
      refine congrArg (fun r : ℂ => r • bhmvStateSpace.vector ℂ A _) ?_
      simp only [sgn]
      rw [hε'.union, Units.val_mul, Int.cast_mul]
    have h := LinearMap.congr_fun key w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [Submodule.mem_comap, h]
    exact W.smul_mem _ (hW L (T w) (Submodule.mem_comap.1 hw))
  have hinv : ∀ x, ∀ w ∈ W.comap T, Ψ x w ∈ W.comap T := fun x w hw => by
    induction x using SkeinAlgebra.induction_on with
    | h0 => rw [map_zero]; exact zero_mem _
    | hadd a b ha hb => rw [map_add]; exact add_mem ha hb
    | hmk r L =>
      rw [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ r (hTΨ L w hw)
  by_cases h : W.comap T = ⊥
  · left
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨v, rfl⟩ := hTs w
    rw [(Submodule.eq_bot_iff _).1 h v hw, map_zero]
  · right
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hw0
    rw [eq_top_iff]
    intro u _
    obtain ⟨v, rfl⟩ := hTs u
    obtain ⟨x, hx⟩ := hΨs (((l w)⁻¹ • l).smulRight v)
    have := hinv x w hw
    rw [hx, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hl,
      one_smul] at this
    exact this

end Canon

namespace WRT.HeegaardSplitting

open Canon Skein.OtherBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] [CompactSpace F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : HeegaardSplitting oF g) {A : ℂˣ}

omit [T2Space F] [CompactSpace F] in
/-- The twisted map of the state space onto the space of a splitting. -/
theorem exists_twistedMap_of_odd
    (ΦL : Canon.SkeinModule s.lowerOrientation.toOther ℂ A →ₗ[ℂ]
      Skein.SkeinModule s.lowerOrientation ℂ A)
    (hΦL : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      ΦL (Canon.SkeinModule.mk _ ℂ A L) = Skein.SkeinModule.mk s.lowerOrientation ℂ A V)
    (ΦS : Canon.SkeinModule s.orientation.toOther ℂ A →ₗ[ℂ] Skein.SkeinModule s.orientation ℂ A)
    (hΦS : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) SphereThree) V →
      ΦS (Canon.SkeinModule.mk _ ℂ A L) = Skein.SkeinModule.mk s.orientation ℂ A V)
    {N : ℕ} (hA : IsPrimitiveRoot (A : ℂ) N) (hN : Odd N) (hN3 : 3 ≤ N)
    {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e)
    [PathConnectedSpace (standardHandlebodyUnion [g])] (x₀ : standardHandlebodyUnion [g]) :
    ∃ (sgn : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]) → ℤˣ)
      (Θ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] BHMVSpace s ℂ A), Surjective Θ ∧
      (∀ K, Θ (bhmvStateSpace.vector ℂ A K) = ((sgn K : ℤ) : ℂ) • BHMVSpace.mk s ℂ A
        (ΦL (Canon.SkeinModule.map ℂ A e.contMDiff e.injective he
          (Canon.SkeinModule.mk _ ℂ A K)))) ∧
      (∀ L K h, sgn (L.union K h) = sgn L * sgn K) ∧
      ∀ L, Canon.Skein.modTwoDegree x₀ L = 1 → sgn L = 1 := by
  obtain ⟨ε, hε, hcirc⟩ := Canon.Skein.exists_isFlipSign (standardOrientation 3)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  obtain ⟨f, hf, hfi, hfo, hzero⟩ :=
    s.exists_lift_hopfPairing_eq_zero ΦL hΦL ΦS hΦS e.contMDiff e.injective he
  obtain ⟨τ, hτ, hτrad⟩ := exists_radicalTwist hA hN hN3 hε hcirc hf hfi hfo
  have hv := isOrientationPreserving_standardHandlebodyOrientation [g]
  set sgn : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]) → ℤˣ := fun L =>
    ε (L.map hf hfi hfo.injective_mfderiv) *
      ε (L.map contMDiff_subtype_val Subtype.val_injective hv.injective_mfderiv) with hsgn
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hεf := hε.comap (o := standardHandlebodyOrientation [g]) hE hf hfi hfo.injective_mfderiv
  have hεv := hε.comap (o := standardHandlebodyOrientation [g]) hE
    contMDiff_subtype_val Subtype.val_injective hv.injective_mfderiv
  -- the difference of the signs depends only on the class modulo two
  have hdeg : ∀ L, Canon.Skein.modTwoDegree x₀ L = 1 → sgn L = 1 := fun L hL => by
    refine (Canon.Skein.eq_of_modTwoDegree_eq (x₀ := x₀) (standardHandlebodyOrientation [g]) hE sgn
      (fun L L' h => congrArg₂ (· * ·) (hεf.isotopic h) (hεv.isotopic h))
      (fun L LA LB h => ?_) (fun L L' h => congrArg₂ (· * ·)
        (Canon.Skein.comap_trivialCircle hcirc hE hf hfi hfo.injective_mfderiv L L' h)
        (Canon.Skein.comap_trivialCircle hcirc hE contMDiff_subtype_val Subtype.val_injective
          hv.injective_mfderiv L L' h))
      (L' := FramedLink.emptyLink _ _) (by rw [hL, Canon.Skein.modTwoDegree_empty])).trans ?_
    · obtain ⟨a₁, a₂⟩ := hεf.flip h
      obtain ⟨b₁, b₂⟩ := hεv.flip h
      exact ⟨(congrArg₂ (· * ·) a₁ b₁).trans (neg_mul_neg _ _),
        (congrArg₂ (· * ·) a₂ b₂).trans (neg_mul_neg _ _)⟩
    · show _ * _ = _
      rw [hεf.eq_one_of_numComponents (FramedLink.emptyLink _ _) rfl,
        hεv.eq_one_of_numComponents (FramedLink.emptyLink _ _) rfl, one_mul]
  -- the map
  let m : Canon.SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ] BHMVSpace s ℂ A :=
    (BHMVSpace.mk s ℂ A).comp (ΦL.comp (Canon.SkeinModule.map ℂ A e.contMDiff e.injective he))
  have hle : pairingRadical ℂ A
      (contMDiff_subtype_val (I := (𝓡 3)) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective hv ≤ LinearMap.ker (m.comp τ) := fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).2 (hzero _ (hτrad x hx))
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] BHMVSpace s ℂ A,
      ∀ K, Θ (bhmvStateSpace.vector ℂ A K) =
        ((sgn K : ℤ) : ℂ) • m (Canon.SkeinModule.mk _ ℂ A K) :=
    ⟨Submodule.liftQ _ (m.comp τ) hle, fun K => by
      rw [bhmvStateSpace.vector, Submodule.liftQ_apply, LinearMap.comp_apply, hτ, map_smul]⟩
  have hms : Surjective m := (Submodule.mkQ_surjective _).comp ((surjective_of_thickens ΦL hΦL).comp
    (Canon.SkeinModule.bijective_map_of_surjective e.contMDiff e.injective he e.surjective).2)
  have hΘs : Surjective Θ := fun y => by
    obtain ⟨x, rfl⟩ := hms y
    induction x using Canon.SkeinModule.induction_on with
    | h0 => exact ⟨0, by rw [map_zero, map_zero]⟩
    | hadd a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩
    | hmk r K =>
      refine ⟨(r * (sgn K : ℤ)) • bhmvStateSpace.vector ℂ A K, ?_⟩
      rw [map_smul, hΘ, map_smul, smul_smul, mul_assoc, ← Int.cast_mul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, Int.cast_one, mul_one]
  refine ⟨sgn, Θ, hΘs, hΘ, fun L K h => ?_, hdeg⟩
  simp only [sgn, hεf.union, hεv.union]
  rw [mul_mul_mul_comm]

/-- A twisted map carries the operators of the collar to the operators of the splitting times
the signs of the links. -/
theorem skeinOperator_twistedMap
    (ΦL : Canon.SkeinModule s.lowerOrientation.toOther ℂ A →ₗ[ℂ]
      Skein.SkeinModule s.lowerOrientation ℂ A)
    (hΦL : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      ΦL (Canon.SkeinModule.mk _ ℂ A L) = Skein.SkeinModule.mk s.lowerOrientation ℂ A V)
    (π : Canon.SkeinAlgebra oF.toOther ℂ A →ₐ[ℂ] Skein.SkeinAlgebra oF ℂ A)
    (hπ : ∀ K U, thickeningClass K =
        Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) U →
      π (Canon.SkeinAlgebra.mk oF.toOther ℂ A K) =
        Skein.SkeinModule.mk (Skein.thickenedOrientation oF) ℂ A U)
    {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c)
    (hec : ∀ q, e (c (Canon.Skein.raise q)) = s.collar (fromThickening q))
    {sgn : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]) → ℤˣ}
    (hmul : ∀ L K h, sgn (L.union K h) = sgn L * sgn K)
    {Θ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] BHMVSpace s ℂ A}
    (hΘ : ∀ K, Θ (bhmvStateSpace.vector ℂ A K) = ((sgn K : ℤ) : ℂ) • BHMVSpace.mk s ℂ A
      (ΦL (Canon.SkeinModule.map ℂ A e.contMDiff e.injective he
        (Canon.SkeinModule.mk _ ℂ A K))))
    {Φ : Canon.SkeinAlgebra oF.toOther ℂ A →ₐ[ℂ] Module.End ℂ (bhmvStateSpace ℂ A [g])}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (Canon.SkeinAlgebra.mk oF.toOther ℂ A L))) :
    ∀ L v, skeinOperator s ℂ A (π (Canon.SkeinAlgebra.mk oF.toOther ℂ A L)) (Θ v) =
      ((sgn ((L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
          Canon.Skein.injective_mfderiv_raise).map hc.contMDiff hc.injective
            hc.injective_mfderiv) : ℤ) : ℂ) •
        Θ (Φ (Canon.SkeinAlgebra.mk oF.toOther ℂ A L) v) := by
  intro L
  set L₁ := L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
    Canon.Skein.injective_mfderiv_raise
  set s₁ := sgn (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv)
  suffices hop : (skeinOperator s ℂ A (π (Canon.SkeinAlgebra.mk oF.toOther ℂ A L))).comp Θ =
      ((s₁ : ℤ) : ℂ) • Θ.comp (Φ (Canon.SkeinAlgebra.mk oF.toOther ℂ A L)) by
    intro v
    have hv := LinearMap.congr_fun hop v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hv
    exact hv
  refine bhmvStateSpace.hom_ext_disjoint hc fun K hK => ?_
  have hL₁ := image_map_raise_subset L
  have h : Disjoint (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).image K.image := by
    rw [Canon.FramedLink.image_map]
    exact hK.symm.mono_left (image_mono (hL₁.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  rw [hΘ, map_smul, ← Canon.SkeinAlgebra.mk_map_raise L (o := oF.toOther), hΦ L₁ _ K hL₁ hK h,
    hΘ, Canon.SkeinAlgebra.mk_map_raise L, smul_smul]
  show _ • skeinOperator s ℂ A _ (BHMVSpace.mk s ℂ A _) = _
  rw [s.skeinOperator_map_raise ΦL hΦL π hπ he hc hec L K hK h]
  refine congrArg (fun r : ℂ => r • _) ?_
  have hu : sgn ((L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).union K h) =
      s₁ * sgn K := by
    exact hmul _ _ h
  rw [hu, Units.val_mul, Int.cast_mul, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- **The space of a splitting at an odd order is the state space of the standard handlebody**,
in such a way that the operators correspond for the links that are trivial modulo two in the
handlebody. -/
theorem exists_stateSpace_equiv_of_odd
    (ΦL : Canon.SkeinModule s.lowerOrientation.toOther ℂ A →ₗ[ℂ]
      Skein.SkeinModule s.lowerOrientation ℂ A)
    (hΦL : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      ΦL (Canon.SkeinModule.mk _ ℂ A L) = Skein.SkeinModule.mk s.lowerOrientation ℂ A V)
    (ΦS : Canon.SkeinModule s.orientation.toOther ℂ A →ₗ[ℂ] Skein.SkeinModule s.orientation ℂ A)
    (hΦS : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) SphereThree) V →
      ΦS (Canon.SkeinModule.mk _ ℂ A L) = Skein.SkeinModule.mk s.orientation ℂ A V)
    (π : Canon.SkeinAlgebra oF.toOther ℂ A →ₐ[ℂ] Skein.SkeinAlgebra oF ℂ A)
    (hπ : ∀ K U, thickeningClass K =
        Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) U →
      π (Canon.SkeinAlgebra.mk oF.toOther ℂ A K) =
        Skein.SkeinModule.mk (Skein.thickenedOrientation oF) ℂ A U)
    {N : ℕ} (hA : IsPrimitiveRoot (A : ℂ) N) (hN : Odd N) (hN3 : 3 ≤ N)
    {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c)
    (hec : ∀ q, e (c (Canon.Skein.raise q)) = s.collar (fromThickening q))
    [PathConnectedSpace (standardHandlebodyUnion [g])] (x₀ : standardHandlebodyUnion [g]) :
    ∃ Θ : bhmvStateSpace ℂ A [g] ≃ₗ[ℂ] BHMVSpace s ℂ A,
      Θ (bhmvStateSpace.vector ℂ A (FramedLink.emptyLink _ _)) = BHMVSpace.ofLink s ℂ A ∅ ∧
      ∀ L T, IsTQFTOperator hc L T →
        Canon.Skein.modTwoDegree x₀ ((L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
          Canon.Skein.injective_mfderiv_raise).map hc.contMDiff hc.injective
            hc.injective_mfderiv) = 1 →
        ∀ v, skeinOperator s ℂ A (π (Canon.SkeinAlgebra.mk oF.toOther ℂ A L)) (Θ v) = Θ (T v) := by
  obtain ⟨sgn, Θ, hΘs, hΘ, hmul, hdeg⟩ :=
    s.exists_twistedMap_of_odd ΦL hΦL ΦS hΦS hA hN hN3 he x₀
  -- the operators
  obtain ⟨Φ, hΦ⟩ := exists_algHom_isTQFTOperator (R := ℂ) (A := A) hc
  have key := s.skeinOperator_twistedMap ΦL hΦL π hπ he hc hec hmul hΘ hΦ
  -- injectivity
  have hne : BHMVSpace.ofLink s ℂ A ∅ ≠ 0 := s.mk_mk_empty_ne_zero ℂ A
  have hempty : Θ (bhmvStateSpace.vector ℂ A (FramedLink.emptyLink _ _)) =
      BHMVSpace.ofLink s ℂ A ∅ := by
    rw [hΘ, hdeg _ (Canon.Skein.modTwoDegree_empty (x₀ := x₀)), Units.val_one, Int.cast_one,
      one_smul]
    rw [Canon.SkeinModule.map_mk, hΦL _ ∅ (linkClass_eq_empty _ rfl)]
    rfl
  have hker : LinearMap.ker Θ = ⊥ := by
    refine (eq_bot_or_top_of_invariant_of_odd hc hA hN hN3 hΦ (LinearMap.ker Θ)
      fun L w hw => ?_).resolve_right fun h => hne ?_
    · have h := key L w
      rw [LinearMap.mem_ker.1 hw, map_zero] at h
      exact LinearMap.mem_ker.2 ((smul_eq_zero.1 h.symm).resolve_left
        (Int.cast_ne_zero.2 (Units.ne_zero _)))
    · rw [← hempty]
      exact LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
  refine ⟨LinearEquiv.ofBijective Θ ⟨LinearMap.ker_eq_bot.1 hker, hΘs⟩, hempty,
    fun L T hT hL v => ?_⟩
  show skeinOperator s ℂ A _ (Θ v) = Θ (T v)
  rw [key, hdeg _ hL, Units.val_one, Int.cast_one, one_smul, hT.unique (hΦ L)]

end WRT.HeegaardSplitting

end
