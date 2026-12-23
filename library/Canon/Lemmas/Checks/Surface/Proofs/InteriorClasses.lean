/-
Mapping classes of a surface and of its interior without the marked points.
-/
import Canon.Lemmas.Manifold.FamilyFollow
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.StatementNotions.OpenModuli.CollarReading
import Canon.Lemmas.Surface.NielsenThurston

/-!
# Restriction to the interior without the marked points

A diffeomorphism of a surface with boundary and marked points restricts to the interior less the
marked points.  The systems of essential curves are the same, and smooth isotopies restrict.  So the
restriction of a periodic class is periodic.  A class is reducible exactly when its restriction is.

## Main results

* `Checks.NielsenThurston.isPeriodic_restrict`
* `Checks.NielsenThurston.isReducible_restrict`, `Checks.NielsenThurston.isReducible_of_restrict`
-/

open Set Function Manifold TopologicalSpace Surface
open StableMappingClass.EarleEells StatementNotions.OpenModuli
open scoped Manifold ContDiff

noncomputable section

namespace Checks.NielsenThurston

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {P : Set S}
  {W : Opens S}

/-- A homeomorphism between the open parts of two manifolds carries systems of essential curves to
systems of essential curves. -/
theorem isEssentialCurveSystem_image {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {Q : Set M} (j : ↥(I.interior S \ P) ≃ₜ ↥(I.interior M \ Q)) {C : Set S}
    (hC : IsEssentialCurveSystem I P C) :
    IsEssentialCurveSystem I Q (Subtype.val '' (j '' (Subtype.val ⁻¹' C))) := by
  obtain ⟨n, c, hc, hd, rfl, x, hx⟩ := hC
  refine ⟨n, fun i => j '' c i, fun i => ⟨(isSimpleClosedCurve_image_homeomorph j _).2 (hc i).1,
    fun h => (hc i).2.1 ((CurveSystem.isContractibleCurve_image_homeomorph_iff j _).1 h),
    fun h => (hc i).2.2 ((EssentialCurve.isPeripheralLoop_image_homeomorph_iff j _).1 h)⟩,
    fun i k hik => (disjoint_image_iff j.injective).2 (hd hik), ?_, ?_⟩
  · rw [← image_iUnion, preimage_image_eq _ Subtype.val_injective, image_iUnion, image_iUnion]
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, _, ⟨y, hx, rfl⟩, rfl⟩

/-- The systems of essential curves of a manifold are those of its interior less the marked
points. -/
theorem isEssentialCurveSystem_restrict_iff [BoundarylessManifold I W]
    (hW : (W : Set S) = I.interior S \ P) {C : Set W} :
    IsEssentialCurveSystem I P (Subtype.val '' C) ↔ IsEssentialCurveSystem I (∅ : Set W) C := by
  have h1 : ∀ x : W, x ∈ I.interior W \ (∅ : Set W) := fun x =>
    ⟨BoundarylessManifold.isInteriorPoint, notMem_empty x⟩
  let j : ↥(I.interior W \ (∅ : Set W)) ≃ₜ ↥(I.interior S \ P) :=
    { toFun := fun x => ⟨x.1, hW.subset x.1.2⟩
      invFun := fun y => ⟨⟨y.1, hW.symm.subset y.2⟩, h1 _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  constructor <;> intro h
  · have e : Subtype.val '' (j.symm '' (Subtype.val ⁻¹' (Subtype.val '' C))) = C := by
      ext x
      refine ⟨?_, fun hx => ⟨_, ⟨j ⟨x, h1 x⟩, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩⟩
      rintro ⟨_, ⟨y, ⟨z, hz, hzy⟩, rfl⟩, rfl⟩
      exact (show z = (j.symm y : W) from Subtype.ext hzy) ▸ hz
    exact e ▸ isEssentialCurveSystem_image j.symm h
  · have e : Subtype.val '' (j '' (Subtype.val ⁻¹' C)) = (Subtype.val '' C : Set S) := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨⟨y, h1 y⟩, hy, rfl⟩, rfl⟩
    exact e ▸ isEssentialCurveSystem_image j h

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S}

/-- Diffeomorphisms that preserve the marked points keep the interior without them. -/
theorem mem_iff_apply_mem (hW : (W : Set S) = I.interior S \ P) {f : S ≃ₜ S}
    (hf : f ∈ orientationPreserving o ⊓ Homeomorph.preserving P) (x : S) : x ∈ W ↔ f x ∈ W := by
  let φ : S ≃ₘ^∞⟮I, I⟯ S := ⟨f.toEquiv, hf.1.1, hf.1.2.1⟩
  have hP : f '' P = P := hf.2
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, hW]
  refine and_congr ((φ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)) (not_congr ?_)
  conv_rhs => rw [← hP, f.injective.mem_set_image]

/-- The restriction of a diffeomorphism that preserves the marked points. -/
theorem exists_restrict (hW : (W : Set S) = I.interior S \ P) {f : S ≃ₜ S}
    (hf : f ∈ orientationPreserving o ⊓ Homeomorph.preserving P) :
    ∃ f' : W ≃ₜ W, ∀ x, (f' x : S) = f x :=
  ⟨f.subtype (mem_iff_apply_mem hW hf), fun _ => rfl⟩

variable [BoundarylessManifold I W]

/-- Smooth isotopies restrict to the interior without the marked points. -/
theorem smoothIsotopicThrough_restrict (hW : (W : Set S) = I.interior S \ P) {f g : S ≃ₜ S}
    (h : SmoothIsotopicThrough I (orientationPreserving o ⊓ Homeomorph.preserving P) f g)
    {f' g' : W ≃ₜ W} (hf : ∀ x, (f' x : S) = f x) (hg : ∀ x, (g' x : S) = g x) :
    SmoothIsotopicThrough I (diffeoGroup (o.restrictOpens W) (∅ : Set W)) f' g' := by
  obtain ⟨F, hF, hFs, rfl, rfl⟩ := h
  have hloc : IsLocalDiffeomorph I I ∞ (Subtype.val : W → S) :=
    Manifold.isLocalDiffeomorph_subtype_val W
  have hs : ∀ t, ContMDiff I I ∞ ((F t).subtype (mem_iff_apply_mem hW (hF t))) := fun t =>
    (hloc.contMDiff_comp_iff_left ((F t).subtype (mem_iff_apply_mem hW (hF t))).continuous).1
      ((hF t).1.1.comp hloc.contMDiff)
  have hs' : ∀ t, ContMDiff I I ∞ ((F t).subtype (mem_iff_apply_mem hW (hF t))).symm := fun t =>
    (hloc.contMDiff_comp_iff_left ((F t).subtype (mem_iff_apply_mem hW (hF t))).symm.continuous).1
      ((hF t).1.2.1.comp hloc.contMDiff)
  refine ⟨fun t => (F t).subtype (mem_iff_apply_mem hW (hF t)), fun t => ⟨⟨⟨hs t, hs' t,
    Manifold.Orientation.preserves_restrictOpens_of_comp (fun _ => rfl)
      (fun v => (hs t).mdifferentiable (by simp) v)
      (fun x _ => (hF t).1.1.mdifferentiable (by simp) x) fun x _ => (hF t).1.2.2 x⟩,
      fun x hx => ?_⟩, image_empty _⟩, ?_, Homeomorph.ext fun x => Subtype.ext (hf x).symm,
    Homeomorph.ext fun x => Subtype.ext (hg x).symm⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · exact (hloc.contMDiff_comp_iff_left (Continuous.subtype_mk (hFs.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _)).1
      (hFs.comp (contMDiff_fst.prodMk (hloc.contMDiff.comp contMDiff_snd)))

variable {ψ : diffeoGroup o P} {k : diffeoGroup (o.restrictOpens W) (∅ : Set W)}

omit [BoundarylessManifold I W] in
/-- The powers of the restriction are the restrictions of the powers. -/
theorem pow_restrict (hk : ∀ x, ((k : W ≃ₜ W) x : S) = (ψ : S ≃ₜ S) x) (m : ℕ) (x : W) :
    (((k : W ≃ₜ W) ^ m) x : S) = ((ψ : S ≃ₜ S) ^ m) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (ih _).trans (congrArg ((ψ : S ≃ₜ S) ^ m) (hk x))

/-- The restriction of a periodic class is periodic. -/
theorem isPeriodic_restrict (hW : (W : Set S) = I.interior S \ P)
    (hk : ∀ x, ((k : W ≃ₜ W) x : S) = (ψ : S ≃ₜ S) x)
    (h : Mod.IsPeriodic (QuotientGroup.mk ψ : Mod o P)) :
    Mod.IsPeriodic (QuotientGroup.mk k : Mod (o.restrictOpens W) (∅ : Set W)) := by
  obtain ⟨m, hm, h⟩ := (Mod.isPeriodic_mk_iff ψ).1 h
  exact (Mod.isPeriodic_mk_iff k).2 ⟨m, hm, (smoothIsotopicThrough_restrict hW h
    (pow_restrict hk m) fun _ => rfl).mono diffeoGroup_le⟩

/-- The restriction of a reducible class is reducible. -/
theorem isReducible_restrict (hW : (W : Set S) = I.interior S \ P)
    (hk : ∀ x, ((k : W ≃ₜ W) x : S) = (ψ : S ≃ₜ S) x)
    (h : Mod.IsReducible (QuotientGroup.mk ψ : Mod o P)) :
    Mod.IsReducible (QuotientGroup.mk k : Mod (o.restrictOpens W) (∅ : Set W)) := by
  obtain ⟨f, hf, C, hC, hfC⟩ := h
  have hCW : Subtype.val '' (Subtype.val ⁻¹' C : Set W) = C :=
    image_preimage_eq_of_subset fun x hx => ⟨⟨x, hW.symm.subset (hC.subset hx)⟩, rfl⟩
  obtain ⟨f', hf'⟩ := exists_restrict hW (diffeoGroup_le f.2)
  have h := smoothIsotopicThrough_restrict hW ((Mod.mk_eq_mk_iff.1 hf).mono diffeoGroup_le) hf' hk
  refine ⟨⟨f', h.mem_left⟩, Mod.mk_eq_mk_iff.2 h, Subtype.val ⁻¹' C,
    (isEssentialCurveSystem_restrict_iff hW).1 (hCW.symm ▸ hC),
    Subtype.val_injective.image_injective ?_⟩
  rw [hCW]
  conv_rhs => rw [← hfC, ← hCW]
  rw [image_image, image_image]
  exact image_congr fun x _ => hf' x

variable [FiniteDimensional ℝ E] [T2Space S] [SecondCountableTopology S]

/-- A diffeomorphism of the interior without the marked points that is isotopic to the identity
agrees on a compact set with a diffeomorphism of the manifold that is isotopic to the identity and
moves only the interior without the marked points. -/
theorem exists_smoothIsotopicThrough_eqOn (hW : (W : Set S) = I.interior S \ P) {f : W ≃ₜ W}
    (h : SmoothIsotopicThrough I (diffeoGroup (o.restrictOpens W) (∅ : Set W)) f 1) {K : Set W}
    (hK : IsCompact K) :
    ∃ g : S ≃ₜ S, SmoothIsotopicThrough I (diffeoGroup o P) g 1 ∧ (∀ x ∉ W, g x = x) ∧
      ∀ x ∈ K, g x = f x := by
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨F, hF, hFs, hF0, rfl⟩ := h.symm
  obtain ⟨θ, hθ, hθ0, ⟨C, hC, hθC⟩, hθK⟩ := exists_supported_isotopy_eqOn (J := I) hFs
    (fun t => contMDiff_symm_of_mem_diffeoGroup (hF t)) hF0 hK
  let B : Move I ℝ W := {
    toFun := fun q => θ q.1 q.2
    invFun := fun q => (θ q.1).symm q.2
    contMDiff_toFun := hθ
    contMDiff_invFun := fun q => contMDiffAt_symm_family hθ BoundarylessManifold.isInteriorPoint
    left_inv := fun t => (θ t).symm_apply_apply
    right_inv := fun t => (θ t).apply_symm_apply
    exists_support := ⟨C, hC, fun t y hy => hθC t y hy⟩ }
  obtain ⟨A, hA, hAW, -⟩ := B.exists_implant (I := I) Subtype.val_injective
    (Manifold.isLocalDiffeomorph_subtype_val W)
  rw [Subtype.range_coe] at hAW
  have hA0 : ∀ x, A.toFun (0, x) = x := fun x => by
    by_cases hx : x ∈ W
    · exact (hA 0 ⟨x, hx⟩).trans (congrArg Subtype.val (hθ0 _))
    · exact hAW 0 x hx
  refine ⟨(member A 1).toHomeomorph, SmoothIsotopicThrough.symm ⟨fun t => (member A t).toHomeomorph,
    fun t => ⟨⟨⟨(member A t).contMDiff, (member A t).symm.contMDiff,
      o.preserves_of_diffeomorph_family (member A) A.contMDiff_toFun (Diffeomorph.ext hA0) t⟩,
      fun x hx => hAW t x fun h => ?_⟩, (image_congr fun p hp => hAW t p fun h => ?_).trans
        (image_id P)⟩, A.contMDiff_toFun, Homeomorph.ext hA0, rfl⟩, hAW 1, fun x hx =>
    (hA 1 x).trans (congrArg Subtype.val (hθK hx))⟩
  · exact (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hW.subset h).1 hx
  · exact (hW.subset h).2 hp

/-- A diffeomorphism with a reducible restriction to the interior without the marked points has a
reducible class. -/
theorem isReducible_of_restrict (hW : (W : Set S) = I.interior S \ P)
    (hk : ∀ x, ((k : W ≃ₜ W) x : S) = (ψ : S ≃ₜ S) x)
    (h : Mod.IsReducible (QuotientGroup.mk k : Mod (o.restrictOpens W) (∅ : Set W))) :
    Mod.IsReducible (QuotientGroup.mk ψ : Mod o P) := by
  obtain ⟨f, hf, C, hC, hfC⟩ := h
  have hCc : IsCompact C := by
    obtain ⟨n, c, hc, -, rfl, -⟩ := hC
    exact isCompact_iUnion fun i => (hc i).1.isCompact.image continuous_subtype_val
  have h1 := (Mod.mk_eq_mk_iff.1 hf).mul (.refl (inv_mem k.2) (contMDiff_of_mem_diffeoGroup
    (inv_mem k.2)))
  rw [mul_inv_cancel] at h1
  obtain ⟨g, hg, -, hgK⟩ := exists_smoothIsotopicThrough_eqOn hW h1
    (hCc.image (k : W ≃ₜ W).continuous)
  refine ⟨⟨g, hg.mem_left⟩ * ψ, ?_, Subtype.val '' C,
    (isEssentialCurveSystem_restrict_iff hW).2 hC, ?_⟩
  · rw [QuotientGroup.mk_mul, show (QuotientGroup.mk (⟨g, hg.mem_left⟩ : diffeoGroup o P) :
      Mod o P) = 1 from Mod.mk_eq_mk_iff.2 hg, one_mul]
  · conv_rhs => rw [← hfC]
    rw [image_image, image_image]
    refine image_congr fun x hx => ?_
    have h2 := hgK ((k : W ≃ₜ W) x) ⟨x, hx, rfl⟩
    rw [hk] at h2
    refine h2.trans (congrArg (fun y => ((f : W ≃ₜ W) y : S)) ?_)
    exact (k : W ≃ₜ W).symm_apply_apply x

end Checks.NielsenThurston
