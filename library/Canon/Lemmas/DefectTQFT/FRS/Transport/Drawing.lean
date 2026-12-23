/-
The image of a drawn network under an isomorphism of world sheets.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.Lift
import Canon.Lemmas.DefectTQFT.FRS.Transport.Differential
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The image of a network

An isomorphism `f` of world sheets and a positive function `r` give `(x, t) ↦ (f x, r x * t)`,
which carries the connecting region onto the connecting region.  A network is pushed along it,
its framings divided by `r` so that vertical unit vectors stay vertical unit vectors.

## Main definitions

* `DefectTQFT.FRS.AmbientMap f`: the map of the products with the line.
* `DefectTQFT.FRS.CouponKind.push`: the kinds of coupons on the other world sheet.
* `DefectTQFT.FRS.Network.push`: the pushed network.
-/

open CategoryTheory MonoidalCategory MonObj Set Bundle
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A}

/-- A diffeomorphism `(x, t) ↦ (f x, ratio x * t)` over the isomorphism `f`, with positive
`ratio`. -/
structure AmbientMap (f : WorldSheet.Iso X Y) where
  /-- The factor. -/
  ratio : X.carrier → ℝ
  /-- The diffeomorphism. -/
  toDiffeomorph : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (Y.carrier × ℝ)
  ratio_pos : ∀ x, 0 < ratio x
  apply_eq : ∀ p, toDiffeomorph p = (f.toDiffeomorph p.1, ratio p.1 * p.2)

namespace AmbientMap

variable {f : WorldSheet.Iso X Y} (F : AmbientMap f)

/-- The factor is smooth. -/
theorem contMDiff_ratio : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F.ratio :=
  ((contMDiff_snd.comp F.toDiffeomorph.contMDiff).comp
    (contMDiff_id.prodMk (contMDiff_const (c := (1 : ℝ))))).congr fun x => by
      simp [F.apply_eq]

/-- The differential of the diffeomorphism. -/
theorem mfderiv_apply (p : X.carrier × ℝ) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph p v :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph p.1 v.1 : EuclideanSpace ℝ (Fin 2)),
        F.ratio p.1 * v.2 + p.2 * (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F.ratio p.1 v.1)) := by
  have h1 := ((f.toDiffeomorph.mdifferentiable (by simp) p.1).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I' := 𝓘(ℝ, ℝ)) p))
  have h2 := ((F.contMDiff_ratio.mdifferentiableAt (by simp) (x := p.1)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I' := 𝓘(ℝ, ℝ)) p)).mul (hasMFDerivAt_snd (I := 𝓡∂ 2) p)
  have h3 := (h1.prodMk h2).congr_of_eventuallyEq
    (f₁ := F.toDiffeomorph) (Filter.Eventually.of_forall fun q => F.apply_eq q)
  exact congrArg (fun L => L v) h3.mfderiv

/-- In the middle slice the differential is diagonal. -/
theorem mfderiv_apply_slice (x : X.carrier) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (x, 0) v :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x v.1 : EuclideanSpace ℝ (Fin 2)),
        F.ratio x * v.2) := by
  rw [F.mfderiv_apply]
  exact Prod.ext rfl ((congrArg _ (zero_mul _)).trans (add_zero _))

/-- The first component of the differential. -/
theorem fst_mfderiv (p : X.carrier × ℝ) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph p v :
        EuclideanSpace ℝ (Fin 2) × ℝ).1 =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph p.1 v.1 : EuclideanSpace ℝ (Fin 2)) := by
  rw [F.mfderiv_apply]

end AmbientMap

variable (f : WorldSheet.Iso X Y)

/-- An isomorphism carries the boundary onto the boundary. -/
theorem mem_boundary_iff (x : X.carrier) :
    f.toDiffeomorph x ∈ (𝓡∂ 2).boundary Y.carrier ↔ x ∈ (𝓡∂ 2).boundary X.carrier := by
  rw [← IsLocalDiffeomorph.preimage_boundary (by simp) f.toDiffeomorph.isLocalDiffeomorph,
    mem_preimage]

/-- An isomorphism carries the interior onto the interior. -/
theorem mem_interior_iff (x : X.carrier) :
    f.toDiffeomorph x ∈ (𝓡∂ 2).interior Y.carrier ↔ x ∈ (𝓡∂ 2).interior X.carrier := by
  rw [← (𝓡∂ 2).compl_boundary, ← (𝓡∂ 2).compl_boundary, mem_compl_iff, mem_compl_iff,
    mem_boundary_iff]

section Velocity

/-- The velocity of the image of a curve under a diffeomorphism of the thickened surfaces. -/
theorem curveVelocity_diffeomorph
    (Φ : (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (Y.carrier × ℝ))
    {ξ : ℝ → X.carrier × ℝ}
    (hξ : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ξ (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    curveVelocity (fun t => Φ (ξ t)) s =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ (ξ s) (curveVelocity ξ s) :=
  congrArg (fun L => L (1 : ℝ)) (mfderiv_comp_mfderivWithin s
    (Φ.mdifferentiable (by simp) _) ((hξ s hs).mdifferentiableWithinAt (by simp))
    ((uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt))

/-- The derivative of the image of a square under a diffeomorphism of the surfaces. -/
theorem squareDeriv_diffeomorph (φ : X.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier) {g : ℝ × ℝ → X.carrier}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g RibbonGraphB.unitSquare) {q : ℝ × ℝ}
    (hq : q ∈ RibbonGraphB.unitSquare) (v : ℝ × ℝ) :
    squareDeriv (fun z => φ (g z)) q v =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) φ (g q) (squareDeriv g q v) :=
  congrArg (fun L => L v) (mfderiv_comp_mfderivWithin q
    (φ.mdifferentiable (by simp) _) ((hg q hq).mdifferentiableWithinAt (by simp))
    ((((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
      ).uniqueMDiffWithinAt))

variable {f} (F : AmbientMap f)

/-- An attached end stays one. -/
theorem IsAttachedAt.push {ξ : ℝ → X.carrier × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {g : ℝ × ℝ → X.carrier} {e top : Bool} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hξ : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ ξ (Icc 0 1))
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g RibbonGraphB.unitSquare)
    (h : IsAttachedAt ξ ν g e top x) :
    IsAttachedAt (fun s => F.toDiffeomorph (ξ s))
      (fun s => (F.ratio (ξ s).1)⁻¹ • (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        F.toDiffeomorph (ξ s) (ν s) : EuclideanSpace ℝ (Fin 2) × ℝ))
      (fun q => f.toDiffeomorph (g q)) e top x := by
  obtain ⟨hp, ⟨a, β, hβ, hv⟩, hν⟩ := h
  have hlev : ∀ b : Bool, RibbonGraphB.level b ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp [RibbonGraphB.level]
  have hq : (x, RibbonGraphB.level top) ∈ RibbonGraphB.unitSquare := ⟨hx, hlev top⟩
  refine ⟨?_, ⟨a, β, hβ, ?_⟩, ?_⟩
  · show F.toDiffeomorph (ξ _) = _
    rw [hp, F.apply_eq]
    simp
  · rw [curveVelocity_diffeomorph F.toDiffeomorph hξ (hlev e),
      squareDeriv_diffeomorph f.toDiffeomorph hg hq, squareDeriv_diffeomorph f.toDiffeomorph hg hq]
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph
        (g (x, RibbonGraphB.level top), 0) w : EuclideanSpace ℝ (Fin 2) × ℝ)) hv
    have key : ∀ (p p' : X.carrier × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ), p = p' →
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph p w :
          EuclideanSpace ℝ (Fin 2) × ℝ) =
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph p' w := by
      rintro p _ w rfl
      rfl
    rw [key _ _ _ hp]
    refine ((ContinuousLinearMap.map_smul _ _ _).symm.trans e1).trans ?_
    rw [F.mfderiv_apply_slice, mul_zero]
    exact Prod.ext ((ContinuousLinearMap.map_add _ _ _).trans
      (congrArg₂ (· + ·) (ContinuousLinearMap.map_smul _ _ _)
        (ContinuousLinearMap.map_smul _ _ _))) rfl
  · show (F.ratio (ξ _).1)⁻¹ • _ = _
    rw [hν, hp, F.mfderiv_apply_slice]
    exact Prod.ext ((congrArg _ (map_zero _)).trans (smul_zero _))
      ((congrArg _ (_root_.mul_one _)).trans (inv_mul_cancel₀ (F.ratio_pos _).ne'))

end Velocity

variable [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}
  {f : WorldSheet.Iso X Y}

variable (f) in
/-- The kind of a coupon on the other world sheet. -/
def CouponKind.push : CouponKind X → CouponKind Y
  | .vertex => .vertex
  | .edge => .edge
  | .pair b => .pair (f.bulkEquiv b)
  | .bulkField b => .bulkField (f.bulkEquiv b)
  | .boundaryVertex x => .boundaryVertex ⟨f.toDiffeomorph x.1, (mem_boundary_iff f x.1).2 x.2.1,
      fun ⟨b, hb⟩ => x.2.2 ⟨f.bdryEquiv.symm b, f.toDiffeomorph.injective
        ((f.map_bdryPt _).trans (by rw [Equiv.apply_symm_apply, hb]; rfl))⟩⟩
  | .boundaryField b => .boundaryField (f.bdryEquiv b)

variable (f) in
omit [RightRigidCategory C] in
/-- Different kinds stay different. -/
theorem CouponKind.push_injective : Function.Injective (CouponKind.push f) := by
  intro a b h
  cases a <;> cases b <;> simp_all [CouponKind.push, Subtype.ext_iff]

/-- **The pushed network.** -/
def Network.push (N : Network X) (F : AmbientMap f) : Network Y where
  graph := N.graph
  colouring := N.colouring
  kind c := (N.kind c).push f
  strand r s := F.toDiffeomorph (N.strand r s)
  framing r s := (F.ratio (N.strand r s).1)⁻¹ • (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (N.strand r s) (N.framing r s) :
      EuclideanSpace ℝ (Fin 2) × ℝ)
  plaque c q := f.toDiffeomorph (N.plaque c q)
  dir_eq := N.dir_eq
  annular_eq := N.annular_eq
  strand_contMDiffOn r := F.toDiffeomorph.contMDiff.comp_contMDiffOn (N.strand_contMDiffOn r)
  framing_continuousOn r := by
    have h1 : ContinuousOn (fun s => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        F.toDiffeomorph (⟨N.strand r s, N.framing r s⟩ :
          TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X.carrier × ℝ))) (Icc 0 1) :=
      (F.toDiffeomorph.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
        (N.framing_continuousOn r)
    have hc : ContinuousOn (fun s => (F.ratio (N.strand r s).1)⁻¹) (Icc 0 1) :=
      ContinuousOn.inv₀ (F.contMDiff_ratio.continuous.comp_continuousOn
        (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn))
          fun s _ => (F.ratio_pos _).ne'
    intro s hs
    obtain ⟨hb, ht⟩ :=
      (FiberBundle.continuousWithinAt_totalSpace (EuclideanSpace ℝ (Fin 2) × ℝ) _).1 (h1 s hs)
    refine (FiberBundle.continuousWithinAt_totalSpace (EuclideanSpace ℝ (Fin 2) × ℝ) _).2 ⟨hb, ?_⟩
    set e := trivializationAt (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) (F.toDiffeomorph (N.strand r s)) with he
    have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s,
        F.toDiffeomorph (N.strand r t) ∈ e.baseSet :=
      hb.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
    refine ((hc s hs).smul ht).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hev] with t ht'
      exact (e.linear ℝ ht').map_smul _ _
    · exact (e.linear ℝ (mem_baseSet_trivializationAt _ _ _)).map_smul _ _
  framing_independent r s hs := by
    rw [curveVelocity_diffeomorph F.toDiffeomorph (N.strand_contMDiffOn r) hs]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    set L := F.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (N.strand r s)
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (N.framing_independent r s hs) a
      (b * (F.ratio (N.strand r s).1)⁻¹) (L.injective (a₂ := 0)
        (((L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul a _) ((L.map_smul _ _).trans
          (mul_smul b _ _)))).trans (hab.trans L.map_zero.symm)))
    exact ⟨h1, (mul_eq_zero.1 h2).resolve_right (inv_ne_zero (F.ratio_pos _).ne')⟩
  plaque_contMDiffOn c := f.toDiffeomorph.contMDiff.comp_contMDiffOn (N.plaque_contMDiffOn c)
  plaque_interior c q hq := (mem_interior_iff f _).2 (N.plaque_interior c q hq)
  plaque_positive c q hq := by
    rw [squareDeriv_diffeomorph f.toDiffeomorph (N.plaque_contMDiffOn c) hq,
      squareDeriv_diffeomorph f.toDiffeomorph (N.plaque_contMDiffOn c) hq]
    exact (isPositivePair_map_iff f.preserves).2 (N.plaque_positive c q hq)
  plaque_injective c c' q hq q' hq' h :=
    N.plaque_injective c c' q hq q' hq' (f.toDiffeomorph.injective h)
  strand_injective r r' s hs s' hs' h :=
    N.strand_injective r r' s hs s' hs' (F.toDiffeomorph.injective h)
  strand_plaque r c s hs q hq h := N.strand_plaque r c s hs q hq (F.toDiffeomorph.injective
    (h.trans ((F.apply_eq (N.plaque c q, 0)).trans (by simp)).symm))
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := N.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    exact ⟨h3.1, fun {b x} hbx => (h3.2 hbx).push F
      (Ioo_subset_Icc_self (h2 x (List.of_mem_zip hbx).2))
      (N.strand_contMDiffOn b.1) (N.plaque_contMDiffOn c)⟩

end DefectTQFT.FRS

end
