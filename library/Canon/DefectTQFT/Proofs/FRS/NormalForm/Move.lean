/-
Networks moved by diffeomorphisms of the product with the line.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Compare
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Agree

/-!
# Moving networks

A diffeomorphism of `X × ℝ` which near the coupons of a network keeps the middle slice and its
vertical vectors moves the network to a network.  If it keeps the connecting region, fixes the
double and preserves the orientation, both networks have the same vectors.

## Main definitions

* `DefectTQFT.FRS.Network.Motion N`: the diffeomorphisms which move `N` to a network.
* `DefectTQFT.FRS.Network.Motion.moved`: the moved network.

## Main results

* `DefectTQFT.FRS.Network.Motion.haveEqualVectors`: equal vectors.
-/

open CategoryTheory MonoidalCategory MonObj Set DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- A diffeomorphism of `X × ℝ` which near the coupons of `N` is `(x, 0) ↦ (base x, 0)` on the
slice and fixes the vertical unit vectors there. -/
structure Motion (N : Network X) where
  /-- The diffeomorphism. -/
  toDiffeomorph :
    (X.carrier × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X.carrier × ℝ)
  /-- Its restriction to the slice near the coupons. -/
  base : X.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ X.carrier
  preserves_base : X.orientation.Preserves X.orientation base
  slice : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, ∀ᶠ x in 𝓝 (N.plaque c q),
    toDiffeomorph (x, 0) = (base x, 0)
  vertical : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare,
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) toDiffeomorph (N.plaque c q, 0)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1)

namespace Motion

variable {N : Network X} (F : N.Motion)

/-- On the slice at a coupon the differential is that of the restriction. -/
theorem mfderiv_slice {c : Fin N.graph.coupons} {q : ℝ × ℝ} (hq : q ∈ RibbonGraphB.unitSquare)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (N.plaque c q, 0)
      ((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) F.base (N.plaque c q) v : EuclideanSpace ℝ (Fin 2)), 0) := by
  set x := N.plaque c q
  have hi : MDifferentiableAt (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y : X.carrier => (y, (0 : ℝ)))
      x := mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hb : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) F.base x := F.base.mdifferentiable (by simp) x
  have h1 := mfderiv_comp_apply x (F.toDiffeomorph.mdifferentiable (by simp) (x, 0)) hi v
  have hev : (F.toDiffeomorph ∘ fun y : X.carrier => (y, (0 : ℝ))) =ᶠ[𝓝 x]
      fun y => (F.base y, (0 : ℝ)) := F.slice c q hq
  have e1 : (mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y : X.carrier => (y, (0 : ℝ))) x v :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (v, 0) :=
    (congrArg (fun L => L v) ((hasMFDerivAt_id (I := 𝓡∂ 2) x).prodMk
      (hasMFDerivAt_const (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x)).mfderiv :)
  have e2 : (mfderiv (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y : X.carrier => (F.base y, (0 : ℝ))) x v :
      EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv (𝓡∂ 2) (𝓡∂ 2) F.base x v : EuclideanSpace ℝ (Fin 2)), 0) :=
    (congrArg (fun L => L v) (hb.hasMFDerivAt.prodMk
      (hasMFDerivAt_const (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) x)).mfderiv :)
  have e3 := congrArg (fun L => L v) (hev.mfderiv_eq (I := 𝓡∂ 2) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)))
  exact ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) × ℝ =>
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (x, 0) w :
      EuclideanSpace ℝ (Fin 2) × ℝ)) e1).symm.trans h1.symm).trans (e3.trans e2)

/-- A moved attached end is attached. -/
theorem isAttachedAt {r : Fin N.graph.ribbons} {c : Fin N.graph.coupons} {e top : Bool} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1)
    (h : IsAttachedAt (N.strand r) (N.framing r) (N.plaque c) e top x) :
    IsAttachedAt (fun s => F.toDiffeomorph (N.strand r s))
      (fun s => (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph
        (N.strand r s) (N.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ))
      (fun q => F.base (N.plaque c q)) e top x := by
  obtain ⟨hp, ⟨a, β, hβ, hv⟩, hν⟩ := h
  have hlev : ∀ b : Bool, RibbonGraphB.level b ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b <;> simp [RibbonGraphB.level]
  have hq : (x, RibbonGraphB.level top) ∈ RibbonGraphB.unitSquare := ⟨hx, hlev top⟩
  have key : ∀ (p p' : X.carrier × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ), p = p' →
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph p w :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph p' w := by
    rintro p _ w rfl
    rfl
  refine ⟨?_, ⟨a, β, hβ, ?_⟩, ?_⟩
  · show F.toDiffeomorph (N.strand r _) = _
    rw [hp, (F.slice c _ hq).self_of_nhds]
  · rw [curveVelocity_diffeomorph F.toDiffeomorph (N.strand_contMDiffOn r) (hlev e),
      squareDeriv_diffeomorph F.base (N.plaque_contMDiffOn c) hq,
      squareDeriv_diffeomorph F.base (N.plaque_contMDiffOn c) hq, key _ _ _ hp]
    refine ((ContinuousLinearMap.map_smul _ _ _).symm.trans (congrArg
      (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (N.plaque c (x, RibbonGraphB.level top), 0) w :
          EuclideanSpace ℝ (Fin 2) × ℝ)) hv)).trans ?_
    rw [F.mfderiv_slice hq]
    exact Prod.ext ((ContinuousLinearMap.map_add _ _ _).trans
      (congrArg₂ (· + ·) (ContinuousLinearMap.map_smul _ _ _)
        (ContinuousLinearMap.map_smul _ _ _))) rfl
  · show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (N.strand r _)
      (N.framing r _) : EuclideanSpace ℝ (Fin 2) × ℝ) = _
    rw [hν, key _ _ _ hp, F.vertical c _ hq]

/-- **The moved network.** -/
def moved : Network X where
  graph := N.graph
  colouring := N.colouring
  kind := N.kind
  strand r s := F.toDiffeomorph (N.strand r s)
  framing r s := (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph
    (N.strand r s) (N.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ)
  plaque c q := F.base (N.plaque c q)
  dir_eq := N.dir_eq
  annular_eq := N.annular_eq
  strand_contMDiffOn r := F.toDiffeomorph.contMDiff.comp_contMDiffOn (N.strand_contMDiffOn r)
  framing_continuousOn r :=
    (F.toDiffeomorph.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
      (N.framing_continuousOn r)
  framing_independent r s hs := by
    rw [curveVelocity_diffeomorph F.toDiffeomorph (N.strand_contMDiffOn r) hs]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    set L := F.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (N.strand r s)
    exact LinearIndependent.pair_iff.1 (N.framing_independent r s hs) a b
      (L.injective (a₂ := 0) (((L.map_add _ _).trans
        (congrArg₂ (· + ·) (L.map_smul a _) (L.map_smul b _))).trans (hab.trans L.map_zero.symm)))
  plaque_contMDiffOn c := F.base.contMDiff.comp_contMDiffOn (N.plaque_contMDiffOn c)
  plaque_interior c q hq := by
    have h := N.plaque_interior c q hq
    rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff] at h ⊢
    rw [← IsLocalDiffeomorph.preimage_boundary (by simp) F.base.isLocalDiffeomorph] at h
    exact h
  plaque_positive c q hq := by
    rw [squareDeriv_diffeomorph F.base (N.plaque_contMDiffOn c) hq,
      squareDeriv_diffeomorph F.base (N.plaque_contMDiffOn c) hq]
    exact (isPositivePair_map_iff F.preserves_base).2 (N.plaque_positive c q hq)
  plaque_injective c c' q hq q' hq' h :=
    N.plaque_injective c c' q hq q' hq' (F.base.injective h)
  strand_injective r r' s hs s' hs' h :=
    N.strand_injective r r' s hs s' hs' (F.toDiffeomorph.injective h)
  strand_plaque r c s hs q hq h := N.strand_plaque r c s hs q hq (F.toDiffeomorph.injective
    (h.trans (F.slice c q hq).self_of_nhds.symm))
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := N.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    exact ⟨h3.1, fun {b x} hbx =>
      F.isAttachedAt (Ioo_subset_Icc_self (h2 x (List.of_mem_zip hbx).2)) (h3.2 hbx)⟩

/-- The coupons of the moved network are the images of the coupons. -/
theorem couponFigure_moved :
    F.moved.couponFigure = (fun w => (F.toDiffeomorph ∘ w.1, w.2)) '' N.couponFigure := by
  have hsame : ∀ c, (fun q : RibbonGraphB.unitSquare =>
      (F.moved.plaque c (q : ℝ × ℝ), (0 : ℝ))) =
      F.toDiffeomorph ∘ fun q : RibbonGraphB.unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ)) :=
    fun c => funext fun q => (F.slice c q q.2).self_of_nhds.symm
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨c, hw, hc⟩
    refine ⟨(F.toDiffeomorph.symm ∘ w.1, w.2), ⟨c, hw, ?_⟩, ?_⟩
    · obtain ⟨ρ, hρ, hρ'⟩ := hc
      refine ⟨ρ, fun q => ?_, hρ'⟩
      show F.toDiffeomorph.symm (w.1 q) = _
      rw [hρ q, hsame c]
      exact F.toDiffeomorph.symm_apply_apply _
    · exact Prod.ext (funext fun q => F.toDiffeomorph.apply_symm_apply _) rfl
  · rintro ⟨w, ⟨c, hw, hc⟩, rfl⟩
    obtain ⟨ρ, hρ, hρ'⟩ := hc
    refine ⟨c, hw, ρ, fun q => ?_, hρ'⟩
    show F.toDiffeomorph (w.1 q) = _
    rw [hρ q, hsame c]
    rfl

/-- The ribbons of the moved network in the open region are the images of the ribbons. -/
theorem strandFigure_moved {h : X.carrier → ℝ}
    (hopen : ∀ p, (F.toDiffeomorph p).2 ^ 2 < h (F.toDiffeomorph p).1 ↔ p.2 ^ 2 < h p.1) :
    F.moved.strandFigure h = movePoint F.toDiffeomorph '' N.strandFigure h := by
  have hvel : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, curveVelocity (F.moved.strand r) s =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (N.strand r s)
        (curveVelocity (N.strand r) s) := fun r s hs =>
    curveVelocity_diffeomorph F.toDiffeomorph (N.strand_contMDiffOn r) hs
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨r, s, hs, hin, a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨r, s, hs, (hopen _).1 hin, a, ha, b, hb, c, rfl⟩, ?_⟩
    obtain ⟨h1, h2⟩ := map_combination (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      F.toDiffeomorph (N.strand r s)) a b c (curveVelocity (N.strand r) s) (N.framing r s)
    exact figurePoint_ext rfl (h1.trans (congrArg (a • ·) (hvel r s hs).symm))
      (h2.trans (congrArg (b • _ + c • ·) (hvel r s hs).symm))
  · rintro ⟨_, ⟨r, s, hs, hin, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨r, s, hs, (hopen _).2 hin, a, ha, b, hb, c, ?_⟩
    obtain ⟨h1, h2⟩ := map_combination (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      F.toDiffeomorph (N.strand r s)) a b c (curveVelocity (N.strand r) s) (N.framing r s)
    exact figurePoint_ext rfl (h1.trans (congrArg (a • ·) (hvel r s hs).symm))
      (h2.trans (congrArg (b • _ + c • ·) (hvel r s hs).symm))

end Motion

end

/-- The inverse differential undoes the differential. -/
theorem mfderiv_symm_mfderiv {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    (Φ : M ≃ₘ⟮I, I'⟯ M') (x : M) (v : TangentSpace I x) :
    (mfderiv I' I Φ.symm (Φ x) (mfderiv I I' Φ x v) : E) = v := by
  rw [← mfderiv_comp_apply x (Φ.symm.mdifferentiable (by simp) (Φ x))
    (Φ.mdifferentiable (by simp) x) v, show (Φ.symm ∘ Φ : M → M) = id from
      funext Φ.symm_apply_apply, mfderiv_id]
  rfl

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {N : Network X}

/-- **A moved network has the same vectors**, if the diffeomorphism preserves the orientation,
keeps the region and fixes the double. -/
theorem Motion.haveEqualVectors (F : N.Motion)
    (hΦ : (X.orientation.prod realLine).Preserves (X.orientation.prod realLine) F.toDiffeomorph)
    (hregion : ∀ p, (F.toDiffeomorph p).2 ^ 2 ≤ D.height (F.toDiffeomorph p).1 ↔
      p.2 ^ 2 ≤ D.height p.1)
    (hfix : ∀ s, F.toDiffeomorph (D.incl s) = D.incl s) :
    HaveEqualVectors Z.map Z.unit D N F.moved := by
  set Φ := F.toDiffeomorph with hΦdef
  have himage : Φ '' {p | p.2 ^ 2 ≤ D.height p.1} = {p | p.2 ^ 2 ≤ D.height p.1} := by
    ext q
    refine ⟨?_, fun hq => ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hregion p).2 hp
    · exact (hregion _).1 (by rwa [Φ.apply_symm_apply])
  have hlevel : ∀ p, (Φ p).2 ^ 2 = D.height (Φ p).1 ↔ p.2 ^ 2 = D.height p.1 := by
    refine fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨s, hs⟩ : Φ p ∈ range D.incl := D.range_incl.symm ▸ hp
      rw [show p = D.incl s from Φ.injective (hs.symm.trans (hfix s).symm)]
      exact D.range_incl.subset (mem_range_self s)
    · obtain ⟨s, rfl⟩ : p ∈ range D.incl := D.range_incl.symm ▸ hp
      rw [hfix s]
      exact hp
  have hopen : ∀ p, (Φ p).2 ^ 2 < D.height (Φ p).1 ↔ p.2 ^ 2 < D.height p.1 := fun p => by
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hregion p, Ne, Ne, hlevel p]
  have hs := F.strandFigure_moved hopen
  have hc := F.couponFigure_moved
  refine ⟨⟨fun ⟨M, hM⟩ => ⟨M, hM.of_movePoint Φ hΦ himage hfix hs.symm hc.symm⟩,
    fun ⟨M, hM⟩ => ⟨M, hM.of_movePoint Φ.symm ?_ ?_ ?_ ?_ ?_⟩⟩,
    fun M M' hM hM' => hM.fillingVector_eq_of_movePoint Z hM' Φ hΦ himage hfix hs.symm hc.symm⟩
  · exact hΦ.of_inverse Φ.apply_symm_apply (Φ.mdifferentiable (by simp))
      (Φ.symm.mdifferentiable (by simp))
  · conv_lhs => rw [← himage]
    rw [image_image]
    simp
  · intro s
    conv_lhs => rw [← hfix s]
    exact Φ.symm_apply_apply _
  · rw [hs, image_image]
    refine (image_congr fun z _ => ?_).trans (image_id _)
    exact figurePoint_ext (Φ.symm_apply_apply _) (mfderiv_symm_mfderiv Φ z.1 z.2.1)
      (mfderiv_symm_mfderiv Φ z.1 z.2.2.1)
  · rw [hc, image_image]
    refine Eq.trans (image_congr (g := id) fun w _ => ?_) (image_id _)
    exact Prod.ext (funext fun q => Φ.symm_apply_apply (w.1 q)) rfl

end DefectTQFT.FRS.Network

end
