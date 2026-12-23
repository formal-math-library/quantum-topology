/-
Cylinders over decorated surfaces read in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Cylinder.Bordism
import Canon.Bridge.Proofs.CGP.State.Cylinder.Carried
import Canon.Bridge.Proofs.CGP.State.StrandVector

/-!
# Cylinders with vertical ribbons read in the other part of the library

Let a decorated cobordism of the other part of the library read one of this library: the same bordism and
weight, the graph on the same points with bands on the side of the drawn framings, and minus the
class.  If the latter is a cylinder over a decorated surface with the vertical ribbons, entered
through a map that carries the decorations, then the former has the product structure of the
other part of the library and its graph is carried onto the vertical one; if the class is also the pull-back
along the projection, it is diffeomorphic to every mapping cylinder of that map.

## Main definitions

* `CGP.DecoratedCobordism.IsPlainReading M W J`: `W` reads `M` through `J`, as far as cobordisms
  without coupons need.

## Main results

* `CGP.DecoratedCobordism.IsPlainReading.exists_productStructure`: the product structure.
* `CGP.DecoratedCobordism.IsPlainReading.isDiffeomorphic`: **mapping cylinders go to mapping
  cylinders**, up to diffeomorphism.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

namespace DecoratedCobordism

variable {S S' : DecoratedSurface r}

/-- `W` reads `M` through `J`, as far as cobordisms without coupons need: the bordism and weight
are those of `M`, the graph covers the points of that of `M`, its bands inside the bordism can be
joined to the drawn framings off the velocities, and the class is minus that of `M`. -/
structure IsPlainReading (M : DecoratedCobordism S S')
    (W : Canon.DecoratedCobordism S.toOther S'.toOther)
    (J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier) : Prop where
  weight : W.weight = M.weight
  preserves : Canon.IsOrientationPreserving M.toBordismB.toOther.orientation W.bordism.orientation
    (M.toBordismB.toOtherDiffeomorph.symm.trans J)
  inFace : ∀ x, J (M.toBordismB.toOtherDiffeomorph.symm (M.toBordismB.toOther.inFace x)) =
    W.bordism.inFace x
  outFace : ∀ y, J (M.toBordismB.toOtherDiffeomorph.symm (M.toBordismB.toOther.outFace y)) =
    W.bordism.outFace y
  image : W.graph.image = J '' M.graph.support
  coupons : M.graph.figure.2 = ∅ → W.graph.numCoupons = 0
  band : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ z ∈ M.graph.figure.1,
    ∃ w : EuclideanSpace ℝ (Fin (2 + 1)),
      W.graph.curve (Sum.inr i) t = J z.1 ∧
      ((W.graph.band (Sum.inr i) t).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) J z.1 w ∧
      ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![(show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.1),
          (1 - u) • w + u • (show EuclideanSpace ℝ (Fin (2 + 1)) from z.2.2.1)]
  omega : ∀ (j : C(W.Complement, ↥(M.graph.support)ᶜ))
    (h : MapsTo j (Subtype.val ⁻¹' W.basePoints) M.graph.basePoints),
    (∀ p, J (j p).1 = p.1) →
      W.omega = -Canon.RelativeCohomologyOne.map j h
        (relativeCohomology.equivOther (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _
          M.cohomologyClass)

variable {M : DecoratedCobordism S S'} {W : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
  {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
    (Icc (0 : ℝ) 1 × S'.surface.carrier)}

/-- A band on the side of a vertical framing over a marked point has no horizontal part opposite
to the vector of the point. -/
theorem backProjection_band_ne {p : Fin (Nat.card S.marks)}
    (hd : Canon.DecoratedCobordism.CarriesDecorations (S := S.toOther) (T := S'.toOther) f)
    {q : MarkedPoint r S'.surface} (hq : q ∈ S'.marks) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hp : f.symm q.pt = (S.mark p).pt) {vel nor w : EuclideanSpace ℝ (Fin (2 + 1))}
    {s b c : ℝ} (hb : 0 < b)
    (hvel : vel = s • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun t => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, q.pt)) τ 1)
    (hnor : nor = b • mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun z => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one τ, z)) q.pt (-q.vec) +
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun t => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, q.pt)) τ 1)
    (hi : ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![vel, (1 - u) • w + u • nor])
    {a : ℝ} (ha : 0 ≤ a) :
    (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (backProjection f ψ)
        (ψ.symm (projIcc (0 : ℝ) 1 zero_le_one τ, q.pt)) w : EuclideanSpace ℝ (Fin 2)) ≠
      -(a • S.toOther.strandVector p) := by
  intro hw
  obtain ⟨k, hk, hsign, -, β, hβ, hvec⟩ := hd.2.1 p
  obtain rfl : q = S'.mark k := S'.injOn_pt hq (S'.mark_mem k)
    ((f.apply_symm_apply q.pt).symm.trans ((congrArg f hp).trans hk.symm))
  let g : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (backProjection f ψ)
      (ψ.symm (projIcc (0 : ℝ) 1 zero_le_one τ, (S'.mark k).pt))
  have hvert := mfderiv_backProjection_vertical f ψ hτ (S'.mark k).pt
  have hhor : g (mfderiv (𝓡 2) (𝓡∂ (2 + 1))
      (fun z => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one τ, z)) (S'.mark k).pt (-(S'.mark k).vec)) =
      β • S.toOther.strandVector p := by
    refine (mfderiv_backProjection_horizontal f ψ _ _ _).trans ?_
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) f.symm (S'.mark k).pt
    let L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) f (S.mark p).pt
    have hL : ∀ u, L (L' u) = u := fun u =>
      Canon.DecoratedCobordism.differential_symm_apply f
        ((f.apply_symm_apply _).symm.trans (congrArg f hp)) u
    have key : ∀ (s : Bool) (v v' : EuclideanSpace ℝ (Fin 2)),
        (if s then v' else -v') = β • L' (if s then v else -v) → L (-v') = β • -v := by
      intro s v v' h
      cases s
      · simp only [Bool.false_eq_true, if_false] at h
        rw [h, map_smul, hL]
      · simp only [if_true] at h
        rw [h, ← smul_neg, ← map_neg, map_smul, hL]
    rw [S.strandVector_toOther]
    refine key (S.mark p).positive (S.mark p).vec (S'.mark k).vec ?_
    have hs : (S'.mark k).positive = (S.mark p).positive := Bool.not_inj hsign
    rw [← hs]
    exact hvec.trans (by rw [hs]; rfl)
  set sv := S.toOther.strandVector p
  have hg : g w = -(a • sv) := hw
  set u : ℝ := a / (a + b * β)
  have hden : 0 < a + b * β := add_pos_of_nonneg_of_pos ha (mul_pos hb hβ)
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha hden.le, (div_le_one hden).2 (le_add_of_nonneg_right (mul_pos hb hβ).le)⟩
  refine not_linearIndependent_of_horizontal_eq_zero f ψ
    (x := ψ.symm (projIcc (0 : ℝ) 1 zero_le_one τ, (S'.mark k).pt)) ?_ ?_ (hi u hu)
  · show g vel = 0
    rw [hvel]
    exact (map_smul g s _).trans ((congrArg (s • ·) hvert).trans (smul_zero s))
  · show g ((1 - u) • w + u • nor) = 0
    have hgn : g nor = (b * β) • sv := by
      rw [hnor, ← smul_smul, ← hhor]
      refine (map_add g _ _).trans ?_
      refine (congrArg₂ (· + ·) (map_smul g b _) ((map_smul g c _).trans
        ((congrArg (c • ·) hvert).trans (smul_zero c)))).trans (add_zero _)
    rw [map_add, map_smul, map_smul, hg, hgn, smul_neg, smul_smul, smul_smul, ← neg_smul,
      ← add_smul, show -((1 - u) * a) + u * (b * β) = u * (a + b * β) - a by ring,
      div_mul_cancel₀ _ hden.ne', sub_self, zero_smul]

namespace IsPlainReading

variable (hW : M.IsPlainReading W J) (hψ : IsCylinderMap M.toBordismB f ψ)
  (hfig : M.graph.figure =
    verticalFigure S' (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)))
  (hd : Canon.DecoratedCobordism.CarriesDecorations (S := S.toOther) (T := S'.toOther) f)
include hW hψ hfig hd

/-- **The product structure of a cylinder read in the other part of the library.** -/
theorem exists_productStructure :
    ∃ Ψ : W.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ S.toOther.Tube,
      (∀ x, Ψ (J x) = (backProjection f ψ x, (ψ x).1)) ∧
      Canon.IsOrientationPreserving W.bordism.orientation S.surface.toOther.cylinderOrientation
        Ψ ∧
      (∀ x, Ψ (W.bordism.inFace x) = (x, 0)) ∧
      (∀ y, Ψ (W.bordism.outFace y) = (f.symm y, 1)) ∧
      Ψ '' W.graph.image = Prod.fst ⁻¹' S.toOther.points ∧
      Canon.EmbeddedRibbonGraph.IsCarriedBy Ψ W.graph S.toOther.verticalGraph := by
  let K := M.toBordismB.toOtherDiffeomorph.symm.trans J
  let Φ := cylinderToOther f ψ
  let Ψ : W.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ S.toOther.Tube := K.symm.trans Φ
  have he : ∀ x, Ψ (J x) = (backProjection f ψ x, (ψ x).1) := fun x =>
    (congrArg (fun z => Φ (M.toBordismB.toOtherDiffeomorph z)) (J.symm_apply_apply x)).trans rfl
  have hin : ∀ x, Ψ (W.bordism.inFace x) = (x, 0) := fun x => by
    rw [← hW.inFace x]
    exact (congrArg Φ (K.symm_apply_apply _)).trans (cylinderToOther_inFace hψ x)
  have hout : ∀ y, Ψ (W.bordism.outFace y) = (f.symm y, 1) := fun y => by
    rw [← hW.outFace y]
    exact (congrArg Φ (K.symm_apply_apply _)).trans (cylinderToOther_outFace hψ y)
  have hmarks : f '' (MarkedPoint.pt '' S.marks) = MarkedPoint.pt '' S'.marks := by
    rw [← S.points_toOther, ← S'.points_toOther]
    exact hd.1
  have himg : Ψ '' W.graph.image = Prod.fst ⁻¹' S.toOther.points := by
    rw [hW.image, image_image, S.points_toOther]
    simp only [he]
    ext ⟨y, t⟩
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨z, hz, e⟩ :=
        hmarks.superset ((mem_support_iff_of_isCylinderMap hψ hfig hmarks x).1 hx)
      show y ∈ MarkedPoint.pt '' S.marks
      have hy' : backProjection f ψ x = y := congrArg Prod.fst hxy
      rw [← hy', show backProjection f ψ x = z from
        (congrArg f.symm e.symm).trans (f.symm_apply_apply z)]
      exact hz
    · intro hy
      refine ⟨ψ.symm (t, f y), (mem_support_iff_of_isCylinderMap hψ hfig hmarks _).2 ?_,
        Prod.ext ?_ ?_⟩
      · rw [Diffeomorph.apply_symm_apply]
        exact hmarks.subset (mem_image_of_mem f hy)
      · exact (congrArg (fun z => f.symm z.2) (ψ.apply_symm_apply (t, f y))).trans
          (f.symm_apply_apply y)
      · exact congrArg Prod.fst (ψ.apply_symm_apply _)
  have hfig₂ : M.graph.figure.2 = ∅ := by rw [hfig]; rfl
  refine ⟨Ψ, he, ?_, hin, hout, himg,
    Canon.DecoratedCobordism.isCarriedBy_verticalGraph Ψ f hd (hW.coupons hfig₂) hin hout himg
      fun i t ht p hp a ha hh => ?_⟩
  · exact (isOrientationPreserving_cylinderToOther hψ).comp hW.preserves.symm_diffeomorph
      (Φ.mdifferentiable (by simp)) (K.symm.mdifferentiable (by simp))
  obtain ⟨z, hz, w, hzc, hzw, hzi⟩ := hW.band i t ht
  rw [hfig] at hz
  obtain ⟨q, hq, τ, hτ, s, -, b, hb, c, rfl⟩ := hz
  refine backProjection_band_ne hd hq hτ ?_ hb rfl rfl hzi ha
    ((fst_differential_of_comp_eq f ψ J Ψ he hzc hzw).symm.trans hh)
  refine Eq.trans ?_ hp
  rw [hzc]
  exact ((congrArg Prod.fst (he _)).trans
    (congrArg (fun z => f.symm z.2) (ψ.apply_symm_apply _))).symm

/-- **A mapping cylinder goes to a mapping cylinder**, up to diffeomorphism. -/
theorem isDiffeomorphic
    (hω : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
      (fun x => (ψ x).2) M.cohomologyClass S'.cohomologyClass)
    (hw : M.weight = 0)
    {hf : Canon.IsOrientationPreserving S.toOther.surface.orientation S'.toOther.surface.orientation
      f}
    {N : Canon.DecoratedCobordism S.toOther S'.toOther}
    (hN : N.IsMappingCylinder f hf) : W.IsDiffeomorphic N := by
  obtain ⟨Ψ, he, ho, hin, hout, himg, hcarried⟩ := hW.exists_productStructure hψ hfig hd
  obtain ⟨-, χ₀, hχ, π, hπ, hπv, hωN⟩ := hN
  let χ : N.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ S.toOther.Tube := χ₀
  have hG : Canon.EmbeddedRibbonGraph.IsCarriedBy (Ψ.trans χ.symm) W.graph N.graph :=
    Canon.EmbeddedRibbonGraph.IsCarriedBy.trans (g := χ.symm) Ψ.contMDiff χ.symm.contMDiff
      (fun x ↦ (χ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective) hcarried
        hχ.isCarriedBy.symm
  obtain ⟨hw', -, -, ho', hin', hout', himg', -⟩ := hχ
  have hin'' : ∀ x, χ.symm (Ψ (W.bordism.inFace x)) = N.bordism.inFace x := fun x =>
    χ.symm_apply_eq.2 ((hin x).trans
      (((hin' x).trans (Canon.Manifold.cylinderCollarBot_zero x)).symm))
  have hout'' : ∀ y, χ.symm (Ψ (W.bordism.outFace y)) = N.bordism.outFace y := fun y =>
    χ.symm_apply_eq.2 ((hout y).trans
      (((hout' y).trans (Canon.Manifold.cylinderCollarTop_zero (f.symm y))).symm))
  let g : C(W.Complement, N.Complement) :=
    ⟨fun p ↦ ⟨χ.symm (Ψ p.1), fun hp ↦ p.2 (Ψ.injective.mem_set_image.1 (himg.superset
      (himg'.subset ⟨_, hp, χ.apply_symm_apply (Ψ p.1)⟩)))⟩,
      ((χ.symm.continuous.comp Ψ.continuous).comp continuous_subtype_val).subtype_mk _⟩
  have hg : MapsTo g (Subtype.val ⁻¹' W.basePoints) (Subtype.val ⁻¹' N.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx, ((congrArg (fun z ↦ χ.symm (Ψ z)) e.symm).trans (hin'' x)).symm⟩
    · exact Or.inr ⟨y, hy, ((congrArg (fun z ↦ χ.symm (Ψ z)) e.symm).trans (hout'' y)).symm⟩
  refine ⟨hW.weight.trans (hw.trans hw'.symm), Ψ.trans χ.symm,
    ho'.symm_diffeomorph.comp ho (χ.symm.mdifferentiable (by simp)) (Ψ.mdifferentiable (by simp)),
    hin'', hout'', hG, g, hg, fun _ ↦ rfl, ?_⟩
  -- the two classes
  have hpts : ∀ p : W.Complement, J.symm p.1 ∉ M.graph.support := fun p h =>
    p.2 (hW.image.superset ⟨_, h, J.apply_symm_apply p.1⟩)
  let j : C(W.Complement, ↥(M.graph.support)ᶜ) :=
    ⟨fun p => ⟨J.symm p.1, hpts p⟩,
      (J.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hj : MapsTo j (Subtype.val ⁻¹' W.basePoints) M.graph.basePoints := by
    have h0 : ∀ (z : M.toBordismB.carrier) (p : W.Complement), J z = p.1 → (j p).1 = z :=
      fun z p e => (congrArg J.symm e.symm).trans (J.symm_apply_apply z)
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · exact Or.inl ⟨x, hx,
        ((h0 _ p ((hW.inFace x).trans e)).trans (toOtherDiffeomorph_symm_inFace _ x)).symm⟩
    · exact Or.inr ⟨y, hy,
        ((h0 _ p ((hW.outFace y).trans e)).trans (toOtherDiffeomorph_symm_outFace _ y)).symm⟩
  obtain ⟨ι, hι, hιv, hclass⟩ :=
    (relativeCohomology.isPullbackOn_iff_equivOther _ _ _).1 hω
  let π' : C(W.Complement, S'.toOther.Punctured) :=
    ⟨fun p => ⟨(ι (j p)).1, fun h => (ι (j p)).2 (S'.range_mark_pt.subset h)⟩,
      (continuous_subtype_val.comp (ι.continuous.comp j.continuous)).subtype_mk _⟩
  have hπ' : MapsTo π' (Subtype.val ⁻¹' W.basePoints) S'.toOther.baseSet :=
    fun p hp => hι (hj hp)
  let k : C(S'.toOther.Punctured, S.toOther.Punctured) :=
    ⟨fun y => ⟨f.symm y.1, fun h => y.2 (hd.1.subset ⟨_, h, f.apply_symm_apply y.1⟩)⟩,
      (f.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : MapsTo k S'.toOther.baseSet S.toOther.baseSet := by
    intro y hy
    obtain ⟨x, hx, e⟩ := hd.2.2.1.superset hy
    show f.symm y.1 ∈ range S.toOther.basePoint
    rw [← e, Diffeomorph.symm_apply_apply]
    exact hx
  rw [hωN, hW.omega j hj fun p => J.apply_symm_apply p.1, Canon.RelativeCohomologyOne.map_map,
    ← hclass]
  have hR : Canon.RelativeCohomologyOne.map π' hπ'
      (Canon.RelativeCohomologyOne.map k hk S.toOther.omega) =
      -Canon.RelativeCohomologyOne.map j hj (Canon.RelativeCohomologyOne.map ι hι
        (relativeCohomology.equivOther _ S'.cohomologyClass)) := by
    rw [hd.2.2.2 k hk fun _ => rfl, map_neg, Canon.RelativeCohomologyOne.map_map,
      Canon.RelativeCohomologyOne.map_map]
    exact congrArg Neg.neg (Canon.RelativeCohomologyOne.map_congr
      (ContinuousMap.ext fun p => Subtype.ext rfl) _ _ _)
  refine Eq.trans ?_ hR
  rw [Canon.RelativeCohomologyOne.map_map]
  refine Canon.RelativeCohomologyOne.map_congr (ContinuousMap.ext fun p ↦ Subtype.ext ?_) _ _ _
  show (π (g p)).1 = f.symm (ι (j p)).1
  rw [hπv, hιv]
  exact (congrArg Prod.fst (χ.apply_symm_apply _)).trans
    ((congrArg (fun z => (Ψ z).1) (J.apply_symm_apply p.1).symm).trans (congrArg Prod.fst (he _)))

end IsPlainReading

end DecoratedCobordism

end CGP

end
