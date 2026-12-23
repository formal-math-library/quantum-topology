/-
The sides of a Heegaard splitting of the three-sphere as copies of the standard handlebody.
-/
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Bridge.Proofs.Skein.Thickening
import Canon.Bridge.Proofs.Surface.StandardMeridians
import Canon.Lemmas.WRT.HeegaardPairing
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Basin
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.PolarCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelCollar
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidesDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SphereSideExtension
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Gates
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.SplittingSurface

/-!
# A side of a Heegaard splitting of the three-sphere is a standard handlebody

The interior of the first handlebody of a smooth Heegaard splitting of genus `g` of the sphere is
diffeomorphic to the open standard handlebody of genus `g`, so the two-sided collar gives a
boundary collar of the latter.  The surface of the rounded handlebody is diffeomorphic to the
Heegaard surface by a map homotopic to the homeomorphism that a parametrisation of the side
gives, so it carries the meridians to curves null-homotopic in the side and extends over it.

## Main results

* `Canon.HandlebodyProfile.exists_sphereSideCollar`: the rounded handlebody as a side in the
  sphere;
* `WRT.HeegaardSplitting.exists_extensionDiffeomorph`, `Canon.HandlebodyProfile.exists_reflection`:
  the extension and the reflection;
* `WRT.HeegaardSplitting.exists_sideDiffeomorph`: the diffeomorphism;
* `WRT.HeegaardSplitting.exists_isBoundaryCollar`: the collar.
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

namespace Canon.HandlebodyProfile

open RegularFunction

/-- The inside of the rounded handlebody is a side in the sphere with a collar starting at the
surface, and its closure is the rounded handlebody. -/
theorem exists_sphereSideCollar (g : ℕ) :
    ∃ C : Surface g × ℝ → SphereThree,
      IsSideCollar C (toSphereThree '' {q | 0 < rounded g q}) ∧
      (∀ p, C (p, 0) = toSphereThree (incl p)) ∧
      closure (toSphereThree '' {q | 0 < rounded g q}) = toSphereThree '' roundedRegion g := by
  obtain ⟨L⟩ := (regular g).nonempty_levelCollar
    ((isBounded_rounded_nonneg g).subset fun q hq => (ge_of_eq hq : 0 ≤ rounded g q))
  have hU : (closure (regular g).lowSide)ᶜ = {q | 0 < rounded g q} := by
    refine Subset.antisymm (fun q hq => ?_) (regular g).setOf_pos_subset
    rcases lt_trichotomy (rounded g q) 0 with h | h | h
    · exact absurd (subset_closure (show q ∈ (regular g).lowSide from h)) hq
    · exact absurd (frontier_subset_closure
        ((regular g).frontier_lowSide.symm ▸ ⟨⟨q, h⟩, rfl⟩)) hq
    · exact h
  have h := hU ▸ L.isSideCollar.turn
  have he := isOpenEmbedding_toSphereThree
  have hi := toSphereThree_injective
  have hcl : closure {q | 0 < rounded g q} = roundedRegion g := by
    refine Subset.antisymm (closure_minimal (fun q (hq : 0 < rounded g q) => hq.le)
      (isClosed_roundedRegion g)) fun q (hq : 0 ≤ rounded g q) => ?_
    rcases hq.lt_or_eq with hlt | heq
    · exact subset_closure hlt
    · refine frontier_subset_closure (h.frontier_eq.symm ▸ ⟨((⟨q, heq.symm⟩ : Surface g), 0),
        ⟨mem_univ _, rfl⟩, ?_⟩)
      show L.toFun (_, -0) = q
      rw [neg_zero]
      exact L.apply_zero _
  have hcl' : closure (toSphereThree '' {q | 0 < rounded g q}) =
      toSphereThree '' roundedRegion g := by
    refine Subset.antisymm (closure_minimal (image_mono fun q (hq : 0 < rounded g q) => hq.le)
      ((isCompact_roundedRegion g).image continuous_toSphereThree).isClosed) ?_
    rw [← hcl]
    exact image_closure_subset_closure_image continuous_toSphereThree
  refine ⟨fun z => toSphereThree (L.toFun (z.1, -z.2)), ⟨fun z =>
    (h.isLocalDiffeomorph z).comp _ _ (isLocalDiffeomorphAt_toSphereThree _),
    hi.comp h.injective, fun p t => hi.mem_set_image.trans (h.mem_iff p t),
    he.isOpenMap _ h.isOpen, ?_⟩, fun p => ?_, hcl'⟩
  · rw [(he.isOpenMap _ h.isOpen).frontier_eq, hcl', ← hcl, ← image_sdiff hi,
      ← h.isOpen.frontier_eq, h.frontier_eq, image_image]
  · show toSphereThree (L.toFun (p, -0)) = _
    rw [neg_zero, L.apply_zero]

/-- The affine change of the unit interval to the heights between `-2` and `0` keeps the
orientation. -/
theorem isOrientationPreserving_halfHeight : IsOrientationPreserving Skein.heightOrientation
    ManifoldOrientation.real fun t : openUnitInterval => -2 * (1 - (t : ℝ)) := fun t => by
  have hv := ManifoldOrientation.isOrientationPreserving_restrict
    ManifoldOrientation.real openUnitInterval t
  have hd : HasFDerivAt (fun x : ℝ => -2 * (1 - x)) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (t : ℝ) := by
    refine (((hasFDerivAt_id (𝕜 := ℝ) (t : ℝ)).const_sub 1).const_mul (-2 : ℝ)).congr_fderiv ?_
    ext
    simp
  refine PreservesOrientationAt.comp (g := fun x : ℝ => -2 * (1 - x)) (f := Subtype.val) ?_ hv
    hd.differentiableAt.mdifferentiableAt
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt (by simp))
  show PreservesOrientation
    (differential 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => -2 * (1 - x)) (t : ℝ)).toLinearMap
    (ManifoldOrientation.real.orient _) (ManifoldOrientation.real.orient _)
  rw [show differential 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => -2 * (1 - x)) (t : ℝ) =
    (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ from (mfderiv_eq_fderiv).trans hd.fderiv]
  exact (preservesOrientation_self_iff_det_pos _ _).2 (by simp)

/-- The reflection of the open standard handlebody in the second coordinate turns the
orientation. -/
theorem exists_reflection (g : ℕ) : ∃ r : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯
    standardHandlebodyUnion [g], (∀ q, (r q : EuclideanSpace ℝ (Fin 3)) = reverseAxis 1 q.1) ∧
      ∀ q, PreservesOrientationAt (standardHandlebodyOrientation [g])
        (-standardHandlebodyOrientation [g]) r q := by
  let U := standardHandlebodyUnion [g]
  set oU := standardHandlebodyOrientation [g]
  let L := reverseAxis (1 : Fin 3)
  have hLU : ∀ q : U, L q.1 ∈ U := fun q => by
    have hq := mem_handlebody.1 q.2
    refine mem_handlebody.2 ⟨?_, ?_⟩
    · rw [profile_pos_iff] at hq ⊢
      intro k
      have := hq.1 k
      cases k <;> simpa [factor, L, reverseAxis_apply] using this
    · simpa [L, reverseAxis_apply] using hq.2
  let r : U ≃ₘ⟮𝓡 3, 𝓡 3⟯ U :=
    { toFun := fun q => ⟨L q.1, hLU q⟩
      invFun := fun q => ⟨L q.1, hLU q⟩
      left_inv := fun q => Subtype.ext (reverseAxis_reverseAxis _ _)
      right_inv := fun q => Subtype.ext (reverseAxis_reverseAxis _ _)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1
        (L.contDiff.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1
        (L.contDiff.contMDiff.comp contMDiff_subtype_val) }
  have hval := isOrientationPreserving_standardHandlebodyOrientation [g]
  have hrd : ∀ y, MDifferentiableAt (𝓡 3) (𝓡 3) r y := fun y => r.mdifferentiable (by simp) y
  have hvd : ∀ y : U, MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) y := fun y =>
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  refine ⟨r, fun _ => rfl, fun q₀ =>
    (preservesOrientationAt_or_neg (bijective_differential (r.isLocalDiffeomorph q₀)
      (by simp))).resolve_left fun hr => ?_⟩
  have hcomp : PreservesOrientationAt oU (standardOrientation 3) (L ∘ Subtype.val) q₀ :=
    PreservesOrientationAt.comp (g := (Subtype.val : U → EuclideanSpace ℝ (Fin 3))) (f := r)
      (hval (r q₀)) hr (hvd _) (hrd _)
  have hLp := PreservesOrientationAt.of_comp_right (hval q₀) hcomp
    (L.differentiableAt.mdifferentiableAt) (hvd _)
  have hdet := (preservesOrientation_self_iff_det_pos _ _).1
    (show PreservesOrientation (differential (𝓡 3) (𝓡 3) L q₀.1).toLinearMap _ _ from hLp)
  rw [show differential (𝓡 3) (𝓡 3) L q₀.1 = (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) from by
    show mfderiv (𝓡 3) (𝓡 3) L q₀.1 = _
    rw [mfderiv_eq_fderiv]
    exact L.fderiv, det_reverseAxis] at hdet
  norm_num at hdet

end Canon.HandlebodyProfile

namespace WRT.HeegaardSplitting

open Canon Canon.HandlebodyProfile Canon.RegularFunction

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : HeegaardSplitting oF g)

/-- The closed first handlebody is the closure of its interior. -/
theorem closure_lower : closure (s.lower : Set SphereThree) = (s.upper : Set SphereThree)ᶜ := by
  have hd := s.isSplittingCollar.disjoint
  refine Subset.antisymm (closure_minimal (Set.subset_compl_iff_disjoint_right.2 hd)
    s.upper.isOpen.isClosed_compl) fun x hx => ?_
  by_cases hl : x ∈ s.lower
  · exact subset_closure hl
  · obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ : x ∈ s.bicollar '' (univ ×ˢ {0}) := by
      rw [s.image_zero]
      exact fun h => h.elim hl hx
    exact mem_closure_of_tendsto (f := fun t : ℝ => s.bicollar (p, t)) (b := 𝓝[<] 0)
      (((s.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun t ht => s.mem_lower p t ht)

/-- A diffeomorphism of a closed surface onto the Heegaard surface gives a collar of the first
handlebody as a side. -/
theorem isSideCollar {S₀ : Type} [TopologicalSpace S₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₀] [IsManifold (𝓡 2) ∞ S₀]
    (φ : S₀ ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) :
    IsSideCollar (fun z : S₀ × ℝ => s.bicollar (φ z.1, z.2))
      (s.lower : Set SphereThree) where
  isLocalDiffeomorph z :=
    ((φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph z).comp _ _
      (s.isLocalDiffeomorph _)
  injective := fun a b h => by
    have := s.injective h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (φ.injective this.1) this.2
  mem_iff p t := s.isSplittingCollar.mem_left_iff _ _
  isOpen := s.lower.isOpen
  frontier_eq := by
    rw [s.lower.isOpen.frontier_eq, closure_lower, sdiff_eq, ← compl_union, union_comm,
      ← s.image_zero]
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(φ.symm p, t), ⟨mem_univ _, ht⟩, by simp⟩
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(φ p, t), ⟨mem_univ _, ht⟩, rfl⟩

include s in
/-- The Heegaard surface is diffeomorphic to the surface of the rounded handlebody so that the
meridians bound singular discs in the closed first handlebody. -/
theorem exists_surfaceDiffeomorph [ConnectedSpace (Surface g)] (x : CutVertex g (Surface g))
    (hx : ∀ i, ∃ D : ℂ → EuclideanSpace ℝ (Fin 3), ContinuousOn D (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, 0 ≤ rounded g (D w)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = incl (x.curve i t)) :
    ∃ φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, ∀ i, ∃ D : ℂ → SphereThree,
      ContinuousOn D (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, D w ∈ closure (s.lower : Set SphereThree)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) =
        s.bicollar (φ (x.curve i t), 0) := by
  have hS := Bridge.isHeegaardSplitting_toOther s.isHeegaardSplitting
  obtain ⟨h, ψ, hψ⟩ := hS.isHandlebody_left.exists_isSideParametrisation hS.inter_eq_boundary_left
  obtain ⟨e, he⟩ := exists_homeomorph_inter_of_bicollar s.isLocalDiffeomorph s.injective
    s.image_zero
  let ψF : Surface g ≃ₜ F := ψ.trans e.symm
  have : T2Space F := ψF.t2Space
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_areIsotopic ψF
  obtain ⟨H, -, hH0, hH1⟩ := hφ
  have hψF : ∀ y, s.bicollar (ψF y, 0) = h (incl y) := fun y => by
    rw [hψ.apply_incl]
    exact (he (e.symm (ψ y))).symm.trans (congrArg Subtype.val (e.apply_symm_apply (ψ y)))
  refine ⟨φ, fun i => ?_⟩
  obtain ⟨D, hD, hDin, hDrim⟩ := hx i
  classical
  obtain ⟨base⟩ : Nonempty (Surface g) := inferInstance
  -- the rim, read at all radii
  let rim : ℂ → Surface g := fun w =>
    if hw : rounded g (D (‖w‖⁻¹ • w)) = 0 then ⟨_, hw⟩ else base
  let A : Set ℂ := closedBall 0 1 ∩ {w | 1 / 2 ≤ ‖w‖}
  have hsph : ∀ w ∈ A, ‖w‖⁻¹ • w ∈ sphere (0 : ℂ) 1 := fun w hw =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (norm_pos_iff.1
      (lt_of_lt_of_le (by norm_num) hw.2)))
  have hrimA : ∀ w ∈ A, incl (rim w) = D (‖w‖⁻¹ • w) := fun w hw => by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * t) = ‖w‖⁻¹ • w := by
      refine ⟨(‖w‖⁻¹ • w).arg / (2 * Real.pi), ?_⟩
      have hz' := Complex.norm_mul_exp_arg_mul_I (‖w‖⁻¹ • w)
      rw [mem_sphere_zero_iff_norm.1 (hsph w hw), Complex.ofReal_one, one_mul] at hz'
      refine Eq.trans (congrArg Complex.exp ?_) hz'
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
    have hz : rounded g (D (‖w‖⁻¹ • w)) = 0 := by
      rw [← ht, hDrim]
      exact toFun_incl (f := regular g) _
    show incl (dite _ _ _) = _
    exact congrArg incl (dif_pos hz)
  have hnorm : ContinuousOn (fun w : ℂ => ‖w‖⁻¹ • w) A := fun w hw =>
    ((continuous_norm.continuousAt.inv₀
      (lt_of_lt_of_le (by norm_num) hw.2 : (0 : ℝ) < ‖w‖).ne').smul
      continuousAt_id).continuousWithinAt
  have hrimc : ContinuousOn rim A := by
    rw [(isEmbedding_incl (f := regular g)).continuousOn_iff]
    exact (hD.comp hnorm fun w hw => sphere_subset_closedBall (hsph w hw)).congr hrimA
  let P : ℂ → SphereThree := fun w =>
    s.bicollar ((H (projIcc (0 : ℝ) 1 zero_le_one (2 * ‖w‖ - 1), rim w)).2, 0)
  let G : ℂ → SphereThree := fun w => if ‖w‖ ≤ 1 / 2 then h (D ((2 : ℝ) • w)) else P w
  have h2 : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → (2 : ℝ) • w ∈ closedBall (0 : ℂ) 1 := fun w hw => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
    linarith
  have hPh : ∀ w ∈ A, ‖w‖ ≤ 1 / 2 → h (D ((2 : ℝ) • w)) = P w := fun w hw hle => by
    have hn : ‖w‖ = 1 / 2 := le_antisymm hle hw.2
    simp only [P, hn, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
    show _ = s.bicollar ((H (0, rim w)).2, 0)
    rw [hH0, hψF, hrimA w hw, hn]
    norm_num
  have hPc : ContinuousOn P A :=
    s.isLocalDiffeomorph.contMDiff.continuous.comp_continuousOn
      ((continuous_snd.comp H.continuous).comp_continuousOn
        (((continuous_projIcc.comp ((continuous_const.mul continuous_norm).sub
          continuous_const)).continuousOn).prodMk hrimc) |>.prodMk continuousOn_const)
  have hGc : ContinuousOn G (closedBall 0 1) := by
    have hsplit : closedBall (0 : ℂ) 1 = (closedBall 0 1 ∩ {w | ‖w‖ ≤ 1 / 2}) ∪ A := by
      rw [← inter_union_distrib_left]
      refine (inter_eq_left.2 fun w _ => ?_).symm
      exact le_total ‖w‖ (1 / 2)
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_closedBall.inter (isClosed_le continuous_norm continuous_const))
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))
    · refine ((hψ.continuousOn.comp hD fun w hw => hDin w hw).comp
        (continuous_const_smul (2 : ℝ)).continuousOn fun w hw => h2 w hw.2).congr fun w hw => ?_
      exact if_pos hw.2
    · refine hPc.congr fun w hw => ?_
      by_cases hle : ‖w‖ ≤ 1 / 2
      · exact (if_pos hle).trans (hPh w hw hle)
      · exact if_neg hle
  refine ⟨G, hGc, fun w hw => ?_, fun t => ?_⟩
  · rw [closure_lower]
    by_cases hle : ‖w‖ ≤ 1 / 2
    · simp only [G, if_pos hle]
      exact hψ.image_eq.subset (mem_image_of_mem h (hDin _ (h2 w hle)))
    · simp only [G, if_neg hle, P]
      exact fun hu => lt_irrefl (0 : ℝ) ((s.isSplittingCollar.mem_right_iff _ _).1 hu)
  · set w := Complex.exp (2 * Real.pi * Complex.I * t) with hw
    have hn : ‖w‖ = 1 := by
      rw [hw, show (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hwA : w ∈ A := ⟨mem_closedBall_zero_iff.2 hn.le, by
      show (1 / 2 : ℝ) ≤ ‖w‖
      rw [hn]; norm_num⟩
    have hrim : rim w = x.curve i t := isEmbedding_incl.injective (by
      rw [hrimA w hwA, hn, inv_one, one_smul, hDrim])
    simp only [G, hn, if_neg (show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num), P, hrim,
      show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
    show s.bicollar ((H (1, x.curve i t)).2, 0) = _
    rw [hH1]
    rfl

/-- An extension over the inside of the rounded handlebody of a diffeomorphism of the surfaces
gives a diffeomorphism of the open standard handlebody onto the first handlebody. -/
theorem exists_extensionDiffeomorph {C₀ C' : Surface g × ℝ → SphereThree}
    (hC₀ : IsSideCollar C₀ (toSphereThree '' {q | 0 < rounded g q}))
    (hC' : IsSideCollar C' (s.lower : Set SphereThree))
    {Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) SphereThree SphereThree ∞} {δ : ℝ} (hδ : 0 < δ)
    (hsrc : closure (toSphereThree '' {q | 0 < rounded g q}) ⊆ Ψ.source)
    (himg : Ψ '' closure (toSphereThree '' {q | 0 < rounded g q}) =
      closure (s.lower : Set SphereThree))
    (hlev : ∀ p t, |t| < δ → C₀ (p, t) ∈ Ψ.source ∧ Ψ (C₀ (p, t)) = C' (p, t)) :
    ∃ e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower,
      ∀ q, (e q : SphereThree) = Ψ (toSphereThree (unsqueeze g q.1)) := by
  set V₀ := toSphereThree '' {q | 0 < rounded g q}
  have hlow : Ψ '' V₀ = (s.lower : Set SphereThree) := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨v, hv, rfl⟩
      have hc := himg.subset (mem_image_of_mem _ (subset_closure hv))
      by_contra hn
      obtain ⟨p, hp⟩ := hC'.exists_eq_of_mem_closure_of_notMem hc hn
      obtain ⟨hps, hpe⟩ := hlev p 0 (by simpa using hδ)
      have he : C₀ (p, 0) = v :=
        Ψ.injOn hps (hsrc (subset_closure hv)) (hpe.trans hp)
      exact lt_irrefl (0 : ℝ) ((hC₀.mem_iff p 0).1 (he ▸ hv))
    · obtain ⟨v, hv, rfl⟩ := himg.superset (subset_closure hy)
      by_contra hn
      obtain ⟨p, hp⟩ := hC₀.exists_eq_of_mem_closure_of_notMem hv fun h => hn ⟨v, h, rfl⟩
      obtain ⟨-, hpe⟩ := hlev p 0 (by simpa using hδ)
      rw [← hp] at hy
      exact lt_irrefl (0 : ℝ) ((hC'.mem_iff p 0).1
        ((congrArg (· ∈ (s.lower : Set SphereThree)) hpe).mp hy))
  have : Nonempty (EuclideanSpace ℝ (Fin 3)) := ⟨0⟩
  set τ := IsLocalDiffeomorph.toPartialDiffeomorphOfInjective
    (fun q => isLocalDiffeomorphAt_toSphereThree q) toSphereThree_injective
  let U := standardHandlebodyUnion [g]
  have hmem : ∀ q : U, toSphereThree (unsqueeze g q.1) ∈ V₀ := fun q =>
    mem_image_of_mem _ (rounded_unsqueeze_pos q.2)
  have hback : ∀ y : s.lower, Ψ.symm (y : SphereThree) ∈ V₀ ∧
      Ψ (Ψ.symm (y : SphereThree)) = y ∧ (y : SphereThree) ∈ Ψ.target := fun y => by
    obtain ⟨v, hv, hvy⟩ := hlow.superset y.2
    have hvs := hsrc (subset_closure hv)
    rw [← hvy]
    exact ⟨by rwa [show Ψ.symm (Ψ v) = v from Ψ.left_inv hvs],
      congrArg Ψ (Ψ.left_inv hvs), Ψ.map_source hvs⟩
  have hτ : ∀ q, τ.symm (toSphereThree q) = q := fun q =>
    Function.leftInverse_invFun toSphereThree_injective q
  have hpos : ∀ y : s.lower, 0 < rounded g (τ.symm (Ψ.symm (y : SphereThree))) := fun y => by
    obtain ⟨q, hq, hqy⟩ := (hback y).1
    rw [← hqy, hτ]
    exact hq
  let e₀ : U ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower :=
    { toFun := fun q => ⟨Ψ (toSphereThree (unsqueeze g q.1)),
        hlow.subset (mem_image_of_mem _ (hmem q))⟩
      invFun := fun y => ⟨squeeze g (τ.symm (Ψ.symm (y : SphereThree))), squeeze_mem (hpos y)⟩
      left_inv := fun q => Subtype.ext (by
        show squeeze g (τ.symm (Ψ.symm (Ψ (toSphereThree (unsqueeze g q.1))))) = q.1
        rw [show Ψ.symm (Ψ (toSphereThree (unsqueeze g q.1))) = _ from
          Ψ.left_inv (hsrc (subset_closure (hmem q))), hτ, squeeze_unsqueeze q.2])
      right_inv := fun y => Subtype.ext (by
        show Ψ (toSphereThree (unsqueeze g (squeeze g (τ.symm (Ψ.symm (y : SphereThree)))))) = y
        rw [unsqueeze_squeeze (hpos y)]
        obtain ⟨q, hq, hqy⟩ := (hback y).1
        rw [← hqy, hτ, hqy]
        exact (hback y).2.1)
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff _ _).1 fun q =>
        ContMDiffAt.comp (g := Ψ) (f := fun q : U => toSphereThree (unsqueeze g q.1)) q
          (Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds (hsrc (subset_closure (hmem q)))))
          ((contMDiff_toSphereThree.contMDiffAt.comp _
            (contDiffAt_unsqueeze q.2).contMDiffAt).comp q contMDiff_subtype_val.contMDiffAt)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff _ _).1 fun y =>
        ContMDiffAt.comp (g := squeeze g)
          (f := fun y : s.lower => τ.symm (Ψ.symm (y : SphereThree)))
          y (contDiffAt_squeeze (hpos y)).contMDiffAt
          ((τ.symm.contMDiffOn.contMDiffAt (τ.open_target.mem_nhds (by
            obtain ⟨q, -, hqy⟩ := (hback y).1
            exact ⟨q, hqy⟩))).comp y
            ((Ψ.symm.contMDiffOn.contMDiffAt (Ψ.open_target.mem_nhds (hback y).2.2)).comp y
              contMDiff_subtype_val.contMDiffAt)) }
  exact ⟨e₀, fun _ => rfl⟩

/-- A diffeomorphism onto the first handlebody keeps the orientations as it is or after the
reflection. -/
theorem isOrientationPreserving_or_reflection
    {r : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardHandlebodyUnion [g]}
    (hr : ∀ q, PreservesOrientationAt (standardHandlebodyOrientation [g])
      (-standardHandlebodyOrientation [g]) r q)
    (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower) :
    IsOrientationPreserving (standardHandlebodyOrientation [g]) s.lowerOrientation.toOther e ∨
      IsOrientationPreserving (standardHandlebodyOrientation [g]) s.lowerOrientation.toOther
        (r.trans e) := by
  let U := standardHandlebodyUnion [g]
  obtain ⟨q₀⟩ : Nonempty U := inferInstance
  set oL := s.lowerOrientation.toOther
  set oU := standardHandlebodyOrientation [g]
  have hall : ∀ {f : U ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}, PreservesOrientationAt oU oL f q₀ →
      IsOrientationPreserving oU oL f := fun {f} h q =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => f.contMDiff.contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (f.isLocalDiffeomorph y) (by simp)) (mem_univ q₀) h
      (mem_univ q)
  rcases preservesOrientationAt_or_neg (o := oU) (o' := oL)
    (bijective_differential (e.isLocalDiffeomorph q₀) (by simp)) with h | h
  · exact .inl (hall h)
  have he : PreservesOrientationAt (-oU) oL e (r q₀) :=
    preservesOrientationAt_neg_left_iff.2 (PreservesOrientationAt.of_isPreconnected
      isPreconnected_univ (fun y _ => e.contMDiff.contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (e.isLocalDiffeomorph y) (by simp)) (mem_univ q₀) h
      (mem_univ _))
  exact .inr (hall (PreservesOrientationAt.comp (g := e) (f := r) he (hr q₀)
    (e.mdifferentiable (by simp) _) (r.mdifferentiable (by simp) _)))

/-- The interior of the first handlebody is diffeomorphic, keeping the orientations, to the open
standard handlebody of the genus of the splitting. -/
theorem exists_sideDiffeomorph :
    ∃ e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower,
      IsOrientationPreserving (standardHandlebodyOrientation [g]) s.lowerOrientation.toOther e := by
  have : ConnectedSpace (Surface g) := (StandardSurface.isSurfaceOfType g).connectedSpace
  have : ConnectedSpace (StandardCollar.surface g).carrier := ‹ConnectedSpace (Surface g)›
  obtain ⟨x, hx⟩ := StandardSurface.exists_meridianVertex g
  obtain ⟨φ, hφ⟩ := s.exists_surfaceDiffeomorph x hx
  obtain ⟨C₀, hC₀, hC₀0, hcl⟩ := exists_sphereSideCollar g
  obtain ⟨Ψ, δ, hδ, hsrc, himg, hlev⟩ := IsSideCollar.exists_extension_sphere
    (S := StandardCollar.surface g) (S' := StandardCollar.surface g) hC₀ (s.isSideCollar φ)
    (Diffeomorph.refl (𝓡 2) _ ∞) x
    (fun i => by
      obtain ⟨D, hD, hDin, hDrim⟩ := hx i
      exact ⟨toSphereThree ∘ D, continuous_toSphereThree.comp_continuousOn hD,
        fun w hw => hcl ▸ mem_image_of_mem _ (hDin w hw), fun t =>
          (congrArg toSphereThree (hDrim t)).trans (hC₀0 _).symm⟩)
    hφ
  obtain ⟨e, -⟩ := s.exists_extensionDiffeomorph hC₀ (s.isSideCollar φ) hδ hsrc himg hlev
  obtain ⟨r, -, hr⟩ := exists_reflection g
  exact (s.isOrientationPreserving_or_reflection hr e).elim (fun h => ⟨e, h⟩) fun h => ⟨_, h⟩

/-- The part of the two-sided collar between the heights `-2` and `0` gives a collar of the open
standard handlebody through a diffeomorphism onto the first handlebody; its upper half is the
collar of the splitting. -/
theorem exists_isBoundaryCollar {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e) :
    ∃ c : F × openUnitInterval → standardHandlebodyUnion [g],
      IsBoundaryCollar (Skein.thickeningOrientation oF.toOther)
        (standardHandlebodyOrientation [g]) c ∧
      ∀ q, e (c (Canon.Skein.raise q)) = s.collar (Skein.OtherBridge.fromThickening q) := by
  have := s.compactSpace
  set height : openUnitInterval → ℝ := fun t => -2 * (1 - (t : ℝ))
  have hheightneg : ∀ t, height t < 0 := fun t => by
    have := t.2.2
    simp only [height]; linarith
  let k : F × openUnitInterval → SphereThree := fun q => s.bicollar (q.1, height q.2)
  have hk : ∀ q, k q ∈ s.lower := fun q => s.mem_lower _ _ (hheightneg _)
  let c : F × openUnitInterval → standardHandlebodyUnion [g] := fun q => e.symm ⟨k q, hk q⟩
  have hheightinj : Injective height := fun a b h =>
    Subtype.ext (by simp only [height] at h; linarith)
  have hheightd : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ height :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff.comp contMDiff_subtype_val
  have hPd : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      (Prod.map (id : F → F) height) := contMDiff_id.prodMap hheightd
  have hkd : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ k := s.isLocalDiffeomorph.contMDiff.comp hPd
  have hk' : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      fun q => (⟨k q, hk q⟩ : s.lower) := (ContMDiff.subtypeVal_comp_iff _ _).1 hkd
  have hcd : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c := e.symm.contMDiff.comp hk'
  have hval : ∀ q, (e (c q) : SphereThree) = k q := fun q => by
    simp only [c, e.apply_symm_apply]
  -- the change of heights
  have hheightp : IsOrientationPreserving Canon.Skein.heightOrientation
      Canon.ManifoldOrientation.real height := isOrientationPreserving_halfHeight
  have hkpres : IsOrientationPreserving (Skein.thickeningOrientation oF.toOther)
      s.orientation.toOther k := by
    have hb : IsOrientationPreserving (oF.toOther.prod Canon.ManifoldOrientation.real)
        s.orientation.toOther s.bicollar := by
      have := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 s.preserves
      rwa [Skein.thickenedOrientation, Manifold.Orientation.toOther_prod,
        Skein.OtherBridge.toOther_realLine] at this
    exact fun q => PreservesOrientationAt.comp (hb _)
      ((Canon.isOrientationPreserving_id oF.toOther).prodMap hheightp mdifferentiable_id
        (hheightd.mdifferentiable (by simp)) q)
      (s.isLocalDiffeomorph.mdifferentiable (by simp) _) (hPd.mdifferentiableAt (by simp))
  have hLv : IsOrientationPreserving s.lowerOrientation.toOther s.orientation.toOther
      (Subtype.val : s.lower → SphereThree) :=
    (Manifold.Orientation.preserves_toOther_iff _ _ _).2 s.preserves_lower
  have hcpres : IsOrientationPreserving (Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c := fun q => by
    have h1 : PreservesOrientationAt (Skein.thickeningOrientation oF.toOther)
        s.lowerOrientation.toOther (fun q => (⟨k q, hk q⟩ : s.lower)) q :=
      PreservesOrientationAt.of_comp_left (hLv _) (hkpres q)
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
        (hk'.mdifferentiableAt (by simp))
    exact PreservesOrientationAt.comp ((he.symm_diffeomorph) _) h1
      (e.symm.mdifferentiable (by simp) _) (hk'.mdifferentiableAt (by simp))
  have hcb : ∀ q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) c q) := fun q =>
    (hcpres q).bijective
  have hcinj : Injective c := fun a b h => by
    have h' := s.injective (congrArg Subtype.val (e.symm.injective h))
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (hheightinj h'.2)
  have hcopen : IsOpenEmbedding c := by
    refine IsOpenEmbedding.of_comp c (standardHandlebodyUnion [g]).isOpenEmbedding'
      (isOpenEmbedding_of_bijective_mfderiv (contMDiff_subtype_val.comp hcd)
        (Subtype.val_injective.comp hcinj) fun x => ?_)
    rw [mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hcd.mdifferentiableAt (by simp))]
    exact (ManifoldOrientation.bijective_differential_val (I := (𝓡 3)) _ (c x)).comp (hcb x)
  refine ⟨c, ⟨hcd, hcb, hcopen, hcpres, fun t => ?_, fun K hK => ?_⟩, fun q => Subtype.ext ?_⟩
  · -- outside the band of levels nearer the surface the side is compact
    set B := s.bicollar '' (univ ×ˢ Ioo (height t) 1)
    have hB : IsOpen B := s.isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    have hK : IsCompact ((s.upper : Set SphereThree)ᶜ \ B) :=
      (s.upper.isOpen.isClosed_compl.sdiff hB).isCompact
    have hsub : (s.upper : Set SphereThree)ᶜ \ B ⊆ s.lower := fun x ⟨hu, hb⟩ => by
      by_contra hl
      obtain ⟨⟨p, u⟩, ⟨-, rfl : u = 0⟩, rfl⟩ : x ∈ s.bicollar '' (univ ×ˢ {0}) := by
        rw [s.image_zero]
        exact fun h => h.elim hl hu
      exact hb ⟨(p, 0), ⟨mem_univ _, hheightneg t, one_pos⟩, rfl⟩
    have : (c '' (univ ×ˢ Ioi t))ᶜ =
        e ⁻¹' (Subtype.val ⁻¹' ((s.upper : Set SphereThree)ᶜ \ B)) := by
      ext y
      simp only [mem_compl_iff, mem_preimage, Set.mem_sdiff]
      constructor
      · intro hy
        refine ⟨fun hu => Set.disjoint_left.1 s.isSplittingCollar.disjoint (e y).2 hu, ?_⟩
        rintro ⟨⟨p, u⟩, ⟨-, hu1, hu2⟩, hpu⟩
        have hu0 : u < 0 := (s.isSplittingCollar.mem_left_iff p u).1 (hpu ▸ (e y).2)
        have := t.2.1
        simp only [height] at hu1
        refine hy ⟨(p, ⟨1 + u / 2, by show (0 : ℝ) < _; linarith, by show _ < (1 : ℝ); linarith⟩),
          ⟨mem_univ _, show (t : ℝ) < 1 + u / 2 by linarith⟩, ?_⟩
        refine e.injective (Subtype.ext ?_)
        show ((e (c _) : s.lower) : SphereThree) = e y
        rw [hval, ← hpu]
        simp only [k, height]
        ring_nf
      · rintro ⟨-, hb⟩ ⟨⟨p, u⟩, ⟨-, hu⟩, rfl⟩
        refine hb (hval (p, u) ▸
          ⟨(p, height u), ⟨mem_univ _, ?_, (hheightneg u).trans one_pos⟩, rfl⟩)
        have : (t : ℝ) < u := hu
        simp only [height]; linarith
    rw [this]
    refine e.toHomeomorph.isCompact_preimage.2 ?_
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset (by
      rw [show range ((↑) : s.lower → SphereThree) = s.lower from Subtype.range_coe]; exact hsub)]
    exact hK
  · -- a compact set is missed by the levels near the surface
    have hKc : IsCompact (Subtype.val '' (e '' K)) :=
      (hK.image e.continuous).image continuous_subtype_val
    obtain ⟨u, v, -, hv, hu0, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := F))
      (isCompact_singleton (x := (0 : ℝ)))
      (hKc.isClosed.isOpen_compl.preimage s.isLocalDiffeomorph.contMDiff.continuous)
      (fun ⟨p, t⟩ hpt hK' => by
        obtain rfl : t = 0 := hpt.2
        obtain ⟨y, -, hy⟩ := hK'
        exact lt_irrefl (0 : ℝ) ((s.isSplittingCollar.mem_left_iff p 0).1 (hy ▸ y.2)))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
    refine ⟨⟨max (1 / 2) (1 - ε / 2), lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) (by linarith)⟩, Set.disjoint_left.2 ?_⟩
    rintro _ hcK ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    have ht' : max (1 / 2) (1 - ε / 2) < (t : ℝ) := ht
    refine huv (mk_mem_prod (hu0 (mem_univ p)) (hball ?_ : height t ∈ v))
      ⟨e (c (p, t)), mem_image_of_mem _ hcK, hval _⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg (hheightneg t)]
    simp only [height]
    linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]
  · obtain ⟨p, t, h0, h1⟩ := q
    rw [hval, s.coe_collar]
    simp only [k, height, Skein.OtherBridge.fromThickening, lowerCollar]
    refine congrArg (fun u => s.bicollar (p, u)) ?_
    show -2 * (1 - (1 + t) / 2) = _
    have h2 : 0 < 1 - t := sub_pos.2 h1
    simp only [Skein.OtherBridge.lineHeight]
    rw [Real.exp_log (div_pos h0 h2)]
    field_simp
    ring

end WRT.HeegaardSplitting

end
