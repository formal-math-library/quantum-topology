/-
A regular presentation as a surgery of the sphere in which the tangle sits.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Gluings
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.Regularise.Regular
import Canon.Lemmas.FiniteTypeFoundations.Capping.BoxTubes
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.SurgeryPieces
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingStep

/-!
# The capped manifold of a regular presentation

The cube is carried onto the box of width and height two in the sphere.  The circles of a regular
presentation, with their tubes, are glued onto a closed manifold, and the tangle sits in it as what
the outside of the box leaves, its parametrised boundary and tubes where the exterior map puts
them.

## Main definitions and results

* `FiniteTypeFoundations.RelativeKirby.cubeSphere`
* `FiniteTypeFoundations.RelativeKirby.IsCappedGluing`
* `FiniteTypeFoundations.RelativeKirby.IsRegularPresentation.exists_capped`
-/

open Set Filter Topology Metric Function
open Canon (SphereThree SpatialFramedLink toSphereThree)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k : ℕ}

/-- The translation of the cube onto the box of width and height two. -/
def cubeShift : Space ≃ₜ Space := Homeomorph.addRight !₂[1, 0, 1]

theorem cubeShift_apply (x : Space) : cubeShift x = x + !₂[1, 0, 1] := rfl

/-- The cube seen in the sphere. -/
def cubeSphere (x : Space) : SphereThree := toSphereThree (cubeShift x)

theorem continuous_cubeSphere : Continuous cubeSphere :=
  Canon.continuous_toSphereThree.comp cubeShift.continuous

theorem cubeSphere_injective : Injective cubeSphere :=
  Canon.toSphereThree_injective.comp cubeShift.injective

/-- The open cube lies in the cube. -/
theorem openCube_subset_standardCube : openCube ⊆ standardCube :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- A point of the box, taken to the cube and back, keeps its place. -/
theorem cubeShift_boxToCube {T : TangleB (g + f) k} (hw : T.width = 2) (hh : T.height = 2)
    (p : ℝ × ℝ × ℝ) : cubeShift (boxToCube T p) = spaceEquiv p := by
  ext i
  fin_cases i <;>
    simp [cubeShift_apply, boxToCube, spaceEquiv_apply, TangleB.toSpace, hw, hh]

/-- A direction of the box, taken to the cube, keeps its coordinates. -/
theorem boxToCubeLinear_eq {T : TangleB (g + f) k} (hw : T.width = 2) (hh : T.height = 2)
    (v : ℝ × ℝ × ℝ) : boxToCubeLinear T v = spaceEquiv v := by
  ext i
  fin_cases i <;> simp [boxToCubeLinear, spaceEquiv_apply, TangleB.toSpace, hw, hh]

/-- The exterior of the box is the outside of the open cube. -/
theorem boxExterior_two : boxExterior 2 2 = (cubeSphere '' openCube)ᶜ := by
  have h : ∀ x : Space,
      x ∈ openCube ↔ spaceEquiv.symm (cubeShift x) ∈ TangleB.openBox 2 2 := fun x => by
    have e : spaceEquiv.symm (cubeShift x) = (x 0 + 1, x 1, x 2 + 1) := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      ext i
      fin_cases i <;> simp [cubeShift_apply, spaceEquiv_apply, TangleB.toSpace]
    rw [e]
    simp [openCube, TangleB.openBox, abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
      exact ⟨by linarith, by linarith, h3, h4, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨h3, h4⟩, by linarith, by linarith⟩
  rw [boxExterior]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨cubeShift.symm (spaceEquiv p), (h _).2 ?_, ?_⟩
    · rwa [Homeomorph.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
    · simp [cubeSphere, boxSphere]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, (h x).1 hx, by simp [cubeSphere, boxSphere]⟩

/-- The framed link `L` is glued onto `M` so that the tangle `T` sits there as what the outside of
the box leaves, its boundary and its unit tubes where the exterior map puts those of `K`. -/
structure IsCappedGluing (T : BottomTopTangle g f) (K : ArcIndex g f → ℝ × ℂ → Space)
    (L : SpatialFramedLink) (M : Canon.ClosedOrientedManifold 3) (ψ : SphereThree → M.carrier)
    (j : C(T.carrier, M.carrier)) : Prop where
  glued : L.IsGluedBy M.orientation ψ
  exterior_off : ∀ q ∈ boxExterior 2 2, q ∉ L.toLink.sphereImage
  arc_off : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ ≤ 2 →
    cubeSphere (K a (t, w)) ∉ L.toLink.sphereImage
  embedding : IsEmbedding j
  range_eq : range j = (ψ '' (cubeSphere '' standardCube)ᶜ)ᶜ
  param : ∀ q : modelSurface 0 0, j (T.param q) = ψ (cubeSphere q)
  tube : ∀ a (p : TubeDomain), j (T.tube a p) = ψ (cubeSphere (K a ((p.1 : ℝ), (p.2 : ℂ))))

namespace IsRegularPresentation

variable {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
  {K : ArcIndex g f → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space} {c ρ : ℝ}

/-- **The capped manifold of a regular presentation.** -/
theorem exists_capped (h : IsRegularPresentation S B K J c ρ) :
    ∃ (L : SpatialFramedLink) (M : Canon.ClosedOrientedManifold 3)
      (ψ : SphereThree → M.carrier) (j : C(B.carrier, M.carrier)),
      IsCirclesOf S L ∧ IsCappedGluing B K L M ψ j := by
  have hs := h.soft
  let τ : Fin k → ℝ × ℂ → Space := fun j p => cubeShift (J j (p.1, discShrink p.2))
  have hτ : ∀ j, ContDiff ℝ ∞ (τ j) := fun j => contDiff_iff_contDiffAt.2 fun p =>
    ContDiffAt.add ((h.circle_immersed j p.1 _ (norm_discShrink_lt p.2).le).1.comp p
      (f := fun p : ℝ × ℂ => (p.1, discShrink p.2))
      (contDiffAt_fst.prodMk (contDiff_discShrink.contDiffAt.comp p contDiffAt_snd)))
      contDiffAt_const
  have hτd : ∀ j p, fderiv ℝ (τ j) p =
      (fderiv ℝ (J j) (p.1, discShrink p.2)).comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ discShrink p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) := fun j p =>
    (((h.circle_immersed j p.1 _ (norm_discShrink_lt p.2).le).1.differentiableAt
      (by simp)).hasFDerivAt.comp (f := fun p : ℝ × ℂ => (p.1, discShrink p.2)) p
        (hasFDerivAt_fst.prodMk (((contDiff_discShrink.differentiable (by simp))
          p.2).hasFDerivAt.comp p hasFDerivAt_snd))).add_const _ |>.fderiv
  have hcore : ∀ j t, τ j (t, 0) = spaceEquiv (S.circle j t) := fun j t => by
    show cubeShift (J j (t, discShrink 0)) = _
    rw [show discShrink 0 = 0 by simp [discShrink], (hs.circle_core j t trivial).2.1,
      cubeShift_boxToCube hs.width hs.height]
  have hper : ∀ j t w, τ j (t + 1, w) = τ j (t, w) := fun j t w => by
    show cubeShift (J j (t + 1, discShrink w)) = cubeShift (J j (t, discShrink w))
    rw [(hs.circle_interior j t _ (norm_discShrink_lt w).le).2]
  have heq : ∀ i j p q, τ i p = τ j q → i = j ∧ p.2 = q.2 ∧ ∃ n : ℤ, q.1 = p.1 + n := by
    rintro i j ⟨t, v⟩ ⟨s, w⟩ e
    have hfr : ∀ (j : Fin k) (t : ℝ) (w : ℂ),
        J j (Int.fract t, discShrink w) = J j (t, discShrink w) := fun j t w => by
      rw [← hs.circle_periodic j t _ (norm_discShrink_lt w).le (-⌊t⌋)]
      simp [Int.fract, sub_eq_add_neg]
    have e' : J i (t, discShrink v) = J j (s, discShrink w) := cubeShift.injective e
    rw [← hfr i t v, ← hfr j s w] at e'
    have e3 := hs.circle_injOn (x₁ := (i, Int.fract t, discShrink v))
      (x₂ := (j, Int.fract s, discShrink w))
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (norm_discShrink_lt v).le⟩
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (norm_discShrink_lt w).le⟩ e'
    simp only [Prod.mk.injEq] at e3
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 e3.2.1.symm
    exact ⟨e3.1, discShrink_injective e3.2.2, n, by simp only; linarith⟩
  have hbij : ∀ j p, Bijective (fderiv ℝ (τ j) p) := fun j p => by
    rw [hτd]
    have hd : Injective (fderiv ℝ discShrink p.2) := by
      have e : fderiv ℝ discShrink p.2 =
          (2 / √3 : ℝ) • fderiv ℝ (Knot.radialShrink (1 / 3)) p.2 :=
        fderiv_fun_const_smul ((Knot.contDiff_radialShrink contDiff_const contDiff_id
          fun _ => by norm_num).differentiable (by simp) p.2) _
      rw [e]
      exact (smul_right_injective ℂ (r := (2 / √3 : ℝ)) (by positivity)).comp
        (Knot.fderiv_radialShrink_injective (by norm_num) p.2)
    set l := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ discShrink p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    have hl : Injective l := fun v w e =>
      Prod.ext (congrArg Prod.fst e :) (hd (congrArg Prod.snd e :))
    exact (h.circle_immersed j p.1 _ (norm_discShrink_lt p.2).le).2.comp
      ⟨hl, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := l.toLinearMap) rfl).1 hl⟩
  -- the framed link
  let L₀ : Canon.Link :=
    { numComponents := k
      curve := fun j t => spaceEquiv (S.circle j t)
      smooth := fun j => spaceEquiv.contDiff.comp (S.circle_contDiff j)
      periodic := fun j t => congrArg spaceEquiv (S.circle_periodic j t)
      deriv_ne_zero := fun j t => by
        have hd : HasDerivAt (fun r => spaceEquiv (S.circle j r))
            (spaceEquiv (deriv (S.circle j) t)) t :=
          spaceEquiv.hasFDerivAt.comp_hasDerivAt t
            ((S.circle_contDiff j).differentiable (by simp) t).hasDerivAt
        rw [hd.deriv]
        exact fun e => S.circle_deriv_ne_zero j t (spaceEquiv.map_eq_zero_iff.1 e)
      eq_imp := fun i j s t e => by
        obtain ⟨h1, -, h3⟩ := heq i j (s, 0) (t, 0) (by rw [hcore, hcore, e])
        exact ⟨h1, h3⟩ }
  have hfam : L₀.IsOpenTubeFamily τ := ⟨hτ, hper, hbij, heq, hcore⟩
  let L : SpatialFramedLink := ⟨L₀, Canon.Link.tubeVector τ, hfam.isFraming_tubeVector⟩
  have hfr : L.toLink.HasTubeFramings τ L.framingNumber :=
    Canon.Link.hasTubeFramings_of_hasPushOffLinking hfam fun i =>
      L.hasPushOffLinking_framingNumber i
  obtain ⟨M, ψ, σ, hgl⟩ := hfam.exists_isSurgeryGluing
  -- the pieces
  have hτO : ∀ j p, τ j p ∈ cubeShift '' openCube := fun j p =>
    mem_image_of_mem _ (hs.circle_interior j p.1 _ (norm_discShrink_lt p.2).le).1
  have hball : ∀ j, cubeShift '' (J j '' {p | ‖p.2‖ < 1}) = τ j '' {p | ‖p.2‖ < 1} := fun j => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨t, v⟩, hv, rfl⟩, rfl⟩
      obtain ⟨w, rfl⟩ := exists_discShrink_eq (lt_trans hv one_lt_two)
      exact ⟨(t, w), (norm_discShrink_lt_one_iff w).1 hv, rfl⟩
    · rintro _ ⟨⟨t, w⟩, hw, rfl⟩
      exact ⟨_, ⟨(t, discShrink w), (norm_discShrink_lt_one_iff w).2 hw, rfl⟩, rfl⟩
  have hext : cubeShift '' cubeExterior J = tubesExterior (cubeShift '' standardCube) τ := by
    rw [cubeExterior, tubesExterior, image_sdiff cubeShift.injective, image_iUnion]
    simp only [hball]
  have himg : toSphereThree '' (cubeShift '' standardCube) = cubeSphere '' standardCube :=
    image_image _ _ _
  have hoff : ∀ x ∉ openCube, cubeSphere x ∉ L.toLink.sphereImage := fun x hx hm => by
    obtain ⟨y, hy, e⟩ := hm
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨z, hz, hz'⟩ := hτO j (t, 0)
    rw [show (L.curve j t : Space) = cubeShift z from (hcore j t).symm.trans hz'.symm] at e
    exact hx (cubeSphere_injective e ▸ hz)
  let X : Set M.carrier := (ψ '' (cubeSphere '' standardCube)ᶜ)ᶜ
  let i₀ : C(X, M.carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨hB, νB, hBj, hBi, hBν, hBc, hBm, hBg⟩ := exists_surgeryMaps M
    (O := cubeShift '' openCube) (W := cubeShift '' standardCube)
    (image_mono openCube_subset_standardCube) (a := ψ) (j := i₀) IsEmbedding.subtypeVal
    (show range Subtype.val = _ by rw [Subtype.range_coe, himg])
    hgl hτO (D := Homeomorph.refl _) fun p hp => ⟨fun hm => by
      by_cases hN : p = SphereThree.northPole
      · subst hN
        obtain ⟨y, -, e⟩ := hm
        exact Canon.toSphereThree_ne_northPole y e
      obtain ⟨y, rfl⟩ := Canon.range_toSphereThree.symm.subset hN
      refine hoff (cubeShift.symm y) (fun hy => hp ?_) ?_
      · exact ⟨y, ⟨_, openCube_subset_standardCube hy, cubeShift.apply_symm_apply y⟩, rfl⟩
      · rwa [cubeSphere, cubeShift.apply_symm_apply], rfl⟩
  obtain ⟨hA₀, νA, hAi₀, hAν, hAc₀, hAm₀, hApar, hAtub, hAg₀⟩ := hs.filled
  have hback : ∀ q : ↥(tubesExterior (cubeShift '' standardCube) τ),
      cubeShift.symm (q : Space) ∈ cubeExterior J := fun q => by
    obtain ⟨y, hy, e⟩ := hext.symm.subset q.2
    rwa [← e, cubeShift.symm_apply_apply]
  let back : C(↥(tubesExterior (cubeShift '' standardCube) τ), cubeExterior J) :=
    ⟨fun q => ⟨cubeShift.symm q, hback q⟩,
      (cubeShift.symm.continuous.comp continuous_subtype_val).subtype_mk hback⟩
  have hbackb : Bijective back := ⟨fun q q' e => Subtype.ext
      (cubeShift.symm.injective (congrArg Subtype.val e)),
    fun q => ⟨⟨cubeShift q, hext.subset (mem_image_of_mem _ q.2)⟩,
      Subtype.ext (cubeShift.symm_apply_apply _)⟩⟩
  have hTopen : IsOpen (⋃ j, τ j '' {p | ‖p.2‖ < 1}) := isOpen_iUnion fun j =>
    isOpen_iff_mem_nhds.2 fun _ ⟨p, hp, hpx⟩ => by
      subst hpx
      let e := LinearEquiv.ofBijective (fderiv ℝ (τ j) p).toLinearMap (hbij j p)
      have hd : HasStrictFDerivAt (τ j) (e.toContinuousLinearEquiv : ℝ × ℂ →L[ℝ] Space) p :=
        (hτ j).contDiffAt.hasStrictFDerivAt (by simp)
      rw [← hd.map_nhds_eq_of_equiv]
      exact image_mem_map ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp)
  have htorus : ∀ j t θ, τ j (t, Circle.exp θ) ∈
      tubesExterior (cubeShift '' standardCube) τ := fun j t θ => by
    refine ⟨image_mono openCube_subset_standardCube (hτO j _), fun hm => ?_⟩
    obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
    have := (heq i j _ _ e).2.1
    have hp' : ‖p.2‖ < 1 := hp
    rw [this, Circle.norm_coe] at hp'
    exact lt_irrefl _ hp'
  have := B.isTopologicalManifold.t2Space
  obtain ⟨e, heA, -⟩ := exists_homeomorph_of_pieces
    ((isCompact_iff_compactSpace.2 cubeCobordism.compactSpace : IsCompact standardCube).image
      cubeShift.continuous)
    hTopen htorus (hA := hA₀.comp back) (νA := νA) (hAi₀.comp hbackb.1) hAν
    (by rw [ContinuousMap.coe_comp, range_comp, hbackb.2.range_eq, image_univ, hAc₀])
    (fun q j p e => hAm₀ _ j p e)
    (fun q j t θ hq => hAg₀ (back q) j t θ (by
      show cubeShift.symm (q : Space) = _
      rw [hq, Homeomorph.symm_apply_eq]
      show cubeShift (J j (t, discShrink (Circle.exp θ))) = _
      rw [discShrink_of_norm_eq_one (Circle.norm_coe _)]))
    hBi hBν hBc hBm hBg
  let j : C(B.carrier, M.carrier) :=
    ⟨fun y => (e y : M.carrier), continuous_subtype_val.comp e.continuous⟩
  have hj : ∀ q : ↥(cubeExterior J), j (hA₀ q) = ψ (cubeSphere (q : Space)) := fun q => by
    obtain ⟨q', rfl⟩ := hbackb.2 q
    show (e ((hA₀.comp back) q') : M.carrier) = _
    rw [heA]
    refine (hBj q').trans ?_
    show ψ (toSphereThree (q' : Space)) = ψ (toSphereThree (cubeShift (cubeShift.symm q')))
    rw [cubeShift.apply_symm_apply]
  refine ⟨L, M, ψ, j, ⟨Equiv.refl _, fun i t => ⟨rfl, ?_⟩⟩,
    ⟨⟨τ, σ, hfr, hgl⟩, fun q hq hm => ?_, fun a t ht w hw hm => ?_, ?_, ?_, fun q => ?_,
      fun a p => ?_⟩⟩
  · obtain ⟨-, -, c, d, hc, hd⟩ := hs.circle_core i t trivial
    refine ⟨2 / √3 * c, 2 / √3 * d, by positivity, ?_⟩
    show fderiv ℝ (τ i) (t, 0) (0, 1) = _
    rw [hτd, hasFDerivAt_discShrink_zero.fderiv, show discShrink 0 = 0 by simp [discShrink]]
    show fderiv ℝ (J i) (t, 0) (0, (2 / √3 : ℝ) • (1 : ℂ)) = _
    rw [show ((0, (2 / √3 : ℝ) • (1 : ℂ)) : ℝ × ℂ) = (2 / √3 : ℝ) • ((0 : ℝ), (1 : ℂ)) by simp,
      map_smul, hd,
      (hasDerivAt_boxToCube ((S.circle_contDiff i).differentiable (by simp) t)).deriv,
      map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
    simp only [boxToCubeLinear_eq hs.width hs.height]
    rfl
  · obtain ⟨y, hy, e'⟩ := hm
    refine hoff (cubeShift.symm y) (fun ho => ?_)
      ⟨y, hy, by rw [cubeSphere, cubeShift.apply_symm_apply]⟩
    rw [boxExterior_two] at hq
    exact hq ⟨_, ho, by rw [cubeSphere, cubeShift.apply_symm_apply, e']⟩
  · obtain ⟨y, hy, e'⟩ := hm
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
    have e2 : L.curve i s = cubeShift (K a (t, w)) := Canon.toSphereThree_injective e'
    have e3 : cubeShift (J i (s, discShrink 0)) = cubeShift (K a (t, w)) := (hcore i s).trans e2
    exact hs.disjoint a i t w s _ ht hw (norm_discShrink_lt 0).le (cubeShift.injective e3).symm
  · exact (IsEmbedding.subtypeVal.comp e.isEmbedding :)
  · show range (Subtype.val ∘ e) = _
    rw [e.surjective.range_comp, Subtype.range_coe]
  · have hm : (q : Space) ∈ cubeExterior J := ⟨(mem_modelSurface_zero.1 q.2).1, fun hm => by
      obtain ⟨i, ⟨s, v⟩, hv, e'⟩ := mem_iUnion.1 hm
      exact (mem_modelSurface_zero.1 q.2).2
        (e' ▸ (hs.circle_interior i s v (le_of_lt (lt_trans hv one_lt_two))).1)⟩
    rw [← hApar ⟨_, hm⟩ q rfl]
    exact hj _
  · have hw : ‖(p.2 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 p.2.2
    have hin : K a ((p.1 : ℝ), (p.2 : ℂ)) ∈ standardCube := by
      rcases eq_or_lt_of_le p.1.2.1 with h0 | h0
      · rw [← h0, (hs.arc_ends a _ hw).1]
        exact (mem_modelSurface_zero.1 (endPoint a false _).2).1
      rcases eq_or_lt_of_le p.1.2.2 with h1 | h1
      · rw [h1, (hs.arc_ends a _ hw).2]
        exact (mem_modelSurface_zero.1 (endPoint a true _).2).1
      · exact openCube_subset_standardCube (hs.arc_interior a _ ⟨h0, h1⟩ _ hw)
    have hm : K a ((p.1 : ℝ), (p.2 : ℂ)) ∈ cubeExterior J := ⟨hin, fun hm => by
      obtain ⟨i, ⟨s, v⟩, hv, e'⟩ := mem_iUnion.1 hm
      exact hs.disjoint a i _ _ s v p.1.2 hw (le_of_lt (lt_trans hv one_lt_two)) e'.symm⟩
    rw [← hAtub ⟨_, hm⟩ a p rfl]
    exact hj _

end IsRegularPresentation

end FiniteTypeFoundations.RelativeKirby

end
