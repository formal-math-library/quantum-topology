/-
The spin value under diffeomorphisms and changes of parameters of the link.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Parities
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Unique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColouredSupport

/-!
# The spin value of framed points

The spin value of a manifold with a link in the colour `X` and a class twisted on it depends only
on the framed points of the link and the values of the class: orientation-preserving
diffeomorphisms that carry the framed points and the class keep it.  In one gluing the two links
read off it have the same framed points, and the inversion by loops compares their brackets.

## Main results

* `Canon.SpinModular.IsSpinPairValue.of_diffeomorph`
-/

noncomputable section

open Polynomial Function Set
open scoped Manifold ContDiff

namespace Canon.SpinModular

open _root_.SpinModular (HasTurnValue)
open Canon.Skein Canon.Skein.SpaceBracket

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The bands of a joined link are those of its parts. -/
theorem band_join {A B : SpatialFramedLink} (h : A.IsApart B) :
    (∀ j, (A.join B h).toFramedLink.band (Fin.castAdd B.numComponents j) =
        A.toFramedLink.band j) ∧
      ∀ j, (A.join B h).toFramedLink.band (Fin.natAdd A.numComponents j) =
        B.toFramedLink.band j :=
  ⟨fun j => funext fun t => congrArg₂ (fun p w => (⟨p, w⟩ : TangentBundle (𝓡 3) E3))
      (congrFun (SpatialFramedLink.join_curve_left h j) t)
      (congrFun (SpatialFramedLink.join_framing_left h j) t),
    fun j => funext fun t => congrArg₂ (fun p w => (⟨p, w⟩ : TangentBundle (𝓡 3) E3))
      (congrFun (SpatialFramedLink.join_curve_right h j) t)
      (congrFun (SpatialFramedLink.join_framing_right h j) t)⟩

/-- The framed points of a joined link are those of its parts. -/
theorem support_join {A B : SpatialFramedLink} (h : A.IsApart B) :
    (A.join B h).toFramedLink.support = A.toFramedLink.support ∪ B.toFramedLink.support := by
  ext v
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨c, t, rfl⟩ := mem_iUnion.1 hv
    change Fin (A.numComponents + B.numComponents) at c
    induction c using Fin.addCases with
    | left j =>
      rw [(band_join h).1]
      exact .inl (mem_iUnion.2 ⟨j, t, rfl⟩)
    | right j =>
      rw [(band_join h).2]
      exact .inr (mem_iUnion.2 ⟨j, t, rfl⟩)
  · rcases hv with hv | hv <;> obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hv
    · exact mem_iUnion.2 ⟨Fin.castAdd B.numComponents j, t, congrFun ((band_join h).1 j) t⟩
    · exact mem_iUnion.2 ⟨Fin.natAdd A.numComponents j, t, congrFun ((band_join h).2 j) t⟩

variable {M N : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}

/-- Off the surgery link the differential of the gluing separates vectors. -/
theorem eq_of_tangentMap_eq (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    {v w : TangentBundle (𝓡 3) E3} (hv : v.proj ∉ F.toLink.image) (hw : w.proj ∉ F.toLink.image)
    (h : tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) v =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) w) : v = w := by
  obtain ⟨x, a⟩ := v
  obtain ⟨y, b⟩ := w
  obtain rfl : x = y := congrArg Subtype.val
    (g.isOpenEmbedding_spatial.injective
      (a₁ := (⟨x, hv⟩ : ↥F.toLink.complement)) (a₂ := ⟨y, hw⟩)
      (congrArg Bundle.TotalSpace.proj h))
  exact congrArg _ ((bijective_differential (g.isLocalDiffeomorphAt_exterior hv)
    (by simp)).injective (eq_of_heq (Bundle.TotalSpace.mk.inj h).2))

/-- **The spin value of framed points.** -/
theorem IsSpinPairValue.of_diffeomorph [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    {r : ℕ} {a : ℂˣ} (ha : IsSpinRoot r a) {φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier}
    (hφ : IsOrientationPreserving M.orientation N.orientation φ)
    {L : FramedLink (𝓡 3) M.carrier} {K : FramedLink (𝓡 3) N.carrier}
    (hK : tangentMap (𝓡 3) (𝓡 3) φ '' L.support = K.support)
    {s : OffClass M.orientation L.image} {t : OffClass N.orientation K.image}
    (ht : HasTurnValue (1 : ZMod 2) t) (htw : IsTwistedClass t)
    (hst : ∀ (γ : C(Circle, ↥(framesOver M.orientation L.imageᶜ)))
      (γ' : C(Circle, ↥(framesOver N.orientation K.imageᶜ))),
      (∀ u, PositiveFrames.push hφ (φ.contMDiff.of_le (by simp)) (γ u).1 = (γ' u).1) →
        s (closedCurveClass γ) = t (closedCurveClass γ'))
    {z : ℂ} (h : IsSpinPairValue r a M.orientation L (fun _ => X) (fun _ => 1) s z) :
    IsSpinPairValue r a N.orientation K (fun _ => X) (fun _ => 1) t z := by
  classical
  obtain ⟨F, R, hRF, τ, ψ, σ, ι, v, hτ, g, hR, hs, hv, rfl⟩ := h
  have g' : F.toLink.IsSurgeryGluing N.orientation τ (φ ∘ ψ) fun i => φ ∘ σ i :=
    g.postcomp_diffeomorph φ hφ
  have hRoff : ∀ i u, R.curve i u ∉ F.toLink.image := fun i u hm => by
    obtain ⟨l, w, hw⟩ := mem_iUnion.1 hm
    exact hRF i l u w hw.symm
  have hgd : ∀ {x}, x ∉ F.toLink.image → MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) x :=
    fun hx => (g.isLocalDiffeomorphAt_exterior hx).mdifferentiableAt (by simp)
  have hcomp : ∀ {p : TangentBundle (𝓡 3) E3}, p.proj ∉ F.toLink.image →
      tangentMap (𝓡 3) (𝓡 3) ((φ ∘ ψ) ∘ toSphereThree) p =
        tangentMap (𝓡 3) (𝓡 3) φ (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) p) :=
    fun hp => tangentMap_comp_at _ (φ.mdifferentiable (by simp) _) (hgd hp)
  have himage : ∀ y, φ y ∈ K.image ↔ y ∈ L.image := fun y => by
    constructor
    · rintro ⟨w, hw, hwy⟩
      rw [← hK] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact ⟨w', hw', φ.injective hwy⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, hK.subset ⟨w, hw, rfl⟩, rfl⟩
  have hmem : ∀ i u, ∃ x ∉ F.toLink.image, (φ ∘ ψ) (toSphereThree x) = (K.band i u).proj :=
    fun i u => by
    have hm : K.band i u ∈ K.support := mem_iUnion.2 ⟨i, u, rfl⟩
    rw [← hK] at hm
    obtain ⟨w, hw, e⟩ := hm
    obtain ⟨j, u', rfl⟩ := mem_iUnion.1 hw
    refine ⟨_, hRoff (ι j) u', ?_⟩
    rw [← e, hR]
    rfl
  obtain ⟨R₀, κ₀, hd, hR₀⟩ := g'.exists_reading K hmem
  let R' : SpatialFramedLink := WritheForm.toSpatial R₀
  let κ : Fin K.numComponents ≃ Fin R'.numComponents := κ₀
  have hR'F : R'.IsApart F := fun i j x y e => disjoint_left.1 hd
    (FramedLink.mem_image.2 ⟨i, x, rfl⟩) (mem_iUnion.2 ⟨j, y, e.symm⟩)
  have hR' : ∀ j u, K.band j u =
      tangentMap (𝓡 3) (𝓡 3) ((φ ∘ ψ) ∘ toSphereThree) (R'.toFramedLink.band (κ j) u) :=
    fun j u => hR₀ j u
  have hR'off : ∀ i u, R'.curve i u ∉ F.toLink.image := fun i u hm => by
    obtain ⟨l, w, hw⟩ := mem_iUnion.1 hm
    exact hR'F i l u w hw.symm
  have hsupp : R.toFramedLink.support = R'.toFramedLink.support := by
    have key : ∀ i u i' u', tangentMap (𝓡 3) (𝓡 3) φ (L.band i u) = K.band i' u' →
        R.toFramedLink.band (ι i) u = R'.toFramedLink.band (κ i') u' := fun i u i' u' e => by
      refine eq_of_tangentMap_eq g' (hRoff _ _) (hR'off _ _) ?_
      rw [hcomp (hRoff _ _), ← hR, e, ← hR']
    ext p
    constructor
    · intro hp
      obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨i', u', e⟩ := mem_iUnion.1
        (hK.subset ⟨_, mem_iUnion.2 ⟨ι.symm i, u, rfl⟩, rfl⟩)
      exact mem_iUnion.2 ⟨κ i', u', (key _ _ _ _ e.symm).symm.trans
        (congrArg (fun l => R.toFramedLink.band l u) (ι.apply_symm_apply i))⟩
    · intro hp
      obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨q, hq, e⟩ := hK.symm.subset (mem_iUnion.2 ⟨κ.symm i, u, rfl⟩)
      obtain ⟨j, w, rfl⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨ι j, w, (key _ _ _ _ e).trans
        (congrArg (fun l => R'.toFramedLink.band l u) (κ.apply_symm_apply i))⟩
  obtain ⟨v', hs', hv'⟩ := exists_parities_of_isTwistedClass hτ g' hR'F hR' ht htw
  refine ⟨F, R', hR'F, τ, φ ∘ ψ, fun i => φ ∘ σ i, κ, v', hτ, g', hR', hs', hv', ?_⟩
  have hs'' : HasParitiesBeside F R' (φ ∘ ψ) t v' ((fun _ => (1 : ZMod 2)) ∘ κ.symm) := hs'
  -- loops that miss the link and generate
  obtain ⟨J, hJF, ν, ε, hε, hlk, hav⟩ := exists_meridians_avoiding g
    (k := fun j u => (L.band j u).proj) (fun j => L.isFramedLinkBand.contMDiff_proj j)
    fun j u => congrArg Bundle.TotalSpace.proj (L.isFramedLinkBand.periodic j u)
  have hJX : ∀ c u, ψ (toSphereThree (J.curve c u)) ∉ L.image := fun c u hm => by
    obtain ⟨j, w, hw⟩ := FramedLink.mem_image.1 hm
    exact hav c u j w hw
  have hRJ : R.IsApart J := fun j c u w e => hJX c w <| FramedLink.mem_image.2
    ⟨ι.symm j, u, by rw [hR, ι.apply_symm_apply, ← e]; rfl⟩
  have hR'J : R'.IsApart J := fun j c u w e => hJX c w <| (himage _).1 <| FramedLink.mem_image.2
    ⟨κ.symm j, u, by rw [hR', κ.apply_symm_apply, ← e]; rfl⟩
  refine congrArg (surgeryNorm a (2 * r) F * ·) (mul_left_cancel₀
    (pow_ne_zero J.numComponents (two_ne_zero' ℂ)) ?_)
  rw [ha.two_pow_mul_threadValue_eq_sum (P := (fun _ => X) ∘ ι.symm) (e := (fun _ => 1) ∘ ι.symm)
      hτ g hRF hRJ hJF (loopsGenerate_of_meridians hτ g hJF ν hε hlk) (fun _ => hasParity_X) hv,
    ha.two_pow_mul_threadValue_eq_sum (P := (fun _ => X) ∘ κ.symm) (e := (fun _ => 1) ∘ κ.symm)
      hτ g' hR'F hR'J hJF (loopsGenerate_of_meridians hτ g' hJF ν hε hlk) (fun _ => hasParity_X)
      hv']
  refine Finset.sum_congr rfl fun S _ => congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_) ?_
  · have hJoff : ∀ u, J.curve c u ∉ F.toLink.image := fun u hm => by
      obtain ⟨l, w, hw⟩ := mem_iUnion.1 hm
      exact hJF c l u w hw.symm
    obtain ⟨γ₀, hγ₀⟩ := SpatialFramedLink.exists_isFrameCurve g J c hJoff
    have hφd : ContMDiff (𝓡 3) (𝓡 3) 1 φ := φ.contMDiff.of_le (by simp)
    have hγ₁ : J.IsFrameCurve ((φ ∘ ψ) ∘ toSphereThree) c
        ((PositiveFrames.push hφ hφd).comp γ₀) := fun u =>
      ⟨(congrArg (tangentMap (𝓡 3) (𝓡 3) φ) (hγ₀ u).1).trans (hcomp (hJoff u)).symm,
        (congrArg (tangentMap (𝓡 3) (𝓡 3) φ) (hγ₀ u).2).trans (hcomp (hJoff u)).symm⟩
    obtain ⟨γ, rfl⟩ := exists_offLift (X := L.image) hγ₀ (hJX c)
    obtain ⟨γ', hγ'⟩ := exists_offLift (X := K.image) hγ₁
      fun u hm => hJX c u ((himage _).1 hm)
    rw [hs.loopParity_eq hJF hRJ c γ hγ₀, hs''.loopParity_eq hJF hR'J c γ' (hγ' ▸ hγ₁),
      hst γ γ' fun u => (DFunLike.congr_fun hγ' u).symm]
  · refine (spaceBracket_threadEach a _ _).symm.trans ((congrArg (spaceBracket a)
      (SkeinModule.threadEach_eq_of_support_eq ?_ _ _ ?_)).trans (spaceBracket_threadEach a _ _))
    · rw [support_join, support_join, support_join, support_join, hsupp]
    · intro i j u e
      change Fin (R.numComponents + J.numComponents + F.numComponents) at i
      change Fin (R'.numComponents + J.numComponents + F.numComponents) at j
      have e' : ((((R.join J hRJ).join F (isApart_join hRJ hRF hJF)).toFramedLink.band i 0).proj) =
          (((R'.join J hR'J).join F (isApart_join hR'J hR'F hJF)).toFramedLink.band j u).proj := e
      induction i using Fin.addCases with
      | left i =>
        erw [(band_join _).1] at e'
        induction j using Fin.addCases with
        | left j =>
          erw [(band_join _).1] at e'
          simp only [Fin.append_left]
          induction i using Fin.addCases with
          | left i =>
            erw [(band_join _).1] at e'
            induction j using Fin.addCases with
            | left j => simp
            | right j =>
              erw [(band_join _).2] at e'
              exact absurd e' (hRJ i j 0 u)
          | right i =>
            erw [(band_join _).2] at e'
            induction j using Fin.addCases with
            | left j =>
              erw [(band_join _).1] at e'
              exact absurd e'.symm (hR'J j i u 0)
            | right j =>
              erw [(band_join _).2] at e'
              obtain rfl : i = j := (J.toLink.eq_imp i j 0 u e').1
              simp
        | right j =>
          erw [(band_join _).2] at e'
          induction i using Fin.addCases with
          | left i =>
            erw [(band_join _).1] at e'
            exact absurd e' (hRF i j 0 u)
          | right i =>
            erw [(band_join _).2] at e'
            exact absurd e' (hJF i j 0 u)
      | right i =>
        erw [(band_join _).2] at e'
        induction j using Fin.addCases with
        | left j =>
          erw [(band_join _).1] at e'
          induction j using Fin.addCases with
          | left j =>
            erw [(band_join _).1] at e'
            exact absurd e'.symm (hR'F j i u 0)
          | right j =>
            erw [(band_join _).2] at e'
            exact absurd e'.symm (hJF j i u 0)
        | right j => simp

end Canon.SpinModular

end
