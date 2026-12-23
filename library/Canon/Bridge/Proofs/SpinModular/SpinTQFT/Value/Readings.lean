/-
Coloured links of two surgery gluings with one reading in the manifold.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementCohomology
import Canon.Bridge.Proofs.SpinModular.Link.Meridians
import Canon.Bridge.Proofs.SpinModular.Link.Transport
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Expansion
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublinkParity
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationUnique

/-!
# Links read alike in two gluings

Coloured links of space off the surgery links of two gluings onto one manifold that have one image
there have the same normalised brackets beside the surgery links in the Kirby colour.  Loops off a
surgery link whose images generate the homology modulo two of the manifold separate the admissible
parities of the surgery components.

## Main definitions

* `Canon.SpinModular.LoopsGenerate`: the images of loops generate the homology modulo two.

## Main results

* `Canon.SpinModular.surgeryNorm_mul_threadValue_eq_of_readings`
* `Canon.SpinModular.eq_of_loopParity_eq`
* `Canon.SpinModular.loopsGenerate_of_meridians`
* `Canon.SpinModular.HasParitiesBeside.loopParity_eq`
-/

noncomputable section

open Polynomial Function Set
open scoped Manifold ContDiff

namespace Canon.SpinModular

open _root_.SpinModular (HasLinkingValues existsUnique_linkingValues existsUnique_hom_spatial)
open Canon.Skein Canon.Skein.SpaceBracket

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Carried

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- A link in space off the surgery link gives one in the manifold. -/
theorem exists_carriedLink (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (R : FramedLink (𝓡 3) E3) (hd : Disjoint R.image F.toFramedLink.image) :
    ∃ (L : FramedLink (𝓡 3) M) (ι : Fin L.numComponents ≃ Fin R.numComponents),
      ∀ j t, L.band j t = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.band (ι j) t) := by
  let S := g.cores
  obtain ⟨L₀, hL₀⟩ := R.exists_map_subtypeVal_eq S.spaceOpens fun y hy => by
    rw [S.coe_spaceOpens]
    rintro (h | h)
    · rw [show (⋃ i, range fun z : Circle => S.T i (z, 0)) = F.toLink.image from
        Link.IsSurgeryGluing.cores_image g.tubes] at h
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      exact disjoint_left.1 hd hy (FramedLink.mem_image.2 ⟨i, t, rfl⟩)
    · exact Finset.notMem_empty _ h
  let e : S.spaceOpens → M := Subtype.val ∘ S.spaceDiffeo
  have he : ContMDiff (𝓡 3) (𝓡 3) ∞ e := contMDiff_subtype_val.comp S.contMDiff_spaceDiffeo
  have hei : Injective e := Subtype.val_injective.comp S.injective_spaceDiffeo
  have heo : IsOrientationPreserving ((standardOrientation 3).restrict S.spaceOpens) o e :=
    fun y => PreservesOrientationAt.comp (o.isOrientationPreserving_restrict S.manifoldOpens _)
      (S.isOrientationPreserving_spaceDiffeo y)
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (S.contMDiff_spaceDiffeo.mdifferentiableAt (by simp))
  obtain rfl := (hL₀ Subtype.val_injective
    ((standardOrientation 3).isOrientationPreserving_restrict S.spaceOpens).injective_mfderiv).symm
  refine ⟨L₀.map he hei heo.injective_mfderiv, Equiv.refl _, fun j t => ?_⟩
  have hy := (L₀.band j t).proj.2
  rw [← SetLike.mem_coe, S.coe_spaceOpens] at hy
  exact tangentMap_comp_at _ ((S.isLocalDiffeomorphAt_e _ hy).mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))

end Carried

/-- A joined link has the bands of the two parts. -/
theorem threadEach_join_eq_union {a : ℂˣ} {R F : SpatialFramedLink} (h : R.IsApart F)
    (hd : Disjoint R.toFramedLink.image F.toFramedLink.image)
    (P : Fin (R.numComponents + F.numComponents) → ℂ[X]) :
    SkeinModule.threadEach (standardOrientation 3) a (R.join F h).toFramedLink P =
      SkeinModule.threadEach (standardOrientation 3) a
        (R.toFramedLink.union F.toFramedLink hd) P := by
  have hb : ∀ (c : Fin (R.numComponents + F.numComponents)) (t : ℝ),
      (R.join F h).toFramedLink.band c t =
        (R.toFramedLink.union F.toFramedLink hd).band c t := fun c t => by
    show (⟨(R.join F h).curve c t, (R.join F h).framing c t⟩ : TangentBundle (𝓡 3) E3) = _
    induction c using Fin.addCases with
    | left j =>
      rw [SpatialFramedLink.join_curve_left, SpatialFramedLink.join_framing_left]
      exact (congrFun (Fin.append_left R.toFramedLink.band F.toFramedLink.band j) t).symm
    | right j =>
      rw [SpatialFramedLink.join_curve_right, SpatialFramedLink.join_framing_right]
      exact (congrFun (Fin.append_right R.toFramedLink.band F.toFramedLink.band j) t).symm
  exact SkeinModule.threadEach_of_band_eq (o := standardOrientation 3) (A := a)
    (K := R.toFramedLink.union F.toFramedLink hd) (K' := (R.join F h).toFramedLink) (Equiv.refl _)
    (fun _ => false) hb P

variable {M : ClosedOrientedManifold 3} {F F' R R' K : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
  {τ' : Fin F'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → M.carrier}
  {σ' : Fin F'.numComponents → ℝ × ℂ → M.carrier} {a : ℂˣ} {r : ℕ}

open Classical in
/-- **Links read alike in two gluings** have the same normalised brackets beside the surgery
links. -/
theorem surgeryNorm_mul_threadValue_eq_of_readings (ha : IsSpinRoot r a)
    (ht : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (ht' : F'.toLink.HasTubeFramings τ' F'.framingNumber)
    (g' : F'.toLink.IsSurgeryGluing M.orientation τ' ψ' σ')
    (h : R.IsApart F) (h' : R'.IsApart F') (eR : Fin R.numComponents ≃ Fin R'.numComponents)
    (hb : ∀ j t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band j t) =
      tangentMap (𝓡 3) (𝓡 3) (ψ' ∘ toSphereThree) (R'.toFramedLink.band (eR j) t))
    (P : Fin R'.numComponents → ℂ[X]) :
    surgeryNorm a (2 * r) F * threadValue a (R.join F h).toFramedLink
        (Fin.append (P ∘ eR) fun _ => levelKirbyColour a (2 * r) :
          Fin (R.numComponents + F.numComponents) → ℂ[X]) =
      surgeryNorm a (2 * r) F' * threadValue a (R'.join F' h').toFramedLink
        (Fin.append P fun _ => levelKirbyColour a (2 * r) :
          Fin (R'.numComponents + F'.numComponents) → ℂ[X]) := by
  have hp : 3 ≤ 2 * r := by have := Nat.le_of_dvd ha.pos ha.four_dvd; omega
  have hA : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rw [show 2 * (2 * r) = 4 * r by ring]
    exact ha.primitive
  obtain ⟨Φ, hΦ⟩ := Link.IsSurgeryGluing.exists_presentationFunctional hp hA ht g
  obtain ⟨Φ', hΦ'⟩ := Link.IsSurgeryGluing.exists_presentationFunctional hp hA ht' g'
  obtain rfl := hΦ.eq hp hA ht g ht' g' hΦ'
  have hd := disjoint_image_of_isApart h
  have hd' := disjoint_image_of_isApart h'
  obtain ⟨L, ι, hL⟩ := exists_carriedLink g R.toFramedLink hd
  have h₁ := hΦ.apply_threadEach_of_band_eq g R.toFramedLink hd L ι hL (P ∘ eR)
  have h₂ := hΦ'.apply_threadEach_of_band_eq g' R'.toFramedLink hd' L (ι.trans eR)
    (fun j t => (hL j t).trans (hb _ t)) P
  erw [← spaceBracket_threadEach, ← spaceBracket_threadEach,
    threadEach_join_eq_union h hd, threadEach_join_eq_union h' hd']
  exact h₁.symm.trans h₂

/-- The images of the loops `K` generate the homology modulo two of the manifold: a homomorphism
to `ℤ/2` that vanishes on their classes is zero. -/
def LoopsGenerate {M : Type} [TopologicalSpace M] (ψ : SphereThree → M) (K : SpatialFramedLink) :
    Prop :=
  ∀ h : singularHomology 1 M →+ ZMod 2,
    (∀ (c : Fin K.numComponents) (γ : C(Circle, M)),
      (∀ t, γ (Circle.exp (2 * Real.pi * t)) = ψ (toSphereThree (K.curve c t))) →
        h (closedCurveClass γ) = 0) → h = 0

/-- The class of a homomorphism on the image of a loop off the surgery link. -/
theorem exists_loop_linkingValue [ConnectedSpace M.carrier]
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ) (hKF : K.IsApart F)
    {h : singularHomology 1 M.carrier →+ ZMod 2} {w : Fin F.numComponents → ZMod 2}
    (hw : HasLinkingValues F.toLink (h.comp (singularHomologyMap 1 g.spatial)) w)
    (c : Fin K.numComponents) (γ : C(Circle, M.carrier))
    (hγ : ∀ t, γ (Circle.exp (2 * Real.pi * t)) = ψ (toSphereThree (K.curve c t))) :
    h (closedCurveClass γ) = ∑ j, (loopLinking hKF c j : ZMod 2) * w j := by
  have hK : ∀ t, K.curve c t ∉ F.toLink.image := fun t hm => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    exact hKF c j t s hs.symm
  obtain ⟨d, hd⟩ := K.exists_circleMap_complement c hK
  have hdis : ∀ j, AreDisjointLoops (K.curve c) (F.curve j) := fun j =>
    { contDiff_left := (K.smooth c).of_le (by simp)
      contDiff_right := (F.smooth j).of_le (by simp)
      periodic_left := K.periodic c
      periodic_right := F.periodic j
      apply_ne := fun x y => hKF c j x y }
  have hγd : γ = g.spatial.comp d := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    rw [hγ, ← hd t]
    rfl
  have e := hw d (K.curve c) hdis hd
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, ← hγd] at e
  refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [zsmul_eq_mul, linkingNumber_eq_of_eq_intCast (hdis j) (loopLinking_cast hKF c j).symm]

/-- The small meridians of the surgery link generate. -/
theorem loopsGenerate_of_meridians [ConnectedSpace M.carrier]
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ) (hKF : K.IsApart F)
    (ν : Fin K.numComponents ≃ Fin F.numComponents) {ε : Fin K.numComponents → ℤ}
    (hε : ∀ i, ε i * ε i = 1)
    (hlk : ∀ i l, loopLinking hKF i l = if l = ν i then ε i else 0) :
    LoopsGenerate ψ K := by
  intro h hh
  obtain ⟨w, hw, -⟩ := existsUnique_linkingValues g.tubes
    (h.comp (singularHomologyMap 1 g.spatial))
  have hw0 : w = 0 := funext fun l => by
    obtain ⟨i, rfl⟩ := ν.surjective l
    have hK : ∀ t, K.curve i t ∉ F.toLink.image := fun t hm => by
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
      exact hKF i j t s hs.symm
    obtain ⟨d, hd⟩ := K.exists_circleMap_complement i hK
    have e := exists_loop_linkingValue g hKF hw i (g.spatial.comp d) fun t => by
      rw [← hd t]; rfl
    rw [hh i (g.spatial.comp d) fun t => by rw [← hd t]; rfl,
      Finset.sum_eq_single (ν i) (fun l _ hl => by rw [hlk, if_neg hl, Int.cast_zero, zero_mul])
        fun hi => absurd (Finset.mem_univ _) hi, hlk, if_pos rfl] at e
    have he : (ε i : ZMod 2) = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (hε i) with h1 | h1 <;> rw [h1] <;> decide
    rw [he, one_mul] at e
    exact e.symm
  subst hw0
  refine (existsUnique_hom_spatial hτ g (v := (0 : Fin F.numComponents → ZMod 2))
    (fun i => by simp)).unique hw ?_
  intro d γ hγ hd
  simp

/-- **Generating loops separate admissible parities.** -/
theorem eq_of_loopParity_eq [ConnectedSpace M.carrier]
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ) {hRF : R.IsApart F} (hRK : R.IsApart K)
    (hKF : K.IsApart F) (hgen : LoopsGenerate ψ K) {e : Fin R.numComponents → ZMod 2}
    {u v : Fin F.numComponents → ZMod 2} (hu : IsAdmissibleBeside hRF u e)
    (hv : IsAdmissibleBeside hRF v e)
    (h : ∀ c, loopParity hKF hRK u e c = loopParity hKF hRK v e c) : u = v := by
  have hw : ∀ i, ∑ j, F.linkingMatrix i j • (u - v) j = 0 := fun i => by
    have e1 := hu i
    have e2 := hv i
    simp only [zsmul_eq_mul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linear_combination e1 - e2
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom_spatial hτ g hw
  have hφ0 : φ = 0 := hgen φ fun c γ hγ => by
    rw [exists_loop_linkingValue g hKF hφ c γ hγ]
    have e3 := h c
    simp only [loopParity] at e3
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linear_combination e3
  obtain ⟨k, -, huniq⟩ := existsUnique_linkingValues g.tubes
    (φ.comp (singularHomologyMap 1 g.spatial))
  have h0 : HasLinkingValues F.toLink (φ.comp (singularHomologyMap 1 g.spatial))
      (0 : Fin F.numComponents → ZMod 2) := fun d γ hγ hd => by simp [hφ0]
  exact sub_eq_zero.1 ((huniq _ hφ).trans (huniq _ h0).symm)

section Frames

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) N} {X : Set N} {ψ₀ : SphereThree → N}

/-- A curve of frames of a loop of space whose image misses `X` lies over the complement of
`X`. -/
theorem exists_offLift {i : Fin K.numComponents} {γ : C(Circle, PositiveFrames o 3)}
    (hγ : K.IsFrameCurve (ψ₀ ∘ toSphereThree) i γ)
    (hX : ∀ t, ψ₀ (toSphereThree (K.curve i t)) ∉ X) :
    ∃ γ' : C(Circle, ↥(framesOver o Xᶜ)),
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(framesOver o Xᶜ), PositiveFrames o 3)).comp γ' = γ := by
  have hm : ∀ z, γ z ∈ framesOver o Xᶜ := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    show ((γ _).1 0).proj ∉ X
    rw [(hγ t).1]
    exact hX t
  exact ⟨⟨fun z => ⟨γ z, hm z⟩, γ.continuous.subtype_mk hm⟩, rfl⟩

/-- The parities of a loop off the links are one more than the value of the class. -/
theorem HasParitiesBeside.loopParity_eq {s : OffClass o X} {v : Fin F.numComponents → ZMod 2}
    {e : Fin R.numComponents → ZMod 2} (hs : HasParitiesBeside F R ψ₀ s v e)
    (hKF : K.IsApart F) (hRK : R.IsApart K) (c : Fin K.numComponents)
    (γ : C(Circle, ↥(framesOver o Xᶜ)))
    (hγ : K.IsFrameCurve (ψ₀ ∘ toSphereThree) c
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(framesOver o Xᶜ), PositiveFrames o 3)).comp γ)) :
    loopParity hKF hRK v e c = 1 + s (closedCurveClass γ) := by
  rw [hs K c (fun t hm => by
      obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
      exact hKF c j t u hu.symm)
    (fun t hm => by
      obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
      exact hRK j c u t hu) γ hγ (loopLinking hKF c) (fun j => loopLinking hRK j c)
    (fun j => loopLinking_cast hKF c j) fun j => (loopLinking_cast hRK j c).trans
      (gaussLinkingIntegral_comm
        { contDiff_left := (K.smooth c).of_le (by simp)
          contDiff_right := (R.smooth j).of_le (by simp)
          periodic_left := K.periodic c
          periodic_right := R.periodic j
          apply_ne := fun x y e => hRK j c y x e.symm })]
  rw [loopParity, ← add_assoc, ← add_assoc, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end Frames

end Canon.SpinModular

end
