/-
Parities of a twisted class on a gluing.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Exterior
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Surgery
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Expansion
import Canon.Other.Proofs.Lemmas.Knot.ComplementConnected
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AngleCharacter
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldWinding

/-!
# Parities of a class twisted on a link

A class on the frames of the complement of a link with the value one on turns that does not extend
over any point of the link has, on every gluing along a surgery link with the link read off it as
`R`, the parity one about every component of `R` and admissible parities about the surgery link:
the circles of discs of the new solid tori bound in the complement of the link.

## Main definitions

* `Canon.SpinModular.IsTwistedClass`: a class extends over no point of the removed set.

## Main results

* `Canon.SpinModular.exists_parities_of_isTwistedClass`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Real

namespace Canon.SpinModular

open _root_.SpinModular (HasTurnValue HasLinkingValues apply_prodMk existsUnique_linkingValues
  existsUnique_hom_linkingValues matrixParity_frameCurve twoTorsionHom_intCast)
open Canon.SpinBall (PosMatrix matrixParity)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {G : Type*} [AddCommGroup G]

/-- A class with linking coefficients vanishes on a closed curve in a convex set that the
components with coefficients other than zero avoid. -/
theorem apply_eq_zero_of_convex {J : Link} {τ : Fin J.numComponents → ℝ × ℂ → E3}
    (h : J.IsOpenTubeFamily τ) {α : singularHomology 1 ↥J.complement →+ G}
    {w : Fin J.numComponents → G} (hα : HasLinkingValues J α w) {B : Set E3} (hB : Convex ℝ B)
    (hw : ∀ k, w k ≠ 0 → ∀ t, J.curve k t ∉ B) (d : C(Circle, ↥J.complement))
    (hd : ∀ z, (d z).1 ∈ B) : α (closedCurveClass d) = 0 := by
  classical
  let K : Fin J.numComponents → Link := fun k =>
    { numComponents := 1
      curve := fun _ => J.curve k
      smooth := fun _ => J.smooth k
      periodic := fun _ => J.periodic k
      deriv_ne_zero := fun _ => J.deriv_ne_zero k
      eq_imp := fun i j s t e => ⟨Subsingleton.elim i j, (J.eq_imp k k s t e).2⟩ }
  have hKJ : ∀ (k) (x : ↥J.complement), x.1 ∉ (K k).image := fun k x hm => by
    obtain ⟨i, ht⟩ := (mem_iUnion (s := fun _ : Fin 1 => range (J.curve k))).1 hm
    exact x.2 (mem_iUnion.2 ⟨k, ht⟩)
  let inc : ∀ k, C(↥J.complement, ↥(K k).complement) := fun k =>
    ⟨fun x => ⟨x.1, hKJ k x⟩, continuous_subtype_val.subtype_mk _⟩
  choose χ hχ using fun k => (K k).exists_hom_linkingNumber (0 : Fin 1)
  let β : singularHomology 1 ↥J.complement →+ G :=
    ∑ k, (zmultiplesHom G (w k)).comp
      ((χ k).comp (singularHomologyMap 1 ((K k).complementMap.comp (inc k))))
  have hβv : ∀ c : C(Circle, ↥J.complement), β (closedCurveClass c) =
      ∑ k, χ k (closedCurveClass ((K k).complementMap.comp ((inc k).comp c))) • w k := fun c => by
    simp [β, singularHomologyMap_closedCurveClass, ContinuousMap.comp_assoc]
  have hβ : HasLinkingValues J β w := fun c γ hγ hc => by
    rw [hβv]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [closedCurveClass_eq_loopHomologyClass]
    exact congrArg (· • w k) (hχ k ((inc k).comp c) γ (hγ k) hc)
  rw [(existsUnique_hom_linkingValues h w).unique hα hβ, hβv]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : w k = 0
  · rw [hk, smul_zero]
  have hBK : ∀ x ∈ B, x ∉ (K k).image := fun x hx hm => by
    obtain ⟨i, t, rfl⟩ := (mem_iUnion (s := fun _ : Fin 1 => range (J.curve k))).1 hm
    exact hw k hk t hx
  let j : C(↥B, ↥(K k).complement) :=
    ⟨fun x => ⟨x.1, hBK x.1 x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let d' : C(Circle, ↥B) := ⟨fun z => ⟨(d z).1, hd z⟩, by fun_prop⟩
  have : ContractibleSpace ↥B := hB.contractibleSpace ⟨(d 1).1, hd 1⟩
  rw [show (K k).complementMap.comp ((inc k).comp d) = ((K k).complementMap.comp j).comp d' from
      rfl, ← singularHomologyMap_closedCurveClass, closedCurveClass_eq_zero, map_zero, map_zero,
    zero_smul]

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {X : Set M}

/-- In every neighbourhood of every point of `X` a closed curve of frames off `X` that bounds
among the frames over the neighbourhood has the value one. -/
def IsTwistedClass (s : OffClass o X) : Prop :=
  ∀ x ∈ X, ∀ U : Set M, IsOpen U → x ∈ U →
    ∃ (γ : C(Circle, ↥(framesOver o Xᶜ))) (hU : ∀ z, (γ z).1 ∈ framesOver o U),
      closedCurveClass (⟨fun z => ⟨(γ z).1, hU z⟩, by fun_prop⟩ : C(Circle, ↥(framesOver o U))) =
          0 ∧
        s (closedCurveClass γ) = 1

variable {F R : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {L : FramedLink (𝓡 3) M}
  {ι : Fin L.numComponents ≃ Fin R.numComponents}

/-- The complement of a union is the points off the parts. -/
theorem mem_complement_join (hRF : R.IsApart F) (x : E3) :
    x ∈ (R.join F hRF).toLink.complement ↔ x ∉ F.toLink.image ∧ x ∉ R.toLink.image := by
  show x ∉ (R.join F hRF).toLink.image ↔ _
  constructor
  · refine fun hx => ⟨fun hm => hx ?_, fun hm => hx ?_⟩
    · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨Fin.natAdd R.numComponents l, t,
        congrFun (SpatialFramedLink.join_curve_right hRF l) t⟩
    · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨Fin.castAdd F.numComponents l, t,
        congrFun (SpatialFramedLink.join_curve_left hRF l) t⟩
  · rintro ⟨hF, hR'⟩ hm
    obtain ⟨l, t, ht⟩ := mem_iUnion.1 hm
    change Fin (R.numComponents + F.numComponents) at l
    induction l using Fin.addCases with
    | left i =>
      exact hR' (mem_iUnion.2 ⟨i, t,
        (congrFun (SpatialFramedLink.join_curve_left hRF i) t).symm.trans ht⟩)
    | right i =>
      exact hF (mem_iUnion.2 ⟨i, t,
        (congrFun (SpatialFramedLink.join_curve_right hRF i) t).symm.trans ht⟩)

/-- The images of the components of the link read lie on it. -/
theorem mem_image_of_reading (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    (c : Fin R.numComponents) (t : ℝ) : ψ (toSphereThree (R.curve c t)) ∈ L.image := by
  refine FramedLink.mem_image.2 ⟨ι.symm c, t, ?_⟩
  rw [hR, ι.apply_symm_apply]
  rfl

/-- Points of space off both links go off the link. -/
theorem notMem_image_of_reading (g : F.toLink.IsSurgeryGluing o τ ψ σ) (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    (x : ↥(R.join F hRF).toLink.complement) : ψ (toSphereThree x.1) ∉ L.image := fun hm => by
  obtain ⟨j, t, ht⟩ := FramedLink.mem_image.1 hm
  rw [hR] at ht
  have hF' : R.curve (ι j) t ∉ F.toLink.image := fun hm => by
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    exact hRF (ι j) l t u hu.symm
  obtain ⟨hxF, hxR⟩ := (mem_complement_join hRF x.1).1 x.2
  refine hxR (mem_iUnion.2 ⟨ι j, t, toSphereThree_injective ?_⟩)
  exact g.exterior_injective (fun m => hF' (toSphereThree_injective.mem_set_image.1 m))
    (fun m => hxF (toSphereThree_injective.mem_set_image.1 m)) ht

/-- The component numbered `c` of the link read, in the union with the surgery link. -/
def readIndex (hRF : R.IsApart F) (c : Fin R.numComponents) :
    Fin (R.join F hRF).toLink.numComponents :=
  Fin.castAdd F.numComponents c

/-- The component numbered `c` of the surgery link, in the union with the link read. -/
def surgeryIndex (hRF : R.IsApart F) (c : Fin F.numComponents) :
    Fin (R.join F hRF).toLink.numComponents :=
  Fin.natAdd R.numComponents c

/-- The complement of the union, in the complement of the surgery link. -/
def readComplementMap (hRF : R.IsApart F) :
    C(↥(R.join F hRF).toLink.complement, ↥F.toLink.complement) :=
  ⟨fun x => ⟨x.1, ((mem_complement_join hRF x.1).1 x.2).1⟩, continuous_subtype_val.subtype_mk _⟩

/-- The coordinate frame off both links lies over the complement of the link. -/
theorem exists_offField (g : F.toLink.IsSurgeryGluing o τ ψ σ) (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t)) :
    ∃ eJ : C(↥(R.join F hRF).toLink.complement, ↥(framesOver o L.imageᶜ)),
      ∀ x, (eJ x).1 = g.exteriorFrame (readComplementMap hRF x) := by
  have h : ∀ x, g.exteriorFrame (readComplementMap hRF x) ∈ framesOver o L.imageᶜ := fun x =>
    notMem_image_of_reading g hRF hR x
  exact ⟨⟨fun x => ⟨_, h x⟩,
    (g.exteriorFrame.continuous.comp (readComplementMap hRF).continuous).subtype_mk h⟩,
    fun x => rfl⟩

/-- A class with the value one on turns is, on frames over curves off both links, the parity of
the frames plus its value on the coordinate frame. -/
theorem apply_eq_parity_add (g : F.toLink.IsSurgeryGluing o τ ψ σ) {hRF : R.IsApart F}
    {s : OffClass o X} (hs : HasTurnValue (1 : ZMod 2) s)
    {eJ : C(↥(R.join F hRF).toLink.complement, ↥(framesOver o Xᶜ))}
    (he : ∀ x, (eJ x).1 = g.exteriorFrame (readComplementMap hRF x))
    {γ : C(Circle, ↥(framesOver o Xᶜ))} {d : C(Circle, ↥(R.join F hRF).toLink.complement)}
    {A : C(Circle, PosMatrix)}
    (hγ : ∀ z, (γ z).1 =
      PositiveFrames.combine (A z) (g.exteriorFrame (readComplementMap hRF (d z)))) :
    s (closedCurveClass γ) =
      matrixParity (closedCurveClass A) + s (closedCurveClass (eJ.comp d)) := by
  have hc : (1 : ZMod 2) + 1 = 0 := by decide
  have hFr : ∀ p : ↥(R.join F hRF).toLink.complement × PosMatrix,
      PositiveFrames.combine p.2 (g.exteriorFrame (readComplementMap hRF p.1)) ∈
        framesOver o Xᶜ := fun p => by
    show PositiveFrames.foot o 3 _ ∈ Xᶜ
    rw [PositiveFrames.foot_combine, ← he]
    exact (eJ p.1).2
  let Fr : C(↥(R.join F hRF).toLink.complement × PosMatrix, ↥(framesOver o Xᶜ)) :=
    ⟨fun p => ⟨_, hFr p⟩, Continuous.subtype_mk (PositiveFrames.continuous_combine continuous_snd
      (g.exteriorFrame.continuous.comp
        ((readComplementMap hRF).continuous.comp continuous_fst))) hFr⟩
  rw [show γ = Fr.comp (d.prodMk A) from ContinuousMap.ext fun z => Subtype.ext (hγ z)]
  refine (apply_prodMk hc s Fr (fun x => hs _ (PositiveFrames.isPlaneTurn_combine_turnMatrix
    (g.exteriorFrame (readComplementMap hRF x)))) d A).trans ?_
  refine congrArg₂ (· + ·) ?_ (congrArg (fun γ => s (closedCurveClass γ))
    (ContinuousMap.ext fun z => Subtype.ext ((PositiveFrames.combine_one _).trans (he _).symm)))
  generalize matrixParity (closedCurveClass A) = p
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective p
  rw [twoTorsionHom_intCast, zsmul_one]

/-- The value of a class on frames over curves off both links: the parity of the frames and the
linking coefficients. -/
theorem exists_jointValues (g : F.toLink.IsSurgeryGluing o τ ψ σ) (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    {s : OffClass o L.image} (hs : HasTurnValue (1 : ZMod 2) s) :
    ∃ w : Fin (R.join F hRF).toLink.numComponents → ZMod 2,
      ∀ (γ : C(Circle, ↥(framesOver o L.imageᶜ))) (A : C(Circle, PosMatrix))
        (d : C(Circle, ↥F.toLink.complement)), (∀ z, (d z).1 ∉ R.toLink.image) →
        (∀ z, (γ z).1 = PositiveFrames.combine (A z) (g.exteriorFrame (d z))) →
        (∀ B : Set E3, Convex ℝ B → (∀ k, w k ≠ 0 → ∀ t, (R.join F hRF).toLink.curve k t ∉ B) →
          (∀ z, (d z).1 ∈ B) → s (closedCurveClass γ) = matrixParity (closedCurveClass A)) ∧
        ∀ γ₀ : ℝ → E3, (∀ t, (d (Circle.exp (2 * π * t))).1 = γ₀ t) → ContDiff ℝ 1 γ₀ →
          Periodic γ₀ 1 → ∀ (lk : Fin F.numComponents → ℤ) (lk' : Fin R.numComponents → ℤ),
          (∀ j, (lk j : ℝ) = gaussLinkingIntegral γ₀ (F.curve j)) →
          (∀ j, (lk' j : ℝ) = gaussLinkingIntegral γ₀ (R.curve j)) →
          s (closedCurveClass γ) = matrixParity (closedCurveClass A) +
            (∑ j, (lk j : ZMod 2) * w (surgeryIndex hRF j) +
              ∑ j, (lk' j : ZMod 2) * w (readIndex hRF j)) := by
  let J : Link := (R.join F hRF).toLink
  obtain ⟨eJ, he⟩ := exists_offField g hRF hR
  let α : singularHomology 1 ↥J.complement →+ ZMod 2 := s.comp (singularHomologyMap 1 eJ)
  obtain ⟨T, hT⟩ := J.exists_isOpenTubeFamily
  obtain ⟨w, hw, -⟩ := existsUnique_linkingValues hT α
  refine ⟨w, fun γ A d₀ hdR hγ => ?_⟩
  let d : C(Circle, ↥J.complement) :=
    ⟨fun z => ⟨(d₀ z).1, (mem_complement_join hRF _).2 ⟨(d₀ z).2, hdR z⟩⟩, by fun_prop⟩
  have hval : s (closedCurveClass γ) =
      matrixParity (closedCurveClass A) + α (closedCurveClass d) := by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact apply_eq_parity_add g hs he (d := d) hγ
  refine ⟨fun B hB hwB hdB => ?_, fun γ₀ hd hsm hper lk lk' hlk hlk' => ?_⟩
  · rw [hval, apply_eq_zero_of_convex hT hw hB hwB d hdB, add_zero]
  rw [hval]
  refine congrArg _ ?_
  have hdis : ∀ i, AreDisjointLoops γ₀ (J.curve i) := fun i =>
    { contDiff_left := hsm
      contDiff_right := (J.smooth i).of_le (by simp)
      periodic_left := hper
      periodic_right := J.periodic i
      apply_ne := fun a b e => (d (Circle.exp (2 * π * a))).2
        (mem_iUnion.2 ⟨i, b, e.symm.trans (hd a).symm⟩) }
  rw [hw d γ₀ hdis hd]
  refine (Fin.sum_univ_add (fun i : Fin (R.numComponents + F.numComponents) =>
    Canon.linkingNumber (hdis i) • w i)).trans ((congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)).trans
        (add_comm _ _))
  · refine (zsmul_eq_mul _ _).trans (congrArg (fun n : ℤ => (n : ZMod 2) * w (readIndex hRF j))
      (linkingNumber_eq_of_eq_intCast _ (k := lk' j) ?_))
    exact (congrArg (gaussLinkingIntegral γ₀) (SpatialFramedLink.join_curve_left hRF j)).trans
      (hlk' j).symm
  · refine (zsmul_eq_mul _ _).trans (congrArg (fun n : ℤ => (n : ZMod 2) * w (surgeryIndex hRF j))
      (linkingNumber_eq_of_eq_intCast _ (k := lk j) ?_))
    exact (congrArg (gaussLinkingIntegral γ₀) (SpatialFramedLink.join_curve_right hRF j)).trans
      (hlk j).symm

/-- A curve of frames that bounds among the frames over a part of the exterior carried to the
manifold differs from the coordinate frame by matrices of even parity. -/
theorem exists_matrices_of_bounding (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    {B : Set ↥F.toLink.complement} (γ : C(Circle, PositiveFrames o 3))
    (hU : ∀ z, γ z ∈ framesOver o (g.spatial '' B))
    (h0 : closedCurveClass (⟨fun z => ⟨γ z, hU z⟩, γ.continuous.subtype_mk hU⟩ :
      C(Circle, ↥(framesOver o (g.spatial '' B)))) = 0) :
    ∃ (d : C(Circle, ↥F.toLink.complement)) (A : C(Circle, PosMatrix)), (∀ z, d z ∈ B) ∧
      (∀ z, γ z = PositiveFrames.combine (A z) (g.exteriorFrame (d z))) ∧
      matrixParity (closedCurveClass A) = 0 := by
  let e : ↥F.toLink.complement ≃ₜ ↥(range g.spatial) :=
    g.isOpenEmbedding_spatial.isEmbedding.toHomeomorph
  have hback : ∀ f : ↥(framesOver o (g.spatial '' B)),
      PositiveFrames.foot o 3 f.1 ∈ range g.spatial := fun f => image_subset_range _ _ f.2
  let p : C(↥(framesOver o (g.spatial '' B)), ↥F.toLink.complement) :=
    ⟨fun f => e.symm ⟨_, hback f⟩, e.symm.continuous.comp
      (((PositiveFrames.foot o 3).continuous.comp continuous_subtype_val).subtype_mk hback)⟩
  have hp : ∀ f, g.spatial (p f) = PositiveFrames.foot o 3 f.1 := fun f =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hback f⟩)
  let val : C(↥(framesOver o (g.spatial '' B)), PositiveFrames o 3) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let Q := PositiveFrames.ratioMap (g.exteriorFrame.comp p) val fun f => hp f
  let γU : C(Circle, ↥(framesOver o (g.spatial '' B))) :=
    ⟨fun z => ⟨γ z, hU z⟩, γ.continuous.subtype_mk hU⟩
  refine ⟨p.comp γU, Q.comp γU, fun z => ?_,
    fun z => (PositiveFrames.combine_ratio _ _ (hp (γU z))).symm, ?_⟩
  · obtain ⟨q, hq, hqe⟩ := (γU z).2
    have h := g.isOpenEmbedding_spatial.injective (hqe.trans (hp (γU z)).symm)
    rw [h] at hq
    exact hq
  · rw [← singularHomologyMap_closedCurveClass, h0, map_zero, map_zero]

/-- A twisted class has the parity one about the link read. -/
theorem eq_one_of_isTwistedClass (g : F.toLink.IsSurgeryGluing o τ ψ σ) (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    {s : OffClass o L.image} (htw : IsTwistedClass s)
    {w : Fin (R.join F hRF).toLink.numComponents → ZMod 2}
    (hw : ∀ (γ : C(Circle, ↥(framesOver o L.imageᶜ))) (A : C(Circle, PosMatrix))
        (d : C(Circle, ↥F.toLink.complement)), (∀ z, (d z).1 ∉ R.toLink.image) →
        (∀ z, (γ z).1 = PositiveFrames.combine (A z) (g.exteriorFrame (d z))) →
        ∀ B : Set E3, Convex ℝ B → (∀ k, w k ≠ 0 → ∀ t, (R.join F hRF).toLink.curve k t ∉ B) →
          (∀ z, (d z).1 ∈ B) → s (closedCurveClass γ) = matrixParity (closedCurveClass A))
    (c : Fin R.numComponents) : w (readIndex hRF c) = 1 := by
  by_contra hne
  have h0 : w (readIndex hRF c) = 0 := by
    revert hne
    generalize w (readIndex hRF c) = q
    revert q
    decide
  set y := R.curve c 0 with hy
  set C : Set E3 := F.toLink.image ∪ ⋃ k ∈ ({c}ᶜ : Set (Fin R.numComponents)), range (R.curve k)
    with hC
  have hCc : IsClosed C :=
    F.toLink.isCompact_image.isClosed.union ((Set.toFinite _).isClosed_biUnion fun k _ =>
      ((R.periodic k).compact_of_continuous one_ne_zero (R.smooth k).continuous).isClosed)
  have hyC : y ∉ C := by
    rintro (hm | hm)
    · obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
      exact hRF c l 0 u hu.symm
    · simp only [mem_iUnion, mem_range] at hm
      obtain ⟨k, hk, u, hu⟩ := hm
      exact hk (R.eq_imp k c u 0 hu).1
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hCc.isOpen_compl y hyC
  have hyF : y ∉ F.toLink.image := fun hm => hyC (.inl hm)
  let B : Set ↥F.toLink.complement := Subtype.val ⁻¹' ball y ρ
  have hBo : IsOpen B := isOpen_ball.preimage continuous_subtype_val
  have hUo : IsOpen (g.spatial '' B) := g.isOpenEmbedding_spatial.isOpenMap B hBo
  have hyU : ψ (toSphereThree y) ∈ g.spatial '' B :=
    ⟨(⟨y, hyF⟩ : ↥F.toLink.complement), mem_ball_self (x := y) hρ, rfl⟩
  obtain ⟨γ, hγU, hγ0, hγ1⟩ :=
    htw (ψ (toSphereThree y)) (mem_image_of_reading hR c 0) (g.spatial '' B) hUo hyU
  let γ' : C(Circle, PositiveFrames o 3) := ⟨fun z => (γ z).1, by fun_prop⟩
  obtain ⟨d, A, hdB, hA, hA0⟩ := exists_matrices_of_bounding g γ' hγU hγ0
  have hdR : ∀ z, (d z).1 ∉ R.toLink.image := fun z hm => (γ z).2 (by
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    have hf := congrArg (PositiveFrames.foot o 3) (hA z)
    rw [PositiveFrames.foot_combine] at hf
    show PositiveFrames.foot o 3 (γ' z) ∈ L.image
    rw [hf, show PositiveFrames.foot o 3 (g.exteriorFrame (d z)) = ψ (toSphereThree (d z).1)
      from rfl, ← hu]
    exact mem_image_of_reading hR k u)
  rw [hw γ A d hdR hA (ball y ρ) (convex_ball y ρ) (fun k hk t hm => ?_) hdB, hA0] at hγ1
  · exact zero_ne_one hγ1
  · refine hball hm ?_
    change Fin (R.numComponents + F.numComponents) at k
    induction k using Fin.addCases with
    | left i =>
      exact .inr (mem_biUnion (show i ≠ c from fun e => hk (e ▸ h0))
        ⟨t, (congrFun (SpatialFramedLink.join_curve_left hRF i) t).symm⟩)
    | right i =>
      exact .inl (mem_iUnion.2 ⟨i, t,
        (congrFun (SpatialFramedLink.join_curve_right hRF i) t).symm⟩)

/-- The parities about the surgery link are admissible. -/
theorem isAdmissibleBeside_of_values [T2Space M] (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    {s : OffClass o L.image} {v : Fin F.numComponents → ZMod 2}
    {e : Fin R.numComponents → ZMod 2}
    (hw : ∀ (γ : C(Circle, ↥(framesOver o L.imageᶜ))) (A : C(Circle, PosMatrix))
        (d : C(Circle, ↥F.toLink.complement)), (∀ z, (d z).1 ∉ R.toLink.image) →
        (∀ z, (γ z).1 = PositiveFrames.combine (A z) (g.exteriorFrame (d z))) →
        ∀ γ₀ : ℝ → E3, (∀ t, (d (Circle.exp (2 * π * t))).1 = γ₀ t) → ContDiff ℝ 1 γ₀ →
          Periodic γ₀ 1 → ∀ (lk : Fin F.numComponents → ℤ) (lk' : Fin R.numComponents → ℤ),
          (∀ j, (lk j : ℝ) = gaussLinkingIntegral γ₀ (F.curve j)) →
          (∀ j, (lk' j : ℝ) = gaussLinkingIntegral γ₀ (R.curve j)) →
          s (closedCurveClass γ) = matrixParity (closedCurveClass A) +
            (∑ j, (lk j : ZMod 2) * v j + ∑ j, (lk' j : ZMod 2) * e j)) :
    IsAdmissibleBeside hRF v e := fun i => by
  have hcont : Continuous fun z : ℂ => σ i (0, z) :=
    (g.continuous_solid i).comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed L.image := by
    rw [L.image_eq_iUnion]
    exact isClosed_iUnion_of_finite L.isClosed_range_curve
  have h0 : σ i (0, 0) ∉ L.image := fun hm => by
    obtain ⟨j, t, ht⟩ := FramedLink.mem_image.1 hm
    rw [hR] at ht
    have hF' : R.curve (ι j) t ∉ F.toLink.image := fun hm => by
      obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
      exact hRF (ι j) l t u hu.symm
    exact g.core_notMem i 0
      ⟨_, (F.toLink.complementMap ⟨_, hF'⟩).2, ht⟩
  obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1 (hclosed.isOpen_compl.preimage hcont) 0 h0
  set r : ℝ := min (ρ / 2) (1 / 2) with hrdef
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hrρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set ε : ℝ := min ρ 1 with hεdef
  have hball : ∀ z : Circle, (r : ℂ) * z ∈ ball (0 : ℂ) ε := fun z => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Circle.norm_coe, mul_one]
    exact lt_min hrρ hr1
  have hball1 : ∀ w : ↥(ball (0 : ℂ) ε), w.1 ∈ ball (0 : ℂ) 1 := fun w =>
    ball_subset_ball (min_le_right _ _) w.2
  let m : C(Circle, ↥(Link.IsSurgeryGluing.solidTorus σ i)) :=
    ⟨fun z => ⟨σ i (0, (r : ℂ) * z), mem_image_of_mem _ ⟨trivial, hball1 ⟨_, hball z⟩⟩⟩,
      ((g.continuous_solid i).comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨η, e, -, hefoot, he⟩ := g.exists_solidFrame i
  obtain ⟨c₀, A, hc₀, hA, hcm, hcomb⟩ :=
    g.exists_longitude hτ i e he hr hr1 m fun z => rfl
  have hS : ∀ w : ↥(ball (0 : ℂ) ε), σ i (0, w.1) ∈ Link.IsSurgeryGluing.solidTorus σ i :=
    fun w => mem_image_of_mem _ ⟨trivial, hball1 w⟩
  have hD : ∀ w : ↥(ball (0 : ℂ) ε), e ⟨σ i (0, w.1), hS w⟩ ∈ framesOver o L.imageᶜ := fun w => by
    show PositiveFrames.foot o 3 _ ∈ L.imageᶜ
    rw [hefoot]
    exact hρball (ball_subset_ball (min_le_left _ _) w.2)
  let D : C(↥(ball (0 : ℂ) ε), ↥(framesOver o L.imageᶜ)) :=
    ⟨fun w => ⟨_, hD w⟩, (e.continuous.comp
      (((g.continuous_solid i).comp (by fun_prop)).subtype_mk hS)).subtype_mk hD⟩
  let circ : C(Circle, ↥(ball (0 : ℂ) ε)) := ⟨fun z => ⟨_, hball z⟩, by fun_prop⟩
  have hcR : ∀ z, (c₀ z).1 ∉ R.toLink.image := fun z hm => by
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    refine hρball (ball_subset_ball (min_le_left _ _) (hball z)) ?_
    show σ i (0, (r : ℂ) * z) ∈ L.image
    rw [← show g.spatial (c₀ z) = σ i (0, (r : ℂ) * z) from hcm z]
    show ψ (toSphereThree (c₀ z).1) ∈ L.image
    rw [← hu]
    exact mem_image_of_reading hR k u
  have : ContractibleSpace ↥(ball (0 : ℂ) ε) :=
    (convex_ball _ _).contractibleSpace ⟨_, hball 1⟩
  have hτR : ∀ (j : Fin R.numComponents) (x : ↥(Icc (0 : ℝ) r)) (t u : ℝ),
      τ i (t, ((x : ℝ) : ℂ)) ≠ R.curve j u := fun j x t u he' => by
    rcases x.2.1.eq_or_lt with h | h
    · rw [← h, Complex.ofReal_zero, hτ.1.core] at he'
      exact hRF j i u t he'.symm
    · refine hρball (show ((x : ℝ) : ℂ) * (unitPoint t : ℂ) ∈ ball (0 : ℂ) ρ from ?_) ?_
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.le,
          norm_unitPoint, mul_one]
        exact lt_of_le_of_lt x.2.2 hrρ
      · show σ i (0, ((x : ℝ) : ℂ) * (unitPoint t : ℂ)) ∈ L.image
        rw [g.gluing i 0 t _ h, show (unitPoint 0 : ℂ) = 1 by simp [unitPoint], mul_one, he']
        exact mem_image_of_reading hR j u
  have hsm : ContDiff ℝ ∞ (uncurry fun x t : ℝ => τ i (t, (x : ℂ))) :=
    (hτ.1.smooth i).comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hlkF : ∀ l, (F.linkingMatrix i l : ℝ) =
      gaussLinkingIntegral (fun t => τ i (t, (r : ℂ))) (F.curve l) := fun l => by
    have hd : AreDisjointLoops (fun t => τ i (t, (r : ℂ))) (F.curve l) :=
      { contDiff_left := (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
        contDiff_right := (F.smooth l).of_le (by simp)
        periodic_left := fun t => hτ.1.periodic i t _
        periodic_right := F.periodic l
        apply_ne := fun a b h => hr.ne' (Complex.ofReal_eq_zero.1
          (hτ.1.eq_imp i l _ _ (h.trans (hτ.1.core l b).symm)).2.1) }
    rw [← SpatialFramedLink.linkingNumber_longitude_of_pos hτ i l hr hd.symm, linkingNumber_comm hd,
      linkingNumber_cast]
  have hlkR : ∀ j, (loopLinking hRF j i : ℝ) =
      gaussLinkingIntegral (fun t => τ i (t, (r : ℂ))) (R.curve j) := fun j => by
    have : PreconnectedSpace ↥(Icc (0 : ℝ) r) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have hdis : ∀ x : ↥(Icc (0 : ℝ) r),
        AreDisjointLoops (fun t => τ i (t, ((x : ℝ) : ℂ))) (R.curve j) := fun x =>
      { contDiff_left := (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
        contDiff_right := (R.smooth j).of_le (by simp)
        periodic_left := fun t => hτ.1.periodic i t _
        periodic_right := R.periodic j
        apply_ne := hτR j x }
    have key := gaussLinkingIntegral_eq_of_homotopy
      (Γ := fun (x : ↥(Icc (0 : ℝ) r)) t => τ i (t, ((x : ℝ) : ℂ))) (Δ := fun _ => R.curve j)
      (hsm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      ((contDiff_deriv_snd hsm).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      ((R.smooth j).continuous.comp continuous_snd)
      (((R.smooth j).continuous_deriv (by simp)).comp continuous_snd) hdis
      ⟨r, hr.le, le_rfl⟩ ⟨0, le_rfl, hr.le⟩
    rw [key, loopLinking_cast hRF j i, show (fun t => τ i (t, (((0 : ℝ)) : ℂ))) = F.curve i from
      funext fun t => by simpa using hτ.1.core i t]
    exact (gaussLinkingIntegral_comm (γ := R.curve j) (δ := F.curve i)
      { contDiff_left := (R.smooth j).of_le (by simp)
        contDiff_right := (F.smooth i).of_le (by simp)
        periodic_left := R.periodic j
        periodic_right := F.periodic i
        apply_ne := fun a b h => hRF j i a b h }).symm
  have hz := hw (D.comp circ) A c₀ hcR (fun z => DFunLike.congr_fun hcomb z) _
    (fun t => hc₀ t) ((hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
    (fun t => hτ.1.periodic i t _) (F.linkingMatrix i) (fun j => loopLinking hRF j i) hlkF hlkR
  rw [← singularHomologyMap_closedCurveClass, closedCurveClass_eq_zero, map_zero, map_zero,
    hA] at hz
  linear_combination -hz

/-- A class twisted on a link has on a gluing with the link read off the surgery link the parity
one about the components of the link and admissible parities about the surgery link. -/
theorem exists_parities_of_isTwistedClass [T2Space M]
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    {s : OffClass o L.image} (hs : HasTurnValue (1 : ZMod 2) s) (htw : IsTwistedClass s) :
    ∃ v : Fin F.numComponents → ZMod 2,
      HasParitiesBeside F R ψ s v (fun _ => 1) ∧ IsAdmissibleBeside hRF v (fun _ => 1) := by
  obtain ⟨w, hw⟩ := exists_jointValues g hRF hR hs
  have h1 := eq_one_of_isTwistedClass g hRF hR htw fun γ A d hd hγ => (hw γ A d hd hγ).1
  refine ⟨fun j => w (surgeryIndex hRF j), fun K i hKF hKR γ hγ lk lk' hlk hlk' => ?_,
    isAdmissibleBeside_of_values (s := s) hτ g hRF hR fun γ A d hd hγ => ?_⟩
  · obtain ⟨d₀, hd₀⟩ := K.exists_circleMap_complement i hKF
    have hdR : ∀ z, (d₀ z).1 ∉ R.toLink.image := fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
      rw [hd₀]
      exact hKR t
    obtain ⟨A, hA, hA1⟩ := matrixParity_frameCurve g K i d₀ hd₀ _ hγ
    rw [(hw γ A d₀ hdR fun z => DFunLike.congr_fun hA z).2 (K.curve i) hd₀
      ((K.smooth i).of_le (by simp)) (K.periodic i) lk lk' hlk hlk', hA1, ← add_assoc]
    simp [h1]
  · simpa only [h1] using (hw γ A d hd hγ).2

end Canon.SpinModular

end
