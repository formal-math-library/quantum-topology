import Canon.Lemmas.CobordismLow.FrameHomotopy
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.Submanifold

/-!
# Framed diffeomorphisms up to isotopy

Pushed forward framings are framings and depend functorially on the diffeomorphism, and isotopies
of framings are pushed forward with them. Hence isomorphism up to isotopy of framed surfaces,
relative to the outside of a compact part of the plane of heights and times, is an equivalence
relation; it is invariant under translations and local on the surfaces.

## Main results

* `CobordismLow.FramedSurface.FramingsIsotopic.pushFrame_symm`,
  `CobordismLow.FramedSurface.FramingsIsotopic.pushFrame_trans`: inverses and composites of
  diffeomorphisms up to isotopy, without fixed points.
* `CobordismLow.FramedSurface.IsFramedDiffeo.symm`, `.trans`, `.translate`, `.glue`,
  `.exists_glue`.
* `CobordismLow.FramedTwoBordism.equivalence_isEquivalent`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable {R S T : FramedSurface} {K L : Set (ℝ × ℝ)} {f g f' g' : SurfaceSpace → SurfaceSpace}
  {A B : SurfaceSpace → Fin 2 → SurfaceSpace}
  {H : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace} {p : SurfaceSpace}

section Accessors

/-- A framed diffeomorphism maps the first surface to the second. -/
theorem IsFramedDiffeo.mapsTo (h : IsFramedDiffeo K S T f g) : MapsTo f S.carrier T.carrier :=
  h.1.1

/-- The inverse of a framed diffeomorphism maps the second surface to the first. -/
theorem IsFramedDiffeo.mapsTo_inv (h : IsFramedDiffeo K S T f g) :
    MapsTo g T.carrier S.carrier := h.1.2.1

/-- The two maps of a framed diffeomorphism are inverse to each other on the surfaces. -/
theorem IsFramedDiffeo.invOn (h : IsFramedDiffeo K S T f g) : InvOn g f S.carrier T.carrier :=
  h.1.2.2

/-- A framed diffeomorphism is smooth on the surface. -/
theorem IsFramedDiffeo.contDiffOn (h : IsFramedDiffeo K S T f g) :
    ContDiffOn ℝ ∞ f S.carrier := h.2.1.1

/-- The inverse of a framed diffeomorphism is smooth on the surface. -/
theorem IsFramedDiffeo.contDiffOn_inv (h : IsFramedDiffeo K S T f g) :
    ContDiffOn ℝ ∞ g T.carrier := h.2.1.2

/-- A framed diffeomorphism fixes the points outside its support. -/
theorem IsFramedDiffeo.eq_of_notMem (h : IsFramedDiffeo K S T f g) (hp : p ∈ S.carrier)
    (hK : heightTime p ∉ K) : f p = p := h.2.2.1.1 p hp hK

/-- The inverse of a framed diffeomorphism fixes the points outside its support. -/
theorem IsFramedDiffeo.eq_of_notMem_inv (h : IsFramedDiffeo K S T f g) (hp : p ∈ T.carrier)
    (hK : heightTime p ∉ K) : g p = p := h.2.2.1.2 p hp hK

/-- The pushed forward framing is isotopic to the framing of the target. -/
theorem IsFramedDiffeo.exists_isotopy (h : IsFramedDiffeo K S T f g) :
    ∃ H, T.IsFramingIsotopy K H ∧
      (∀ p ∈ T.carrier, H 0 p = S.pushFrame f g p) ∧ ∀ p ∈ T.carrier, H 1 p = T.frame p :=
  h.2.2.2

/-- The pushed forward framing is isotopic to the framing of the target. -/
theorem IsFramedDiffeo.framingsIsotopic (h : IsFramedDiffeo K S T f g) :
    T.FramingsIsotopic K (S.pushFrame f g) T.frame := h.exists_isotopy

end Accessors

/-- A framing of a surface consists of tangent vectors. -/
theorem frame_mem_span (S : FramedSurface) (hp : p ∈ S.carrier) (i : Fin 2) :
    S.frame p i ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p) :=
  (S.isTangentFrame p hp).2.2 i

/-- A smooth map of surfaces is differentiable at each point within the surface. -/
theorem differentiableWithinAt_of_contDiffOn (hf : ContDiffOn ℝ ∞ f S.carrier)
    (hp : p ∈ S.carrier) : DifferentiableWithinAt ℝ f S.carrier p :=
  (hf p hp).differentiableWithinAt (by simp)

/-- The image of a field of frames of `S` under the differential of `f`, whose inverse is `g`. -/
def pushField (S : FramedSurface) (f g : SurfaceSpace → SurfaceSpace)
    (A : SurfaceSpace → Fin 2 → SurfaceSpace) (p : SurfaceSpace) : Fin 2 → SurfaceSpace :=
  fun i ↦ fderivWithin ℝ f S.carrier (g p) (A (g p) i)

/-- The pushed framing is the pushed field of the frames. -/
theorem pushFrame_eq_pushField (S : FramedSurface) (f g : SurfaceSpace → SurfaceSpace) :
    S.pushFrame f g = S.pushField f g S.frame :=
  rfl

section Push

/-! ### Pushing isotopies forward -/

variable (hmf : MapsTo f S.carrier T.carrier) (hmg : MapsTo g T.carrier S.carrier)
  (hinv : InvOn g f S.carrier T.carrier) (hf : ContDiffOn ℝ ∞ f S.carrier)
  (hg : ContDiffOn ℝ ∞ g T.carrier)

include hmf hmg hinv hf hg in
/-- The differential of a diffeomorphism takes tangent frames to tangent frames. -/
theorem isTangentFrame_pushField (hp : p ∈ T.carrier)
    (hA : IsTangentFrame S.carrier (g p) (A (g p))) :
    IsTangentFrame T.carrier p (S.pushField f g A p) := by
  have h := hA.map_of_leftInvOn (differentiableWithinAt_of_contDiffOn hf (hmg hp))
    (differentiableWithinAt_of_contDiffOn hg (hmf (hmg hp))) hmf hinv.1
  rwa [hinv.2 hp] at h

include hmg hf hg in
/-- The image of a smooth framing is smooth. -/
theorem contDiffOn_pushField (hA : ContDiffOn ℝ ∞ A S.carrier)
    (hA' : ∀ p ∈ S.carrier, IsTangentFrame S.carrier p (A p)) :
    ContDiffOn ℝ ∞ (S.pushField f g A) T.carrier :=
  contDiffOn_pi.2 fun i ↦ (S.isSubmanifold.contDiffOn_fderivWithin_apply hf).comp
    (hg.prodMk ((contDiffOn_pi.1 hA i).comp hg hmg))
    fun _ hp ↦ (hA' _ (hmg hp)).mem_tangentPairs i

include hmg hf hg in
/-- The image of an isotopy of framings is continuous. -/
theorem continuousOn_pushField (hH : S.IsFramingIsotopy L H) :
    ContinuousOn (fun x : ℝ × SurfaceSpace ↦ S.pushField f g (H x.1) x.2) (univ ×ˢ T.carrier) := by
  have hgc : ContinuousOn (fun x : ℝ × SurfaceSpace ↦ g x.2) (univ ×ˢ T.carrier) :=
    hg.continuousOn.comp continuousOn_snd fun _ hx ↦ hx.2
  refine continuousOn_pi.2 fun i ↦
      (S.isSubmanifold.contDiffOn_fderivWithin_apply hf).continuousOn.comp
    (f := fun x : ℝ × SurfaceSpace ↦ (g x.2, H x.1 (g x.2) i)) (hgc.prodMk ?_)
    fun x hx ↦ (hH.2.2.1 x.1 _ (hmg hx.2)).mem_tangentPairs i
  exact (continuous_apply i).comp_continuousOn (hH.1.comp (continuousOn_fst.prodMk hgc)
    fun x hx ↦ ⟨trivial, hmg hx.2⟩)

include hmf hmg hinv hf hg in
/-- Isotopic framings have isotopic images, provided that outside `L` the diffeomorphism stays
outside `L` and carries the framing to the framing. -/
theorem FramingsIsotopic.pushField (h : S.FramingsIsotopic L A B)
    (hout : ∀ p ∈ T.carrier, heightTime p ∉ L →
      heightTime (g p) ∉ L ∧ S.pushFrame f g p = T.frame p) :
    T.FramingsIsotopic L (S.pushField f g A) (S.pushField f g B) := by
  obtain ⟨H, hH, h0, h1⟩ := h
  refine ⟨fun τ ↦ S.pushField f g (H τ), ⟨continuousOn_pushField hmg hf hg hH,
    fun τ ↦ contDiffOn_pushField hmg hf hg (hH.2.1 τ) (hH.2.2.1 τ),
    fun τ p hp ↦ isTangentFrame_pushField hmf hmg hinv hf hg hp (hH.2.2.1 τ _ (hmg hp)),
    fun τ p hp hpL ↦ ?_⟩, fun p hp ↦ funext fun i ↦ ?_, fun p hp ↦ funext fun i ↦ ?_⟩
  · rw [← (hout p hp hpL).2]
    funext i
    show fderivWithin ℝ f S.carrier (g p) (H τ (g p) i) = _
    rw [hH.2.2.2 τ _ (hmg hp) (hout p hp hpL).1]
    rfl
  · exact congrArg (fun v ↦ fderivWithin ℝ f S.carrier (g p) (v i)) (h0 (hmg hp))
  · exact congrArg (fun v ↦ fderivWithin ℝ f S.carrier (g p) (v i)) (h1 (hmg hp))

include hmf hinv hf hg in
/-- The differentials of inverse diffeomorphisms are inverse on tangent vectors. -/
theorem fderivWithin_inv_apply (hp : p ∈ S.carrier) {v : SurfaceSpace}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p)) :
    fderivWithin ℝ g T.carrier (f p) (fderivWithin ℝ f S.carrier p v) = v :=
  (fderivWithin_comp_apply (differentiableWithinAt_of_contDiffOn hg (hmf hp))
    (differentiableWithinAt_of_contDiffOn hf hp) hmf hv).symm.trans
      (fderivWithin_apply_of_eventuallyEq_id (eventually_nhdsWithin_of_forall hinv.1)
        (hinv.1 hp) hv)

include hmf hmg hinv hf hg in
/-- If the image of the framing of `S` is isotopic to that of `T`, the image of the framing of
`T` under the inverse is isotopic to that of `S`. -/
theorem FramingsIsotopic.pushFrame_symm
    (h : T.FramingsIsotopic K (S.pushFrame f g) T.frame)
    (hout : ∀ p ∈ S.carrier, heightTime p ∉ K → heightTime (f p) ∉ K) :
    S.FramingsIsotopic K (T.pushFrame g f) S.frame := by
  have key : ∀ p ∈ S.carrier, T.pushField g f (S.pushFrame f g) p = S.frame p := fun p hp ↦ by
    funext i
    show fderivWithin ℝ g T.carrier (f p) (S.pushFrame f g (f p) i) = _
    rw [pushFrame, hinv.1 hp]
    exact fderivWithin_inv_apply hmf hinv hf hg hp ((S.isTangentFrame p hp).2.2 i)
  refine (h.symm.pushField hmg hmf hinv.symm hg hf fun p hp hpK ↦ ⟨hout p hp hpK, ?_⟩).congr
    (fun _ _ ↦ rfl) key
  obtain ⟨H, hH, h0, -⟩ := h
  rw [← key p hp]
  funext i
  show _ = fderivWithin ℝ g T.carrier (f p) (S.pushFrame f g (f p) i)
  rw [← h0 (hmf hp), hH.2.2.2 0 _ (hmf hp) (hout p hp hpK)]
  rfl

end Push

/-- Pushing forward along the identity does not change the framing. -/
theorem pushFrame_id (S : FramedSurface) (hp : p ∈ S.carrier) :
    S.pushFrame id id p = S.frame p :=
  funext fun i ↦ fderivWithin_apply_of_eventuallyEq_id EventuallyEq.rfl rfl
    ((S.isTangentFrame p hp).2.2 i)

/-- Pushing forward along a composite of diffeomorphisms is pushing forward twice. -/
theorem pushFrame_comp (hf : MapsTo f R.carrier S.carrier) (hinv : LeftInvOn f g S.carrier)
    (hg : MapsTo g S.carrier R.carrier) (hg' : MapsTo g' T.carrier S.carrier)
    (hcf : ContDiffOn ℝ ∞ f R.carrier) (hcf' : ContDiffOn ℝ ∞ f' S.carrier)
    (hp : p ∈ T.carrier) :
    R.pushFrame (f' ∘ f) (g ∘ g') p = S.pushField f' g' (R.pushFrame f g) p := by
  funext i
  have hq := hg' hp
  have h := fderivWithin_comp_apply (g := f')
    (differentiableWithinAt_of_contDiffOn hcf' (hf (hg hq)))
    (differentiableWithinAt_of_contDiffOn hcf (hg hq)) hf ((R.isTangentFrame _ (hg hq)).2.2 i)
  rw [hinv hq] at h
  exact h

/-- Images isotopic to the framings compose: composites of diffeomorphisms up to isotopy. -/
theorem FramingsIsotopic.pushFrame_trans (hmf : MapsTo f R.carrier S.carrier)
    (hmg : MapsTo g S.carrier R.carrier) (hinv : LeftInvOn f g S.carrier)
    (hf : ContDiffOn ℝ ∞ f R.carrier)
    (hmf' : MapsTo f' S.carrier T.carrier) (hmg' : MapsTo g' T.carrier S.carrier)
    (hinv' : InvOn g' f' S.carrier T.carrier) (hf' : ContDiffOn ℝ ∞ f' S.carrier)
    (hg' : ContDiffOn ℝ ∞ g' T.carrier) (h : S.FramingsIsotopic K (R.pushFrame f g) S.frame)
    (h' : T.FramingsIsotopic K (S.pushFrame f' g') T.frame)
    (hout : ∀ p ∈ T.carrier, heightTime p ∉ K → heightTime (g' p) ∉ K) :
    T.FramingsIsotopic K (R.pushFrame (f' ∘ f) (g ∘ g')) T.frame := by
  refine ((h.pushField hmf' hmg' hinv' hf' hg' fun p hp hpK ↦ ⟨hout p hp hpK, ?_⟩).congr
    (fun p hp ↦ (pushFrame_comp hmf hinv hmg hmg' hf hf' hp).symm)
    fun _ _ ↦ rfl).trans h'
  obtain ⟨H, hH, h0, -⟩ := h'
  rw [← h0 hp, hH.2.2.2 0 p hp hpK]

section Equivalence

/-! ### Equivalence -/

/-- The support of a framed diffeomorphism may be enlarged. -/
theorem IsFramedDiffeo.mono (h : IsFramedDiffeo K S T f g) (hKL : K ⊆ L) :
    IsFramedDiffeo L S T f g :=
  ⟨h.1, h.2.1, ⟨fun _ hp hL ↦ h.eq_of_notMem hp fun hK ↦ hL (hKL hK),
    fun _ hp hL ↦ h.eq_of_notMem_inv hp fun hK ↦ hL (hKL hK)⟩, h.framingsIsotopic.mono hKL⟩

/-- The identity is a framed diffeomorphism. -/
theorem IsFramedDiffeo.refl (S : FramedSurface) (K : Set (ℝ × ℝ)) :
    IsFramedDiffeo K S S id id :=
  ⟨⟨mapsTo_id _, mapsTo_id _, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    ⟨contDiffOn_id, contDiffOn_id⟩, ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
    (framingsIsotopic_frame S K).congr (fun _ hp ↦ (S.pushFrame_id hp).symm) fun _ _ ↦ rfl⟩

/-- The inverse of a framed diffeomorphism is one. -/
theorem IsFramedDiffeo.symm (h : IsFramedDiffeo K S T f g) : IsFramedDiffeo K T S g f :=
  ⟨⟨h.mapsTo_inv, h.mapsTo, h.invOn.symm⟩, ⟨h.contDiffOn_inv, h.contDiffOn⟩,
    ⟨fun _ ↦ h.eq_of_notMem_inv, fun _ ↦ h.eq_of_notMem⟩,
    h.framingsIsotopic.pushFrame_symm h.mapsTo h.mapsTo_inv h.invOn h.contDiffOn h.contDiffOn_inv
      fun p hp hpK ↦ by rwa [h.eq_of_notMem hp hpK]⟩

/-- Composites of framed diffeomorphisms are framed diffeomorphisms. -/
theorem IsFramedDiffeo.trans (h : IsFramedDiffeo K R S f g) (h' : IsFramedDiffeo L S T f' g') :
    IsFramedDiffeo (K ∪ L) R T (f' ∘ f) (g ∘ g') := by
  replace h := h.mono (L := K ∪ L) subset_union_left
  replace h' := h'.mono (L := K ∪ L) subset_union_right
  refine ⟨⟨h'.mapsTo.comp h.mapsTo, h.mapsTo_inv.comp h'.mapsTo_inv,
      h.invOn.comp h'.invOn h.mapsTo h'.mapsTo_inv⟩,
    ⟨h'.contDiffOn.comp h.contDiffOn h.mapsTo,
      h.contDiffOn_inv.comp h'.contDiffOn_inv h'.mapsTo_inv⟩,
    ⟨fun p hp hpK ↦ ?_, fun p hp hpK ↦ ?_⟩,
    h.framingsIsotopic.pushFrame_trans h.mapsTo h.mapsTo_inv h.invOn.2 h.contDiffOn h'.mapsTo
      h'.mapsTo_inv h'.invOn h'.contDiffOn h'.contDiffOn_inv h'.framingsIsotopic
      fun p hp hpK ↦ by rwa [h'.eq_of_notMem_inv hp hpK]⟩
  · have hpS := h.mapsTo hp
    rw [h.eq_of_notMem hp hpK] at hpS
    simp [h.eq_of_notMem hp hpK, h'.eq_of_notMem hpS hpK]
  · have hpS := h'.mapsTo_inv hp
    rw [h'.eq_of_notMem_inv hp hpK] at hpS
    simp [h'.eq_of_notMem_inv hp hpK, h.eq_of_notMem_inv hpS hpK]

/-- Framed surfaces related by a framed diffeomorphism have the same points outside its
support. -/
theorem IsFramedDiffeo.mem_iff_of_notMem (h : IsFramedDiffeo K S T f g)
    (hpK : heightTime p ∉ K) : p ∈ S.carrier ↔ p ∈ T.carrier :=
  ⟨fun hp ↦ h.eq_of_notMem hp hpK ▸ h.mapsTo hp,
    fun hp ↦ h.eq_of_notMem_inv hp hpK ▸ h.mapsTo_inv hp⟩

/-- A framed diffeomorphism maps the points over its support to points over its support. -/
theorem IsFramedDiffeo.heightTime_mem (h : IsFramedDiffeo K S T f g) (hp : p ∈ S.carrier)
    (hpK : heightTime p ∈ K) : heightTime (f p) ∈ K := by
  by_contra hK
  have h' := h.eq_of_notMem_inv (h.mapsTo hp) hK
  rw [h.invOn.1 hp] at h'
  exact hK (h' ▸ hpK)

/-- Framed surfaces related by a framed diffeomorphism agree outside its closed support. -/
theorem IsFramedDiffeo.agreeOn (h : IsFramedDiffeo K S T f g) (hK : IsClosed K) :
    AgreeOn (heightTime ⁻¹' Kᶜ) S T := by
  refine agreeOn_of_eqOn (fun p hpK ↦ h.mem_iff_of_notMem hpK) fun p hpK hp ↦ ?_
  obtain ⟨H, hH, h0, -⟩ := h.exists_isotopy
  have hpT := (h.mem_iff_of_notMem hpK).1 hp
  rw [← hH.2.2.2 0 p hpT hpK, h0 p hpT]
  funext i
  rw [pushFrame, h.eq_of_notMem_inv hpT hpK, fderivWithin_apply_of_eventuallyEq_id ?_
    (h.eq_of_notMem hp hpK) ((S.isTangentFrame p hp).2.2 i)]
  filter_upwards [nhdsWithin_le_nhds
    ((hK.preimage continuous_heightTime).isOpen_compl.mem_nhds hpK),
    self_mem_nhdsWithin] with q hq hqS using h.eq_of_notMem hqS hq

/-- A framed surface is equivalent to itself. -/
theorem IsEquivalent.refl (S : FramedSurface) : S.IsEquivalent S :=
  ⟨∅, isCompact_empty, id, id, .refl S ∅⟩

/-- Equivalence of framed surfaces is symmetric. -/
theorem IsEquivalent.symm (h : S.IsEquivalent T) : T.IsEquivalent S :=
  let ⟨K, hK, f, g, hfg⟩ := h
  ⟨K, hK, g, f, hfg.symm⟩

/-- Equivalence of framed surfaces is transitive. -/
theorem IsEquivalent.trans (h : R.IsEquivalent S) (h' : S.IsEquivalent T) :
    R.IsEquivalent T :=
  let ⟨K, hK, _, _, hfg⟩ := h
  let ⟨L, hL, _, _, hfg'⟩ := h'
  ⟨K ∪ L, hK.union hL, _, _, hfg.trans hfg'⟩

/-- A diffeomorphism fixing the points outside `K` which carries the framing exactly to that of
the target is a framed diffeomorphism. -/
theorem IsFramedDiffeo.of_pushFrame_eq (hmf : MapsTo f S.carrier T.carrier)
    (hmg : MapsTo g T.carrier S.carrier) (hinv : InvOn g f S.carrier T.carrier)
    (hf : ContDiffOn ℝ ∞ f S.carrier) (hg : ContDiffOn ℝ ∞ g T.carrier)
    (hfK : ∀ p ∈ S.carrier, heightTime p ∉ K → f p = p)
    (hgK : ∀ p ∈ T.carrier, heightTime p ∉ K → g p = p)
    (heq : ∀ p ∈ T.carrier, S.pushFrame f g p = T.frame p) : IsFramedDiffeo K S T f g :=
  ⟨⟨hmf, hmg, hinv⟩, ⟨hf, hg⟩, ⟨hfK, hgK⟩,
    (framingsIsotopic_frame T K).congr (fun p hp ↦ (heq p hp).symm) fun _ _ ↦ rfl⟩

end Equivalence

section Translation

/-- Conjugation of a framed diffeomorphism by a translation in height and time. -/
theorem IsFramedDiffeo.translate (h : IsFramedDiffeo K S T f g) (a b : ℝ) :
    IsFramedDiffeo {x | (x.1 - a, x.2 - b) ∈ K} (S.translate a b) (T.translate a b)
      (fun p ↦ f (p - (a, (b, 0))) + (a, (b, 0)))
      (fun p ↦ g (p - (a, (b, 0))) + (a, (b, 0))) := by
  set e : SurfaceSpace := (a, (b, 0)) with he
  have hsub : ∀ U : FramedSurface, ContDiffOn ℝ ∞ (fun p ↦ p - e) (U.translate a b).carrier :=
    fun _ ↦ (contDiff_id.sub contDiff_const).contDiffOn
  obtain ⟨H, hH, h0, h1⟩ := h.exists_isotopy
  refine ⟨⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩,
    ⟨(h.contDiffOn.comp (hsub S) fun _ hp ↦ hp).add contDiffOn_const,
      (h.contDiffOn_inv.comp (hsub T) fun _ hp ↦ hp).add contDiffOn_const⟩,
    ⟨fun p hp hpK ↦ ?_, fun p hp hpK ↦ ?_⟩, fun τ p ↦ H τ (p - e),
    ⟨?_, fun τ ↦ (hH.2.1 τ).comp (hsub T) fun _ hp ↦ hp, fun τ p hp ↦ ?_,
      fun τ p hp hpK ↦ hH.2.2.2 τ _ hp hpK⟩, fun p hp ↦ ?_, fun p hp ↦ h1 _ hp⟩
  · show f (p - e) + e - e ∈ T.carrier
    simpa using h.mapsTo hp
  · show g (p - e) + e - e ∈ S.carrier
    simpa using h.mapsTo_inv hp
  · simp [h.invOn.1 (show p - e ∈ S.carrier from hp)]
  · simp [h.invOn.2 (show p - e ∈ T.carrier from hp)]
  · simp [h.eq_of_notMem (show p - e ∈ S.carrier from hp) hpK]
  · simp [h.eq_of_notMem_inv (show p - e ∈ T.carrier from hp) hpK]
  · exact hH.1.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)
      ).continuousOn fun _ hx ↦ ⟨trivial, hx.2⟩
  · have := (hH.2.2.1 τ _ hp).translate e
    rwa [sub_add_cancel] at this
  · funext i
    dsimp only
    rw [h0 (p - e) hp, pushFrame, pushFrame]
    set q := g (p - e) with hq
    have hqS : q ∈ S.carrier := h.mapsTo_inv hp
    have hd : HasFDerivWithinAt f (fderivWithin ℝ f S.carrier q) S.carrier q :=
      (differentiableWithinAt_of_contDiffOn h.contDiffOn hqS).hasFDerivWithinAt
    rw [show (S.translate a b).frame (q + e) = S.frame q by
      show S.frame (q + e - e) = _
      simp]
    have hd' : HasFDerivWithinAt (fun p ↦ f (p - e) + e) (fderivWithin ℝ f S.carrier q)
        (S.translate a b).carrier (q + e) := by
      have hsubd : HasFDerivWithinAt (fun x : SurfaceSpace ↦ x - e) (ContinuousLinearMap.id ℝ _)
          (S.translate a b).carrier (q + e) := (hasFDerivWithinAt_id _ _).sub_const e
      have hd₂ := (HasFDerivWithinAt.comp (g := f) (t := S.carrier) (q + e)
        (by rwa [add_sub_cancel_right]) hsubd fun _ hx ↦ hx).add_const e
      rwa [ContinuousLinearMap.comp_id] at hd₂
    refine (fderivWithin_apply_of_mem_span hd' ?_).symm
    exact ((S.isTangentFrame q (h.mapsTo_inv hp)).translate e).2.2 i

/-- Equivalence of framed surfaces is invariant under translation in height and time. -/
theorem IsEquivalent.translate (h : S.IsEquivalent T) (a b : ℝ) :
    (S.translate a b).IsEquivalent (T.translate a b) := by
  obtain ⟨K, hK, f, g, hfg⟩ := h
  refine ⟨_, ?_, _, _, hfg.translate a b⟩
  rw [show {x : ℝ × ℝ | (x.1 - a, x.2 - b) ∈ K} = (· + (a, b)) '' K by
    rw [image_add_right]
    ext x
    simp [sub_eq_add_neg, Prod.add_def]]
  exact hK.image (by fun_prop)

end Translation

section Glue

/-! ### Locality -/

/-- A map which is locally equal to smooth maps of agreeing surfaces is smooth, and its
differential is theirs on tangent vectors. -/
theorem fderivWithin_apply_congr {S' : FramedSurface} {U : Set SurfaceSpace}
    (hU : IsOpen U) (hp : p ∈ U) (hS : AgreeOn U S S') (hpS : p ∈ S.carrier)
    (hf' : ContDiffOn ℝ ∞ f' S'.carrier) (hff' : EqOn f f' (S.carrier ∩ U)) :
    ContDiffWithinAt ℝ ∞ f S.carrier p ∧
      ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ S.carrier p),
        fderivWithin ℝ f S.carrier p v = fderivWithin ℝ f' S'.carrier p v := by
  have hset : S.carrier =ᶠ[𝓝 p] S'.carrier :=
    eventuallyEq_set.2 (by filter_upwards [hU.mem_nhds hp] with q hq using (hS q hq).1)
  have heq : f =ᶠ[𝓝[S.carrier] p] f' := by
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hp), self_mem_nhdsWithin] with q hq hqS
      using hff' ⟨hqS, hq⟩
  have hfp : f p = f' p := hff' ⟨hpS, hp⟩
  have hd := (hf' p ((hS p hp).1.1 hpS)).congr_set hset.symm
  exact ⟨hd.congr_of_eventuallyEq heq hfp,
    fun v _ ↦ by rw [heq.fderivWithin_eq hfp, fderivWithin_congr_set hset]⟩

/-- Framed diffeomorphisms glue: over two open sets covering both surfaces, maps which agree
there with framed diffeomorphisms preserving these sets, together with their isotopies, form a
framed diffeomorphism. -/
theorem IsFramedDiffeo.glue {S₁ S₂ T₁ T₂ : FramedSurface} {U₁ U₂ : Set SurfaceSpace}
    {f₁ g₁ f₂ g₂ : SurfaceSpace → SurfaceSpace}
    {H₁ H₂ : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hS : S.carrier ⊆ U₁ ∪ U₂) (hT : T.carrier ⊆ U₁ ∪ U₂)
    (hS₁ : AgreeOn U₁ S S₁) (hS₂ : AgreeOn U₂ S S₂)
    (hT₁ : AgreeOn U₁ T T₁) (hT₂ : AgreeOn U₂ T T₂)
    (h₁ : IsFramedDiffeo K S₁ T₁ f₁ g₁) (h₂ : IsFramedDiffeo K S₂ T₂ f₂ g₂)
    (hH₁ : T₁.IsFramingIsotopy K H₁ ∧ (∀ p ∈ T₁.carrier, H₁ 0 p = S₁.pushFrame f₁ g₁ p) ∧
      ∀ p ∈ T₁.carrier, H₁ 1 p = T₁.frame p)
    (hH₂ : T₂.IsFramingIsotopy K H₂ ∧ (∀ p ∈ T₂.carrier, H₂ 0 p = S₂.pushFrame f₂ g₂ p) ∧
      ∀ p ∈ T₂.carrier, H₂ 1 p = T₂.frame p)
    (hf₁ : EqOn f f₁ (S.carrier ∩ U₁) ∧ MapsTo f (S.carrier ∩ U₁) U₁)
    (hf₂ : EqOn f f₂ (S.carrier ∩ U₂) ∧ MapsTo f (S.carrier ∩ U₂) U₂)
    (hg₁ : EqOn g g₁ (T.carrier ∩ U₁) ∧ MapsTo g (T.carrier ∩ U₁) U₁)
    (hg₂ : EqOn g g₂ (T.carrier ∩ U₂) ∧ MapsTo g (T.carrier ∩ U₂) U₂)
    (hH₁' : ∀ τ, EqOn (H τ) (H₁ τ) (T.carrier ∩ U₁))
    (hH₂' : ∀ τ, EqOn (H τ) (H₂ τ) (T.carrier ∩ U₂)) :
    IsFramedDiffeo K S T f g := by
  -- What is wanted at a point of one of the open sets comes from the piece living there.
  have key : ∀ {U : Set SurfaceSpace} {S' T' : FramedSurface}
      {f' g' : SurfaceSpace → SurfaceSpace} {H' : ℝ → SurfaceSpace → Fin 2 → SurfaceSpace},
      IsOpen U → AgreeOn U S S' → AgreeOn U T T' → IsFramedDiffeo K S' T' f' g' →
      (T'.IsFramingIsotopy K H' ∧ (∀ p ∈ T'.carrier, H' 0 p = S'.pushFrame f' g' p) ∧
        ∀ p ∈ T'.carrier, H' 1 p = T'.frame p) →
      EqOn f f' (S.carrier ∩ U) ∧ MapsTo f (S.carrier ∩ U) U →
      EqOn g g' (T.carrier ∩ U) ∧ MapsTo g (T.carrier ∩ U) U →
      (∀ τ, EqOn (H τ) (H' τ) (T.carrier ∩ U)) →
      (∀ p ∈ S.carrier ∩ U, f p ∈ T.carrier ∧ g (f p) = p ∧
        ContDiffWithinAt ℝ ∞ f S.carrier p ∧ (heightTime p ∉ K → f p = p)) ∧
      ∀ p ∈ T.carrier ∩ U, g p ∈ S.carrier ∧ f (g p) = p ∧
        ContDiffWithinAt ℝ ∞ g T.carrier p ∧ (heightTime p ∉ K → g p = p) ∧
        (∀ τ, ContinuousWithinAt (fun x : ℝ × SurfaceSpace ↦ H x.1 x.2) (univ ×ˢ T.carrier)
          (τ, p)) ∧
        (∀ τ, ContDiffWithinAt ℝ ∞ (H τ) T.carrier p) ∧
        (∀ τ, IsTangentFrame T.carrier p (H τ p)) ∧
        (heightTime p ∉ K → ∀ τ, H τ p = T.frame p) ∧
        H 0 p = S.pushFrame f g p ∧ H 1 p = T.frame p := by
    intro U S' T' f' g' H' hU hS' hT' h ⟨hH, h0, h1⟩ hf hg hHH
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hp' := (hS' p hp.2).1.1 hp.1
      have hfU : f' p ∈ U := hf.1 hp ▸ hf.2 hp
      have hfT : f' p ∈ T.carrier := (hT' _ hfU).1.2 (h.mapsTo hp')
      rw [hf.1 hp, hg.1 ⟨hfT, hfU⟩]
      exact ⟨hfT, h.invOn.1 hp',
        (fderivWithin_apply_congr hU hp.2 hS' hp.1 h.contDiffOn hf.1).1, h.eq_of_notMem hp'⟩
    · have hp' := (hT' p hp.2).1.1 hp.1
      have hgU : g' p ∈ U := hg.1 hp ▸ hg.2 hp
      have hgS : g' p ∈ S.carrier := (hS' _ hgU).1.2 (h.mapsTo_inv hp')
      have hset : ∀ᶠ q in 𝓝 p, q ∈ T.carrier ↔ q ∈ T'.carrier := by
        filter_upwards [hU.mem_nhds hp.2] with q hq using (hT' q hq).1
      have heq : ∀ τ, H τ =ᶠ[𝓝[T.carrier] p] H' τ := fun τ ↦ by
        filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hp.2), self_mem_nhdsWithin]
          with q hq hqT using hHH τ ⟨hqT, hq⟩
      refine ⟨hg.1 hp ▸ hgS, ?_, (fderivWithin_apply_congr hU hp.2 hT' hp.1 h.contDiffOn_inv
        hg.1).1, fun hK ↦ hg.1 hp ▸ h.eq_of_notMem_inv hp' hK, fun τ ↦ ?_, fun τ ↦ ?_,
        fun τ ↦ ?_, fun hK τ ↦ ?_, ?_, ?_⟩
      · rw [hg.1 hp, hf.1 ⟨hgS, hgU⟩, h.invOn.2 hp']
      · refine ((hH.1 _ ⟨trivial, hp'⟩).congr_set
          (eventuallyEq_set.2 ?_)).congr_of_eventuallyEq_of_mem ?_ ⟨trivial, hp.1⟩
        · filter_upwards [continuous_snd.continuousAt.eventually hset] with x hx
            using and_congr Iff.rfl hx.symm
        · filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
            (hU.mem_nhds hp.2) : Prod.snd ⁻¹' U ∈ 𝓝 (τ, p)), self_mem_nhdsWithin]
            with x hx hxT using hHH x.1 ⟨hxT.2, hx⟩
      · exact ((hH.2.1 τ p hp').congr_set (eventuallyEq_set.2 (hset.mono fun _ h ↦ h.symm))
          ).congr_of_eventuallyEq (heq τ) (hHH τ hp)
      · rw [hHH τ hp, isTangentFrame_congr hset]
        exact hH.2.2.1 τ p hp'
      · rw [hHH τ hp, hH.2.2.2 τ p hp' hK, (hT' p hp.2).2]
      · rw [hHH 0 hp, h0 p hp']
        funext i
        rw [pushFrame, pushFrame, hg.1 hp, (hS' _ hgU).2,
          (fderivWithin_apply_congr hU hgU hS' hgS h.contDiffOn hf.1).2]
        exact (hS' _ hgU).2 ▸ S.frame_mem_span hgS i
      · rw [hHH 1 hp, h1 p hp', (hT' p hp.2).2]
  obtain ⟨hF₁, hG₁⟩ := key hU₁ hS₁ hT₁ h₁ hH₁ hf₁ hg₁ hH₁'
  obtain ⟨hF₂, hG₂⟩ := key hU₂ hS₂ hT₂ h₂ hH₂ hf₂ hg₂ hH₂'
  have hF := fun p hp ↦ (hS hp).elim (fun h ↦ hF₁ p ⟨hp, h⟩) fun h ↦ hF₂ p ⟨hp, h⟩
  have hG := fun p hp ↦ (hT hp).elim (fun h ↦ hG₁ p ⟨hp, h⟩) fun h ↦ hG₂ p ⟨hp, h⟩
  exact ⟨⟨fun p hp ↦ (hF p hp).1, fun p hp ↦ (hG p hp).1, fun p hp ↦ (hF p hp).2.1,
      fun p hp ↦ (hG p hp).2.1⟩, ⟨fun p hp ↦ (hF p hp).2.2.1, fun p hp ↦ (hG p hp).2.2.1⟩,
    ⟨fun p hp ↦ (hF p hp).2.2.2, fun p hp ↦ (hG p hp).2.2.2.1⟩, H,
    ⟨fun x hx ↦ (hG x.2 hx.2).2.2.2.2.1 x.1, fun τ p hp ↦ (hG p hp).2.2.2.2.2.1 τ,
      fun τ p hp ↦ (hG p hp).2.2.2.2.2.2.1 τ,
      fun τ p hp hK ↦ (hG p hp).2.2.2.2.2.2.2.1 hK τ⟩,
    fun p hp ↦ (hG p hp).2.2.2.2.2.2.2.2.1, fun p hp ↦ (hG p hp).2.2.2.2.2.2.2.2.2⟩

/-- Framed diffeomorphisms with supports in two parts of the plane combine: if `W₁`, `W₂` are
open and cover the plane, each support misses the other part, and `S` is `S₁` over `W₁` and `S₂`
over `W₂`, likewise `T`, then the two combine to a framed diffeomorphism from `S` to `T`. -/
theorem IsFramedDiffeo.exists_glue {S₁ S₂ T₁ T₂ : FramedSurface}
    {K₁ K₂ W₁ W₂ : Set (ℝ × ℝ)} {f₁ g₁ f₂ g₂ : SurfaceSpace → SurfaceSpace}
    (h₁ : IsFramedDiffeo K₁ S₁ T₁ f₁ g₁) (h₂ : IsFramedDiffeo K₂ S₂ T₂ f₂ g₂)
    (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂) (hW : W₁ ∪ W₂ = univ)
    (hK₁ : Disjoint K₁ W₂) (hK₂ : Disjoint K₂ W₁)
    (hS₁ : AgreeOn (heightTime ⁻¹' W₁) S S₁) (hS₂ : AgreeOn (heightTime ⁻¹' W₂) S S₂)
    (hT₁ : AgreeOn (heightTime ⁻¹' W₁) T T₁) (hT₂ : AgreeOn (heightTime ⁻¹' W₂) T T₂) :
    ∃ f g, IsFramedDiffeo (K₁ ∪ K₂) S T f g := by
  classical
  obtain ⟨H₁, hH₁, h01⟩ := h₁.exists_isotopy
  obtain ⟨H₂, hH₂, h02⟩ := h₂.exists_isotopy
  have hcov : ∀ x, x ∈ W₁ ∨ x ∈ W₂ := fun x ↦ hW.ge (mem_univ x)
  have hsub₁ : K₁ ⊆ W₁ := fun x hx ↦ (hcov x).resolve_right fun h ↦ hK₁.le_bot ⟨hx, h⟩
  have hsub₂ : K₂ ⊆ W₂ := fun x hx ↦ (hcov x).resolve_left fun h ↦ hK₂.le_bot ⟨hx, h⟩
  have hn₁ : ∀ {q : SurfaceSpace}, q ∈ heightTime ⁻¹' W₁ → heightTime q ∉ K₂ :=
    fun hq h ↦ hK₂.le_bot ⟨h, hq⟩
  have hn₂ : ∀ {q : SurfaceSpace}, q ∈ heightTime ⁻¹' W₂ → heightTime q ∉ K₁ :=
    fun hq h ↦ hK₁.le_bot ⟨h, hq⟩
  -- The two diffeomorphisms, in either direction, combine in the same way.
  let comb : (SurfaceSpace → SurfaceSpace) → (SurfaceSpace → SurfaceSpace) →
      SurfaceSpace → SurfaceSpace := fun a c p ↦
    if heightTime p ∈ K₁ then a p else if heightTime p ∈ K₂ then c p else p
  have key : ∀ {P P₁ P₂ Q₁ Q₂ : FramedSurface} {a b c d : SurfaceSpace → SurfaceSpace},
      IsFramedDiffeo K₁ P₁ Q₁ a b → IsFramedDiffeo K₂ P₂ Q₂ c d →
      AgreeOn (heightTime ⁻¹' W₁) P P₁ → AgreeOn (heightTime ⁻¹' W₂) P P₂ →
      (EqOn (comb a c) a (P.carrier ∩ heightTime ⁻¹' W₁) ∧
        MapsTo (comb a c) (P.carrier ∩ heightTime ⁻¹' W₁) (heightTime ⁻¹' W₁)) ∧
      (EqOn (comb a c) c (P.carrier ∩ heightTime ⁻¹' W₂) ∧
        MapsTo (comb a c) (P.carrier ∩ heightTime ⁻¹' W₂) (heightTime ⁻¹' W₂)) := by
    intro P P₁ P₂ Q₁ Q₂ a b c d ha hc hP₁ hP₂
    refine ⟨⟨fun p ⟨hp, hpW⟩ ↦ ?_, fun p ⟨hp, hpW⟩ ↦ ?_⟩, fun p ⟨hp, hpW⟩ ↦ ?_,
      fun p ⟨hp, hpW⟩ ↦ ?_⟩
    all_goals dsimp only [comb]
    · rw [if_neg (hn₁ hpW)]
      split_ifs with h
      · rfl
      · exact (ha.eq_of_notMem ((hP₁ p hpW).1.1 hp) h).symm
    · rw [if_neg (hn₁ hpW)]
      split_ifs with h
      · exact hsub₁ (ha.heightTime_mem ((hP₁ p hpW).1.1 hp) h)
      · exact hpW
    · rw [if_neg (hn₂ hpW)]
      split_ifs with h
      · rfl
      · exact (hc.eq_of_notMem ((hP₂ p hpW).1.1 hp) h).symm
    · rw [if_neg (hn₂ hpW)]
      split_ifs with h
      · exact hsub₂ (hc.heightTime_mem ((hP₂ p hpW).1.1 hp) h)
      · exact hpW
  obtain ⟨hf₁, hf₂⟩ := key h₁ h₂ hS₁ hS₂
  obtain ⟨hg₁, hg₂⟩ := key h₁.symm h₂.symm hT₁ hT₂
  refine ⟨_, _, IsFramedDiffeo.glue
    (H := fun τ p ↦ if heightTime p ∈ K₁ then H₁ τ p else
      if heightTime p ∈ K₂ then H₂ τ p else T.frame p)
    (hW₁.preimage continuous_heightTime) (hW₂.preimage continuous_heightTime)
    (fun q _ ↦ hcov (heightTime q)) (fun q _ ↦ hcov (heightTime q)) hS₁ hS₂ hT₁ hT₂
    (h₁.mono subset_union_left) (h₂.mono subset_union_right)
    ⟨hH₁.mono subset_union_left, h01⟩ ⟨hH₂.mono subset_union_right, h02⟩
    hf₁ hf₂ hg₁ hg₂ (fun τ p ⟨hp, hpW⟩ ↦ ?_) fun τ p ⟨hp, hpW⟩ ↦ ?_⟩
  · dsimp only
    rw [if_neg (hn₁ hpW)]
    split_ifs with h
    · rfl
    · rw [hH₁.2.2.2 τ p ((hT₁ p hpW).1.1 hp) h, (hT₁ p hpW).2]
  · dsimp only
    rw [if_neg (hn₂ hpW)]
    split_ifs with h
    · rfl
    · rw [hH₂.2.2.2 τ p ((hT₂ p hpW).1.1 hp) h, (hT₂ p hpW).2]

end Glue

end FramedSurface

namespace FramedTwoBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- Equivalence of framed 2-bordisms is an equivalence relation. -/
theorem equivalence_isEquivalent :
    Equivalence (IsEquivalent : FramedTwoBordism M N → FramedTwoBordism M N → Prop) :=
  ⟨fun S ↦ .refl S.toSurface, FramedSurface.IsEquivalent.symm, FramedSurface.IsEquivalent.trans⟩

/-- Framed 2-bordisms with the same surface are equivalent. -/
theorem isEquivalent_of_toSurface_eq {S T : FramedTwoBordism M N}
    (h : S.toSurface = T.toSurface) : S.IsEquivalent T := by
  unfold IsEquivalent
  rw [h]
  exact .refl _

end FramedTwoBordism

end CobordismLow
