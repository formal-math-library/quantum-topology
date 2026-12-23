/-
The radical of the standard handlebody under the change to the rounded one.
-/
import Canon.Bridge.Proofs.Export.TQFT.OuterLinks
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Profile

/-!
# The rounded handlebody has the radical of the standard one

The change of height that carries the standard handlebody onto the rounded one agrees on each
compact part with a motion of all of space along the vertical lines.  So a skein that pairs to
zero with every link outside the standard handlebody does so with every link outside the
rounded one.

## Main results

* `Export.unionMap_unsqueeze_eq_zero`
-/

open scoped Manifold ContDiff Topology
open Set Function Canon Canon.BHMVPlanar Canon.HandlebodyProfile

noncomputable section

namespace Export

variable {g : ℕ}

/-- The coefficient of the height in the vertical motion. -/
private def coeff (h : EuclideanSpace ℝ (Fin 3) → ℝ) (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 - Real.smoothTransition s + 2 * Real.smoothTransition s * h q

/-- The vertical motion of space by a height function. -/
private def vertical (h : EuclideanSpace ℝ (Fin 3) → ℝ) (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, q 1, coeff h s q * q 2 - Real.smoothTransition s * h q]

/-- A smooth positive function of two coordinates moves space by a family of diffeomorphisms. -/
private theorem vertical_spec {h : EuclideanSpace ℝ (Fin 3) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hpos : ∀ q, 0 < h q) (hz : ∀ q q', q 0 = q' 0 → q 1 = q' 1 → h q = h q') :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => vertical h p.1 p.2) ∧
    (∀ s, Injective (vertical h s)) ∧
    (∀ s p, Injective (mfderiv (𝓡 3) (𝓡 3) (vertical h s) p)) ∧ vertical h 0 = id ∧
    ∀ q, ∃ p, vertical h 1 p = q := by
  have ha : ∀ s q, 0 < coeff h s q := fun s q => by
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    simp only [coeff]
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith [hpos q]
    · rw [h1]; linarith [hpos q]
  let inv : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s q =>
    !₂[q 0, q 1, (q 2 + Real.smoothTransition s * h q) / coeff h s q]
  have hinv : ∀ s, LeftInverse (inv s) (vertical h s) := fun s q => by
    have e : h (vertical h s q) = h q := hz _ _ (by simp [vertical]) (by simp [vertical])
    ext i
    fin_cases i <;> simp [inv, vertical, coeff] at e ⊢
    rw [e]
    have := (ha s q).ne'
    simp only [coeff] at this
    rw [sub_add_cancel, mul_div_cancel_left₀ _ this]
  have hinv' : ∀ s, RightInverse (inv s) (vertical h s) := fun s q => by
    have e : h (inv s q) = h q := hz _ _ (by simp [inv]) (by simp [inv])
    ext i
    fin_cases i <;> simp [inv, vertical, coeff] at e ⊢
    rw [e]
    have := (ha s q).ne'
    simp only [coeff] at this
    rw [mul_div_cancel₀ _ this]
    ring
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hσ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hh' : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => h p.2 := hh.comp contDiff_snd
  have hco : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => coeff h p.1 p.2 :=
    (contDiff_const.sub hσ).add ((contDiff_const.mul hσ).mul hh')
  have hT : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => vertical h p.1 p.2 := by
    refine contDiff_piLp _ |>.2 fun i => ?_
    fin_cases i
    · simpa [vertical] using hcoord 0
    · simpa [vertical] using hcoord 1
    · simpa [vertical] using (hco.mul (hcoord 2)).sub (hσ.mul hh')
  have hI : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => inv p.1 p.2 := by
    refine contDiff_piLp _ |>.2 fun i => ?_
    fin_cases i
    · simpa [inv] using hcoord 0
    · simpa [inv] using hcoord 1
    · simp only [inv]
      exact ((hcoord 2).add (hσ.mul hh')).div hco fun p => (ha _ _).ne'
  have hTm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => vertical h p.1 p.2) := by
    have := hT.contMDiff
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
    exact this
  refine ⟨hTm, fun s => (hinv s).injective, fun s p => ?_, funext fun q => ?_,
    fun q => ⟨inv 1 q, hinv' 1 q⟩⟩
  · have hs : ContDiff ℝ ∞ (vertical h s) := hT.comp (contDiff_const.prodMk contDiff_id)
    have hi : ContDiff ℝ ∞ (inv s) := hI.comp (contDiff_const.prodMk contDiff_id)
    refine Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3) (inv s) (vertical h s p)) ?_
    have e := mfderiv_comp p ((hi.contMDiff).mdifferentiableAt (by simp))
      ((hs.contMDiff).mdifferentiableAt (by simp))
    rw [(hinv s).comp_eq_id, mfderiv_id] at e
    intro a b hab
    exact (DFunLike.congr_fun e a).trans (hab.trans (DFunLike.congr_fun e b).symm)
  · ext i
    fin_cases i <;> simp [vertical, coeff]

/-- A skein of the standard handlebody pairs with a link outside the rounded handlebody as with
any link outside the standard one that is linked in the same way with a large compact part. -/
private theorem exists_isCompact_forall_eq {R : Type*} [CommRing R] {A : Rˣ}
    {f : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving (standardHandlebodyOrientation [g]) (standardOrientation 3) f)
    (y : SkeinModule (standardHandlebodyOrientation [g]) R A) :
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)), IsCompact C ∧ C ⊆ standardHandlebodyUnion [g] ∧
      ∀ (K K' : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hK : Disjoint K.image (range f)) (hK' : Disjoint K'.image (range
          (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)))),
        (∀ L : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]), (inSpace L).image ⊆ C →
          ((L.map hf hfi hfo.injective_mfderiv).union K
            (L.disjoint_image_map hf hfi hfo.injective_mfderiv hK)).IsIsotopic
          ((L.map (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
            Subtype.val_injective
            (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv).union K'
            (L.disjoint_image_map contMDiff_subtype_val Subtype.val_injective
              (isOrientationPreserving_standardHandlebodyOrientation [g]).injective_mfderiv hK'))) →
        SkeinModule.unionMap R A hf hfi hfo K hK y =
          SkeinModule.unionMap R A (contMDiff_subtype_val (I := 𝓡 3)
            (U := standardHandlebodyUnion [g])) Subtype.val_injective
            (isOrientationPreserving_standardHandlebodyOrientation [g]) K' hK' y := by
  induction y using SkeinModule.induction_on with
  | h0 => exact ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ _ _ => by simp only [map_zero]⟩
  | hadd a b ha hb =>
    obtain ⟨C, hC, hCU, hCa⟩ := ha
    obtain ⟨C', hC', hC'U, hCb⟩ := hb
    refine ⟨C ∪ C', hC.union hC', union_subset hCU hC'U, fun K K' hK hK' h => ?_⟩
    rw [map_add, map_add,
      hCa K K' hK hK' fun L hL => h L (hL.trans subset_union_left),
      hCb K K' hK hK' fun L hL => h L (hL.trans subset_union_right)]
  | hmk r L =>
    refine ⟨(inSpace L).image, Canon.FramedLink.isCompact_image _, image_inSpace_subset L,
      fun K K' hK hK' h => ?_⟩
    simp only [map_smul, SkeinModule.unionMap_mk]
    exact congrArg (r • ·) (SkeinModule.mk_eq_mk_of_isIsotopic (h L subset_rfl))

/-- **The rounded radical.**  A skein of the standard handlebody that pairs to zero with every
link outside it pairs to zero, carried into the rounded handlebody, with every link outside
that. -/
theorem unionMap_unsqueeze_eq_zero {R : Type*} [CommRing R] {A : Rˣ}
    {f : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving (standardHandlebodyOrientation [g]) (standardOrientation 3) f)
    (hfu : ∀ q, f q = unsqueeze g q.1)
    {x : SkeinModule (standardHandlebodyOrientation [g]) R A}
    (hx : x ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]))
    (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hK : Disjoint K.image (range f)) :
    SkeinModule.unionMap R A hf hfi hfo K hK x = 0 := by
  obtain ⟨C, hC, hCU, hxC⟩ := exists_isCompact_forall_eq hf hfi hfo x
  obtain ⟨e, D, he, heinj, heimm, he0, -, heC, hD, heD⟩ := exists_handlebodyPush [g] hC hCU
  have hes : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (e s) := fun s =>
    he.comp (contMDiff_const.prodMk contMDiff_id)
  set C₁ : Set (EuclideanSpace ℝ (Fin 3)) := C ∪ Subtype.val '' D with hC₁def
  have hC₁ : IsCompact C₁ := hC.union (hD.image continuous_subtype_val)
  have hC₁U : C₁ ⊆ standardHandlebodyUnion [g] :=
    union_subset hCU (image_subset_iff.2 fun d _ => d.2)
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ q ∈ C₁, δ < profile g q :=
    (show IsCompact C₁ from hC₁).exists_forall_le' (contDiff_profile g).continuous.continuousOn
      (fun q hq => (mem_handlebody.1 (hC₁U hq)).1) |>.imp' (fun x => x / 2) fun x ⟨hx, hx'⟩ =>
        ⟨half_pos hx, fun q hq => (half_lt_self hx).trans_le (hx' q hq)⟩
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => √(δ / 2 +
    (profile g q - δ / 2) * Real.smoothTransition ((profile g q - δ / 2) / (δ / 2)))
  have hin : ∀ q, 0 < δ / 2 +
      (profile g q - δ / 2) * Real.smoothTransition ((profile g q - δ / 2) / (δ / 2)) := fun q => by
    rcases le_or_gt (profile g q) (δ / 2) with hq | hq
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith))]
      linarith
    · nlinarith [Real.smoothTransition.nonneg ((profile g q - δ / 2) / (δ / 2))]
  have hh : ContDiff ℝ ∞ h := ContDiff.sqrt (contDiff_const.add (((contDiff_profile g).sub
    contDiff_const).mul (Real.smoothTransition.contDiff.comp
      (((contDiff_profile g).sub contDiff_const).div_const _)))) fun q => (hin q).ne'
  have hz : ∀ q q' : EuclideanSpace ℝ (Fin 3), q 0 = q' 0 → q 1 = q' 1 → h q = h q' :=
    fun q q' h0 h1 => by simp only [h, profile_congr (g := g) h0 h1]
  obtain ⟨hT, hTinj, hTimm, hT0, hTsurj⟩ :=
    vertical_spec hh (fun q => Real.sqrt_pos.2 (hin q)) hz
  set T := vertical h
  have hTs : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (T s) := fun s =>
    hT.comp (contMDiff_const.prodMk contMDiff_id)
  have hagree : ∀ q : standardHandlebodyUnion [g], δ < profile g q → f q = T 1 q :=
      fun q hp => by
    have hh1 : h q = √(profile g q) := by
      simp only [h]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
      ring_nf
    rw [hfu]
    ext i
    fin_cases i <;> simp [T, vertical, coeff, unsqueeze, hh1]
    ring
  -- the inverse of the end of the motion, as a map of space
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (T 1) := fun p =>
    Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ (hTs 1).contMDiffOn (mem_univ p)
      (by
        let Lp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          mfderiv (𝓡 3) (𝓡 3) (T 1) p
        exact ⟨hTimm 1 p,
          (LinearMap.injective_iff_surjective (f := Lp.toLinearMap)).1 (hTimm 1 p)⟩)
  let Φ := hloc.diffeomorphOfBijective ⟨hTinj 1, hTsurj⟩
  have hΦ : ∀ p, Φ p = T 1 p := fun _ => rfl
  have hΦimm : ∀ p, Injective (mfderiv (𝓡 3) (𝓡 3) Φ.symm p) := fun p =>
    ((Φ.symm.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv (by simp)).injective
  let K₁ := K.map Φ.symm.contMDiff Φ.symm.injective hΦimm
  have hK₁ : ∀ p ∈ K₁.image, p ∉ C₁ := fun p hp hpC => by
    rw [Canon.FramedLink.image_map] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine disjoint_left.1 hK hk ⟨⟨_, hC₁U hpC⟩, ?_⟩
    rw [hagree _ (hδC _ hpC), ← hΦ]
    exact Φ.apply_symm_apply k
  let K₂ := K₁.map (hes 1) (heinj 1) (heimm 1)
  have hK₂ : Disjoint K₂.image (range
      (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3))) := by
    simp only [K₂]
    rw [Canon.FramedLink.image_map, Subtype.range_coe_subtype, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpU
    exact hK₁ p hp (Or.inr (heD p hpU))
  rw [hxC K K₂ hK hK₂ fun L hL => ?_]
  · exact mem_pairingRadical.1 hx K₂ hK₂
  have hLC : ∀ v ∈ L.image, (v : EuclideanSpace ℝ (Fin 3)) ∈ C := fun v hv => hL (by
    simp only [inSpace, Canon.FramedLink.image_map]
    exact mem_image_of_mem _ hv)
  have hLK : Disjoint (inSpace L).image K₁.image := disjoint_left.2 fun p hp hp' =>
    hK₁ p hp' (Or.inl (hL hp))
  have hid : ∀ p, Injective (mfderiv (𝓡 3) (𝓡 3)
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) p) := fun p => by
    rw [mfderiv_id]; exact injective_id
  have hTd : Disjoint ((inSpace L).map (hTs 1) (hTinj 1) (hTimm 1)).image
      (K₁.map (hTs 1) (hTinj 1) (hTimm 1)).image := by
    rw [Canon.FramedLink.image_map, Canon.FramedLink.image_map (L := K₁)]
    exact disjoint_image_of_injective (hTinj 1) hLK
  have hed : Disjoint ((inSpace L).map (hes 1) (heinj 1) (heimm 1)).image K₂.image := by
    simp only [K₂]
    rw [Canon.FramedLink.image_map, Canon.FramedLink.image_map (L := K₁)]
    exact disjoint_image_of_injective (heinj 1) hLK
  -- both ends of the vertical motion
  have vert := (inSpace L).isIsotopic_union_families K₁ (g := T) (g' := T) hT hT hTinj hTinj
    hTimm hTimm (fun s => disjoint_image_of_injective (hTinj s) hLK)
    (f₀ := id) (f₁ := T 1) (f₀' := id) (f₁' := T 1) hT0 rfl hT0 rfl
    (hf₀ := contMDiff_id) (hi₀ := injective_id) (hd₀ := hid)
    (hf₁ := hTs 1) (hi₁ := hTinj 1) (hd₁ := hTimm 1)
    (hf₀' := contMDiff_id) (hi₀' := injective_id) (hd₀' := hid)
    (hf₁' := hTs 1) (hi₁' := hTinj 1) (hd₁' := hTimm 1)
    (by simpa only [Canon.FramedLink.map_id_eq] using hLK) hTd
  -- both ends of the push
  have moved := (inSpace L).isIsotopic_union_families K₁ (g := e) (g' := e) he he heinj heinj
    heimm heimm (fun s => disjoint_image_of_injective (heinj s) hLK)
    (f₀ := id) (f₁ := e 1) (f₀' := id) (f₁' := e 1) he0 rfl he0 rfl
    (hf₀ := contMDiff_id) (hi₀ := injective_id) (hd₀ := hid)
    (hf₁ := hes 1) (hi₁ := heinj 1) (hd₁ := heimm 1)
    (hf₀' := contMDiff_id) (hi₀' := injective_id) (hd₀' := hid)
    (hf₁' := hes 1) (hi₁' := heinj 1) (hd₁' := heimm 1)
    (by simpa only [Canon.FramedLink.map_id_eq] using hLK) hed
  -- the first part slides back inside
  have hin' : Disjoint (inSpace L).image K₂.image := by
    rw [Subtype.range_coe_subtype] at hK₂
    exact (hK₂.mono_right (image_inSpace_subset L)).symm
  have back := (inSpace L).isIsotopic_union_families K₂ (g := e) (g' := fun _ => id) he
    contMDiff_snd heinj (fun _ => injective_id) heimm (fun _ => hid) (fun s => by
      rw [image_id, disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hmem
      rw [Subtype.range_coe_subtype] at hK₂
      exact disjoint_left.1 hK₂ hmem (heC s p (hL hp)))
    (f₀ := id) (f₁ := e 1) (f₀' := id) (f₁' := id) he0 rfl rfl rfl
    (hf₀ := contMDiff_id) (hi₀ := injective_id) (hd₀ := hid)
    (hf₁ := hes 1) (hi₁ := heinj 1) (hd₁ := heimm 1)
    (hf₀' := contMDiff_id) (hi₀' := injective_id) (hd₀' := hid)
    (hf₁' := contMDiff_id) (hi₁' := injective_id) (hd₁' := hid)
    (by simpa only [Canon.FramedLink.map_id_eq] using hin')
    (by simpa only [Canon.FramedLink.map_id_eq] using hed)
  simp only [Canon.FramedLink.map_id_eq] at vert moved back
  have hid' : ((L.map hf hfi hfo.injective_mfderiv).union K
      (L.disjoint_image_map hf hfi hfo.injective_mfderiv hK)).IsIsotopic
      (((inSpace L).map (hTs 1) (hTinj 1) (hTimm 1)).union
        (K₁.map (hTs 1) (hTinj 1) (hTimm 1)) hTd) := by
    refine Canon.FramedLink.isIsotopic_of_support_eq ?_
    simp only [inSpace, K₁, Canon.FramedLink.support_union, Canon.FramedLink.support_map,
      image_image]
    congr 1
    · refine image_congr fun v hv => ?_
      have hev : f =ᶠ[𝓝 v.proj] (T 1 ∘ Subtype.val) := by
        filter_upwards [((isOpen_lt continuous_const (contDiff_profile g).continuous).preimage
          continuous_subtype_val).mem_nhds
            (hδC _ (Or.inl (hLC _ (mem_image_of_mem _ hv))))] with q hq
        exact hagree q hq
      rw [← tangentMap_comp_at _ ((hTs 1).mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))]
      simp only [tangentMap, hev.mfderiv_eq]
      rw [hev.eq_of_nhds]
    · refine Eq.trans (image_id _).symm (image_congr fun v _ => ?_)
      rw [← tangentMap_comp_at _ ((hTs 1).mdifferentiableAt (by simp))
        (Φ.symm.contMDiff.mdifferentiableAt (by simp))]
      rw [show T 1 ∘ Φ.symm = id from funext Φ.apply_symm_apply, tangentMap_id]
  exact hid'.trans _ _ _ ((Relation.EqvGen.symm _ _ vert).trans _ _ _
    (moved.trans _ _ _ (.symm _ _ back)))

end Export

end
