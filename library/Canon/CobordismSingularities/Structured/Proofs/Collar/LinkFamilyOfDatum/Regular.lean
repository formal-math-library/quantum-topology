import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Fibre
import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Vectors
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeRegular
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkFamily

/-!
# The walls inside the links of a datum are regular

The identifications of the walls inside the fibres of a singularity datum are continuous over all
labels and, along the links of the links, continuous families of smooth maps.  The spatial parts
of the vectors over a point of a link depend on the class of the frame of the link alone, so the
walls inside the links, read through representatives, are regular over classes of frames.

## Main definitions

* `CobordismSingularities.Collar.linkClassLabel`: the label of a class of frames.

## Main results

* `CobordismSingularities.Collar.continuousOn_of_comp`: continuity on a set of an open quotient.
* `CobordismSingularities.Collar.exists_classVec`: spatial parts of vectors over classes.
* `CobordismSingularities.Collar.regular_ofShape`: the walls inside the links are regular.
-/

open Bundle Set Filter HigherBord HigherCat Canon.Bordism
open CobordismSingularities.Structured.Excision
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Collar

/-- A map on a set of an open quotient is continuous when its composite is, on the preimage. -/
theorem continuousOn_of_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {q : A → B} (hq : IsOpenQuotientMap q) {s : Set B} {F : B → C}
    (h : ContinuousOn (F ∘ q) (q ⁻¹' s)) : ContinuousOn F s := by
  intro y hy
  obtain ⟨x, rfl⟩ := hq.surjective y
  rw [ContinuousWithinAt, nhdsWithin, ← hq.map_nhds_eq, ← Filter.push_pull, comap_principal]
  exact tendsto_map'_iff.2 (h x hy)

variable {n k : ℕ} (X : StructuredSingularityDatum n k)

/-- The classes of the frames of the links of codimension `I + 1`. -/
abbrev LinkClass (I : Fin k) : Type :=
  MulAction.orbitRel.Quotient (Matrix.orthogonalGroup (Fin (n - I.succ)) ℝ)
    ((ofShape X.toStructuredShape).Frame I.succ)

/-- The label of a class of frames of links. -/
def linkClassLabel (I : Fin k) : LinkClass X I → (X.bundle I.succ).Base :=
  Quotient.lift (fun f : (ofShape X.toStructuredShape).Frame I.succ ↦ OrthonormalFrameB.proj f)
    fun f f' h ↦ by
      obtain ⟨g, rfl⟩ := h
      rfl

/-- The label of a class of frames of links depends continuously on it. -/
theorem continuous_linkClassLabel (I : Fin k) : Continuous (linkClassLabel X I) :=
  continuous_quot_lift _ OrthonormalFrameB.continuous_proj

/-- The spatial parts of the vectors over the points of a stratum of the links are one continuous
function of the class of the frame of the link, the point and the frame. -/
theorem exists_classVec (I : Fin k) (j : Fin ((I : ℕ) + 1)) :
    ∃ v : (LinkClass X I × (ℕ → ℝ)) ×
        (ofShape X.toStructuredShape).Frame (j.castLE (Nat.succ_le_succ I.isLt.le)) →
          Fin n → Ambient n,
      ContinuousOn v {x | ∃ f r, Quotient.mk _ f = x.1.1 ∧
        (x.1.2, r) ∈ (ofShape X.toStructuredShape).link I f j ∧ r.frame = x.2} ∧
      ∀ f e r, (e, r) ∈ (ofShape X.toStructuredShape).link I f j →
        v ((Quotient.mk _ f, e), r.frame) = fun d ↦ ((r.vec d).1, 0) := by
  classical
  obtain ⟨G, hGc, hG⟩ := continuous_vec_ofShape X I j
  let v : (LinkClass X I × (ℕ → ℝ)) ×
      (ofShape X.toStructuredShape).Frame (j.castLE (Nat.succ_le_succ I.isLt.le)) →
        Fin n → Ambient n := fun x ↦
    if h : ∃ f r, Quotient.mk _ f = x.1.1 ∧
        (x.1.2, r) ∈ (ofShape X.toStructuredShape).link I f j ∧ r.frame = x.2 then
      fun d ↦ ((G ((h.choose, x.1.2), x.2) d).1, 0)
    else 0
  have hv : ∀ f e r, (e, r) ∈ (ofShape X.toStructuredShape).link I f j →
      v ((Quotient.mk _ f, e), r.frame) = fun d ↦ ((r.vec d).1, 0) := by
    intro f e r hr
    have h : ∃ f' r', (Quotient.mk _ f' : LinkClass X I) = Quotient.mk _ f ∧
        (e, r') ∈ (ofShape X.toStructuredShape).link I f' j ∧ r'.frame = r.frame :=
      ⟨f, r, rfl, hr, rfl⟩
    simp only [v, dif_pos h]
    obtain ⟨g, hg⟩ := Quotient.exact h.choose_spec.choose_spec.1
    rw [← hg]
    funext d
    have h' := congrArg (fun u : Fin n → Ambient n ↦ (((u d).1, 0) : Ambient n))
      (hG _ _ _ (mem_fibreLink_smul X.toStructuredShape f g hr)).symm
    exact h'
  refine ⟨v, ?_, hv⟩
  have : ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - I.succ)) ℝ)
      ((ofShape X.toStructuredShape).Frame I.succ) :=
    ⟨(ofShape X.toStructuredShape).continuous_smul _⟩
  refine continuousOn_of_comp ((MulAction.isOpenQuotientMap_quotientMk.prodMap
    IsOpenQuotientMap.id).prodMap IsOpenQuotientMap.id) (ContinuousOn.congr
      (f := fun x d ↦ (((G x d).1, 0) : Ambient n)) ?_ ?_)
  · refine continuousOn_pi.2 fun d ↦ (continuous_fst.comp_continuousOn
      ((continuous_apply d).comp_continuousOn (hGc.mono ?_))).prodMk continuousOn_const
    rintro ⟨⟨f, e⟩, P⟩ ⟨f', r, hf', hr, hfr⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hf'.symm
    exact ⟨_, mem_fibreLink_smul X.toStructuredShape f' g hr, hfr⟩
  · rintro ⟨⟨f, e⟩, P⟩ ⟨f', r, hf', hr, hfr⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hf'.symm
    obtain rfl := hfr
    have hgr := mem_fibreLink_smul X.toStructuredShape f' g hr
    show v ((Quotient.mk _ (g • f'), e), r.frame) = _
    refine (hv (g • f') e _ hgr).trans ?_
    funext d
    exact congrArg (fun u : Fin n → Ambient n ↦ (((u d).1, 0) : Ambient n)) (hG _ _ _ hgr)

/-- **The walls inside the links of a datum are regular.** -/
theorem regular_ofShape (I : Fin k) (i : Fin (I : ℕ)) (j : ℕ) :
    IsRegularWalls
      {w : (((LinkClass X I × (ℕ → ℝ)) ×
            ((ofShape X.toStructuredShape).cutLength I).Frame i.succ) ×
          ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ)) |
        ∃ f e, ∃ r : StratumRep ((ofShape X.toStructuredShape).cutLength I) i.succ,
          w.1.1.1 = (Quotient.mk _ f, e) ∧
            (e, r) ∈ (ofShape X.toStructuredShape).link I f i.succ ∧ r.frame = w.1.1.2 ∧
              (w.1.2, w.2) ∈ r.walls j} := by
  classical
  let S₀ := X.toStructuredShape
  let lab := linkClassLabel X I
  have hlab : Continuous lab := continuous_linkClassLabel X I
  set S : Set ((((LinkClass X I × (ℕ → ℝ)) ×
        ((ofShape X.toStructuredShape).cutLength I).Frame i.succ) ×
      ((ℕ → ℝ) × Ambient n)) × ((ℕ → ℝ) × (ℕ → ℝ))) := Set.ofPred fun w ↦
    ∃ f e, ∃ r : StratumRep ((ofShape X.toStructuredShape).cutLength I) i.succ,
      w.1.1.1 = (Quotient.mk _ f, e) ∧
        (e, r) ∈ (ofShape X.toStructuredShape).link I f i.succ ∧ r.frame = w.1.1.2 ∧
          (w.1.2, w.2) ∈ r.walls j with hS
  by_cases hj : j < (i : ℕ) + 1
  swap
  · have hempty : ∀ w, w ∉ S := fun w ⟨f, e, r, _, hr, _, hw⟩ ↦ by
      rw [hr.2.1] at hw
      obtain ⟨-, i', jj, hi', rfl, -⟩ := hw
      exact hj (jj.isLt.trans_le hi'.le)
    exact ⟨⟨fun _ ↦ 0, continuousOn_const, fun w hw ↦ absurd hw (hempty w)⟩,
      fun w hw ↦ absurd hw (hempty w)⟩
  obtain ⟨F, hF, hFc⟩ := (X.isLinkBundle I).2.1 i ⟨j, hj⟩
  obtain ⟨v, hcont, hv⟩ : ∃ v : (LinkClass X I × (ℕ → ℝ)) ×
      ((ofShape X.toStructuredShape).cutLength I).Frame i.succ → Fin n → Ambient n,
      ContinuousOn v {x | ∃ f, ∃ r : StratumRep ((ofShape X.toStructuredShape).cutLength I) i.succ,
        Quotient.mk _ f = x.1.1 ∧ (x.1.2, r) ∈ (ofShape X.toStructuredShape).link I f i.succ ∧
          r.frame = x.2} ∧
      ∀ f e, ∀ r : StratumRep ((ofShape X.toStructuredShape).cutLength I) i.succ,
        (e, r) ∈ (ofShape X.toStructuredShape).link I f i.succ →
          v ((Quotient.mk _ f, e), r.frame) = fun d ↦ ((r.vec d).1, 0) :=
    exists_classVec X I i.succ
  let B : ((LinkClass X I × (ℕ → ℝ)) ×
      ((ofShape X.toStructuredShape).cutLength I).Frame i.succ) × ((ℕ → ℝ) × Ambient n) →
        ℕ → ℝ := fun x ↦ (boxComb ((i : ℕ) + 1) (v x.1) x.2.2.2).1
  let src : ((LinkClass X I × (ℕ → ℝ)) ×
      ((ofShape X.toStructuredShape).cutLength I).Frame i.succ) × ((ℕ → ℝ) × Ambient n) →
        ((X.bundle I.succ).Base × PointVector) × PointVector :=
    fun x ↦ ((lab x.1.1.1, (x.1.1.2, B x)), (x.2.1, x.2.2.1))
  -- the walls are the identifications read through the spatial parts
  have hval : ∀ w ∈ S, (src w.1, (w.1.1.1.2 + w.2.1, B w.1 + w.2.2)) ∈
        X.linkWall I i ⟨j, hj⟩ := by
    rintro ⟨⟨⟨⟨c, e⟩, P⟩, ⟨e', U⟩⟩, ⟨pt, V⟩⟩ ⟨f, e₁, r, hce, hr, hfr, hw⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hce
    obtain rfl := hfr
    rw [hr.2.1, ← fibreWalls_congr S₀ f.proj e _ (vec := r.vec)
      (vec' := fun d ↦ (((r.vec d).1, 0) : Ambient n)) fun d ↦ rfl] at hw
    obtain ⟨-, i', jj, hi', hjj, hent⟩ := hw
    obtain rfl : i' = i := Fin.ext (Nat.succ.inj hi')
    obtain rfl : jj = ⟨j, hj⟩ := Fin.ext hjj
    simp only [src, B, hv f e r hr]
    exact hent
  have hFsrc : ∀ w ∈ S, src w.1 ∈ Prod.fst '' X.linkWall I i ⟨j, hj⟩ ∧
      F (src w.1) = (w.1.1.1.2 + w.2.1, B w.1 + w.2.2) := fun w hw ↦ by
    refine ⟨⟨_, hval w hw, rfl⟩, ?_⟩
    obtain ⟨q, -, hq⟩ := (Set.ext_iff.1 hF _).1 (hval w hw)
    obtain rfl : q = src w.1 := congrArg Prod.fst hq
    exact congrArg Prod.snd hq
  refine ⟨⟨fun x ↦ ((F (src x)).1 - x.1.1.2, (F (src x)).2 - B x), ?_, fun w hw ↦ ?_⟩,
    fun w₀ hw₀ ↦ ?_⟩
  · -- they are continuous
    have hv' : ContinuousOn (fun x : ((LinkClass X I × (ℕ → ℝ)) ×
        ((ofShape X.toStructuredShape).cutLength I).Frame i.succ) × ((ℕ → ℝ) × Ambient n) ↦
          v x.1) (Prod.fst '' S) :=
      hcont.comp continuousOn_fst (forall_mem_image.2 fun w ⟨f, e, r, hce, hr, hfr, _⟩ ↦
        ⟨f, r, (congrArg Prod.fst hce).symm, (congrArg Prod.snd hce).symm ▸ hr, hfr⟩)
    have hBc : ContinuousOn B (Prod.fst '' S) := by
      refine continuous_fst.comp_continuousOn (continuousOn_finsetSum _ fun d _ ↦
        ContinuousOn.fun_smul (((continuous_apply d).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn) ?_)
      simp only [boxFrame]
      split_ifs
      · exact (continuous_apply _).comp_continuousOn hv'
      · exact (continuous_apply _).comp_continuousOn hv'
      · exact continuousOn_const
    have hlow : Continuous fun x : ((LinkClass X I × (ℕ → ℝ)) ×
        ((ofShape X.toStructuredShape).cutLength I).Frame i.succ) × ((ℕ → ℝ) × Ambient n) ↦
          x.1.1.2 := continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hsrc : ContinuousOn src (Prod.fst '' S) :=
      ((hlab.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).continuousOn.prodMk
        (hlow.continuousOn.prodMk hBc)).prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousOn
    have hc : ContinuousOn (fun x ↦ F (src x)) (Prod.fst '' S) :=
      hFc.comp hsrc (forall_mem_image.2 fun w hw ↦ (hFsrc w hw).1)
    exact ((continuous_fst.comp_continuousOn hc).sub hlow.continuousOn).prodMk
      ((continuous_snd.comp_continuousOn hc).sub hBc)
  · simp only [(hFsrc w hw).2]
    exact Prod.ext (add_sub_cancel_left _ _).symm (add_sub_cancel_left _ _).symm
  -- along the links of the links they are smooth
  obtain ⟨U, hU, hw₀U, R, R', Ψ, hΨ, hrep⟩ := (X.isLinkBundle I).2.2.1 i ⟨j, hj⟩ _ (hval w₀ hw₀)
  let P : (Fin R' → ℝ) →L[ℝ] (Fin R' → ℝ) := ContinuousLinearMap.pi fun t : Fin R' ↦
    if (t : ℕ) ∈ stratumCoords I ((i : ℕ) + 1) then 0 else ContinuousLinearMap.proj t
  have hP : ∀ y : Fin R' → ℝ, extendZero R' (P y) =
      (stratumCoords I ((i : ℕ) + 1))ᶜ.indicator (extendZero R' y) := fun y ↦ funext fun t ↦ by
    by_cases ht : t < R'
    · by_cases hts : t ∈ stratumCoords I ((i : ℕ) + 1) <;> simp [extendZero, ht, P, hts]
    · simp [extendZero, ht, Set.indicator_apply]
  let φ : LinkClass X I × (ℕ → ℝ) → (X.bundle I.succ).Base × (ℕ → ℝ) :=
    fun a ↦ (lab a.1, a.2)
  have hφ : Continuous φ := (hlab.comp continuous_fst).prodMk continuous_snd
  have hΨ' : IsSmoothFamily (φ ⁻¹' U) fun a ↦ Ψ (φ a) :=
    ⟨fun a ha ↦ hΨ.1 _ ha, fun q ↦ (hΨ.2 q).comp
      ((hφ.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp ↦ ⟨hp.1, hp.2⟩⟩
  refine ⟨φ ⁻¹' U, hU.preimage hφ, hw₀U, R, R',
    fun a e ↦ (fun _ ↦ (0 : Fin R' → ℝ)) a + P (Ψ (φ a) e),
    hΨ'.const_add_comp continuousOn_const P, fun w hw hwU h0 ↦ ?_⟩
  have hB0 : B w.1 = 0 := by
    simp only [B, h0]
    exact congrArg Prod.fst (boxCombₗ ((i : ℕ) + 1) (v w.1.1)).map_zero
  have hmem := hval w hw
  obtain ⟨e, u, heu, hIeq⟩ := hrep _ hmem hwU hB0
  -- the offsets avoid the coordinates of the stratum
  obtain ⟨f, e₁, r, hce, hr, -, hwall⟩ := hw
  obtain ⟨hc₁, hc₂⟩ := Prod.ext_iff.1 hce
  obtain ⟨jj, -, -, hW⟩ :=
    ((mem_fibreLink_iff_isRepAt X.isDatumShape (X.isLink I f)).1 hr).mem_walls_iff.1
    (show ((w.1.2.1, w.1.2.2), (w.2.1, w.2.2)) ∈ r.walls j from hwall)
  obtain ⟨ι, hι, -, -, hproj, -⟩ := (linkFibreTuple X.isDatumShape (X.isLink I f)).2.2.2.1 i jj 0
  obtain ⟨s, hs, hse⟩ := (Set.ext_iff.1 hι _).1 hW
  obtain ⟨rfl, hιs⟩ := Prod.mk.inj hse
  obtain ⟨hind₁, hind₂, -, -⟩ := hproj _ hs
  rw [hιs, show highPart ((i.succ : Fin ((I : ℕ) + 1)) : ℕ) w.1.2.2.2 = 0 by rw [h0]; rfl,
    map_zero] at hind₁ hind₂
  dsimp only at hc₂ hind₁ hind₂
  rw [← hc₂] at hind₁
  refine ⟨e, u, congrArg Prod.fst heu, congrArg Prod.snd heu, ?_⟩
  have hfd : fderiv ℝ (fun x ↦ (0 : Fin R' → ℝ) + P (Ψ (φ w.1.1.1) x)) e =
      P.comp (fderiv ℝ (Ψ (φ w.1.1.1)) e) := by
    rw [fderiv_const_add]
    exact (P.hasFDerivAt.comp e ((hΨ.1 _ hwU).differentiable (by simp) e).hasFDerivAt).fderiv
  have h1 : extendZero R' (Ψ (φ w.1.1.1) e) = w.1.1.1.2 + w.2.1 :=
    (congrArg Prod.fst hIeq).symm
  have h2 : extendZero R' (fderiv ℝ (Ψ (φ w.1.1.1)) e u) = w.2.2 := by
    refine (congrArg Prod.snd hIeq).symm.trans ?_
    show B w.1 + w.2.2 = _
    rw [hB0, zero_add]
  refine Prod.ext ?_ ?_
  · show w.2.1 = extendZero R' (0 + P (Ψ (φ w.1.1.1) e))
    rw [zero_add, hP, h1, Set.indicator_compl, hind₁]
    exact (add_sub_cancel_left _ _).symm
  · show w.2.2 = extendZero R' (fderiv ℝ (fun x ↦ 0 + P (Ψ (φ w.1.1.1) x)) e u)
    rw [hfd, ContinuousLinearMap.comp_apply, hP, h2, Set.indicator_compl]
    rw [show (0 : Ambient n).1 + w.2.2 = w.2.2 from zero_add _] at hind₂
    rw [hind₂]
    exact (sub_zero _).symm

end CobordismSingularities.Collar
