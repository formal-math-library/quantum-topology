/-
Smooth disoriented surfaces of one type are homeomorphic.
-/
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Checks.DisorientedCobordism.CutAdjust
import Canon.Lemmas.Checks.DisorientedCobordism.CutDescend
import Canon.Lemmas.Checks.DisorientedCobordism.CutType
import Canon.Lemmas.Checks.DisorientedCobordism.TypeUnique
import Canon.Lemmas.Manifold.CutSurgeryModel
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.LocalDiffeomorphCancel
import Canon.Lemmas.OpenClosedTFT.Marked.Rename

/-!
# The classification of smooth disoriented surfaces by their types

Two smooth disoriented surfaces of one type, cut open along the seams, have corresponding components
and marks, so they are diffeomorphic; the diffeomorphism, adjusted along the ends, descends to the
surfaces.  It carries the orientations of the regions along.

## Main definitions and results

* `ClarkMorrisonWalker.SmoothCobordism.IsOriented`: a homeomorphism carries the orientations of the
  regions along.
* `ClarkMorrisonWalker.SmoothCobordism.HasType.homeomorphic`: surfaces of one type are homeomorphic.
* `ClarkMorrisonWalker.SmoothCobordism.Homeomorphic.exists_isOriented`: homeomorphic surfaces are so
  by a homeomorphism which carries the orientations of the regions along.
-/

open Set Filter Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

/-- A bijection of two disjoint unions which respects the first summands is made of two
bijections. -/
theorem Equiv.exists_eq_sumCongr {α β α' β' : Type*} (σ : α ⊕ β ≃ α' ⊕ β')
    (h : ∀ a, ∃ a', σ (inl a) = inl a') (h' : ∀ a', ∃ a, σ.symm (inl a') = inl a) :
    ∃ (f : α ≃ α') (g : β ≃ β'), σ = f.sumCongr g := by
  have h2 : ∀ b, ∃ b', σ (inr b) = inr b' := fun b => by
    rcases h3 : σ (inr b) with a' | b'
    · obtain ⟨a, ha⟩ := h' a'
      rw [← h3, σ.symm_apply_apply] at ha
      exact (inr_ne_inl ha).elim
    · exact ⟨b', rfl⟩
  have h2' : ∀ b', ∃ b, σ.symm (inr b') = inr b := fun b' => by
    rcases h3 : σ.symm (inr b') with a | b
    · obtain ⟨a', ha⟩ := h a
      rw [← h3, σ.apply_symm_apply] at ha
      exact (inr_ne_inl ha).elim
    · exact ⟨b, rfl⟩
  choose f hf using h
  choose f' hf' using h'
  choose g hg using h2
  choose g' hg' using h2'
  refine ⟨⟨f, f', fun a => ?_, fun a => ?_⟩, ⟨g, g', fun b => ?_, fun b => ?_⟩, Equiv.ext ?_⟩
  · exact inl_injective ((hf' _).symm.trans (σ.symm_apply_eq.2 (hf a).symm))
  · exact inl_injective ((hf _).symm.trans (σ.eq_symm_apply.1 (hf' a).symm))
  · exact inr_injective ((hg' _).symm.trans (σ.symm_apply_eq.2 (hg b).symm))
  · exact inr_injective ((hg _).symm.trans (σ.eq_symm_apply.1 (hg' b).symm))
  · rintro (a | b)
    · exact hf a
    · exact hg b

namespace ClarkMorrisonWalker.SmoothCobordism

open OpenClosedTFT

variable {S T : DisorientedSmoothing} {M M' : SmoothCobordism S T} {Y : DisorientedSurface S T}

/-- In the surface cut open, a side of a seam is in the region that the type prescribes. -/
theorem Cut.apply_regionEquiv_side (C : M.Cut) {s : ConnectedComponents M.seam ≃ Y.Seam}
    {r : M.Region ≃ Y.Region}
    (h : ∀ x : M.seam, ∃ φ, IsDefiningFunction M.disorientation φ x ∧ ∀ᶠ y in 𝓝 (x : M.carrier),
      ∀ h, r (M.region y h) = Y.regionOf (inr (inr (s (.mk x), decide (0 < φ y)))))
    {x : C.surface.carrier} (hx : C.glue x ∈ M.seam) {b : Bool}
    (hb : ∀ φ, IsDefiningFunction M.disorientation φ (C.glue x) →
      ∀ᶠ z in 𝓝 x, C.glue z ∉ M.seam → (0 < φ (C.glue z) ↔ b = true)) :
    r (C.regionEquiv (.mk x)) = Y.regionOf (inr (inr (s (.mk ⟨C.glue x, hx⟩), b))) := by
  obtain ⟨φ, hφ, h1⟩ := h ⟨C.glue x, hx⟩
  have h2 : ∃ᶠ z in 𝓝 x, C.glue z ∉ M.seam := mem_closure_iff_frequently.1
    ((quarterPlane.dense_interior (M := C.surface.carrier)).mono C.interior_subset x)
  obtain ⟨z, hz, h3, h4, h5⟩ :=
    (h2.and_eventually ((C.continuous_glue.continuousAt.eventually h1).and
    ((hb φ hφ).and (C.eventually_mk_eq x)))).exists
  rw [← h5, C.regionEquiv_mk z hz, h3 hz, (Bool.decide_congr (h4 hz)).trans Bool.decide_eq_true]

/-- In the surface cut open, a circle of an end is in the region that the type prescribes. -/
theorem Cut.apply_regionEquiv_circle (C : M.Cut) {r : M.Region ≃ Y.Region}
    (h : ∀ c z h, r (M.region (M.circle c z) h) =
      Y.regionOf (Sum.elim inl (fun c => inr (inl c)) c))
    (c : S.Circle ⊕ T.Circle) (z : OverHalfSpace 1 Circle) :
    r (C.regionEquiv (.mk (C.surface.circleEnd (inr c) z))) =
      Y.regionOf (Sum.elim inl (fun c => inr (inl c)) c) := by
  obtain ⟨u, rfl⟩ : ∃ u, OverHalfSpace.diffeomorph 1 Circle ∞ u = z :=
    (OverHalfSpace.diffeomorph 1 Circle ∞).surjective z
  have h1 := M.circle_notMem_seam c (if c.isRight then u⁻¹ else u)
  have h2 := h c _ h1
  simp only [← C.glue_circle] at h1 h2
  rw [C.regionEquiv_mk _ h1, h2]

/-- In the surface cut open, the seam arc at a mark is the seam that the type prescribes. -/
theorem Cut.apply_seamEquiv_arcAt (C : M.Cut) {s : ConnectedComponents M.seam ≃ Y.Seam}
    (h : ∀ m h, s (.mk ⟨M.mark m, h⟩) = Y.seamOf m) (m : EndMark S T) :
    s (C.seamEquiv (inl (C.arcAt m))) = Y.seamOf m := by
  rw [← h m (M.mark_mem_seam m), C.seamEquiv_inl _ true (time m.isEntry)
    (C.glue_intervalEnd_mem_seam _ _)]
  exact congrArg s (congrArg ConnectedComponents.mk (Subtype.ext (C.glue_corner (m, true))))

variable (M M') in
/-- The homeomorphism `f` **carries the orientations of the regions along**: every region has a
point near which `f` is smooth with smooth inverse, and the derivative of `f` carries the one
orientation to the other.  As regions are connected, one point of each is enough. -/
def IsOriented (f : M.carrier ≃ₜ M'.carrier) : Prop :=
  ∀ r : M.Region, ∃ x h h', M.region x h = r ∧ IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f x ∧
    CarriesOrientation (E := EuclideanSpace ℝ (Fin 2)) (E' := EuclideanSpace ℝ (Fin 2))
      (M.disorientation.orient x h) (M'.disorientation.orient (f x) h')
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)

/-- Surfaces of one type are homeomorphic, and this with the orientations of the regions. -/
theorem HasType.exists_isOriented (h : M.HasType Y) (h' : M'.HasType Y) :
    ∃ f, M.IsRelHomeomorph M' f ∧ M.IsOriented M' f := by
  obtain ⟨C⟩ := M.nonempty_cut
  obtain ⟨C'⟩ := M'.nonempty_cut
  obtain ⟨s, r, hm, hc, hs, hr⟩ := h
  obtain ⟨s', r', hm', hc', hs', hr'⟩ := h'
  -- the seams correspond
  let σ : C.Arc ⊕ C.Loop ≃ C'.Arc ⊕ C'.Loop :=
    C.seamEquiv.trans (s.trans (s'.symm.trans C'.seamEquiv.symm))
  have hσ : ∀ p q, σ p = q ↔ s (C.seamEquiv p) = s' (C'.seamEquiv q) := fun p q => by
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_eq]
  have harc : ∀ m, σ (inl (C.arcAt m)) = inl (C'.arcAt m) := fun m => by
    rw [hσ, C.apply_seamEquiv_arcAt hm, C'.apply_seamEquiv_arcAt hm']
  obtain ⟨eA, eL, hσe⟩ := σ.exists_eq_sumCongr
    (fun a => ⟨C'.arcAt (C.endMark a true), by rw [← harc, C.arcAt_endMark]⟩)
    (fun a => ⟨C.arcAt (C'.endMark a true), by rw [σ.symm_apply_eq, harc, C'.arcAt_endMark]⟩)
  have hA : ∀ a, s (C.seamEquiv (inl a)) = s' (C'.seamEquiv (inl (eA a))) := fun a => by
    rw [← hσ, hσe]
    rfl
  have hL : ∀ l, s (C.seamEquiv (inr l)) = s' (C'.seamEquiv (inr (eL l))) := fun l => by
    rw [← hσ, hσe]
    rfl
  have heA : ∀ m, eA (C.arcAt m) = C'.arcAt m := fun m => by
    have h1 := harc m
    rw [hσe] at h1
    exact inl_injective h1
  have hend : ∀ a e, C'.endMark (eA a) e = C.endMark a e := fun a e => by
    have h1 := C'.endMark_arcAt (C.endMark a e)
    rwa [← heA, C.arcAt_endMark, C.isEntry_endMark] at h1
  -- the regions correspond
  let E : ConnectedComponents C.surface.carrier ≃ ConnectedComponents C'.surface.carrier :=
    C.regionEquiv.trans (r.trans (r'.symm.trans C'.regionEquiv.symm))
  have hE : ∀ p q, E p = q ↔ r (C.regionEquiv p) = r' (C'.regionEquiv q) := fun p q => by
    simp only [E, Equiv.trans_apply, Equiv.symm_apply_eq]
  have hEi : ∀ a t, E (.mk (C.surface.intervalEnd a t)) =
      .mk (C'.surface.intervalEnd (eA a.1, a.2) t) := fun a t => by
    rw [hE, C.apply_regionEquiv_side hs (C.glue_intervalEnd_mem_seam a t) (C.side_arc a.1 a.2 t),
      C'.apply_regionEquiv_side hs' (C'.glue_intervalEnd_mem_seam _ t) (C'.side_arc _ a.2 t),
      ← C.seamEquiv_inl a.1 a.2 t, ← C'.seamEquiv_inl (eA a.1) a.2 t, hA]
  have hEc : ∀ c z, E (.mk (C.surface.circleEnd c z)) =
      .mk (C'.surface.circleEnd ((eL.prodCongr (.refl Bool)).sumCongr (.refl _) c) z) := by
    rintro (l | c) z <;> rw [hE]
    · refine (C.apply_regionEquiv_side hs (C.glue_circleEnd_mem_seam l z)
        (C.side_loop l.1 l.2 z)).trans (.trans ?_ (C'.apply_regionEquiv_side hs'
        (C'.glue_circleEnd_mem_seam (eL l.1, l.2) z) (C'.side_loop _ l.2 z)).symm)
      rw [← C.seamEquiv_inr l.1 l.2 z, ← C'.seamEquiv_inr (eL l.1) l.2 z, hL]
    · exact (C.apply_regionEquiv_circle hc c z).trans (C'.apply_regionEquiv_circle hc' c z).symm
  have hχ : ∀ p, AlgebraicTopology.eulerCharacteristic (C'.surface.component (E p)) =
      AlgebraicTopology.eulerCharacteristic (C.surface.component p) := fun p => by
    rw [← C.eulerCharacteristic_regionSet, ← C'.eulerCharacteristic_regionSet, ← (hr _).1,
      ← (hr' _).1, (hE p _).1 rfl]
  -- the surfaces cut open are diffeomorphic
  obtain ⟨-, -, A, hAs, hAf, -⟩ := C.surface.exists_hasDatum
  obtain ⟨-, -, A', hAs', hAf', -⟩ := C'.surface.exists_hasDatum
  have hsucc : ∀ a, A'.succ (eA.prodCongr (.refl Bool) a) = eA.prodCongr (.refl Bool) (A.succ a) :=
    fun a => by
      obtain ⟨i, hi⟩ := C.exists_succ A hAs hAf a
      have h1 := C'.succ_arcAt A' hAs' hAf' (k := (C.endMark a.1 false, a.2))
        (k' := (C.endMark (A.succ a).1 true, (A.succ a).2)) (C.isEntry_finish _)
        (C.isEntry_start _) ⟨i, hi⟩
      simp only [← heA, C.arcAt_endMark] at h1
      exact h1
  obtain ⟨ψ, hψo, hψc, hψi, hψ⟩ := MarkedSurface.exists_diffeomorph_of_succ_eq _ _ E hAs hAf hAs'
    hAf' (C.isEmpty_window A hAs hAf) (C'.isEmpty_window A' hAs' hAf') hsucc hEc hEi hχ
  -- adjusted along the ends, the diffeomorphism descends
  obtain ⟨θ, hθi, hθc, hθf, hθ, hθ'⟩ := Cut.exists_adjustment C C' eA eL ψ.toHomeomorph
    (fun x => ((ψ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).symm)
    (fun a => hend a true) (fun a => hend a false) (fun a b t => hψi (a, b) t)
    (fun l b z => hψc (inl (l, b)) z) fun c z => hψc (inr c) z
  obtain ⟨f, hf, hfg⟩ := C.exists_isRelHomeomorph C' eA eL (ψ.toHomeomorph.trans θ)
    (fun a b t => (congrArg θ (hψi (a, b) t)).trans (hθi _ t))
    (fun l b z => (congrArg θ (hψc (inl (l, b)) z)).trans (hθc _ z))
    (fun c z => (congrArg θ (hψc (inr c) z)).trans (hθc _ z)) hθf fun x h1 h2 => by
      rw [← C.regionEquiv_mk, ← C'.regionEquiv_mk, ← (hr _).2, ← (hr' _).2]
      refine congrArg Y.dots ((hE _ _).1 ?_).symm
      exact (hψ x).symm.trans (hθ (ψ x)).symm
  refine ⟨f, hf, fun R => ?_⟩
  -- a point of the region near which nothing slides
  obtain ⟨y, hyR, hy⟩ := hθ' (E (C.regionEquiv.symm R))
  obtain ⟨y, hys, hyR', hy⟩ := ((mem_closure_iff_frequently.1 ((quarterPlane.dense_interior
    (M := C'.surface.carrier)).mono C'.interior_subset y)).and_eventually
      ((C'.eventually_mk_eq y).and hy.eventually_nhds)).exists
  obtain ⟨x, rfl⟩ := ψ.surjective y
  have hx : C.glue x ∉ M.seam := fun h => hys <| by
    have h1 := (hf.2.2.1 _).2 h
    rw [hfg] at h1
    exact hy.self_of_nhds ▸ h1
  have hx' : f (C.glue x) ∉ M'.seam := mt (hf.2.2.1 _).1 hx
  have hcomp : f ∘ C.glue =ᶠ[𝓝 x] C'.glue ∘ ψ :=
    (ψ.continuous.continuousAt.eventually hy).mono fun z hz =>
      (hfg z).trans (congrArg C'.glue hz)
  have hg := C.isLocalDiffeomorphAt_glue x hx
  have hg' := C'.isLocalDiffeomorphAt_glue (ψ x) hys
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hfl : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f (C.glue x) :=
    hg.of_comp_right (((ψ.isLocalDiffeomorph x).comp _ _ hg').congr_of_eventuallyEq hcomp)
  refine ⟨C.glue x, hx, hx', ?_, hfl, ?_⟩
  · rw [← C.regionEquiv_mk, ← Equiv.eq_symm_apply]
    exact E.injective ((hψ x).symm.trans (hyR'.trans hyR))
  -- the derivative of the gluing map carries orientations, so this can be cancelled
  · let E₁ := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
    let E₂ := EuclideanSpace ℝ (Fin 2)
    have h1 : CarriesOrientation (E := E₁) (E' := E₂) (C.surface.orientation.toFun x)
        (M.disorientation.orient (C.glue x) hx) (mfderiv quarterPlane (𝓡∂ 2) C.glue x) :=
      C.orient_glue x hx
    have h2 : CarriesOrientation (E := E₁) (E' := E₁) (C.surface.orientation.toFun x)
        (C'.surface.orientation.toFun (ψ x)) (mfderiv quarterPlane quarterPlane ψ x) := hψo x
    have h3 : CarriesOrientation (E := E₁) (E' := E₂) (C'.surface.orientation.toFun (ψ x))
        (M'.disorientation.orient (C'.glue (ψ x)) hys)
          (mfderiv quarterPlane (𝓡∂ 2) C'.glue (ψ x)) := C'.orient_glue (ψ x) hys
    have h4 := (mfderiv_comp x (hfl.mdifferentiableAt hn) (hg.mdifferentiableAt hn)).symm.trans
      (hcomp.mfderiv_eq.trans (mfderiv_comp x (hg'.mdifferentiableAt hn)
        ((ψ.isLocalDiffeomorph x).mdifferentiableAt hn)))
    have h5 : ∀ z (h : z ∉ M'.seam), C'.glue (ψ x) = z →
        M'.disorientation.orient z h = M'.disorientation.orient (C'.glue (ψ x)) hys := by
      rintro _ _ rfl
      rfl
    obtain ⟨w, hw⟩ := exists_carriesOrientation (E := E₂) (E' := E₂)
      (M.disorientation.orient (C.glue x) hx) (hfl.mfderivToContinuousLinearEquiv hn).bijective
    exact (h5 _ hx' hcomp.self_of_nhds.symm).trans
      ((hw.comp h1).right_unique (h4 ▸ h3.comp h2)).symm ▸ hw

/-- **Surfaces of one type are homeomorphic.** -/
theorem HasType.homeomorphic (h : M.HasType Y) (h' : M'.HasType Y) : M.Homeomorphic M' :=
  (h.exists_isOriented h').imp fun _ hf => hf.1

/-- **Homeomorphisms and orientations.**  If there is a homeomorphism of two smooth disoriented
surfaces which is the identity on the two ends and carries seams to seams, fringes to fringes and
dots to dots, then there is one which carries the orientations of the regions along as well. -/
theorem Homeomorphic.exists_isOriented (h : M.Homeomorphic M') :
    ∃ f, M.IsRelHomeomorph M' f ∧ M.IsOriented M' f := by
  obtain ⟨Y, hY⟩ := M.exists_hasType
  exact hY.exists_isOriented (hY.of_homeomorphic h)

end ClarkMorrisonWalker.SmoothCobordism
