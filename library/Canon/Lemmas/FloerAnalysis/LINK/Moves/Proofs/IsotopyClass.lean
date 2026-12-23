/-
The isotopy class of a numbered diagram and its admissible members.
-/
import Canon.Lemmas.FloerAnalysis.BP.FamilyMoves
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleData
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FloerAnalysis.INV.Proofs.TowerHomology
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.FloerAnalysis.LINK.Moves.StepsSymm
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeStepJoins

/-!
# Admissible diagrams isotopic to a numbered diagram

Isotopies which keep the numbers form an equivalence between numbered diagrams whose further
points are off the circles.  Fingers of the upper circles to the basepoints make every diagram
admissible within its class, and a diffeomorphism of numbered diagrams carries an admissible
member of one class to one of the other.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsIsotopic.trans`: isotopies compose.
* `FloerAnalysis.Link.LinkPointed.exists_isAdmissible_withFamilies`: fingers.
* `FloerAnalysis.Link.LinkPointed.AreDiffeomorphic.exists_isAdmissible`: diffeomorphic members.
-/

open Set Function Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open HeegaardFloer.CurveFamily (Crosses)
open INV (IsPointedFamily)

section Families

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℝ, ℂ) ∞ Y]

/-- A diffeomorphism which carries the basepoints to the basepoints carries a pointed family,
renumbered, to a pointed family. -/
theorem isPointedFamily_map {k k' d d' : ℕ} {w : Fin k → X} {w' : Fin k' → Y}
    {γ : Fin d → Circle → X} (h : IsPointedFamily w γ) (e : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y)
    (hw : e '' range w = range w') (hw' : Injective w') (σ : Fin d' ≃ Fin d) :
    IsPointedFamily w' fun i => e ∘ γ (σ i) := by
  have hU : (⋃ i, range (e ∘ γ (σ i))) = e '' ⋃ i, range (γ i) := by
    simp only [range_comp, ← image_iUnion]
    exact congrArg (e '' ·) (σ.surjective.iUnion_comp fun i => range (γ i))
  have hmem : ∀ m', ∃ m, e (w m) = w' m' := fun m' => by
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ : w' m' ∈ e '' range w := hw ▸ mem_range_self m'
    exact ⟨m, hm⟩
  refine ⟨fun i => (h.isSmoothEmbedding _).diffeomorph_comp e, fun i j hij => ?_, fun m' hm' => ?_,
    fun p hp => ?_⟩
  · simp only [range_comp]
    exact disjoint_image_of_injective e.injective (h.disjoint (σ.injective.ne hij))
  · rw [hU] at hm'
    obtain ⟨x, hx, hxe⟩ := hm'
    obtain ⟨m, hm⟩ := hmem m'
    exact h.notMem m (e.injective (hxe.trans hm.symm) ▸ hx)
  · rw [hU] at hp ⊢
    obtain ⟨q, rfl⟩ := (show Surjective e from e.surjective) p
    have hq : q ∉ ⋃ i, range (γ i) := fun hq => hp (mem_image_of_mem _ hq)
    obtain ⟨m, hm, hu⟩ := h.component q hq
    have hc : e '' connectedComponentIn (⋃ i, range (γ i))ᶜ q =
        connectedComponentIn (e '' ⋃ i, range (γ i))ᶜ (e q) := by
      rw [← image_compl_eq (f := e) e.bijective]
      exact e.toHomeomorph.image_connectedComponentIn hq
    obtain ⟨m', hm'⟩ : e (w m) ∈ range w' := hw ▸ mem_image_of_mem e (mem_range_self m)
    refine ⟨m', hc ▸ ⟨w m, hm, hm'.symm⟩, fun l hl => hw' ?_⟩
    rw [← hc] at hl
    obtain ⟨x, hx, hxe⟩ := hl
    obtain ⟨a, ha⟩ := hmem l
    obtain rfl : x = w a := e.injective (hxe.trans ha.symm)
    rw [← ha, hu a hx, hm']

/-- Isotopies compose along a diffeomorphism. -/
theorem isSmoothCircleIsotopy_comp {n m q : ℕ} (hnm : n = m) (hmq : m = q) {A : Set X}
    {B : Set Y} {γ : Fin n → Circle → X} {γ' : Fin m → Circle → X} {γ'' : Fin q → Circle → Y}
    (e : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) (hAB : e '' A = B) (h : IsSmoothCircleIsotopy A γ γ')
    (h' : IsSmoothCircleIsotopy B (fun i => e ∘ γ' i) γ'') :
    IsSmoothCircleIsotopy B (fun i => e ∘ γ i) γ'' := by
  subst hnm hmq hAB
  exact MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_map h e) h'

end Families

namespace LinkPointed

variable {k : ℕ} {P Q R : LinkPointed k}

/-- A matching map carries the marked points of a numbered diagram to those of the other. -/
theorem Matches.image_union {f : P.D.Surface → Q.D.Surface} (h : P.Matches Q f) :
    f '' (range P.D.w ∪ range P.z) = range Q.D.w ∪ range Q.z := by
  rw [Set.image_union, h.image_range_w, h.image_range_z]

/-- Circles off the further points stand still off all marked points. -/
theorem isSmoothCircleIsotopy_still {n : ℕ} {γ : Fin n → Circle → P.D.Surface}
    (h : INV.IsPointedFamily P.D.w γ) (hz : ∀ i, P.z i ∉ circleSet γ) :
    IsSmoothCircleIsotopy (range P.D.w ∪ range P.z) γ γ :=
  HS.isSmoothCircleIsotopy_of_range_eq h.isSmoothEmbedding (fun i => disjoint_left.2 fun x hx hm =>
    hm.elim (fun ⟨m, hm⟩ => h.notMem m (hm ▸ mem_iUnion.2 ⟨i, hx⟩))
      fun ⟨m, hm⟩ => hz m (hm ▸ mem_iUnion.2 ⟨i, hx⟩)) h.disjoint rfl

/-- A numbered diagram is isotopic to the diagram of isotopic families on its surface. -/
theorem isIsotopic_withFamilies (P : LinkPointed k) {a b : Fin P.D.d → Circle → P.D.Surface}
    (ha : IsPointedFamily P.D.w a) (hb : IsPointedFamily P.D.w b) (hx : Crosses a b)
    (hla : IsSmoothCircleIsotopy (range P.D.w ∪ range P.z) P.D.lower a)
    (hub : IsSmoothCircleIsotopy (range P.D.w ∪ range P.z) P.D.upper b) :
    P.IsIsotopic (P.withFamilies ha hb hx) :=
  ⟨Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞, fun _ => ⟨rfl, rfl⟩, hla, hub⟩

/-- A diagram whose further points are off the circles is isotopic to itself. -/
theorem IsIsotopic.refl (hz : ∀ i, P.z i ∉ circleSet P.D.lower ∪ circleSet P.D.upper) :
    P.IsIsotopic P :=
  ⟨Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞, fun _ => ⟨rfl, rfl⟩,
    isSmoothCircleIsotopy_still (INV.isPointedFamily_lower P.D) fun i h => hz i (Or.inl h),
    isSmoothCircleIsotopy_still (INV.isPointedFamily_upper P.D) fun i h => hz i (Or.inr h)⟩

/-- Isotopic numbered diagrams have as many circles. -/
theorem Matches.d_eq {e : P.D.Surface ≃ₜ Q.D.Surface} (h : P.Matches Q e) : P.D.d = Q.D.d :=
  MOV.d_eq_of_equiv e h.image_range_w

/-- Isotopies which keep the numbers compose. -/
theorem IsIsotopic.trans (h : P.IsIsotopic Q) (h' : Q.IsIsotopic R) : P.IsIsotopic R := by
  obtain ⟨e, hm, hl, hu⟩ := h
  obtain ⟨e', hm', hl', hu'⟩ := h'
  have := HeegaardFloer.SmoothEmbedding.isManifold_real Q.D.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real R.D.Surface
  have hd : P.D.d = Q.D.d := Matches.d_eq (e := e.toHomeomorph) hm
  have hd' : Q.D.d = R.D.d := Matches.d_eq (e := e'.toHomeomorph) hm'
  refine ⟨e.trans e', fun i => ⟨?_, ?_⟩,
    isSmoothCircleIsotopy_comp hd hd' (MOV.realDiffeomorph e') hm'.image_union hl hl',
    isSmoothCircleIsotopy_comp hd hd' (MOV.realDiffeomorph e') hm'.image_union hu hu'⟩
  · show e' (e (P.w i)) = R.w i
    rw [(hm i).1, (hm' i).1]
  · show e' (e (P.z i)) = R.z i
    rw [(hm i).2, (hm' i).2]

/-- The further points of the end of an isotopy are off the circles. -/
theorem IsIsotopic.z_notMem (h : P.IsIsotopic Q) (i : Fin k) :
    Q.z i ∉ circleSet Q.D.lower ∪ circleSet Q.D.upper := by
  obtain ⟨e, -, hl, hu⟩ := h
  have key : ∀ {n m : ℕ} {γ : Fin n → Circle → Q.D.Surface} {γ' : Fin m → Circle → Q.D.Surface},
      IsSmoothCircleIsotopy (range Q.D.w ∪ range Q.z) γ γ' → Q.z i ∉ circleSet γ' := by
    rintro n m γ γ' ⟨F, -, -, h1, ht⟩ hi
    obtain ⟨j, hj⟩ := mem_iUnion.1 hi
    obtain ⟨l, hl⟩ : range (γ' j) ∈ range fun a => range fun u => F a (1, u) := by
      rw [h1]
      exact mem_range_self (f := range ∘ γ') j
    exact disjoint_left.1 ((ht 1 (by simp)).1 l).2 (hl.symm.subset hj) (Or.inr (mem_range_self i))
  exact fun hi => hi.elim (key hl) (key hu)

/-- **Fingers.**  The upper circles are isotopic off the numbered pairs and a finite set to
circles which make an admissible diagram with the lower ones. -/
theorem exists_isAdmissible_withFamilies (P : LinkPointed k) {A : Set P.D.Surface}
    (hA : A.Finite) (hAd : Disjoint A (circleSet P.D.upper))
    (hz : ∀ i, P.z i ∉ circleSet P.D.upper) :
    ∃ (b : Fin P.D.d → Circle → P.D.Surface) (hb : IsPointedFamily P.D.w b)
      (hx : Crosses P.D.lower b),
      (P.withFamilies (INV.isPointedFamily_lower P.D) hb hx).D.IsAdmissible ∧
        IsSmoothCircleIsotopy (range P.D.w ∪ range P.z ∪ A) P.D.upper b := by
  set U : Set P.D.Surface := (circleSet P.D.lower)ᶜ
  have hUo : IsOpen U :=
    (isClosed_iUnion_of_finite fun i => (P.D.isClosed_circles i).1).isOpen_compl
  have hwU : range P.D.w ⊆ U := by
    rintro _ ⟨m, rfl⟩ h
    exact P.D.w_notMem m (Or.inl h)
  obtain ⟨b, T, -, -, hb, hiso, hx, -, hw, -⟩ := Isotopy.exists_fingers_transverse
    (Isotopy.isDiagramFamily_upper P.D) (P := range P.D.w ∪ range P.z ∪ A)
    (((finite_range P.D.w).union (finite_range P.z)).union hA)
    (subset_union_left.trans subset_union_left)
    (disjoint_union_left.2 ⟨disjoint_union_left.2
      ⟨disjoint_left.2 fun _ ⟨m, hm⟩ h => P.D.w_notMem m (Or.inr (hm ▸ h)),
        disjoint_left.2 fun _ ⟨m, hm⟩ h => hz m (hm ▸ h)⟩, hAd⟩)
    hUo hwU (Isotopy.isDiagramFamily_lower P.D) (Isotopy.isDiagramFamily_lower P.D)
    disjoint_compl_left disjoint_compl_left
  exact ⟨b, ⟨hb.isSmoothEmbedding, hb.disjoint, hb.w_notMem, hb.component⟩,
    Isotopy.crosses_swap hx,
    Isotopy.isAdmissible_withCircles (Isotopy.isDiagramFamily_lower P.D) hb
      (Isotopy.crosses_swap hx) hw.symm, hiso⟩

/-- Diffeomorphisms of numbered diagrams compose. -/
theorem AreDiffeomorphic.trans (h : P.AreDiffeomorphic Q) (h' : Q.AreDiffeomorphic R) :
    P.AreDiffeomorphic R := by
  obtain ⟨e, he, hm⟩ := h
  obtain ⟨e', he', hm'⟩ := h'
  exact ⟨e.trans e', isPointedDiffeomorphism_trans he he', fun i =>
    ⟨(congrArg e' (hm i).1).trans (hm' i).1, (congrArg e' (hm i).2).trans (hm' i).2⟩⟩

/-- **Diffeomorphisms carry the class.**  A diffeomorphism from a diagram to a second one gives,
for every admissible diagram isotopic to the first, an admissible diagram isotopic to the second
and diffeomorphic to it. -/
theorem AreDiffeomorphic.exists_isAdmissible (h : P.AreDiffeomorphic Q) (hR : P.IsIsotopic R)
    (hadm : R.D.IsAdmissible) :
    ∃ R' : LinkPointed k, R'.D.IsAdmissible ∧ Q.IsIsotopic R' ∧ R.AreDiffeomorphic R' := by
  obtain ⟨d, ⟨hor, hl, hu, -⟩, hm⟩ := h.symm
  obtain ⟨e, hme, hel, heu⟩ := hR
  have := HeegaardFloer.SmoothEmbedding.isManifold_real P.D.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real Q.D.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real R.D.Surface
  -- the diffeomorphism from the surface of `R` to that of the second diagram
  set Φ : R.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.D.Surface :=
    (MOV.realDiffeomorph e).symm.trans d.symm with hΦ
  have hΦm : R.Matches Q Φ := fun i => by
    constructor
    · show d.symm (e.symm (R.w i)) = Q.w i
      rw [← (hme i).1, e.symm_apply_apply, ← (hm i).1, d.symm_apply_apply]
    · show d.symm (e.symm (R.z i)) = Q.z i
      rw [← (hme i).2, e.symm_apply_apply, ← (hm i).2, d.symm_apply_apply]
  have hd : R.D.d = Q.D.d := Matches.d_eq (e := Φ.toHomeomorph) hΦm
  set σ : Fin Q.D.d ≃ Fin R.D.d := (finCongr hd).symm with hσ
  have ha : IsPointedFamily Q.D.w fun i => Φ ∘ R.D.lower (σ i) :=
    isPointedFamily_map (INV.isPointedFamily_lower R.D) Φ hΦm.image_range_w Q.D.w_injective σ
  have hb : IsPointedFamily Q.D.w fun i => Φ ∘ R.D.upper (σ i) :=
    isPointedFamily_map (INV.isPointedFamily_upper R.D) Φ hΦm.image_range_w Q.D.w_injective σ
  have hx : Crosses (fun i => Φ ∘ R.D.lower (σ i)) (fun i => Φ ∘ R.D.upper (σ i)) :=
    MOV.crosses_comp Φ (fun i => (R.D.lower_isSmoothEmbedding _).contMDiff)
      (fun i => (R.D.upper_isSmoothEmbedding _).contMDiff) fun i j => R.D.transverse (σ i) (σ j)
  have hor' : IsOrientationPreservingOn Φ univ := fun x _ =>
    BP.det_mfderiv_comp_pos (f := (MOV.realDiffeomorph e).symm) (g := d.symm)
      ((MOV.realDiffeomorph e).symm.contMDiff.mdifferentiable (by simp) x)
      (d.symm.contMDiff.mdifferentiable (by simp) _)
      (BP.det_mfderiv_pos_of_complex (e.symm.contMDiff.mdifferentiable (by simp) x)
        (e.symm.mfderivToContinuousLinearEquiv (by simp) x).injective)
      (MOV.isOrientationPreservingOn_symm hor _ trivial)
  have hpd : R.D.IsPointedDiffeomorphism (Q.withFamilies ha hb hx).D Φ := by
    refine ⟨hor', ?_, ?_, hΦm.image_range_w⟩
    · exact (σ.surjective.range_comp fun i => range (Φ ∘ R.D.lower i)).symm
    · exact (σ.surjective.range_comp fun i => range (Φ ∘ R.D.upper i)).symm
  refine ⟨Q.withFamilies ha hb hx, INV.isAdmissible_of_areDiffeomorphic (z := ∅) (z' := ∅)
    ⟨Φ, hpd, image_empty _⟩ hadm, ?_, ⟨Φ, hpd, hΦm⟩⟩
  have key : ∀ {n m : ℕ} {γ : Fin n → Circle → P.D.Surface} {γ' : Fin m → Circle → R.D.Surface}
      {δ : Fin Q.D.d → Circle → Q.D.Surface},
      IsSmoothCircleIsotopy (range R.D.w ∪ range R.z) (fun i => e ∘ γ i) γ' →
      range (fun i => range (d ∘ δ i)) = range (range ∘ γ) →
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) →
      (Pairwise fun i j => Disjoint (range (δ i)) (range (δ j))) → n = m →
      (τ : Fin Q.D.d ≃ Fin m) →
      IsSmoothCircleIsotopy (range Q.D.w ∪ range Q.z) δ fun i => Φ ∘ γ' (τ i) := by
    intro n m γ γ' δ h hr hdγ hdδ hnm τ
    subst hnm
    have h1 := MOV.isSmoothCircleIsotopy_map h Φ
    rw [hΦm.image_union] at h1
    have hr' : range (range ∘ δ) = range fun i => range (Φ ∘ (e ∘ γ i)) := by
      have := congrArg (fun A => image d.symm '' A) hr
      simp only [← range_comp] at this
      refine Eq.trans ?_ (this.trans ?_)
      · exact congrArg range (funext fun i => by simp [range_comp, image_image])
      · refine congrArg range (funext fun i => ?_)
        simp only [Function.comp_apply, ← range_comp]
        exact congrArg range (funext fun u => congrArg d.symm (e.symm_apply_apply _).symm)
    obtain ⟨F, hF, h0, h2, ht⟩ := HS.isSmoothCircleIsotopy_of_range_eq_left h1 hr'
      (fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective Φ.injective
        (disjoint_image_of_injective e.injective (hdγ hij))) hdδ
    exact ⟨F, hF, h0, h2.trans (τ.surjective.range_comp fun i => range (Φ ∘ γ' i)).symm, ht⟩
  have hdP : P.D.d = R.D.d := Matches.d_eq (e := e.toHomeomorph) hme
  exact Q.isIsotopic_withFamilies ha hb hx
    (key hel hl P.D.lower_disjoint Q.D.lower_disjoint hdP σ)
    (key heu hu P.D.upper_disjoint Q.D.upper_disjoint hdP σ)

end LinkPointed

end FloerAnalysis.Link

end
