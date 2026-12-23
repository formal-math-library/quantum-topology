import Canon.Bridge.Proofs.Braid.Closure
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Conjugation
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.ReshetikhinTuraev.LabelledLinking

/-!
# Framed closures of words and labelled closures of braids

`Braid.IsFramedClosure w L e` speaks of a link of period `2π` in the 3-sphere with integer
framings, `Canon.BraidGroup.IsLabelledClosure β F g` of a link of period one in space with
framing vectors. Up to the change of parameter and the stereographic projection they describe one
framed link with one naming of the components by the slots:
`Braid.IsFramedClosure.exists_isLabelledClosure` and
`Braid.exists_isFramedClosure_of_isLabelledClosure`.
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Braid

open Canon.BraidGroup (ofWord IsLabelledClosure)
open Canon.BraidWord (crossingLabelSum)
open ReshetikhinTuraev (Component linkingMatrix)

variable {n m : ℕ}

/-- The sum of the signs of the crossings of one label with itself is the weighted exponent sum
of the indicator of that label. -/
theorem crossingLabelSum_indicator {ι : Type*} [DecidableEq ι] (i : ι)
    (w : List (Fin (n - 1) × Bool)) (lab : Fin n → ι) :
    crossingLabelSum (fun a b : ℤ => a * b) w (fun p => if lab p = i then 1 else 0) =
      weightedExponent (fun x y => if x = i ∧ y = i then 1 else 0) w lab := by
  induction w generalizing lab with
  | nil => rfl
  | cons a w ih =>
    have h : Canon.BraidWord.labelBelow a (fun p => if lab p = i then (1 : ℤ) else 0) =
        fun p => if (lab ∘ BraidGroup.adjSwap n a.1) p = i then 1 else 0 := rfl
    rw [crossingLabelSum, weightedExponent_cons, h, ih]
    simp only [Canon.BraidGroup.left, Canon.BraidGroup.right, smul_eq_mul]
    congr 1
    cases a.2 <;> by_cases h₁ : lab ⟨a.1.val, by omega⟩ = i <;>
      by_cases h₂ : lab ⟨a.1.val + 1, by omega⟩ = i <;> simp [h₁, h₂]

/-- The framing numbers of a labelled closure of a word are the diagonal entries of its linking
matrix. -/
theorem framingNumber_eq_linkingMatrix {w : List (Fin (n - 1) × Bool)}
    {F : Canon.SpatialFramedLink} {g : Fin n → Fin F.numComponents}
    (h : IsLabelledClosure (ofWord w) F g) {f : Fin F.numComponents → Fin n}
    (hgf : ∀ i, g (f i) = i) (i : Fin F.numComponents) :
    F.framingNumber i = linkingMatrix w (Component.mk w (f i)) (Component.mk w (f i)) := by
  classical
  have hlab : (fun k => if k = i then (1 : ℤ) else 0) ∘ g =
      fun p => if Component.mk w p = Component.mk w (f i) then 1 else 0 := funext fun p => by
    have hsame : Component.mk w p = Component.mk w (f i) ↔ g p = i := by
      rw [Component.mk_eq_mk_iff, ← track_perm_eq_strandPerm, Canon.BraidWord.track,
        Equiv.Perm.sameCycle_inv, ← h.apply_eq_iff, hgf]
    simp only [comp_apply, hsame]
  have hsum := ReshetikhinTuraev.weightedExponent_eq_sum_linkingMatrix
    (Component.mk w (f i)) w id
  rw [h.framingNumber_eq_crossingLabelSum, hlab, crossingLabelSum_indicator]
  exact hsum.trans (by simp [ite_and])

variable {w : List (Fin (n - 1) × Bool)}

/-- A closed braid of period one carries framings that make it a labelled closure of the braid
of its word, with the blackboard framing numbers, the label of a slot being the component of its
cycle. -/
theorem IsClosedBraidFrom.exists_isLabelledClosure {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h : IsClosedBraidFrom w f L) :
    ∃ (v : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ c, Canon.IsFraming (L.toPeriodOne.curve c) (v c)) (g : Fin n → Fin m),
      (∀ p, (strandPerm w).SameCycle (f (g p)) p) ∧
        IsLabelledClosure (ofWord w) ⟨L.toPeriodOne, v, hv⟩ g ∧
          ∀ c : Fin m,
            (⟨L.toPeriodOne, v, hv⟩ : Canon.SpatialFramedLink).framingNumber c =
              linkingMatrix w (Component.mk w (f c)) (Component.mk w (f c)) := by
  choose g hg using fun p => (h.1 p).exists
  have hmatch := h.isIsotopicMatching_closedLink g hg
  obtain ⟨hgen, hC⟩ := Canon.BraidWord.exists_isLabelledClosure_closedLink w
  obtain ⟨e, ψ, r, H, he⟩ := hmatch.symm
  obtain ⟨v, hv, hnum⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply L.toPeriodOne
    fun c => ((Canon.BraidWord.closedLink w).blackboard hgen.immersed).framingNumber (e.symm c)
  have hvia := Canon.SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
    (F := (Canon.BraidWord.closedLink w).blackboard hgen.immersed)
    (G := ⟨L.toPeriodOne, v, hv⟩) e ψ r H
    fun c => (hnum (e c)).trans (congrArg _ (e.symm_apply_apply c))
  have hF : IsLabelledClosure (ofWord w) ⟨L.toPeriodOne, v, hv⟩ g := by
    obtain ⟨w', hw', L', hg', strand', e', hs', hl', he'⟩ := hC
    refine ⟨w', hw', L', hg', strand', e'.trans e, hs', ?_, he'.trans hvia⟩
    convert hl' using 1
    funext p
    exact congrArg e'.symm (e.symm_apply_eq.2 (he p).symm)
  have hgf : ∀ c, g (f c) = c := fun c =>
    ((h.1 (f c)).unique (hg (f c)) (Equiv.Perm.SameCycle.refl _ _))
  exact ⟨v, hv, g, hg, hF, framingNumber_eq_linkingMatrix hF hgf⟩

variable {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- A framed closure of a word in the 3-sphere is the projection of a labelled closure of its
braid, with the same framing numbers and the same names of the components. -/
theorem IsFramedClosure.exists_isLabelledClosure {e : Fin m → Component w}
    (h : IsFramedClosure w L e) :
    ∃ (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
      (v : Fin m → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ c, Canon.IsFraming (L₀.toPeriodOne.curve c) (v c)) (g : Fin n → Fin m),
      L.toLink.IsotopicB L₀.toSphere ∧
        IsLabelledClosure (ofWord w) ⟨L₀.toPeriodOne, v, hv⟩ g ∧
          (∀ p, e (g p) = Component.mk w p) ∧
            ∀ c : Fin m,
              (⟨L₀.toPeriodOne, v, hv⟩ : Canon.SpatialFramedLink).framingNumber c =
                L.framing c := by
  obtain ⟨f, L₀, hf, hiso, he, hfr⟩ := h
  obtain ⟨v, hv, g, hg, hF, hnum⟩ := hf.exists_isLabelledClosure
  refine ⟨L₀, v, hv, g, hiso, hF, fun p => (he _).trans (Quotient.sound (hg p)), fun c => ?_⟩
  rw [hnum, hfr, he]

/-- The projection of a labelled closure of the braid of a word, with its framing numbers, is a
framed closure of the word, the component that labels a slot being the cycle of that slot. -/
theorem exists_isFramedClosure_of_isLabelledClosure {F : Canon.SpatialFramedLink}
    {g : Fin n → Fin F.numComponents} (h : IsLabelledClosure (ofWord w) F g)
    (ε : Fin m ≃ Fin F.numComponents)
    (hL : L.toLink.IsotopicB (Knot.Link.ofPeriodOne F.toLink ε).toSphere)
    (hfr : ∀ c, L.framing c = F.framingNumber (ε c)) :
    ∃ e : Fin m → Component w,
      IsFramedClosure w L e ∧ ∀ p, e (ε.symm (g p)) = Component.mk w p := by
  have hsurj : Surjective g := h.surjective
  have hsame : ∀ p q, g p = g q ↔ (strandPerm w).SameCycle p q := fun p q => by
    rw [h.apply_eq_iff, ← track_perm_eq_strandPerm, Canon.BraidWord.track,
      Equiv.Perm.sameCycle_inv]
  let f : Fin m → Fin n := fun c => surjInv hsurj (ε c)
  have hgf : ∀ c, g (f c) = ε c := fun c => surjInv_eq hsurj _
  have hf : ∀ k, ∃! c, (strandPerm w).SameCycle (f c) k := fun k =>
    ⟨ε.symm (g k), (hsame _ _).1 ((hgf _).trans (ε.apply_symm_apply _)),
      fun c hc => by rw [← (hsame _ _).2 hc, hgf, Equiv.symm_apply_apply]⟩
  let L₀ := ClosedBraid.closedBraid w f hf
  have h₀ : IsClosedBraidFrom w f L₀ := ClosedBraid.isClosedBraidFrom_closedBraid w f hf
  obtain ⟨v, hv, g₀, hg₀, hF₀, hnum₀⟩ := h₀.exists_isLabelledClosure
  have hg : ∀ p, g p = ε (g₀ p) := fun p => by rw [← (hsame _ _).2 (hg₀ p), hgf]
  have hg₀f : ∀ c, g₀ (f c) = c := fun c => ε.injective ((hg _).symm.trans (hgf c))
  obtain ⟨e₁, ψ, r, H, he⟩ := (h.isIsotopicMatching hF₀).symm
  have he₁ : ∀ c, e₁ c = ε c := fun c =>
    (congrArg e₁ (hg₀f c)).symm.trans ((he (f c)).trans (hgf c))
  have hiso := (Knot.Link.isotopicB_ofPeriodOne (L := L₀) (M := F.toLink) ε ψ r
    fun c t => (H c t).trans (congrArg (fun i => F.curve i _) (he₁ c))).toSphere
  refine ⟨fun c => Component.mk w (f c),
    ⟨f, L₀, h₀, hL.trans hiso.symm, fun c => rfl, fun c => ?_⟩,
    fun p => Quotient.sound ((hsame _ _).1 ((hgf _).trans (ε.apply_symm_apply _)))⟩
  rw [hfr, framingNumber_eq_linkingMatrix h (f := fun i => f (ε.symm i))
    (fun i => (hgf _).trans (ε.apply_symm_apply i))]
  simp [linkingMatrix, Equiv.symm_apply_apply]

end Braid

end
