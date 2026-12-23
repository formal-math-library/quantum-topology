/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimSum
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemColourings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Replacement

/-!
# A state sum with free faces as a sum over colourings of the faces

The labels and states of a system give colours of all its faces, one label to all edges with one
middle.  In a system that is glued off the rim, two edges have one middle either by gluing or
because both are glued to sides of free faces, so for colours that agree on glued faces and in
every tetrahedron this says only that the sides of free faces with one middle have one label.

## Main definitions

* `FieldTheoryResults.RimSystem.centreColour`: the colour of a face of labels and states at the middles.
* `FieldTheoryResults.RimSystem.CentresAgree`, `FieldTheoryResults.RimSystem.RimAgree`: one label at every middle.
* `FieldTheoryResults.RimSystem.IsGluedOffRim`: points are one by gluing or by both reaching free faces.

## Main results

* `FieldTheoryResults.RimSystem.centresAgree_iff_rimAgree`: off the rim gluing makes the labels agree.
* `FieldTheoryResults.RimSystem.sum_labellings`: labellings are colourings of the faces.
* `FieldTheoryResults.RimSystem.systemSumWith_centreColour`: the sum with a functional of the colours.
* `FieldTheoryResults.RimSystem.colourDeg_sideCentre`: the degree of a label where the system is glued off
  the rim.
-/

open Function Set
open scoped Classical

universe w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT StateSum

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B) {J I₀ : Type*}

/-- The colour of a face of labels and states at the middles. -/
def centreColour (χ : W → J) (s : W → I₀) (a : Fin T.card × Fin 4) : (Fin 3 → J) × I₀ :=
  (fun m => χ (T.sideCentre a m), s (T.faceCentre a.1 a.2))

/-- The colours of the faces give one label to all edges with one middle. -/
def CentresAgree (φ : Fin T.card × Fin 4 → (Fin 3 → J) × I₀) : Prop :=
  ∀ ⦃t t' : Fin T.card⦄ ⦃a b a' b' : Fin 4⦄, a < b → a' < b' →
    T.edgeCentre t a b = T.edgeCentre t' a' b' →
      pairLabel (fun j => φ (t, j)) a b = pairLabel (fun j => φ (t', j)) a' b'

/-- The sides of free faces with one middle have one label. -/
def RimAgree (φ : Fin T.card × Fin 4 → (Fin 3 → J) × I₀) : Prop :=
  ∀ ⦃a b : Fin T.card × Fin 4⦄ ⦃m m' : Fin 3⦄, T.mate a = none → T.mate b = none →
    T.sideCentre a m = T.sideCentre b m' → (φ a).1 m = (φ b).1 m'

/-- A point is glued to a point of a free face. -/
def ReachesRim (x : Fin T.card × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ y, Relation.EqvGen T.Glue x y ∧ ∃ j, y.2 j = 0 ∧ T.mate (y.1, j) = none

/-- **Glued off the rim**: two points are one point of the space by gluing or by both being glued
to points of free faces. -/
def IsGluedOffRim : Prop :=
  ∀ x x' : Fin T.card × stdSimplex ℝ (Fin 4), T.cell x.1 x.2 = T.cell x'.1 x'.2 →
    Relation.EqvGen T.Glue x x' ∨ (ReachesRim T x ∧ ReachesRim T x')

variable {T}

/-- The middle of an edge on a face is the middle of a side of the face. -/
theorem exists_side_of_eq_zero {t : Fin T.card} {a b j : Fin 4} (hab : a < b)
    (hj : (edgeMiddle a b : stdSimplex ℝ (Fin 4)) j = 0) :
    ∃ m : Fin 3, j.succAbove (m.succAbove 0) = a ∧ j.succAbove (m.succAbove 1) = b ∧
      T.sideCentre (t, j) m = T.edgeCentre t a b := by
  obtain ⟨a₀, rfl⟩ := Fin.exists_succAbove_eq (show a ≠ j from fun h => by
    rw [edgeMiddle_apply hab.ne, if_pos (Or.inl h.symm)] at hj
    norm_num at hj)
  obtain ⟨b₀, rfl⟩ := Fin.exists_succAbove_eq (show b ≠ j from fun h => by
    rw [edgeMiddle_apply hab.ne, if_pos (Or.inr h.symm)] at hj
    norm_num at hj)
  obtain ⟨m, rfl, rfl⟩ := (show ∀ a b : Fin 3, a < b → ∃ m : Fin 3,
      m.succAbove 0 = a ∧ m.succAbove 1 = b by decide) a₀ b₀
    ((Fin.strictMono_succAbove j).lt_iff_lt.1 hab)
  exact ⟨m, rfl, rfl, rfl⟩

section Labels

variable {φ : Fin T.card × Fin 4 → (Fin 3 → J) × I₀}
  (hφ : ∀ a b, T.mate a = some b → φ a = φ b) (hag : ∀ t, SidesAgree fun j => φ (t, j))

include hφ hag in
/-- Points linked by gluing have the same labels. -/
theorem labelsAt_eqvGen {x y : Fin T.card × stdSimplex ℝ (Fin 4)}
    (h : Relation.EqvGen T.Glue x y) : T.labelsAt φ x = T.labelsAt φ y := by
  induction h with
  | rel x x' hxx' =>
    refine (T.labelsAt_glue hφ hag hxx').antisymm (T.labelsAt_glue hφ hag ?_)
    obtain ⟨j, j', q, hm, hx, hx'⟩ := hxx'
    exact ⟨j', j, q, T.mate_symm _ _ hm, hx', hx⟩
  | refl x => rfl
  | symm x x' _ ih => exact ih.symm
  | trans x x' x'' _ _ ih ih' => exact ih.trans ih'

include hφ hag in
/-- An edge glued to the rim is glued to a side of a free face, with its label. -/
theorem exists_rimSide {t : Fin T.card} {a b : Fin 4} (hab : a < b)
    (h : ReachesRim T (t, edgeMiddle a b)) :
    ∃ (f : Fin T.card × Fin 4) (m : Fin 3), T.mate f = none ∧
      T.sideCentre f m = T.edgeCentre t a b ∧
      (φ f).1 m = pairLabel (fun j => φ (t, j)) a b := by
  obtain ⟨⟨t', y⟩, hy, j, hj, hfree⟩ := h
  obtain ⟨a', b', hab', rfl : y = _, hl⟩ : pairLabel (fun j => φ (t, j)) a b ∈
      T.labelsAt φ (t', y) :=
    labelsAt_eqvGen hφ hag hy ▸ ⟨a, b, hab, rfl, rfl⟩
  obtain ⟨m, ea, eb, e⟩ := exists_side_of_eq_zero (T := T) (t := t') hab' hj
  refine ⟨(t', j), m, hfree, e.trans (TetraSystem.eq_of_eqvGen_cell hy).symm, ?_⟩
  rw [hl]
  refine (hag t' j m).trans ?_
  rw [ea, eb]

include hφ hag in
/-- **Off the rim gluing makes the labels agree.** -/
theorem centresAgree_iff_rimAgree (hT : IsGluedOffRim T) : CentresAgree T φ ↔ RimAgree T φ := by
  constructor
  · intro h a b m m' _ _ e
    exact (hag a.1 a.2 m).trans ((h
      (Fin.strictMono_succAbove a.2 (Fin.strictMono_succAbove m Fin.zero_lt_one))
      (Fin.strictMono_succAbove b.2 (Fin.strictMono_succAbove m' Fin.zero_lt_one)) e).trans
      (hag b.1 b.2 m').symm)
  · intro h t t' a b a' b' hab hab' e
    rcases hT (t, edgeMiddle a b) (t', edgeMiddle a' b') e with hg | ⟨hx, hx'⟩
    · obtain ⟨a'', b'', h'', he'', hl⟩ : pairLabel (fun j => φ (t, j)) a b ∈
          T.labelsAt φ (t', edgeMiddle a' b') :=
        labelsAt_eqvGen hφ hag hg ▸ ⟨a, b, hab, rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := edgeMiddle_injective hab' h'' he''
      exact hl
    · obtain ⟨f, m, hf, ef, lf⟩ := exists_rimSide hφ hag hab hx
      obtain ⟨f', m', hf', ef', lf'⟩ := exists_rimSide hφ hag hab' hx'
      rw [← lf, ← lf']
      exact h hf hf' (ef.trans (e.trans ef'.symm))

/-- The label at a middle is that of any edge through it. -/
theorem centreLabels_eq (hc : CentresAgree T φ) {t : Fin T.card} {a b : Fin 4} (hab : a < b)
    (p : T.edgeCentres) (hp : (p : W) = T.edgeCentre t a b) :
    T.centreLabels φ p = pairLabel (fun j => φ (t, j)) a b := by
  obtain ⟨hlt, he⟩ := (T.mem_edgeCentres.1 p.2).choose_spec.choose_spec.choose_spec
  exact hc hlt hab (he.trans hp)

end Labels

variable (T) {k : Type*} [CommRing k]

/-- **A sum over labels at the middles of the edges and states of the faces is a sum over the
colours of the faces** that agree on glued faces, in every tetrahedron and at every middle. -/
theorem sum_labellings (A : W → Finset J) (st : J → J → J → Finset I₀)
    (G : (T.edgeCentres → J) → k) (H : (Fin T.card × Fin 4 → (Fin 3 → J) × I₀) → k) :
    ∑ χ ∈ Fintype.piFinset fun p : T.edgeCentres => A p,
      G χ * ∑ s ∈ (Fintype.piFinset fun a =>
          st (T.sideLabels χ a 0) (T.sideLabels χ a 1) (T.sideLabels χ a 2)).filter
          (fun s => ∀ a b, T.mate a = some b → s a = s b),
        H (T.faceColouring χ s) =
    ∑ φ ∈ (Fintype.piFinset fun a => faceColours A st (T.sideCentre a)).filter
        (fun φ => (∀ a b, T.mate a = some b → φ a = φ b) ∧ (∀ t, SidesAgree fun j => φ (t, j)) ∧
          CentresAgree T φ),
      G (T.centreLabels φ) * H φ := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  have hinv : ∀ φ : Fin T.card × Fin 4 → (Fin 3 → J) × I₀, (∀ t, SidesAgree fun j => φ (t, j)) →
      CentresAgree T φ → T.faceColouring (T.centreLabels φ) (fun a => (φ a).2) = φ :=
    fun φ h₁ h₂ => funext fun a => Prod.ext (funext fun m =>
      (centreLabels_eq h₂ (Fin.strictMono_succAbove a.2
        (Fin.strictMono_succAbove m Fin.zero_lt_one)) _ rfl).trans (h₁ a.1 a.2 m).symm) rfl
  have hagree : ∀ (χ : T.edgeCentres → J) (s : Fin T.card × Fin 4 → I₀),
      CentresAgree T (T.faceColouring χ s) := fun χ s t t' a b a' b' hab hab' e =>
    ((T.faceColouring_pairLabel χ s t).2 a b hab).trans
      ((congrArg χ (Subtype.ext e)).trans ((T.faceColouring_pairLabel χ s t').2 a' b' hab').symm)
  have hlab : ∀ (χ : T.edgeCentres → J) (s : Fin T.card × Fin 4 → I₀),
      T.centreLabels (T.faceColouring χ s) = χ := fun χ s => funext fun p => by
    obtain ⟨t, a, b, hab, hp⟩ := T.mem_edgeCentres.1 p.2
    rw [centreLabels_eq (hagree χ s) hab p hp.symm, (T.faceColouring_pairLabel χ s t).2 a b hab]
    exact congrArg χ (Subtype.ext hp)
  refine Finset.sum_bij' (fun x _ => T.faceColouring x.1 x.2)
    (fun φ _ => ⟨T.centreLabels φ, fun a => (φ a).2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨χ, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at h ⊢
    exact ⟨fun a => mem_faceColours.2 ⟨fun m => h.1 ⟨_, T.sideCentre_mem a m⟩, h.2.1 a⟩,
      fun a b hab => Prod.ext (funext fun m =>
        congrArg χ (Subtype.ext (T.sideCentre_mate hab m))) (h.2.2 a b hab),
      fun t => (T.faceColouring_pairLabel χ s t).1, hagree χ s⟩
  · intro φ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at h ⊢
    have e := hinv φ h.2.2.1 h.2.2.2
    refine ⟨fun p => ?_, fun a => ?_, fun a b hab => congrArg Prod.snd (h.2.1 a b hab)⟩
    · obtain ⟨t, a, b, hab, hp⟩ := T.mem_edgeCentres.1 p.2
      obtain ⟨j, m, rfl, rfl⟩ := exists_side hab
      rw [centreLabels_eq h.2.2.2 hab p hp.symm, ← h.2.2.1 t j m, ← hp]
      exact (mem_faceColours.1 (h.1 (t, j))).1 m
    · have := (mem_faceColours.1 (h.1 a)).2
      rwa [← congrFun e a] at this
  · rintro ⟨χ, s⟩ _
    exact Sigma.ext (hlab χ s) HEq.rfl
  · intro φ h
    simp only [Finset.mem_filter] at h
    exact hinv φ h.2.2.1 h.2.2.2
  · rintro ⟨χ, s⟩ _
    rw [hlab χ s]

section Sum

variable {G : Type w'} [Group G] (ρ : PathDegree W G) {K : Type*} [Field K]
  (gp gn : TetWeights K J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → K)
  (c : K) [Nonempty J] [Nonempty I₀] (H : (Fin T.card × Fin 4 → (Fin 3 → J) × I₀) → K)

/-- **The state sum with a functional of the colours of the faces, by indices.** -/
theorem systemSumWith_eq_sum_labellings :
    systemSumWith ρ T gp gn col st d c (fun χ s => H (centreColour T χ s)) =
      c⁻¹ ^ T.vertexPoints.card *
      ∑ χ ∈ Fintype.piFinset (fun p : T.edgeCentres => col (colourDeg ρ T p)),
        (∏ p, d (χ p)) * ∑ s ∈ (Fintype.piFinset fun a =>
            st (T.sideLabels χ a 0) (T.sideLabels χ a 1) (T.sideLabels χ a 2)).filter
            (fun s => ∀ a b, T.mate a = some b → s a = s b),
          H (T.faceColouring χ s) *
            ∏ t, colourWeight gp gn (T.positive t) (fun j => T.faceColouring χ s (t, j)) := by
  refine congrArg (c⁻¹ ^ T.vertexPoints.card * ·) ?_
  refine (StateSum.assignSum_image (S := Finset.univ) (e := ((↑) : T.edgeCentres → W))
    Subtype.val_injective.injOn (by rw [Finset.univ_eq_attach, Finset.attach_image_val])
    (fun p => col (colourDeg ρ T p)) (fun _ _ => rfl) (fun _ => Classical.arbitrary J)
    (H := fun χ => (∏ p, d (χ p)) * ∑ s ∈ (Fintype.piFinset fun a =>
          st (T.sideLabels χ a 0) (T.sideLabels χ a 1) (T.sideLabels χ a 2)).filter
          (fun s => ∀ a b, T.mate a = some b → s a = s b),
        H (T.faceColouring χ s) *
          ∏ t, colourWeight gp gn (T.positive t) (fun j => T.faceColouring χ s (t, j)))
    fun χ _ _ => ?_).trans ?_
  · simp only [Finset.mem_univ, if_true]
    rw [Finset.prod_coe_sort T.edgeCentres fun p => d (χ p)]
    refine congrArg ((∏ p ∈ T.edgeCentres, d (χ p)) * ·) ?_
    have hlab : ∀ a, st (T.sideLabels (fun p : T.edgeCentres => χ p) a 0)
        (T.sideLabels (fun p : T.edgeCentres => χ p) a 1)
        (T.sideLabels (fun p : T.edgeCentres => χ p) a 2) =
          stateSet T st χ (T.faceCentre a.1 a.2) := fun a => (stateSet_faceCentre T st χ _ _).symm
    simp only [hlab]
    have hmem : ∀ a : Fin T.card × Fin 4, T.faceCentre a.1 a.2 ∈ T.faceCentres := fun a =>
      T.mem_faceCentres.2 ⟨_, _, rfl⟩
    have hex : ∀ x, x ∈ T.faceCentres → ∃ a : Fin T.card × Fin 4, T.faceCentre a.1 a.2 = x :=
      fun x hx => by
        obtain ⟨t, j, h⟩ := T.mem_faceCentres.1 hx
        exact ⟨(t, j), h⟩
    choose face hface using hex
    have hsame : ∀ s : Fin T.card × Fin 4 → I₀, (∀ a b, T.mate a = some b → s a = s b) →
        ∀ a, s (face _ (hmem a)) = s a := fun s hs a => by
      rcases T.eq_or_mate_of_faceCentre_eq (hface _ (hmem a)) with e | e
      · rw [e]
      · exact hs _ _ e
    refine Finset.sum_bij' (fun f _ a => f _ (hmem a)) (fun s _ x hx => s (face x hx))
      (fun f hf => ?_) (fun s hs => ?_) (fun f hf => ?_) (fun s hs => ?_) fun f hf => ?_
    · rw [Finset.mem_pi] at hf
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun a => hf _ _, fun a b h => ?_⟩
      congr 1
      exact T.cell_face a b h _
    · simp only [Finset.mem_filter, Fintype.mem_piFinset] at hs
      refine Finset.mem_pi.2 fun x hx => ?_
      have := hs.1 (face x hx)
      rwa [hface x hx] at this
    · funext x hx
      have hcongr : ∀ (y : W) (hy : y ∈ T.faceCentres), y = x → f y hy = f x hx := by
        rintro y hy rfl
        rfl
      exact hcongr _ _ (hface x hx)
    · simp only [Finset.mem_filter] at hs
      exact funext (hsame s hs.2)
    · refine congrArg₂ (· * ·) (congrArg H (funext fun a => ?_))
        (Finset.prod_congr rfl fun t _ => ?_)
      · simp only [centreColour, faceColouring, dif_pos (hmem a)]
        rfl
      · have hp := (T.faceColouring_pairLabel (fun p : T.edgeCentres => χ p)
          (fun a => f _ (hmem a)) t).2
        rw [colourWeight, hp 0 1 (by decide), hp 0 2 (by decide), hp 1 2 (by decide),
          hp 2 3 (by decide), hp 1 3 (by decide), hp 0 3 (by decide)]
        simp only [cellWeight, faceColouring, dif_pos (hmem (t, _)), ← cond_eq_ite]
  · simp only [Finset.mem_univ, if_true]

/-- **The state sum with a functional of the colours by the labels at some of the middles**: when
`e` lists the middles of the edges, the labels at the first ones are summed outside. -/
theorem systemSumWith_centreColour {ζ κ : Type*} [Fintype ζ] [Fintype κ] (e : ζ ⊕ κ → W)
    (he : Injective e) (hE : ∀ p, p ∈ T.edgeCentres ↔ ∃ x, e x = p) :
    systemSumWith ρ T gp gn col st d c (fun χ s => H (centreColour T χ s)) =
      c⁻¹ ^ T.vertexPoints.card *
      ∑ β ∈ Fintype.piFinset (fun z => col (colourDeg ρ T (e (.inl z)))), (∏ z, d (β z)) *
        ∑ φ ∈ (Fintype.piFinset fun a => faceColours
              (fixColours (e ∘ .inl) (fun p => col (colourDeg ρ T p)) β) st
              (T.sideCentre a)).filter
            (fun φ => (∀ a b, T.mate a = some b → φ a = φ b) ∧
              (∀ t, SidesAgree fun j => φ (t, j)) ∧ CentresAgree T φ),
          (∏ q, d (T.centreLabels φ ⟨e (.inr q), (hE _).2 ⟨_, rfl⟩⟩)) *
            (H φ * ∏ t, colourWeight gp gn (T.positive t) (fun j => φ (t, j))) := by
  rw [systemSumWith_eq_sum_labellings]
  refine congrArg (c⁻¹ ^ T.vertexPoints.card * ·) ?_
  rw [T.sum_piFinset_fix (e ∘ Sum.inl) (he.comp Sum.inl_injective)
    (fun z => (hE _).2 ⟨_, rfl⟩) fun p => col (colourDeg ρ T p)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← sum_labellings T _ st (fun χ => ∏ q, d (χ ⟨e (.inr q), (hE _).2 ⟨_, rfl⟩⟩))
    (fun φ => H φ * ∏ t, colourWeight gp gn (T.positive t) (fun j => φ (t, j))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ hχ => ?_
  rw [← mul_assoc]
  congr 1
  let E : ζ ⊕ κ ≃ T.edgeCentres := Equiv.ofBijective (fun x => ⟨e x, (hE _).2 ⟨x, rfl⟩⟩)
    ⟨fun x y h => he (congrArg Subtype.val h), fun p => by
      obtain ⟨x, hx⟩ := (hE _).1 p.2
      exact ⟨x, Subtype.ext hx⟩⟩
  rw [← E.prod_comp, Fintype.prod_sum_type]
  refine congrArg (· * _) (Finset.prod_congr rfl fun z _ => congrArg d ?_)
  have h := Fintype.mem_piFinset.1 hχ (E (.inl z))
  rwa [show ((E (.inl z) : T.edgeCentres) : W) = (e ∘ Sum.inl) z from rfl,
    fixColours_apply (he.comp Sum.inl_injective), Finset.mem_singleton] at h

end Sum

section Degree

variable {T} {G : Type w'} [Group G] (ρ : PathDegree W G)

/-- **The degree of a label on a side of a face**: when edges of free faces with one middle have
one degree, it is that of the side run backwards. -/
theorem colourDeg_sideCentre (hT : IsGluedOffRim T)
    (hρ : ∀ ⦃a b : Fin T.card × Fin 4⦄ ⦃m m' : Fin 3⦄, T.mate a = none → T.mate b = none →
      T.sideCentre a m = T.sideCentre b m' →
        ρ.deg (T.edge a.1 (a.2.succAbove (m.succAbove 0)) (a.2.succAbove (m.succAbove 1))) =
          ρ.deg (T.edge b.1 (b.2.succAbove (m'.succAbove 0)) (b.2.succAbove (m'.succAbove 1))))
    (a : Fin T.card × Fin 4) (m : Fin 3) :
    colourDeg ρ T (T.sideCentre a m) =
      ρ.deg (T.edge a.1 (a.2.succAbove (m.succAbove 1)) (a.2.succAbove (m.succAbove 0))) := by
  set t := a.1
  set p := a.2.succAbove (m.succAbove 0)
  set q := a.2.succAbove (m.succAbove 1)
  have hpq : p < q := Fin.strictMono_succAbove a.2 (Fin.strictMono_succAbove m Fin.zero_lt_one)
  have reach : ∀ {t : Fin T.card} {a b : Fin 4}, a < b → ReachesRim T (t, edgeMiddle a b) →
      ∃ (f : Fin T.card × Fin 4) (m : Fin 3), T.mate f = none ∧
        T.sideCentre f m = T.edgeCentre t a b ∧
        ρ.deg (T.edge f.1 (f.2.succAbove (m.succAbove 0)) (f.2.succAbove (m.succAbove 1))) =
          ρ.deg (T.edge t a b) := fun {t a b} hab h => by
    obtain ⟨⟨t', y⟩, hy, j, hj, hfree⟩ := h
    obtain ⟨a', b', hab', rfl : y = _, hl⟩ : ρ.deg (T.edge t a b) ∈ ρ.degreesAt T (t', y) :=
      ρ.degreesAt_eqvGen hy ▸ ⟨a, b, hab, rfl, rfl⟩
    obtain ⟨m, ea, eb, e⟩ := exists_side_of_eq_zero (T := T) (t := t') hab' hj
    refine ⟨(t', j), m, hfree, e.trans (TetraSystem.eq_of_eqvGen_cell hy).symm, ?_⟩
    rw [hl]
    show ρ.deg (T.edge t' (j.succAbove _) (j.succAbove _)) = _
    rw [ea, eb]
  have h : ∃ t' a' b', a' < b' ∧ T.edgeCentre t' a' b' = T.sideCentre a m :=
    ⟨t, p, q, hpq, rfl⟩
  rw [colourDeg, PathDegree.centreValue, dif_pos h, id]
  refine Eq.trans (congrArg (·⁻¹) ?_)
    (inv_eq_of_mul_eq_one_right (a := ρ.deg (T.edge t p q))
      (by rw [← ρ.deg_edge_trans, ρ.deg_edge_self]))
  obtain ⟨hab', he⟩ := h.choose_spec.choose_spec.choose_spec
  rcases hT (h.choose, edgeMiddle h.choose_spec.choose h.choose_spec.choose_spec.choose)
    (t, edgeMiddle p q) he with hg | ⟨hx, hx'⟩
  · obtain ⟨a'', b'', h'', he'', hd⟩ :=
      (ρ.degreesAt_eqvGen hg ▸ ⟨_, _, hab', rfl, rfl⟩ :
        ρ.deg (T.edge h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose) ∈
          ρ.degreesAt T (t, edgeMiddle p q))
    obtain ⟨rfl, rfl⟩ := edgeMiddle_injective hpq h'' he''
    exact hd
  · obtain ⟨f, n, hf, ef, df⟩ := reach hab' hx
    obtain ⟨f', n', hf', ef', df'⟩ := reach hpq hx'
    rw [← df, ← df']
    exact hρ hf hf' (ef.trans (he.trans ef'.symm))

end Degree

end FieldTheoryResults.RimSystem

end
