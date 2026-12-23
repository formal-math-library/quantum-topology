/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemSum

/-!
# Labellings of a glued system as colourings of its faces

A labelling of the classes of edges of a glued system with a state on every pair of glued faces is
the same as a colour on every face, the labels of its three sides and a state, which is the same
on glued faces and gives one label to every edge of a tetrahedron.

## Main definitions

* `DefectTQFT.TetraSystem.pairLabel`, `SidesAgree`: the labels of the edges from those of faces.
* `DefectTQFT.TetraSystem.colourWeight`: the weight of a tetrahedron of coloured faces.
* `DefectTQFT.TetraSystem.sideCentre`: the middle of a side of a face.
* `DefectTQFT.TetraSystem.faceColours`: the colours allowed at a face.

## Main results

* `DefectTQFT.TetraSystem.sum_labellings`: the two sums agree.
* `DefectTQFT.TetraSystem.sum_piFinset_fix`: a sum by the labels at some of the classes.
* `DefectTQFT.SurgeryHQFT.systemSum_eq_sum_colourings`: the state sum by the labels at some of
  the classes and colourings of the faces.
-/

open Function Set
open StateSum (TetWeights)

noncomputable section

namespace DefectTQFT.TetraSystem

section Simplex

variable {J I₀ k : Type*}

/-- The label of an edge of a tetrahedron, read on one of its faces: the edge `a b` is a side of
the faces opposite its other two corners. -/
def pairLabel (F : Fin 4 → (Fin 3 → J) × I₀) (a b : Fin 4) : J :=
  ![![(F 3).1 2, (F 3).1 2, (F 3).1 1, (F 1).1 1], ![(F 3).1 2, (F 3).1 2, (F 3).1 0, (F 0).1 1],
    ![(F 3).1 1, (F 3).1 0, (F 3).1 0, (F 0).1 0],
    ![(F 1).1 1, (F 0).1 1, (F 0).1 0, (F 0).1 0]] a b

theorem pairLabel_comm (F : Fin 4 → (Fin 3 → J) × I₀) {a b : Fin 4} (h : a ≠ b) :
    pairLabel F a b = pairLabel F b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The four faces of a tetrahedron give every edge one label. -/
def SidesAgree (F : Fin 4 → (Fin 3 → J) × I₀) : Prop :=
  ∀ j m, (F j).1 m = pairLabel F (j.succAbove (m.succAbove 0)) (j.succAbove (m.succAbove 1))

/-- Faces with the labels of the edges agree, and the labels read on them are those. -/
theorem pairLabel_of_sides {F : Fin 4 → (Fin 3 → J) × I₀} (e : Fin 4 → Fin 4 → J)
    (h : ∀ j m, (F j).1 m = e (j.succAbove (m.succAbove 0)) (j.succAbove (m.succAbove 1))) :
    SidesAgree F ∧ ∀ a b, a < b → pairLabel F a b = e a b := by
  have key : ∀ a b, a < b → pairLabel F a b = e a b := fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first
        | exact absurd hab (by decide)
        | exact h _ _
  exact ⟨fun j m => (h j m).trans (key _ _ ((Fin.strictMono_succAbove j)
    (Fin.strictMono_succAbove m Fin.zero_lt_one))).symm, key⟩

variable [CommRing k] (gp gn : J → J → J → J → J → J → I₀ → I₀ → I₀ → I₀ → k)

/-- The weight of a tetrahedron with coloured faces, `gp` for a positive one. -/
def colourWeight (σ : Bool) (F : Fin 4 → (Fin 3 → J) × I₀) : k :=
  (bif σ then gp else gn) (pairLabel F 0 1) (pairLabel F 0 2) (pairLabel F 1 2) (pairLabel F 2 3)
    (pairLabel F 1 3) (pairLabel F 0 3) (F 0).2 (F 1).2 (F 2).2 (F 3).2

end Simplex

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B) {J I₀ : Type*}

open scoped Classical in
/-- Sets of labels with those at the points `c z` cut down to the labels `β z`. -/
def fixColours {ζ : Type*} (c : ζ → W) (A : W → Finset J) (β : ζ → J) (p : W) : Finset J :=
  if h : ∃ z, c z = p then {β h.choose} else A p

omit [TopologicalSpace W] in
theorem fixColours_apply {ζ : Type*} {c : ζ → W} (hc : Injective c) (A : W → Finset J)
    (β : ζ → J) (z : ζ) : fixColours c A β (c z) = {β z} := by
  have h : ∃ z', c z' = c z := ⟨z, rfl⟩
  rw [fixColours, dif_pos h, hc h.choose_spec]

omit [TopologicalSpace W] in
theorem fixColours_of_notMem {ζ : Type*} {c : ζ → W} (A : W → Finset J) (β : ζ → J) {p : W}
    (hp : ∀ z, c z ≠ p) : fixColours c A β p = A p :=
  dif_neg fun ⟨z, hz⟩ => hp z hz

/-- The middle of the side opposite the corner `m` of a face. -/
def sideCentre (a : Fin T.card × Fin 4) (m : Fin 3) : W :=
  T.edgeCentre a.1 (a.2.succAbove (m.succAbove 0)) (a.2.succAbove (m.succAbove 1))

theorem sideCentre_mem (a : Fin T.card × Fin 4) (m : Fin 3) :
    T.sideCentre a m ∈ T.edgeCentres :=
  T.mem_edgeCentres.2 ⟨_, _, _,
    Fin.strictMono_succAbove a.2 (Fin.strictMono_succAbove m Fin.zero_lt_one), rfl⟩

theorem sideCentre_mate {a b : Fin T.card × Fin 4} (h : T.mate a = some b) (m : Fin 3) :
    T.sideCentre a m = T.sideCentre b m := by
  simp only [sideCentre, edgeCentre, ← map_edgeMiddle]
  exact T.cell_face a b h _

/-- Every edge of a tetrahedron is a side of a face. -/
theorem exists_side {a b : Fin 4} (hab : a < b) :
    ∃ (j : Fin 4) (m : Fin 3),
      j.succAbove (m.succAbove 0) = a ∧ j.succAbove (m.succAbove 1) = b := by
  revert hab
  revert a b
  decide

open scoped Classical in
/-- The colours allowed at a face: labels of the sides in the sets at their middles, and a state
of these labels. -/
def faceColours (A : W → Finset J) (st : J → J → J → Finset I₀) (c : Fin 3 → W) :
    Finset ((Fin 3 → J) × I₀) :=
  (Fintype.piFinset fun m => A (c m)).biUnion fun l => (st (l 0) (l 1) (l 2)).image (Prod.mk l)

omit [TopologicalSpace W] in
theorem mem_faceColours {A : W → Finset J} {st : J → J → J → Finset I₀} {c : Fin 3 → W}
    {x : (Fin 3 → J) × I₀} :
    x ∈ faceColours A st c ↔ (∀ m, x.1 m ∈ A (c m)) ∧ x.2 ∈ st (x.1 0) (x.1 1) (x.1 2) := by
  classical
  simp only [faceColours, Finset.mem_biUnion, Finset.mem_image, Fintype.mem_piFinset]
  exact ⟨fun ⟨l, hl, s, hs, e⟩ => e ▸ ⟨hl, hs⟩, fun ⟨hl, hs⟩ => ⟨x.1, hl, x.2, hs, rfl⟩⟩

/-- The labels of the sides of a face of a labelling of the classes of edges. -/
def sideLabels (χ : T.edgeCentres → J) (a : Fin T.card × Fin 4) (m : Fin 3) : J :=
  χ ⟨_, T.sideCentre_mem a m⟩

/-- The colours of the faces of a labelling with states. -/
def faceColouring (χ : T.edgeCentres → J) (s : Fin T.card × Fin 4 → I₀)
    (a : Fin T.card × Fin 4) : (Fin 3 → J) × I₀ :=
  (T.sideLabels χ a, s a)

theorem faceColouring_pairLabel (χ : T.edgeCentres → J) (s : Fin T.card × Fin 4 → I₀)
    (t : Fin T.card) :
    SidesAgree (fun j => T.faceColouring χ s (t, j)) ∧ ∀ a b (hab : a < b),
      pairLabel (fun j => T.faceColouring χ s (t, j)) a b =
        χ ⟨T.edgeCentre t a b, T.mem_edgeCentres.2 ⟨t, a, b, hab, rfl⟩⟩ := by
  let e : Fin 4 → Fin 4 → J := fun a b =>
    if h : a < b then χ ⟨T.edgeCentre t a b, T.mem_edgeCentres.2 ⟨t, a, b, h, rfl⟩⟩
    else T.sideLabels χ (t, 0) 0
  obtain ⟨h₁, h₂⟩ := pairLabel_of_sides (F := fun j => T.faceColouring χ s (t, j)) e fun j m => by
    simp only [e]
    rw [dif_pos (Fin.strictMono_succAbove j (Fin.strictMono_succAbove m Fin.zero_lt_one))]
    rfl
  exact ⟨h₁, fun a b hab => (h₂ a b hab).trans (dif_pos hab)⟩

section Classes

variable (φ : Fin T.card × Fin 4 → (Fin 3 → J) × I₀)

/-- The label of an edge through a point, from the colours of the faces. -/
def labelsAt (x : Fin T.card × stdSimplex ℝ (Fin 4)) : Set J :=
  {l | ∃ a b, a < b ∧ x.2 = edgeMiddle a b ∧ l = pairLabel (fun j => φ (x.1, j)) a b}

variable {φ} (hφ : ∀ a b, T.mate a = some b → φ a = φ b)
  (hag : ∀ t, SidesAgree fun j => φ (t, j))

include hφ hag in
theorem labelsAt_glue {x x' : Fin T.card × stdSimplex ℝ (Fin 4)} (h : T.Glue x x') :
    T.labelsAt φ x ⊆ T.labelsAt φ x' := by
  obtain ⟨t, y⟩ := x
  obtain ⟨t', y'⟩ := x'
  obtain ⟨j, j', q, hm, hx, hx'⟩ := h
  rintro l ⟨a, b, hab, he, rfl⟩
  simp only at hm hx hx' he ⊢
  subst hx hx'
  have hj : ∀ i, i = a ∨ i = b → i ≠ j := by
    rintro i hi rfl
    have h0 := (stdSimplex.map_succAbove_apply_self i q).symm.trans (DFunLike.congr_fun he i)
    rw [edgeMiddle_apply hab.ne, if_pos hi] at h0
    norm_num at h0
  obtain ⟨a₀, rfl⟩ := Fin.exists_succAbove_eq (hj a (Or.inl rfl))
  obtain ⟨b₀, rfl⟩ := Fin.exists_succAbove_eq (hj b (Or.inr rfl))
  have hlt : a₀ < b₀ := (Fin.strictMono_succAbove j).lt_iff_lt.1 hab
  obtain ⟨m, rfl, rfl⟩ := (show ∀ a b : Fin 3, a < b → ∃ m : Fin 3,
      m.succAbove 0 = a ∧ m.succAbove 1 = b by decide) a₀ b₀ hlt
  have hq : q = edgeMiddle (m.succAbove 0) (m.succAbove 1) := by
    ext i
    have := DFunLike.congr_fun (he.trans (map_edgeMiddle _ _ _).symm) (j.succAbove i)
    exact (stdSimplex.map_succAbove_apply _ _ i).symm.trans
      (this.trans (stdSimplex.map_succAbove_apply _ _ i))
  refine ⟨_, _, Fin.strictMono_succAbove j' hlt, by rw [hq, map_edgeMiddle], ?_⟩
  exact (hag t j m).symm.trans ((congrArg (fun x => x.1 m) (hφ _ _ hm)).trans (hag t' j' m))

include hφ hag in
/-- **In a glued system the colours give every class of edges one label.** -/
theorem pairLabel_eq_of_edgeCentre_eq (hT : T.IsGlued) {t t' : Fin T.card} {a b a' b' : Fin 4}
    (hab : a < b) (hab' : a' < b') (e : T.edgeCentre t a b = T.edgeCentre t' a' b') :
    pairLabel (fun j => φ (t, j)) a b = pairLabel (fun j => φ (t', j)) a' b' := by
  have key : ∀ {x x'}, Relation.EqvGen T.Glue x x' → T.labelsAt φ x = T.labelsAt φ x' := by
    intro x x' h
    induction h with
    | rel x x' hxx' =>
      refine (T.labelsAt_glue hφ hag hxx').antisymm (T.labelsAt_glue hφ hag ?_)
      obtain ⟨j, j', q, hm, hx, hx'⟩ := hxx'
      exact ⟨j', j, q, T.mate_symm _ _ hm, hx', hx⟩
    | refl x => rfl
    | symm x x' _ ih => exact ih.symm
    | trans x x' x'' _ _ ih ih' => exact ih.trans ih'
  obtain ⟨a'', b'', h'', he'', hl⟩ : pairLabel (fun j => φ (t, j)) a b ∈
      T.labelsAt φ (t', edgeMiddle a' b') :=
    key (hT (t, edgeMiddle a b) (t', edgeMiddle a' b') e) ▸ ⟨a, b, hab, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := edgeMiddle_injective hab' h'' he''
  exact hl

/-- The labels of the classes of edges of a colouring of the faces. -/
def centreLabels (φ : Fin T.card × Fin 4 → (Fin 3 → J) × I₀) (p : T.edgeCentres) : J :=
  let h := T.mem_edgeCentres.1 p.2
  pairLabel (fun j => φ (h.choose, j)) h.choose_spec.choose h.choose_spec.choose_spec.choose

include hφ hag in
theorem centreLabels_eq (hT : T.IsGlued) (t : Fin T.card) {a b : Fin 4} (hab : a < b)
    (p : T.edgeCentres) (hp : (p : W) = T.edgeCentre t a b) :
    T.centreLabels φ p = pairLabel (fun j => φ (t, j)) a b := by
  obtain ⟨hlt, he⟩ := (T.mem_edgeCentres.1 p.2).choose_spec.choose_spec.choose_spec
  exact T.pairLabel_eq_of_edgeCentre_eq hφ hag hT hlt hab (he.trans hp)

end Classes

variable {k : Type*} [CommRing k]

open scoped Classical in
/-- **A sum over labels of the classes of edges and states of the pairs of glued faces is a sum
over the colours of the faces** that agree on glued faces and in every tetrahedron. -/
theorem sum_labellings (hT : T.IsGlued) (A : W → Finset J) (st : J → J → J → Finset I₀)
    (G : (T.edgeCentres → J) → k) (w : Fin T.card → (Fin 4 → (Fin 3 → J) × I₀) → k) :
    ∑ χ ∈ Fintype.piFinset fun p : T.edgeCentres => A p,
      G χ * ∑ s ∈ (Fintype.piFinset fun a =>
          st (T.sideLabels χ a 0) (T.sideLabels χ a 1) (T.sideLabels χ a 2)).filter
          (fun s => ∀ a b, T.mate a = some b → s a = s b),
        ∏ t, w t (fun j => T.faceColouring χ s (t, j)) =
    ∑ φ ∈ (Fintype.piFinset fun a => faceColours A st (T.sideCentre a)).filter
        (fun φ => (∀ a b, T.mate a = some b → φ a = φ b) ∧ ∀ t, SidesAgree fun j => φ (t, j)),
      G (T.centreLabels φ) * ∏ t, w t (fun j => φ (t, j)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  have hinv : ∀ φ : Fin T.card × Fin 4 → (Fin 3 → J) × I₀,
      (∀ a b, T.mate a = some b → φ a = φ b) → (∀ t, SidesAgree fun j => φ (t, j)) →
      T.faceColouring (T.centreLabels φ) (fun a => (φ a).2) = φ := fun φ h₁ h₂ =>
    funext fun a => Prod.ext (funext fun m =>
      (T.centreLabels_eq h₁ h₂ hT a.1
        (Fin.strictMono_succAbove a.2 (Fin.strictMono_succAbove m Fin.zero_lt_one)) _ rfl).trans
          (h₂ a.1 a.2 m).symm) rfl
  have hmate : ∀ (χ : T.edgeCentres → J) (s : Fin T.card × Fin 4 → I₀),
      (∀ a b, T.mate a = some b → s a = s b) →
      ∀ a b, T.mate a = some b → T.faceColouring χ s a = T.faceColouring χ s b :=
    fun χ s hs a b hab => Prod.ext (funext fun m =>
      congrArg χ (Subtype.ext (T.sideCentre_mate hab m))) (hs a b hab)
  have hlab : ∀ (χ : T.edgeCentres → J) (s : Fin T.card × Fin 4 → I₀),
      (∀ a b, T.mate a = some b → s a = s b) →
      T.centreLabels (T.faceColouring χ s) = χ := fun χ s hs => funext fun p => by
    obtain ⟨t, a, b, hab, hp⟩ := T.mem_edgeCentres.1 p.2
    rw [T.centreLabels_eq (hmate χ s hs) (fun t => (T.faceColouring_pairLabel χ s t).1) hT t hab p
      hp.symm, (T.faceColouring_pairLabel χ s t).2 a b hab]
    exact congrArg χ (Subtype.ext hp)
  refine Finset.sum_bij' (fun x _ => T.faceColouring x.1 x.2)
    (fun φ _ => ⟨T.centreLabels φ, fun a => (φ a).2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨χ, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at h ⊢
    exact ⟨fun a => mem_faceColours.2 ⟨fun m => h.1 ⟨_, T.sideCentre_mem a m⟩, h.2.1 a⟩,
      hmate χ s h.2.2, fun t => (T.faceColouring_pairLabel χ s t).1⟩
  · intro φ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at h ⊢
    have e := hinv φ h.2.1 h.2.2
    refine ⟨fun p => ?_, fun a => ?_, fun a b hab => congrArg Prod.snd (h.2.1 a b hab)⟩
    · obtain ⟨t, a, b, hab, hp⟩ := T.mem_edgeCentres.1 p.2
      obtain ⟨j, m, rfl, rfl⟩ := exists_side hab
      rw [T.centreLabels_eq h.2.1 h.2.2 hT t hab p hp.symm, ← h.2.2 t j m, ← hp]
      exact (mem_faceColours.1 (h.1 (t, j))).1 m
    · have := (mem_faceColours.1 (h.1 a)).2
      rwa [← congrFun e a] at this
  · rintro ⟨χ, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at h
    exact Sigma.ext (hlab χ s h.2.2) HEq.rfl
  · intro φ h
    simp only [Finset.mem_filter] at h
    exact hinv φ h.2.1 h.2.2
  · rintro ⟨χ, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at h
    rw [hlab χ s h.2.2]

open scoped Classical in
/-- A sum over labels of the classes is a sum over the labels at some of them and over the labels
with these. -/
theorem sum_piFinset_fix {ζ : Type*} [Fintype ζ] (c : ζ → W) (hc : Injective c)
    (hmem : ∀ z, c z ∈ T.edgeCentres) (A : W → Finset J) (H : (T.edgeCentres → J) → k) :
    ∑ χ ∈ Fintype.piFinset (fun p : T.edgeCentres => A p), H χ =
      ∑ β ∈ Fintype.piFinset (fun z => A (c z)),
        ∑ χ ∈ Fintype.piFinset (fun p : T.edgeCentres => fixColours c A β p), H χ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun χ z => χ ⟨c z, hmem z⟩)
    fun χ hχ => Fintype.mem_piFinset.2 fun z => Fintype.mem_piFinset.1 hχ ⟨c z, hmem z⟩]
  refine Finset.sum_congr rfl fun β hβ => Finset.sum_congr ?_ fun _ _ => rfl
  ext χ
  simp only [Finset.mem_filter, Fintype.mem_piFinset, fixColours]
  constructor
  · rintro ⟨h, rfl⟩ ⟨p, hp⟩
    split_ifs with hz
    · exact Finset.mem_singleton.2 (congrArg χ (Subtype.ext hz.choose_spec.symm))
    · exact h ⟨p, hp⟩
  · intro h
    have key : ∀ z, χ ⟨c z, hmem z⟩ = β z := fun z => by
      have hz : ∃ z', c z' = ((⟨c z, hmem z⟩ : T.edgeCentres) : W) := ⟨z, rfl⟩
      have h' := h ⟨c z, hmem z⟩
      rw [dif_pos hz, Finset.mem_singleton] at h'
      exact h'.trans (congrArg β (hc hz.choose_spec))
    refine ⟨fun p => ?_, funext key⟩
    have h' := h p
    split_ifs at h' with hz
    · rw [Finset.mem_singleton] at h'
      exact h' ▸ (congrArg A hz.choose_spec ▸ Fintype.mem_piFinset.1 hβ hz.choose)
    · exact h'

end DefectTQFT.TetraSystem

namespace DefectTQFT.SurgeryHQFT

open TetraSystem

universe w'

variable {W : Type} [TopologicalSpace W] {B : Set W} {G : Type w'} [Group G]
  (ρ : PathDegree W G) (T : TetraSystem W B) {k : Type*} [Field k] {J I₀ : Type*}
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k)
  (c : k)

open scoped Classical in
/-- Labels of the edges and states of the faces by indices. -/
theorem systemSum_eq_sum_labellings [Nonempty J] [Nonempty I₀] :
    systemSum ρ T gp gn col st d c = c⁻¹ ^ T.vertexPoints.card *
      ∑ χ ∈ Fintype.piFinset (fun p : T.edgeCentres => col (colourDeg ρ T p)),
        (∏ p, d (χ p)) * ∑ s ∈ (Fintype.piFinset fun a =>
            st (T.sideLabels χ a 0) (T.sideLabels χ a 1) (T.sideLabels χ a 2)).filter
            (fun s => ∀ a b, T.mate a = some b → s a = s b),
          ∏ t, colourWeight gp gn (T.positive t) (fun j => T.faceColouring χ s (t, j)) := by
  refine congrArg (c⁻¹ ^ T.vertexPoints.card * ·) ?_
  refine (StateSum.assignSum_image (S := Finset.univ) (e := ((↑) : T.edgeCentres → W))
    Subtype.val_injective.injOn (by rw [Finset.univ_eq_attach, Finset.attach_image_val])
    (fun p => col (colourDeg ρ T p)) (fun _ _ => rfl) (fun _ => Classical.arbitrary J)
    (H := fun χ => (∏ p, d (χ p)) * ∑ s ∈ (Fintype.piFinset fun a =>
          st (T.sideLabels χ a 0) (T.sideLabels χ a 1) (T.sideLabels χ a 2)).filter
          (fun s => ∀ a b, T.mate a = some b → s a = s b),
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
    have hmate : ∀ a b, T.mate a = some b → T.faceCentre a.1 a.2 = T.faceCentre b.1 b.2 :=
      fun a b h => T.cell_face a b h _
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
      exact hmate a b h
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
    · refine Finset.prod_congr rfl fun t _ => ?_
      have hp := (T.faceColouring_pairLabel (fun p : T.edgeCentres => χ p)
        (fun a => f _ (hmem a)) t).2
      rw [colourWeight, hp 0 1 (by decide), hp 0 2 (by decide), hp 1 2 (by decide),
        hp 2 3 (by decide), hp 1 3 (by decide), hp 0 3 (by decide)]
      simp only [cellWeight, faceColouring, dif_pos (hmem (t, _)), ← cond_eq_ite]
  · simp only [Finset.mem_univ, if_true]

open scoped Classical in
/-- **The state sum by the labels at some of the classes and colourings of the faces**: when
`e` lists the classes of edges, the labels at the first ones are summed outside. -/
theorem systemSum_eq_sum_colourings [Nonempty J] [Nonempty I₀] (hT : T.IsGlued) {ζ κ : Type*}
    [Fintype ζ] [Fintype κ] (e : ζ ⊕ κ → W) (he : Injective e)
    (hE : ∀ p, p ∈ T.edgeCentres ↔ ∃ x, e x = p) :
    systemSum ρ T gp gn col st d c = c⁻¹ ^ T.vertexPoints.card *
      ∑ β ∈ Fintype.piFinset (fun z => col (colourDeg ρ T (e (.inl z)))), (∏ z, d (β z)) *
        ∑ φ ∈ (Fintype.piFinset fun a => faceColours
              (fixColours (e ∘ .inl) (fun p => col (colourDeg ρ T p)) β) st
              (T.sideCentre a)).filter
            (fun φ => (∀ a b, T.mate a = some b → φ a = φ b) ∧
              ∀ t, SidesAgree fun j => φ (t, j)),
          (∏ q, d (T.centreLabels φ ⟨e (.inr q), (hE _).2 ⟨_, rfl⟩⟩)) *
            ∏ t, colourWeight gp gn (T.positive t) (fun j => φ (t, j)) := by
  rw [systemSum_eq_sum_labellings]
  refine congrArg (c⁻¹ ^ T.vertexPoints.card * ·) ?_
  rw [T.sum_piFinset_fix (e ∘ Sum.inl) (he.comp Sum.inl_injective)
    (fun z => (hE _).2 ⟨_, rfl⟩) fun p => col (colourDeg ρ T p)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← T.sum_labellings hT _ st
    (fun χ => ∏ q, d (χ ⟨e (.inr q), (hE _).2 ⟨_, rfl⟩⟩))
    fun t F => colourWeight gp gn (T.positive t) F, Finset.mul_sum]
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

end DefectTQFT.SurgeryHQFT

end
