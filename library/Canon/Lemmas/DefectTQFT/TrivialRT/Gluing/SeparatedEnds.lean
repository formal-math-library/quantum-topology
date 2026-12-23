/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.GlueExponent
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Parts

/-!
# Separated parts and their ends

If two parts of a complex have no vertex in common, what lies in one of them sees only that part:
the ends there, the weights, the exponents of the insertions and the sheets around the lines.

## Main definitions

* `DefectTQFT.IsSeparated A B K`: the complex `K` consists of `A` and `B` without common vertex.
* `DefectTQFT.IsEndPart A O J f σ`: the part `J` of the end `O` is what `f` sends into `A`.

## Main results

* `DefectTQFT.IsSeparated.simplexWeight_eq`, `DefectTQFT.IsSeparated.triangleExponent_eq`: the
  weights and exponents in a part are its own.
* `DefectTQFT.IsSplitComplex.Extends.turn_end`: the numberings at the end of a part.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k]

/-- The complex `K` consists of the parts `A` and `B`, which have no vertex in common. -/
structure IsSeparated (A B K : StratifiedComplex (trivialRTLabel k) 0) : Prop
    extends IsSplitComplex A B K where
  disjoint : Disjoint A.vertices B.vertices

/-- The part `J` of the end `O`, carried by `σ`, consists of what `f` sends into `A`. -/
structure IsEndPart (A : StratifiedComplex (trivialRTLabel k) 0)
    (O J : StratifiedComplex (trivialRTLabel k) 1) (f σ : ℕ → ℕ) : Prop where
  part : IsPartAlong J O σ
  mem : ∀ v ∈ J.vertices, f (σ v) ∈ A.vertices
  cover : ∀ s ∈ O.faces, s.image f ∈ A.faces → ∃ t ∈ J.faces, t.image σ = s

namespace IsSeparated

variable {A B K : StratifiedComplex (trivialRTLabel k) 0}

theorem symm (h : IsSeparated A B K) : IsSeparated B A K :=
  ⟨h.toIsSplitComplex.symm, h.disjoint.symm⟩

variable (h : IsSeparated A B K)

include h in
theorem notMem {s : Finset ℕ} (hs : s ∈ A.faces) : s ∉ B.faces := fun hB => by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  exact Set.disjoint_left.1 h.disjoint (mem_vertices_of_mem hs hv) (mem_vertices_of_mem hB hv)

/-- The edges inside surfaces are those of the two parts. -/
theorem edgePair_bijective :
    Function.Bijective
      (Sum.elim h.toIsSplitComplex.edgePair h.symm.toIsSplitComplex.edgePair) := by
  refine ⟨Function.Injective.sumElim h.toIsSplitComplex.edgePair_injective
    h.symm.toIsSplitComplex.edgePair_injective fun q q' he => ?_, fun q => ?_⟩
  · exact absurd (h.toIsSplitComplex.surfaceCell_bijective.1 (a₁ := .inl q.1.1) (a₂ := .inr q'.1.1)
      (congrArg (fun r : SameStrata.EdgePair K => r.1.1) he)) (by simp)
  · obtain ⟨⟨t, t', e⟩, hc, ht, ht', ⟨σ, hσ⟩, hlt⟩ := q
    have hne : e.Nonempty := card_pos.1 (lt_of_lt_of_eq two_pos hc.symm)
    have hmixed : ∀ (x : SurfaceCell A) (y : SurfaceCell B), e ⊆ x.cell → e ⊆ y.cell → False :=
      fun x y hx hy => h.notMem (A.isSome_of_subset x.mem_faces hx hne)
        (B.isSome_of_subset y.mem_faces hy hne)
    obtain ⟨x | x, rfl⟩ := h.toIsSplitComplex.surfaceCell_bijective.2 t <;>
      obtain ⟨y | y, rfl⟩ := h.toIsSplitComplex.surfaceCell_bijective.2 t'
    · exact ⟨.inl ⟨(x, y, e), hc, ht, ht', ⟨σ, (h.sub_left.label_eq _
        (A.isSome_of_subset x.mem_faces ht hne)).symm.trans hσ⟩, hlt⟩, rfl⟩
    · exact (hmixed x y ht ht').elim
    · exact (hmixed y x ht' ht).elim
    · exact ⟨.inr ⟨(x, y, e), hc, ht, ht', ⟨σ, (h.sub_right.label_eq _
        (B.isSome_of_subset x.mem_faces ht hne)).symm.trans hσ⟩, hlt⟩, rfl⟩

end IsSeparated

variable {A B K : StratifiedComplex (trivialRTLabel k) 0}
  {M N MA NA : StratifiedComplex (trivialRTLabel k) 1} {fi fo σ τ : ℕ → ℕ}

/-- A simplex of a part is at an end if it is at the part of that end. -/
theorem IsEndPart.mem_image_iff (he : IsEndPart A M MA fi σ) {s : Finset ℕ} (hs : s ∈ A.faces) :
    s ∈ (·.image fi) '' M.faces ↔ s ∈ (·.image (fi ∘ σ)) '' MA.faces := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨t, ht, rfl⟩ := he.cover r hr hs
    exact ⟨t, ht, (image_image).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.image σ, mem_faces.2 (by rw [he.part.label_image t ht]; exact ht), image_image⟩

/-- The image of a simplex of a part of an end is in the part of the complex. -/
theorem IsEndPart.mem_vertices (he : IsEndPart A M MA fi σ) {s : Finset ℕ} (hs : s ∈ MA.faces)
    {v : ℕ} (hv : v ∈ (s.image σ).image fi) : v ∈ A.vertices := by
  rw [image_image] at hv
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
  exact he.mem w (mem_vertices_of_mem hs hw)

/-- The weight of a simplex of a part is its weight there. -/
theorem IsSeparated.simplexWeight_eq (hM : IsEndPart A M MA fi σ) (hN : IsEndPart A N NA fo τ)
    {s : Finset ℕ} (hs : s ∈ A.faces) :
    simplexWeight M N fi fo s = simplexWeight MA NA (fi ∘ σ) (fo ∘ τ) s := by
  classical
  exact if_congr (or_congr (hM.mem_image_iff hs) (hN.mem_image_iff hs)) rfl rfl

/-- The exponents of the insertion at the triangles of a part are its own. -/
theorem IsSeparated.triangleExponent_eq (h : IsSeparated A B K) (hM : IsEndPart A M MA fi σ)
    (hN : IsEndPart A N NA fo τ) {c : GraphChoices K} {cA : GraphChoices A}
    {cB : GraphChoices B}
    (hcA : ∀ z, c.anchor (h.toIsSplitComplex.surfaceVertex z) =
      h.toIsSplitComplex.surfaceCell (cA.anchor z))
    (hcB : ∀ z, c.anchor (h.symm.toIsSplitComplex.surfaceVertex z) =
      h.symm.toIsSplitComplex.surfaceCell (cB.anchor z))
    (t : SurfaceCell A) :
    c.triangleExponent M N fi fo (h.toIsSplitComplex.surfaceCell t) =
      cA.triangleExponent MA NA (fi ∘ σ) (fo ∘ τ) t := by
  classical
  have := Fintype.ofFinite (SurfaceVertex K)
  let zA : ∀ z : SurfaceVertex K, {z.1.1} ∈ A.faces → SurfaceVertex A := fun z hz =>
    ⟨z.1, (h.sub_left.label_eq _ hz).symm.trans z.2⟩
  rw [h.toIsSplitComplex.triangleExponent_eq MA NA (fi ∘ σ) (fo ∘ τ) cA t zA fun _ _ => rfl,
    triangleExponent, finsum_eq_sum_of_fintype]
  refine congrArg ((2 : ℤ) + ·) (sum_congr rfl fun z _ => ?_)
  by_cases hz : {z.1.1} ∈ A.faces
  · refine Eq.trans ?_ (dif_pos hz).symm
    rw [← hcA (zA z hz), IsSeparated.simplexWeight_eq hM hN hz]
    rfl
  · refine Eq.trans ?_ (dif_neg hz).symm
    refine if_neg fun he => ?_
    have hzB : {z.1.1} ∈ B.faces :=
      (h.cover (mem_faces.2 (by rw [z.2]; rfl) : {z.1.1} ∈ K.faces)).resolve_left hz
    exact absurd (h.toIsSplitComplex.surfaceCell_bijective.1
      (a₁ := .inr (cB.anchor ⟨z.1, (h.sub_right.label_eq _ hzB).symm.trans z.2⟩)) (a₂ := .inl t)
      ((hcB ⟨z.1, (h.sub_right.label_eq _ hzB).symm.trans z.2⟩).symm.trans he)) (by simp)

namespace IsSplitComplex.Extends

variable {h : IsSplitComplex A B K} {c : GraphChoices K} {cA : GraphChoices A}

/-- At a vertex outside of the second part the choices number the sheets as those of the
first. -/
theorem exists_turn (hc : h.Extends c cA) {v : ℕ} (hv : v ∉ B.vertices) (e : LineCell K)
    (hve : v ∈ e.cell) (t : {t : SurfaceCell K // e.cell ⊆ t.cell}) :
    ∃ (e₀ : LineCell A) (t₀ : {t : SurfaceCell A // e₀.cell ⊆ t.cell}),
      h.lineCell e₀ = e ∧ h.surfaceCell t₀.1 = t.1 ∧
      (((finRotate _ ^ c.turn e v) ((c.marking e).number t)) : ℕ) =
        ((finRotate _ ^ cA.turn e₀ v) ((cA.marking e₀).number t₀)) := by
  obtain ⟨e₀, rfl⟩ := h.exists_lineCell e
    (h.mem_left e.mem_faces (singleton_subset_iff.2 hve) (singleton_nonempty v) hv)
  obtain ⟨t₀, rfl⟩ := (h.sheetEquiv e₀).surjective t
  refine ⟨e₀, t₀, rfl, rfl, ?_⟩
  change (((finRotate _ ^ c.turn (h.lineCell e₀) v)
    ((c.marking (h.lineCell e₀)).number ⟨h.surfaceCell t₀.1, t₀.2⟩)) : ℕ) = _
  rw [hc.number, hc.turn]
  rfl

/-- At such a vertex inside a line joined sheets have one number. -/
theorem turn_line (hc : h.Extends c cA) {v : ℕ} (hv : v ∉ B.vertices)
    (hA : ∀ (e e' : LineCell A) (t : {t : SurfaceCell A // e.cell ⊆ t.cell})
      (t' : {t : SurfaceCell A // e'.cell ⊆ t.cell}), v ∈ e.cell → v ∈ e'.cell →
        SurfaceJoined A {v} t.1 t'.1 →
        (((finRotate _ ^ cA.turn e v) ((cA.marking e).number t)) : ℕ) =
          ((finRotate _ ^ cA.turn e' v) ((cA.marking e').number t')))
    (e e' : LineCell K) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
    (t' : {t : SurfaceCell K // e'.cell ⊆ t.cell}) (he : v ∈ e.cell) (he' : v ∈ e'.cell)
    (hj : SurfaceJoined K {v} t.1 t'.1) :
    (((finRotate _ ^ c.turn e v) ((c.marking e).number t)) : ℕ) =
      ((finRotate _ ^ c.turn e' v) ((c.marking e').number t')) := by
  obtain ⟨e₀, t₀, rfl, htt, hval⟩ := hc.exists_turn hv e he t
  obtain ⟨e₀', t₀', rfl, htt', hval'⟩ := hc.exists_turn hv e' he' t'
  rw [← htt] at hj
  obtain ⟨t₁, ht₁, -, hj'⟩ := h.surfaceJoined_of_notMem hv (t₀.2 he) hj
  obtain rfl := h.surfaceCell_injective (ht₁.trans htt'.symm)
  exact hval.trans ((hA e₀ e₀' t₀ t₀' he he' hj').trans hval'.symm)

/-- At the part of an end the choices number the sheets as the marking of the part. -/
theorem turn_end (hc : h.Extends c cA) (hAB : Disjoint A.vertices B.vertices)
    {O J : StratifiedComplex (trivialRTLabel k) 1} {f σ : ℕ → ℕ} (he : IsEndPart A O J f σ)
    {ρ : ObjectMarking O} {μ : ObjectMarking J}
    (hρ : ∀ (p : LineCell J) (p' : LineCell O), p'.cell = p.cell.image σ →
      ∀ (t : {t : SurfaceCell J // p.cell ⊆ t.cell}) (t' : {t : SurfaceCell O // p'.cell ⊆ t.cell}),
        t'.1.cell = t.1.cell.image σ → ((ρ p').number t' : ℕ) = (μ p).number t)
    (hA : ∀ (e : LineCell A) (p : LineCell J) (v : ℕ) (t : {t : SurfaceCell A // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell J // p.cell ⊆ t.cell}) (t₁ : SurfaceCell A),
        p.cell.image (f ∘ σ) = {v} → v ∈ e.cell → SurfaceJoined A {v} t.1 t₁ →
        t₀.1.cell.image (f ∘ σ) ⊆ t₁.cell →
        (((finRotate _ ^ cA.turn e v) ((cA.marking e).number t)) : ℕ) = (μ p).number t₀)
    (e : LineCell K) (p : LineCell J) (v : ℕ) (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
    (t₀ : {t : SurfaceCell O // (he.part.lineCell p).cell ⊆ t.cell}) (t₁ : SurfaceCell K)
    (hp : (he.part.lineCell p).cell.image f = {v}) (hve : v ∈ e.cell)
    (hj : SurfaceJoined K {v} t.1 t₁) (ht : t₀.1.cell.image f ⊆ t₁.cell) :
    (((finRotate _ ^ c.turn e v) ((c.marking e).number t)) : ℕ) =
      (ρ (he.part.lineCell p)).number t₀ := by
  have hvA : v ∈ A.vertices := he.mem_vertices p.mem_faces (hp ▸ mem_singleton_self v)
  have hvB : v ∉ B.vertices := Set.disjoint_left.1 hAB hvA
  obtain ⟨e₀, t', rfl, htt, hval⟩ := hc.exists_turn hvB e hve t
  rw [← htt] at hj
  obtain ⟨t₁', rfl, -, hj'⟩ := h.surfaceJoined_of_notMem hvB (t'.2 hve) hj
  obtain ⟨s₀, rfl⟩ := (he.part.sheetEquiv p).surjective t₀
  refine hval.trans ((hA e₀ p v t' s₀ t₁' ?_ hve hj' ?_).trans ?_)
  · rw [← image_image]; exact hp
  · rw [← image_image]; exact ht
  · exact (hρ p _ rfl s₀ _ rfl).symm

end IsSplitComplex.Extends

end DefectTQFT

end
