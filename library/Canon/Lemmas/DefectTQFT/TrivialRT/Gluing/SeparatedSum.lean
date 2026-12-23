/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.SeparatedEnds

/-!
# The state sum of two separated parts

If a complex consists of two parts without common vertex and its ends split accordingly, then
decorations of the parts give a decoration of the whole, whose state sum is the product.

## Main results

* `DefectTQFT.IsSeparated.exists_decoration`: the two decorations together.
* `DefectTQFT.IsSeparated.stateSum_eq`: the state sums multiply.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k]

/-- The type of the simplices in regions is finite. -/
theorem finite_regionSimplex (X : StratifiedComplex (trivialRTLabel k) 0) :
    Finite {p : Finset ℕ × kˣ // X.label p.1 = some (regionLabel p.2)} := by
  have : Finite {s // (X.label s).isSome} := X.finite_faces.to_subtype
  refine Finite.of_injective (fun p : {p : Finset ℕ × kˣ // X.label p.1 = some (regionLabel p.2)} =>
    (⟨p.1.1, by rw [p.2]; rfl⟩ : {s // (X.label s).isSome})) fun p q he => ?_
  have hpq : p.1.1 = q.1.1 := congrArg Subtype.val he
  have := p.2.symm.trans ((congrArg X.label hpq).trans q.2)
  exact Subtype.ext (Prod.ext hpq
    (congrArg ULift.down (eq_of_heq (Sigma.ext_iff.1 (Option.some.inj this)).2)))

namespace IsSeparated

variable {A B K : StratifiedComplex (trivialRTLabel k) 0} (h : IsSeparated A B K)
  {M MA MB N NA NB : StratifiedComplex (trivialRTLabel k) 1} {fi fo σ τ σ' τ' : ℕ → ℕ}
  (hMA : IsEndPart A M MA fi σ) (hMB : IsEndPart B M MB fi τ)
  (hNA : IsEndPart A N NA fo σ') (hNB : IsEndPart B N NB fo τ')

include h hMA hMB hNA hNB in
/-- The two decorations together are a decoration. -/
theorem exists_decoration
    (hM : ∀ s ∈ M.faces, (∃ t ∈ MA.faces, t.image σ = s) ∨ ∃ t ∈ MB.faces, t.image τ = s)
    (hN : ∀ s ∈ N.faces, (∃ t ∈ NA.faces, t.image σ' = s) ∨ ∃ t ∈ NB.faces, t.image τ' = s)
    {μ : ObjectMarking MA} {μ' : ObjectMarking MB} {ν : ObjectMarking NA}
    {ν' : ObjectMarking NB} {ρ : ObjectMarking M} {ρ' : ObjectMarking N}
    {a : ObjectColouring MA} {b : ObjectColouring MB} {c : ObjectColouring M}
    {a' : ObjectColouring NA} {b' : ObjectColouring NB} {c' : ObjectColouring N}
    (hσ : AgreeAlong σ μ a ρ c) (hτ : AgreeAlong τ μ' b ρ c) (hσ' : AgreeAlong σ' ν a' ρ' c')
    (hτ' : AgreeAlong τ' ν' b' ρ' c') (d : Decoration A (fi ∘ σ) (fo ∘ σ') μ ν)
    (d' : Decoration B (fi ∘ τ) (fo ∘ τ') μ' ν') :
    ∃ dU : Decoration K fi fo ρ ρ', dU.1 = h.toIsSplitComplex.glue d.1 d'.1 := by
  have hs := h.toIsSplitComplex
  have eA := hs.glue_extends (cA := d.1) (cB := d'.1)
  have eB := hs.glue_extends_right (cA := d.1) (cB := d'.1)
  have hends : ∀ {O JA JB : StratifiedComplex (trivialRTLabel k) 1} {s₁ s₂ : ℕ → ℕ}
      (hJA : IsPartAlong JA O s₁) (hJB : IsPartAlong JB O s₂),
      (∀ s ∈ O.faces, (∃ t ∈ JA.faces, t.image s₁ = s) ∨ ∃ t ∈ JB.faces, t.image s₂ = s) →
      ∀ p : LineCell O, (∃ p₀, hJA.lineCell p₀ = p) ∨ ∃ p₀, hJB.lineCell p₀ = p := by
    intro O JA JB s₁ s₂ hJA hJB hcov p
    rcases hcov _ p.mem_faces with ⟨t, ht, htp⟩ | ⟨t, ht, htp⟩ <;>
      obtain ⟨w, hw⟩ := nonempty_of_mem_faces ht
    · exact .inl (hJA.exists_lineCell p (mem_vertices_of_mem ht hw)
        (htp ▸ mem_image_of_mem s₁ hw))
    · exact .inr (hJB.exists_lineCell p (mem_vertices_of_mem ht hw)
        (htp ▸ mem_image_of_mem s₂ hw))
  refine ⟨⟨hs.glue d.1 d'.1, hs.glue_turn_isSymmetry d.turn_isSymmetry d'.turn_isSymmetry,
    hs.glue_anchor_mem d.anchor_mem d'.anchor_mem, fun v x hv hi ho e e' t t' he he' hj => ?_,
    fun e p v t t₀ t₁ hp he hj ht => ?_, fun e p v t t₀ t₁ hp he hj ht => ?_,
    hs.glue_turn_point d.2.2.2.2.2.2 d'.2.2.2.2.2.2⟩, rfl⟩
  · have hvK : {v} ∈ K.faces := mem_faces.2 (by rw [hv]; rfl)
    rcases hs.cover hvK with hA | hB
    · exact eA.turn_line (Set.disjoint_left.1 h.disjoint hA)
        (fun e e' t t' he he' hj => d.2.2.2.1 v x ((hs.sub_left.label_eq _ hA).symm.trans hv)
          (fun hmem => hi ((hMA.mem_image_iff hA).2 hmem))
          (fun hmem => ho ((hNA.mem_image_iff hA).2 hmem)) e e' t t' he he' hj) e e' t t' he he' hj
    · exact eB.turn_line (Set.disjoint_right.1 h.disjoint hB)
        (fun e e' t t' he he' hj => d'.2.2.2.1 v x ((hs.sub_right.label_eq _ hB).symm.trans hv)
          (fun hmem => hi ((hMB.mem_image_iff hB).2 hmem))
          (fun hmem => ho ((hNB.mem_image_iff hB).2 hmem)) e e' t t' he he' hj) e e' t t' he he' hj
  · rcases hends hMA.part hMB.part hM p with ⟨p₀, rfl⟩ | ⟨p₀, rfl⟩
    · exact eA.turn_end h.disjoint hMA (fun q q' hq => (hσ.2 q q' hq).2) d.2.2.2.2.1
        e p₀ v t t₀ t₁ hp he hj ht
    · exact eB.turn_end h.disjoint.symm hMB (fun q q' hq => (hτ.2 q q' hq).2) d'.2.2.2.2.1
        e p₀ v t t₀ t₁ hp he hj ht
  · rcases hends hNA.part hNB.part hN p with ⟨p₀, rfl⟩ | ⟨p₀, rfl⟩
    · exact eA.turn_end h.disjoint hNA (fun q q' hq => (hσ'.2 q q' hq).2) d.2.2.2.2.2.1
        e p₀ v t t₀ t₁ hp he hj ht
    · exact eB.turn_end h.disjoint.symm hNB (fun q q' hq => (hτ'.2 q q' hq).2) d'.2.2.2.2.2.1
        e p₀ v t t₀ t₁ hp he hj ht

include h hMA hMB hNA hNB in
/-- The factors of the regions multiply. -/
theorem regionWeight_eq (c : GraphChoices K) (cA : GraphChoices A) (cB : GraphChoices B) :
    c.regionWeight M N fi fo =
      cA.regionWeight MA NA (fi ∘ σ) (fo ∘ σ') * cB.regionWeight MB NB (fi ∘ τ) (fo ∘ τ') := by
  have := finite_regionSimplex A
  have := finite_regionSimplex B
  let i : {p : Finset ℕ × kˣ // A.label p.1 = some (regionLabel p.2)} →
      {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)} := fun p =>
    ⟨p.1, (h.sub_left.label_eq _ (mem_faces.2 (by rw [p.2]; rfl))).trans p.2⟩
  let j : {p : Finset ℕ × kˣ // B.label p.1 = some (regionLabel p.2)} →
      {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)} := fun p =>
    ⟨p.1, (h.sub_right.label_eq _ (mem_faces.2 (by rw [p.2]; rfl))).trans p.2⟩
  have hbij : Function.Bijective (Sum.elim i j) := by
    refine ⟨Function.Injective.sumElim
      (fun p q he => Subtype.ext
        (congrArg
          (fun r : {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)} => r.1) he :))
      (fun p q he => Subtype.ext
        (congrArg
          (fun r : {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)} => r.1) he :))
      fun p q he => ?_, fun p => ?_⟩
    · have hpq : p.1.1 = q.1.1 := congrArg
        (fun r : {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)} => r.1.1) he
      exact h.notMem (mem_faces.2 (by rw [p.2]; rfl))
        (hpq ▸ mem_faces.2 (by rw [q.2]; rfl) : p.1.1 ∈ B.faces)
    · rcases h.cover (mem_faces.2 (by rw [p.2]; rfl) : p.1.1 ∈ K.faces) with hp | hp
      · exact ⟨.inl ⟨p.1, (h.sub_left.label_eq _ hp).symm.trans p.2⟩, rfl⟩
      · exact ⟨.inr ⟨p.1, (h.sub_right.label_eq _ hp).symm.trans p.2⟩, rfl⟩
  rw [regionWeight, finprod_eq_mul_of_bijective hbij]
  refine congrArg₂ (· * ·) (finprod_congr fun p => ?_) (finprod_congr fun p => ?_) <;>
    simp only [i, j]
  · rw [IsSeparated.simplexWeight_eq hMA hNA (mem_faces.2 (by rw [p.2]; rfl))]
  · rw [IsSeparated.simplexWeight_eq hMB hNB (mem_faces.2 (by rw [p.2]; rfl))]

include h in
/-- The contraction with the colouring of an end at its edges multiplies. -/
theorem surfaceEndWeight_eq {O JA JB : StratifiedComplex (trivialRTLabel k) 1} {f s₁ s₂ : ℕ → ℕ}
    (hA : IsEndPart A O JA f s₁) (hB : IsEndPart B O JB f s₂)
    (x : ∀ f : Flag K, Fin f.1.label.rank) (p : Prop) [Decidable p] {ca : ObjectColouring JA}
    {cb : ObjectColouring JB} {co : ObjectColouring O}
    (hca : ∀ (s : SurfaceCell JA) (s' : SurfaceCell O), s'.cell = s.cell.image s₁ →
      (co.1 s' : ℕ) = ca.1 s)
    (hcb : ∀ (s : SurfaceCell JB) (s' : SurfaceCell O), s'.cell = s.cell.image s₂ →
      (co.1 s' : ℕ) = cb.1 s) :
    surfaceEndWeight x f p co = surfaceEndWeight (h.flagRestrict x) (f ∘ s₁) p ca *
      surfaceEndWeight (h.symm.flagRestrict x) (f ∘ s₂) p cb := by
  rw [surfaceEndWeight, finprod_eq_mul_of_bijective
    (i := fun q : {q : SurfaceCell JA × SurfaceCell A // q.1.cell.image (f ∘ s₁) ⊆ q.2.cell} =>
      (⟨(hA.part.surfaceCell q.1.1, h.surfaceCell q.1.2),
        show (q.1.1.cell.image s₁).image f ⊆ q.1.2.cell by rw [image_image]; exact q.2⟩ :
        {q : SurfaceCell O × SurfaceCell K // q.1.cell.image f ⊆ q.2.cell}))
    (j := fun q : {q : SurfaceCell JB × SurfaceCell B // q.1.cell.image (f ∘ s₂) ⊆ q.2.cell} =>
      (⟨(hB.part.surfaceCell q.1.1, h.symm.surfaceCell q.1.2),
        show (q.1.1.cell.image s₂).image f ⊆ q.1.2.cell by rw [image_image]; exact q.2⟩ :
        {q : SurfaceCell O × SurfaceCell K // q.1.cell.image f ⊆ q.2.cell}))
    ⟨?_, ?_⟩]
  · refine congrArg₂ (· * ·) (finprod_congr fun q => ?_) (finprod_congr fun q => ?_)
    · rw [hca q.1.1 (hA.part.surfaceCell q.1.1) rfl,
        show (hA.part.surfaceCell q.1.1).cell.image f = q.1.1.cell.image (f ∘ s₁) from image_image]
      rfl
    · rw [hcb q.1.1 (hB.part.surfaceCell q.1.1) rfl,
        show (hB.part.surfaceCell q.1.1).cell.image f = q.1.1.cell.image (f ∘ s₂) from image_image]
      rfl
  · refine Function.Injective.sumElim (fun q q' he => ?_) (fun q q' he => ?_) fun q q' he => ?_
    · have h1 := congrArg (fun r => r.1) he
      exact Subtype.ext (Prod.ext (hA.part.surfaceCell_injective (congrArg Prod.fst h1))
        (h.surfaceCell_injective (congrArg Prod.snd h1)))
    · have h1 := congrArg (fun r => r.1) he
      exact Subtype.ext (Prod.ext (hB.part.surfaceCell_injective (congrArg Prod.fst h1))
        (h.symm.surfaceCell_injective (congrArg Prod.snd h1)))
    · exact absurd (h.surfaceCell_bijective.1 (a₁ := .inl q.1.2) (a₂ := .inr q'.1.2)
        (congrArg (fun r => r.1.2) he)) (by simp)
  · rintro ⟨⟨s, t⟩, hst⟩
    obtain ⟨t₀ | t₀, rfl⟩ := h.surfaceCell_bijective.2 t
    · obtain ⟨r, hr, hrs⟩ := hA.cover _ s.mem_faces (A.isSome_of_subset t₀.mem_faces hst
        ((nonempty_of_mem_faces s.mem_faces).image f))
      obtain ⟨w, hw⟩ := nonempty_of_mem_faces hr
      obtain ⟨s₀, rfl⟩ := hA.part.exists_surfaceCell s (mem_vertices_of_mem hr hw)
        (hrs ▸ mem_image_of_mem s₁ hw)
      exact ⟨.inl ⟨(s₀, t₀), by rw [← image_image]; exact hst⟩, rfl⟩
    · obtain ⟨r, hr, hrs⟩ := hB.cover _ s.mem_faces (B.isSome_of_subset t₀.mem_faces hst
        ((nonempty_of_mem_faces s.mem_faces).image f))
      obtain ⟨w, hw⟩ := nonempty_of_mem_faces hr
      obtain ⟨s₀, rfl⟩ := hB.part.exists_surfaceCell s (mem_vertices_of_mem hr hw)
        (hrs ▸ mem_image_of_mem s₂ hw)
      exact ⟨.inr ⟨(s₀, t₀), by rw [← image_image]; exact hst⟩, rfl⟩

variable {c : GraphChoices K} {cA : GraphChoices A} {cB : GraphChoices B}

include h in
/-- The contraction with the colouring of an end at its points multiplies. -/
theorem lineEndWeight_eq (hcA : h.Extends c cA) (hcB : h.symm.Extends c cB)
    {O JA JB : StratifiedComplex (trivialRTLabel k) 1} {f s₁ s₂ : ℕ → ℕ}
    (hA : IsEndPart A O JA f s₁) (hB : IsEndPart B O JB f s₂)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) {ca : ObjectColouring JA}
    {cb : ObjectColouring JB} {co : ObjectColouring O}
    (hca : ∀ (s : LineCell JA) (s' : LineCell O), s'.cell = s.cell.image s₁ →
      (co.2 s' : ℕ) = ca.2 s)
    (hcb : ∀ (s : LineCell JB) (s' : LineCell O), s'.cell = s.cell.image s₂ →
      (co.2 s' : ℕ) = cb.2 s) :
    c.lineEndWeight x f co = cA.lineEndWeight (h.incidenceRestrict x) (f ∘ s₁) ca *
      cB.lineEndWeight (h.symm.incidenceRestrict x) (f ∘ s₂) cb := by
  rw [lineEndWeight, finprod_eq_mul_of_bijective
    (i := fun q : {q : LineCell JA × Incidence A // q.1.cell.image (f ∘ s₁) = {q.2.2.1}} =>
      (⟨(hA.part.lineCell q.1.1, h.incidence q.1.2),
        show (q.1.1.cell.image s₁).image f = {q.1.2.2.1} by rw [image_image]; exact q.2⟩ :
        {q : LineCell O × Incidence K // q.1.cell.image f = {q.2.2.1}}))
    (j := fun q : {q : LineCell JB × Incidence B // q.1.cell.image (f ∘ s₂) = {q.2.2.1}} =>
      (⟨(hB.part.lineCell q.1.1, h.symm.incidence q.1.2),
        show (q.1.1.cell.image s₂).image f = {q.1.2.2.1} by rw [image_image]; exact q.2⟩ :
        {q : LineCell O × Incidence K // q.1.cell.image f = {q.2.2.1}}))
    ⟨?_, ?_⟩]
  · refine congrArg₂ (· * ·) (finprod_congr fun q => ?_) (finprod_congr fun q => ?_)
    · rw [hca q.1.1 (hA.part.lineCell q.1.1) rfl]
      exact IsSplitComplex.endEntry_eq x hcA q.1.2.1 _ _
    · rw [hcb q.1.1 (hB.part.lineCell q.1.1) rfl]
      exact IsSplitComplex.endEntry_eq x hcB q.1.2.1 _ _
  · refine Function.Injective.sumElim (fun q q' he => ?_) (fun q q' he => ?_) fun q q' he => ?_
    · have h1 := congrArg (fun r => r.1) he
      exact Subtype.ext (Prod.ext (hA.part.lineCell_injective (congrArg Prod.fst h1))
        ((h.incidence_bijective.1.comp Sum.inl_injective) (congrArg Prod.snd h1)))
    · have h1 := congrArg (fun r => r.1) he
      exact Subtype.ext (Prod.ext (hB.part.lineCell_injective (congrArg Prod.fst h1))
        ((h.symm.incidence_bijective.1.comp Sum.inl_injective) (congrArg Prod.snd h1)))
    · exact absurd (h.incidence_bijective.1 (a₁ := .inl q.1.2) (a₂ := .inr q'.1.2)
        (congrArg (fun r => r.1.2) he)) (by simp)
  · rintro ⟨⟨s, i⟩, hsi⟩
    obtain ⟨i₀ | i₀, rfl⟩ := h.incidence_bijective.2 i
    · obtain ⟨r, hr, hrs⟩ := hA.cover _ s.mem_faces (hsi ▸ A.isSome_of_subset i₀.1.mem_faces
        (singleton_subset_iff.2 i₀.2.2) (singleton_nonempty _))
      obtain ⟨w, hw⟩ := nonempty_of_mem_faces hr
      obtain ⟨s₀, rfl⟩ := hA.part.exists_lineCell s (mem_vertices_of_mem hr hw)
        (hrs ▸ mem_image_of_mem s₁ hw)
      exact ⟨.inl ⟨(s₀, i₀), by rw [← image_image]; exact hsi⟩, rfl⟩
    · obtain ⟨r, hr, hrs⟩ := hB.cover _ s.mem_faces (hsi ▸ B.isSome_of_subset i₀.1.mem_faces
        (singleton_subset_iff.2 i₀.2.2) (singleton_nonempty _))
      obtain ⟨w, hw⟩ := nonempty_of_mem_faces hr
      obtain ⟨s₀, rfl⟩ := hB.part.exists_lineCell s (mem_vertices_of_mem hr hw)
        (hrs ▸ mem_image_of_mem s₂ hw)
      exact ⟨.inr ⟨(s₀, i₀), by rw [← image_image]; exact hsi⟩, rfl⟩

/-- A vertex inside a line of the first part, in the whole. -/
def lineVertex (z : LineVertex A MA NA (fi ∘ σ) (fo ∘ σ')) : LineVertex K M N fi fo :=
  ⟨z.1, (h.sub_left.label_eq _ (mem_faces.2 (by rw [z.2.1]; rfl))).trans z.2.1,
    fun hm => z.2.2.1 ((hMA.mem_image_iff (mem_faces.2 (by rw [z.2.1]; rfl))).1 hm),
    fun hm => z.2.2.2 ((hNA.mem_image_iff (mem_faces.2 (by rw [z.2.1]; rfl))).1 hm)⟩

/-- The vertices inside lines are those of the two parts. -/
theorem lineVertex_bijective : Function.Bijective
    (Sum.elim (h.lineVertex hMA hNA) (h.symm.lineVertex hMB hNB)) := by
  refine ⟨Function.Injective.sumElim
    (fun z z' he => Subtype.ext (congrArg (fun w : LineVertex K M N fi fo => w.1) he :))
    (fun z z' he => Subtype.ext (congrArg (fun w : LineVertex K M N fi fo => w.1) he :))
    fun z z' he => ?_, fun z => ?_⟩
  · have h1 : z.1.1 = z'.1.1 := congrArg (fun w : LineVertex K M N fi fo => w.1.1) he
    exact h.notMem (mem_faces.2 (by rw [z.2.1]; rfl) : {z.1.1} ∈ A.faces)
      (h1 ▸ mem_faces.2 (by rw [z'.2.1]; rfl))
  · rcases h.cover (mem_faces.2 (by rw [z.2.1]; rfl) : {z.1.1} ∈ K.faces) with hz | hz
    · exact ⟨.inl ⟨z.1, (h.sub_left.label_eq _ hz).symm.trans z.2.1,
        fun hm => z.2.2.1 ((hMA.mem_image_iff hz).2 hm),
        fun hm => z.2.2.2 ((hNA.mem_image_iff hz).2 hm)⟩, rfl⟩
    · exact ⟨.inr ⟨z.1, (h.sub_right.label_eq _ hz).symm.trans z.2.1,
        fun hm => z.2.2.1 ((hMB.mem_image_iff hz).2 hm),
        fun hm => z.2.2.2 ((hNB.mem_image_iff hz).2 hm)⟩, rfl⟩

include h in
theorem prod_endEntry_eq (hcA : h.Extends c cA) (x : ∀ i : Incidence K, Fin i.1.label.rank)
    {v : ℕ} (hv : v ∉ B.vertices) (y : ℕ) :
    (∏ᶠ e : {e : LineCell K // v ∈ e.cell}, c.endEntry x e.1 v y) =
      ∏ᶠ e : {e : LineCell A // v ∈ e.cell}, cA.endEntry (h.incidenceRestrict x) e.1 v y := by
  refine (finprod_eq_of_bijective
    (fun e : {e : LineCell A // v ∈ e.cell} =>
      (⟨h.lineCell e.1, e.2⟩ : {e : LineCell K // v ∈ e.cell}))
    ⟨fun e e' he => Subtype.ext (h.lineCell_injective (congrArg Subtype.val he)),
      fun ⟨e, hve⟩ => ?_⟩ fun e => (IsSplitComplex.endEntry_eq x hcA e.1 v y).symm).symm
  obtain ⟨e₀, rfl⟩ := h.exists_lineCell e
    (h.mem_left e.mem_faces (singleton_subset_iff.2 hve) (singleton_nonempty v) hv)
  exact ⟨⟨e₀, hve⟩, rfl⟩

include hMA hMB hNA hNB in
/-- The state sums of the two parts multiply. -/
theorem stateSum_eq (cA : GraphChoices A) (cB : GraphChoices B) {μ : ObjectMarking MA}
    {μ' : ObjectMarking MB} {ν : ObjectMarking NA}
    {ν' : ObjectMarking NB} {ρ : ObjectMarking M} {ρ' : ObjectMarking N}
    {a : ObjectColouring MA} {b : ObjectColouring MB} {c : ObjectColouring M}
    {a' : ObjectColouring NA} {b' : ObjectColouring NB} {c' : ObjectColouring N}
    (hσ : AgreeAlong σ μ a ρ c) (hτ : AgreeAlong τ μ' b ρ c) (hσ' : AgreeAlong σ' ν a' ρ' c')
    (hτ' : AgreeAlong τ' ν' b' ρ' c') :
    (h.toIsSplitComplex.glue cA cB).stateSum fi fo c c' =
      cA.stateSum (fi ∘ σ) (fo ∘ σ') a a' * cB.stateSum (fi ∘ τ) (fo ∘ τ') b b' := by
  classical
  have hs := h.toIsSplitComplex
  set g := hs.glue cA cB
  have eA : hs.Extends g cA := hs.glue_extends
  have eB : hs.symm.Extends g cB := hs.glue_extends_right
  have := Fintype.ofFinite (∀ f : Flag K, Fin f.1.label.rank)
  have := Fintype.ofFinite (∀ i : Incidence K, Fin i.1.label.rank)
  have := Fintype.ofFinite (∀ f : Flag A, Fin f.1.label.rank)
  have := Fintype.ofFinite (∀ i : Incidence A, Fin i.1.label.rank)
  have := Fintype.ofFinite (∀ f : Flag B, Fin f.1.label.rank)
  have := Fintype.ofFinite (∀ i : Incidence B, Fin i.1.label.rank)
  have hancB : ∀ z, g.anchor (hs.symm.surfaceVertex z) = hs.symm.surfaceCell (cB.anchor z) :=
    fun z => hs.glue_anchor_right z (Set.disjoint_right.1 h.disjoint
      (mem_faces.2 (by rw [z.2]; rfl) : {z.1.1} ∈ B.faces))
  have hsum : ∀ x w, g.summand fi fo c c' x w =
      cA.summand (fi ∘ σ) (fo ∘ σ') a a' (hs.flagRestrict x) (hs.incidenceRestrict w) *
        cB.summand (fi ∘ τ) (fo ∘ τ') b b' (hs.symm.flagRestrict x)
          (hs.symm.incidenceRestrict w) := by
    intro x w
    simp only [summand_eq_mul, surfaceFactor_eq, surfaceFactorWith, edgeFactor]
    rw [finprod_eq_mul_of_bijective hs.surfaceCell_bijective,
      finprod_eq_mul_of_bijective h.edgePair_bijective,
      finprod_eq_mul_of_bijective hs.lineCell_bijective,
      finprod_eq_mul_of_bijective (h.lineVertex_bijective hMA hMB hNA hNB),
      finprod_eq_mul_of_bijective hs.pointVertex_bijective,
      h.surfaceEndWeight_eq hMA hMB x True hσ.1 hτ.1,
      h.surfaceEndWeight_eq hNA hNB x False hσ'.1 hτ'.1,
      h.lineEndWeight_eq eA eB hMA hMB w (fun p p' hp => (hσ.2 p p' hp).1)
        (fun p p' hp => (hτ.2 p p' hp).1),
      h.lineEndWeight_eq eA eB hNA hNB w (fun p p' hp => (hσ'.2 p p' hp).1)
        (fun p p' hp => (hτ'.2 p p' hp).1)]
    simp only [IsSplitComplex.lineWeight_eq x w eA,
      IsSplitComplex.lineWeight_eq x w eB, IsSplitComplex.pointWeight_eq w eA,
      IsSplitComplex.pointWeight_eq w eB]
    rw [finprod_congr (g := fun t => triangleWeightWith (hs.flagRestrict x) t
        (cA.triangleExponent MA NA (fi ∘ σ) (fo ∘ σ') t)) fun t => ?_,
      finprod_congr (g := fun t => triangleWeightWith (hs.symm.flagRestrict x) t
        (cB.triangleExponent MB NB (fi ∘ τ) (fo ∘ τ') t)) fun t => ?_,
      finprod_congr (f := fun q => edgeWeight M N fi fo x (hs.edgePair q).1.1 _ _)
        (g := fun q : SameStrata.EdgePair A => edgeWeight MA NA (fi ∘ σ) (fo ∘ σ')
          (hs.flagRestrict x) q.1.1 q.1.2.1 q.1.2.2) fun q => ?_,
      finprod_congr (f := fun q => edgeWeight M N fi fo x (hs.symm.edgePair q).1.1 _ _)
        (g := fun q : SameStrata.EdgePair B => edgeWeight MB NB (fi ∘ τ) (fo ∘ τ')
          (hs.symm.flagRestrict x) q.1.1 q.1.2.1 q.1.2.2) fun q => ?_,
      finprod_congr (g := fun z => cA.lineVertexWeight MA NA (fi ∘ σ) (fo ∘ σ')
        (hs.incidenceRestrict w) z) fun z => ?_,
      finprod_congr (g := fun z => cB.lineVertexWeight MB NB (fi ∘ τ) (fo ∘ τ')
        (hs.symm.incidenceRestrict w) z) fun z => ?_]
    · ring
    · exact sum_congr rfl fun y _ => h.symm.prod_endEntry_eq eB w (Set.disjoint_right.1 h.disjoint
        (mem_faces.2 (by rw [z.2.1]; rfl) : {z.1.1} ∈ B.faces)) y
    · exact sum_congr rfl fun y _ => h.prod_endEntry_eq eA w (Set.disjoint_left.1 h.disjoint
        (mem_faces.2 (by rw [z.2.1]; rfl) : {z.1.1} ∈ A.faces)) y
    · change edgeWeight M N fi fo x (hs.symm.surfaceCell q.1.1) (hs.symm.surfaceCell q.1.2.1)
        q.1.2.2 = _
      simp only [edgeWeight]
      rw [IsSeparated.simplexWeight_eq hMB hNB (mem_faces.2 (by
        obtain ⟨s, hs'⟩ := q.2.2.2.2.1; rw [hs']; rfl))]
      rfl
    · change edgeWeight M N fi fo x (hs.surfaceCell q.1.1) (hs.surfaceCell q.1.2.1) q.1.2.2 = _
      simp only [edgeWeight]
      rw [IsSeparated.simplexWeight_eq hMA hNA (mem_faces.2 (by
        obtain ⟨s, hs'⟩ := q.2.2.2.2.1; rw [hs']; rfl))]
      rfl
    · rw [hs.symm.triangleWeightWith_eq,
        h.symm.triangleExponent_eq hMB hNB hancB (fun z => hs.glue_anchor z) t]
    · rw [hs.triangleWeightWith_eq,
        h.triangleExponent_eq hMA hNA (fun z => hs.glue_anchor z) hancB t]
  rw [stateSum_eq_sum, stateSum_eq_sum, stateSum_eq_sum,
    h.regionWeight_eq hMA hMB hNA hNB g cA cB, mul_mul_mul_comm, Fintype.sum_mul_sum]
  refine congrArg₂ (· * ·) rfl ?_
  simp only [Fintype.sum_mul_sum, hsum]
  rw [← hs.sum_indices fun p q => ∑ v, ∑ v', cA.summand (fi ∘ σ) (fo ∘ σ') a a' p v *
    cB.summand (fi ∘ τ) (fo ∘ τ') b b' q v']
  exact sum_congr rfl fun x _ => hs.sum_incidences fun v v' =>
    cA.summand (fi ∘ σ) (fo ∘ σ') a a' (hs.flagRestrict x) v *
      cB.summand (fi ∘ τ) (fo ∘ τ') b b' (hs.symm.flagRestrict x) v'

end IsSeparated

end DefectTQFT

end
