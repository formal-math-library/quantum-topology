/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.EdgeMatrix
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.BaseEnds
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarFactors

/-!
# The value of a decorated bordism is its state sum

The sums over the indices on the ends of edges of lines turn into one index at every vertex
inside a line and at every pair of a point and a point of its sphere, which is the form of the
value.  An edge of an incoming end then carries the vector of its colour and one of an outgoing
end the copairing vector, as the insertion is central and the copairing symmetric.

## Main results

* `DefectTQFT.netValue_bordismEnds`: the value is the state sum.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}

/-- An index on a flag as the value of an assignment to slots at it. -/
theorem flagIndex_eq_of_slot {A : ∀ f : Flag K, Fin f.1.label.rank} {α : Slot → ℕ}
    (hA : ∀ f, α (flagSlot f) = A f) {t : SurfaceCell K} {e : Finset ℕ} (he : e ⊆ t.cell)
    (hc : e.card = 2) : flagIndex A t e = α (.inl (t.cell, e)) := by
  rw [flagIndex, dif_pos ⟨he, hc⟩]
  exact (hA ⟨t, e, he, hc⟩).symm

/-- A triangle of a surface has the label of each edge of it that lies in a surface. -/
theorem label_eq_of_edge (hK : K.Frontier) {t : SurfaceCell K} {e : Finset ℕ} {σ : SurfaceLabel k}
    (he : e ⊆ t.cell) (hσ : K.label e = some ⟨2, σ⟩) : t.label = σ := by
  rcases hK t.label_eq he hσ with h | h
  · exact (eq_of_heq (Sigma.ext_iff.1 h).2).symm
  · exact absurd h (lt_irrefl _)

open Classical in
/-- The edges of surfaces. -/
def surfaceEdges (K : StratifiedComplex (trivialRTLabel k) 0) : Finset (Finset ℕ) :=
  (faceFinset K).filter fun e => e.card = 2 ∧ ∃ σ, K.label e = some ⟨2, σ⟩

open Classical in
/-- A product over the edges of an end and the triangles at them, edge by edge. -/
theorem prod_endFlags {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ}
    (hf : Set.InjOn f O.vertices) (hlab : ∀ s ∈ O.faces, K.label (s.image f) = O.label s)
    (g : Finset ℕ → Finset ℕ → k) :
    ∏ᶠ q : {q : SurfaceCell O × SurfaceCell K // q.1.cell.image f ⊆ q.2.cell},
        g (q.1.1.cell.image f) q.1.2.cell =
      ∏ e ∈ (surfaceEdges K).filter (· ∈ (·.image f) '' O.faces),
        ∏ s ∈ edgeTriangles K e, g e s := by
  have := Fintype.ofFinite {q : SurfaceCell O × SurfaceCell K // q.1.cell.image f ⊆ q.2.cell}
  rw [finprod_eq_prod_of_fintype, prod_sigma']
  have hcard : ∀ p : SurfaceCell O, (p.cell.image f).card = 2 := fun p => by
    rw [card_image_of_injOn fun x hx y hy => hf (mem_vertices_of_mem p.mem_faces hx)
      (mem_vertices_of_mem p.mem_faces hy)]
    simpa using p.card_eq
  refine prod_bij (fun q _ => ⟨q.1.1.cell.image f, q.1.2.cell⟩) (fun q _ => ?_) ?_ ?_
    fun _ _ => rfl
  · have hl := (hlab _ q.1.1.mem_faces).trans q.1.1.label_eq
    exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_faceFinset.2
        (mem_faces.2 (by rw [hl]; rfl)), hcard _, _, hl⟩, _, q.1.1.mem_faces, rfl⟩,
      mem_edgeTriangles.2 ⟨q.2, by simpa using q.1.2.card_eq, _, q.1.2.label_eq⟩⟩
  · rintro ⟨⟨p, t⟩, hpt⟩ - ⟨⟨p', t'⟩, hpt'⟩ - h
    obtain rfl : p = p' := SurfaceCell.ext_cell
      (eq_of_image_eq_of_injOn hf p.mem_faces p'.mem_faces (congrArg Sigma.fst h))
    obtain rfl : t = t' := SurfaceCell.ext_cell (congrArg Sigma.snd h :)
    rfl
  · rintro ⟨e, s⟩ h
    obtain ⟨he, hs⟩ := mem_sigma.1 h
    obtain ⟨he', s₀, hs₀, rfl⟩ := mem_filter.1 he
    obtain ⟨-, hc, σ, hσ⟩ := mem_filter.1 he'
    obtain ⟨hsub, hc3, τ, hτ⟩ := mem_edgeTriangles.1 hs
    have hc₀ : s₀.card = 2 := by
      rwa [card_image_of_injOn fun x hx y hy => hf (mem_vertices_of_mem hs₀ hx)
        (mem_vertices_of_mem hs₀ hy)] at hc
    exact ⟨⟨(SurfaceCell.mk s₀ σ ((hlab s₀ hs₀).symm.trans hσ) (by rw [hc₀]),
      SurfaceCell.mk s τ hτ (by rw [hc3])), hsub⟩, mem_univ _, rfl⟩

variable {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ} {E : NetEnds k}
  {a : ObjectColouring M} {b : ObjectColouring N}
  (hE : ∀ s, s ∈ E.faces ↔ s ∈ (·.image fi) '' M.faces ∪ (·.image fo) '' N.faces)

include hE in
open Classical in
/-- The weight of a simplex is its weight in the state sum. -/
theorem weight_eq_simplexWeight (s : Finset ℕ) :
    E.weight s = simplexWeight M N fi fo s := by
  unfold NetEnds.weight simplexWeight
  exact if_congr (hE s) rfl rfl

include hE in
open Classical in
/-- The factors of the regions. -/
theorem prod_regionAt (c : GraphChoices K) :
    ∏ s ∈ faceFinset K, regionAt K E s = c.regionWeight M N fi fo := by
  have : Finite {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)} :=
    haveI : Finite {s // (K.label s).isSome} := K.finite_faces.to_subtype
    Finite.of_injective (fun p => (⟨p.1.1, by rw [p.2]; rfl⟩ :
      {s // (K.label s).isSome})) fun ⟨⟨s, φ⟩, hp⟩ ⟨⟨s', φ'⟩, hp'⟩ h => by
        obtain rfl : s = s' := congrArg Subtype.val h
        obtain rfl : φ = φ' := congrArg ULift.down
          (eq_of_heq (Sigma.ext_iff.1 (Option.some.inj (hp.symm.trans hp'))).2)
        rfl
  have := Fintype.ofFinite {p : Finset ℕ × kˣ // K.label p.1 = some (regionLabel p.2)}
  rw [regionWeight, finprod_eq_prod_of_fintype]
  refine (prod_bij_ne_one (fun p _ _ => p.1.1) (fun p _ _ =>
    mem_faceFinset.2 (mem_faces.2 (by rw [p.2]; rfl))) ?_ ?_ ?_).symm
  · intro p _ _ q _ _ h
    exact Subtype.ext (Prod.ext h (congrArg ULift.down (eq_of_heq (Sigma.ext_iff.1
      (Option.some.inj (p.2.symm.trans ((congrArg K.label h).trans q.2)))).2)))
  · intro s _ hne
    unfold regionAt at hne
    split at hne
    · next φ hφ =>
      exact ⟨⟨(s, φ.down), hφ⟩, mem_univ _, by rwa [← weight_eq_simplexWeight hE], rfl⟩
    · exact absurd rfl hne
  · intro p _ _
    rw [regionAt, p.2, weight_eq_simplexWeight hE]
    rfl

variable {A : ∀ f : Flag K, Fin f.1.label.rank} {α : Slot → ℕ}
  (hA : ∀ f, α (flagSlot f) = A f)

include hE hA in
open Classical in
/-- The factors of the triangles. -/
theorem prod_triangleAt (c : GraphChoices K) :
    ∏ s ∈ faceFinset K, c.triangleAt E α s =
      ∏ᶠ t : SurfaceCell K, c.triangleWeight M N fi fo A t := by
  have := Fintype.ofFinite (SurfaceCell K)
  rw [finprod_eq_prod_of_fintype]
  refine ((prod_image fun t _ t' _ h => SurfaceCell.ext_cell h).symm.trans
    (prod_subset (image_subset_iff.2 fun t _ => mem_faceFinset.2 t.mem_faces) ?_)).symm.trans
      (prod_congr rfl fun t _ => ?_)
  · intro s _ hs
    unfold triangleAt
    split_ifs with hc <;> first
      | rfl
      | exact surfaceAt_of_ne (fun σ hσ => hs (mem_image.2
          ⟨SurfaceCell.mk s σ hσ (by rw [hc]), mem_univ _, rfl⟩)) _
  · have hexp : c.netExponent E t.cell = c.triangleExponent M N fi fo t := by
      unfold netExponent triangleExponent
      exact congrArg _ (finsum_congr fun z => if_congr ⟨SurfaceCell.ext_cell, congrArg _⟩
        (weight_eq_simplexWeight hE _) rfl)
    have hflag : ∀ i, α (.inl (t.cell, t.cell.erase (t.cell.orderEmbOfFin t.card_eq i))) =
        flagIndex A t (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i)) := fun i =>
      (flagIndex_eq_of_slot hA (erase_subset _ _) (by
        rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _)]
        have := t.card_eq
        omega)).symm
    unfold triangleAt triangleWeight
    rw [dif_pos (show t.cell.card = 3 by simpa using t.card_eq), surfaceAt_of_label t.label_eq]
    simp only [hexp, ← hflag]

variable (hfi : Set.InjOn fi M.vertices) (hfo : Set.InjOn fo N.vertices)
  (hli : ∀ s ∈ M.faces, K.label (s.image fi) = M.label s)
  (hlo : ∀ s ∈ N.faces, K.label (s.image fo) = N.label s)
  (hne : ∀ s ∈ M.faces, ∀ t ∈ N.faces, s.image fi ≠ t.image fo) (hK : K.Frontier)
  (hvi : ∀ p : SurfaceCell M, E.letter p.label (p.cell.image fi) = p.label.vec (a.1 p))
  (hvo : ∀ p : SurfaceCell N, E.letter p.label (p.cell.image fo) = p.label.copairingVec (b.1 p))

include hE hA hfi hfo hli hlo hne hK hvi hvo in
open Classical in
/-- The factors of the edges of surfaces. -/
theorem prod_edgeAt :
    ∏ s ∈ faceFinset K, edgeAt K E α s =
      (∏ᶠ q : {q : SurfaceCell K × SurfaceCell K × Finset ℕ //
          q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
          (∃ σ, K.label q.2.2 = some ⟨2, σ⟩) ∧
          (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id},
        edgeWeight M N fi fo A q.1.1 q.1.2.1 q.1.2.2) *
        surfaceEndWeight A fi True a * surfaceEndWeight A fo False b := by
  let g : Finset ℕ → Finset ℕ × Finset ℕ → k := fun e q => surfaceAt K e fun σ =>
    σ.coord (α (.inl (q.2, e))) (eulerPow σ (-E.weight e) * σ.copairingVec (α (.inl (q.1, e))))
  let h : Finset ℕ → Finset ℕ → k := fun e s => surfaceAt K e fun σ =>
    σ.coord (α (.inl (s, e))) (eulerPow σ (-1) * E.letter σ e)
  let T : Finset ℕ → Finset (Finset ℕ × Finset ℕ) := fun e =>
    (edgeTriangles K e ×ˢ edgeTriangles K e).filter
      fun q => (q.1 \ e).sum id < (q.2 \ e).sum id
  have hsplit : ∏ s ∈ faceFinset K, edgeAt K E α s =
      (∏ e ∈ surfaceEdges K, ∏ q ∈ T e, g e q) *
        ∏ e ∈ (surfaceEdges K).filter (· ∈ E.faces),
          ∏ s ∈ edgeTriangles K e, h e s := by
    rw [prod_filter, ← prod_mul_distrib]
    refine (prod_subset (filter_subset _ _) fun e he hn => ?_).symm.trans
      (prod_congr rfl fun e he => ?_)
    · unfold edgeAt
      split_ifs with hc hE <;> first
        | rfl
        | exact surfaceAt_of_ne (fun σ hσ => hn (mem_filter.2 ⟨he, hc, σ, hσ⟩)) _
    · obtain ⟨-, hc, σ, hσ⟩ := mem_filter.1 he
      simp only [edgeAt, if_pos hc, surfaceAt_of_label hσ, g, h, T]
  have hends : (surfaceEdges K).filter (· ∈ E.faces) =
      (surfaceEdges K).filter (· ∈ (·.image fi) '' M.faces) ∪
        (surfaceEdges K).filter (· ∈ (·.image fo) '' N.faces) := by
    rw [← filter_or]
    exact filter_congr fun e _ => hE e
  have hdisj : Disjoint
      ((surfaceEdges K).filter (· ∈ (·.image fi) '' M.faces))
      ((surfaceEdges K).filter (· ∈ (·.image fo) '' N.faces)) := by
    rw [disjoint_left]
    rintro e he he'
    obtain ⟨-, s, hs, rfl⟩ := mem_filter.1 he
    obtain ⟨-, t, ht, hts⟩ := mem_filter.1 he'
    exact hne s hs t ht hts.symm
  rw [hsplit, hends, prod_union hdisj, ← mul_assoc,
    ← prod_endFlags hfi hli h, ← prod_endFlags hfo hlo h]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ (finprod_congr fun q => ?_))
    (finprod_congr fun q => ?_)
  · have := Fintype.ofFinite {q : SurfaceCell K × SurfaceCell K × Finset ℕ //
      q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
      (∃ σ, K.label q.2.2 = some ⟨2, σ⟩) ∧
      (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id}
    rw [finprod_eq_prod_of_fintype, prod_sigma']
    refine (prod_bij (fun q _ => ⟨q.1.2.2, (q.1.1.cell, q.1.2.1.cell)⟩) (fun q _ => ?_) ?_ ?_
      fun q _ => ?_).symm
    · obtain ⟨hc, h1, h2, ⟨σ, hσ⟩, hlt⟩ := q.2
      exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_faceFinset.2 (mem_faces.2 (by rw [hσ]; rfl)), hc, σ,
        hσ⟩, mem_filter.2 ⟨mem_product.2
          ⟨mem_edgeTriangles.2 ⟨h1, by simpa using q.1.1.card_eq, _, q.1.1.label_eq⟩,
            mem_edgeTriangles.2 ⟨h2, by simpa using q.1.2.1.card_eq, _, q.1.2.1.label_eq⟩⟩, hlt⟩⟩
    · rintro ⟨⟨t, t', e⟩, hq⟩ - ⟨⟨s, s', e'⟩, hq'⟩ - h
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain rfl := h.1
      obtain rfl := SurfaceCell.ext_cell h.2.1
      obtain rfl := SurfaceCell.ext_cell h.2.2
      rfl
    · rintro ⟨e, s, s'⟩ hq
      obtain ⟨he, hq⟩ := mem_sigma.1 hq
      obtain ⟨-, hc, σ, hσ⟩ := mem_filter.1 he
      obtain ⟨hqq, hlt⟩ := mem_filter.1 hq
      obtain ⟨h1, hc1, τ, hτ⟩ := mem_edgeTriangles.1 (mem_product.1 hqq).1
      obtain ⟨h2, hc2, τ', hτ'⟩ := mem_edgeTriangles.1 (mem_product.1 hqq).2
      exact ⟨⟨(SurfaceCell.mk s τ hτ (by rw [hc1]), SurfaceCell.mk s' τ' hτ' (by rw [hc2]), e),
        hc, h1, h2, ⟨σ, hσ⟩, hlt⟩, mem_univ _, rfl⟩
    · obtain ⟨⟨t, t', e⟩, hc, h1, h2, ⟨σ, hσ⟩, -⟩ := q
      obtain rfl := label_eq_of_edge hK h1 hσ
      simp only [g, surfaceAt_of_label hσ, edgeWeight, flagIndex_eq_of_slot hA h1 hc,
        flagIndex_eq_of_slot hA h2 hc, weight_eq_simplexWeight hE]
  · obtain ⟨⟨p, t⟩, hpt⟩ := q
    have hσ := (hli _ p.mem_faces).trans p.label_eq
    have hl := label_eq_of_edge hK hpt hσ
    have hc : (p.cell.image fi).card = 2 := by
      rw [card_image_of_injOn fun x hx y hy => hfi (mem_vertices_of_mem p.mem_faces hx)
        (mem_vertices_of_mem p.mem_faces hy)]
      simpa using p.card_eq
    simp only [h, surfaceAt_of_label hσ, if_true, flagIndex_eq_of_slot hA hpt hc, hvi p]
    exact (congrArg (fun σ : SurfaceLabel k => σ.coord (α (.inl (t.cell, p.cell.image fi)))
      (eulerPow σ (-1) * σ.vec (a.1 p))) hl).symm
  · obtain ⟨⟨p, t⟩, hpt⟩ := q
    have hσ := (hlo _ p.mem_faces).trans p.label_eq
    have hl := label_eq_of_edge hK hpt hσ
    have hc : (p.cell.image fo).card = 2 := by
      rw [card_image_of_injOn fun x hx y hy => hfo (mem_vertices_of_mem p.mem_faces hx)
        (mem_vertices_of_mem p.mem_faces hy)]
      simpa using p.card_eq
    simp only [h, surfaceAt_of_label hσ, if_false, flagIndex_eq_of_slot hA hpt hc, hvo p]
    refine Eq.trans ?_ (congrArg (fun σ : SurfaceLabel k => σ.coord (b.1 p)
      (eulerPow σ (-1) * σ.copairingVec (α (.inl (t.cell, p.cell.image fo))))) hl).symm
    exact p.label.toSurfaceAlgebra.coord_mul_copairingVec_comm
      (fun x => SameStrata.eulerPow_comm _ _ x) _ _

variable (c : GraphChoices K)
  (hsym : ∀ e : LineCell K, ∀ v ∈ e.cell, e.label.IsSymmetry (c.turn e v))
  {Y : ∀ z : LineVertex K M N fi fo, Fin z.1.2.rank}
  {Y' : ∀ z : PointVertex K, PointColouring z.1.2.sphere}
  (hY : ∀ z, α (.inr (∅, z.1.1)) = Y z)
  (hY' : ∀ z (p : LineCell z.1.2.sphere), α (.inr (p.cell, z.1.1)) = Y' z p)
  (hpi : ∀ (p : LineCell M) (v : ℕ), p.cell.image fi = {v} → E.point v = a.2 p)
  (hpo : ∀ (p : LineCell N) (v : ℕ), p.cell.image fo = {v} → E.point v = b.2 p)

include hE hY hY' hli hlo hpi hpo in
/-- The index at a place where an end of an edge is contracted. -/
theorem siteIndexAt_siteIncidence (p : ContractionSite fi fo c.pointIso M N) :
    c.siteIndexAt E α (siteIncidence fi fo p).1 (siteIncidence fi fo p).2.1 =
      siteIndex fi fo a b Y Y' p := by
  classical
  rcases p with ⟨z, e, he⟩ | ⟨z, ⟨e, q⟩, he, hq⟩ | ⟨⟨p, i⟩, hp⟩ | ⟨⟨p, i⟩, hp⟩
  · have hk : c.siteKey e z.1.1 = ∅ := dif_neg fun ⟨r, hr, _⟩ => by
      have h := r.1.2
      rw [hr, z.2.1] at h
      exact absurd (Sigma.ext_iff.1 (Option.some.inj h)).1 (by simp)
    refine (if_neg fun h => ((hE _).1 h).elim z.2.2.1 z.2.2.2).trans ?_
    exact (congrArg (fun w => α (.inr (w, z.1.1))) hk).trans (hY z)
  · have key : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ},
        (∀ s ∈ O.faces, K.label (s.image f) = O.label s) →
        {z.1.1} ∉ (·.image f) '' O.faces := by
      rintro O f hlab ⟨s, hs, hsf⟩
      have hl := (hlab s hs).symm.trans ((congrArg K.label hsf).trans z.2)
      have hc := O.card_le hl
      have := (nonempty_of_mem_faces hs).card_pos
      simp only [Fin.val_zero] at hc
      omega
    have hk : c.siteKey e z.1.1 = q.cell := by
      have hex : ∃ r : Σ z : PointVertex K, LineCell z.1.2.sphere,
          r.1.1.1 = z.1.1 ∧ (c.pointIso r.1).MapsTo (e.cell.erase z.1.1) r.2.cell :=
        ⟨⟨z, q⟩, rfl, hq⟩
      refine (dif_pos hex).trans ?_
      generalize hr : hex.choose = r
      obtain ⟨h₁, h₂⟩ := hr ▸ hex.choose_spec
      obtain ⟨z', q'⟩ := r
      obtain rfl : z' = z := Subtype.ext (Prod.ext h₁ (by
        have h := z'.2
        rw [h₁, z.2] at h
        exact (eq_of_heq (Sigma.ext_iff.1 (Option.some.inj h)).2).symm))
      exact congrArg LineCell.cell
        ((existsUnique_mapsTo z' (c.pointIso z') e he).unique h₂ hq)
    refine (if_neg fun h => ((hE _).1 h).elim (key hli) (key hlo)).trans ?_
    exact (congrArg (fun w => α (.inr (w, z.1.1))) hk).trans (hY' z q)
  · exact (if_pos ((hE _).2 (.inl ⟨p.cell, p.mem_faces, hp⟩))).trans (hpi p _ hp)
  · exact (if_pos ((hE _).2 (.inr ⟨p.cell, p.mem_faces, hp⟩))).trans (hpo p _ hp)

include hA hsym in
/-- The factor of an edge of a line is an entry of its matrix. -/
theorem lineAt_eq_edgeMatrix (E : NetEnds k) (e : LineCell K) :
    c.lineAt E α e = c.edgeMatrix A e (c.siteIndexAt E α e (head e))
      (c.siteIndexAt E α e (tail e)) := by
  rw [edgeMatrix_eq c A e (hsym e _ (head_mem e)) (hsym e _ (tail_mem e))]
  unfold lineAt edgeMap rotationMap sheetsProd sheetVec
  rw [dif_pos (hsym e _ (head_mem e)), dif_pos ((hsym e _ (tail_mem e)).mul_left _)]
  simp only [Module.End.mul_apply, LinearEquiv.coe_coe,
    fun i => flagIndex_eq_of_slot hA ((c.marking e).number.symm i).2
      (by simpa using e.card_eq : e.cell.card = 2)]

include hE hfi hfo hli hlo hne hK hvi hvo hsym hpi hpo in
open Classical in
/-- The value of choices on a complex with two coloured ends is their state sum. -/
theorem netValue_eq_stateSum (hone : c.IsContractedOnce fi fo M N) :
    c.netValue E = c.stateSum fi fo a b := by
  let J := Flag K ⊕ (LineVertex K M N fi fo ⊕
    (Σ z : PointVertex K, LineCell z.1.2.sphere))
  let slot : J → Slot := Sum.elim flagSlot
    (Sum.elim (fun z => .inr (∅, z.1.1)) fun q => .inr (q.2.cell, q.1.1.1))
  let rk : J → ℕ := Sum.elim (fun f => f.1.label.rank)
    (Sum.elim (fun z => z.1.2.rank) fun q => q.2.label.rank)
  have := Fintype.ofFinite J
  have := Fintype.ofFinite (LineVertex K M N fi fo)
  have := Fintype.ofFinite (PointVertex K)
  have := fun z : PointVertex K => Fintype.ofFinite (LineCell z.1.2.sphere)
  have := Fintype.ofFinite (∀ f : Flag K, Fin f.1.label.rank)
  have := Fintype.ofFinite (∀ i : Incidence K, Fin i.1.label.rank)
  have := Fintype.ofFinite (LineCell K)
  have := fun z : PointVertex K => Fintype.ofFinite (PointColouring z.1.2.sphere)
  have hinj : Function.Injective slot := by
    rintro (⟨t, e, he⟩ | ⟨⟨v, x⟩, hz⟩ | ⟨⟨⟨v, x⟩, hz⟩, p⟩)
        (⟨t', e', he'⟩ | ⟨⟨v', x'⟩, hz'⟩ | ⟨⟨⟨v', x'⟩, hz'⟩, p'⟩) h <;>
      simp only [slot, flagSlot, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
        Prod.mk.injEq, reduceCtorEq] at h
    · obtain rfl := SurfaceCell.ext_cell h.1
      obtain rfl := h.2
      rfl
    · obtain rfl := h.2
      cases hz.1.symm.trans hz'.1
      rfl
    · exact absurd h.1.symm (card_pos.1 (by have := p'.card_eq; omega)).ne_empty
    · exact absurd h.1 (card_pos.1 (by have := p.card_eq; omega)).ne_empty
    · obtain rfl := h.2
      cases hz.symm.trans hz'
      obtain rfl := LineCell.ext_cell h.1
      rfl
  have hrk : ∀ j, netRank K (slot j) = rk j := by
    rintro (f | z | q)
    · simp only [slot, rk, Sum.elim_inl, flagSlot, netRank, slotRank, f.1.label_eq]
      rfl
    · simp only [slot, rk, Sum.elim_inl, Sum.elim_inr, netRank, z.2.1]
      rfl
    · obtain ⟨z, p⟩ := q
      simp only [slot, rk, Sum.elim_inr, netRank, z.2]
      change (match z.1.2.sphere.label p.cell with
        | some ⟨1, y⟩ => LineMultimodule.rank y
        | _ => 0) = p.label.rank
      rw [p.label_eq]
      rfl
  have hslots : netSlots K E = univ.image slot := by
    ext i
    simp only [netSlots, mem_union, mem_image, mem_filter, mem_product, mem_biUnion,
      mem_faceFinset, mem_vertexFinset, mem_univ, true_and]
    constructor
    · rintro ((⟨⟨s, e⟩, ⟨-, hc, hs⟩, rfl⟩ | ⟨v, ⟨-, ⟨x, hx⟩, hv⟩, rfl⟩) | ⟨v, -, hi⟩)
      · obtain ⟨hes, hc3, σ, hσ⟩ := mem_edgeTriangles.1 hs
        exact ⟨.inl ⟨SurfaceCell.mk s σ hσ (by rw [hc3]), e, hes, hc⟩, rfl⟩
      · exact ⟨.inr (.inl ⟨(v, x), hx, fun h => hv ((hE _).2 (.inl h)),
          fun h => hv ((hE _).2 (.inr h))⟩), rfl⟩
      · split at hi
        · next x hx =>
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
          obtain ⟨-, y, hy, hc⟩ := mem_filter.1 hp
          exact ⟨.inr (.inr ⟨⟨(v, x), hx⟩, LineCell.mk p y hy hc⟩), rfl⟩
        · simp at hi
    · rintro ⟨f | z | q, rfl⟩
      · obtain ⟨t, e, hes, hc⟩ := f
        refine .inl (.inl ⟨(t.cell, e), ⟨⟨t.mem_faces, ?_⟩, hc, mem_edgeTriangles.2
          ⟨hes, by simpa using t.card_eq, _, t.label_eq⟩⟩, rfl⟩)
        exact K.isSome_of_subset t.mem_faces hes (card_pos.1 (hc ▸ two_pos : 0 < e.card))
      · exact .inl (.inr ⟨z.1.1, ⟨mem_faces.2 (by rw [z.2.1]; rfl), ⟨_, z.2.1⟩,
          fun h => ((hE _).1 h).elim z.2.2.1 z.2.2.2⟩, rfl⟩)
      · refine .inr ⟨q.1.1.1, mem_faces.2 (by rw [q.1.2]; rfl), ?_⟩
        simp only [q.1.2]
        exact mem_image.2 ⟨q.2.cell, mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
          (mem_faces.2 (by rw [q.2.label_eq]; rfl)),
          _, q.2.label_eq, q.2.card_eq⟩, rfl⟩
  let G : (∀ j, Fin (rk j)) → k := fun u => c.regionWeight M N fi fo *
    (c.surfaceFactor fi fo a b (fun f => u (.inl f)) *
      ((∏ z : PointVertex K, z.1.2.element (K.orient {z.1.1}) fun p => u (.inr (.inr ⟨z, p⟩))) *
        ∏ e : LineCell K, c.edgeMatrix (fun f => u (.inl f)) e
          (siteIndex fi fo a b (fun z => u (.inr (.inl z)))
            (fun z p => u (.inr (.inr ⟨z, p⟩)))
            ((Equiv.ofBijective _ hone).symm ⟨e, head e, head_mem e⟩))
          (siteIndex fi fo a b (fun z => u (.inr (.inl z)))
            (fun z p => u (.inr (.inr ⟨z, p⟩)))
            ((Equiv.ofBijective _ hone).symm ⟨e, tail e, tail_mem e⟩))))
  rw [netValue, hslots, indexSum_image (f := G) hinj rk hrk fun u α hu _ => ?_,
    c.stateSum_eq_sum]
  · refine ((mul_sum _ _ _).symm.trans (congrArg (_ * ·) ?_))
    simp only [c.summand_eq_mul, ← mul_sum,
      fun A => c.sum_edgeFactor fi fo hone a b A]
    simp only [mul_sum]
    simp only [← Fintype.sum_prod_type']
    let e₁ : (∀ j, Fin (rk j)) ≃ (∀ f : Flag K, Fin f.1.label.rank) ×
        (∀ z : LineVertex K M N fi fo, Fin z.1.2.rank) ×
        (∀ z : PointVertex K, PointColouring z.1.2.sphere) :=
      { toFun := fun u => (fun f => u (.inl f), fun z => u (.inr (.inl z)),
          fun z p => u (.inr (.inr ⟨z, p⟩)))
        invFun := fun p j => match j with
          | .inl f => p.1 f
          | .inr (.inl z) => p.2.1 z
          | .inr (.inr q) => p.2.2 q.1 q.2
        left_inv := fun u => funext fun j => by rcases j with f | z | q <;> rfl
        right_inv := fun p => rfl }
    exact Fintype.sum_equiv e₁ _ _ fun _ => rfl
  · have hA : ∀ f : Flag K, α (flagSlot f) = (u (.inl f) : ℕ) := fun f => hu (.inl f)
    have hY : ∀ z : LineVertex K M N fi fo,
        α (.inr (∅, z.1.1)) = (u (.inr (.inl z)) : ℕ) := fun z => hu (.inr (.inl z))
    have hY' : ∀ (z : PointVertex K) (p : LineCell z.1.2.sphere),
        α (.inr (p.cell, z.1.1)) = (u (.inr (.inr ⟨z, p⟩)) : ℕ) :=
      fun z p => hu (.inr (.inr ⟨z, p⟩))
    have hpt : ∀ z : PointVertex K, pointAt α z =
        z.1.2.element (K.orient {z.1.1}) fun p => u (.inr (.inr ⟨z, p⟩)) := fun z => by
      have h : ∀ p : LineCell z.1.2.sphere, α (.inr (p.cell, z.1.1)) < p.label.rank :=
        fun p => (hY' z p).trans_lt (u (.inr (.inr ⟨z, p⟩))).2
      rw [pointAt, dif_pos h]
      exact congrArg _ (funext fun p => Fin.ext (hY' z p))
    have hline : ∀ e : LineCell K, c.lineAt E α e = c.edgeMatrix (fun f => u (.inl f)) e
        (siteIndex fi fo a b (fun z => u (.inr (.inl z)))
          (fun z p => u (.inr (.inr ⟨z, p⟩)))
          ((Equiv.ofBijective _ hone).symm ⟨e, head e, head_mem e⟩))
        (siteIndex fi fo a b (fun z => u (.inr (.inl z)))
          (fun z p => u (.inr (.inr ⟨z, p⟩)))
          ((Equiv.ofBijective _ hone).symm ⟨e, tail e, tail_mem e⟩)) :=
      fun e => by
      have key : ∀ i : Incidence K, c.siteIndexAt E α i.1 i.2.1 =
          siteIndex fi fo a b (fun z => u (.inr (.inl z)))
            (fun z p => u (.inr (.inr ⟨z, p⟩)))
            ((Equiv.ofBijective _ hone).symm i) := fun i => by
        obtain ⟨p, rfl⟩ := (Equiv.ofBijective _ hone).surjective i
        rw [Equiv.symm_apply_apply]
        exact siteIndexAt_siteIncidence hE hli hlo c hY hY' hpi hpo p
      rw [lineAt_eq_edgeMatrix hA c hsym E e,
        key ⟨e, head e, head_mem e⟩, key ⟨e, tail e, tail_mem e⟩]
    have := Fintype.ofFinite (SurfaceCell K)
    simp only [G, netSummand, faceAt, surfaceFactor, prod_mul_distrib]
    rw [prod_triangleAt hE hA c, prod_edgeAt hE hA hfi hfo hli hlo hne hK hvi hvo,
      prod_regionAt hE c,
      finprod_congr hline, finprod_eq_prod_of_fintype (fun e : LineCell K => _), finprod_congr hpt,
      finprod_eq_prod_of_fintype (fun z : PointVertex K => _)]
    ring

end DefectTQFT

end
