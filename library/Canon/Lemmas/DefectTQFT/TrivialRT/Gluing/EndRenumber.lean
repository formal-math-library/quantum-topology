/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.TrivialRT
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Parts

/-!
# A renumbered end

A decoration whose outgoing end is read on a renumbered copy of a surface is one with that end
read on the surface, with the same state sum at colourings that agree along the renumbering.

## Main results

* `DefectTQFT.Decoration.exists_renumber_out`: the decoration read on the surface.
* `DefectTQFT.GraphChoices.stateSum_renumber_out`: the two state sums.
* `DefectTQFT.stateSum_renumber`: the cylinder read on a renumbering carries colourings along it.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k]

/-- The edges of a renumbered surface are those of the surface. -/
theorem surfaceCell_map_bijective {J : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ}
    (hf : Set.InjOn f J.vertices) :
    Function.Bijective (isPartAlong_map hf).surfaceCell := by
  refine ⟨(isPartAlong_map hf).surfaceCell_injective, fun t => ?_⟩
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces t.mem_faces
  obtain ⟨w, hw, rfl⟩ := (vertices_map hf).le (mem_vertices_of_mem t.mem_faces hv)
  exact (isPartAlong_map hf).exists_surfaceCell t hw hv

/-- The points of a renumbered surface are those of the surface. -/
theorem lineCell_map_bijective {J : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ}
    (hf : Set.InjOn f J.vertices) :
    Function.Bijective (isPartAlong_map hf).lineCell := by
  refine ⟨(isPartAlong_map hf).lineCell_injective, fun p => ?_⟩
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces p.mem_faces
  obtain ⟨w, hw, rfl⟩ := (vertices_map hf).le (mem_vertices_of_mem p.mem_faces hv)
  exact (isPartAlong_map hf).exists_lineCell p hw hv

variable {K : StratifiedComplex (trivialRTLabel k) 0}
  {L M : StratifiedComplex (trivialRTLabel k) 1} {fi fo fo' f : ℕ → ℕ}

/-- The simplices of an end and of the renumbered end have the same images. -/
theorem image_faces_renumber (hf : Set.InjOn f M.vertices)
    (ho : ∀ v ∈ M.vertices, fo' (f v) = fo v) :
    (·.image fo') '' (M.map f).faces = (·.image fo) '' M.faces := by
  have key : ∀ s ∈ M.faces, (s.image f).image fo' = s.image fo := fun s hs => by
    rw [image_image]
    exact image_congr fun v hv => ho v (mem_vertices_of_mem hs hv)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
    exact ⟨s, hs, (key s hs).symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s.image f, (mem_faces_map hf).2 ⟨s, hs, rfl⟩, key s hs⟩

/-- The state sum with the outgoing end read on a renumbering of it. -/
theorem GraphChoices.stateSum_renumber_out (c : GraphChoices K) (hf : Set.InjOn f M.vertices)
    (ho : ∀ v ∈ M.vertices, fo' (f v) = fo v) {μ : ObjectMarking M} {ν : ObjectMarking (M.map f)}
    {b : ObjectColouring M} {b' : ObjectColouring (M.map f)} (hb : AgreeAlong f μ b ν b')
    (a : ObjectColouring L) :
    c.stateSum fi fo' a b' = c.stateSum fi fo a b := by
  have key : ∀ s ∈ M.faces, (s.image f).image fo' = s.image fo := fun s hs => by
    rw [image_image]
    exact image_congr fun v hv => ho v (mem_vertices_of_mem hs hv)
  have hE := image_faces_renumber hf ho
  have hw : simplexWeight L (M.map f) fi fo' = simplexWeight L M fi fo := by
    funext s
    unfold simplexWeight
    rw [hE]
  have hS : ∀ x, surfaceEndWeight (K := K) x fo' False b' = surfaceEndWeight x fo False b := by
    intro x
    refine (finprod_eq_of_bijective
      (fun q : {q : SurfaceCell M × SurfaceCell K // q.1.cell.image fo ⊆ q.2.cell} =>
        (⟨((isPartAlong_map hf).surfaceCell q.1.1, q.1.2),
          show (q.1.1.cell.image f).image fo' ⊆ q.1.2.cell by
            rw [key _ q.1.1.mem_faces]; exact q.2⟩ :
          {q : SurfaceCell (M.map f) × SurfaceCell K // q.1.cell.image fo' ⊆ q.2.cell}))
      ⟨fun q q' he => ?_, fun ⟨⟨s, t⟩, hst⟩ => ?_⟩ fun q => ?_).symm
    · have h1 := congrArg (fun r => r.1) he
      exact Subtype.ext (Prod.ext ((surfaceCell_map_bijective hf).1 (congrArg Prod.fst h1))
        (congrArg (fun r => r.2) h1))
    · obtain ⟨s₀, rfl⟩ := (surfaceCell_map_bijective hf).2 s
      exact ⟨⟨(s₀, t), by rw [← key _ s₀.mem_faces]; exact hst⟩, rfl⟩
    · have hcol : (b'.1 ((isPartAlong_map hf).surfaceCell q.1.1) : ℕ) = b.1 q.1.1 := hb.1 _ _ rfl
      simp only [if_false, hcol]
      rw [show ((isPartAlong_map hf).surfaceCell q.1.1).cell.image fo' = q.1.1.cell.image fo from
        key _ q.1.1.mem_faces]
  have hL : ∀ x, c.lineEndWeight x fo' b' = c.lineEndWeight x fo b := by
    intro x
    refine (finprod_eq_of_bijective
      (fun q : {q : LineCell M × (Σ e : LineCell K, {v : ℕ // v ∈ e.cell}) //
          q.1.cell.image fo = {q.2.2.1}} =>
        (⟨((isPartAlong_map hf).lineCell q.1.1, q.1.2), (key _ q.1.1.mem_faces).trans q.2⟩ :
          {q : LineCell (M.map f) × (Σ e : LineCell K, {v : ℕ // v ∈ e.cell}) //
            q.1.cell.image fo' = {q.2.2.1}}))
      ⟨fun q q' he => ?_, fun ⟨⟨s, t⟩, hst⟩ => ?_⟩ fun q => ?_).symm
    · have h1 := congrArg (fun r => r.1) he
      exact Subtype.ext (Prod.ext ((lineCell_map_bijective hf).1 (congrArg Prod.fst h1))
        (congrArg (fun r => r.2) h1))
    · obtain ⟨s₀, rfl⟩ := (lineCell_map_bijective hf).2 s
      exact ⟨⟨(s₀, t), (key _ s₀.mem_faces).symm.trans hst⟩, rfl⟩
    · have hcol : (b'.2 ((isPartAlong_map hf).lineCell q.1.1) : ℕ) = b.2 q.1.1 := (hb.2 _ _ rfl).1
      simp only [hcol]
  have hV : ∀ x, (∏ᶠ z : LineVertex K L (M.map f) fi fo',
      c.lineVertexWeight L (M.map f) fi fo' x z) =
      ∏ᶠ z : LineVertex K L M fi fo, c.lineVertexWeight L M fi fo x z := fun x =>
    finprod_eq_of_bijective _ (Equiv.subtypeEquivRight fun p : ℕ × LineMultimodule k => by
      rw [hE]).bijective fun z => rfl
  simp only [GraphChoices.stateSum, regionWeight, triangleWeight, triangleExponent, edgeWeight,
    hw, hS, hL, hV]

/-- A decoration with the outgoing end read on a renumbering, read on the surface. -/
theorem Decoration.exists_renumber_out (hf : Set.InjOn f M.vertices)
    (ho : ∀ v ∈ M.vertices, fo' (f v) = fo v) {lam : ObjectMarking L} {μ : ObjectMarking M}
    {ν : ObjectMarking (M.map f)} {b : ObjectColouring M} {b' : ObjectColouring (M.map f)}
    (hb : AgreeAlong f μ b ν b') (d' : Decoration K fi fo' lam ν) :
    ∃ d : Decoration K fi fo lam μ, d.1 = d'.1 := by
  have key : ∀ s ∈ M.faces, (s.image f).image fo' = s.image fo := fun s hs => by
    rw [image_image]
    exact image_congr fun v hv => ho v (mem_vertices_of_mem hs hv)
  refine ⟨⟨d'.1, d'.turn_isSymmetry, d'.anchor_mem, fun v x hv hi' ho' => ?_, d'.2.2.2.2.1,
    fun e p v t t₀ t₁ hp he hj ht => ?_, d'.2.2.2.2.2.2⟩, rfl⟩
  · exact d'.2.2.2.1 v x hv hi' (by rwa [image_faces_renumber hf ho])
  · have hm := isPartAlong_map hf
    have hpt : (hm.lineCell p).cell ⊆ (hm.surfaceCell t₀.1).cell := image_subset_image t₀.2
    have hν := (hb.2 p (hm.lineCell p) rfl).2 t₀ ⟨hm.surfaceCell t₀.1, hpt⟩ rfl
    refine (d'.2.2.2.2.2.1 e (hm.lineCell p) v t ⟨hm.surfaceCell t₀.1, hpt⟩ t₁
      ((key _ p.mem_faces).trans hp) he hj ?_).trans hν
    change (t₀.1.cell.image f).image fo' ⊆ t₁.cell
    rw [key _ t₀.1.mem_faces]
    exact ht

/-- The cylinder read on a renumbering carries colourings along it. -/
theorem stateSum_renumber {M N : DefectObj (trivialRTData k)}
    {f : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f)
    {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex} {a : ObjectColouring M.complex}
    {b : ObjectColouring M.complex} {b' : ObjectColouring N.complex}
    (hb : AgreeAlong f μ b ν b')
    (d : Decoration (Prebordism.cylinder M).complex (Prebordism.cylinder M).inMap
      (Prebordism.cylinder M).outMap μ μ)
    (d' : Decoration (Prebordism.renumber M N f).complex (Prebordism.renumber M N f).inMap
      (Prebordism.renumber M N f).outMap μ ν) :
    d'.1.stateSum (Prebordism.renumber M N f).inMap (Prebordism.renumber M N f).outMap a b' =
      d.1.stateSum (Prebordism.cylinder M).inMap (Prebordism.cylinder M).outMap a b := by
  obtain ⟨Nc, hNm⟩ := N
  simp only at hN
  subst hN
  have ho : ∀ v ∈ M.complex.vertices,
      (fun w => 3 * Function.invFunOn f M.complex.vertices w + 2) (f v) = 3 * v + 2 := fun v hv =>
    congrArg (fun w => 3 * w + 2) (hf.leftInvOn_invFunOn hv)
  obtain ⟨d₀, hd₀⟩ := Decoration.exists_renumber_out (fo := fun v => 3 * v + 2)
    (fo' := fun w => 3 * Function.invFunOn f M.complex.vertices w + 2) hf ho hb d'
  refine (d'.1.stateSum_renumber_out (fo := fun v => 3 * v + 2)
    (fo' := fun w => 3 * Function.invFunOn f M.complex.vertices w + 2) hf ho hb a).trans ?_
  rw [← hd₀]
  exact congrFun (congrFun
    (Decoration.stateSum_eq (Prebordism.isDecorated_cylinder M) d₀ d) a) b

end DefectTQFT

end
