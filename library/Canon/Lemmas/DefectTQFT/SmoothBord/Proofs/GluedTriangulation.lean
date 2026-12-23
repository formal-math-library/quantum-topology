import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedGluing
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedExistence
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Triangulation.RealizationSupport

/-!
# Gluing triangulated bordisms

Two triangulated bordisms with a common end amalgamate to a triangulation of the glued bordism if in
one of them only the simplices of this end have all their vertices there.

## Main results

* `DefectTQFT.BordismTriangulation.exists_gluedTriangulation`: the triangulation.
* `DefectTQFT.SmoothedBordism.exists_gluedBordism`: the same with smoothed coordinates.
* `DefectTQFT.BordismTriangulation.isFull_of_isAmalgam`: when the ends of the gluing are full.
-/

open Function AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

/-- The simplex of a point whose coordinates vanish at all but some of the vertices. -/
theorem TriangulationB.support_of_eq_extend {M : Type*} [TopologicalSpace M]
    {T : TriangulationB M} {N : ℕ} {ι : Fin N → Fin T.numVertices} (hι : Injective ι)
    {p : T.complex.stdRealization} {z : Fin N → ℝ}
    (hp : (p : Fin T.numVertices → ℝ) = extend ι z 0) :
    (Finset.univ.filter fun u => z u ≠ 0).image ι ∈ T.faces ∧
      z ∈ closedFace (Finset.univ.filter fun u => z u ≠ 0) := by
  have hz : ∀ u, (p : Fin T.numVertices → ℝ) (ι u) = z u := fun u =>
    (congrFun hp _).trans (hι.extend_apply _ _ u)
  have hS : (Finset.univ.filter fun u => z u ≠ 0).image ι =
      Finset.univ.filter fun v => (p : _ → ℝ) v ≠ 0 := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hv => ?_⟩
    · rintro ⟨u, hu, rfl⟩
      rwa [hz]
    · by_cases hv' : ∃ u, ι u = v
      · obtain ⟨u, rfl⟩ := hv'
        exact ⟨u, by rwa [hz] at hv, rfl⟩
      · exact absurd ((congrFun hp v).trans (extend_apply' _ _ _ hv')) hv
  have h := (comp_mem_closedFace_image hι (hS.symm ▸ mem_closedFace_support p)).1
  rw [show (p : _ → ℝ) ∘ ι = z from funext hz] at h
  exact ⟨hS ▸ support_mem_faces p, h⟩

namespace DefectTQFT

variable {m : ℕ} {X Y Z : BordismB.ClosedOrientedManifold m} {W₁ : BordismB X Y}
  {W₂ : BordismB Y Z} {V : BordismB X Z} {j₁ : W₁.carrier → V.carrier}
  {j₂ : W₂.carrier → V.carrier}

namespace BordismTriangulation

variable {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {τ₃ : OrderedTriangulation Z}

/-- Points with a common image in the gluing are those with equal coordinates at the common vertices
and zero coordinates elsewhere. -/
theorem apply_eq_iff (hG : BordismB.IsGluing W₁ W₂ V j₁ j₂) (t₁ : BordismTriangulation W₁ τ₁ τ₂)
    (t₂ : BordismTriangulation W₂ τ₂ τ₃)
    (h : (∀ s, s.image t₁.outVertex ∈ t₁.toTriangulation.faces → s ∈ τ₂.toTriangulation.faces) ∨
      ∀ s, s.image t₂.inVertex ∈ t₂.toTriangulation.faces → s ∈ τ₂.toTriangulation.faces)
    (p : t₁.toTriangulation.complex.stdRealization)
    (q : t₂.toTriangulation.complex.stdRealization) :
    j₁ (t₁.toTriangulation.toHomeomorph p) = j₂ (t₂.toTriangulation.toHomeomorph q) ↔
      ∃ z : Fin τ₂.toTriangulation.numVertices → ℝ,
        (p : Fin t₁.toTriangulation.numVertices → ℝ) = extend t₁.outVertex z 0 ∧
        (q : Fin t₂.toTriangulation.numVertices → ℝ) = extend t₂.inVertex z 0 := by
  classical
  have ho := t₁.strictMono_outVertex.injective
  have hi := t₂.strictMono_inVertex.injective
  have key : ∀ y : τ₂.toTriangulation.complex.stdRealization,
      ∃ (p' : t₁.toTriangulation.complex.stdRealization)
        (q' : t₂.toTriangulation.complex.stdRealization),
      (p' : Fin t₁.toTriangulation.numVertices → ℝ) = extend t₁.outVertex (y : _ → ℝ) 0 ∧
      (q' : Fin t₂.toTriangulation.numVertices → ℝ) = extend t₂.inVertex (y : _ → ℝ) 0 ∧
      t₁.toTriangulation.toHomeomorph p' = W₁.outEnd (τ₂.toTriangulation.toHomeomorph y) ∧
      t₂.toTriangulation.toHomeomorph q' = W₂.inEnd (τ₂.toTriangulation.toHomeomorph y) :=
    fun y => by
    obtain ⟨p', hp'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization ho t₁.outVertex_mem y
    obtain ⟨q', hq'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization hi t₂.inVertex_mem y
    exact ⟨p', q', hp', hq',
      t₁.outVertex_apply y p' _ ((BordismB.halfLine_coord_eq_zero_iff _).2 rfl) fun v =>
        (congrFun hp' _).trans (ho.extend_apply _ _ v),
      t₂.inVertex_apply y q' _ ((BordismB.halfLine_coord_eq_zero_iff _).2 rfl) fun v =>
        (congrFun hq' _).trans (hi.extend_apply _ _ v)⟩
  constructor
  · intro h
    obtain ⟨n, hn₁, hn₂⟩ := (hG.eq_iff _ _).1 h
    obtain ⟨y, rfl⟩ := τ₂.toTriangulation.toHomeomorph.surjective n
    obtain ⟨p', q', hp', hq', h₁, h₂⟩ := key y
    obtain rfl : p = p' := t₁.toTriangulation.toHomeomorph.injective (hn₁.trans h₁.symm)
    obtain rfl : q = q' := t₂.toTriangulation.toHomeomorph.injective (hn₂.trans h₂.symm)
    exact ⟨y, hp', hq'⟩
  · rintro ⟨z, hp, hq⟩
    obtain ⟨h₁, hz⟩ := TriangulationB.support_of_eq_extend ho hp
    have h₂ := (TriangulationB.support_of_eq_extend hi hq).1
    obtain ⟨p', q', hp', hq', h₁, h₂⟩ := key ⟨z, closedFace_subset_realization
      τ₂.toTriangulation.complex (h.elim (fun h => h _ h₁) fun h => h _ h₂) hz⟩
    rw [show p = p' from Subtype.ext (hp.trans hp'.symm),
      show q = q' from Subtype.ext (hq.trans hq'.symm), h₁, h₂]
    exact (hG.eq_iff _ _).2 ⟨_, rfl, rfl⟩

/-- Two triangulated bordisms with a common end have a gluing if in one of them only the simplices
of this end have all their vertices there. -/
theorem exists_gluedTriangulation (hG : BordismB.IsGluing W₁ W₂ V j₁ j₂)
    (t₁ : BordismTriangulation W₁ τ₁ τ₂) (t₂ : BordismTriangulation W₂ τ₂ τ₃)
    (h : (∀ s, s.image t₁.outVertex ∈ t₁.toTriangulation.faces → s ∈ τ₂.toTriangulation.faces) ∨
      ∀ s, s.image t₂.inVertex ∈ t₂.toTriangulation.faces → s ∈ τ₂.toTriangulation.faces) :
    ∃ (t : BordismTriangulation V τ₁ τ₃)
      (g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices)
      (g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices),
      TriangulationB.IsAmalgam t.toTriangulation j₁ j₂ t₁.outVertex t₂.inVertex g₁ g₂ ∧
        t.inVertex = g₁ ∘ t₁.inVertex ∧ t.outVertex = g₂ ∘ t₂.outVertex := by
  obtain ⟨T, g₁, g₂, hA⟩ := TriangulationB.exists_isAmalgam hG.continuous_left hG.continuous_right
    hG.injective_left hG.injective_right
    (fun y => (Set.mem_union _ _ _).1 (hG.range_union.symm ▸ Set.mem_univ y))
    t₁.outVertex t₂.inVertex t₁.strictMono_outVertex.injective t₂.strictMono_inVertex.injective
    (fun u v => t₁.strictMono_outVertex.lt_iff_lt.trans t₂.strictMono_inVertex.lt_iff_lt.symm)
    (apply_eq_iff hG t₁ t₂ h)
  have hT : T.IsOfClass (𝓡∂ (m + 1)) 1 := hA.isOfClass t₁.isOfClass t₂.isOfClass
    (hG.contMDiff_left.of_le (by simp)) hG.injective_mfderiv_left
    (hG.contMDiff_right.of_le (by simp)) hG.injective_mfderiv_right
  obtain ⟨ε, hε⟩ := hT.exists_signedChain_isFundamentalCycle V.orientation
    finrank_euclideanSpace_fin
  refine ⟨{
    toTriangulation := T
    isOfClass := hT
    sign := ε
    isFundamentalCycle := hε
    inVertex := g₁ ∘ t₁.inVertex
    outVertex := g₂ ∘ t₂.outVertex
    strictMono_inVertex := hA.strictMono₀.comp t₁.strictMono_inVertex
    strictMono_outVertex := hA.strictMono₁.comp t₂.strictMono_outVertex
    inVertex_mem := fun s hs => by
      rw [← Finset.image_image]
      exact hA.mem₀ _ (t₁.inVertex_mem s hs)
    outVertex_mem := fun s hs => by
      rw [← Finset.image_image]
      exact hA.mem₁ _ (t₂.outVertex_mem s hs)
    inVertex_apply := fun y y' t ht h => ?_
    outVertex_apply := fun y y' t ht h => ?_ }, g₁, g₂, hA, rfl, rfl⟩
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      t₁.strictMono_inVertex.injective t₁.inVertex_mem y
    have hval : ∀ v, (w : _ → ℝ) (t₁.inVertex v) = (y : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (t₁.strictMono_inVertex.injective.extend_apply _ _ v)
    rw [hA.apply₀ w y' (TriangulationB.apply_eq_of_comp_eq hA.strictMono₀.injective
      t₁.strictMono_inVertex.injective y w y' hval h), t₁.inVertex_apply y w t ht hval]
    obtain ⟨ε, hε, he⟩ := hG.exists_inCollar
    exact he _ (by rw [ht]; exact hε)
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      t₂.strictMono_outVertex.injective t₂.outVertex_mem y
    have hval : ∀ v, (w : _ → ℝ) (t₂.outVertex v) = (y : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (t₂.strictMono_outVertex.injective.extend_apply _ _ v)
    rw [hA.apply₁ w y' (TriangulationB.apply_eq_of_comp_eq hA.strictMono₁.injective
      t₂.strictMono_outVertex.injective y w y' hval h), t₂.outVertex_apply y w t ht hval]
    obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
    exact he _ (by rw [ht]; exact hε)

variable {t : BordismTriangulation V τ₁ τ₃} {t₁ : BordismTriangulation W₁ τ₁ τ₂}
  {t₂ : BordismTriangulation W₂ τ₂ τ₃}
  {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  (hA : TriangulationB.IsAmalgam t.toTriangulation j₁ j₂ t₁.outVertex t₂.inVertex g₁ g₂)
  (hin : t.inVertex = g₁ ∘ t₁.inVertex) (hout : t.outVertex = g₂ ∘ t₂.outVertex)

include hA hin hout in
/-- The ends of a gluing are disjoint if those of its first part are. -/
theorem ne_of_isAmalgam (h : ∀ a b, t₁.inVertex a ≠ t₁.outVertex b) (a b) :
    t.inVertex a ≠ t.outVertex b := by
  rw [hin, hout]
  intro hab
  obtain ⟨u, hu, -⟩ := hA.inter _ _ hab
  exact h a u hu.symm

include hA hin in
/-- The incoming end of a gluing is full if that of its first part is. -/
theorem inVertex_reflect_of_isAmalgam (h₁ : ∀ a b, t₁.inVertex a ≠ t₁.outVertex b)
    (h₂ : ∀ s, s.image t₁.inVertex ∈ t₁.toTriangulation.faces → s ∈ τ₁.toTriangulation.faces)
    (s) (hs : s.image t.inVertex ∈ t.toTriangulation.faces) : s ∈ τ₁.toTriangulation.faces := by
  rw [hin] at hs
  rcases hA.exists_mem _ hs with ⟨r, hr, h⟩ | ⟨r, hr, h⟩
  · rw [← Finset.image_image] at h
    exact h₂ s (Finset.image_injective hA.strictMono₀.injective h ▸ hr)
  · obtain ⟨v, hv⟩ := t₂.toTriangulation.nonempty_of_mem r hr
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem g₂ hv)
    obtain ⟨u, hu, -⟩ := hA.inter _ _ ha
    exact absurd hu.symm (h₁ a u)

include hA hin hout in
/-- The ends of a gluing are full if the incoming end of its first part and the outgoing end of the
second are full and disjoint from the common end. -/
theorem isFull_of_isAmalgam (h₁ : ∀ a b, t₁.inVertex a ≠ t₁.outVertex b)
    (h₁' : ∀ s, s.image t₁.inVertex ∈ t₁.toTriangulation.faces → s ∈ τ₁.toTriangulation.faces)
    (h₂ : ∀ a b, t₂.inVertex a ≠ t₂.outVertex b)
    (h₂' : ∀ s, s.image t₂.outVertex ∈ t₂.toTriangulation.faces → s ∈ τ₃.toTriangulation.faces) :
    t.IsFull := by
  refine ⟨inVertex_reflect_of_isAmalgam hA hin h₁ h₁', fun s hs => ?_,
    ne_of_isAmalgam hA hin hout h₁, fun a b hab => ?_⟩
  · rw [hout] at hs
    rcases hA.exists_mem _ hs with ⟨r, hr, h⟩ | ⟨r, hr, h⟩
    · obtain ⟨v, hv⟩ := t₁.toTriangulation.nonempty_of_mem r hr
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem g₁ hv)
      obtain ⟨u, -, hu⟩ := hA.inter _ _ hb.symm
      exact absurd hu (h₂ u b)
    · rw [← Finset.image_image] at h
      exact h₂' s (Finset.image_injective hA.strictMono₁.injective h ▸ hr)
  · rw [hin, hout] at hab
    rcases hA.exists_mem _ hab with ⟨r, -, h⟩ | ⟨r, -, h⟩
    · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (h ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self ((g₂ ∘ t₂.outVertex) b)))
      obtain ⟨u, -, hu⟩ := hA.inter _ _ hc
      exact h₂ u b hu
    · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (h ▸ Finset.mem_insert_self
        ((g₁ ∘ t₁.inVertex) a) _)
      obtain ⟨u, hu, -⟩ := hA.inter _ _ hc.symm
      exact h₁ a u hu.symm

end BordismTriangulation

/-- Two triangulated bordisms with smoothed coordinates and a common end have a gluing if in one of
them only the simplices of this end have all their vertices there. -/
theorem SmoothedBordism.exists_gluedBordism {s : SmoothedTriangulation X}
    {t : SmoothedTriangulation Y} {r : SmoothedTriangulation Z}
    (hG : BordismB.IsGluing W₁ W₂ V j₁ j₂) (u₁ : SmoothedBordism W₁ s t)
    (u₂ : SmoothedBordism W₂ t r)
    (h : (∀ a, a.image u₁.outVertex ∈ u₁.toTriangulation.faces → a ∈ t.toTriangulation.faces) ∨
      ∀ a, a.image u₂.inVertex ∈ u₂.toTriangulation.faces → a ∈ t.toTriangulation.faces) :
    ∃ (u : SmoothedBordism V s r)
      (g₁ : Fin u₁.toTriangulation.numVertices → Fin u.toTriangulation.numVertices)
      (g₂ : Fin u₂.toTriangulation.numVertices → Fin u.toTriangulation.numVertices),
      TriangulationB.IsAmalgam u.toTriangulation j₁ j₂ u₁.outVertex u₂.inVertex g₁ g₂ ∧
        u.inVertex = g₁ ∘ u₁.inVertex ∧ u.outVertex = g₂ ∘ u₂.outVertex ∧
        (∀ x, u.coord (j₁ x) = extend g₁ (u₁.coord x) 0) ∧
        ∀ x, u.coord (j₂ x) = extend g₂ (u₂.coord x) 0 := by
  obtain ⟨u, g₁, g₂, hA, hin, hout⟩ := BordismTriangulation.exists_gluedTriangulation hG
    u₁.toBordismTriangulation u₂.toBordismTriangulation h
  obtain ⟨l, hl, hl₁, hl₂⟩ := BordismTriangulation.IsSmoothed.exists_glue (smoothingError_pos m)
    t.isSmoothed.contMDiff u₁.isSmoothed u₂.isSmoothed hG hA hin hout
  exact ⟨⟨u, l, hl⟩, g₁, g₂, hA, hin, hout, hl₁, hl₂⟩

end DefectTQFT

end
