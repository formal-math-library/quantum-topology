/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TriangulationValue
import Canon.Lemmas.Triangulation.Amalgam

/-!
# The edges of an amalgamated triangulation

The edges of a triangulation amalgamated from two pieces are those of the pieces, those of the
common part counted once.

## Main results

* `DefectTQFT.SurgeryHQFT.edgeProduct_amalgam`: products over the edges.
-/

open Function AbstractSimplicialComplex

universe w w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

/-- An injection of vertices that keeps the order on faces carries a simplex, vertex by vertex,
to a simplex. -/
theorem exists_image_simplex {A A' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    {R : TriangulationB A} {T : TriangulationB A'}
    {g : Fin R.numVertices → Fin T.numVertices} (hg : Injective g)
    (hlt : ∀ u v, u < v → {u, v} ∈ R.faces → g u < g v)
    (hmem : ∀ s ∈ R.faces, s.image g ∈ T.faces) {d : ℕ} (s : R.Simplex d) :
    ∃ s' : T.Simplex d, s'.1 = s.1.image g ∧ ∀ l, s'.vertex l = g (s.vertex l) := by
  refine ⟨⟨s.1.image g, hmem _ s.2.1,
    by rw [Finset.card_image_of_injective _ hg, s.2.2]⟩, rfl, fun l => ?_⟩
  exact (congrFun (Finset.orderEmbOfFin_unique _
    (fun l => Finset.mem_image_of_mem g (Finset.orderEmbOfFin_mem _ _ l))
    (fun a b hab => hlt _ _ (s.vertex.strictMono hab) ((R.complex.isRelLowerSet_faces s.2.1).2
      (by simp [Finset.insert_subset_iff, Finset.orderEmbOfFin_mem])
      (Finset.insert_nonempty _ _)))) l).symm

/-- Two vertices of a simplex make a face. -/
theorem pair_vertex_mem {A : Type*} [TopologicalSpace A] {R : TriangulationB A} {d : ℕ}
    (s : R.Simplex d) (a b : Fin (d + 1)) :
    ({s.vertex a, s.vertex b} : Finset (Fin R.numVertices)) ∈ R.faces :=
  (R.complex.isRelLowerSet_faces s.2.1).2
    (by simp [Finset.insert_subset_iff, TriangulationB.Simplex.vertex, Finset.orderEmbOfFin_mem]) (Finset.insert_nonempty _ _)

variable {X X₀ X₁ M : Type*} [TopologicalSpace X] [TopologicalSpace X₀] [TopologicalSpace X₁]
  [TopologicalSpace M] {G : Type w'} {k : Type w} [CommMonoid k] (d : G → k)
  {T₀ : TriangulationB X₀} {T₁ : TriangulationB X₁} {T : TriangulationB X} {R : TriangulationB M}
  {j₀ : X₀ → X} {j₁ : X₁ → X} {i : Fin R.numVertices → Fin T₀.numVertices}
  {l : Fin R.numVertices → Fin T₁.numVertices}
  {g₀ : Fin T₀.numVertices → Fin T.numVertices} {g₁ : Fin T₁.numVertices → Fin T.numVertices}

/-- **The edges of an amalgam**: those of both pieces, those of the common part once. -/
theorem edgeProduct_amalgam (hA : TriangulationB.IsAmalgam T j₀ j₁ i l g₀ g₁)
    (hi : Injective i) (hl : Injective l)
    (hilt : ∀ u v, u < v → {u, v} ∈ R.faces → i u < i v)
    (himem : ∀ s ∈ R.faces, s.image i ∈ T₀.faces) (hlmem : ∀ s ∈ R.faces, s.image l ∈ T₁.faces)
    (hinter : ∀ s : Finset (Fin R.numVertices), s.image i ∈ T₀.faces → s.image l ∈ T₁.faces →
      s ∈ R.faces)
    {D : Fin T.numVertices → Fin T.numVertices → G}
    {D₀ : Fin T₀.numVertices → Fin T₀.numVertices → G}
    {D₁ : Fin T₁.numVertices → Fin T₁.numVertices → G}
    {E : Fin R.numVertices → Fin R.numVertices → G}
    (h₀ : ∀ u v, {u, v} ∈ T₀.faces → D (g₀ u) (g₀ v) = D₀ u v)
    (h₁ : ∀ u v, {u, v} ∈ T₁.faces → D (g₁ u) (g₁ v) = D₁ u v)
    (hE : ∀ u v, {u, v} ∈ R.faces → D₀ (i u) (i v) = E u v) :
    edgeProduct d T D * edgeProduct d R E = edgeProduct d T₀ D₀ * edgeProduct d T₁ D₁ := by
  classical
  choose e₀ he₀ hv₀ using exists_image_simplex (d := 1) hA.strictMono₀.injective
    (fun u v huv _ => hA.strictMono₀ huv) hA.mem₀
  choose e₁ he₁ hv₁ using exists_image_simplex (d := 1) hA.strictMono₁.injective
    (fun u v huv _ => hA.strictMono₁ huv) hA.mem₁
  choose eR heR hvR using exists_image_simplex (d := 1) (T := T₀) hi hilt himem
  have inj₀ : Injective e₀ := fun s s' e => Subtype.ext (Finset.image_injective
    hA.strictMono₀.injective ((he₀ s).symm.trans ((congrArg Subtype.val e).trans (he₀ s'))))
  have inj₁ : Injective e₁ := fun s s' e => Subtype.ext (Finset.image_injective
    hA.strictMono₁.injective ((he₁ s).symm.trans ((congrArg Subtype.val e).trans (he₁ s'))))
  have injR : Injective eR := fun s s' e => Subtype.ext (Finset.image_injective hi
    ((heR s).symm.trans ((congrArg Subtype.val e).trans (heR s'))))
  let f : T.Simplex 1 → k := fun e => d (D (e.vertex 1) (e.vertex 0))
  have hP₀ : ∏ e ∈ Finset.univ.image e₀, f e = edgeProduct d T₀ D₀ := by
    rw [Finset.prod_image inj₀.injOn]
    exact Finset.prod_congr rfl fun s _ => by
      simp only [f, hv₀]
      rw [h₀ _ _ (pair_vertex_mem s 1 0)]
  have hP₁ : ∏ e ∈ Finset.univ.image e₁, f e = edgeProduct d T₁ D₁ := by
    rw [Finset.prod_image inj₁.injOn]
    exact Finset.prod_congr rfl fun s _ => by
      simp only [f, hv₁]
      rw [h₁ _ _ (pair_vertex_mem s 1 0)]
  have hunion : Finset.univ.image e₀ ∪ Finset.univ.image e₁ = Finset.univ := by
    refine Finset.eq_univ_of_forall fun e => ?_
    rcases hA.exists_mem _ e.2.1 with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨t, ht, ?_⟩, Finset.mem_univ _,
        Subtype.ext ((he₀ _).trans he)⟩)
      rw [← Finset.card_image_of_injective _ hA.strictMono₀.injective, he, e.2.2]
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨t, ht, ?_⟩, Finset.mem_univ _,
        Subtype.ext ((he₁ _).trans he)⟩)
      rw [← Finset.card_image_of_injective _ hA.strictMono₁.injective, he, e.2.2]
  have hinter' : Finset.univ.image e₀ ∩ Finset.univ.image e₁ =
      Finset.univ.image (e₀ ∘ eR) := by
    refine Finset.Subset.antisymm (fun e he => ?_) (fun e he => ?_)
    · obtain ⟨hl₀, hl₁⟩ := Finset.mem_inter.1 he
      obtain ⟨s₀, -, rfl⟩ := Finset.mem_image.1 hl₀
      obtain ⟨s₁, -, hs⟩ := Finset.mem_image.1 hl₁
      have hset : s₁.1.image g₁ = s₀.1.image g₀ :=
        (he₁ s₁).symm.trans ((congrArg Subtype.val hs).trans (he₀ s₀))
      let u : Finset (Fin R.numVertices) := Finset.univ.filter fun v => i v ∈ s₀.1
      have hu₀ : u.image i = s₀.1 := Finset.Subset.antisymm
        (Finset.image_subset_iff.2 fun v hv => (Finset.mem_filter.1 hv).2) fun a ha => by
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 (hset.symm ▸ Finset.mem_image_of_mem g₀ ha)
        obtain ⟨v, rfl, -⟩ := hA.inter a b hab.symm
        exact Finset.mem_image_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)
      have hu₁ : u.image l = s₁.1 := by
        refine Finset.image_injective hA.strictMono₁.injective ?_
        rw [hset, ← hu₀, Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun v _ => (hA.comm v).symm
      have hu : u ∈ R.faces := hinter u (hu₀ ▸ s₀.2.1) (hu₁ ▸ s₁.2.1)
      refine Finset.mem_image.2 ⟨⟨u, hu, ?_⟩, Finset.mem_univ _,
        congrArg e₀ (Subtype.ext ((heR _).trans hu₀))⟩
      rw [← Finset.card_image_of_injective _ hi, hu₀, s₀.2.2]
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 he
      refine Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image.2 ⟨⟨s.1.image l, hlmem _ s.2.1,
          by rw [Finset.card_image_of_injective _ hl, s.2.2]⟩, Finset.mem_univ _,
          Subtype.ext ?_⟩⟩
      show _ = (e₀ (eR s)).1
      rw [he₁, he₀, heR, Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun v _ => (hA.comm v).symm
  have hPR : ∏ e ∈ Finset.univ.image (e₀ ∘ eR), f e = edgeProduct d R E := by
    rw [Finset.prod_image (inj₀.comp injR).injOn]
    exact Finset.prod_congr rfl fun s _ => by
      simp only [f, comp_apply, hv₀, hvR]
      rw [h₀ _ _ (by simpa [Finset.image_insert] using himem _ (pair_vertex_mem s 1 0)),
        hE _ _ (pair_vertex_mem s 1 0)]
  have key := Finset.prod_union_inter (s₁ := Finset.univ.image e₀) (s₂ := Finset.univ.image e₁)
    (f := f)
  rw [hunion, hinter', hP₀, hP₁, hPR] at key
  exact key

end DefectTQFT.SurgeryHQFT

end
