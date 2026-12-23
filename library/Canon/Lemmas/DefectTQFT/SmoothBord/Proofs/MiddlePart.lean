/-
The middle part of a triangulated bordism that is glued from three.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.Lemmas.DefectTQFT.SmoothBord.GluedBordism
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedGluing
import Canon.Lemmas.Triangulation.StrictDifferential

/-!
# The middle part of a glued triangulated bordism

In a triangulated bordism that is glued from three, the outer two with full ends, the simplices with
a vertex in the middle part do not meet the boundary, and the others do not meet the middle part.

## Main results

* `DefectTQFT.SmoothedBordism.IsGlued.subset_interior`
* `DefectTQFT.SmoothedBordism.IsGlued.disjoint_middle`
-/

open Function Set
open scoped Manifold

noncomputable section

namespace DefectTQFT.SmoothedBordism

variable {m : ℕ} {X Y P : BordismB.ClosedOrientedManifold m}
  {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} {r : SmoothedTriangulation P}

section

variable {W₁ : BordismB X Y} {W₂ : BordismB Y P} {V : BordismB X P} {j₁ : W₁.carrier → V.carrier}
  {j₂ : W₂.carrier → V.carrier} {u₁ : SmoothedBordism W₁ s t} {u₂ : SmoothedBordism W₂ t r}
  {u : SmoothedBordism V s r}
  {g₁ : Fin u₁.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
  {g₂ : Fin u₂.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}

/-- In a glued bordism no edge joins the incoming end to the second part. -/
theorem IsGlued.pair_notMem_left (h : u.IsGlued u₁ u₂ j₁ j₂ g₁ g₂)
    (h₁ : u₁.toBordismTriangulation.IsFull) (a : Fin s.toTriangulation.numVertices)
    (b : Fin u₂.toTriangulation.numVertices) :
    {u.inVertex a, g₂ b} ∉ u.toTriangulation.faces := fun hab => by
  have hg₁ := h.isAmalgam.strictMono₀.injective
  have hg₂ := h.isAmalgam.strictMono₁.injective
  rw [h.inVertex] at hab
  rcases h.isAmalgam.exists_mem _ hab with ⟨c, hc, hcab⟩ | ⟨c, hc, hcab⟩
  · obtain ⟨p, hp, hpb⟩ := Finset.mem_image.1 (hcab ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self (g₂ b)))
    obtain ⟨q, hq, hqa⟩ := Finset.mem_image.1 (hcab ▸ Finset.mem_insert_self
      (g₁ (u₁.inVertex a)) {g₂ b})
    obtain ⟨v, rfl, -⟩ := h.isAmalgam.inter _ _ hpb
    obtain rfl := hg₁ hqa
    exact h₁.notMem a v (u₁.toTriangulation.down_closed c hc _ (by
      simp [Finset.insert_subset_iff, hp, hq]) ⟨_, Finset.mem_insert_self _ _⟩)
  · obtain ⟨q, hq, hqa⟩ := Finset.mem_image.1 (hcab ▸ Finset.mem_insert_self
      (g₁ (u₁.inVertex a)) {g₂ b})
    obtain ⟨v, hv, -⟩ := h.isAmalgam.inter _ _ hqa.symm
    exact h₁.ne a v hv.symm

/-- In a glued bordism no edge joins the outgoing end to the first part. -/
theorem IsGlued.pair_notMem_right (h : u.IsGlued u₁ u₂ j₁ j₂ g₁ g₂)
    (h₂ : u₂.toBordismTriangulation.IsFull) (a : Fin r.toTriangulation.numVertices)
    (b : Fin u₁.toTriangulation.numVertices) :
    {u.outVertex a, g₁ b} ∉ u.toTriangulation.faces := fun hab => by
  have hg₁ := h.isAmalgam.strictMono₀.injective
  have hg₂ := h.isAmalgam.strictMono₁.injective
  rw [h.outVertex] at hab
  rcases h.isAmalgam.exists_mem _ hab with ⟨c, hc, hcab⟩ | ⟨c, hc, hcab⟩
  · obtain ⟨q, hq, hqa⟩ := Finset.mem_image.1 (hcab ▸ Finset.mem_insert_self
      (g₂ (u₂.outVertex a)) {g₁ b})
    obtain ⟨v, -, hv⟩ := h.isAmalgam.inter _ _ hqa
    exact h₂.ne v a hv
  · obtain ⟨p, hp, hpb⟩ := Finset.mem_image.1 (hcab ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self (g₁ b)))
    obtain ⟨q, hq, hqa⟩ := Finset.mem_image.1 (hcab ▸ Finset.mem_insert_self
      (g₂ (u₂.outVertex a)) {g₁ b})
    obtain ⟨v, -, rfl⟩ := h.isAmalgam.inter _ _ hpb.symm
    obtain rfl := hg₂ hqa
    exact h₂.notMem v a (u₂.toTriangulation.down_closed c hc _ (by
      simp [Finset.insert_subset_iff, hp, hq]) ⟨_, Finset.mem_insert_self _ _⟩)

/-- The barycentric coordinates on the first part. -/
theorem IsGlued.coordinates_left (h : u.IsGlued u₁ u₂ j₁ j₂ g₁ g₂) (x : W₁.carrier) :
    coordinates u.toTriangulation (j₁ x) = extend g₁ (coordinates u₁.toTriangulation x) 0 :=
  TriangulationB.coordinates_eq_extend h.isAmalgam.strictMono₀.injective h.isAmalgam.mem₀
    h.isAmalgam.apply₀ x

/-- The barycentric coordinates on the second part. -/
theorem IsGlued.coordinates_right (h : u.IsGlued u₁ u₂ j₁ j₂ g₁ g₂) (x : W₂.carrier) :
    coordinates u.toTriangulation (j₂ x) = extend g₂ (coordinates u₂.toTriangulation x) 0 :=
  TriangulationB.coordinates_eq_extend h.isAmalgam.strictMono₁.injective h.isAmalgam.mem₁
    h.isAmalgam.apply₁ x

/-- A simplex that meets the boundary has a vertex there. -/
theorem exists_vertex_mem (u : SmoothedBordism V s r) {x : V.carrier}
    (hx : (𝓡∂ (m + 1)).IsBoundaryPoint x) {c : Finset (Fin u.toTriangulation.numVertices)}
    (hxc : x ∈ u.toTriangulation.simplex c) :
    (∃ a, u.inVertex a ∈ c) ∨ ∃ a, u.outVertex a ∈ c := by
  have hxc := FieldTheoryResults.Orbifold.mem_simplex_iff.1 hxc
  rcases V.boundary_eq.le hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨c₀, hc₀, -, h⟩ := TriangulationB.exists_carrier (T := s.toTriangulation) p.2
    obtain ⟨a, ha⟩ := s.toTriangulation.nonempty_of_mem c₀ hc₀
    refine .inl ⟨a, by_contra fun hn => (h a).1 ha ?_⟩
    have := TriangulationB.coordinates_eq_extend (j := fun y => V.inCollar (p.1, y))
      u.strictMono_inVertex.injective u.inVertex_mem (fun y y' => u.inVertex_apply y y' p.1 hp) p.2
    rw [← u.strictMono_inVertex.injective.extend_apply (coordinates s.toTriangulation p.2) 0 a,
      ← this]
    exact hxc.2 _ hn
  · obtain ⟨c₀, hc₀, -, h⟩ := TriangulationB.exists_carrier (T := r.toTriangulation) p.2
    obtain ⟨a, ha⟩ := r.toTriangulation.nonempty_of_mem c₀ hc₀
    refine .inr ⟨a, by_contra fun hn => (h a).1 ha ?_⟩
    have := TriangulationB.coordinates_eq_extend (j := fun y => V.outCollar (p.1, y))
      u.strictMono_outVertex.injective u.outVertex_mem (fun y y' => u.outVertex_apply y y' p.1 hp)
      p.2
    rw [← u.strictMono_outVertex.injective.extend_apply (coordinates r.toTriangulation p.2) 0 a,
      ← this]
    exact hxc.2 _ hn

end

section

variable {A : BordismB X X} {M G V : BordismB X Y} {B : BordismB Y Y} {j₁ : A.carrier → G.carrier}
  {j₂ : M.carrier → G.carrier} {k₁ : G.carrier → V.carrier} {k₂ : B.carrier → V.carrier}
  {a : SmoothedBordism A s s} {μ : SmoothedBordism M s t} {b : SmoothedBordism B t t}
  {u : SmoothedBordism G s t} {w : SmoothedBordism V s t}
  {g₁ : Fin a.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
  {g₂ : Fin μ.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
  {h₁ : Fin u.toTriangulation.numVertices → Fin w.toTriangulation.numVertices}
  {h₂ : Fin b.toTriangulation.numVertices → Fin w.toTriangulation.numVertices}

/-- The vertices outside the middle part of three. -/
theorem IsGlued.mem_iff_notMem_range (hu : u.IsGlued a μ j₁ j₂ g₁ g₂)
    (hw : w.IsGlued u b k₁ k₂ h₁ h₂) (v : Fin w.toTriangulation.numVertices) :
    ((∃ p ∉ range a.outVertex, h₁ (g₁ p) = v) ∨ ∃ p ∉ range b.inVertex, h₂ p = v) ↔
      v ∉ range fun q => h₁ (g₂ q) := by
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) ⟨q, hq⟩
    · obtain ⟨z, hz, -⟩ := hu.isAmalgam.inter _ _ (hw.isAmalgam.strictMono₀.injective hq.symm)
      exact hp ⟨z, hz⟩
    · obtain ⟨z, -, hz⟩ := hw.isAmalgam.inter _ _ hq
      exact hp ⟨z, hz⟩
  · intro hv
    rcases hw.isAmalgam.cover v with ⟨z, rfl⟩ | ⟨p, rfl⟩
    · rcases hu.isAmalgam.cover z with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · exact .inl ⟨p, fun ⟨z, hz⟩ => hv ⟨μ.inVertex z, by rw [← hz, hu.isAmalgam.comm]⟩, rfl⟩
      · exact absurd ⟨q, rfl⟩ hv
    · exact .inr ⟨p, fun ⟨z, hz⟩ => hv ⟨μ.outVertex z, by
        rw [← hz, ← hw.isAmalgam.comm, hu.outVertex]⟩, rfl⟩

/-- A simplex without vertices in the middle part does not meet it. -/
theorem IsGlued.disjoint_middle (hu : u.IsGlued a μ j₁ j₂ g₁ g₂) (hw : w.IsGlued u b k₁ k₂ h₁ h₂)
    {c : Finset (Fin w.toTriangulation.numVertices)} (hc : ∀ v ∈ c, v ∉ range fun q => h₁ (g₂ q)) :
    Disjoint (w.toTriangulation.simplex c) (range fun x => k₁ (j₂ x)) := by
  rw [disjoint_left]
  rintro _ hx ⟨x, rfl⟩
  obtain ⟨c₀, hc₀, -, h⟩ := TriangulationB.exists_carrier (T := μ.toTriangulation) x
  obtain ⟨q, hq⟩ := μ.toTriangulation.nonempty_of_mem c₀ hc₀
  refine (h q).1 hq ?_
  have := (FieldTheoryResults.Orbifold.mem_simplex_iff.1 hx).2 (h₁ (g₂ q)) fun h => hc _ h ⟨q, rfl⟩
  rwa [hw.coordinates_left, hu.coordinates_right, hw.isAmalgam.strictMono₀.injective.extend_apply,
    hu.isAmalgam.strictMono₁.injective.extend_apply] at this

/-- A simplex with a vertex in the middle part does not meet the boundary. -/
theorem IsGlued.subset_interior (hu : u.IsGlued a μ j₁ j₂ g₁ g₂) (hw : w.IsGlued u b k₁ k₂ h₁ h₂)
    (ha : a.toBordismTriangulation.IsFull) (hb : b.toBordismTriangulation.IsFull)
    {c : Finset (Fin w.toTriangulation.numVertices)} (hc : c ∈ w.toTriangulation.faces)
    {q : Fin μ.toTriangulation.numVertices} (hq : h₁ (g₂ q) ∈ c) :
    w.toTriangulation.simplex c ⊆ (𝓡∂ (m + 1)).interior V.carrier := fun x hx => by
  refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb' => ?_
  have hpair {v} (hv : v ∈ c) : {v, h₁ (g₂ q)} ∈ w.toTriangulation.faces :=
    w.toTriangulation.down_closed c hc _ (by simp [Finset.insert_subset_iff, hq, hv])
      ⟨_, Finset.mem_insert_self _ _⟩
  rcases w.exists_vertex_mem hb' hx with ⟨z, hz⟩ | ⟨z, hz⟩
  · have h := hpair hz
    rw [hw.inVertex] at h
    rcases hw.isAmalgam.exists_mem _ h with ⟨d, hd, hdc⟩ | ⟨d, -, hdc⟩
    · refine hu.pair_notMem_left ha z q ?_
      rwa [← Finset.image_injective hw.isAmalgam.strictMono₀.injective
        (hdc.trans (by rw [Finset.image_insert, Finset.image_singleton] :
          _ = Finset.image h₁ {u.inVertex z, g₂ q}))]
    · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 (hdc ▸ Finset.mem_insert_self
        (h₁ (u.inVertex z)) {h₁ (g₂ q)})
      obtain ⟨y, hy, -⟩ := hw.isAmalgam.inter _ _ hp.symm
      refine hu.pair_notMem_left ha z (μ.outVertex y) ?_
      rw [← hu.outVertex, hy, Finset.pair_eq_singleton]
      exact u.toTriangulation.singleton_mem _
  · exact hw.pair_notMem_right hb z _ (hpair hz)

end

end DefectTQFT.SmoothedBordism

end
