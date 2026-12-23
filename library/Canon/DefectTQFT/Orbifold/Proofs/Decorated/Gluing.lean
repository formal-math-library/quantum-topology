/-
Decorated duals of glued triangulated bordisms.
-/
import Canon.DefectTQFT.Orbifold.Theory
import Canon.DefectTQFT.Orbifold.Proofs.Family.Operations
import Canon.Lemmas.Triangulation.HomologyVanishing
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.AttachCylinder
import Canon.Lemmas.DefectTQFT.Bord.Renaming
import Canon.Lemmas.DefectTQFT.Orbifold.DualParts

/-!
# Decorated duals of glued triangulations

The decorated dual of an amalgam of two triangulated bordisms is that of the first and that of the
second glued along the decorated dual of the common end, so it represents their composite.

* `DefectTQFT.OrbifoldLabels.Decoration.toHom_glue`: the composite.
-/

noncomputable section

open CategoryTheory

universe u

namespace DefectTQFT

variable {m : ℕ}

/-- The extended signs agree on a simplex and its image when the signs do. -/
theorem extendSign_eq_of_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : TriangulationB X} {T' : TriangulationB Y} {d : ℕ} {ε : T.Simplex d → ℤˣ}
    {ε' : T'.Simplex d → ℤˣ} {g : Fin T.numVertices → Fin T'.numVertices}
    (hg : Function.Injective g) (hmem : ∀ s ∈ T.faces, s.image g ∈ T'.faces)
    (h : ∀ (s : T.Simplex d) (s' : T'.Simplex d), s'.1 = s.1.image g → ε' s' = ε s)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (hd : s.card = d + 1) :
    extendSign ε' (s.image g) = extendSign ε s := by
  rw [extendSign, extendSign,
    dif_pos ⟨hmem s hs, (Finset.card_image_of_injective s hg).trans hd⟩, dif_pos ⟨hs, hd⟩]
  exact h ⟨s, hs, hd⟩ ⟨s.image g, hmem s hs, (Finset.card_image_of_injective s hg).trans hd⟩ rfl

namespace OrbifoldLabels

/-- The renumbering of the barycentres of an end is that of a map of vertices. -/
theorem endBarycentre_eq {X : BordismB.ClosedOrientedManifold m} {τ : OrderedTriangulation X}
    {M : ℕ} (f : Fin τ.toTriangulation.numVertices → Fin M) :
    endBarycentre f = partBarycentre f :=
  rfl

variable {D : DefectData.{u} (m + 1)} {A : OrbifoldLabels D}
  {X Y Z : BordismB.ClosedOrientedManifold m} {W : BordismB X Z} {W₁ : BordismB X Y}
  {W₂ : BordismB Y Z} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {τ₃ : OrderedTriangulation Z}

/-- **The decorated dual of an amalgam of two triangulated bordisms represents the composite of
the decorated duals of the two**, if the first meets the common end in a full subcomplex. -/
theorem Decoration.toHom_glue (Δ : A.Decoration) {j₁ : W₁.carrier → W.carrier}
    {j₂ : W₂.carrier → W.carrier} {t : BordismTriangulation W τ₁ τ₃}
    {t₁ : BordismTriangulation W₁ τ₁ τ₂} {t₂ : BordismTriangulation W₂ τ₂ τ₃} (h₁ : t₁.IsFull)
    {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    (hA : TriangulationB.IsAmalgam t.toTriangulation j₁ j₂ t₁.outVertex t₂.inVertex g₁ g₂)
    (hin : t.inVertex = g₁ ∘ t₁.inVertex) (hout : t.outVertex = g₂ ∘ t₂.outVertex)
    (hs₁ : ∀ (s : t₁.toTriangulation.Simplex (m + 1)) (s' : t.toTriangulation.Simplex (m + 1)),
      s'.1 = s.1.image g₁ → t.sign s' = t₁.sign s)
    (hs₂ : ∀ (s : t₂.toTriangulation.Simplex (m + 1)) (s' : t.toTriangulation.Simplex (m + 1)),
      s'.1 = s.1.image g₂ → t.sign s' = t₂.sign s) :
    (Δ.bordism t₁).toHom ≫ (Δ.bordism t₂).toHom = (Δ.bordism t).toHom := by
  obtain ⟨hr₁, hr₂, hdual⟩ := A.dualComplex_eq_union (c := 0)
    (K := t.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (σ := extendSign t.sign)
    (K₁ := t₁.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (σ₁ := extendSign t₁.sign)
    (K₂ := t₂.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (σ₂ := extendSign t₂.sign) hA.strictMono₀ hA.strictMono₁ (Nat.zero_le _) hA.mem₀ hA.mem₁
    hA.exists_mem
    (fun s hs hd => extendSign_eq_of_image hA.strictMono₀.injective hA.mem₀ hs₁ hs (by omega))
    (fun s hs hd => extendSign_eq_of_image hA.strictMono₁.injective hA.mem₁ hs₂ hs (by omega))
  rw [DefectBordism.toHom_comp]
  refine DefectBordism.toHom_eq_of_isoRelEnds ?_
  refine (Prebordism.isoRelEnds_union (U := (Δ.bordism t).toPrebordism)
    (Δ.bordism t₁).hasEnds (Δ.bordism t₂).hasEnds
    (Prebordism.isoRelEnds_comp_cylinder (Δ.bordism t₁).hasEnds (Δ.bordism t₁).cone_out)
    (r := partBarycentre g₁) (r' := partBarycentre g₂) ?_ ?_ (fun v _ => ?_) (fun u hu₁ hu₂ => ?_)
    ?_ (fun v _ => ?_) fun v _ => ?_).symm
  · show Set.InjOn _ (Δ.bordism t₁).complex.vertices
    rw [Δ.bordism_complex]
    exact hr₁
  · show Set.InjOn _ (Δ.bordism t₂).complex.vertices
    rw [Δ.bordism_complex]
    exact hr₂
  · show partBarycentre g₁ ((Δ.bordism t₁).outMap v) = partBarycentre g₂ ((Δ.bordism t₂).inMap v)
    rw [Δ.bordism_outMap, Δ.bordism_inMap, endBarycentre_eq, endBarycentre_eq, partBarycentre_comp,
      partBarycentre_comp, show g₁ ∘ t₁.outVertex = g₂ ∘ t₂.inVertex from funext hA.comm]
  · change u ∈ ((Δ.bordism t₁).complex.map (partBarycentre g₁)).faces at hu₁
    change u ∈ ((Δ.bordism t₂).complex.map (partBarycentre g₂)).faces at hu₂
    obtain ⟨p, hp, rfl⟩ := StratifiedComplex.exists_of_mem_faces_map hu₁
    obtain ⟨q, hq, hqp⟩ := StratifiedComplex.exists_of_mem_faces_map hu₂
    rw [Δ.bordism_complex] at hp hq
    obtain ⟨p₀, hp₀, rfl⟩ := A.exists_image_partBarycentre_eq (c := 1) (c' := 0) hp
      (K₀ := τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex) (extendSign τ₂.sign)
      t₁.strictMono_outVertex.injective fun x hx => by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hqp.ge (Finset.mem_image_of_mem _ hx))
        obtain ⟨hxK, -, -⟩ := mem_faces_of_mem_vertices_dualComplex
          (StratifiedComplex.mem_vertices_of_mem hp hx)
        have he : (vertexSetOf t₁.toTriangulation.numVertices x).image g₁ =
            (vertexSetOf t₂.toTriangulation.numVertices y).image g₂ := by
          have := congrArg (vertexSetOf t.toTriangulation.numVertices) hyx
          simp only [partBarycentre, vertexSetOf_barycentreNumber] at this
          exact this.symm
        obtain ⟨w, hw⟩ : ∃ w : Finset (Fin τ₂.toTriangulation.numVertices),
            w.image t₁.outVertex = vertexSetOf t₁.toTriangulation.numVertices x := by
          refine ⟨Finset.univ.filter fun v => t₁.outVertex v ∈
            vertexSetOf t₁.toTriangulation.numVertices x, Finset.ext fun a => ⟨fun ha => ?_,
              fun ha => ?_⟩⟩
          · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
            exact (Finset.mem_filter.1 hv).2
          · obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (he.le (Finset.mem_image_of_mem g₁ ha))
            obtain ⟨v, rfl, -⟩ := hA.inter a b hb.symm
            exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩
        have hwK : w ∈ τ₂.toTriangulation.faces := h₁.outVertex_reflect w (hw ▸ hxK)
        exact ⟨w, hwK, Nat.succ_le_succ (TriangulationB.card_le_of_chartedSpace _ hwK), hw⟩
    refine ⟨p₀, ?_, ?_⟩
    · rw [Δ.obj_complex]
      exact hp₀
    · rw [Finset.image_image]
      refine Finset.image_congr fun v _ => ?_
      show partBarycentre g₁ ((Δ.bordism t₁).outMap v) = _
      rw [Δ.bordism_outMap, endBarycentre_eq]
      rfl
  · show (Δ.bordism t).complex = ((Δ.bordism t₁).complex.map _).union
      ((Δ.bordism t₂).complex.map _)
    rw [Δ.bordism_complex, Δ.bordism_complex, Δ.bordism_complex]
    exact hdual
  · show (Δ.bordism t).inMap v = partBarycentre g₁ ((Δ.bordism t₁).inMap v)
    rw [Δ.bordism_inMap, Δ.bordism_inMap, hin, endBarycentre_eq, endBarycentre_eq,
      partBarycentre_comp]
  · show (Δ.bordism t).outMap v = partBarycentre g₂ ((Δ.bordism t₂).outMap v)
    rw [Δ.bordism_outMap, Δ.bordism_outMap, hout, endBarycentre_eq, endBarycentre_eq,
      partBarycentre_comp]

end OrbifoldLabels

end DefectTQFT

end
