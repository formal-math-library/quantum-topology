/-
Decorated duals of disjoint unions.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Decorated.Gluing
import Canon.DefectTQFT.Orbifold.Proofs.Family.IsSum

/-!
# Decorated duals of disjoint unions

The decorated dual of a triangulation of a disjoint union is the disjoint union of those of the
parts, the barycentres renumbered; so it is isomorphic to their product, and the dual of a
disjoint union of triangulated bordisms represents the product.

* `DefectTQFT.OrbifoldLabels.Decoration.sumIso`: the isomorphism of the objects.
* `DefectTQFT.OrbifoldLabels.Decoration.toHom_eq_of_parts`: the morphisms of disjoint unions.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace DefectTQFT

/-- The renumberings along maps of vertices without common values have no common value on
numbers of simplices. -/
theorem disjoint_partBarycentre {m c : ℕ} {D : DefectData.{u} m} {A : OrbifoldLabels D}
    {N₁ N₂ N : ℕ} {K₁ : PreAbstractSimplicialComplex (Fin N₁)} {σ₁ : Finset (Fin N₁) → ℤˣ}
    {g₁ : Fin N₁ → Fin N} {g₂ : Fin N₂ → Fin N} (h : ∀ a b, g₁ a ≠ g₂ b) (S : Set ℕ) :
    Disjoint (partBarycentre g₁ '' (A.dualComplex c K₁ σ₁).vertices)
      (partBarycentre g₂ '' S) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, -, hy⟩
  obtain ⟨hxK, -, -⟩ := mem_faces_of_mem_vertices_dualComplex hx
  obtain ⟨a, ha⟩ := (K₁.isRelLowerSet_faces hxK).1
  have e := congrArg (vertexSetOf N) hy
  simp only [partBarycentre, vertexSetOf_barycentreNumber] at e
  obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (e.symm.le (Finset.mem_image_of_mem g₁ ha))
  exact h a b hb.symm

namespace OrbifoldLabels

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {A : OrbifoldLabels D}
  {X Y S : BordismB.ClosedOrientedManifold m} {τ₁ : OrderedTriangulation X}
  {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

/-- The renumbering of a disjoint union on the first part. -/
theorem sumBarycentre_two_mul
    (g₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
    (g₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices) (v : ℕ) :
    sumBarycentre g₁ g₂ (2 * v) = partBarycentre g₁ v := by
  simp [sumBarycentre, endBarycentre_eq]

/-- The renumbering of a disjoint union on the second part. -/
theorem sumBarycentre_two_mul_add_one
    (g₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
    (g₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices) (v : ℕ) :
    sumBarycentre g₁ g₂ (2 * v + 1) = partBarycentre g₂ v := by
  simp [sumBarycentre, endBarycentre_eq, show (2 * v + 1) / 2 = v by omega]

/-- The decorated dual of a triangulation of a disjoint union is that of the parts, renumbered. -/
theorem Decoration.obj_complex_of_isSum (Δ : A.Decoration) (h : τ.IsSum τ₁ τ₂ f₁ f₂) :
    Set.InjOn (sumBarycentre f₁ f₂) (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.vertices ∧
      (Δ.obj τ).complex = (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.map (sumBarycentre f₁ f₂) := by
  obtain ⟨hi₁, hi₂, e⟩ := A.dualComplex_eq_union (c := 1)
    (K := τ.toTriangulation.complex.toPreAbstractSimplicialComplex) (σ := extendSign τ.sign)
    (K₁ := τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (σ₁ := extendSign τ₁.sign)
    (K₂ := τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (σ₂ := extendSign τ₂.sign) h.strictMono_left h.strictMono_right (by omega) h.left_mem
    h.right_mem (fun _ hs => h.exists_of_mem hs)
    (fun s hs hd => extendSign_eq_of_image h.strictMono_left.injective h.left_mem h.sign_left hs
      (by omega))
    (fun s hs hd => extendSign_eq_of_image h.strictMono_right.injective h.right_mem h.sign_right
      hs (by omega))
  rw [show (Δ.obj τ).complex = _ from Δ.obj_complex τ]
  change Set.InjOn _ ((Δ.obj τ₁).tensor (Δ.obj τ₂)).complex.vertices ∧
    _ = ((Δ.obj τ₁).tensor (Δ.obj τ₂)).complex.map _
  have hinj : Set.InjOn (sumBarycentre f₁ f₂) ((Δ.obj τ₁).tensor (Δ.obj τ₂)).complex.vertices := by
    have hd := (disjoint_partBarycentre (A := A) (c := 1)
      (K₁ := τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex)
      (σ₁ := extendSign τ₁.sign) h.ne (Δ.obj τ₂).complex.vertices)
    intro p hp q hq hpq
    rcases mem_vertices_tensor _ _ p hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases mem_vertices_tensor _ _ q hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
      simp only [sumBarycentre_two_mul, sumBarycentre_two_mul_add_one] at hpq
    · rw [Δ.obj_complex] at ha hb
      rw [hi₁ ha hb hpq]
    · rw [Δ.obj_complex] at ha
      exact absurd hpq (hd.ne_of_mem (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb))
    · rw [Δ.obj_complex] at hb
      exact absurd hpq.symm (hd.ne_of_mem (Set.mem_image_of_mem _ hb) (Set.mem_image_of_mem _ ha))
    · rw [Δ.obj_complex] at ha hb
      rw [hi₂ ha hb hpq]
  refine ⟨hinj, ?_⟩
  show _ = (((Δ.obj τ₁).complex.map (2 * ·)).union ((Δ.obj τ₂).complex.map (2 * · + 1))).map _
  rw [StratifiedComplex.map_two_union (hinj.mono StratifiedComplex.vertices_union.ge),
    show sumBarycentre f₁ f₂ ∘ (2 * ·) = partBarycentre f₁ from
      funext (sumBarycentre_two_mul f₁ f₂),
    show sumBarycentre f₁ f₂ ∘ (2 * · + 1) = partBarycentre f₂ from
      funext (sumBarycentre_two_mul_add_one f₁ f₂), Δ.obj_complex, Δ.obj_complex]
  exact e

/-- The decorated dual of a triangulation of a disjoint union is isomorphic to the product of
those of the parts. -/
def Decoration.sumIso (Δ : A.Decoration) (h : τ.IsSum τ₁ τ₂ f₁ f₂) :
    Δ.obj τ₁ ⊗ Δ.obj τ₂ ≅ Δ.obj τ :=
  DefectObj.renameIso (sumBarycentre f₁ f₂)
    (Function.invFunOn (sumBarycentre f₁ f₂) (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.vertices)
    (Δ.obj_complex_of_isSum h).1 (Δ.obj_complex_of_isSum h).2
    (by
      rw [(Δ.obj_complex_of_isSum h).2, StratifiedComplex.vertices_map (Δ.obj_complex_of_isSum h).1]
      exact Function.invFunOn_injOn_image _ _)
    (by
      obtain ⟨hi, e⟩ := Δ.obj_complex_of_isSum h
      rw [e, StratifiedComplex.map_map hi (Function.invFunOn_injOn_image _ _)]
      exact StratifiedComplex.map_id.symm.trans
        (StratifiedComplex.map_congr (fun v hv => (hi.leftInvOn_invFunOn hv).symm)
          (Set.injOn_id _)))
    fun v hv => (Δ.obj_complex_of_isSum h).1.leftInvOn_invFunOn hv

variable {X' Y' Z' : BordismB.ClosedOrientedManifold m} {σ₁ : OrderedTriangulation X'}
  {σ₂ : OrderedTriangulation Y'} {σ : OrderedTriangulation Z'}
  {e₁ : Fin σ₁.toTriangulation.numVertices → Fin σ.toTriangulation.numVertices}
  {e₂ : Fin σ₂.toTriangulation.numVertices → Fin σ.toTriangulation.numVertices}
  {W : BordismB X X'} {W' : BordismB Y Y'} {W'' : BordismB (X ⊗ Y) Z'}
  {t : BordismTriangulation W τ₁ σ₁} {t' : BordismTriangulation W' τ₂ σ₂}
  {u : BordismTriangulation W'' τ σ}

/-- **A triangulated bordism made of two disjoint ones represents the product of the decorated
duals of the two**, read through renumberings at the ends. -/
theorem Decoration.toHom_eq_of_parts (Δ : A.Decoration) (hτ : τ.IsSum τ₁ τ₂ f₁ f₂) {β : ℕ → ℕ}
    (hβ : Set.InjOn β (Δ.obj σ₁ ⊗ Δ.obj σ₂).complex.vertices)
    (hσ : (Δ.obj σ).complex = (Δ.obj σ₁ ⊗ Δ.obj σ₂).complex.map β)
    (hβ₁ : ∀ v ∈ (Δ.obj σ₁).complex.vertices, β (2 * v) = partBarycentre e₁ v)
    (hβ₂ : ∀ v ∈ (Δ.obj σ₂).complex.vertices, β (2 * v + 1) = partBarycentre e₂ v)
    {g : Fin t.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
    {g' : Fin t'.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}
    (hg : StrictMono g) (hg' : StrictMono g') (hne : ∀ a b, g a ≠ g' b)
    (hfaces : ∀ s, s ∈ u.toTriangulation.faces ↔
      (∃ r ∈ t.toTriangulation.faces, r.image g = s) ∨
        ∃ r ∈ t'.toTriangulation.faces, r.image g' = s)
    (hin : ∀ a, u.inVertex (f₁ a) = g (t.inVertex a))
    (hin' : ∀ a, u.inVertex (f₂ a) = g' (t'.inVertex a))
    (hout : ∀ a, u.outVertex (e₁ a) = g (t.outVertex a))
    (hout' : ∀ a, u.outVertex (e₂ a) = g' (t'.outVertex a))
    (hs : ∀ (s : t.toTriangulation.Simplex (m + 1)) (s' : u.toTriangulation.Simplex (m + 1)),
      s'.1 = s.1.image g → u.sign s' = t.sign s)
    (hs' : ∀ (s : t'.toTriangulation.Simplex (m + 1)) (s' : u.toTriangulation.Simplex (m + 1)),
      s'.1 = s.1.image g' → u.sign s' = t'.sign s) :
    (Δ.bordism u).toHom = (Δ.sumIso hτ).inv ≫
      ((Δ.bordism t).toHom ⊗ₘ (Δ.bordism t').toHom) ≫ DefectObj.renameHom β hβ hσ := by
  obtain ⟨hi₁, hi₂, e⟩ := A.dualComplex_eq_union (c := 0)
    (K := u.toTriangulation.complex.toPreAbstractSimplicialComplex) (σ := extendSign u.sign)
    (K₁ := t.toTriangulation.complex.toPreAbstractSimplicialComplex) (σ₁ := extendSign t.sign)
    (K₂ := t'.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (σ₂ := extendSign t'.sign) hg hg' (Nat.zero_le _)
    (fun r hr => (hfaces _).2 (Or.inl ⟨r, hr, rfl⟩))
    (fun r hr => (hfaces _).2 (Or.inr ⟨r, hr, rfl⟩)) (fun s h => (hfaces s).1 h)
    (fun s h hd => extendSign_eq_of_image hg.injective
      (fun r hr => (hfaces _).2 (Or.inl ⟨r, hr, rfl⟩)) hs h (by omega))
    (fun s h hd => extendSign_eq_of_image hg'.injective
      (fun r hr => (hfaces _).2 (Or.inr ⟨r, hr, rfl⟩)) hs' h (by omega))
  rw [Iso.eq_inv_comp]
  refine DefectBordism.renameHom_comp_toHom_eq (W := Δ.bordism t) (W' := Δ.bordism t')
    (Δ.obj_complex_of_isSum hτ).1 (Δ.obj_complex_of_isSum hτ).2 hβ hσ (r := partBarycentre g)
    (r' := partBarycentre g') ?_ ?_ ?_ ?_
    (fun v _ => ?_) (fun v _ => ?_) (fun v hv => ?_) fun v hv => ?_
  · rw [Δ.bordism_complex]; exact hi₁
  · rw [Δ.bordism_complex]; exact hi₂
  · rw [Δ.bordism_complex]; exact disjoint_partBarycentre hne _
  · rw [Δ.bordism_complex, Δ.bordism_complex, Δ.bordism_complex]; exact e
  · simp only [Δ.bordism_inMap, sumBarycentre_two_mul, endBarycentre_eq, partBarycentre_comp]
    exact congrArg (partBarycentre · v) (funext hin)
  · simp only [Δ.bordism_inMap, sumBarycentre_two_mul_add_one, endBarycentre_eq,
      partBarycentre_comp]
    exact congrArg (partBarycentre · v) (funext hin')
  · simp only [Δ.bordism_outMap, hβ₁ v hv, endBarycentre_eq, partBarycentre_comp]
    exact congrArg (partBarycentre · v) (funext hout)
  · simp only [Δ.bordism_outMap, hβ₂ v hv, endBarycentre_eq, partBarycentre_comp]
    exact congrArg (partBarycentre · v) (funext hout')

end OrbifoldLabels

end DefectTQFT

end
