/-
The product cylinder over a triangulation exists.
-/
import Canon.LatticeConjectures.ProductCylinder
import Canon.Lemmas.LatticeConjectures.CraneYetter.CylinderTransport
import Canon.Lemmas.Triangulation.PiecewiseLinear

/-!
# Product cylinders: tests
-/

namespace LatticeConjectures

open TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The prism is a product cylinder, so product cylinders exist. -/
theorem isProductCylinder_prism : IsProductCylinder T.prism :=
  prism_ends_and_staircases T

/-- The segment triangulated by itself. -/
noncomputable def segment : TriangulationB
    (↥(⋃ s ∈ ({s | s.Nonempty} : Set (Finset (Fin 2))),
      AbstractSimplicialComplex.closedFace s)) where
  numVertices := 2
  faces := {s | s.Nonempty}
  nonempty_of_mem _ h := h
  down_closed _ _ _ _ h := h
  singleton_mem v := Finset.singleton_nonempty v
  toHomeomorph := Homeomorph.refl _

/-- In a product cylinder over a segment the diagonal goes up from the first vertex to the last,
and the other diagonal is absent. -/
theorem isProductCylinder_segment (Z : segment.Cylinder) (h : IsProductCylinder Z) :
    ({Z.bottom (0 : Fin 2), Z.top (1 : Fin 2)} : Finset _) ∈ Z.toTriangulationB.faces ∧
      ({Z.bottom (1 : Fin 2), Z.top (0 : Fin 2)} : Finset _) ∉ Z.toTriangulationB.faces := by
  have key : ∀ a b : Fin segment.numVertices,
      ({Z.bottom a, Z.top b} : Finset _) ∈ Z.toTriangulationB.faces ↔ a ≤ b := fun a b => by
    have hpair : ({Z.bottom a, Z.top b} : Finset _) =
        ({a} : Finset (Fin segment.numVertices)).map Z.bottom.toEmbedding ∪
          ({b} : Finset (Fin segment.numVertices)).map Z.top.toEmbedding := by
      ext; simp
    rw [hpair, h.2.2]
    exact ⟨fun h' => h'.2 a (Finset.mem_singleton_self _) b (Finset.mem_singleton_self _),
      fun h' => ⟨(Finset.singleton_nonempty a).mono Finset.subset_union_left, fun x hx y hy => by
        rwa [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]⟩⟩
  exact ⟨(key (0 : Fin 2) (1 : Fin 2)).2 (Fin.zero_le _ : (0 : Fin 2) ≤ 1),
    fun h' => absurd (show (1 : Fin 2) ≤ 0 from (key (1 : Fin 2) (0 : Fin 2)).1 h') (by decide)⟩

/-- A cylinder turned upside down: the height `t` becomes `1 - t` and the ends change places. -/
noncomputable def turned {T : TriangulationB X} (Z : T.Cylinder) : T.Cylinder where
  toTriangulationB :=
    { Z.toTriangulationB with
      toHomeomorph := Z.toTriangulationB.toHomeomorph.trans
        ((Homeomorph.refl X).prodCongr unitInterval.symmHomeomorph) }
  bottom := Z.top
  top := Z.bottom
  bottom_mem := Z.top_mem
  top_mem := Z.bottom_mem
  toSingular_bottom s p :=
    (congrArg (Prod.map id unitInterval.symm) (Z.toSingular_top s p)).trans
      (Prod.ext rfl unitInterval.symm_one)
  toSingular_top s p :=
    (congrArg (Prod.map id unitInterval.symm) (Z.toSingular_bottom s p)).trans
      (Prod.ext rfl unitInterval.symm_zero)

/-- The prism turned upside down is no product cylinder, as soon as there is a vertex. -/
theorem not_isProductCylinder_turned_prism {T : TriangulationB X} (v : Fin T.numVertices) :
    ¬ IsProductCylinder (turned T.prism) := fun h =>
  ((h.2.1 v v).trans ((isProductCylinder_prism T).2.1 v v)).false

/-- A product cylinder has two vertices over each vertex, in the order bottom, top, and its
simplices are those of the prism: product cylinders differ only in their homeomorphisms. -/
theorem isProductCylinder_unique {T : TriangulationB X} {Z : T.Cylinder}
    (h : IsProductCylinder Z) :
    Z.toTriangulationB.numVertices = T.numVertices + T.numVertices ∧
      ∀ s t : Finset (Fin T.numVertices),
        s.map Z.bottom.toEmbedding ∪ t.map Z.top.toEmbedding ∈ Z.toTriangulationB.faces ↔
          s.map T.prism.bottom.toEmbedding ∪ t.map T.prism.top.toEmbedding ∈
            T.prism.toTriangulationB.faces := by
  refine ⟨?_, fun s t => (h.2.2 s t).trans ((isProductCylinder_prism T).2.2 s t).symm⟩
  have hb : Function.Bijective (Sum.elim Z.bottom Z.top) := by
    refine ⟨Function.Injective.sumElim Z.bottom.injective Z.top.injective
      fun a b => (h.2.1 a b).ne, fun x => ?_⟩
    rcases h.1 x with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨Sum.inl a, ha⟩
    · exact ⟨Sum.inr a, ha⟩
  simpa using (Fintype.card_of_bijective hb).symm

/-- The vertices of a product cylinder are numbered as those of the prism. -/
theorem isProductCylinder_numbering {T : TriangulationB X} {Z : T.Cylinder}
    (h : IsProductCylinder Z) (a : Fin T.numVertices) :
    (Z.bottom a : ℕ) = a ∧ (Z.top a : ℕ) = T.numVertices + a := by
  have hN := (isProductCylinder_unique h).1
  let g : Fin (T.numVertices + T.numVertices) → Fin Z.toTriangulationB.numVertices :=
    Fin.addCases Z.bottom Z.top
  have hg : StrictMono g := by
    intro i j hij
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [g, Fin.addCases_left, Fin.addCases_right]
    · exact Z.bottom.strictMono hij
    · exact h.2.1 _ _
    · simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
      omega
    · exact Z.top.strictMono (by simp only [Fin.lt_def, Fin.val_natAdd] at hij ⊢; omega)
  have key : ∀ i, (g i : ℕ) = i := fun i => by
    have hid : StrictMono (Fin.cast hN ∘ g) := fun x y hxy => hg hxy
    have := congrArg Fin.val (congrFun ((hid.range_inj strictMono_id).1
      (by rw [Set.range_id, Function.Surjective.range_eq (Finite.injective_iff_surjective.1
        hid.injective)])) i)
    simpa using this
  have h₁ := key (Fin.castAdd _ a)
  have h₂ := key (Fin.natAdd _ a)
  simp only [g, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Renumbering undoes a renumbered copy. -/
theorem map_map_symm {n m : ℕ} (e e' : Fin n ↪o Fin m) (σ : Equiv.Perm (Fin m))
    (h : ∀ a, e' a = σ (e a)) (s : Finset (Fin n)) :
    (s.map e'.toEmbedding).map σ.symm.toEmbedding = s.map e.toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext a
  simp [h]

/-- A point of a renumbered simplex, read in the old numbers. -/
theorem map_apply_renumbered {n m : ℕ} (g g' : Fin n → Fin m) (σ : Equiv.Perm (Fin m))
    (h : ∀ a, g' a = σ (g a)) (p : stdSimplex ℝ (Fin n)) (j : Fin m) :
    (stdSimplex.map g' p : Fin m → ℝ) (σ j) = (stdSimplex.map g p : Fin m → ℝ) j := by
  simp [FunOnFinite.linearMap_apply_apply, h]

/-- A renumbered simplex is the same singular simplex. -/
theorem toSingular_renumbered {W : TriangulationB X} (σ : Equiv.Perm (Fin W.numVertices)) {d : ℕ}
    (s' : (W.reindex σ).Simplex d) (s : W.Simplex d) (h : ∀ i, s'.vertex i = σ (s.vertex i))
    (p : stdSimplex ℝ (Fin (d + 1))) : s'.toSingular p = s.toSingular p :=
  congrArg W.toHomeomorph (Subtype.ext (funext fun j =>
    map_apply_renumbered s.vertex s'.vertex σ h p j))

/-- A cylinder with its vertices renumbered, each end keeping its order. -/
noncomputable def renumbered {T : TriangulationB X} (Z : T.Cylinder)
    (σ : Equiv.Perm (Fin Z.toTriangulationB.numVertices))
    (hb : StrictMono fun a => σ (Z.bottom a)) (ht : StrictMono fun a => σ (Z.top a)) :
    T.Cylinder where
  toTriangulationB := Z.toTriangulationB.reindex σ
  bottom := OrderEmbedding.ofStrictMono _ hb
  top := OrderEmbedding.ofStrictMono _ ht
  bottom_mem s hs := (congrArg (· ∈ Z.toTriangulationB.faces)
    (map_map_symm Z.bottom (OrderEmbedding.ofStrictMono _ hb) σ (fun _ => rfl) s)).mpr
      (Z.bottom_mem s hs)
  top_mem s hs := (congrArg (· ∈ Z.toTriangulationB.faces)
    (map_map_symm Z.top (OrderEmbedding.ofStrictMono _ ht) σ (fun _ => rfl) s)).mpr
      (Z.top_mem s hs)
  toSingular_bottom s p := (toSingular_renumbered σ _ (s.map Z.bottom Z.bottom_mem)
    (fun i => (Simplex.map_vertex _ _ s i).trans
      (congrArg σ (Simplex.map_vertex Z.bottom Z.bottom_mem s i).symm)) p).trans
    (Z.toSingular_bottom s p)
  toSingular_top s p := (toSingular_renumbered σ _ (s.map Z.top Z.top_mem)
    (fun i => (Simplex.map_vertex _ _ s i).trans
      (congrArg σ (Simplex.map_vertex Z.top Z.top_mem s i).symm)) p).trans
    (Z.toSingular_top s p)

/-- Two points, each triangulated by itself. -/
noncomputable def twoPoints : TriangulationB
    (↥(⋃ s ∈ ({s | s.card = 1} : Set (Finset (Fin 2))),
      AbstractSimplicialComplex.closedFace s)) where
  numVertices := 2
  faces := {s | s.card = 1}
  nonempty_of_mem _ h := Finset.card_pos.1 (by rw [Set.mem_ofPred_eq] at h; omega)
  down_closed s hs t hts ht := le_antisymm ((Finset.card_le_card hts).trans_eq hs) ht.card_pos
  singleton_mem v := Finset.card_singleton v
  toHomeomorph := Homeomorph.refl _

/-- The prism over two points with the vertices in the order bottom, top, bottom, top. -/
noncomputable def interleaved : twoPoints.Cylinder :=
  renumbered twoPoints.prism (Equiv.swap (1 : Fin (2 + 2)) (2 : Fin (2 + 2)))
    (fun (a b : Fin 2) h => by revert h; fin_cases a <;> fin_cases b <;> decide)
    (fun (a b : Fin 2) h => by revert h; fin_cases a <;> fin_cases b <;> decide)

/-- The interleaved cylinder has the simplices of the prism, each bottom vertex before its top
copy, but it is no product cylinder. -/
theorem not_isProductCylinder_interleaved : ¬ IsProductCylinder interleaved := by
  intro h
  have h' := Fin.lt_def.1 (h.2.1 (1 : Fin 2) (0 : Fin 2))
  rw [show (interleaved.bottom (1 : Fin 2) : ℕ) = 2 from rfl,
    show (interleaved.top (0 : Fin 2) : ℕ) = 1 from rfl] at h'
  omega

end LatticeConjectures
