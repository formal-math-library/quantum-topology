/-
Triangulations along the tensor data of decorated duals.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Decorated.TensorData
import Canon.Lemmas.DefectTQFT.MarkedFamily
import Canon.Lemmas.DefectTQFT.SmoothBord.Equivalence

/-!
# Triangulations along the tensor data of decorated duals

A complex with renamed vertices triangulates the same decorated manifolds with smooth strata.  So
the isomorphisms of the tensor data of decorated duals carry triangulations of these manifolds.

## Main definition

* `DefectTQFT.OrbifoldLabels.Decoration.marks`

## Main results

* `DefectTQFT.Triangulation.exists_renameIso`: renamings carry triangulations.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace DefectTQFT

open StratifiedComplex

section Renaming

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M N : DefectObj D} {X : DecoratedClosed F}

/-- A complex with renamed vertices triangulates the same manifold. -/
theorem Triangulation.exists_rename (a : Triangulation M X) {f : ℕ → ℕ}
    (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f) :
    ∃ b : Triangulation N X, ∀ x, markPoint f M.complex.vertexFinset (a.1.symm x).1 =
      (b.1.symm x).1 := by
  obtain ⟨K, hK⟩ := N
  obtain rfl : K = M.complex.map f := hN
  obtain ⟨e, he⟩ := exists_iso_map M.complex hf
  exact ⟨⟨e.toHomeomorph.symm.trans a.1, a.2.trans_iso X.mem_stratum e.symm⟩, fun x => (he _).symm⟩

/-- A complex with renamed vertices triangulates the same manifold, and the renaming triangulates
the identity, in both directions. -/
theorem Triangulation.exists_renameIso (a : Triangulation M X) {f g : ℕ → ℕ}
    (hf : Set.InjOn f M.complex.vertices) (hN : N.complex = M.complex.map f)
    (hg : Set.InjOn g N.complex.vertices) (hM : M.complex = N.complex.map g)
    (hgf : ∀ v ∈ M.complex.vertices, g (f v) = v) :
    ∃ b : Triangulation N X,
      (∀ x, markPoint f M.complex.vertexFinset (a.1.symm x).1 = (b.1.symm x).1) ∧
      Triangulates a b (DefectObj.renameIso f g hf hN hg hM hgf).hom (𝟙 X) ∧
      Triangulates b a (DefectObj.renameIso f g hf hN hg hM hgf).inv (𝟙 X) := by
  obtain ⟨b, hb⟩ := a.exists_rename hf hN
  refine ⟨b, hb, ?_, ?_⟩ <;> rw [DecoratedClosed.id_eq_homeoHom]
  · exact Triangulates.renameHom a b hf hN _ hb
  · refine Triangulates.renameHom b a hg hM _ fun x => ?_
    rw [← hb, markPoint_markPoint fun v hv _ => ?_]
    · exact (markPoint_congr (fun v hv => hgf v (mem_vertexFinset.1 hv)) _).trans
        (markPoint_id_space _)
    · rw [hN, vertexFinset_map hf]
      exact Finset.mem_image_of_mem f hv

/-- Equal complexes triangulate the same manifolds. -/
theorem Triangulation.exists_eqToHom (a : Triangulation M X) (h : M = N) :
    ∃ b : Triangulation N X, Triangulates a b (eqToHom h) (𝟙 X) ∧
      Triangulates b a (eqToHom h.symm) (𝟙 X) := by
  subst h
  exact ⟨a, .id a, .id a⟩

end Renaming

namespace OrbifoldLabels.Decoration

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {A : OrbifoldLabels D} (Δ : A.Decoration)
  {F : (adjacencyLevel.{u} (m + 1)).Maps D.Label}

/-- The renumbering of a disjoint union of decorated duals carries triangulations of decorated
manifolds. -/
theorem exists_unionIso {X Y : BordismB.ClosedOrientedManifold m}
    {t : OrderedTriangulation X} {t' : OrderedTriangulation Y} {P Q : DecoratedClosed F}
    (a : Triangulation (Δ.obj t) P) (b : Triangulation (Δ.obj t') Q) :
    ∃ c : Triangulation (Δ.obj (X := X ⊗ Y) (t.sum t')) (P.sum Q),
      Triangulates (a.tensor b) c (Δ.unionIso t t').hom (𝟙 (P.sum Q)) ∧
      Triangulates c (a.tensor b) (Δ.unionIso t t').inv (𝟙 (P.sum Q)) :=
  have ⟨c, hc⟩ := (a.tensor b).exists_renameIso _ _ _ _ _
  ⟨c, hc.2⟩

/-- The isomorphisms of the tensor data carry triangulations of decorated manifolds. -/
def marks : Δ.tensorData.Marks (triangulationMarking D F) :=
  have hu := (Triangulation.empty D F).exists_eqToHom (Δ.unitObj_eq unitState)
  { unit := hu.choose
    rel_unit := hu.choose_spec.1
    rel_unit_inv := hu.choose_spec.2
    tensor := fun a b => (Δ.exists_unionIso a b).choose
    rel_tensor := fun a b => (Δ.exists_unionIso a b).choose_spec.1
    rel_tensor_inv := fun a b => (Δ.exists_unionIso a b).choose_spec.2 }

end OrbifoldLabels.Decoration

end DefectTQFT

end
