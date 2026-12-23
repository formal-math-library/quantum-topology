/-
The unit of the disks, and a map over the nerve of pointed finite sets that is no disk algebra.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.OperadicNervePair

/-!
# The unit of the disks

* `FactorizationHomology.edge_mem_disk2Op`: the edge of a morphism between two families of
  disjoint unions of model disks is an edge of the disks.
* `FactorizationHomology.isCoCartesianEdge_disk2Op_edge_ofEmpty`: the unit of the disks is the
  empty surface: the edge of the disks from the empty family to an empty surface is
  coCartesian.
* `FactorizationHomology.not_isDiskAlgebra_ofInvariant_true`: the invariant that every surface
  has is a map over the nerve of pointed finite sets whose restriction to the disks is not a
  disk algebra in truth values, since it does not send the unit to the unit.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace FactorizationHomology

variable {s : Bool}

/-- The edge of a morphism between two families of disjoint unions of model disks is an edge
of the disks. -/
theorem edge_mem_disk2Op {b : Bool}
    {X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (F : X ⟶ Y) (hX : ∀ i, Surface.IsDiskUnion b (X.2 i))
    (hY : ∀ j, Surface.IsDiskUnion b (Y.2 j)) :
    OperadicNerve.edge F ∈ (Disk2Op.{u} s b).obj (op ⦋1⦌) := by
  have key : ∀ Z : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s),
      Z = X ∨ Z = Y → ∀ j, Surface.IsDiskUnion b (Z.2 j) := by
    rintro Z (rfl | rfl) j
    exacts [hX j, hY j]
  exact fun v => key _ (OperadicNerve.family_map_edge F v)

/-- The edge from the empty family to an empty surface is an edge of the disks. -/
theorem edge_ofEmpty_mem_disk2Op (b : Bool) (E : Surface.{u} s) [IsEmpty E] :
    OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj
      (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) E)) ∈
        (Disk2Op.{u} s b).obj (op ⦋1⦌) :=
  edge_mem_disk2Op _ (fun i => i.elim0) fun _ => Surface.IsDiskUnion.of_isEmpty b E

/-- The unit of the disks is the empty surface: the edge of the disks from the empty family to
an empty surface is coCartesian. -/
theorem isCoCartesianEdge_disk2Op_edge_ofEmpty (b : Bool) (E : Surface.{u} s) [IsEmpty E] :
    IsCoCartesianEdge ((Disk2Op.{u} s b).ι ≫ (Mfld2Op.{u} s).2)
      ⟨OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj
        (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) E)),
        edge_ofEmpty_mem_disk2Op b E⟩ :=
  OperadicNerve.isCoCartesianEdge_memberSubcomplex (Surface.IsDiskUnion b) ⟨_, _⟩
    (OperadicNerve.isCoCartesianEdge_edge_of_isEmpty ‹IsEmpty E›
      (fun Z => Surface.nonempty_unique_hom_of_isEmpty E Z) _)

/-- The invariant that every surface has is a map over the nerve of pointed finite sets whose
restriction to the disks is not a disk algebra in truth values: it sends the empty surface,
the unit of the disks, to the truth value "true", and the unit of the disjunction is
"false". -/
theorem not_isDiskAlgebra_ofInvariant_true (s b : Bool) :
    ¬ IsDiskAlgebra s b PropFam.proj.{u + 1}
      ((Disk2Op s b).ι ≫
        Mfld2Op.ofInvariant (fun _ : Surface.{u} s => True) fun _ _ _ h => h) := by
  intro h
  have h1 : IsCoCartesianEdge PropFam.proj.{u + 1}
      ((Mfld2Op.ofInvariant (fun _ : Surface.{u} s => True) fun _ _ _ h => h).app _
        (OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj
          (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)
            ((Surface.plane.{u} s).restrict ⊥))))) :=
    h.2.2 _ (isCoCartesianEdge_disk2Op_edge_ofEmpty b ((Surface.plane.{u} s).restrict ⊥))
  rw [Mfld2Op.ofInvariant_app_edge, PropFam.isCoCartesianEdge_iff] at h1
  obtain ⟨a, -⟩ := (h1 (0 : Fin 1)).1 trivial
  exact a.elim0

end FactorizationHomology
