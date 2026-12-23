/-
Transformations between colimit cocones.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentOverNerve
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.SupSquare

/-!
# Transformations between colimit cocones

A transformation between two colimit cocones that is invertible on the diagrams is invertible
at the vertices.  Its diagonal is a cocone on the first diagram, with the vertex of the second:
it is a colimit cocone since it is invertibly homotopic to the second one, by the supremum of
the coordinates of the square, and it receives an edge from the first one, by their infimum,
so that this edge joins two strongly initial vertices.

## Main results

* `InfinityCat.IsColimitCocone.isInvertibleEdge_of_transformation`: the comparison of vertices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

noncomputable section

/-! ### Maps of the square -/

variable {K : SSet.{u}}

/-- The diagonal of a cylinder of cylinders: on vertices, `(k, a) ↦ ((k, a), a)`. -/
def cylinderDiag (K : SSet.{u}) : K ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] := lift (𝟙 _) (snd K Δ[1])

/-- The map `((k, a), t) ↦ ((k, a), max a t)`. -/
def cylinderSup (K : SSet.{u}) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (fst _ _) (lift (fst (K ⊗ Δ[1]) Δ[1] ≫ snd K Δ[1]) (snd _ _) ≫ supSquare)

/-- The map `((k, t), a) ↦ ((k, a), min a t)`. -/
def cylinderInf (K : SSet.{u}) : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _))
    (lift (snd _ _) (fst (K ⊗ Δ[1]) Δ[1] ≫ snd K Δ[1]) ≫ infSquare)

/-- At time `0` the supremum gives the diagonal. -/
theorem ι₀_cylinderSup (K : SSet.{u}) : ι₀ ≫ cylinderSup K = cylinderDiag K := by
  rw [cylinderSup, cylinderDiag, comp_lift]
  congr 1
  rw [← Category.assoc]
  exact (congrArg (· ≫ supSquare) (comp_lift _ _ _)).trans (lift_const_zero_supSquare _)

/-- At time `1` the supremum gives the end of the cylinder. -/
theorem ι₁_cylinderSup (K : SSet.{u}) : ι₁ ≫ cylinderSup K = ι₁ := by
  ext m ⟨k, a⟩ <;> first
  | rfl
  | skip
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (a i : Fin 2) ⊔ 1 = 1
  generalize (a i : Fin 2) = b
  revert b; decide

/-- The diagonal starts at the vertex `(0, 0)`. -/
theorem ι₀_cylinderDiag (K : SSet.{u}) : ι₀ ≫ cylinderDiag K = ι₀ ≫ ι₀ := by
  rw [cylinderDiag, comp_lift, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, ι₀_fst, Category.comp_id]
  · rw [lift_snd, Category.assoc, ι₀_snd, ι₀_snd, comp_const]

/-- The diagonal ends at the vertex `(1, 1)`. -/
theorem ι₁_cylinderDiag (K : SSet.{u}) : ι₁ ≫ cylinderDiag K = ι₁ ≫ ι₁ := by
  rw [cylinderDiag, comp_lift, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, ι₁_fst, Category.comp_id]
  · rw [lift_snd, Category.assoc, ι₁_snd, ι₁_snd, comp_const]

/-- Over the far end the supremum is constant. -/
theorem ι₁_whiskerRight_cylinderSup (K : SSet.{u}) :
    ι₁ ▷ Δ[1] ≫ cylinderSup K = fst K Δ[1] ≫ ι₁ ≫ ι₁ := by
  ext m ⟨k, t⟩ <;> first
  | rfl
  | skip
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (1 : Fin 2) ⊔ t i = 1
  generalize (t i : Fin 2) = b
  revert b; decide

/-- The track of the supremum at `(k, 0)` is that of the square at the near end. -/
theorem component_zero_cylinderSup (k : K _⦋0⦌) :
    lift (const (k, stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ cylinderSup K =
      lift (const k) (𝟙 Δ[1]) ≫ ι₀ ▷ Δ[1] := by
  ext m t <;> first
  | rfl
  | skip
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (0 : Fin 2) ⊔ t i = t i
  generalize (t i : Fin 2) = b
  revert b; decide

/-- The track of the supremum at `(k, 1)` is constant. -/
theorem component_one_cylinderSup (k : K _⦋0⦌) :
    lift (const (k, stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ cylinderSup K =
      const k ≫ ι₁ ≫ ι₁ := by
  ext m t <;> first
  | rfl
  | skip
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (1 : Fin 2) ⊔ t i = 1
  generalize (t i : Fin 2) = b
  revert b; decide

/-- The infimum starts at the vertex `(0, 0)`. -/
theorem ι₀_cylinderInf (K : SSet.{u}) : ι₀ ≫ cylinderInf K = fst K Δ[1] ≫ ι₀ ≫ ι₀ := by
  ext m ⟨k, t⟩ <;> rfl

/-- The infimum ends in the far end of the square. -/
theorem ι₁_cylinderInf (K : SSet.{u}) : ι₁ ≫ cylinderInf K = ι₁ ▷ Δ[1] := by
  ext m ⟨k, t⟩ <;> first
  | rfl
  | skip
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (1 : Fin 2) ⊓ t i = t i
  generalize (t i : Fin 2) = b
  revert b; decide

/-- At time `0` the infimum gives the start of the cylinder. -/
theorem δ_one_cylinderInf (K : SSet.{u}) :
    ((K ◁ stdSimplex.δ (1 : Fin 2)) ▷ Δ[1]) ≫ cylinderInf K = fst K Δ[0] ▷ Δ[1] ≫ ι₀ := by
  ext m ⟨⟨k, z⟩, a⟩ <;> first
  | rfl
  | skip
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (a i : Fin 2) ⊓ (SimplexCategory.δ (1 : Fin 2)).toOrderHom (z i) = 0
  rw [show z i = (0 : Fin 1) from Fin.fin_one_eq_zero _]
  change (a i : Fin 2) ⊓ (0 : Fin 2) = 0
  generalize (a i : Fin 2) = b
  revert b; decide

/-- At time `1` the infimum gives the diagonal. -/
theorem δ_zero_cylinderInf (K : SSet.{u}) :
    ((K ◁ stdSimplex.δ (0 : Fin 2)) ▷ Δ[1]) ≫ cylinderInf K =
      fst K Δ[0] ▷ Δ[1] ≫ cylinderDiag K := by
  ext m ⟨⟨k, z⟩, a⟩ <;> first
  | rfl
  | skip
  induction m using Opposite.rec with | op m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply SSet.stdSimplex.ext
  intro i
  change (a i : Fin 2) ⊓ (SimplexCategory.δ (0 : Fin 2)).toOrderHom (z i) = a i
  rw [show z i = (0 : Fin 1) from Fin.fin_one_eq_zero _]
  change (a i : Fin 2) ⊓ (1 : Fin 2) = a i
  generalize (a i : Fin 2) = b
  revert b; decide

/-! ### The comparison of vertices -/

variable {C : SSet.{u}}

/-- A constant edge is the degenerate edge at its vertex. -/
theorem isInvertibleEdge_of_eq_const {x : C _⦋0⦌} {g : (Δ[1] : SSet.{u}) ⟶ C}
    (h : g = const x) : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv g)) :=
  isInvertibleEdge_of_edge_eq (f := Edge.id x)
    ((yonedaEquiv_const_edge x).symm.trans (congrArg SSet.yonedaEquiv h).symm)
    (isInvertibleEdge_id _)

/-- The supremum of a transformation that is invertible at the near end is invertible. -/
theorem isInvertibleTransformation_cylinderSup (L : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) {x' : C _⦋0⦌}
    (hx' : ι₁ ≫ ι₁ ≫ L = const x') (hL : IsInvertibleTransformation (ι₀ ▷ Δ[1] ≫ L)) :
    IsInvertibleTransformation (cylinderSup K ≫ L) := by
  rintro ⟨k, a⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    revert i
    decide
  · exact isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ ι₀ ▷ Δ[1] ≫ L)))
      (congrArg SSet.yonedaEquiv ((Category.assoc _ _ L).symm.trans
        ((congrArg (· ≫ L) (component_zero_cylinderSup k)).trans (Category.assoc _ _ L))).symm)
      (hL k)
  · refine isInvertibleEdge_of_eq_const (x := x') ?_
    rw [← Category.assoc, component_one_cylinderSup, Category.assoc, Category.assoc, hx']
    exact SSet.comp_const _ _

/-- The edge in the slice given by the infimum of a transformation of cocones. -/
theorem nonempty_edge_coconeVertexOf (L : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) {x x' : C _⦋0⦌}
    (hx : ι₁ ≫ ι₀ ≫ L = const x) (hd₀ : ι₀ ≫ cylinderDiag K ≫ L = ι₀ ≫ ι₀ ≫ L)
    (hd₁ : ι₁ ≫ cylinderDiag K ≫ L = const x') (e : Edge x x')
    (he : ι₁ ▷ Δ[1] ≫ L = snd _ _ ≫ yonedaEquiv.symm e.edge) :
    ∃ E : Edge (altSlice.coconeVertexOf (ι₀ ≫ L) x rfl hx)
        (altSlice.coconeVertexOf (cylinderDiag K ≫ L) x' hd₀ hd₁),
      (E.map (altSlice.forget _)).edge = e.edge := by
  have hG₀ : ι₀ ≫ cylinderInf K ≫ L = fst K _ ≫ ι₀ ≫ ι₀ ≫ L := by
    rw [← Category.assoc, ι₀_cylinderInf, Category.assoc, Category.assoc]
  have hG₁ : ι₁ ≫ cylinderInf K ≫ L = snd K _ ≫ yonedaEquiv.symm e.edge := by
    rw [← Category.assoc, ι₁_cylinderInf, he]
  have hv : ∀ (i : Fin 2) (z : C _⦋0⦌), C.δ i e.edge = z →
      stdSimplex.δ i ≫ yonedaEquiv.symm e.edge = const z := fun i z hz => by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hz, yonedaEquiv_symm_zero]
  refine ⟨Edge.mk (⟨⟨cylinderInf K ≫ L, yonedaEquiv.symm e.edge⟩, hG₀, hG₁⟩ :
    (altSlice (ι₀ ≫ ι₀ ≫ L)).obj (op ⦋1⦌))
    (Subtype.ext (Prod.ext ?_ (hv 1 x e.src_eq))) (Subtype.ext (Prod.ext ?_ (hv 0 x' e.tgt_eq))),
    yonedaEquiv.apply_symm_apply e.edge⟩
  · exact (Category.assoc _ _ L).symm.trans
      ((congrArg (· ≫ L) (δ_one_cylinderInf K)).trans (Category.assoc _ _ L))
  · exact (Category.assoc _ _ L).symm.trans
      ((congrArg (· ≫ L) (δ_zero_cylinderInf K)).trans (Category.assoc _ _ L))

/-- **A transformation of colimit cocones that is invertible on the diagrams is invertible at
the vertices.** -/
theorem IsColimitCocone.isInvertibleEdge_of_transformation [Quasicategory C]
    (L : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) {x x' : C _⦋0⦌}
    (hh : IsColimitCocone (ι₀ ≫ L) x) (hh' : IsColimitCocone (ι₁ ≫ L) x')
    (hL : IsInvertibleTransformation (ι₀ ▷ Δ[1] ≫ L)) (e : Edge x x')
    (he : ι₁ ▷ Δ[1] ≫ L = snd _ _ ≫ yonedaEquiv.symm e.edge) :
    IsInvertibleEdge e := by
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨hx', -⟩ := id hh'
  have hd₀ : ι₀ ≫ cylinderDiag K ≫ L = ι₀ ≫ ι₀ ≫ L := by
    rw [← Category.assoc, ι₀_cylinderDiag, Category.assoc]
  have hd₁ : ι₁ ≫ cylinderDiag K ≫ L = const x' := by
    rw [← Category.assoc, ι₁_cylinderDiag, Category.assoc, hx']
  let M := Homotopy.ofCylinder (cylinderSup K ≫ L)
    ((Category.assoc _ _ L).symm.trans (congrArg (· ≫ L) (ι₀_cylinderSup K)))
    ((Category.assoc _ _ L).symm.trans (congrArg (· ≫ L) (ι₁_cylinderSup K)))
  have hM : ι₁ ▷ Δ[1] ≫ M.h = snd _ _ ≫ yonedaEquiv.symm (Edge.id x').edge := by
    show ι₁ ▷ Δ[1] ≫ cylinderSup K ≫ L = _
    rw [← Category.assoc, ι₁_whiskerRight_cylinderSup, Category.assoc, Category.assoc, hx',
      SSet.comp_const, Edge.id_edge, ← yonedaEquiv_const_edge, Equiv.symm_apply_apply,
      SSet.comp_const]
  have hd : IsColimitCocone (cylinderDiag K ≫ L) x' :=
    isColimitCocone_iff_isColimitCylinder.2 ((IsColimitCylinder.iff_of_homotopy M
      ((isInvertibleTransformation_iff_isInvertible M).1
        (isInvertibleTransformation_cylinderSup L hx' hL))
      (Edge.id x') ((isInvertibleEdge_iff_isEquivalenceEdge _).1 (isInvertibleEdge_id _)) hM).2
      (isColimitCocone_iff_isColimitCylinder.1 hh'))
  obtain ⟨E, hE⟩ := nonempty_edge_coconeVertexOf L hx hd₀ hd₁ e he
  exact isInvertibleEdge_of_edge_eq hE
    ((((isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ x rfl hx).1 hh).isInvertibleEdge
      ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ x' hd₀ hd₁).1 hd) E).map _)

end

end InfinityCat
