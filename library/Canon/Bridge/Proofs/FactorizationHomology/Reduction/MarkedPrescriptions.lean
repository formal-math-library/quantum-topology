/-
Consistent prescriptions at morphisms of families of marked and unmarked planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShapes
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTriangleReadings
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant

/-!
# Prescriptions at marked edges

The edge of a morphism of families of marked and unmarked planes determines the colours of the
two families and the morphism, so a prescription at such an edge between different families can be
added to a consistent set that has none at that edge.

* `piecesVertex_injective`, `piecesEdge_ne`, `piecesEdge_edge_injective`: the edges differ.
* `PiecesPseudo.isConsistent_insert`: one more prescription.
* `markedHom_mulBeside_ne_dotBeside`: the two morphisms beside the marked plane differ.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface PiecesPseudo

/-- The vertex of a family of planes determines their colours. -/
theorem piecesVertex_injective {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    (h : piecesVertex.{w} c = piecesVertex d) :
    (⟨m, c⟩ : Σ n, Fin n → Bool) = ⟨n, d⟩ := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj (OperadicNerve.vertex_injective (congrArg Subtype.val h))
  exact Sigma.ext rfl
    (heq_of_eq (funext fun i => markedPiece_injective (congrFun (eq_of_heq h') i)))

/-- Edges of morphisms between families of other colours differ. -/
theorem piecesEdge_ne {m n m' n' : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    {c' : Fin m' → Bool} {d' : Fin n' → Bool}
    {f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d}
    {g : coveringClass.{w + 1}.pieces markedPiece c' ⟶ coveringClass.pieces markedPiece d'}
    (h : ((⟨m, c⟩ : Σ n, Fin n → Bool), (⟨n, d⟩ : Σ n, Fin n → Bool)) ≠ (⟨m', c'⟩, ⟨n', d'⟩)) :
    (piecesEdge f).edge ≠ (piecesEdge g).edge := fun e => h (Prod.ext
  (piecesVertex_injective ((piecesEdge f).src_eq.symm.trans
    ((congrArg _ e).trans (piecesEdge g).src_eq)))
  (piecesVertex_injective ((piecesEdge f).tgt_eq.symm.trans
    ((congrArg _ e).trans (piecesEdge g).tgt_eq))))

/-- The edge of a morphism of families of planes determines it. -/
theorem piecesEdge_edge_injective {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    {f g : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d}
    (h : (piecesEdge f).edge = (piecesEdge g).edge) : f = g :=
  FamClass.wide_ext (OperadicNerve.edge_injective (congrArg Subtype.val h))

/-- The multiplication and the attachment beside the marked plane differ. -/
theorem markedHom_mulBeside_ne_dotBeside
    (h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' → ∀ x y,
      dotMaps i x ≠ dotMaps i' y) :
    markedHom.{w + 1} keepsMarks_mulBeside ≠ markedHom (keepsMarks_dotBeside h) := fun e => by
  have h₁ := congrArg
    (fun f => OperadicNerve.Fam.Hom.index f.1 (1 : Fin 3)) e
  exact absurd h₁ (by decide : (some (1 : Fin 2)) ≠ some 0)

namespace PiecesPseudo

variable {k : Type w} [CommRing k] {A : Bool → Pr.{w, w, w+1} k}
  (P : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} A)
  (hV : P.toMarkedPseudo.HasMarkedProjections)

/-- The prescription of an isomorphic morphism at the edge of a morphism of planes. -/
abbrev prescription {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
    (f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d)
    (R : piecesValue A c ⟶ piecesValue A d) (a : (P.val c d).obj ⟨f⟩ ⟶ R) :
    (FamPseudoOn.markedMap hV).Prescription :=
  ⟨_, _, piecesEdge f, P.replacement hV rfl rfl f R a⟩

/-- A prescription between different families at a free edge keeps a set consistent. -/
theorem isConsistent_insert {Std : Set (FamPseudoOn.markedMap hV).Prescription}
    (hStd : (FamPseudoOn.markedMap hV).IsConsistent Std) {m n : ℕ} {c : Fin m → Bool}
    {d : Fin n → Bool}
    (f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d)
    (R : piecesValue A c ⟶ piecesValue A d) (a : (P.val c d).obj ⟨f⟩ ⟶ R)
    (hne : (⟨m, c⟩ : Σ n, Fin n → Bool) ≠ ⟨n, d⟩)
    (hnew : ∀ q ∈ Std, q.2.2.1.edge ≠ (piecesEdge f).edge) :
    (FamPseudoOn.markedMap hV).IsConsistent (insert (P.prescription hV f R a) Std) where
  eq_of_edge := by
    rintro p (rfl | hp) q (rfl | hq) e
    · rfl
    · exact absurd e.symm (hnew q hq)
    · exact absurd e (hnew p hp)
    · exact hStd.eq_of_edge p hp q hq e
  isTrivial_id v r := by
    rintro (he | he)
    · exact absurd (piecesVertex_injective
        ((congrArg Sigma.fst he).symm.trans (congrArg (fun p => p.2.1) he))) hne
    · exact hStd.isTrivial_id v r he

end PiecesPseudo

end FactorizationHomology.Bridge

end
