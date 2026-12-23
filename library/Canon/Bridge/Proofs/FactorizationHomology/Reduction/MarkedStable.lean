/-
The values of a braided square-zero extension at covering morphisms keep to the sides of the marks.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPlanes
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Values

/-!
# The marks give the sides

A covering morphism of families of marked and unmarked planes sends exactly one marked plane into
every marked plane and none into an unmarked one.  So the data of a braided square-zero extension
restrict to the two summands.

* `eq_of_marked`: no two marked planes go into one plane.
* `isStable_planesPseudo`: the data are stable.
* `markedAlgebra`: coherent data on unions of marked and unmarked planes.
-/

open CategoryTheory InfinityCat InfinityCat.OperadicNerve MonoidalCategory MonoidalRightAction Canon

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface PrTensor

universe w

section Covers

variable {m n : ℕ} {c : Fin m → Bool} {d : Fin n → Bool}
  (f : coveringClass.{w}.pieces markedPiece.{w} c ⟶ coveringClass.{w}.pieces markedPiece.{w} d)

/-- A marked plane goes only into marked planes, and has the mark there. -/
theorem mark_of_index {i : Fin m} {j : Fin n} (hi : OperadicNerve.Fam.Hom.index f.1 i = some j)
    (hc : c i = true) : d j = true ∧ ∃ g, f.1.1 i = Sum.inr ⟨j, g⟩ ∧
      (ModelDisk.ofPlane 0 : (markedPiece.{w} (d j)).surface) ∈
        Set.range (MarkedPointSurface.forget.map g) := by
  obtain ⟨g, hg⟩ : ∃ g, f.1.1 i = Sum.inr ⟨j, g⟩ := by
    change Sum.elim (fun _ => none) (fun p => some p.1) (f.1.1 i) = some j at hi
    rcases h : f.1.1 i with z | ⟨j', g⟩
    · rw [h] at hi
      exact nomatch hi
    · rw [h] at hi
      obtain rfl : j' = j := Option.some.inj hi
      exact ⟨g, rfl⟩
  obtain ⟨he, hd⟩ := eq_origin_of_mem_markedPiece ((g.2 _).2 (origin_mem_markedPiece hc))
  exact ⟨hd, g, hg, _, he⟩

/-- No two marked planes go into one plane. -/
theorem eq_of_marked {i i' : Fin m} {j : Fin n}
    (hi : OperadicNerve.Fam.Hom.index f.1 i = some j)
    (hi' : OperadicNerve.Fam.Hom.index f.1 i' = some j) (hc : c i = true) (hc' : c i' = true) :
    i = i' := by
  obtain ⟨-, g, hg, hp⟩ := mark_of_index f hi hc
  obtain ⟨-, g', hg', hp'⟩ := mark_of_index f hi' hc'
  by_contra hne
  exact Set.disjoint_left.1 (f.1.2.2 i i' j g g' hne hg hg') hp hp'

/-- The kind of a plane says whether a marked plane goes into it. -/
theorem decide_exists_marked (j : Fin n) :
    decide (∃ i, OperadicNerve.Fam.Hom.index f.1 i = some j ∧ c i = true) = d j := by
  refine Bool.eq_iff_iff.2 (decide_eq_true_iff.trans
    ⟨fun ⟨i, hi, hc⟩ => (mark_of_index f hi hc).1, fun hd => ?_⟩)
  obtain ⟨i, g, hg, p, hp⟩ := f.2 j _ (origin_mem_markedPiece hd)
  refine ⟨i, ?_, ?_⟩
  · change Sum.elim (fun _ => none) (fun q => some q.1) (f.1.1 i) = some j
    rw [hg]
    rfl
  exact (eq_origin_of_mem_markedPiece ((g.2 p).1 (hp.symm ▸ origin_mem_markedPiece hd))).2

end Covers

variable {k : Type w} [Field k] {A M : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M] in
/-- An included object is on its side. -/
theorem onSide_incl (b : Bool) (y : (SquareZero.sideValue A M b).carrier) :
    SquareZero.OnSide b (((SquareZero.sides A M).incl b).obj y) := by
  cases b
  · exact Limits.isZero_zero M.carrier
  · exact Limits.isZero_zero A.carrier

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M] in
/-- A pair on a side is in the part of that side. -/
theorem isIso_unit_of_onSide {b : Bool} {X : SquareZero A M} (h : SquareZero.OnSide b X) :
    IsIso (((SquareZero.sides A M).adj b).unit.app X) := by
  cases b
  · exact SquareZero.isIso_unit_false X h
  · exact SquareZero.isIso_unit_true X h

variable [BraidedCategory (SquareZero A M)] [BalancedBraided (SquareZero A M)]
  {σ : DiscCocone k (SquareZero A M) (SquareZero A M) HalfPlane.orientation}
  {ψ : σ.oneDisc HalfPlane.whole ≅ 𝟭 (SquareZero A M)}
  (V : HalfPlane.ValComparison σ ψ)

/-- The data of a braided square-zero extension keep to the sides of the marks. -/
theorem isStable_planesPseudo :
    (SquareZero.sides A M).IsStable markedForget
      (HalfPlane.ValComparison.planesPseudo (A := SquareZero.pr A M) V) := by
  intro m n c d f x j
  let X : Fin m → SquareZero A M := fun i => ((SquareZero.sides A M).incl (c i)).obj (x i)
  have hX : ∀ i, SquareZero.OnSide (c i) (X i) := fun i => onSide_incl (c i) (x i)
  have hi : (HalfPlane.planesMor (markedForget.map c d f)).index =
      OperadicNerve.Fam.Hom.index f.1 :=
    markedForget.index_map f
  have h := SquareZero.onSide_value V (HalfPlane.planesMor (markedForget.map c d f)) c X j
    (fun i _ => hX i) fun i i' h₁ h₂ => eq_of_marked f
      ((congrFun hi i).symm.trans h₁) ((congrFun hi i').symm.trans h₂)
  simp only [hi, decide_exists_marked f j] at h
  exact isIso_unit_of_onSide h

/-- Coherent data on covering morphisms of families of unions of marked and unmarked planes, from
those of a braided square-zero extension. -/
def markedAlgebra : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion :=
  (markedPlanes (isStable_planesPseudo V)).toMarkedPseudo

end FactorizationHomology.Bridge

end
