import Canon.AlgebraicGeometry.Spectral.FlatRingMap

/-!
# Examples of flat maps of ring spectra

The identity is flat, and so is every map to a ring spectrum without homotopy groups.
-/

open CategoryTheory DirectSum FurtherNotions FurtherTheory TensorProduct

namespace ComplementaryLemmas.SpectralScheme

open HomotopyPiece StableConjugation

variable {A B : CommutativeRingSpectrum} (φ : A ⟶ B)

/-- A map of ring spectra sends the class of a loop to the class of its image. -/
theorem homotopyPieceMap_ofLoop {k : ℤ} {d n : ℕ} (hd : (d : ℤ) = k + n)
    (hn : (-k).toNat + 2 ≤ n) (p : GenLoop (Fin d) (A.obj.X n) (A.obj.base n)) :
    homotopyPieceMap φ k (ofLoop hd hn p) = ofLoop hd hn (mapLoop φ.hom.toHom p) :=
  classLift_naiveClass (X := A.obj.toMatrixGroupSpectrum) _ _ _ _ hd hn p

theorem homotopyPieceMap_id (k : ℤ) (x : HomotopyPiece A.obj k) : homotopyPieceMap (𝟙 A) k x = x := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  exact homotopyPieceMap_ofLoop _ _ _ _

/-- The identity is flat. -/
theorem isFlatMap_id : IsFlatMap (𝟙 A) :=
  ⟨.id _, fun x => (homotopyPieceMap_id 0 x).symm, .id _, fun k =>
    ⟨(TensorProduct.rid (HomotopyPiece A.obj 0) (HomotopyPiece A.obj k)).toAddEquiv, fun x b =>
      (TensorProduct.rid_tmul _ _).trans (congrArg (b • ·) (homotopyPieceMap_id k x).symm)⟩⟩

/-- A map to a ring spectrum without homotopy groups is flat. -/
theorem isFlatMap_of_subsingleton (h : ∀ k, Subsingleton (HomotopyPiece B.obj k)) :
    IsFlatMap φ := by
  let f : HomotopyPiece A.obj 0 →+* HomotopyPiece B.obj 0 :=
    { toFun _ := 0
      map_one' := Subsingleton.elim _ _
      map_mul' _ _ := Subsingleton.elim _ _
      map_zero' := rfl
      map_add' _ _ := (add_zero 0).symm }
  let _ : Algebra (HomotopyPiece A.obj 0) (HomotopyPiece B.obj 0) := f.toAlgebra
  exact ⟨f, fun _ => Subsingleton.elim _ _,
    inferInstanceAs (Module.Flat (HomotopyPiece A.obj 0) (HomotopyPiece B.obj 0)), fun k =>
    ⟨⟨⟨fun _ => 0, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => (add_zero 0).symm⟩, fun _ _ => Subsingleton.elim _ _⟩⟩

end ComplementaryLemmas.SpectralScheme
