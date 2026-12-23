import Canon.DerivedGeometry.DG.SemifreeOperators

/-!
# The sign twist of multilinear operations

An operation with inputs at the positions of `S` is multiplied by `(-1)^(|S|+1)`.  The twist is
compatible with composition and keeps identities, so it gives an endofunctor of the operator
category of semifree modules.  It tells apart sign conventions for operations without inputs.

## Main definitions

* `DerivedGeometry.Koszul.signTwist R`: the endofunctor.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.Koszul

variable {k : Type u} [CommRing k]

/-- The sign `(-1)^{|S|+1}` of an operation with inputs at the positions of `S`. -/
def operationSign {p : ℕ} (S : Finset (Fin p)) : ℤ :=
  (((S.card : ℤ) + 1).negOnePow : ℤ)

/-- A multilinear map times an integer. -/
def signedMap {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ} {M : Fin p → DGModule A}
    {S : Finset (Fin p)} {N : DGModule B} (c : ℤ) (f : MultilinearMap φ M S N) :
    MultilinearMap φ M S N where
  toFun x := c • f.toFun x
  mem' x := zsmul_mem (f.mem' x) c
  congr' h := congrArg (c • ·) (f.congr' h)
  map_add' ha x _ u v hu hv := by rw [f.map_add' ha x u v hu hv, smul_add]
  map_smul' ha x _ r hr := by
    rw [f.map_smul' ha x r hr, smul_comm c, smul_comm c (φ.toAlgHom r)]
  d_apply' x := by
    rw [map_zsmul, f.d_apply', Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => smul_comm c _ _

/-- The twist of every operation by its sign. -/
noncomputable def signTwist (R : CommDGAlgCat.{u} k) :
    SemifreeOperators R ⥤ SemifreeOperators R where
  obj X := X
  map {X Y} F := ⟨{
      algHom := F.1.algHom
      indexHom := F.1.indexHom
      maps := fun j => signedMap (operationSign (fibre F.1.indexHom j)) (F.1.maps j) }, F.2⟩
  map_id X := Subtype.ext <| ModuleTuple.Hom.ext rfl rfl fun j x => by
    show operationSign (fibre (𝟙 X.index : X.index ⟶ X.index) j) • _ = _
    have h1 : operationSign (p := X.index.card) (fibre (𝟙 X.index : X.index ⟶ X.index) j) = 1 := by
      unfold operationSign
      erw [ModuleTuple.fibre_id]
      erw [Finset.card_singleton]
      rfl
    exact (congrArg (fun c : ℤ => c • _) h1).trans (one_smul ℤ _)
  map_comp {X Y Z} F G := Subtype.ext <| ModuleTuple.Hom.ext rfl rfl fun l x => by
    show operationSign (fibre (F.1.indexHom ≫ G.1.indexHom : X.index ⟶ Z.index) l) •
        (((crossing _ _ _).negOnePow : ℤ) • (G.1.maps l).toFun _) =
      ((crossing _ _ _).negOnePow : ℤ) • (operationSign (fibre G.1.indexHom l) •
        (G.1.maps l).toFun _)
    rw [smul_comm]
    refine congrArg _ ?_
    rw [(G.1.maps l).map_signs (fun j => ((fibre F.1.indexHom j).card : ℤ) + 1)
      (MultilinearMap.values F.1.maps x) (MultilinearMap.values
        (fun i => signedMap (operationSign (fibre F.1.indexHom i)) (F.1.maps i)) x)
      fun j _ => ⟨rfl, rfl⟩, operationSign, operationSign,
      sign_smul_smul]
    refine congrArg₂ (fun (s : ℤ) w => s • w) (sign_congr ?_) rfl
    have h := (isPreimage_fibre F.1.indexHom G.1.indexHom l).sum fun _ => (1 : ℤ)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero, Int.cast_natCast]; try exact sub_self _)) -(congrArg (Int.cast : ℤ → ZMod 2) h)

end DerivedGeometry.Koszul
