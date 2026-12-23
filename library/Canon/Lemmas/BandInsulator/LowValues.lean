import Canon.Lemmas.BandInsulator.ClassGroups
import Canon.Lemmas.BandInsulator.TopologicalIso
import Canon.Lemmas.FreeFermion.Table

/-!
# Phases of band insulators in dimensions zero and one

Over a point the phases of a product with a class are the periodic-table entry of the class, and
on the line they are the entries of the degree and of the degree one less.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.topologicalPhases_point_real`: dimension zero.
* `AltlandZirnbauer.LatticeSymmetry.topologicalPhases_AII_point`: Kramers doublets are counted.
* `AltlandZirnbauer.LatticeSymmetry.topologicalPhases_D_point`: the parity.
* `AltlandZirnbauer.LatticeSymmetry.topologicalPhases_BDI_line`: the Majorana chains.
-/

noncomputable section

open KTheory FreeFermion

-- the degrees are read in `ZMod n` as a commutative ring, also when `n` is prime
attribute [local instance 2000] ZMod.commRing CommRing.toRing CommSemiring.toSemiring
  CommRing.toCommSemiring

namespace AltlandZirnbauer.LatticeSymmetry

variable {L : CartanLabel}

/-- In dimension zero the phases are the group of a point in the degree of the class. -/
theorem topologicalPhases_point_real (σ : LatticeSymmetry 0) (h : σ.IsProductWithClass L)
    {s : ZMod 8} (hs : L.degree = Sum.inl s) :
    Nonempty (TopologicalPhases σ ≃+ PointPhases (realClass s)) := by
  obtain ⟨Φ, -⟩ := TopologicalPhases.exists_addEquiv_karoubiK (σ := σ)
  obtain ⟨-, ⟨b⟩, -⟩ := karoubiK_classGroups_real h hs
  let G := fun j : Fin 1 => higherKR (s - ((j : ℕ) : ZMod 8)).val RealSpace.point ∅
    (Set.mapsTo_empty _ _)
  obtain ⟨g⟩ := nonempty_higherKR_point (s - ((0 : ℕ) : ZMod 8)).val
  let ev : ((j : Fin 1) → Fin (Nat.choose 0 j) → G j) ≃+ G 0 :=
    { toFun := fun f => f 0 ⟨0, Nat.one_pos⟩
      invFun := fun a j => Fin.cases (motive := fun j => Fin (Nat.choose 0 j) → G j)
        (fun _ => a) (fun i => i.elim0) j
      left_inv := fun f => funext fun j => funext fun k => by
        obtain rfl := Subsingleton.elim j 0
        exact congrArg (f 0) (Fin.fin_one_eq_zero k).symm
      right_inv := fun a => rfl
      map_add' := fun f g => rfl }
  exact ⟨((Φ.trans b).trans ev).trans (g.trans (congrPoint (congrArg realClass (by
    rw [ZMod.natCast_zmod_val, Nat.cast_zero, sub_zero]))))⟩

/-- Class AII at a point: the integers, the number of filled Kramers doublets. -/
theorem topologicalPhases_AII_point (σ : LatticeSymmetry 0)
    (h : σ.IsProductWithClass (.real .AII)) : Nonempty (TopologicalPhases σ ≃+ ℤ) := by
  obtain ⟨a⟩ := topologicalPhases_point_real σ h (s := 4) rfl
  exact ((pointPhases_realClass 4).1 (Or.inr rfl)).map a.trans

/-- Class D at a point: the parity. -/
theorem topologicalPhases_D_point (σ : LatticeSymmetry 0)
    (h : σ.IsProductWithClass (.real .D)) : Nonempty (TopologicalPhases σ ≃+ ZMod 2) := by
  obtain ⟨a⟩ := topologicalPhases_point_real σ h (s := 2) rfl
  exact ((pointPhases_realClass 2).2.1 (Or.inr rfl)).map a.trans

/-- Class BDI on the line: the winding number of the Majorana chains, and the parity at a
momentum. -/
theorem topologicalPhases_BDI_line (σ : LatticeSymmetry 1)
    (h : σ.IsProductWithClass (.real .BDI)) :
    Nonempty (TopologicalPhases σ ≃+ ℤ × ZMod 2) := by
  obtain ⟨Φ, -⟩ := TopologicalPhases.exists_addEquiv_karoubiK (σ := σ)
  obtain ⟨-, ⟨b⟩, -⟩ := karoubiK_classGroups_real h (s := 1) rfl
  let G := fun j : Fin 2 => higherKR ((1 : ZMod 8) - ((j : ℕ) : ZMod 8)).val RealSpace.point ∅
    (Set.mapsTo_empty _ _)
  obtain ⟨e₀⟩ : Nonempty (G 0 ≃+ ZMod 2) :=
    (nonempty_higherKR_point _).elim fun e =>
      ((pointPhases_realClass _).2.1 (Or.inl rfl)).map e.trans
  obtain ⟨e₁⟩ : Nonempty (G 1 ≃+ ℤ) :=
    (nonempty_higherKR_point _).elim fun e =>
      ((pointPhases_realClass _).1 (Or.inl rfl)).map e.trans
  let ev : ((j : Fin 2) → Fin (Nat.choose 1 j) → G j) ≃+ ℤ × ZMod 2 :=
    { toFun := fun f => (e₁ (f 1 ⟨0, Nat.one_pos⟩), e₀ (f 0 ⟨0, Nat.one_pos⟩))
      invFun := fun p j => Fin.cases (motive := fun j => Fin (Nat.choose 1 j) → G j)
        (fun _ => e₀.symm p.2) (fun i _ => (Fin.fin_one_eq_zero i ▸ e₁.symm p.1)) j
      left_inv := fun f => funext fun j => funext fun k => by
        fin_cases j
        · obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.fin_one_eq_zero _
          exact e₀.symm_apply_apply _
        · obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.fin_one_eq_zero _
          exact e₁.symm_apply_apply _
      right_inv := fun p => Prod.ext (e₁.apply_symm_apply p.1) (e₀.apply_symm_apply p.2)
      map_add' := fun f g => Prod.ext (map_add e₁ _ _) (map_add e₀ _ _) }
  exact ⟨(Φ.trans b).trans ev⟩

end AltlandZirnbauer.LatticeSymmetry

end
