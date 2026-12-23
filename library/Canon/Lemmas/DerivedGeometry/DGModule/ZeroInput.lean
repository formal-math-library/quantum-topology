import Canon.DerivedGeometry.DG.MultilinearMap

/-!
# Multilinear maps of dg modules vanish where an input is zero

* `DerivedGeometry.MultilinearMap.toFun_eq_zero`: a member that is zero at one of the inputs.
-/

universe v u

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

/-- A multilinear map vanishes on a tuple with a member zero at one of its inputs. -/
theorem MultilinearMap.toFun_eq_zero {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ}
    {M : Fin p → DGModule A} {S : Finset (Fin p)} {Q : DGModule B}
    (f : MultilinearMap φ M S Q) {a : Fin p} (ha : a ∈ S) (x : ∀ b, (M b).Homog)
    (h : (x a).val = 0) : f.toFun x = 0 := by
  have e : x = DGModule.slot x a ⟨(x a).degree, 0, zero_mem _⟩ := by
    funext b
    rcases eq_or_ne b a with rfl | hb
    · simp [DGModule.slot, DGModule.Homog.ext_iff, h]
    · simp [hb]
  rw [e]
  exact (f.inSlot ha x _).map_zero

end DerivedGeometry
