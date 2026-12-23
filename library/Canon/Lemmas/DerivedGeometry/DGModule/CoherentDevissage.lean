import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientTruncation
import Canon.Lemmas.DerivedGeometry.DGModule.ConnectiveCover
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderQuotient

/-!
# Coherent modules are built from modules with homology in one degree

Over a connective dg algebra the coherent semifree modules are iterated extensions of modules with
finitely generated homology in one degree, by truncation.

## Main result

* `DerivedGeometry.SemifreeModule.prop_of_isCoherent`
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule (quasiIsomorphisms)

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- **Coherent modules are built from those with homology in one degree.**  A class of semifree
modules invariant under quasi-isomorphisms and closed under extensions by cells contains the
coherent modules if it contains those with finitely generated homology in one degree. -/
theorem prop_of_isCoherent (hA : ∀ e < 0, A.deg e = ⊥) {Q : SemifreeModule A → Prop}
    (hquasi : ∀ {M N : SemifreeModule A} (f : M.toDGModule ⟶ N.toDGModule),
      quasiIsomorphisms A f → Q M → Q N)
    (hmiddle : ∀ {L K P : SemifreeModule A} {i : L.toDGModule ⟶ K.toDGModule}
      {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis} {e : P.basis → K.basis},
      IsCellQuotient i q h e → Q L → Q P → Q K)
    (hsingle : ∀ (M : SemifreeModule A) (m : ℤ), (∀ i ≠ m, M.toDGModule.HomologyVanishes i) →
      M.toDGModule.HasFiniteHomology m → Q M)
    {M : SemifreeModule A} (hM : M.toDGModule.IsCoherent) : Q M := by
  obtain ⟨⟨a, b, hab⟩, -⟩ := id hM
  suffices h : ∀ (d : ℕ) (a : ℤ) (M : SemifreeModule A), M.toDGModule.IsCoherent →
      (∀ i, i < a ∨ a + d ≤ i → M.toDGModule.HomologyVanishes i) → Q M from
    h (b + 1 - a).toNat a M hM fun i hi => hab i (hi.imp_right fun h => by omega)
  clear hM hab
  intro d
  induction d with
  | zero => exact fun a M hM h => hsingle M 0 (fun i _ => h i (by omega)) (hM.2 0)
  | succ d ih =>
    intro a M hM h
    obtain ⟨L, f, hlow, hiso, -, -⟩ :=
      DGModule.exists_semifree_connectiveCover M.toDGModule (a + 1) hA
    obtain ⟨K, P, i, q, g, g', r, hq, hr, hr'⟩ := exists_cylinder_quotient f
    have hP : ∀ j, a + 1 ≤ j → P.toDGModule.HomologyVanishes j := fun j hj =>
      hq.homologyVanishes_of_comp hr' hr (hiso j hj).1 fun x hx hb => by
        rcases lt_or_ge (j - 1) (a + 1) with h' | h'
        · exact hlow _ h' hx
        · exact (hiso _ h').2 x hx hb
    have hK : K.toDGModule.IsCoherent := DGModule.IsCoherent.of_quasiIso r hr' hM
    obtain ⟨hLc, hPc⟩ := hq.isCoherent_of_homologyVanishes hlow hP hK
    have hKv : ∀ j, j < a ∨ a + (d + 1 : ℕ) ≤ j → K.toDGModule.HomologyVanishes j :=
      fun j hj => (h j hj).of_injOn r (hr' j).2
    refine hquasi r hr' (hmiddle hq (ih (a + 1) L hLc fun j hj => hj.elim (hlow j) fun hj =>
      (hq.homologyVanishes_of_middle hlow hP (hKv j (Or.inr (by omega)))).1)
        (hsingle P a (fun j hj => ?_) (hPc.2 a)))
    rcases lt_or_gt_of_ne hj with hj | hj
    · exact (hq.homologyVanishes_of_middle hlow hP (hKv j (Or.inl hj))).2
    · exact hP j (by omega)

end DerivedGeometry.SemifreeModule
