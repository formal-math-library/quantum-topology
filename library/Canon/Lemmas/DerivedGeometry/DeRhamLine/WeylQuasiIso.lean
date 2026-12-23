import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso

/-!
# Quasi-isomorphisms of connections on the line

A map of modules with connection on the line is a quasi-isomorphism of the underlying modules
exactly when it gives a quasi-isomorphism of complexes of modules over the Weyl algebra.

## Main results

* `DerivedGeometry.DeRhamLine.isQuasiIso_single_map_iff`.
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace DerivedGeometry.DeRhamLine

variable {k : Type u} [Field k] {M N : ConnectionModule (lineDerivation k)} (f : M ⟶ N)

/-- The quasi-isomorphisms of modules with connection, read on single tuples. -/
theorem isQuasiIso_single_map_iff :
    ModuleTuple.IsQuasiIso ((ConnectionModule.single (lineDerivation k)).map f).1.1 ↔
      QuasiIso ((toWeylComplex k).map f) := by
  have hsingle : ∀ (a : Fin 1) (n : ℤ) (x : M.toSemifree.toDGModule.carrier)
      (hx : x ∈ M.toSemifree.toDGModule.deg n),
      (((ConnectionModule.single (lineDerivation k)).map f).1.1.maps a).single a n x hx =
        f.toLinearMap x := fun a n x hx => by
    change f.toLinearMap (DGModule.slot (M := fun _ : Fin 1 => M.toSemifree.toDGModule)
      (fun _ : Fin 1 => M.toSemifree.toDGModule.zeroHomog) a ⟨n, x, hx⟩ a).val = _
    rw [show DGModule.slot (fun _ : Fin 1 => M.toSemifree.toDGModule.zeroHomog) a ⟨n, x, hx⟩ a =
      ⟨n, x, hx⟩ from Function.update_self _ _ _]
  have hiff : ∀ n : ℤ, QuasiIsoAt ((toWeylComplex k).map f) n ↔
      ((∀ y ∈ N.toSemifree.toDGModule.cycles n, ∃ x ∈ M.toSemifree.toDGModule.cycles n,
          f.toLinearMap x - y ∈ N.toSemifree.toDGModule.boundaries n) ∧
        ∀ x ∈ M.toSemifree.toDGModule.cycles n,
          f.toLinearMap x ∈ N.toSemifree.toDGModule.boundaries n →
            x ∈ M.toSemifree.toDGModule.boundaries n) := fun n => by
    rw [HomologicalComplex.moduleCat_quasiIsoAt_iff _ (n + 1) n (n - 1)
      (ChainComplex.prev ℤ n) (ChainComplex.next ℤ n)]
    have hM : ∀ (P : ConnectionModule (lineDerivation k)) (z : P.piece (n + 1)),
        (show P.piece n from (((toWeylComplex k).obj P).d (n + 1) n).hom z).1 =
          P.toSemifree.toDGModule.d z.1 := fun P z => by
      change (show P.piece n from (ChainComplex.of.d P.weylPiece P.weylBoundary (n + 1) n).hom z).1 = _
      rw [ChainComplex.of_d]
      rfl
    have hM' : ∀ (P : ConnectionModule (lineDerivation k)) (z : P.piece n),
        (show P.piece (n - 1) from (((toWeylComplex k).obj P).d n (n - 1)).hom z).1 =
          P.toSemifree.toDGModule.d z.1 := fun P z => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (sub_add_cancel n 1).symm⟩
      have e : m + 1 - 1 = m := add_sub_cancel_right m 1
      revert e
      generalize m + 1 - 1 = l
      rintro rfl
      change (show P.piece l from
        (ChainComplex.of.d P.weylPiece P.weylBoundary (l + 1) l).hom z).1 = _
      rw [ChainComplex.of_d]
      rfl
    refine and_congr ⟨fun h y hy => ?_, fun h z hz => ?_⟩ ⟨fun h x hx hb => ?_, fun h x w hx hw => ?_⟩
    · obtain ⟨x, w, hx, hw⟩ := h (⟨y, hy.1⟩ : N.piece n)
        (Subtype.ext ((hM' N ⟨y, hy.1⟩).trans hy.2))
      refine ⟨(show M.piece n from x).1, ⟨(show M.piece n from x).2,
        (hM' M x).symm.trans (congrArg Subtype.val hx)⟩, -(show N.piece (n + 1) from w).1,
        neg_mem (show N.piece (n + 1) from w).2, ?_⟩
      have hy' : y = f.toLinearMap (show M.piece n from x).1 +
          N.toSemifree.toDGModule.d (show N.piece (n + 1) from w).1 :=
        (congrArg Subtype.val hw).trans (congrArg (f.toLinearMap (show M.piece n from x).1 + ·)
          (hM N w))
      rw [map_neg, hy']
      abel
    · obtain ⟨x, hx, w, hw, hwd⟩ := h (show N.piece n from z).1
        ⟨(show N.piece n from z).2, (hM' N z).symm.trans (congrArg Subtype.val hz)⟩
      refine ⟨(⟨x, hx.1⟩ : M.piece n), (⟨-w, neg_mem hw⟩ : N.piece (n + 1)),
        Subtype.ext ((hM' M ⟨x, hx.1⟩).trans hx.2), Subtype.ext ?_⟩
      refine Eq.trans ?_ (congrArg (f.toLinearMap x + ·) (hM N ⟨-w, neg_mem hw⟩)).symm
      rw [map_neg, hwd]
      abel
    · obtain ⟨w, hw, hwd⟩ := hb
      obtain ⟨v, hv⟩ := h (⟨x, hx.1⟩ : M.piece n) (⟨w, hw⟩ : N.piece (n + 1))
        (Subtype.ext ((hM' M ⟨x, hx.1⟩).trans hx.2))
        (Subtype.ext (hwd.symm.trans (hM N ⟨w, hw⟩).symm))
      exact ⟨(show M.piece (n + 1) from v).1, (show M.piece (n + 1) from v).2,
        ((congrArg Subtype.val hv).trans (hM M v)).symm⟩
    · obtain ⟨v, hv, hvd⟩ := h (show M.piece n from x).1
        ⟨(show M.piece n from x).2, (hM' M x).symm.trans (congrArg Subtype.val hx)⟩
        ⟨(show N.piece (n + 1) from w).1, (show N.piece (n + 1) from w).2,
          (hM N w).symm.trans (congrArg Subtype.val hw).symm⟩
      exact ⟨(⟨v, hv⟩ : M.piece (n + 1)), Subtype.ext (hvd.symm.trans (hM M ⟨v, hv⟩).symm)⟩
  rw [quasiIso_iff]
  constructor
  · rintro ⟨-, h⟩ n
    obtain ⟨h₁, h₂⟩ := h (0 : Fin 1) (0 : Fin 1) rfl n
    refine (hiff n).2 ⟨fun y hy => ?_, fun x hx hb => h₂ x hx ((hsingle 0 n x hx.1).symm ▸ hb)⟩
    obtain ⟨x, hx, hxy⟩ := h₁ y hy
    exact ⟨x, hx, hsingle 0 n x hx.1 ▸ hxy⟩
  · intro h
    refine ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u} 1))), fun a j haj n => ?_⟩
    obtain rfl : a = j := Option.some_injective _ haj
    obtain ⟨h₁, h₂⟩ := (hiff n).1 (h n)
    refine ⟨fun y hy => ?_, fun x hx hb => h₂ x hx (hsingle a n x hx.1 ▸ hb)⟩
    obtain ⟨x, hx, hxy⟩ := h₁ y hy
    exact ⟨x, hx, (hsingle a n x hx.1).symm ▸ hxy⟩

end DerivedGeometry.DeRhamLine
