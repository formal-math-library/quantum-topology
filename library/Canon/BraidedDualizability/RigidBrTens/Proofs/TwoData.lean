/-
The cells of the adjunctions of 2-morphisms between cp-rigid categories.
-/
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.BimoduleData
import Canon.BraidedDualizability.RigidBrTens.Proofs.RightAdjoint

/-!
# Adjoints of the 2-morphisms of `RigidBrTens`: the cells

An adjunction of centred bimodule categories with enough compact projectives over cp-rigid
central algebras consists of cells of `RigidBrTens`: the composites lie in it because it is
closed under composition and the unit and counit because it is full on 3-morphisms.

* `BraidedDualizability.RigidCells.exists_data_two`: if left adjoints with enough compact
  projectives exist, every 2-morphism of `RigidBrTens` has both adjoints by cells of it.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.16.
-/

universe u

namespace BraidedDualizability.RigidCells

open CategoryTheory MonoidalCategory PrTensor BimoduleAdjoints

open Canon.Bridge.PrTensorCells

variable {k : Type u} [Field k]

/-- An adjunction of translated centred bimodules gives the cells of one in this library. -/
theorem nonempty_data {A B : BrTensCat k} {C D : CentralAlg A B} {M : CenteredBimod C D}
    {N : CenteredBimod D C} (h : Canon.CenteredBimoduleAdjunction (centered M) (centered N)) :
    Nonempty (Data M N) := by
  obtain ⟨P, Q, Bp, hBp, hBpl, hBpr, Bq, hBq, hBql, hBqr, η, ε, hl, hr⟩ := h
  obtain ⟨MN, rfl⟩ := exists_centered_eq P
  obtain ⟨NM, rfl⟩ := exists_centered_eq Q
  obtain ⟨c, rfl⟩ := exists_composite_eq Bp hBp hBpl hBpr
  obtain ⟨c', rfl⟩ := exists_composite_eq Bq hBq hBql hBqr
  exact ⟨{ MN := MN, compMN := c, NM := NM, compNM := c', unit := centeredHomBack η,
           counit := centeredHomBack ε, left_triangle := hl, right_triangle := hr }⟩

variable {S : SubBrTens k} (hS : S.IsRigidBrTens)

include hS

/-- A centred bimodule functor between 2-morphisms of `RigidBrTens` is a 3-morphism of it. -/
theorem three_of_two {X Y : BrTensCat k} {C D : CentralAlg X Y} {M N : CenteredBimod C D}
    (f : M ⟶ N) (hM : S.two M) (hN : S.two N) : S.three f :=
  have hC := S.one_source hM
  hS.2.2.2 (X := ⟨X, S.obj_source hC⟩) (Y := ⟨Y, S.obj_target hC⟩) (C := ⟨C, hC⟩)
    (D := ⟨D, S.one_target hM⟩) (M := ⟨M, hM⟩) (N := ⟨N, hN⟩) f

/-- The cells of an adjunction between 2-morphisms of `RigidBrTens` belong to it. -/
theorem data_isIn {X Y : S.Obj} {F G : S.One X Y} {M : S.Two F G} {N : S.Two G F}
    (d : Data M.1 N.1) : d.IsIn S := by
  have hMN : S.two d.MN := S.two_composite d.compMN M.2 N.2
  have hNM : S.two d.NM := S.two_composite d.compNM N.2 M.2
  exact ⟨hMN, hNM,
    three_of_two hS d.unit (S.two_regular F.2) hMN,
    three_of_two hS d.counit hNM (S.two_regular G.2)⟩

/-- If every centred bimodule with enough compact projectives over a cp-rigid algebra has a left
adjoint with enough compact projectives, every 2-morphism of `RigidBrTens` has both adjoints by
cells of it. -/
theorem exists_data_two
    (hleft : ∀ {A' B' : Canon.BraidedTensorCat.{u, u, u + 1} k}
      {C' D' : Canon.CentralAlgebra A' B'} (M' : Canon.CenteredBimodule C' D'),
      IsCpRigid k C'.carrier → HasEnoughCompactProjectives k M'.carrier →
        ∃ N : Canon.CenteredBimodule D' C', HasEnoughCompactProjectives k N.carrier ∧
          Nonempty (Canon.CenteredBimoduleAdjunction N M'))
    {X Y : S.Obj} {F G : S.One X Y} (M : S.Two F G) :
    (∃ (N : S.Two G F) (d : Data N.1 M.1), d.IsIn S) ∧
      ∃ (N : S.Two G F) (d : Data M.1 N.1), d.IsIn S := by
  have hM : HasEnoughCompactProjectives k (centered M.1).carrier := (hS.2.2.1 M.1).1 M.2
  obtain ⟨L, hL, ⟨hLa⟩⟩ := hleft (centered M.1) (isCpRigid_of_one hS F) hM
  obtain ⟨R, hR, ⟨hRa⟩⟩ :=
    exists_right_adjoint_of_left hleft (centered M.1) (isCpRigid_of_one hS G) hM
  obtain ⟨L, rfl⟩ := exists_centered_eq L
  obtain ⟨R, rfl⟩ := exists_centered_eq R
  let L' : S.Two G F := ⟨L, (hS.2.2.1 (C := G) (D := F) L).2 hL⟩
  let R' : S.Two G F := ⟨R, (hS.2.2.1 (C := G) (D := F) R).2 hR⟩
  obtain ⟨l⟩ := nonempty_data (M := L'.1) (N := M.1) hLa
  obtain ⟨r⟩ := nonempty_data (M := M.1) (N := R'.1) hRa
  exact ⟨⟨L', l, data_isIn hS (M := L') (N := M) l⟩, ⟨R', r, data_isIn hS (M := M) (N := R') r⟩⟩

end BraidedDualizability.RigidCells
