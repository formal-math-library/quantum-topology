/-
The saddles of the cube of the triangle have no torsion.
-/
import Canon.Lemmas.BarNatan.GradedCob
import Canon.Lemmas.BarNatan.KhovanovDetect
import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.ReidemeisterThreeCube
import Canon.Lemmas.BarNatan.SlotAdditive

/-!
# Saddles without torsion

No nonzero integer multiple of the class of a cobordism in `BarNatan.Cob3l k` vanishes as soon
as, after the disk is closed up by a planar arc diagram, the cobordism has a matrix entry equal
to `1` under Khovanov's topological field theory
(`BarNatan.Cob3l.eq_zero_of_zsmul_homMk_eq_zero`).  This applies to the saddles along the
edges of the cube of models of the triangle before the third Reidemeister move that join two
smoothings without loops, in both directions (`BarNatan.triModelL_cob_torsionFree`): closed up
by one of the two arc diagrams `BarNatan.closeSix` and `BarNatan.closeSix'`, each of them merges
two circles or splits a circle in two.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The matrix of an integer multiple of a morphism of `Cob3l 0` is the multiple of the
matrix. -/
theorem Cob3l.khovanovCoeff_zsmul {O O' : Smoothing 0} (n : ℤ) (f : Cob3l.of O ⟶ Cob3l.of O')
    (S : Finset O.Loop) (S' : Finset O'.Loop) :
    Cob3l.khovanovCoeff (n • f) S S' = n * Cob3l.khovanovCoeff f S S' :=
  congrArg (fun h : khovanovFunctor.obj (Cob3l.of O) ⟶ khovanovFunctor.obj (Cob3l.of O') =>
    h.hom (Pi.single S 1) S') (khovanovFunctor.map_zsmul (f := f) (r := n))

/-- **A cobordism with a matrix entry `1` after closing up has no torsion**: if the disk can be
closed up by a planar arc diagram `D` so that the closed-up cobordism has the matrix entry `1`
between two states under Khovanov's topological field theory, then no nonzero integer multiple
of the class of the cobordism in `Cob3l k` is zero. -/
theorem Cob3l.eq_zero_of_zsmul_homMk_eq_zero (D : ArcDiagram (Fin 1) (fun _ => k) 0)
    (hD : D.IsDrawable) {O O' : Smoothing k} (C : Cobordism O O')
    (S : Finset (D.smoothing fun _ => O).Loop) (S' : Finset (D.smoothing fun _ => O').Loop)
    (h : (D.map fun _ => C).khovanovEntry S S' = 1) {n : ℤ} (hn : n • Cob3l.homMk C = 0) :
    n = 0 := by
  have h1 : (D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of O')
      (fun _ => n • Cob3l.homMk C) = n • (D.coblOp hD).map (X := fun _ => Cob3l.of O)
        (Y := fun _ => Cob3l.of O') (fun _ => Cob3l.homMk C) := by
    have h2 := (D.isSlotAdditive_coblOp hD).map_zsmul (X := fun _ => Cob3l.of O)
      (Y := fun _ => Cob3l.of O') (fun _ => n) (fun _ => Cob3l.homMk C)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h2
    exact h2
  have h3 : (D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of O')
      (fun _ => n • Cob3l.homMk C) = 0 :=
    (D.isSlotAdditive_coblOp hD).map_eq_zero _ 0 hn
  rw [D.coblOp_map hD (fun _ => C)] at h1
  have h4 : Cob3l.khovanovCoeff (n • Cob3l.homMk (D.map fun _ => C)) S S' =
      Cob3l.khovanovCoeff 0 S S' :=
    congrArg (fun f => Cob3l.khovanovCoeff f S S') (h1.symm.trans h3)
  rw [Cob3l.khovanovCoeff_zsmul, Cob3l.khovanovCoeff_homMk, Cob3l.khovanovCoeff_zero, h,
    mul_one] at h4
  exact h4

/-- The models of the smoothings of the triangle before the move have no loops, but for the
model `010`. -/
theorem isEmpty_loop_triModelL (u : Fin 3 → Bool) (hu : u ≠ ![false, true, false]) :
    IsEmpty (triModelL u).Loop := by
  revert u
  refine forall_cube_three.2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hu
  all_goals first
    | exact absurd rfl hu
    | exact inferInstanceAs (IsEmpty (Fin 0))

/-- The planar arc diagram that closes up a disk with six marked points by three arcs, each
joining an even marked point of the one hole to the next marked point; it has no marked point
on the outer circle. -/
def closeSix : ArcDiagram (Fin 1) (fun _ => 6) 0 where
  pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![1, 0, 3, 2, 5, 4] y.2⟩)
  loops := 0

/-- The arc diagram `closeSix` is planar. -/
theorem closeSix_isDrawable : closeSix.IsDrawable := by decide

/-- The planar arc diagram that closes up a disk with six marked points by three arcs, each
joining an odd marked point of the one hole to the next marked point, the last one to the
first; it has no marked point on the outer circle. -/
def closeSix' : ArcDiagram (Fin 1) (fun _ => 6) 0 where
  pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![5, 2, 1, 4, 3, 0] y.2⟩)
  loops := 0

/-- The arc diagram `closeSix'` is planar. -/
theorem closeSix'_isDrawable : closeSix'.IsDrawable := by decide

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `000` to the model `001` of
the triangle before the move splits a circle in two: its matrix entry between the states in
which all circles carry `v₋` is `1`. -/
theorem khovanovEntry_triCobL_000_001 :
    (closeSix.map (O := fun _ => triModelL ![false, false, false])
      (O' := fun _ => triModelL ![false, false, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 0, 0, 1, 1, 0] 0 0) (by decide)
        (by decide))).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `000` to the model `100` of
the triangle before the move splits a circle in two: its matrix entry between the states in
which all circles carry `v₋` is `1`. -/
theorem khovanovEntry_triCobL_000_100 :
    (closeSix.map (O := fun _ => triModelL ![false, false, false])
      (O' := fun _ => triModelL ![true, false, false])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide)
        (by decide))).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `001` to the model `000` of
the triangle before the move merges two circles: its matrix entry between the states in which
all circles carry `v₊` is `1`. -/
theorem khovanovEntry_triCobL_001_000 :
    (closeSix.map (O := fun _ => triModelL ![false, false, true])
      (O' := fun _ => triModelL ![false, false, false])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 0, 0, 1, 1, 0] 0 0) (by decide)
        (by decide))).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `001` to the model `011` of
the triangle before the move merges two circles: its matrix entry between the states in which
all circles carry `v₊` is `1`. -/
theorem khovanovEntry_triCobL_001_011 :
    (closeSix.map (O := fun _ => triModelL ![false, false, true])
      (O' := fun _ => triModelL ![false, true, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 0, 0, 1, 1, 0] 0 0) (by decide)
        (by decide))).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix'`, the saddle from the model `001` to the model `101` of
the triangle before the move merges two circles: its matrix entry between the states in which
all circles carry `v₊` is `1`. -/
theorem khovanovEntry_triCobL_001_101 :
    (closeSix'.map (O := fun _ => triModelL ![false, false, true])
      (O' := fun _ => triModelL ![true, false, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 1, 1] 0 0) (by decide)
        (by decide))).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `011` to the model `001` of
the triangle before the move splits a circle in two: its matrix entry between the states in
which all circles carry `v₋` is `1`. -/
theorem khovanovEntry_triCobL_011_001 :
    (closeSix.map (O := fun _ => triModelL ![false, true, true])
      (O' := fun _ => triModelL ![false, false, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 0, 0, 1, 1, 0] 0 0) (by decide)
        (by decide))).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `011` to the model `111` of
the triangle before the move splits a circle in two: its matrix entry between the states in
which all circles carry `v₋` is `1`. -/
theorem khovanovEntry_triCobL_011_111 :
    (closeSix.map (O := fun _ => triModelL ![false, true, true])
      (O' := fun _ => triModelL ![true, true, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide)
        (by decide))).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `100` to the model `000` of
the triangle before the move merges two circles: its matrix entry between the states in which
all circles carry `v₊` is `1`. -/
theorem khovanovEntry_triCobL_100_000 :
    (closeSix.map (O := fun _ => triModelL ![true, false, false])
      (O' := fun _ => triModelL ![false, false, false])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide)
        (by decide))).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix'`, the saddle from the model `100` to the model `101` of
the triangle before the move merges two circles: its matrix entry between the states in which
all circles carry `v₊` is `1`. -/
theorem khovanovEntry_triCobL_100_101 :
    (closeSix'.map (O := fun _ => triModelL ![true, false, false])
      (O' := fun _ => triModelL ![true, false, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide)
        (by decide))).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `100` to the model `110` of
the triangle before the move merges two circles: its matrix entry between the states in which
all circles carry `v₊` is `1`. -/
theorem khovanovEntry_triCobL_100_110 :
    (closeSix.map (O := fun _ => triModelL ![true, false, false])
      (O' := fun _ => triModelL ![true, true, false])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide)
        (by decide))).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix'`, the saddle from the model `101` to the model `001` of
the triangle before the move splits a circle in two: its matrix entry between the states in
which all circles carry `v₋` is `1`. -/
theorem khovanovEntry_triCobL_101_001 :
    (closeSix'.map (O := fun _ => triModelL ![true, false, true])
      (O' := fun _ => triModelL ![false, false, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 1, 1] 0 0) (by decide)
        (by decide))).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix'`, the saddle from the model `101` to the model `100` of
the triangle before the move splits a circle in two: its matrix entry between the states in
which all circles carry `v₋` is `1`. -/
theorem khovanovEntry_triCobL_101_100 :
    (closeSix'.map (O := fun _ => triModelL ![true, false, true])
      (O' := fun _ => triModelL ![true, false, false])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 0, 0, 0, 1, 1] 0 0) (by decide)
        (by decide))).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix'`, the saddle from the model `101` to the model `111` of
the triangle before the move splits a circle in two: its matrix entry between the states in
which all circles carry `v₋` is `1`. -/
theorem khovanovEntry_triCobL_101_111 :
    (closeSix'.map (O := fun _ => triModelL ![true, false, true])
      (O' := fun _ => triModelL ![true, true, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide)
        (by decide))).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `110` to the model `100` of
the triangle before the move splits a circle in two: its matrix entry between the states in
which all circles carry `v₋` is `1`. -/
theorem khovanovEntry_triCobL_110_100 :
    (closeSix.map (O := fun _ => triModelL ![true, true, false])
      (O' := fun _ => triModelL ![true, false, false])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 1, 1, 0, 0, 0] 0 0) (by decide)
        (by decide))).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `110` to the model `111` of
the triangle before the move splits a circle in two: its matrix entry between the states in
which all circles carry `v₋` is `1`. -/
theorem khovanovEntry_triCobL_110_111 :
    (closeSix.map (O := fun _ => triModelL ![true, true, false])
      (O' := fun _ => triModelL ![true, true, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide)
        (by decide))).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `111` to the model `011` of
the triangle before the move merges two circles: its matrix entry between the states in which
all circles carry `v₊` is `1`. -/
theorem khovanovEntry_triCobL_111_011 :
    (closeSix.map (O := fun _ => triModelL ![true, true, true])
      (O' := fun _ => triModelL ![false, true, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide)
        (by decide))).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix'`, the saddle from the model `111` to the model `101` of
the triangle before the move merges two circles: its matrix entry between the states in which
all circles carry `v₊` is `1`. -/
theorem khovanovEntry_triCobL_111_101 :
    (closeSix'.map (O := fun _ => triModelL ![true, true, true])
      (O' := fun _ => triModelL ![true, false, true])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 0, 1, 1, 0, 0] 0 0) (by decide)
        (by decide))).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- Closed up by the arc diagram `closeSix`, the saddle from the model `111` to the model `110` of
the triangle before the move merges two circles: its matrix entry between the states in which
all circles carry `v₊` is `1`. -/
theorem khovanovEntry_triCobL_111_110 :
    (closeSix.map (O := fun _ => triModelL ![true, true, true])
      (O' := fun _ => triModelL ![true, true, false])
      (fun _ => Cobordism.ofLabel (portLabel ![0, 1, 1, 1, 1, 0] 0 0) (by decide)
        (by decide))).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- **The saddles of the cube of the triangle have no torsion**: no nonzero integer multiple
of the class of the cobordism between two neighbouring models of the triangle before the move,
other than the model `010`, is zero, in either direction of the edge. -/
theorem triModelL_cob_torsionFree (u u' : Fin 3 → Bool) (hu : u ≠ ![false, true, false])
    (hu' : u' ≠ ![false, true, false]) (h : IsCubeEdge u u' ∨ IsCubeEdge u' u) {n : ℤ}
    (hn : n • Cob3l.homMk (triModelL_isTriModel.cob u u') = 0) : n = 0 := by
  revert u u'
  refine forall_cube_three.2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine forall_cube_three.2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hu hu' h hn
  all_goals first
    | exact absurd rfl hu
    | exact absurd rfl hu'
    | exact absurd h (by decide)
    | (rw [triCobL_000_001] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_000_001 hn)
    | (rw [triCobL_000_100] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_000_100 hn)
    | (rw [triCobL_001_000] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_001_000 hn)
    | (rw [triCobL_001_011] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_001_011 hn)
    | (rw [triCobL_001_101] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix' closeSix'_isDrawable _ _ _
         khovanovEntry_triCobL_001_101 hn)
    | (rw [triCobL_011_001] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_011_001 hn)
    | (rw [triCobL_011_111] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_011_111 hn)
    | (rw [triCobL_100_000] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_100_000 hn)
    | (rw [triCobL_100_101] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix' closeSix'_isDrawable _ _ _
         khovanovEntry_triCobL_100_101 hn)
    | (rw [triCobL_100_110] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_100_110 hn)
    | (rw [triCobL_101_001] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix' closeSix'_isDrawable _ _ _
         khovanovEntry_triCobL_101_001 hn)
    | (rw [triCobL_101_100] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix' closeSix'_isDrawable _ _ _
         khovanovEntry_triCobL_101_100 hn)
    | (rw [triCobL_101_111] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix' closeSix'_isDrawable _ _ _
         khovanovEntry_triCobL_101_111 hn)
    | (rw [triCobL_110_100] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_110_100 hn)
    | (rw [triCobL_110_111] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_110_111 hn)
    | (rw [triCobL_111_011] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_111_011 hn)
    | (rw [triCobL_111_101] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix' closeSix'_isDrawable _ _ _
         khovanovEntry_triCobL_111_101 hn)
    | (rw [triCobL_111_110] at hn
       exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSix closeSix_isDrawable _ _ _
         khovanovEntry_triCobL_111_110 hn)

/-- A morphism between smoothings with degree shifts has no torsion as soon as its underlying
morphism has none. -/
theorem GCob3l.eq_zero_of_zsmul_eq_zero_of_val {X Y : GCob3l k} (f : X ⟶ Y)
    (h : ∀ n : ℤ, n • GCob3l.Hom.val f = 0 → n = 0) {n : ℤ} (hn : n • f = 0) : n = 0 := by
  refine h n ?_
  have h1 : (GCob3l.forget k).map (n • f) = n • (GCob3l.forget k).map f :=
    (GCob3l.forget k).map_zsmul
  have h2 : (GCob3l.forget k).map (n • f) = 0 := by
    rw [hn]
    exact (GCob3l.forget k).map_zero _ _
  exact h1.symm.trans h2

end BarNatan
