/-
The tuple of a flat connection on a level of a collar.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarLayers
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatExtension
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.UnitaryMatrix

/-!
# Tuples of the levels of a collar

The holonomies of a transport of the surface on its generators, as matrices, are its tuple.  On
the level zero the tuple is the restriction along the words of either side of the holonomies of
that side on its free generators.

## Main definitions

* `FarTopology.InstantonClosed.Casson.CollarLayers.levelTuple`: the tuple of a transport.
* `FarTopology.InstantonClosed.Casson.CollarLayers.leftTuple`,
  `FarTopology.InstantonClosed.Casson.CollarLayers.rightTuple`: the tuples of the sides.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.levelTuple_eq_restriction_left`,
  `FarTopology.InstantonClosed.Casson.CollarLayers.levelTuple_eq_restriction_right`.
-/

noncomputable section

open Set Filter InstantonFloer.Closed Canon.CassonHeegaard
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} (C : CollarLayers o g)

/-- The values of a transport of the surface on its generators, in `SU(2)`. -/
def levelTuple (τ : PathTransport C.surface (unitary ℍ[ℝ])) : SUTwoTuple (Fin g × Fin 2) :=
  fun j => unitaryMatrix (τ.holonomyHom C.base (C.generators j))

/-- The values of a transport of the first side on its free generators. -/
def leftTuple (τ : PathTransport C.U (unitary ℍ[ℝ])) : SUTwoTuple (Fin g) :=
  fun i => unitaryMatrix (τ.holonomyHom _ (C.freeLeft (FreeGroup.of i)))

/-- The values of a transport of the second side on its free generators. -/
def rightTuple (τ : PathTransport C.V (unitary ℍ[ℝ])) : SUTwoTuple (Fin g) :=
  fun i => unitaryMatrix (τ.holonomyHom _ (C.freeRight (FreeGroup.of i)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The holonomy of a pull-back of a transport. -/
theorem holonomyHom_comap {Y : Type} [TopologicalSpace Y] {G : Type} [Group G]
    {X : Type} [TopologicalSpace X] (τ : PathTransport X G) (f : C(Y, X)) (y : Y)
    (z : FundamentalGroup Y y) :
    (τ.comap f).holonomyHom y z = τ.holonomyHom (f y) (FundamentalGroup.map f y z) := by
  induction z using Quotient.inductionOn with
  | _ p => rfl

/-- The values on the generators of the pull-back of a transport to the surface. -/
theorem levelTuple_comap {X : Type} [TopologicalSpace X] {x : X}
    (free : FreeGroup (Fin g) ≃* FundamentalGroup X x) (w : Fin g × Fin 2 → FreeGroup (Fin g))
    (τ : PathTransport X (unitary ℍ[ℝ])) (f : C(C.surface, X)) (hx : f C.base = x)
    (hw : ∀ j, free (w j) = hx ▸ FundamentalGroup.map f C.base (C.generators j)) :
    C.levelTuple (τ.comap f) =
      restriction w fun i => unitaryMatrix (τ.holonomyHom x (free (FreeGroup.of i))) := by
  subst hx
  funext j
  have h : FreeGroup.lift (fun i => unitaryMatrix (τ.holonomyHom _ (free (FreeGroup.of i)))) =
      unitaryMatrix.comp ((τ.holonomyHom (f C.base)).comp free.toMonoidHom) :=
    FreeGroup.ext_hom _ _ fun i => by simp
  show _ = FreeGroup.lift _ (w j)
  rw [h]
  simp [levelTuple, holonomyHom_comap, hw]

variable {o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'} {A : Form M}
  (hA : IsConnection A)
  (hflat : ∀ p : C.surface, ∀ᶠ y in 𝓝 (C.collar (p, 0)), ∀ a, starCurvature e A a y = 0)
  {τ : PathTransport C.surface (unitary ℍ[ℝ])}
  (hτ : IsFlatTransport e A (fun p => C.collar (p, 0)) τ)

include hA hflat hτ in
/-- The tuple of the level zero comes from the first side. -/
theorem levelTuple_eq_restriction_left {τU : PathTransport C.U (unitary ℍ[ℝ])}
    (hU : IsFlatTransport e A Subtype.val τU) :
    C.levelTuple τ = restriction C.leftWord (C.leftTuple τU) := by
  set f : C(C.surface, ↥C.U) :=
    (⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ :
      C(↥(C.U ∩ C.V), ↥C.U)).comp C.inclusion
  have hf : IsFlatTransport e A (fun p => C.collar (p, 0)) (τU.comap f) := by
    convert hU.comap f using 1
    exact funext fun p => (C.coe_inclusion p).symm
  rw [hτ.unique hA (C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)) hflat hf]
  exact C.levelTuple_comap C.freeLeft C.leftWord τU f rfl fun j => C.freeLeft.apply_symm_apply _

include hA hflat hτ in
/-- The tuple of the level zero comes from the second side. -/
theorem levelTuple_eq_restriction_right {τV : PathTransport C.V (unitary ℍ[ℝ])}
    (hV : IsFlatTransport e A Subtype.val τV) :
    C.levelTuple τ = restriction C.rightWord (C.rightTuple τV) := by
  set f : C(C.surface, ↥C.V) :=
    (⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩ :
      C(↥(C.U ∩ C.V), ↥C.V)).comp C.inclusion
  have hf : IsFlatTransport e A (fun p => C.collar (p, 0)) (τV.comap f) := by
    convert hV.comap f using 1
    exact funext fun p => (C.coe_inclusion p).symm
  rw [hτ.unique hA (C.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)) hflat hf]
  exact C.levelTuple_comap C.freeRight C.rightWord τV f rfl
    fun j => C.freeRight.apply_symm_apply _

end FarTopology.InstantonClosed.Casson.CollarLayers

end
