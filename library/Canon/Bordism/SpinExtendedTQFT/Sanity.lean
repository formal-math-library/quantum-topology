/-
Tests for spin topological quantum field theories.
-/
import Canon.Bordism.SpinExtendedTQFT
import Canon.Bordism.ExtendedTQFT.Sanity
import Canon.Bordism.SpinBordism.Sanity
import Canon.Lemmas.Bordism.BentCylinderTrace
import Canon.Lemmas.Bordism.ColouringExtended
import Canon.Lemmas.Bordism.ExtendedDuality
import Canon.Lemmas.FurtherTheory.OddTheory.CanonicalMaps
import Canon.Lemmas.Manifold.TorusRealHomology
import Canon.Lemmas.SpinTQFT.Rigid.CanonicalMaps
import Canon.Lemmas.SpinTQFT.Rigid.BentFrames
import Canon.Models.FurtherTheory.SpinFlip

/-!
# Tests for spin topological quantum field theories

* Examples (a theory with numbers that depend on spin structures is the theorem
  `WRT.exists_spin_tqft`): every theory on extended surfaces, forgetting spin structures and with
  all vectors even, is a spin theory; so the theory of `n` colours, with `n` dimensions for a
  connected surface and the number `n` for a closed connected manifold, and the theory of the empty
  manifold, whose numbers see the weight.
* A theory with odd vectors: the exterior algebra of two copies of the cohomology of a surface.  Its
  even and odd parts have one dimension for a connected surface, and its numbers vanish for closed
  manifolds with points.
* Every theory: the empty surface has an even line, dimensions multiply under disjoint union, a
  surface and the reversed one have one dimension, every product cylinder gives the identity, a
  closed bordism multiplies vectors of the empty surface by its number, the empty cylinder has
  number one, and numbers multiply under gluing along the empty surface.
* The grading of every theory: the sign rule determines it; the even and the odd dimension of a
  disjoint union are those of a graded tensor product; a surface and the reversed one have the same
  even and odd dimension; `S × S¹` has, with one spin structure, the even dimension minus the odd
  one as its number.
* The spin flip acts by an even involution that commutes with all maps.  It acts as the parity
  exactly if `S × S¹`, with another spin structure, has the whole dimension as its number.
* The projective functor: a change of weight multiplies a map by a nonzero scalar, a power of
  one number, so gluing of spin bordisms goes to composition up to a nonzero scalar; product
  cylinders between two Lagrangian subspaces of one spin surface give isomorphisms, which carry the
  maps for the one to those for the other up to nonzero scalars.
* The spin structure of the reversed surface in the duality is determined up to isomorphism.
* The sign rule of Koszul: a theory whose symmetries are the plain flips has no odd vectors.
* What is not a theory: planes, or zero spaces, on all surfaces; the number zero for every
  closed bordism; a vector that is odd while the flips are plain; equal dimensions two for a
  surface and its sum with itself.
-/

noncomputable section

namespace BordismB.SpinExtendedTQFTSanity

open scoped Manifold ContDiff TensorProduct
open Module Manifold AlgebraicTopology

/-! ### Examples -/

/-- The odd part of the identity is zero. -/
theorem eq_zero_of_mem_involutionGrading_id {V : Type*} [AddCommGroup V] [Module ℂ V] {a : ZMod 2}
    {x : V} (hx : x ∈ Module.End.involutionGrading (LinearMap.id : V →ₗ[ℂ] V) a) :
    a = 0 ∨ x = 0 := by
  rcases (by clear hx; revert a; decide : a = 0 ∨ a = 1) with rfl | rfl
  · exact Or.inl rfl
  · right
    have h : x = -x := by simpa [Module.End.involutionGrading, ZMod.val_one] using hx
    have h2 : (2 : ℂ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

variable {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-- The bent product cylinder over a spin surface is a spin bordism, from the sum of the opposite
spin surface and the surface to the empty surface. -/
theorem exists_evaluation_spin (S : ExtendedSpinSurface) :
    ∃ (σbar : RigidSpinStructure S.toExtendedSurface.reverse.surface.orientation)
      (σ : RigidSpinStructure
        (S.toExtendedSurface.reverse.sum S.toExtendedSurface).surface.orientation)
      (_ : SpinSurface.IsSum ⟨S.toExtendedSurface.reverse, σbar⟩ S σ)
      (q : RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation),
      IsProductSpin S.spin q ∧
        (ExtendedBordismB.evaluation S.toExtendedSurface).toBordismB.IsSpinRestriction
          (ExtendedBordismB.evaluation S.toExtendedSurface).toBordismB.inCollar 1 q σ ∧
        (ExtendedBordismB.evaluation S.toExtendedSurface).toBordismB.IsSpinRestriction
          (ExtendedBordismB.evaluation S.toExtendedSurface).toBordismB.outCollar (-1) q
          ExtendedSpinSurface.empty.spin := by
  have : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  obtain ⟨q, hq⟩ := exists_isBentProduct S.spin
  obtain ⟨σ, h⟩ := SpinSurface.IsSum.exists_isSum
    ⟨S.toExtendedSurface.reverse, reverseSpin S.spin⟩ S
  refine ⟨_, σ, h, q, hq.1, ?_, fun p _ _ => isEmptyElim p.1.1⟩
  exact IsSpinRestriction.elimCollar
    ((ExtendedBordismB.evaluation
      S.toExtendedSurface).toBordismB.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
    (congrArg RigidSpinStructure.transport h.comap_inl_inr.1)
    (congrArg RigidSpinStructure.transport h.comap_inl_inr.2)
    hq.isSpinRestriction_outCollar hq.1.isSpinRestriction_inCollar

/-- **A theory that does not see spin structures is a spin theory**, with all vectors even. -/
def ofExtended (Y : ExtendedTQFTB V) : SpinExtendedTQFT where
  space S := V S.toExtendedSurface
  parity _ := LinearMap.id
  map W := Y.map W.toExtendedBordismB
  tensor S S' _ _ := Y.tensor S.toExtendedSurface S'.toExtendedSurface
  unit := Y.unit
  parity_parity _ _ := rfl
  parity_empty _ := rfl
  map_parity _ _ := rfl
  tensor_parity _ _ _ _ _ _ := rfl
  map_congr W W' ψ h hin hout hw _ := Y.map_congr _ _ ψ h hin hout hw
  map_gluing _ _ _ _ _ h := Y.map_gluing _ _ _ _ _ h.1
  map_cylinder S := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isCylinder S
    refine ⟨W, hW, ?_⟩
    obtain ⟨q, h₀, h₁, -, rfl⟩ := ExtendedSpinBordism.isCylinder_iff.1 hW
    exact Y.map_cylinder S.toExtendedSurface
  map_sum W W' _ _ _ _ _ _ _ _ _ x y := Y.map_sum _ _ x y
  map_associator S S' S'' σ h σ' h' ρ k ρ' k' := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback
      (S := ⟨_, ρ⟩) (T := ⟨_, ρ'⟩) _
      (ClosedOrientedManifold.preserves_sumAssoc S.toExtendedSurface.surface
        S'.toExtendedSurface.surface S''.toExtendedSurface.surface)
      (h.isPullback_sumAssoc h' k k')
    refine ⟨W, hW, fun x y z => ?_⟩
    obtain ⟨q, h₀, h₁, -, rfl⟩ := hW
    exact Y.map_associator _ _ _ x y z
  map_leftUnitor S σ h := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback (S := ⟨_, σ⟩) (T := S) _
      (ClosedOrientedManifold.preserves_emptySum S.toExtendedSurface.surface)
      h.isPullback_emptySum
    refine ⟨W, hW, fun v x => ?_⟩
    obtain ⟨q, h₀, h₁, -, rfl⟩ := hW
    exact Y.map_leftUnitor _ v x
  map_rightUnitor S σ h := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback (S := ⟨_, σ⟩) (T := S) _
      (ClosedOrientedManifold.preserves_sumEmpty S.toExtendedSurface.surface)
      h.isPullback_sumEmpty
    refine ⟨W, hW, fun x v => ?_⟩
    obtain ⟨q, h₀, h₁, -, rfl⟩ := hW
    exact Y.map_rightUnitor _ x v
  map_braiding S S' σ h σ' h' := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback
      (S := ⟨_, σ⟩) (T := ⟨_, σ'⟩) _
      (ClosedOrientedManifold.preserves_sumComm S.toExtendedSurface.surface
        S'.toExtendedSurface.surface)
      (h.isPullback_sumComm h')
    refine ⟨W, hW, fun a b x y hx hy => ?_⟩
    obtain ⟨q, h₀, h₁, -, rfl⟩ := hW
    refine (Y.map_braiding _ _ x y).trans ?_
    rcases eq_zero_of_mem_involutionGrading_id hx with rfl | rfl
    · simp
    · rcases eq_zero_of_mem_involutionGrading_id hy with rfl | rfl <;> simp
  finiteDimensional S := (Y.finiteDimensional_and_bijective_pairing S.toExtendedSurface).1
  isPerfPair_pairing S := by
    obtain ⟨σbar, σ, h, q, hq, h₀, h₁⟩ := exists_evaluation_spin S
    have := (Y.finiteDimensional_and_bijective_pairing S.toExtendedSurface).1
    exact ⟨σbar, σ, h, q, h₀, h₁, hq, LinearMap.IsPerfPair.of_bijective _
      (Y.finiteDimensional_and_bijective_pairing S.toExtendedSurface).2⟩

/-- The number of a forgetful theory is that of the theory it comes from. -/
theorem closedValue_ofExtended (Y : ExtendedTQFTB V)
    (X : SpinBordism SpinSurface.empty SpinSurface.empty) (n : ℤ) :
    (ofExtended Y).closedValue X n = Y.unit (Y.map
      (⟨X.toBordismB, n⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
        (Y.unit.symm 1)) :=
  rfl

/-- The theory of `n` colours. -/
def colours (n : ℕ) : SpinExtendedTQFT :=
  ofExtended (Colouring.extended (Fin n))

/-- There are spin theories. -/
theorem nonempty_spinExtendedTQFT : Nonempty SpinExtendedTQFT :=
  ⟨colours 1⟩

/-- There are symmetric monoidal functors. -/
theorem nonempty_spinFunctor : Nonempty SpinFunctor :=
  ⟨(colours 1).toSpinFunctor⟩

/-- The theory of `n` colours has `n` dimensions for every connected spin surface. -/
theorem finrank_colours (n : ℕ) (S : ExtendedSpinSurface) [ConnectedSpace
    S.toExtendedSurface.surface.carrier] : finrank ℂ ((colours n).space S) = n :=
  (Colouring.finrank_of_connectedSpace (Fin n) S.toExtendedSurface.surface).trans (Nat.card_fin n)

/-- There are connected spin surfaces. -/
theorem exists_connected_spinSurface :
    ∃ S : ExtendedSpinSurface, ConnectedSpace S.toExtendedSurface.surface.carrier := by
  obtain ⟨σ⟩ := FlatTorus.nonempty_rigidSpinStructure
  refine ⟨⟨extendedTorus (FlatTorus.windingClassOne ℝ)
    (FlatTorus.windingClassOne_ne_zero ℝ), σ⟩, ?_⟩
  have := FlatTorus.isPathConnected_torus 2
  exact inferInstanceAs (ConnectedSpace (FlatTorus 2))

/-- Spaces need not be lines. -/
theorem exists_finrank_eq_two :
    ∃ (Z : SpinExtendedTQFT) (S : ExtendedSpinSurface), finrank ℂ (Z.space S) = 2 := by
  obtain ⟨S, hS⟩ := exists_connected_spinSurface
  exact ⟨colours 2, S, finrank_colours 2 S⟩

/-- The number of a closed connected spin manifold in the theory of `n` colours is `n`. -/
theorem closedValue_colours (n : ℕ) (X : SpinBordism SpinSurface.empty SpinSurface.empty) (k : ℤ)
    [ConnectedSpace X.toBordismB.carrier] : (colours n).closedValue X k = n :=
  (Colouring.extended_map_closed (Fin n)
    (⟨X.toBordismB, k⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)).trans
    (congrArg _ (Nat.card_fin n))

/-- The numbers need not be one: the 3-sphere with its spin structure has the number `2` for two
colours, with every weight. -/
theorem exists_closedValue_sphere_eq_two (p₀ : OrientedFrameBundle (sphereOrientation 3)) (k : ℤ) :
    have := connectedSpace_sphere 3
    ∃ (Z : SpinExtendedTQFT) (X : SpinBordism SpinSurface.empty SpinSurface.empty)
      (σ : SpinStructureB (sphereOrientation 3) p₀),
      X.IsSpinManifold σ ∧ Z.closedValue X k = 2 := by
  intro hS
  obtain ⟨σ, -, X, hX⟩ := SpinBordismSanity.exists_isSpinManifold_sphereThree p₀
  have : ConnectedSpace X.toBordismB.carrier := hX.1
  exact ⟨colours 2, X, σ, hX, by rw [closedValue_colours]; norm_num⟩

/-- The empty bordism of the empty spin surface. -/
def emptySpinBordism : SpinBordism SpinSurface.empty SpinSurface.empty :=
  haveI : IsEmpty SpinSurface.empty.surface.carrier := ExtendedSurface.isEmpty_surface_empty
  haveI : IsEmpty (emptyBordism SpinSurface.empty.surface SpinSurface.empty.surface).carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier)
  ⟨emptyBordism _ _, RigidSpinStructure.ofIsEmpty _, fun p _ _ => isEmptyElim p.1.1,
    fun p _ _ => isEmptyElim p.1.1⟩

/-- **The weight is seen**: in the theory of the empty manifold the empty bordism with the weight
`n` has the number `κ ^ n`. -/
theorem exists_closedValue_eq_zpow (κ : ℂˣ) : ∃ Z : SpinExtendedTQFT, ∀ n : ℤ,
    ∃ X : SpinBordism SpinSurface.empty SpinSurface.empty,
      IsEmpty X.toBordismB.carrier ∧ Z.closedValue X n = (κ : ℂ) ^ n := by
  refine ⟨ofExtended (ExtendedTQFTSanity.anomaly κ), fun n => ⟨emptySpinBordism,
    inferInstanceAs (IsEmpty (emptyBordism (ClosedOrientedManifold.empty 2)
      (ClosedOrientedManifold.empty 2)).carrier), ?_⟩⟩
  exact (ExtendedTQFTSanity.zOf_anomaly_emptyBordism κ n).trans
    (Units.val_zpow_eq_zpow_val κ n)

/-- **The numbers depend on more than the spin manifold**: one closed spin manifold may have two
numbers, for two weights. -/
theorem exists_sees_weight :
    ∃ (Z : SpinExtendedTQFT) (X : SpinBordism SpinSurface.empty SpinSurface.empty) (n n' : ℤ),
      Z.closedValue X n ≠ Z.closedValue X n' := by
  refine ⟨ofExtended (ExtendedTQFTSanity.anomaly (Units.mk0 2 two_ne_zero)), emptySpinBordism, 0,
    1, fun h => ?_⟩
  have h0 := ExtendedTQFTSanity.zOf_anomaly_emptyBordism (Units.mk0 2 two_ne_zero) 0
  have h1 := ExtendedTQFTSanity.zOf_anomaly_emptyBordism (Units.mk0 2 two_ne_zero) 1
  rw [show ((Units.mk0 (2 : ℂ) two_ne_zero ^ (0 : ℤ) : ℂˣ) : ℂ) = 1 by simp] at h0
  rw [show ((Units.mk0 (2 : ℂ) two_ne_zero ^ (1 : ℤ) : ℂˣ) : ℂ) = 2 by simp] at h1
  exact absurd ((h0.symm.trans h).trans h1) (by norm_num)

open FurtherTheory.OddTheory in
/-- **A theory with odd vectors**: the space of a surface is the exterior algebra of two copies of
its complex cohomology, graded by the parity of the degree. -/
def cohomology : SpinExtendedTQFT where
  space S := Space S.toExtendedSurface.surface
  parity _ := CliffordAlgebra.involute.toLinearMap
  map W := bordismMap W.toExtendedBordismB.toBordismB
  tensor S S' _ _ := sumIso S.toExtendedSurface.surface S'.toExtendedSurface.surface
  unit := emptyIso
  parity_parity _ x := CliffordAlgebra.involute_involute x
  parity_empty x := involute_empty x
  map_parity _ x := involute_corr _ _ x
  tensor_parity S S' _ _ x y := (involute_sumIso _ _ x y).symm
  map_congr W W' ψ _ hin hout _ _ := by
    obtain ⟨ε, hε, hin⟩ := hin
    obtain ⟨ε', hε', hout⟩ := hout
    exact bordismMap_congr ψ.toHomeomorph
      (fun x => hin (halfLineMk 0, x) (by simpa [halfLineMk] using hε))
      fun x => hout (halfLineMk 0, x) (by simpa [halfLineMk] using hε')
  map_gluing _ _ _ _ _ h := bordismMap_gluing h.1.1
  map_cylinder S := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isCylinder S
    refine ⟨W, hW, ?_⟩
    obtain ⟨q, h₀, h₁, -, rfl⟩ := ExtendedSpinBordism.isCylinder_iff.1 hW
    exact bordismMap_cylinder S.toExtendedSurface.surface
  map_sum W W' _ _ _ _ _ _ _ _ _ x y := bordismMap_sum _ _ x y
  map_associator S S' S'' σ h σ' h' ρ k ρ' k' := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback
      (S := ⟨_, ρ⟩) (T := ⟨_, ρ'⟩) _
      (ClosedOrientedManifold.preserves_sumAssoc S.toExtendedSurface.surface
        S'.toExtendedSurface.surface S''.toExtendedSurface.surface)
      (h.isPullback_sumAssoc h' k k')
    refine ⟨W, hW, fun x y z => ?_⟩
    obtain ⟨q, h₀, h₁, -, rfl⟩ := hW
    exact bordismMap_sumAssoc _ _ _ x y z
  map_leftUnitor S σ h := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback (S := ⟨_, σ⟩) (T := S) _
      (ClosedOrientedManifold.preserves_emptySum S.toExtendedSurface.surface)
      h.isPullback_emptySum
    refine ⟨W, hW, fun v x => ?_⟩
    obtain ⟨q, h₀, h₁, -, rfl⟩ := hW
    exact bordismMap_emptySum _ v x
  map_rightUnitor S σ h := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback (S := ⟨_, σ⟩) (T := S) _
      (ClosedOrientedManifold.preserves_sumEmpty S.toExtendedSurface.surface)
      h.isPullback_sumEmpty
    refine ⟨W, hW, fun x v => ?_⟩
    obtain ⟨q, h₀, h₁, -, rfl⟩ := hW
    exact bordismMap_sumEmpty _ x v
  map_braiding S S' σ h σ' h' := by
    obtain ⟨W, hW⟩ := ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback
      (S := ⟨_, σ⟩) (T := ⟨_, σ'⟩) _
      (ClosedOrientedManifold.preserves_sumComm S.toExtendedSurface.surface
        S'.toExtendedSurface.surface)
      (h.isPullback_sumComm h')
    refine ⟨W, hW, fun a b x y hx hy => ?_⟩
    obtain ⟨q, h₀, h₁, -, rfl⟩ := hW
    exact bordismMap_sumComm _ _ a b (Module.End.mem_eigenspace_iff.1 hx)
      (Module.End.mem_eigenspace_iff.1 hy)
  finiteDimensional S := inferInstanceAs (FiniteDimensional ℂ (Space S.toExtendedSurface.surface))
  isPerfPair_pairing S := by
    obtain ⟨σbar, σ, h, q, hq, h₀, h₁⟩ := exists_evaluation_spin S
    exact ⟨σbar, σ, h, q, h₀, h₁, hq, isPerfPair_bendOut S.toExtendedSurface.surface⟩

/-- In the theory of cohomology every surface with points has odd vectors. -/
theorem exists_odd_cohomology (S : ExtendedSpinSurface)
    [Nonempty S.toExtendedSurface.surface.carrier] :
    ∃ x : cohomology.space S, x ≠ 0 ∧ cohomology.parity S x = -x :=
  FurtherTheory.OddTheory.exists_involute_eq_neg

/-- **There are theories with odd vectors.** -/
theorem exists_odd_ne_zero : ∃ (Z : SpinExtendedTQFT) (S : ExtendedSpinSurface) (x : Z.space S),
    x ≠ 0 ∧ Z.parity S x = -x := by
  obtain ⟨S, hS⟩ := exists_connected_spinSurface
  exact ⟨cohomology, S, exists_odd_cohomology S⟩

/-- In the theory of cohomology closed manifolds with points have the number zero. -/
theorem closedValue_cohomology (X : SpinBordism SpinSurface.empty SpinSurface.empty)
    [Nonempty X.toBordismB.carrier] (n : ℤ) : cohomology.closedValue X n = 0 := by
  have : IsEmpty SpinSurface.empty.surface.carrier := ExtendedSurface.isEmpty_surface_empty
  have h := FurtherTheory.OddTheory.bordismMap_of_isEmpty X.toBordismB
  exact (congrArg cohomology.unit (LinearMap.congr_fun h (cohomology.unit.symm 1))).trans
    (map_zero _)

/-! ### Every theory -/

variable (Z : SpinExtendedTQFT)

/-- The empty surface has a line. -/
theorem finrank_empty : finrank ℂ (Z.space ExtendedSpinSurface.empty) = 1 :=
  Z.unit.finrank_eq.trans (finrank_self ℂ)

/-- The line of the empty surface has no odd vector. -/
theorem eq_zero_of_odd_empty {x : Z.space ExtendedSpinSurface.empty}
    (hx : Z.parity ExtendedSpinSurface.empty x = -x) : x = 0 := by
  rw [Z.parity_empty] at hx
  have h2 : (2 : ℂ) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hx
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Dimensions multiply under disjoint union. -/
theorem finrank_sum (S S' : ExtendedSpinSurface) : ∃ σ, SpinSurface.IsSum S S' σ ∧
    finrank ℂ (Z.space ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩) =
      finrank ℂ (Z.space S) * finrank ℂ (Z.space S') := by
  obtain ⟨σ, h⟩ := SpinSurface.IsSum.exists_isSum S S'
  exact ⟨σ, h, (Z.tensor S S' σ h).finrank_eq.symm.trans finrank_tensorProduct⟩

/-- The reversed surface, with some spin structure, has the dimension of the surface. -/
theorem finrank_reverse (S : ExtendedSpinSurface) : ∃ σbar,
    finrank ℂ (Z.space ⟨S.toExtendedSurface.reverse, σbar⟩) = finrank ℂ (Z.space S) := by
  obtain ⟨σbar, σ, h, q, h₀, h₁, -, hb⟩ := Z.isPerfPair_pairing S
  have := Z.finiteDimensional S
  exact ⟨σbar, (LinearEquiv.ofBijective _ hb.bijective_left).finrank_eq.trans
    Subspace.dual_finrank_eq⟩

/-- The dimensions of the two parts of an involution in terms of its trace. -/
theorem finrank_involutionGrading {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {P : V →ₗ[ℂ] V} (hP : ∀ x, P (P x) = x) :
    2 * (finrank ℂ (Module.End.involutionGrading P 0) : ℂ) = finrank ℂ V + LinearMap.trace ℂ V P ∧
      2 * (finrank ℂ (Module.End.involutionGrading P 1) : ℂ) =
        finrank ℂ V - LinearMap.trace ℂ V P := by
  have h0 : LinearMap.IsProj (Module.End.involutionGrading P 0)
      ((2 : ℂ)⁻¹ • (LinearMap.id + P)) := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · simp [Module.End.involutionGrading, hP, add_comm]
    · have : P x = x := by simpa [Module.End.involutionGrading] using hx
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, this, ← two_smul ℂ x]
      exact inv_smul_smul₀ two_ne_zero x
  have h1 : LinearMap.IsProj (Module.End.involutionGrading P 1)
      ((2 : ℂ)⁻¹ • (LinearMap.id - P)) := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · simp [Module.End.involutionGrading, hP, ZMod.val_one]
    · have : P x = -x := by simpa [Module.End.involutionGrading, ZMod.val_one] using hx
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, this, sub_neg_eq_add,
        ← two_smul ℂ x]
      exact inv_smul_smul₀ two_ne_zero x
  constructor
  · rw [← h0.trace, map_smul, map_add, LinearMap.trace_id, smul_eq_mul,
      mul_inv_cancel_left₀ two_ne_zero]
  · rw [← h1.trace, map_smul, map_sub, LinearMap.trace_id, smul_eq_mul,
      mul_inv_cancel_left₀ two_ne_zero]

/-- **The graded law for disjoint unions**: the even part of the space of `S ⊔ S'` has the
dimension of the products of two even and of two odd vectors, the odd part that of the products of
vectors of different degrees. -/
theorem finrank_parts_sum (S S' : ExtendedSpinSurface) : ∃ σ, SpinSurface.IsSum S S' σ ∧
    let d := fun (T : ExtendedSpinSurface) (a : ZMod 2) =>
      finrank ℂ (Module.End.involutionGrading (Z.parity T) a)
    d ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩ 0 = d S 0 * d S' 0 + d S 1 * d S' 1 ∧
      d ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩ 1 =
        d S 0 * d S' 1 + d S 1 * d S' 0 := by
  obtain ⟨σ, h⟩ := SpinSurface.IsSum.exists_isSum S S'
  refine ⟨σ, h, ?_⟩
  set U : ExtendedSpinSurface := ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩ with hU
  have := Z.finiteDimensional S
  have := Z.finiteDimensional S'
  have := Z.finiteDimensional U
  let e := Z.tensor S S' σ h
  have hd : finrank ℂ (Z.space U) = finrank ℂ (Z.space S) * finrank ℂ (Z.space S') :=
    e.finrank_eq.symm.trans finrank_tensorProduct
  have ht : LinearMap.trace ℂ _ (Z.parity U) =
      LinearMap.trace ℂ _ (Z.parity S) * LinearMap.trace ℂ _ (Z.parity S') := by
    rw [← LinearMap.trace_tensorProduct', ← LinearMap.trace_conj' _ e]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact (Z.tensor_parity S S' σ h x y).symm
    | add a b ha hb => simp only [map_add, ha, hb]
  obtain ⟨a0, a1⟩ := finrank_involutionGrading (Z.parity_parity U)
  obtain ⟨b0, b1⟩ := finrank_involutionGrading (Z.parity_parity S)
  obtain ⟨c0, c1⟩ := finrank_involutionGrading (Z.parity_parity S')
  rw [hd, ht] at a0 a1
  push_cast at a0 a1
  constructor
  · refine Nat.cast_injective (R := ℂ) ?_
    push_cast
    linear_combination a0 / 2 -
      (b0 * 2 * (finrank ℂ (Module.End.involutionGrading (Z.parity S') 0) : ℂ) +
        (finrank ℂ (Z.space S) + LinearMap.trace ℂ _ (Z.parity S)) * c0) / 4 -
      (b1 * 2 * (finrank ℂ (Module.End.involutionGrading (Z.parity S') 1) : ℂ) +
        (finrank ℂ (Z.space S) - LinearMap.trace ℂ _ (Z.parity S)) * c1) / 4
  · refine Nat.cast_injective (R := ℂ) ?_
    push_cast
    linear_combination a1 / 2 -
      (b0 * 2 * (finrank ℂ (Module.End.involutionGrading (Z.parity S') 1) : ℂ) +
        (finrank ℂ (Z.space S) + LinearMap.trace ℂ _ (Z.parity S)) * c1) / 4 -
      (b1 * 2 * (finrank ℂ (Module.End.involutionGrading (Z.parity S') 0) : ℂ) +
        (finrank ℂ (Z.space S) - LinearMap.trace ℂ _ (Z.parity S)) * c0) / 4

/-- **Duality respects the parts**: the reversed surface, with some spin structure, has even and
odd parts of the same dimensions. -/
theorem finrank_parts_reverse (S : ExtendedSpinSurface) : ∃ σbar, ∀ a : ZMod 2,
    finrank ℂ (Module.End.involutionGrading
        (Z.parity ⟨S.toExtendedSurface.reverse, σbar⟩) a) =
      finrank ℂ (Module.End.involutionGrading (Z.parity S) a) := by
  obtain ⟨σbar, σ, h, q, h₀, h₁, -, hb⟩ := Z.isPerfPair_pairing S
  refine ⟨σbar, ?_⟩
  set T : ExtendedSpinSurface := ⟨S.toExtendedSurface.reverse, σbar⟩ with hT
  have := Z.finiteDimensional S
  have := Z.finiteDimensional T
  let e := LinearEquiv.ofBijective _ hb.bijective_left
  have he : ∀ y x, e (Z.parity T y) x = e y (Z.parity S x) := fun y x => by
    have key : ∀ y x, e (Z.parity T y) (Z.parity S x) = e y x := fun y x => by
      show Z.unit (Z.map _ (Z.tensor T S σ h (Z.parity T y ⊗ₜ[ℂ] Z.parity S x))) =
        Z.unit (Z.map _ (Z.tensor T S σ h (y ⊗ₜ[ℂ] x)))
      rw [Z.tensor_parity, Z.map_parity, Z.parity_empty]
    rw [← key (Z.parity T y) x, Z.parity_parity]
  have hd : finrank ℂ (Z.space T) = finrank ℂ (Z.space S) :=
    e.finrank_eq.trans Subspace.dual_finrank_eq
  have ht : LinearMap.trace ℂ _ (Z.parity T) = LinearMap.trace ℂ _ (Z.parity S) := by
    refine ((LinearMap.trace_conj' _ e).symm.trans (congrArg _ ?_)).trans
      (LinearMap.trace_transpose' (Z.parity S))
    refine LinearMap.ext fun v => LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact he y x
  obtain ⟨a0, a1⟩ := finrank_involutionGrading (Z.parity_parity T)
  obtain ⟨b0, b1⟩ := finrank_involutionGrading (Z.parity_parity S)
  rw [hd, ht] at a0 a1
  intro a
  refine Nat.cast_injective (R := ℂ) (mul_left_cancel₀ (two_ne_zero' ℂ) ?_)
  rcases (by clear * -; revert a; decide : a = 0 ∨ a = 1) with rfl | rfl
  · exact a0.trans b0.symm
  · exact a1.trans b1.symm

/-- Every product cylinder gives the identity. -/
theorem map_of_isCylinder {S : ExtendedSpinSurface} {W : ExtendedSpinBordism S S} (hW : W.IsCylinder) :
    Z.map W = LinearMap.id := by
  obtain ⟨W', hW', h⟩ := Z.map_cylinder S
  rw [← h]
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := ExtendedSpinBordism.isCylinder_iff.1 hW
  obtain ⟨q', h₀', h₁', hq', rfl⟩ := ExtendedSpinBordism.isCylinder_iff.1 hW'
  exact Z.map_congr _ _ (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ rfl
    (SpinBordismSanity.isPullback_id_of_isProductSpin hq' hq)

/-- A closed bordism multiplies the vectors of the empty surface by its number. -/
theorem map_closed_apply
    (X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty)
    (x : Z.space ExtendedSpinSurface.empty) :
    Z.map X x = Z.closedValue X.toSpinBordism X.toExtendedBordismB.weight • x := by
  have hx : x = Z.unit x • Z.unit.symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  refine Z.unit.injective ?_
  conv_lhs => rw [hx, map_smul, map_smul]
  rw [map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- **A closed bordism acts by its number**: in some theory the empty bordism with the weight `0`
acts as the identity, with the weight `1` it doubles every vector, and its number with the weight
`1` is `2`. -/
theorem exists_map_eq_two_smul :
    ∃ (Z : SpinExtendedTQFT) (X : SpinBordism SpinSurface.empty SpinSurface.empty),
      Z.map (.ofSpinBordism (S := ExtendedSpinSurface.empty) (T := ExtendedSpinSurface.empty)
          X 0) = LinearMap.id ∧
        Z.map (.ofSpinBordism (S := ExtendedSpinSurface.empty) (T := ExtendedSpinSurface.empty)
          X 1) = (2 : ℂ) • LinearMap.id ∧ Z.closedValue X 1 = 2 := by
  let Z := ofExtended (ExtendedTQFTSanity.anomaly (Units.mk0 (2 : ℂ) two_ne_zero))
  have h : ∀ n : ℤ, Z.closedValue emptySpinBordism n = 2 ^ n := fun n =>
    (ExtendedTQFTSanity.zOf_anomaly_emptyBordism _ n).trans (Units.val_zpow_eq_zpow_val _ n)
  have hm : ∀ n : ℤ, Z.map (.ofSpinBordism (S := ExtendedSpinSurface.empty)
      (T := ExtendedSpinSurface.empty) emptySpinBordism n) = (2 ^ n : ℂ) • LinearMap.id :=
    fun n => LinearMap.ext fun x =>
      (map_closed_apply Z (.ofSpinBordism emptySpinBordism n) x).trans (congrArg (· • x) (h n))
  exact ⟨Z, emptySpinBordism, by simpa using hm 0, by simpa using hm 1, by simpa using h 1⟩

/-- The empty cylinder has the number one. -/
theorem closedValue_eq_one_of_isCylinder
    {X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty}
    (hX : X.IsCylinder) :
    Z.closedValue X.toSpinBordism X.toExtendedBordismB.weight = 1 := by
  show Z.unit (Z.map X (Z.unit.symm 1)) = 1
  rw [map_of_isCylinder Z hX, LinearMap.id_apply, LinearEquiv.apply_symm_apply]

/-- Numbers multiply under gluing along the empty surface, where weights add. -/
theorem closedValue_mul
    (X₁ X₂ X : ExtendedSpinBordism ExtendedSpinSurface.empty ExtendedSpinSurface.empty) {j₁ j₂}
    (h : X₁.IsGluing X₂ X j₁ j₂) :
    Z.closedValue X.toSpinBordism X.toExtendedBordismB.weight =
      Z.closedValue X₁.toSpinBordism X₁.toExtendedBordismB.weight *
        Z.closedValue X₂.toSpinBordism X₂.toExtendedBordismB.weight := by
  show Z.unit (Z.map X (Z.unit.symm 1)) = _
  rw [Z.map_gluing X₁ X₂ X j₁ j₂ h, LinearMap.comp_apply, map_closed_apply Z X₁, map_smul,
    map_smul, smul_eq_mul]
  rfl

/-! ### The projective functor -/

/-- An empty cylinder of the empty spin surface. -/
theorem exists_emptyCylinder : ∃ E : SpinBordism SpinSurface.empty SpinSurface.empty,
    (ExtendedSpinBordism.ofSpinBordism (S := ExtendedSpinSurface.empty)
      (T := ExtendedSpinSurface.empty) E 0).IsCylinder := by
  obtain ⟨X, hX⟩ := ExtendedSpinBordism.exists_isCylinder ExtendedSpinSurface.empty
  exact ⟨X.toSpinBordism, rfl, hX.2⟩

/-- **A change of weight multiplies the map by a scalar**, the number of an empty cylinder with
that weight: the disjoint unions of `(W, n)` with the empty cylinder of weight `m` and of
`(W, n + m)` with that of weight `0` are one spin bordism. -/
theorem map_ofSpinBordism_add {E : SpinBordism SpinSurface.empty SpinSurface.empty}
    (hE : (ExtendedSpinBordism.ofSpinBordism (S := ExtendedSpinSurface.empty)
      (T := ExtendedSpinSurface.empty) E 0).IsCylinder)
    {S T : ExtendedSpinSurface} (W : SpinBordism S.toSpinSurface T.toSpinSurface) (n m : ℤ)
    (x : Z.space S) :
    Z.map (ExtendedSpinBordism.ofSpinBordism W (n + m)) x =
      Z.closedValue E m • Z.map (ExtendedSpinBordism.ofSpinBordism W n) x := by
  obtain ⟨σ₀, h₀⟩ := SpinSurface.IsSum.exists_isSum S ExtendedSpinSurface.empty
  obtain ⟨σ₁, h₁⟩ := SpinSurface.IsSum.exists_isSum T ExtendedSpinSurface.empty
  let W' := fun k : ℤ => ExtendedSpinBordism.ofSpinBordism (S := S) (T := T) W k
  let E' := fun k : ℤ => ExtendedSpinBordism.ofSpinBordism (S := ExtendedSpinSurface.empty)
    (T := ExtendedSpinSurface.empty) E k
  obtain ⟨q, hin, hout, hl, hr⟩ := FurtherTheory.SpinWeight.exists_sum (W' n) (E' m) h₀ h₁
  let U : ℤ → ExtendedSpinBordism ⟨_, σ₀⟩ ⟨_, σ₁⟩ := fun k =>
    ⟨⟨(W.toBordismB.sum E.toBordismB), k⟩, q, hin, hout⟩
  set e := Z.unit.symm 1
  have a : Z.map (U (n + m)) (Z.tensor _ _ σ₀ h₀ (x ⊗ₜ[ℂ] e)) =
      Z.tensor _ _ σ₁ h₁ (Z.map (W' n) x ⊗ₜ[ℂ] Z.map (E' m) e) :=
    Z.map_sum (W' n) (E' m) σ₀ h₀ σ₁ h₁ q hin hout hl hr x e
  have b : Z.map (U (n + m + 0)) (Z.tensor _ _ σ₀ h₀ (x ⊗ₜ[ℂ] e)) =
      Z.tensor _ _ σ₁ h₁ (Z.map (W' (n + m)) x ⊗ₜ[ℂ] Z.map (E' 0) e) :=
    Z.map_sum (W' (n + m)) (E' 0) σ₀ h₀ σ₁ h₁ q hin hout hl hr x e
  rw [add_zero] at b
  have hm : Z.map (E' m) e = Z.closedValue E m • e := map_closed_apply Z (E' m) e
  have h0 : Z.map (E' 0) e = e := by rw [map_of_isCylinder Z hE, LinearMap.id_apply]
  rw [hm, TensorProduct.tmul_smul] at a
  rw [h0] at b
  have key := (Z.tensor _ _ σ₁ h₁).injective (b.symm.trans a)
  have := congrArg (TensorProduct.rid ℂ (Z.space T) ∘
    TensorProduct.map LinearMap.id Z.unit.toLinearMap) key
  simpa [e] using this

/-- The scalars of the weights are nonzero, the powers of one of them. -/
theorem closedValue_emptyCylinder {E : SpinBordism SpinSurface.empty SpinSurface.empty}
    (hE : (ExtendedSpinBordism.ofSpinBordism (S := ExtendedSpinSurface.empty)
      (T := ExtendedSpinSurface.empty) E 0).IsCylinder) (m : ℤ) :
    Z.closedValue E 1 ≠ 0 ∧ Z.closedValue E m = Z.closedValue E 1 ^ m := by
  have hadd : ∀ a b, Z.closedValue E (a + b) = Z.closedValue E b * Z.closedValue E a := fun a b =>
    (congrArg Z.unit (map_ofSpinBordism_add Z hE (S := ExtendedSpinSurface.empty)
      (T := ExtendedSpinSurface.empty) E a b (Z.unit.symm 1))).trans (map_smul Z.unit _ _)
  have h0 : Z.closedValue E 0 = 1 := closedValue_eq_one_of_isCylinder Z hE
  have h1 : Z.closedValue E 1 ≠ 0 := fun h => by
    have := hadd (-1) 1
    rw [neg_add_cancel, h0, h, zero_mul] at this
    exact one_ne_zero this
  refine ⟨h1, ?_⟩
  induction m using Int.induction_on with
  | zero => rw [h0, zpow_zero]
  | succ i ih => rw [hadd, ih, zpow_add_one₀ h1, mul_comm]
  | pred i ih =>
    have := hadd (-(i : ℤ) - 1) 1
    rw [sub_add_cancel, ih] at this
    rw [zpow_sub_one₀ h1, this]
    field_simp

/-- A closed spin manifold has, with the weight `n`, its number of weight `0` times the `n`th
power of one nonzero scalar. -/
theorem exists_closedValue_eq_zpow_mul : ∃ κ : ℂ, κ ≠ 0 ∧
    ∀ (X : SpinBordism SpinSurface.empty SpinSurface.empty) (n : ℤ),
      Z.closedValue X n = κ ^ n * Z.closedValue X 0 := by
  obtain ⟨E, hE⟩ := exists_emptyCylinder
  refine ⟨_, (closedValue_emptyCylinder Z hE 0).1, fun X n => ?_⟩
  have := (congrArg Z.unit (map_ofSpinBordism_add Z hE (S := ExtendedSpinSurface.empty)
    (T := ExtendedSpinSurface.empty) X 0 n (Z.unit.symm 1))).trans (map_smul Z.unit _ _)
  rw [zero_add, (closedValue_emptyCylinder Z hE n).2] at this
  exact this

/-- **The projective functor on spin bordisms is given back**: if a spin bordism is glued from
two, whatever weights and Lagrangian subspaces they are given, its map is the composite up to a
nonzero scalar. -/
theorem exists_map_eq_smul_comp_of_isGluing {S S' S'' : ExtendedSpinSurface}
    {W₁ : SpinBordism S.toSpinSurface S'.toSpinSurface}
    {W₂ : SpinBordism S'.toSpinSurface S''.toSpinSurface}
    {X : SpinBordism S.toSpinSurface S''.toSpinSurface} {j₁ j₂}
    (h : W₁.IsGluing W₂ X j₁ j₂) (n₁ n₂ n : ℤ) :
    ∃ c : ℂ, c ≠ 0 ∧ Z.map (ExtendedSpinBordism.ofSpinBordism X n) =
      c • (Z.map (ExtendedSpinBordism.ofSpinBordism W₂ n₂) ∘ₗ
        Z.map (ExtendedSpinBordism.ofSpinBordism W₁ n₁)) := by
  obtain ⟨E, hE⟩ := exists_emptyCylinder
  obtain ⟨k, hk, -⟩ := SpinBordismSanity.existsUnique_isGluing_of_plain
    (ExtendedSpinBordism.ofSpinBordism W₁ n₁) (ExtendedSpinBordism.ofSpinBordism W₂ n₂) X h
  refine ⟨Z.closedValue E (n - k), ?_, LinearMap.ext fun x => ?_⟩
  · rw [(closedValue_emptyCylinder Z hE (n - k)).2]
    exact zpow_ne_zero _ (closedValue_emptyCylinder Z hE 0).1
  · have := map_ofSpinBordism_add Z hE X k (n - k) x
    rw [add_sub_cancel, Z.map_gluing _ _ _ _ _ hk] at this
    exact this

/-- A spin surface with a Lagrangian subspace. -/
def withLagrangian (S : SpinSurface) {L : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hL : S.surface.IsLagrangianB L) : ExtendedSpinSurface :=
  ⟨⟨S.surface, L, hL⟩, S.spin⟩

/-- **The functor does not see the Lagrangian subspaces**: the maps of a spin bordism for different
choices of them differ, up to a nonzero scalar, by the maps of product cylinders. -/
theorem exists_map_comp_cylinder_eq_smul {S T : SpinSurface} (W : SpinBordism S T)
    {C : SpinBordism S S} (hC : C.IsCylinder) {D : SpinBordism T T} (hD : D.IsCylinder)
    {L L' : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    {K K' : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)}
    (hL : S.surface.IsLagrangianB L) (hL' : S.surface.IsLagrangianB L')
    (hK : T.surface.IsLagrangianB K) (hK' : T.surface.IsLagrangianB K') :
    ∃ c : ℂ, c ≠ 0 ∧
      Z.map (.ofSpinBordism (S := withLagrangian S hL') (T := withLagrangian T hK') W 0) ∘ₗ
        Z.map (.ofSpinBordism (S := withLagrangian S hL) (T := withLagrangian S hL') C 0) =
      c • (Z.map (.ofSpinBordism (S := withLagrangian T hK) (T := withLagrangian T hK') D 0) ∘ₗ
        Z.map (.ofSpinBordism (S := withLagrangian S hL) (T := withLagrangian T hK) W 0)) := by
  obtain ⟨X, _, _, hX⟩ := SpinBordismSanity.exists_isGluing C W
  obtain ⟨Y, _, _, hY⟩ := SpinBordismSanity.exists_isGluing W D
  obtain ⟨a, ha, ea⟩ := exists_map_eq_smul_comp_of_isGluing Z (S := withLagrangian S hL)
    (S' := withLagrangian S hL') (S'' := withLagrangian T hK') hX 0 0 0
  obtain ⟨b, hb, eb⟩ := exists_map_eq_smul_comp_of_isGluing Z (S := withLagrangian S hL)
    (S' := withLagrangian S hL) (S'' := withLagrangian T hK') hX 0 0 0
  obtain ⟨a', ha', ea'⟩ := exists_map_eq_smul_comp_of_isGluing Z (S := withLagrangian S hL)
    (S' := withLagrangian T hK) (S'' := withLagrangian T hK') hY 0 0 0
  obtain ⟨b', hb', eb'⟩ := exists_map_eq_smul_comp_of_isGluing Z (S := withLagrangian S hL)
    (S' := withLagrangian T hK') (S'' := withLagrangian T hK') hY 0 0 0
  have eC : Z.map (.ofSpinBordism (S := withLagrangian S hL) (T := withLagrangian S hL) C 0) =
      LinearMap.id := map_of_isCylinder Z (W := .ofSpinBordism _ _) ⟨rfl, hC⟩
  have eD : Z.map (.ofSpinBordism (S := withLagrangian T hK') (T := withLagrangian T hK') D 0) =
      LinearMap.id := map_of_isCylinder Z (W := .ofSpinBordism _ _) ⟨rfl, hD⟩
  rw [eC, LinearMap.comp_id] at eb
  rw [eD, LinearMap.id_comp] at eb'
  refine ⟨a⁻¹ * b * b'⁻¹ * a', by simp [ha, hb, ha', hb'], ?_⟩
  refine smul_right_injective _ ha ?_
  show a • _ = a • _
  rw [← ea, eb, smul_smul, show a * (a⁻¹ * b * b'⁻¹ * a') = b * b'⁻¹ * a' by field_simp,
    mul_smul, ← ea', eb', smul_smul, inv_mul_cancel_right₀ hb']

/-- The product cylinder between two Lagrangian subspaces of one spin surface gives an isomorphism. -/
theorem bijective_map_cylinder {S : SpinSurface} {C : SpinBordism S S} (hC : C.IsCylinder)
    {L L' : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hL : S.surface.IsLagrangianB L) (hL' : S.surface.IsLagrangianB L') :
    Function.Bijective
      (Z.map (.ofSpinBordism (S := withLagrangian S hL) (T := withLagrangian S hL') C 0)) := by
  have key : ∀ {L L' : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
      (hL : S.surface.IsLagrangianB L) (hL' : S.surface.IsLagrangianB L'), ∃ c : ℂ, c ≠ 0 ∧
        Z.map (.ofSpinBordism (S := withLagrangian S hL') (T := withLagrangian S hL) C 0) ∘ₗ
          Z.map (.ofSpinBordism (S := withLagrangian S hL) (T := withLagrangian S hL') C 0) =
            c • LinearMap.id := fun hL hL' => by
    have e : Z.map (.ofSpinBordism (S := withLagrangian S hL) (T := withLagrangian S hL) C 0) =
        LinearMap.id := map_of_isCylinder Z (W := .ofSpinBordism _ _) ⟨rfl, hC⟩
    obtain ⟨c, hc, h⟩ := exists_map_comp_cylinder_eq_smul Z C hC hC hL hL' hL hL
    exact ⟨c, hc, by rw [h, e, LinearMap.id_comp]⟩
  obtain ⟨c, hc, h⟩ := key hL hL'
  obtain ⟨c', hc', h'⟩ := key hL' hL
  refine ⟨fun x y hxy => smul_right_injective _ hc ?_, fun y => ⟨c'⁻¹ • Z.map (.ofSpinBordism
    (S := withLagrangian S hL') (T := withLagrangian S hL) C 0) y, ?_⟩⟩
  · exact (LinearMap.congr_fun h x).symm.trans ((congrArg _ hxy).trans (LinearMap.congr_fun h y))
  · rw [map_smul]
    exact (congrArg (c'⁻¹ • ·) (LinearMap.congr_fun h' y)).trans (inv_smul_smul₀ hc' y)

/-- **In duality the spin structure of the reversed surface is determined up to isomorphism**: a
spin structure that the bent cylinder with a product spin structure restricts to is isomorphic to
that of `S` read on the opposite surface. -/
theorem isPullback_reverseSpin_of_evaluation (S : ExtendedSpinSurface)
    {σbar : RigidSpinStructure S.toExtendedSurface.reverse.surface.orientation}
    {σ : RigidSpinStructure
      (S.toExtendedSurface.reverse.sum S.toExtendedSurface).surface.orientation}
    (h : SpinSurface.IsSum ⟨S.toExtendedSurface.reverse, σbar⟩ S σ)
    {q : RigidSpinStructure (cylinder S.toExtendedSurface.surface).orientation}
    (hq : IsProductSpin S.spin q)
    (h₀ : (ExtendedBordismB.evaluation S.toExtendedSurface).toBordismB.IsSpinRestriction
      (ExtendedBordismB.evaluation S.toExtendedSurface).toBordismB.inCollar 1 q σ) :
    RigidSpinStructure.IsPullback (M := S.toExtendedSurface.surface.reverse.carrier)
      (o := S.toExtendedSurface.surface.reverse.orientation) σbar id
      (reverseSpin S.spin) ∅ := by
  obtain ⟨q₁, hq₁⟩ := exists_isBentProduct S.spin
  obtain ⟨u, -, hu⟩ := hq₁.1.exists_gauge two_pos hq
  let M := S.toExtendedSurface.surface
  let b := bentTimeFrame M ⟨1, by simp⟩
  refine RigidSpinStructure.isPullback_id_iff.2 ⟨fun p => u (b p), fun _ hp => hp.elim,
    RigidSpinStructure.ext_toFun fun p₁ p₂ γ => ?_⟩
  let g := OrientedFrameBundle.push
    (Manifold.Orientation.preserves_inl M.reverse.orientation M.orientation) ContMDiff.inl
  obtain ⟨a₁, a₂, γ', hγ', hv⟩ := h₀ _ _ (γ.map g.continuous)
  have hsl : σ.toFun (γ.map g.continuous) = σbar.toFun γ :=
    congrArg (fun r : RigidSpinStructure M.reverse.orientation => r.toFun γ) h.comap_inl_inr.1
  have he : ∀ t, γ' t = b (γ t) := fun t => (hγ' t).eq
    ((isEndFrame_bentTimeFrame_one (γ t)).elimCollar_inl
      ((ExtendedBordismB.evaluation
        S.toExtendedSurface).toBordismB.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp)))
  have hb : q.toFun γ' = q.toFun (γ.map b.continuous) := q.transport.toFun_congr γ' _ he
  rw [← hsl, ← hv, hb]
  exact (congrArg (fun r : PathTransport _ ℤˣ => r.toFun (γ.map b.continuous)) hu).trans
    (congrArg (fun z => (u (b p₁))⁻¹ * z * u (b p₂))
      (congrArg (fun r : PathTransport _ ℤˣ => r.toFun γ) (hq₁.comap_bentTimeFrame _)))

/-! ### The sign rule -/

/-- **Odd vectors anticommute**: a functor whose symmetries on every sum of a spin surface with
itself are the plain flips has no odd vectors. -/
theorem parity_eq_id_of_flip (F : SpinFunctor) (S : ExtendedSpinSurface)
    (hflip : ∀ σ (h : SpinSurface.IsSum S S σ) (W : ExtendedSpinBordism ⟨_, σ⟩ ⟨_, σ⟩),
      W.IsMappingCylinder
          (ClosedOrientedManifold.sumComm S.toExtendedSurface.surface S.toExtendedSurface.surface)
          (ClosedOrientedManifold.preserves_sumComm S.toExtendedSurface.surface
            S.toExtendedSurface.surface) →
        ∀ x : F.space S, F.map W (F.tensor S S σ h (x ⊗ₜ[ℂ] x)) = F.tensor S S σ h (x ⊗ₜ[ℂ] x))
    (x : F.space S) : F.parity S x = x := by
  obtain ⟨σ, h⟩ := SpinSurface.IsSum.exists_isSum S S
  obtain ⟨W, hW, hs⟩ := F.map_braiding S S σ h σ h
  have hodd : x - F.parity S x ∈ Module.End.involutionGrading (F.parity S) 1 := by
    simp [Module.End.involutionGrading, F.parity_parity, ZMod.val_one]
  set y := x - F.parity S x with hy
  have e : F.tensor S S σ h (y ⊗ₜ[ℂ] y) = (-1 : ℂ) • F.tensor S S σ h (y ⊗ₜ[ℂ] y) := by
    refine ((hflip σ h W hW y).symm.trans (hs 1 1 y y hodd hodd)).trans ?_
    norm_num [ZMod.val_one]
  rw [← map_smul] at e
  have e' : y ⊗ₜ[ℂ] y = 0 := by
    have e₁ := (F.tensor S S σ h).injective e
    have e₂ : (2 : ℂ) • (y ⊗ₜ[ℂ] y) = 0 := by
      rw [two_smul]
      refine eq_neg_iff_add_eq_zero.1 (e₁.trans ?_)
      rw [neg_one_smul]
    exact (smul_eq_zero.1 e₂).resolve_left two_ne_zero
  have hy0 : y = 0 := by
    by_contra hne
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hne
    have := congrArg (TensorProduct.lift (LinearMap.mul ℂ ℂ ∘ₗ f |>.compl₂ f)) e'
    simp at this
    exact hf this
  exact (sub_eq_zero.1 hy0).symm

/-- The exchange of two factors by the sign rule of two involutions. -/
theorem exchange_eq_of_signRule {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {P : V →ₗ[ℂ] V} {Q : W →ₗ[ℂ] W} (hP : ∀ x, P (P x) = x) (hQ : ∀ x, Q (Q x) = x)
    {τ : V ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] V}
    (h : ∀ (a b : ZMod 2) (x : V) (y : W), x ∈ Module.End.involutionGrading P a →
      y ∈ Module.End.involutionGrading Q b →
        τ (x ⊗ₜ[ℂ] y) = (-1 : ℂ) ^ (a.val * b.val) • y ⊗ₜ[ℂ] x) (x : V) (y : W) :
    (2 : ℂ) • τ (x ⊗ₜ[ℂ] y) = (2 : ℂ) • y ⊗ₜ[ℂ] x - (y - Q y) ⊗ₜ[ℂ] (x - P x) := by
  have he : ∀ x, x + P x ∈ Module.End.involutionGrading P 0 := fun x => by
    simp [Module.End.involutionGrading, hP, add_comm]
  have ho : ∀ x, x - P x ∈ Module.End.involutionGrading P 1 := fun x => by
    simp [Module.End.involutionGrading, hP, ZMod.val_one]
  have he' : ∀ x, x + Q x ∈ Module.End.involutionGrading Q 0 := fun x => by
    simp [Module.End.involutionGrading, hQ, add_comm]
  have ho' : ∀ x, x - Q x ∈ Module.End.involutionGrading Q 1 := fun x => by
    simp [Module.End.involutionGrading, hQ, ZMod.val_one]
  have h00 := h 0 0 _ _ (he x) (he' y)
  have h01 := h 0 1 _ _ (he x) (ho' y)
  have h10 := h 1 0 _ _ (ho x) (he' y)
  have h11 := h 1 1 _ _ (ho x) (ho' y)
  simp only [ZMod.val_zero, ZMod.val_one, mul_zero, pow_zero, one_smul, mul_one, pow_one,
    neg_smul, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, map_add, map_sub] at h00 h01 h10 h11 ⊢
  have key : (4 : ℂ) • τ (x ⊗ₜ[ℂ] y) = (2 : ℂ) • ((2 : ℂ) • y ⊗ₜ[ℂ] x -
      (y ⊗ₜ[ℂ] x - Q y ⊗ₜ[ℂ] x - (y ⊗ₜ[ℂ] P x - Q y ⊗ₜ[ℂ] P x))) := by
    linear_combination (norm := module) h00 + h01 + h10 + h11
  rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_smul] at key
  exact smul_right_injective _ (two_ne_zero' ℂ) key

/-- One exchange obeys the sign rule of one involution only. -/
theorem eq_of_signRule {V : Type*} [AddCommGroup V] [Module ℂ V] {P T : V →ₗ[ℂ] V}
    (hP : ∀ x, P (P x) = x) (hT : ∀ x, T (T x) = x) {τ : V ⊗[ℂ] V →ₗ[ℂ] V ⊗[ℂ] V}
    (h : ∀ (a b : ZMod 2) (x y : V), x ∈ Module.End.involutionGrading P a →
      y ∈ Module.End.involutionGrading P b →
        τ (x ⊗ₜ[ℂ] y) = (-1 : ℂ) ^ (a.val * b.val) • y ⊗ₜ[ℂ] x)
    (h' : ∀ (a b : ZMod 2) (x y : V), x ∈ Module.End.involutionGrading T a →
      y ∈ Module.End.involutionGrading T b →
        τ (x ⊗ₜ[ℂ] y) = (-1 : ℂ) ^ (a.val * b.val) • y ⊗ₜ[ℂ] x) : T = P := by
  have key : ∀ x y, (y - P y) ⊗ₜ[ℂ] (x - P x) = (y - T y) ⊗ₜ[ℂ] (x - T x) := fun x y =>
    sub_right_injective ((exchange_eq_of_signRule hP hP h x y).symm.trans
      (exchange_eq_of_signRule hT hT h' x y))
  have happ : ∀ (f : Dual ℂ V) x y, f (x - P x) • (y - P y) = f (x - T x) • (y - T y) :=
    fun f x y => by
      have := congrArg (TensorProduct.rid ℂ V ∘ TensorProduct.map LinearMap.id f) (key x y)
      simpa using this
  have main : ∀ {A B : V →ₗ[ℂ] V}, (∀ x, A (A x) = x) → (∀ x, B (B x) = x) →
      (∀ (f : Dual ℂ V) x y, f (x - A x) • (y - A y) = f (x - B x) • (y - B y)) →
      ∀ x, x - A x ≠ 0 → A = B := by
    intro A B hA hB hf x hx
    obtain ⟨f, hfx⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
    set c := f (x - B x) / f (x - A x) with hc
    have hAB : ∀ y, y - A y = c • (y - B y) := fun y => by
      rw [hc, div_eq_inv_mul, mul_smul, ← hf f x y, inv_smul_smul₀ hfx]
    have h2 : (2 : ℂ) • (x - A x) = c • ((x - A x) - B (x - A x)) := by
      rw [← hAB, map_sub, hA, two_smul]
      abel
    have hBw : B (x - A x) = -(x - A x) := by
      have e := congrArg B h2
      rw [map_smul, map_smul, map_sub B (x - A x), hB, ← neg_sub (x - A x), smul_neg, ← h2,
        ← smul_neg] at e
      exact smul_right_injective _ (two_ne_zero' ℂ) e
    have hc1 : c = 1 := by
      rw [hBw, sub_neg_eq_add, ← two_smul ℂ, smul_comm] at h2
      have e := smul_right_injective _ (two_ne_zero' ℂ) h2
      exact (smul_left_injective ℂ hx ((one_smul ℂ _).trans e)).symm
    exact LinearMap.ext fun y => by simpa [hc1] using hAB y
  by_cases h1 : ∃ x, x - P x ≠ 0
  · exact (main hP hT happ _ h1.choose_spec).symm
  by_cases h2 : ∃ x, x - T x ≠ 0
  · exact main hT hP (fun f x y => (happ f x y).symm) _ h2.choose_spec
  push Not at h1 h2
  exact LinearMap.ext fun x => (sub_eq_zero.1 (h2 x)).symm.trans (sub_eq_zero.1 (h1 x))

/-- **The grading is determined by the rest of the functor**: an involution of the space of a spin
surface for which the exchange of two copies of the surface obeys the sign rule is the parity. -/
theorem eq_parity_of_signRule (F : SpinFunctor) (S : ExtendedSpinSurface)
    (T : F.space S →ₗ[ℂ] F.space S) (hT : ∀ x, T (T x) = x)
    (hs : ∀ σ (h : SpinSurface.IsSum S S σ) (W : ExtendedSpinBordism ⟨_, σ⟩ ⟨_, σ⟩),
      W.IsMappingCylinder
          (ClosedOrientedManifold.sumComm S.toExtendedSurface.surface S.toExtendedSurface.surface)
          (ClosedOrientedManifold.preserves_sumComm S.toExtendedSurface.surface
            S.toExtendedSurface.surface) →
        ∀ (a b : ZMod 2) (x y : F.space S), x ∈ Module.End.involutionGrading T a →
          y ∈ Module.End.involutionGrading T b →
            F.map W (F.tensor S S σ h (x ⊗ₜ[ℂ] y)) =
              (-1 : ℂ) ^ (a.val * b.val) • F.tensor S S σ h (y ⊗ₜ[ℂ] x)) :
    T = F.parity S := by
  obtain ⟨σ, h⟩ := SpinSurface.IsSum.exists_isSum S S
  obtain ⟨W, hW, hb⟩ := F.map_braiding S S σ h σ h
  refine eq_of_signRule (F.parity_parity S) hT (τ := (F.tensor S S σ h).symm.toLinearMap ∘ₗ
    F.map W ∘ₗ (F.tensor S S σ h).toLinearMap) (fun a b x y hx hy => ?_) fun a b x y hx hy => ?_
  · exact (LinearEquiv.symm_apply_eq _).2 ((hb a b x y hx hy).trans (map_smul _ _ _).symm)
  · exact (LinearEquiv.symm_apply_eq _).2 ((hs σ h W hW a b x y hx hy).trans (map_smul _ _ _).symm)

/-! ### The spin flip -/

/-- **The spin flip** of a spin surface, the product cylinder with the two sheets over one end
exchanged, acts by an even involution that commutes with the maps of all spin bordisms. -/
theorem flip_laws (F : SpinFunctor) {S T : ExtendedSpinSurface} {C : ExtendedSpinBordism S S}
    (hC : C.IsCylinder) {D : ExtendedSpinBordism T T} (hD : D.IsCylinder)
    (W : ExtendedSpinBordism S T) (x : F.space S) :
    F.map C.flipIn (F.map C.flipIn x) = x ∧
      F.map C.flipIn (F.parity S x) = F.parity S (F.map C.flipIn x) ∧
        F.map W (F.map C.flipIn x) = F.map D.flipIn (F.map W x) :=
  ⟨LinearMap.congr_fun (F.map_flipIn_comp_self hC) x, F.map_parity _ x,
    LinearMap.congr_fun ((F.map_flipIn_eq_comp hC W).symm.trans (F.map_flipIn_eq_comp' hD W)) x⟩

/-- A vector made by a spin bordism from the empty surface is even and fixed by the spin flip. -/
theorem flip_map_empty (F : SpinFunctor) {S : ExtendedSpinSurface} {C : ExtendedSpinBordism S S}
    (hC : C.IsCylinder) (W : ExtendedSpinBordism ExtendedSpinSurface.empty S)
    (x : F.space ExtendedSpinSurface.empty) :
    F.parity S (F.map W x) = F.map W x ∧ F.map C.flipIn (F.map W x) = F.map W x := by
  refine ⟨by rw [← F.map_parity, F.parity_empty], ?_⟩
  have : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  have hs : ∀ a, signOn W.toExtendedBordismB.toBordismB.inFrames a = 1 := fun a =>
    signOn_of_notMem fun ⟨p, _⟩ => isEmptyElim p.1.1
  have hg : W.spin.gauge (signOn W.toExtendedBordismB.toBordismB.inFrames) = W.spin :=
    RigidSpinStructure.transport_injective (by
      rw [RigidSpinStructure.transport_gauge, funext hs]
      exact PathTransport.gauge_one _)
  have hW : W.flipIn = W := ExtendedSpinBordism.mk_congr hg
  exact (LinearMap.congr_fun (F.map_flipIn_eq_comp' hC W) x).symm.trans (by rw [hW])

/-! ### The numbers of products with the circle -/

/-- The opposite spin surface. -/
abbrev opposite (S : ExtendedSpinSurface) : ExtendedSpinSurface :=
  ⟨S.toExtendedSurface.reverse, reverseSpin S.spin⟩

variable {S : ExtendedSpinSurface}

/-- The bent cylinder from the empty surface. -/
theorem exists_coevaluation {σ} (k : SpinSurface.IsSum S (opposite S) σ) :
    ∃ W : ExtendedSpinBordism ExtendedSpinSurface.empty
      ⟨S.toExtendedSurface.sum (opposite S).toExtendedSurface, σ⟩,
      W.toExtendedBordismB = ⟨(cylinder S.toExtendedSurface.surface).bendIn, 0⟩ := by
  have : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  obtain ⟨q, hq⟩ := exists_isBentProduct S.spin
  refine ⟨⟨_, q, fun p _ _ => isEmptyElim p.1.1, ?_⟩, rfl⟩
  exact IsSpinRestriction.elimCollar
    ((cylinder S.toExtendedSurface.surface).bendIn.isLocalDiffeomorph_outCollar.contMDiff.of_le
      (by simp))
    (congrArg RigidSpinStructure.transport k.comap_inl_inr.1)
    (congrArg RigidSpinStructure.transport k.comap_inl_inr.2)
    hq.1.isSpinRestriction_outCollar hq.isSpinRestriction_inCollar

/-- The bent cylinder to the empty surface. -/
theorem exists_evaluation {σ} (k : SpinSurface.IsSum (opposite S) S σ) :
    ∃ W : ExtendedSpinBordism
      ⟨(opposite S).toExtendedSurface.sum S.toExtendedSurface, σ⟩ ExtendedSpinSurface.empty,
      W.toExtendedBordismB = ⟨(cylinder S.toExtendedSurface.surface).bendOut, 0⟩ := by
  have : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  obtain ⟨q, hq⟩ := exists_isBentProduct S.spin
  refine ⟨⟨_, q, ?_, fun p _ _ => isEmptyElim p.1.1⟩, rfl⟩
  exact IsSpinRestriction.elimCollar
    ((cylinder S.toExtendedSurface.surface).bendOut.isLocalDiffeomorph_inCollar.contMDiff.of_le
      (by simp))
    (congrArg RigidSpinStructure.transport k.comap_inl_inr.1)
    (congrArg RigidSpinStructure.transport k.comap_inl_inr.2)
    hq.isSpinRestriction_outCollar hq.1.isSpinRestriction_inCollar

open ClosedOrientedManifold in
/-- **The zigzag** of the two bent cylinders over a connected surface is the identity or the spin
flip, up to a nonzero scalar. -/
theorem exists_zigzag [ConnectedSpace S.toExtendedSurface.surface.carrier] {σ₁ σ₂}
    (k₁ : SpinSurface.IsSum (opposite S) S σ₁) (k₂ : SpinSurface.IsSum S (opposite S) σ₂)
    {ev : ExtendedSpinBordism ⟨(opposite S).toExtendedSurface.sum S.toExtendedSurface, σ₁⟩
      ExtendedSpinSurface.empty}
    (hev : ev.toExtendedBordismB = ⟨(cylinder S.toExtendedSurface.surface).bendOut, 0⟩)
    {coev : ExtendedSpinBordism ExtendedSpinSurface.empty
      ⟨S.toExtendedSurface.sum (opposite S).toExtendedSurface, σ₂⟩}
    (hcoev : coev.toExtendedBordismB = ⟨(cylinder S.toExtendedSurface.surface).bendIn, 0⟩)
    {F : Finset (Z.space S × Z.space (opposite S))}
    (hF : Z.map coev (Z.unit.symm 1) = Z.tensor S (opposite S) σ₂ k₂ (∑ i ∈ F, i.1 ⊗ₜ[ℂ] i.2))
    {C : ExtendedSpinBordism S S} (hC : C.IsCylinder)
    {E : SpinBordism SpinSurface.empty SpinSurface.empty}
    (hE : (ExtendedSpinBordism.ofSpinBordism (S := ExtendedSpinSurface.empty)
      (T := ExtendedSpinSurface.empty) E 0).IsCylinder) :
    ∃ n : ℤ, ∃ J : Z.space S →ₗ[ℂ] Z.space S, (J = LinearMap.id ∨ J = Z.map C.flipIn) ∧
      ∀ x, ∑ i ∈ F, Z.unit (Z.map ev (Z.tensor (opposite S) S σ₁ k₁ (i.2 ⊗ₜ[ℂ] x))) • i.1 =
        Z.closedValue E n • J x := by
  obtain ⟨σa, ka⟩ := SpinSurface.IsSum.exists_isSum ExtendedSpinSurface.empty S
  obtain ⟨σb, kb⟩ := SpinSurface.IsSum.exists_isSum
    (⟨S.toExtendedSurface.sum (opposite S).toExtendedSurface, σ₂⟩ : ExtendedSpinSurface) S
  obtain ⟨σc, kc⟩ := SpinSurface.IsSum.exists_isSum S
    (⟨(opposite S).toExtendedSurface.sum S.toExtendedSurface, σ₁⟩ : ExtendedSpinSurface)
  obtain ⟨σd, kd⟩ := SpinSurface.IsSum.exists_isSum S ExtendedSpinSurface.empty
  obtain ⟨α, hα, hα'⟩ := Z.map_associator S (opposite S) S σ₂ k₂ σ₁ k₁ σb kb σc kc
  obtain ⟨ρ, hρ, hρ'⟩ := Z.map_rightUnitor S σd kd
  obtain ⟨lam, hl, hl'⟩ := Z.map_leftUnitor S σa ka
  obtain ⟨q₁, in₁, out₁, l₁, r₁⟩ := FurtherTheory.SpinWeight.exists_sum coev C ka kb
  obtain ⟨q₂, in₂, out₂, l₂, r₂⟩ := FurtherTheory.SpinWeight.exists_sum C ev kc kd
  let Y₁ : ExtendedSpinBordism ⟨_, σa⟩ ⟨_, σb⟩ :=
    ⟨coev.toExtendedBordismB.sum C.toExtendedBordismB, q₁, in₁, out₁⟩
  let Y₂ : ExtendedSpinBordism ⟨_, σc⟩ ⟨_, σd⟩ :=
    ⟨C.toExtendedBordismB.sum ev.toExtendedBordismB, q₂, in₂, out₂⟩
  obtain ⟨X₁, hX₁, h₁⟩ := Z.exists_comp α Y₂
  obtain ⟨X₂, hX₂, h₂⟩ := Z.exists_comp Y₁ X₁
  obtain ⟨X₃, hX₃, h₃⟩ := Z.exists_comp X₂ ρ
  have hC' := SpinBordismSanity.toBordismB_eq_of_isCylinder hC
  have hcl : Hom.mk X₃.toExtendedBordismB.toBordismB =
      Hom.ofDiffeo (emptySum S.toExtendedSurface.surface)
        (preserves_emptySum S.toExtendedSurface.surface) := by
    have eα : Hom.mk α.toExtendedBordismB.toBordismB =
        Hom.ofDiffeo (sumAssoc S.toExtendedSurface.surface S.toExtendedSurface.surface.reverse
          S.toExtendedSurface.surface) (preserves_sumAssoc S.toExtendedSurface.surface
            S.toExtendedSurface.surface.reverse S.toExtendedSurface.surface) := by
      obtain ⟨q, h₀, h₁, -, rfl⟩ := hα
      exact ExtendedTQFTB.mk_mappingCylinder_toBordismB _
    have eρ : Hom.mk ρ.toExtendedBordismB.toBordismB =
        Hom.ofDiffeo (sumEmpty S.toExtendedSurface.surface)
          (preserves_sumEmpty S.toExtendedSurface.surface) := by
      obtain ⟨q, h₀, h₁, -, rfl⟩ := hρ
      exact ExtendedTQFTB.mk_mappingCylinder_toBordismB _
    have e₁ : Y₁.toExtendedBordismB.toBordismB =
        (cylinder S.toExtendedSurface.surface).bendIn.sum (cylinder S.toExtendedSurface.surface) :=
      congrArg₂ BordismB.sum (congrArg ExtendedBordismB.toBordismB hcoev) hC'
    have e₂ : Y₂.toExtendedBordismB.toBordismB =
        (cylinder S.toExtendedSurface.surface).sum (cylinder S.toExtendedSurface.surface).bendOut :=
      congrArg₂ BordismB.sum hC' (congrArg ExtendedBordismB.toBordismB hev)
    rw [hX₃, hX₂, hX₁, eα, eρ, e₁, e₂]
    refine (congrArg (fun φ => Hom.comp φ _) (Hom.zigzag S.toExtendedSurface.surface)).trans ?_
    rw [Hom.comp_assoc]
    refine Eq.trans (congrArg _ ?_) (Hom.comp_id _)
    exact (isoOfDiffeo (sumEmpty S.toExtendedSurface.surface)
      (preserves_sumEmpty S.toExtendedSurface.surface)).inv_hom_id
  have hlam : lam.toExtendedBordismB.weight = 0 ∧ Hom.mk lam.toExtendedBordismB.toBordismB =
      Hom.ofDiffeo (emptySum S.toExtendedSurface.surface)
        (preserves_emptySum S.toExtendedSurface.surface) := by
    obtain ⟨q, h₀, h₁, -, rfl⟩ := hl
    exact ⟨rfl, ExtendedTQFTB.mk_mappingCylinder_toBordismB _⟩
  have hX := map_ofSpinBordism_add Z hE X₃.toSpinBordism 0 X₃.toExtendedBordismB.weight
  rw [zero_add] at hX
  have : ConnectedSpace (ExtendedSpinSurface.empty.toExtendedSurface.sum
      S.toExtendedSurface).surface.carrier :=
    (emptySum S.toExtendedSurface.surface).symm.toHomeomorph.surjective.connectedSpace
      (emptySum S.toExtendedSurface.surface).symm.continuous
  have hJ : ∃ J : Z.space S →ₗ[ℂ] Z.space S, (J = LinearMap.id ∨ J = Z.map C.flipIn) ∧
      Z.map (ExtendedSpinBordism.ofSpinBordism X₃.toSpinBordism 0) = J ∘ₗ Z.map lam := by
    rcases Z.map_eq_or_eq_flipIn_comp (W := ExtendedSpinBordism.ofSpinBordism X₃.toSpinBordism 0)
      hcl hlam.2 hlam.1.symm hC with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  obtain ⟨J, hJ, hJ'⟩ := hJ
  refine ⟨X₃.toExtendedBordismB.weight, J, hJ, fun x => ?_⟩
  have hid : ∀ v, Z.map C v = v := LinearMap.congr_fun (map_of_isCylinder Z hC)
  have e₁ : ∀ x, Z.map Y₁ (Z.tensor _ S σa ka (Z.unit.symm 1 ⊗ₜ[ℂ] x)) =
      Z.tensor _ S σb kb (Z.tensor S (opposite S) σ₂ k₂ (∑ i ∈ F, i.1 ⊗ₜ[ℂ] i.2) ⊗ₜ[ℂ] x) := fun x => by
    rw [← hF]
    refine (Z.map_sum coev C σa ka σb kb q₁ in₁ out₁ l₁ r₁ _ x).trans ?_
    rw [hid]
  have e₂ : ∀ x y, Z.map Y₂ (Z.tensor S _ σc kc (x ⊗ₜ[ℂ] y)) =
      Z.tensor S _ σd kd (x ⊗ₜ[ℂ] Z.map ev y) := fun x y => by
    refine (Z.map_sum C ev σc kc σd kd q₂ in₂ out₂ l₂ r₂ x y).trans ?_
    rw [hid]
  have e₃ : Z.map X₃ (Z.tensor _ S σa ka (Z.unit.symm 1 ⊗ₜ[ℂ] x)) =
      ∑ i ∈ F, Z.unit (Z.map ev (Z.tensor (opposite S) S σ₁ k₁ (i.2 ⊗ₜ[ℂ] x))) • i.1 := by
    rw [h₃, h₂, h₁]
    simp only [LinearMap.comp_apply]
    rw [e₁, map_sum, TensorProduct.sum_tmul, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hα', e₂, hρ']
  rw [← e₃]
  refine (hX _).trans (congrArg _ ?_)
  rw [hJ', LinearMap.comp_apply, hl', LinearEquiv.apply_symm_apply, one_smul]

/-- The value of the two bent cylinders with their ends exchanged: the sign rule puts the parity. -/
theorem evaluation_exchange {σ₁ σ₂}
    (k₁ : SpinSurface.IsSum (opposite S) S σ₁) (k₂ : SpinSurface.IsSum S (opposite S) σ₂)
    (ev : ExtendedSpinBordism ⟨(opposite S).toExtendedSurface.sum S.toExtendedSurface, σ₁⟩
      ExtendedSpinSurface.empty)
    {τ : ExtendedSpinBordism ⟨S.toExtendedSurface.sum (opposite S).toExtendedSurface, σ₂⟩
      ⟨(opposite S).toExtendedSurface.sum S.toExtendedSurface, σ₁⟩}
    (hτ : ∀ (a b : ZMod 2) (x : Z.space S) (y : Z.space (opposite S)),
      x ∈ Module.End.involutionGrading (Z.parity S) a →
      y ∈ Module.End.involutionGrading (Z.parity (opposite S)) b →
        Z.map τ (Z.tensor S (opposite S) σ₂ k₂ (x ⊗ₜ[ℂ] y)) =
          (-1 : ℂ) ^ (a.val * b.val) • Z.tensor (opposite S) S σ₁ k₁ (y ⊗ₜ[ℂ] x))
    (x : Z.space S) (y : Z.space (opposite S)) :
    Z.unit (Z.map ev (Z.map τ (Z.tensor S (opposite S) σ₂ k₂ (x ⊗ₜ[ℂ] y)))) =
      Z.unit (Z.map ev (Z.tensor (opposite S) S σ₁ k₁ (y ⊗ₜ[ℂ] Z.parity S x))) := by
  have h := exchange_eq_of_signRule (Z.parity_parity S) (Z.parity_parity (opposite S))
    (τ := (Z.tensor (opposite S) S σ₁ k₁).symm.toLinearMap ∘ₗ Z.map τ ∘ₗ
      (Z.tensor S (opposite S) σ₂ k₂).toLinearMap)
    (fun a b x y hx hy => (LinearEquiv.symm_apply_eq _).2
      ((hτ a b x y hx hy).trans (map_smul _ _ _).symm)) x y
  let f := Z.unit.toLinearMap ∘ₗ Z.map ev ∘ₗ (Z.tensor (opposite S) S σ₁ k₁).toLinearMap
  have hf : ∀ y x, f (Z.parity (opposite S) y ⊗ₜ[ℂ] Z.parity S x) = f (y ⊗ₜ[ℂ] x) := fun y x => by
    show Z.unit (Z.map ev (Z.tensor _ S σ₁ k₁ _)) = Z.unit (Z.map ev (Z.tensor _ S σ₁ k₁ _))
    rw [Z.tensor_parity, Z.map_parity, Z.parity_empty]
  have e := congrArg f h
  have e' : f ((Z.tensor (opposite S) S σ₁ k₁).symm (Z.map τ (Z.tensor S (opposite S) σ₂ k₂
      (x ⊗ₜ[ℂ] y)))) = Z.unit (Z.map ev (Z.map τ (Z.tensor S (opposite S) σ₂ k₂ (x ⊗ₜ[ℂ] y)))) :=
    congrArg (fun v => Z.unit (Z.map ev v)) (LinearEquiv.apply_symm_apply _ _)
  simp only [map_smul, map_sub, TensorProduct.sub_tmul, TensorProduct.tmul_sub] at e
  have h₁ := hf y x
  have h₂ := hf y (Z.parity S x)
  rw [Z.parity_parity] at h₂
  have e₂ : (2 : ℂ) * f ((Z.tensor (opposite S) S σ₁ k₁).symm (Z.map τ (Z.tensor S (opposite S) σ₂ k₂
      (x ⊗ₜ[ℂ] y)))) = 2 * f (y ⊗ₜ[ℂ] Z.parity S x) := by
    refine e.trans ?_
    rw [h₁, h₂]
    simp only [smul_eq_mul]
    ring
  rw [← e']
  exact mul_left_cancel₀ two_ne_zero e₂

open ClosedOrientedManifold CategoryTheory MonoidalCategory in
/-- **Closed-up cylinders.**  A cylinder over `S` with any spin structure, its ends joined, is a spin
structure on `S × S¹`; its number is the trace of its map after the zigzag, with the sign rule. -/
theorem exists_closedValue_eq_sum {σ₁ σ₂}
    (k₁ : SpinSurface.IsSum (opposite S) S σ₁) (k₂ : SpinSurface.IsSum S (opposite S) σ₂)
    {ev : ExtendedSpinBordism ⟨(opposite S).toExtendedSurface.sum S.toExtendedSurface, σ₁⟩
      ExtendedSpinSurface.empty}
    (hev : ev.toExtendedBordismB = ⟨(cylinder S.toExtendedSurface.surface).bendOut, 0⟩)
    {coev : ExtendedSpinBordism ExtendedSpinSurface.empty
      ⟨S.toExtendedSurface.sum (opposite S).toExtendedSurface, σ₂⟩}
    (hcoev : coev.toExtendedBordismB = ⟨(cylinder S.toExtendedSurface.surface).bendIn, 0⟩)
    {F : Finset (Z.space S × Z.space (opposite S))}
    (hF : Z.map coev (Z.unit.symm 1) = Z.tensor S (opposite S) σ₂ k₂ (∑ i ∈ F, i.1 ⊗ₜ[ℂ] i.2))
    {A : ExtendedSpinBordism S S}
    (hA : A.toExtendedBordismB.toBordismB = cylinder S.toExtendedSurface.surface) :
    ∃ (X : SpinBordism SpinSurface.empty SpinSurface.empty) (n : ℤ),
      Nonempty (X.toBordismB.carrier ≃ₜ S.toExtendedSurface.surface.carrier × Circle) ∧
        Z.closedValue X n = ∑ i ∈ F, Z.unit (Z.map ev (Z.tensor (opposite S) S σ₁ k₁
          (i.2 ⊗ₜ[ℂ] Z.parity S (Z.map A i.1)))) := by
  obtain ⟨Co, hCo⟩ := ExtendedSpinBordism.exists_isCylinder (opposite S)
  obtain ⟨τ, hτ, hτ'⟩ := Z.map_braiding S (opposite S) σ₂ k₂ σ₁ k₁
  obtain ⟨q, in₁, out₁, l₁, r₁⟩ := FurtherTheory.SpinWeight.exists_sum A Co k₂ k₂
  let Y : ExtendedSpinBordism ⟨_, σ₂⟩ ⟨_, σ₂⟩ :=
    ⟨A.toExtendedBordismB.sum Co.toExtendedBordismB, q, in₁, out₁⟩
  obtain ⟨X₁, hX₁, h₁⟩ := Z.exists_comp τ ev
  obtain ⟨X₂, hX₂, h₂⟩ := Z.exists_comp Y X₁
  obtain ⟨X₃, hX₃, h₃⟩ := Z.exists_comp coev X₂
  let M := S.toExtendedSurface.surface
  obtain ⟨X₀, j₁, j₂, hj⟩ := exists_isGluing (cylinder M).bendIn
    ((cylinder M).bendOut.relabelIn (sumComm M M.reverse) (preserves_sumComm M M.reverse))
  have hcl : Hom.mk X₃.toExtendedBordismB.toBordismB = Hom.mk X₀ := by
    have eτ : Hom.mk τ.toExtendedBordismB.toBordismB =
        Hom.ofDiffeo (sumComm M M.reverse) (preserves_sumComm M M.reverse) := by
      obtain ⟨q, h₀, h₁, -, rfl⟩ := hτ
      exact ExtendedTQFTB.mk_mappingCylinder_toBordismB _
    have eY : Hom.mk Y.toExtendedBordismB.toBordismB =
        (𝟙 (M ⊗ M.reverse) : M ⊗ M.reverse ⟶ _) := by
      have e : Y.toExtendedBordismB.toBordismB = (cylinder M).sum (cylinder M.reverse) :=
        congrArg₂ BordismB.sum hA (SpinBordismSanity.toBordismB_eq_of_isCylinder hCo)
      exact (congrArg Hom.mk e).trans
        ((Hom.mk_tensor_mk _ _).symm.trans (id_tensorHom_id M M.reverse))
    rw [hX₃, hX₂, hX₁, eτ, eY, hcoev, hev]
    refine Eq.trans ?_ (Hom.mk_comp_mk_eq_of_isGluing hj)
    exact congrArg _ ((Hom.id_comp _).trans (Hom.ofDiffeo_comp_mk _ _ _))
  obtain ⟨ψ, -, -, -⟩ := Hom.mk_eq_mk_iff.1 hcl
  obtain ⟨φ⟩ := nonempty_homeomorph_prod_circle_of_isGluing_bentCylinder hj
  refine ⟨X₃.toSpinBordism, X₃.toExtendedBordismB.weight, ⟨ψ.toHomeomorph.trans φ⟩, ?_⟩
  show Z.unit (Z.map X₃ (Z.unit.symm 1)) = _
  have hid : ∀ v, Z.map Co v = v := LinearMap.congr_fun (map_of_isCylinder Z hCo)
  have e₁ : ∀ x y, Z.map Y (Z.tensor S (opposite S) σ₂ k₂ (x ⊗ₜ[ℂ] y)) =
      Z.tensor S (opposite S) σ₂ k₂ (Z.map A x ⊗ₜ[ℂ] y) := fun x y => by
    refine (Z.map_sum A Co σ₂ k₂ σ₂ k₂ q in₁ out₁ l₁ r₁ x y).trans ?_
    rw [hid]
  rw [h₃, h₂, h₁]
  simp only [LinearMap.comp_apply]
  rw [hF, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e₁]
  exact evaluation_exchange Z k₁ k₂ ev hτ' _ _

/-- For a connected spin surface `S`, one spin structure on `S × S¹` has the trace of the parity as its
number, a second one the trace of the spin flip after the parity. -/
theorem exists_closedValue_eq_trace [ConnectedSpace S.toExtendedSurface.surface.carrier]
    {C : ExtendedSpinBordism S S} (hC : C.IsCylinder) (T : Z.space S →ₗ[ℂ] Z.space S)
    (hT : T = LinearMap.id ∨ T = Z.map C.flipIn) :
    ∃ (X : SpinBordism SpinSurface.empty SpinSurface.empty) (n : ℤ),
      Nonempty (X.toBordismB.carrier ≃ₜ S.toExtendedSurface.surface.carrier × Circle) ∧
        Z.closedValue X n = LinearMap.trace ℂ _ (Z.parity S ∘ₗ T) := by
  have := Z.finiteDimensional S
  obtain ⟨σ₁, k₁⟩ := SpinSurface.IsSum.exists_isSum (opposite S) S
  obtain ⟨σ₂, k₂⟩ := SpinSurface.IsSum.exists_isSum S (opposite S)
  obtain ⟨ev, hev⟩ := exists_evaluation k₁
  obtain ⟨coev, hcoev⟩ := exists_coevaluation k₂
  obtain ⟨E, hE⟩ := exists_emptyCylinder
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset
    ((Z.tensor S (opposite S) σ₂ k₂).symm (Z.map coev (Z.unit.symm 1)))
  rw [LinearEquiv.symm_apply_eq] at hF
  obtain ⟨n, J, hJ, hz⟩ := exists_zigzag Z k₁ k₂ hev hcoev hF hC hE
  have hC' := SpinBordismSanity.toBordismB_eq_of_isCylinder hC
  -- a cylinder that makes up for the zigzag
  obtain ⟨B, hB, hBJ⟩ : ∃ B : ExtendedSpinBordism S S,
      B.toExtendedBordismB.toBordismB = cylinder S.toExtendedSurface.surface ∧
        Z.map B ∘ₗ J = T := by
    have hid := map_of_isCylinder Z hC
    have hflip := Z.map_flipIn_comp_self hC
    rcases hJ with rfl | rfl <;> rcases hT with rfl | rfl
    · exact ⟨C, hC', hid⟩
    · exact ⟨C.flipIn, hC', rfl⟩
    · exact ⟨C.flipIn, hC', hflip⟩
    · exact ⟨C, hC', by rw [hid, LinearMap.id_comp]⟩
  let A := ExtendedSpinBordism.ofSpinBordism B.toSpinBordism (B.toExtendedBordismB.weight + -n)
  have hA := map_ofSpinBordism_add Z hE B.toSpinBordism B.toExtendedBordismB.weight (-n)
  obtain ⟨X, m, hX, hX'⟩ := exists_closedValue_eq_sum Z k₁ k₂ hev hcoev hF (A := A) hB
  refine ⟨X, m, hX, hX'.trans ?_⟩
  have hn : Z.closedValue E (-n) * Z.closedValue E n = 1 := by
    have h := closedValue_emptyCylinder Z hE
    rw [(h (-n)).2, (h n).2, ← zpow_add₀ (h 0).1, neg_add_cancel, zpow_zero]
  let β : Z.space S × Z.space (opposite S) → Dual ℂ (Z.space S) := fun i =>
    Z.unit.toLinearMap ∘ₗ Z.map ev ∘ₗ (Z.tensor (opposite S) S σ₁ k₁).toLinearMap ∘ₗ
      TensorProduct.mk ℂ _ _ i.2
  have hβ : Z.parity S ∘ₗ T = ∑ i ∈ F, (β i).smulRight (Z.parity S (Z.map A i.1)) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply, ← hBJ]
    have e : ∑ i ∈ F, (β i).smulRight (Z.parity S (Z.map A i.1)) x =
        Z.parity S (Z.map A (∑ i ∈ F, β i x • i.1)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, map_smul]
        rfl
    rw [e, show ∑ i ∈ F, β i x • i.1 = _ from hz x, hA, map_smul (Z.map _), smul_smul, hn, one_smul]
    rfl
  rw [hβ, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (LinearMap.trace_smulRight (β i) (Z.parity S (Z.map A i.1))).symm

/-- An involution whose trace is the dimension is the identity. -/
theorem eq_of_trace_eq_finrank {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {P : V →ₗ[ℂ] V} (hP : ∀ x, P (P x) = x) (h : LinearMap.trace ℂ V P = finrank ℂ V) (x : V) :
    P x = x := by
  have h₁ := (finrank_involutionGrading hP).2
  rw [h, sub_self, mul_eq_zero, Nat.cast_eq_zero, Submodule.finrank_eq_zero] at h₁
  have h₂ : x - P x ∈ Module.End.involutionGrading P 1 := by
    simp [Module.End.involutionGrading, hP, ZMod.val_one]
  rw [h₁.resolve_left two_ne_zero, Submodule.mem_bot, sub_eq_zero] at h₂
  exact h₂.symm

/-- **The numbers of closed manifolds see the grading**: for a connected spin surface `S`, a spin
structure on `S × S¹` has the dimension of the even part minus that of the odd part as its number. -/
theorem exists_closedValue_eq_finrank_sub (S : ExtendedSpinSurface)
    [ConnectedSpace S.toExtendedSurface.surface.carrier] :
    ∃ (X : SpinBordism SpinSurface.empty SpinSurface.empty) (n : ℤ),
      Nonempty (X.toBordismB.carrier ≃ₜ S.toExtendedSurface.surface.carrier × Circle) ∧
        Z.closedValue X n = finrank ℂ (Module.End.involutionGrading (Z.parity S) 0) -
          finrank ℂ (Module.End.involutionGrading (Z.parity S) 1) := by
  have := Z.finiteDimensional S
  obtain ⟨C, hC⟩ := ExtendedSpinBordism.exists_isCylinder S
  obtain ⟨X, n, hX, h⟩ := exists_closedValue_eq_trace Z hC LinearMap.id (Or.inl rfl)
  refine ⟨X, n, hX, h.trans ?_⟩
  obtain ⟨h₀, h₁⟩ := finrank_involutionGrading (Z.parity_parity S)
  rw [LinearMap.comp_id]
  linear_combination (h₁ - h₀) / 2

/-- In the theory of cohomology the even and the odd part of the space of a connected surface have one
dimension. -/
theorem finrank_even_eq_finrank_odd_cohomology (S : ExtendedSpinSurface)
    [ConnectedSpace S.toExtendedSurface.surface.carrier] :
    finrank ℂ (Module.End.involutionGrading (cohomology.parity S) 0) =
      finrank ℂ (Module.End.involutionGrading (cohomology.parity S) 1) := by
  obtain ⟨X, n, ⟨e⟩, h⟩ := exists_closedValue_eq_finrank_sub cohomology S
  have : Nonempty X.toBordismB.carrier := e.toEquiv.nonempty
  rw [closedValue_cohomology, eq_comm, sub_eq_zero] at h
  exact_mod_cast h

/-- **Spin and statistics**: for a connected spin surface `S`, a second spin structure on `S × S¹` has
the trace of the spin flip after the parity as its number, and the spin flip acts as the parity exactly
if this is the dimension of the whole space. -/
theorem exists_flip_eq_parity_iff {S : ExtendedSpinSurface}
    [ConnectedSpace S.toExtendedSurface.surface.carrier] {C : ExtendedSpinBordism S S}
    (hC : C.IsCylinder) :
    ∃ (X : SpinBordism SpinSurface.empty SpinSurface.empty) (n : ℤ),
      Nonempty (X.toBordismB.carrier ≃ₜ S.toExtendedSurface.surface.carrier × Circle) ∧
        Z.closedValue X n = LinearMap.trace ℂ _ (Z.parity S ∘ₗ Z.map C.flipIn) ∧
          (Z.map C.flipIn = Z.parity S ↔ Z.closedValue X n = finrank ℂ (Z.space S)) := by
  have := Z.finiteDimensional S
  obtain ⟨X, n, hX, h⟩ := exists_closedValue_eq_trace Z hC _ (Or.inr rfl)
  refine ⟨X, n, hX, h, ?_⟩
  have hf : ∀ x, Z.map C.flipIn (Z.map C.flipIn x) = x :=
    LinearMap.congr_fun (Z.map_flipIn_comp_self hC)
  have hP : ∀ x, (Z.parity S ∘ₗ Z.map C.flipIn) ((Z.parity S ∘ₗ Z.map C.flipIn) x) = x :=
    fun x => by
      simp only [LinearMap.comp_apply]
      rw [Z.map_parity, Z.parity_parity, hf]
  rw [h]
  constructor
  · intro e
    rw [e, show Z.parity S ∘ₗ Z.parity S = LinearMap.id from LinearMap.ext (Z.parity_parity S),
      LinearMap.trace_id]
  · refine fun e => LinearMap.ext fun x => ?_
    rw [← Z.parity_parity S (Z.map C.flipIn x)]
    exact congrArg _ (eq_of_trace_eq_finrank hP e x)

/-! ### What is not a theory -/

/-- Planes on all surfaces carry no functor: the empty surface has a line. -/
theorem not_forall_finrank_eq_two (F : SpinFunctor) :
    ¬ ∀ S : ExtendedSpinSurface, finrank ℂ (F.space S) = 2 := fun h => by
  have := (h ExtendedSpinSurface.empty).symm.trans (F.unit.finrank_eq.trans (finrank_self ℂ))
  omega

/-- Zero spaces on all surfaces carry no functor. -/
theorem not_forall_subsingleton (F : SpinFunctor) :
    ¬ ∀ S : ExtendedSpinSurface, Subsingleton (F.space S) := fun h =>
  one_ne_zero (α := ℂ) ((F.unit.toEquiv.subsingleton_congr.1 (h _)).elim 1 0)

/-- Planes on all surfaces make no theory. -/
theorem not_exists_theory_finrank_eq_two :
    ¬ ∃ Z : SpinExtendedTQFT, ∀ S : ExtendedSpinSurface, finrank ℂ (Z.space S) = 2 :=
  fun ⟨Z, h⟩ => not_forall_finrank_eq_two Z.toSpinFunctor h

/-- A surface and its sum with itself cannot both have planes. -/
theorem not_exists_theory_finrank_sum_eq (S : ExtendedSpinSurface) :
    ¬ ∃ Z : SpinExtendedTQFT, finrank ℂ (Z.space S) = 2 ∧
      ∀ σ, SpinSurface.IsSum S S σ →
        finrank ℂ (Z.space ⟨S.toExtendedSurface.sum S.toExtendedSurface, σ⟩) = 2 := by
  rintro ⟨Z, h, h'⟩
  obtain ⟨σ, hσ, hd⟩ := finrank_sum Z S S
  rw [h, h' σ hσ] at hd
  omega

/-- The number zero on every closed bordism makes no theory: the empty cylinder has number
one. -/
theorem not_exists_theory_closedValue_eq_zero :
    ¬ ∃ Z : SpinExtendedTQFT, ∀ X n, Z.closedValue X n = 0 := by
  rintro ⟨Z, h⟩
  obtain ⟨X, hX⟩ := ExtendedSpinBordism.exists_isCylinder ExtendedSpinSurface.empty
  exact one_ne_zero ((closedValue_eq_one_of_isCylinder Z hX).symm.trans (h X.toSpinBordism _))

/-- Plain flips with an odd vector make no theory: a space whose self-flips fix every `x ⊗ x` has
no odd vector but zero. -/
theorem not_exists_theory_odd_of_flip (S : ExtendedSpinSurface) :
    ¬ ∃ (Z : SpinExtendedTQFT) (x : Z.space S), x ≠ 0 ∧ Z.parity S x = -x ∧
      ∀ σ (h : SpinSurface.IsSum S S σ) (W : ExtendedSpinBordism ⟨_, σ⟩ ⟨_, σ⟩),
        W.IsMappingCylinder
            (ClosedOrientedManifold.sumComm S.toExtendedSurface.surface S.toExtendedSurface.surface)
            (ClosedOrientedManifold.preserves_sumComm S.toExtendedSurface.surface
              S.toExtendedSurface.surface) →
          ∀ y : Z.space S, Z.map W (Z.tensor S S σ h (y ⊗ₜ[ℂ] y)) =
            Z.tensor S S σ h (y ⊗ₜ[ℂ] y) := by
  rintro ⟨Z, x, hx, hodd, hflip⟩
  have h2 : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 ((parity_eq_id_of_flip Z.toSpinFunctor S hflip x).symm.trans hodd)
  exact hx ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

end BordismB.SpinExtendedTQFTSanity

end
