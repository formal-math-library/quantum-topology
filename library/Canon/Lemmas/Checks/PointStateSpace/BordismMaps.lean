/-
The maps of extended bordisms, mapping class operators and the lattice of connected manifolds.
-/
import Canon.Lemmas.WRT.EmptyExtendedValue
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.EmptyFilling
import Canon.Lemmas.WRT.PointStateSpace.MappingClassAction
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# The maps of extended bordisms

An extended bordism `N` from `S` to `S'` acts by sending the vector of a 3-manifold with boundary
`S` to that of its gluing with `N`.  The extended mapping class group consists of the extended
bordisms that are cylinders over `S` up to the identification of one end: its operators are the
maps of these bordisms.  The map of a connected bordism between nonempty surfaces keeps the
lattices spanned by the vectors of the connected 3-manifolds.

## Main definitions

* `Checks.PointVectors.IsBordismMap p A N T`: the map `T` is that of the extended bordism `N`.

## Main results

* `Checks.PointVectors.isMappingClassOperator_iff`,
  `Checks.PointVectors.isQuantumRepresentation_iff`: operators of mapping classes as such maps.
* `Checks.PointVectors.IsBordismMap.apply_mem_connectedLattice`: the lattices.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ClosedOrientedManifold Set WRT WRT.PointStateSpace

noncomputable section

namespace Checks.PointVectors

variable {p : ℕ} {A : ℂˣ} {S S' : ExtendedSurface}

variable (p A) in
/-- The linear map `T` sends the vector of every 3-manifold `M` with boundary `S` and a framed
link to the vector of every gluing of `M` and the extended bordism `N`, with the same link. -/
def IsBordismMap (N : ExtendedBordismB S S')
    (T : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S')) : Prop :=
  ∀ (F : PointFilling (BandedPoints.empty S)) (X : ExtendedBordismB F.1.1 S')
    (LX : Set X.toBordismB.carrier)
    (hLX : (BandedPoints.empty S').IsTangle X.toBordismB.outCollar LX)
    (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : N.toBordismB.carrier → X.toBordismB.carrier),
    F.2.1.IsGluing N X j₁ j₂ → LX = j₁ '' F.2.2.1 →
      T (mk p A F) = mk p A (⟨F.1, X, LX, hLX⟩ : PointFilling (BandedPoints.empty S'))

/-- Without banded points there are no slid strands. -/
theorem slidStrands_empty (f : S.surface.carrier → S.surface.carrier) :
    (BandedPoints.empty S).slidStrands f = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => Fin.elim0 i

/-- Replacing an extended bordism by an equivalent one of the same weight does not change its
gluings. -/
theorem exists_isGluing_of_equiv {E : ExtendedSurface} {M : ExtendedBordismB E S}
    {N N' : ExtendedBordismB S S'} {X : ExtendedBordismB E S'}
    {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : N.toBordismB.carrier → X.toBordismB.carrier} (h : M.IsGluing N X j₁ j₂)
    (hN : N.toBordismB.Equiv N'.toBordismB) (hw : N.weight = N'.weight) :
    ∃ j₂' : N'.toBordismB.carrier → X.toBordismB.carrier, M.IsGluing N' X j₁ j₂' := by
  obtain ⟨hg, β, hβ, hX⟩ := h
  obtain ⟨φ, hφ, hin, hout⟩ := hN
  have hpull : N.toBordismB.pullLagrangian S'.lagrangian =
      N'.toBordismB.pullLagrangian S'.lagrangian :=
    CGP.IsBordismEquiv.pullLagrangian_eq ⟨hφ, hin, hout⟩ _
  refine ⟨j₂ ∘ φ.symm, hg.of_equiv_source (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
    φ hφ hin hout, β, hβ, ?_⟩
  rw [hX, hw, hpull]

/-- **The operators of mapping classes are the maps of the cylinders.**  An extended bordism which
is the cylinder over the surface, up to the identification of one end by `f`, acts as the operator
of `f` with its weight. -/
theorem isMappingClassOperator_iff {N : ExtendedBordismB S S}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : S.surface.orientation.Preserves S.surface.orientation f}
    (hN : N.toBordismB.Equiv (ExtendedBordismB.mappingCylinder f hf).toBordismB)
    {T : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)} :
    IsMappingClassOperator p A (BandedPoints.empty S) f hf N.weight T ↔ IsBordismMap p A N T := by
  constructor
  · rintro ⟨-, h⟩ F X LX hLX j₁ j₂ hX hset
    obtain ⟨j₂', hX'⟩ := exists_isGluing_of_equiv
      (N' := { ExtendedBordismB.mappingCylinder f hf with weight := N.weight }) hX hN rfl
    have he : j₂' '' (BandedPoints.empty S).slidStrands f = ∅ :=
      (congrArg (j₂' '' ·) (slidStrands_empty f)).trans (image_empty j₂')
    exact h F X LX hLX j₁ j₂' hX' (hset.trans
      ((congrArg (j₁ '' F.2.2.1 ∪ ·) he).trans (union_empty _)).symm)
  · refine fun h => ⟨⟨Equiv.refl _, fun i => i.elim0, fun i => i.elim0⟩,
      fun F X LX hLX j₁ j₂ hX hset => ?_⟩
    obtain ⟨j₂', hX'⟩ := exists_isGluing_of_equiv (N' := N) hX hN.symm rfl
    exact h F X LX hLX j₁ j₂' hX' (by rw [hset, slidStrands_empty, image_empty, union_empty])

/-- **The quantum representation is the action of the extended bordisms which are cylinders** over
the surface up to the identification of one end. -/
theorem isQuantumRepresentation_iff
    {ρ : S.extendedMappingClassGroup →* (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S))} :
    IsQuantumRepresentation p A S ρ ↔
      ∀ (f : OrientedDiffeo S.surface S.surface) (N : ExtendedBordismB S S),
        N.toBordismB.Equiv (ExtendedBordismB.mappingCylinder f.1 f.2).toBordismB →
          IsBordismMap p A N (ρ (IsotopyClass.mk f, N.weight)).toLinearMap :=
  ⟨fun h f N hN => (isMappingClassOperator_iff hN).1 (h f N.weight), fun h f n =>
    (isMappingClassOperator_iff
      (N := { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := n }) (.refl _)).2
      (h f { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := n } (.refl _))⟩

/-- A gluing of connected bordisms along a surface with points is connected. -/
theorem connectedSpace_of_isGluing {E : ExtendedSurface} {M : ExtendedBordismB E S}
    {N : ExtendedBordismB S S'} {X : ExtendedBordismB E S'}
    {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : N.toBordismB.carrier → X.toBordismB.carrier} (h : M.IsGluing N X j₁ j₂)
    [Nonempty S.surface.carrier] [ConnectedSpace M.toBordismB.carrier]
    [ConnectedSpace N.toBordismB.carrier] : ConnectedSpace X.toBordismB.carrier := by
  obtain ⟨s⟩ := ‹Nonempty S.surface.carrier›
  refine connectedSpace_iff_univ.2 (h.1.range_union ▸ IsConnected.union ?_
    (isConnected_range h.1.continuous_left) (isConnected_range h.1.continuous_right))
  exact ⟨_, mem_range_self (M.toBordismB.outCollar (Manifold.halfLineMk 0, s)),
    N.toBordismB.inCollar (Manifold.halfLineMk 0, s), ((h.1.eq_iff _ _).2 ⟨s, rfl, rfl⟩).symm⟩

/-- **The map of a connected bordism** out of a surface with points carries the lattice of the
connected 3-manifolds into that of the other end. -/
theorem IsBordismMap.apply_mem_connectedLattice [Nonempty S.surface.carrier]
    {N : ExtendedBordismB S S'} [ConnectedSpace N.toBordismB.carrier]
    {T : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S')} (hT : IsBordismMap p A N T)
    {x : PointStateSpace p A (BandedPoints.empty S)}
    (hx : x ∈ connectedLattice p A (BandedPoints.empty S)) :
    T x ∈ connectedLattice p A (BandedPoints.empty S') := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, hF, rfl⟩ := hx
    obtain ⟨X, j₁, j₂, hX⟩ := ExtendedBordismB.exists_glued F.2.1 N
    obtain ⟨LX, hLX⟩ := BandedPoints.IsTangle.exists_framedLink_union hX.1 F.2.2.2
      (BandedPoints.isTangle_empty N.toBordismB.inCollar)
    rw [image_empty, union_empty] at hLX
    have h := hT F X LX ((isTangle_empty_outCollar_iff X LX).2 ⟨LX, rfl⟩) j₁ j₂ hX hLX
    rw [h]
    exact Submodule.subset_span ⟨_, connectedSpace_of_isGluing hX, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ r hx

end Checks.PointVectors
