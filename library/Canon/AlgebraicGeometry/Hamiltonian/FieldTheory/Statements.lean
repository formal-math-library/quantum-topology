/-
The conjecture of Moore and Tachikawa and its known and expected cases.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.StatementNotions.ChevalleyTwist
import Canon.StatementNotions.CotangentExchange
import Canon.StatementNotions.RegularSlice
import Canon.StatementNotions.SemisimpleGroup
import Canon.StatementNotions.SymplecticSubvariety

/-!
# Field theories of Moore and Tachikawa

The statements of the conjecture for a connected semisimple group, of the existence of the field
theory for `SL₂` and for `SL₃`, and of the construction of Ginzburg and Kazhdan.
-/

noncomputable section

open CategoryTheory

/-- For every connected complex semisimple group `G` and every principal `𝔰𝔩₂`-triple there is a
symmetric monoidal functor from oriented two-dimensional bordisms to affine Hamiltonian schemes
that sends the circle to `G`, the cylinder to `T*G` and the disc from the circle to the empty
manifold to `G` times the Kostant slice.  `HamiltonianAlgebra.exists_fieldTheory_kostantSlice_iff`
is the same with a functor from the category of bordisms to that of reductive groups and affine
Hamiltonian schemes of finite type.

Catalogue: qt-thm-w-mooretachikawa-conjecture-existence-for-every-co
First proved or stated (we believe): Moore, Tachikawa (2011), On 2d TQFTs whose values are holomorphic symplectic varieties. -/
theorem HamiltonianAlgebra.exists_fieldTheory_kostantSlice (G : ComplexAlgebraicGroup)
    [ConnectedSpace (PrimeSpectrum G.functions)]
    [LieAlgebra.IsSemisimple ℂ (HopfAlgebra.PointDerivation ℂ G.functions)]
    (e h f : HopfAlgebra.PointDerivation ℂ G.functions)
    (hehf : ComplexAlgebraicGroup.IsPrincipalSl2Triple e h f) :
    ∃ Z : ∀ {M N : BordismB.ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
      HamiltonianAlgebra.IsFieldTheory Z False ∧
      (∀ {M N : BordismB.ClosedOrientedManifold 1} (W : M ⟶ N),
        Algebra.FiniteType ℂ (Z W).carrier) ∧
      (∃ u, HamiltonianAlgebra.IsCotangentAlong (Z (𝟙 BordismB.circle)) u) ∧
      ∃ S, HamiltonianAlgebra.IsSliceBundle (ComplexAlgebraicGroup.kostantSlice hehf) S ∧
        HamiltonianAlgebra.IsCapValue Z S := sorry

/-- For `G = SL₂` there is a symmetric monoidal functor from oriented two-dimensional bordisms
to Hamiltonian varieties, composed through reduced zero loci, that respects duality and sends the
circle to `G`, the cylinder to `T*G` and the disc from the empty manifold to the circle to `G` times
the slice `e + ℂ f`.  The value `T*G` of the cylinder, with the action
`(a, b) (g, ν) = (a g b⁻¹, Ad*_b ν)`, is part of `HamiltonianAlgebra.IsReducedFieldTheory`
(`HamiltonianAlgebra.IsReducedFieldTheory.isCotangentAlong_cylinder`).  Every disc with outgoing
circle has this value (`HamiltonianAlgebra.IsReducedFieldTheory.isIsomorphicAlong_disc_congr`), and
`G` times the slice is the reduction of `T*G` by the lower triangular unipotent matrices at a
character that is not zero (`HamiltonianAlgebra.IsSliceBundle.exists_isReductionAt`).

Catalogue: qt-thm-w-mooretachikawa-tqft-exists-for-sl-2
First proved or stated (we believe): Moore, Tachikawa (2011), On 2d TQFTs whose values are holomorphic symplectic varieties; Gaiotto (2009), N=2 dualities (value on pair of pants). -/
theorem HamiltonianAlgebra.exists_fieldTheory_specialLinear_two :
    ∃ Z : ∀ {M N : BordismB.ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          ComplexAlgebraicGroup.specialLinear 2,
      HamiltonianAlgebra.IsReducedFieldTheory Z ∧
      (∀ {M N : BordismB.ClosedOrientedManifold 1} (W : M ⟶ N),
        Algebra.FiniteType ℂ (Z W).carrier ∧ IsReduced (Z W).carrier) ∧
      ∃ S, HamiltonianAlgebra.IsSliceBundle
          (Set.range fun t : ℂ ↦ ComplexAlgebraicGroup.traceDual !![0, 1; t, 0]) S ∧
        ∃ (M : BordismB.ClosedOrientedManifold 1) (V : BordismB M BordismB.circle)
          (c : Unit ≃ ConnectedComponents M.carrier ⊕ ConnectedComponents BordismB.circle.carrier),
          IsEmpty M.carrier ∧
            Nonempty (V.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
            S.IsIsomorphicAlong (Z (BordismB.Hom.mk V)) c := sorry

/-- For `G = SL₃` there is an assignment of holomorphic symplectic Hamiltonian varieties to
oriented two-dimensional bordisms that respects gluing, disjoint unions and symmetries, with the
cylinder sent to `T*G` and the disc from the circle to the empty manifold to `G` times the
Kostant slice through the regular nilpotent Jordan block.  A Kostant slice that contains the block
is the Slodowy slice at the block, read in `𝔤*` by the trace form or any other invariant form
(`ComplexAlgebraicGroup.isKostantSlice_and_mem_iff`).

Catalogue: qt-thm-w-mooretachikawa-conjecture-for-sl-3
First proved or stated (we believe): Moore, Tachikawa (2011), On 2d TQFTs whose values are holomorphic symplectic varieties (conjecture); Ginzburg, Kazhdan (2017), Construction of symplectic varieties arising in 'Sicilian theories' (general construction, unpublished, cited from 2017); Braverman, Finkelberg, Nakajima (2017), Ring objects in the equivariant derived Satake category arising from Coulomb branches (finite type, covering SL_3). -/
theorem HamiltonianAlgebra.exists_fieldTheory_specialLinear_three :
    ∃ Z : ∀ {M N : BordismB.ClosedOrientedManifold 1}, (M ⟶ N) →
        HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦
          ComplexAlgebraicGroup.specialLinear 3,
      HamiltonianAlgebra.IsReducedFieldTheory Z False ∧
      (∀ {M N : BordismB.ClosedOrientedManifold 1} (W : M ⟶ N),
        (Z W).poisson.IsHolomorphicSymplecticVariety) ∧
      (∃ u, HamiltonianAlgebra.IsCotangentAlong (Z (𝟙 BordismB.circle)) u) ∧
      ∃ K, ComplexAlgebraicGroup.IsKostantSlice K ∧
        ComplexAlgebraicGroup.traceDual
          (!![0, 1, 0; 0, 0, 1; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) ∈ K ∧
        ∃ S, HamiltonianAlgebra.IsSliceBundle K S ∧ HamiltonianAlgebra.IsCapValue Z S := sorry

/-- The construction of Ginzburg and Kazhdan.  A connected complex semisimple group `G` has affine
slices `S` of its regular coadjoint orbits and Chevalley involutions `θ`.  For all of them there are
Hamiltonian algebras `A n` of the powers of the group on which the permutations of the copies of the
group act, with `A 1` that of the symplectic subvariety `G × S` of `T*G` and `A 2` that of `T*G`
with one copy of `G` acting through `θ`.  Glued along one copy of `G` in each, which acts on the
second through `θ`, `A m` and `A n` give `A (m + n - 2)`.  If all of them are finitely generated
their spectra are normal Hamiltonian varieties of dimension `n dim G - (n - 2) r` forming a
two-dimensional field theory whose cap, cylinder and pants are `A 1`, `A 2`, `A 3`, an outgoing
circle being read through `θ`.

Catalogue: qt-thm-w-ginzburgkazhdan-construction-of-mooretachikawa-v
First proved or stated (we believe): Ginzburg, Kazhdan (2017), Construction of symplectic varieties arising in 'Sicilian theories' (unpublished, cited from 2017); Braverman, Finkelberg, Nakajima (2017), Ring objects in the equivariant derived Satake category arising from Coulomb branches (published gluing and two-leg case). -/
theorem HamiltonianAlgebra.exists_ginzburgKazhdan (G : ComplexAlgebraicGroup)
    (hG : StatementNotions.IsConnectedSemisimple G) :
    (∃ S : AffineSubspace ℂ (Module.Dual ℂ (HopfAlgebra.PointDerivation ℂ G.functions)),
      StatementNotions.IsRegularSlice S) ∧
    (∃ θ : G.functions →ₐc[ℂ] G.functions, StatementNotions.IsChevalleyInvolution θ) ∧
    ∀ (S : AffineSubspace ℂ (Module.Dual ℂ (HopfAlgebra.PointDerivation ℂ G.functions)))
      (θ : G.functions →ₐc[ℂ] G.functions),
    StatementNotions.IsRegularSlice S → StatementNotions.IsChevalleyInvolution θ →
    ∃ (A : ∀ n : ℕ, HamiltonianAlgebra fun _ : Fin n ↦ G)
      (σ : ∀ n : ℕ, Equiv.Perm (Fin n) →* ((A n).carrier ≃ₐ[ℂ] (A n).carrier)),
      (∀ n, 1 ≤ n → StatementNotions.IsSymmetry (A n) (σ n)) ∧
      (∃ X : StatementNotions.SymplecticSubvariety G, X.points = Set.univ ×ˢ (S : Set _) ∧
        ∃ u, X.functions.IsIsomorphicAlong (A 1) u) ∧
      StatementNotions.IsCotangentThrough θ (A 2) (σ 2) ∧
      (∀ m n, 1 ≤ m → 1 ≤ n → 3 ≤ m + n → ∀ (i : Fin m) (j : Fin n),
        ∃ u, HamiltonianAlgebra.IsGluingAlong (A m) (StatementNotions.actThrough θ (A n) j)
          (A (m + n - 2)) i j u) ∧
      ((∀ n, 1 ≤ n → Algebra.FiniteType ℂ (A n).carrier) →
        (∀ n, 1 ≤ n → (A n).poisson.IsGenericallySymplecticNormalVariety ∧
          ringKrullDim (A n).carrier +
              ((n * LieAlgebra.rank ℂ (HopfAlgebra.PointDerivation ℂ G.functions) : ℕ) : ℕ∞) =
            ((n * Module.finrank ℂ (HopfAlgebra.PointDerivation ℂ G.functions) +
              2 * LieAlgebra.rank ℂ (HopfAlgebra.PointDerivation ℂ G.functions) : ℕ) : ℕ∞)) ∧
        ∃ Z : ∀ {M N : BordismB.ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
            fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G,
          HamiltonianAlgebra.IsFieldTheory Z False ∧
          (∀ {M N : BordismB.ClosedOrientedManifold 1} (W : M ⟶ N),
            Algebra.FiniteType ℂ (Z W).carrier) ∧
          (∃ X u, HamiltonianAlgebra.IsCapValue Z X ∧ X.IsIsomorphicAlong (A 1) u) ∧
          (∃ u, (StatementNotions.actThrough θ (A 2) 1).IsIsomorphicAlong
            (Z (𝟙 BordismB.circle)) u) ∧
          HamiltonianAlgebra.IsPantsValue Z (A 3)) := sorry

end
