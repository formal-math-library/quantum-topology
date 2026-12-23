/-
The construction of Ginzburg and Kazhdan.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory.Statements
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Construction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.ActThrough
import Canon.Lemmas.FurtherProofs.CurveTorsor.FixedSection
import Canon.Lemmas.StatementNotions.CotangentExchange
import Canon.Lemmas.StatementNotions.RegularSlice.Kostant
import Canon.Lemmas.StatementNotions.SemisimpleGroup
import Canon.Lemmas.StatementNotions.SliceTransport.RegularSlice
import Canon.Lemmas.StatementNotions.TrivialGroup
import Canon.Lemmas.StatementNotions.ActThrough

/-!
# The construction of Ginzburg and Kazhdan: proof

## Main results

* `HamiltonianAlgebra.exists_ginzburgKazhdan_proved`: the theorem of Ginzburg and Kazhdan.
-/

noncomputable section

open CategoryTheory HopfAlgebra ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa
open FurtherTheory.GinzburgKazhdan

/-- **The theorem of Ginzburg and Kazhdan.**  The algebras of functions on `G^n × S₀` on which the
centralisers of the points of a Kostant slice `S₀` act alike through all factors are symmetric
Hamiltonian algebras of `G^n`, begin with `G × S`, for every affine slice `S` of the regular
coadjoint orbits, and `T*G`, glue through every Chevalley involution and, if they are finitely
generated, are the values of a field theory.

Route: a Kostant slice meets each regular orbit once and transversally
(`isRegularSlice_of_isKostantSlice`), as regular elements of a Borel subalgebra with one image in
the torus are conjugate.  `A n` is `GinzburgKazhdan.balancedAlgebra`, a coisotropic reduction of
`(G × S₀)^n` by the kernel of `J^n → J`, with `J` the centralisers over `S₀`.  These are commutative
(`hasAbelianCentralisers_kostantSlice`), and functions on `G × S₀` killed by them come from `𝔤*`
(`mem_sup_of_legDerivative_eq_zero`); hence `A 2` is `T*G` (`isCotangent_balancedAlgebra`).
Normality, dimension and the open symplectic part are
`isGenericallySymplecticNormalVariety_balancedAlgebra`.  Chevalley involutions exist
(`exists_chevalleyInvolution`) and are conjugate (`exists_groupInvolution_forall`), so one that is
`-1` on `S₀` serves for all of them.  Departure: for another slice `S` the map `s ↦ Ad (g s) s` from
`S₀` to `S`, with a polynomial family `g` of points of the group, is found by integrating a
connection along a path from `S₀` to a conjugate of `S` (`exists_transporter`).  It gives an
isomorphism of `G × S` with `G × S₀` (`exists_symplecticSubvariety_of_isRegularSlice`), as the
`2`-form of its logarithmic derivatives, which is polynomial and vanishes at infinity, is zero
(`killingForm_logarithmicDerivative`).  Departure: the gluing `isTwistedReduction_balancedAlgebra`
is shown with representations of `J`.  Invariants of the glued product are pairings
(`hasContractions_kostantSlice`), since there are enough equivariant polynomial maps on `𝔤`
(`isFull_lattice`); these are extended from parabolic subalgebras by comparing Casimir eigenvalues
(`exists_multilinearMap_of_isTwisted`).  Departure: surfaces of higher genus are values through
contracted pairs of factors (`exists_isFieldTheory_of_gluing`).  The group with Lie algebra zero is
treated by itself (`exists_ginzburgKazhdan_of_subsingleton`). -/
theorem HamiltonianAlgebra.exists_ginzburgKazhdan_proved (G : ComplexAlgebraicGroup)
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
          HamiltonianAlgebra.IsPantsValue Z (A 3)) := by
  have := HopfAlgebra.smooth_of_charZero (k := ℂ) (H := G.functions)
  obtain ⟨_, _⟩ := StatementNotions.isConnectedSemisimple_iff.1 hG
  rcases subsingleton_or_nontrivial G.LieAlg with h0 | h0
  · exact ⟨⟨_, StatementNotions.isRegularSlice_top⟩, ⟨_, StatementNotions.isChevalleyInvolution_id⟩,
      fun S θ hS _ ↦ StatementNotions.exists_ginzburgKazhdan_of_subsingleton S θ hS⟩
  obtain ⟨μ, hμ⟩ := (isReductive_of_isSemisimple (k := ℂ)
    (H := G.functions)).exists_isNormalizedIntegral
  obtain ⟨h, e, f, hehf⟩ := CurveTorsor.exists_principalTriple (k := ℂ) (H := G.functions)
  refine ⟨⟨(slodowySlice hehf.1).map (killingForm ℂ G.LieAlg).toAffineMap,
    StatementNotions.isRegularSlice_of_isKostantSlice ⟨inferInstance, e, h, f, hehf,
      AffineSubspace.coe_map _ _⟩⟩, ?_, fun S θ hS hθ ↦ ?_⟩
  · obtain ⟨ω, hω, ⟨c, m, v, α, hc, hωc⟩, -⟩ := exists_chevalleyInvolution ℂ G.functions
    obtain ⟨C, hC, rfl⟩ := exists_isCartanSubalgebra_of_isRootSpanned hc
    exact ⟨ω, hω, C, hC, hωc⟩
  let θ' : GroupInvolution G := ⟨θ, hθ.involutive⟩
  obtain ⟨C, hC, hCθ⟩ := hθ.exists_cartan
  obtain ⟨A, hsym, ⟨w, hone⟩, ⟨v, hv⟩, hglue, hrest⟩ := exists_hamiltonianAlgebras hehf (θ := θ')
    ⟨C, hC, fun x hx ↦ (PointDerivation.ext fun _ ↦ rfl).trans (hCθ x hx)⟩ 1
  choose! σ hσ using hsym
  obtain ⟨τ, hτ, hcot⟩ := StatementNotions.exists_isSymmetry hθ.involutive (X := A 2) (i := 1)
    (u := v) (isCotangent_split_of_isomorphic
      (isomorphic_reindex (isomorphic_twist_actThrough θ' (A 2) 1) v) hv)
  obtain ⟨X, hXS, hX⟩ := StatementNotions.exists_symplecticSubvariety_of_isRegularSlice hehf hS
  refine ⟨A, Function.update σ 2 τ, fun n hn ↦ ?_, ⟨X, hXS, w, hX ▸ hone⟩, ?_,
    fun m n hm hn hmn i j ↦ ?_, fun hfin ↦ ?_⟩
  · rcases eq_or_ne n 2 with rfl | h2
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h2]
      exact hσ n hn
  · rwa [Function.update_self]
  · obtain ⟨u, hu⟩ := hglue m n hm hn hmn i j
    exact ⟨u, (isGluingAlong_congr hμ (isomorphic_twist_actThrough θ' (A n) j)).1 hu⟩
  · obtain ⟨hN, Z, hZ, hft, hcap, ⟨w, hw⟩, hpants⟩ := hrest hfin
    exact ⟨hN, Z, hZ, hft, hcap, ⟨w, isomorphic_trans
      (isomorphic_symm (isomorphic_twist_actThrough θ' (A 2) 1)) hw⟩, hpants⟩

end
