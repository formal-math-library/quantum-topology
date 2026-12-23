/-
Tests of the Walker–Wang interaction on the half space.
-/
import Canon.HigherFusion.WalkerWang.BoundaryAnyons
import Canon.HigherFusion.WalkerWang.Excitation.Sanity
import Canon.Lemmas.FurtherTheory.WalkerWang.TermSites
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.FluxKilling
import Canon.Lemmas.Quantum.Lattice.CommutingDynamics

/-!
# The Walker–Wang interaction: tests

* The sites of a node get minus its vertex term, those of a plaquette minus its plaquette term, and
  all other sets, as the empty set, a single edge and two distant nodes together, get zero. The
  Hamiltonian of a finite volume is minus the sum of the terms inside the volume.
* For every theory, braiding and lattice the operators of any two sets commute, and minus each of
  them is an orthogonal projection.
* For semions the entries on a square of the boundary plane are computed, with the phases `∓i` of a
  string that the loop crosses. A plaquette has the value `-1` on the trivial flux, and `0` on
  every other one where the braiding is nondegenerate, as on a semion flux.
* The interaction has exactly one dynamics, and on a local element this is the conjugation by
  `exp (i u H_F)` for `H_F` minus the sum of any finite family of terms that holds all those not
  commuting with the element. The ground state of the toric code gives the value `-1` to the
  interaction at every node and plaquette.
-/

namespace FurtherTheory.WalkerWang.InteractionTest

open HigherFusion.WalkerWang Quantum.Lattice LatticeDynamics Filter Topology
open scoped ComplexOrder

variable {M : Type} [Fintype M] [DecidableEq M] (S : HalfSpaceLattice) (T : FusionTheory M)
  (B : T.Braiding) {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}

variable (hι : IsQuasiLocalAlgebra (localDim T) ι)
include hι

/-- **The term of a set.** -/
theorem apply_hamiltonianInteraction {X : Finset Site} {G : Finset TermIndex}
    (hG : ∀ k, k ∈ G ↔ Sum.elim (nodeSites S) (plaquetteSites S) k = X) :
    ι X (hamiltonianInteraction S T B X) = -∑ k ∈ G, hamiltonianTerms S T B hι k := by
  classical
  have h₁ : ∀ x, x ∈ G.toLeft ↔ nodeSites S x = X := fun x => by
    rw [Finset.mem_toLeft]; exact hG _
  have h₂ : ∀ P, P ∈ G.toRight ↔ plaquetteSites S P = X := fun P => by
    rw [Finset.mem_toRight]; exact hG _
  let i₁ : Fintype {x : Node // nodeSites S x = X} := Fintype.subtype _ h₁
  let i₂ : Fintype {P : Plaquette // plaquetteSites S P = X} := Fintype.subtype _ h₂
  simp only [hamiltonianInteraction, finsum_eq_sum_of_fintype, map_sub, map_neg, map_sum]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := G), Finset.sum_disjSum]
  rw [Finset.sum_subtype (F := i₁) _ h₁, Finset.sum_subtype (F := i₂) _ h₂, neg_add,
    ← sub_eq_add_neg]
  simp only [hι.apply_includeOp, hamiltonianTerms, Sum.elim_inl, Sum.elim_inr]

/-- **The Hamiltonian of a volume** has every term inside the volume once, with sign minus. -/
theorem apply_volumeHamiltonian_interaction {Λ : Finset Site} {G : Finset TermIndex}
    (hG : ∀ k, k ∈ G ↔ Sum.elim (nodeSites S) (plaquetteSites S) k ⊆ Λ) :
    ι Λ (volumeHamiltonian (hamiltonianInteraction S T B) Λ) =
      -∑ k ∈ G, hamiltonianTerms S T B hι k := by
  classical
  rw [hι.apply_volumeHamiltonian, ← Finset.sum_fiberwise_of_maps_to
    (g := Sum.elim (nodeSites S) (plaquetteSites S)) (t := Λ.powerset)
    (fun k hk => Finset.mem_powerset.2 ((hG k).1 hk)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun X hX => ?_
  refine apply_hamiltonianInteraction S T B hι fun k => ?_
  rw [Finset.mem_filter, hG]
  exact ⟨And.right, fun h => ⟨h.le.trans (Finset.mem_powerset.1 hX), h⟩⟩

/-- **One term for each set**: on the sites of a node or of a plaquette the interaction is minus
its term. -/
theorem apply_hamiltonianInteraction_sites (k : TermIndex) :
    ι _ (hamiltonianInteraction S T B (Sum.elim (nodeSites S) (plaquetteSites S) k)) =
      -hamiltonianTerms S T B hι k := by
  rw [apply_hamiltonianInteraction S T B hι (G := {k}) fun j => by
    rw [Finset.mem_singleton, (sites_injective S).eq_iff], Finset.sum_singleton]

/-- **Projectors**: minus the interaction of any set is an orthogonal projection. -/
theorem isStarProjection_neg_hamiltonianInteraction (X : Finset Site) :
    IsStarProjection (-hamiltonianInteraction S T B X) := by
  have h : IsStarProjection (ι X (-hamiltonianInteraction S T B X)) := by
    by_cases hX : ∃ k, Sum.elim (nodeSites S) (plaquetteSites S) k = X
    · obtain ⟨k, rfl⟩ := hX
      rw [map_neg, apply_hamiltonianInteraction_sites, neg_neg]
      exact ExcitationTest.isStarProjection_hamiltonianTerms S T B ι hι k
    · rw [map_neg, apply_hamiltonianInteraction S T B hι (G := ∅) fun k =>
        ⟨by simp, fun hk => absurd ⟨k, hk⟩ hX⟩, Finset.sum_empty, neg_zero, neg_zero]
      exact IsStarProjection.zero A
  refine ⟨hι.injective X ?_, hι.injective X ?_⟩
  · rw [map_mul]; exact h.1
  · rw [map_star]; exact h.2

/-- The interaction is self-adjoint. -/
theorem isSelfAdjoint_hamiltonianInteraction (X : Finset Site) :
    IsSelfAdjoint (hamiltonianInteraction S T B X) := by
  have h := congrArg (ι X) (isStarProjection_neg_hamiltonianInteraction S T B hι X).2.star_eq
  rw [map_star, map_neg, star_neg, neg_inj, ← map_star] at h
  exact hι.injective X h

/-- A set on which no term acts gets zero. -/
theorem hamiltonianInteraction_eq_zero {X : Finset Site}
    (h : ∀ k, Sum.elim (nodeSites S) (plaquetteSites S) k ≠ X) :
    hamiltonianInteraction S T B X = 0 := by
  refine hι.injective X ?_
  rw [apply_hamiltonianInteraction S T B hι (G := ∅) fun k => ⟨by simp, fun hk => absurd hk (h k)⟩,
    Finset.sum_empty, neg_zero, map_zero]

/-- The empty set and a single edge carry no term. -/
theorem hamiltonianInteraction_empty_and_edge (e : Edge) :
    hamiltonianInteraction S T B ∅ = 0 ∧ hamiltonianInteraction S T B {Sum.inl e} = 0 := by
  refine ⟨hamiltonianInteraction_eq_zero S T B hι (fun k hk => ?_),
    hamiltonianInteraction_eq_zero S T B hι fun k hk => ?_⟩
  · obtain ⟨y, hy⟩ := exists_node_mem_sites S k
    simp [hk] at hy
  · obtain ⟨y, hy⟩ := exists_node_mem_sites S k
    rw [hk, Finset.mem_singleton] at hy
    exact Sum.inr_ne_inl hy

/-- **The interaction commutes**: the operators of any two sets do, for every theory, braiding and
lattice. -/
theorem commute_hamiltonianInteraction (X Y : Finset Site) :
    Commute (ι X (hamiltonianInteraction S T B X)) (ι Y (hamiltonianInteraction S T B Y)) := by
  obtain ⟨G, hG⟩ := exists_terms_eq S X
  obtain ⟨G', hG'⟩ := exists_terms_eq S Y
  rw [apply_hamiltonianInteraction S T B hι hG, apply_hamiltonianInteraction S T B hι hG']
  exact (Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun k' _ =>
    ExcitationTest.commute_hamiltonianTerms S T B ι hι k k').neg_left.neg_right

/-- It has finite range: only finitely many sites lie on terms that meet a finite set. -/
theorem exists_range (X : Finset Site) : ∃ N, ∀ Y : Finset Site, ¬ Disjoint Y X → ¬ Y ⊆ N →
    hamiltonianInteraction S T B Y = 0 := by
  classical
  choose N Q _ _ hN hQ using fun y : Node => exists_nearby_terms S y
  -- every node one of whose sites is in `X`
  obtain ⟨K, hK⟩ : ∃ K : Finset Node, ∀ z, ¬ Disjoint (nodeSites S z) X → z ∈ K := by
    obtain ⟨U, hU⟩ := exists_sitesOver ((X.image sitePoint).biUnion fun p =>
      Finset.Icc (p.1 - 1, p.2.1 - 1, p.2.2 - 1) (p.1 + 1, p.2.1 + 1, p.2.2 + 1))
    refine ⟨U.preimage Sum.inr Sum.inr_injective.injOn, fun z hz => ?_⟩
    obtain ⟨s, hs, hsX⟩ := Finset.not_disjoint_iff.1 hz
    refine Finset.mem_preimage.2 ((hU _).2 ?_)
    refine Finset.mem_biUnion.2 ⟨sitePoint s, Finset.mem_image_of_mem _ hsX, ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites S z hs
    simp only [abs_le] at h₁ h₂ h₃
    simp only [sitePoint, Finset.mem_Icc, Prod.le_def] at h₁ h₂ h₃ ⊢
    omega
  refine ⟨(K.biUnion N).biUnion (nodeSites S) ∪ (K.biUnion Q).biUnion (plaquetteSites S),
    fun Y hYX hYN => hamiltonianInteraction_eq_zero S T B hι fun k hk => hYN ?_⟩
  subst hk
  obtain ⟨s, hs, hsX⟩ := Finset.not_disjoint_iff.1 hYX
  rcases k with x | P
  · have hxK : x ∈ K := hK x (Finset.not_disjoint_iff.2 ⟨s, hs, hsX⟩)
    refine (Finset.subset_biUnion_of_mem (nodeSites S) (Finset.mem_biUnion.2 ⟨x, hxK, ?_⟩)).trans
      Finset.subset_union_left
    by_contra hx
    exact Finset.disjoint_left.1 (hN x x hx) (Finset.mem_insert_self _ _)
      (Finset.mem_insert_self _ _)
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hs
    have hxK : (visit S P i).node ∈ K := hK _ (Finset.not_disjoint_iff.2 ⟨s, hi, hsX⟩)
    refine (Finset.subset_biUnion_of_mem (plaquetteSites S)
      (Finset.mem_biUnion.2 ⟨(visit S P i).node, hxK, ?_⟩)).trans Finset.subset_union_right
    by_contra hP
    exact Finset.disjoint_left.1 (hQ _ P hP) hi hs

/-- **The interaction has exactly one dynamics.** -/
theorem existsUnique_isDynamics :
    ∃! τ : ℝ → (A ≃⋆ₐ[ℂ] A), IsDynamics ι (hamiltonianInteraction S T B) τ := by
  obtain ⟨τ, hτ⟩ := hι.exists_isDynamics (commute_hamiltonianInteraction S T B hι)
    (exists_range S T B hι) (isSelfAdjoint_hamiltonianInteraction S T B hι)
  refine ⟨τ, hτ, fun σ hσ => funext fun t => ?_⟩
  refine StarAlgEquiv.ext fun x => ?_
  exact congrFun (Continuous.ext_on hι.dense (StarAlgEquiv.isometry (σ t)).continuous
    (StarAlgEquiv.isometry (τ t)).continuous fun x hx => by
      obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hx
      exact tendsto_nhds_unique (hσ.tendsto t X a) (hτ.tendsto t X a)) x

/-- **The dynamics is conjugation by `exp (i u H_F)`** on a local element, for minus the sum
`H_F` of finitely many terms that hold all those not commuting with it. -/
theorem isDynamics_apply_eq_exp {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hτ : IsDynamics ι (hamiltonianInteraction S T B) τ)
    {X : Finset Site} {a : VolumeOp (localDim T) X} {F : Finset TermIndex}
    (hF : ∀ k ∉ F, Commute (hamiltonianTerms S T B hι k) (ι X a)) (u : ℝ) :
    τ u (ι X a) = heisenberg (-∑ k ∈ F, hamiltonianTerms S T B hι k) u (ι X a) := by
  classical
  refine tendsto_nhds_unique (hτ.tendsto u X a) (tendsto_const_nhds.congr' ?_)
  refine (eventually_ge_atTop
    (F.biUnion (Sum.elim (nodeSites S) (plaquetteSites S)))).mono fun Λ hΛ => ?_
  obtain ⟨G, hG⟩ := exists_terms_within S Λ
  have hFG : F ⊆ G := fun k hk => (hG k).2 ((Finset.subset_biUnion_of_mem _ hk).trans hΛ)
  have hcn : ∀ k k', Commute (-hamiltonianTerms S T B hι k) (-hamiltonianTerms S T B hι k') :=
    fun k k' =>
      (ExcitationTest.commute_hamiltonianTerms S T B ι hι k k').neg_left.neg_right
  show heisenberg _ u (ι X a) = heisenberg (ι Λ (volumeHamiltonian _ Λ)) u (ι X a)
  rw [apply_volumeHamiltonian_interaction S T B hι hG, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib,
    CommutingProjector.heisenberg_sum_eq_of_commute hcn hFG (fun k _ hk => (hF k hk).neg_left)]

omit hι

/-- **The values**: a node with its edges gets minus its vertex term, the nodes of a loop with
their edges get minus the plaquette term. -/
theorem hamiltonianInteraction_sites :
    (∀ x, hamiltonianInteraction S T B (nodeSites S x) = -vertexTerm S T x) ∧
      ∀ P, hamiltonianInteraction S T B (plaquetteSites S P) = -plaquetteTerm S T B P := by
  obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra (localDim T) (one_le_localDim T)
  refine ⟨fun x => hι.injective _ ?_, fun P => hι.injective _ ?_⟩
  · exact (apply_hamiltonianInteraction_sites S T B hι (Sum.inl x)).trans (map_neg _ _).symm
  · exact (apply_hamiltonianInteraction_sites S T B hι (Sum.inr P)).trans (map_neg _ _).symm

/-- **Flux costs energy**: for a nondegenerate braiding the operator of a plaquette is `-1` on the
trivial flux, where every string round the plaquette acts as a free loop, and `0` on every other
flux. -/
theorem hamiltonianInteraction_flux (hB : B.IsNondegenerate) {x : M} {P : Plaquette}
    {ψ : EuclideanSpace ℂ (∀ y : plaquetteSites S P, Fin (localDim T y))}
    (h : HasFlux S T B P x ψ) :
    hamiltonianInteraction S T B (plaquetteSites S P) ψ = if x = T.one then -ψ else 0 := by
  rw [(hamiltonianInteraction_sites S T B).2, neg_apply, plaquetteTerm_apply_of_hasFlux hB h]
  split_ifs <;> simp

/-- A ground state gives the Hamiltonian of a volume the value minus the number of terms inside. -/
theorem apply_volumeHamiltonian_groundState {hι : IsQuasiLocalAlgebra (localDim T) ι}
    {ω : A →ₗ[ℂ] ℂ} (hω : IsFrustrationFree S T B hι ω) {Λ : Finset Site} {G : Finset TermIndex}
    (hG : ∀ k, k ∈ G ↔ Sum.elim (nodeSites S) (plaquetteSites S) k ⊆ Λ) :
    ω (ι Λ (volumeHamiltonian (hamiltonianInteraction S T B) Λ)) = -(G.card : ℂ) := by
  rw [apply_volumeHamiltonian_interaction S T B hι hG, map_neg, map_sum,
    Finset.sum_congr rfl fun k _ => hω.2 k, Finset.sum_const, nsmul_one]

open LatticeConjectures.SignModel in
/-- The ground state of the toric code gives the interaction at every node and at every plaquette
the value `-1`. -/
theorem apply_hamiltonianInteraction_toric {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset Site, VolumeOp (localDim (signTheory false)) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι) :
    ∃ ω : A →ₗ[ℂ] ℂ, IsFrustrationFree exampleLattice _ (signBraiding false) hι ω ∧
      ∀ k, ω (ι _ (hamiltonianInteraction exampleLattice _ (signBraiding false)
        (Sum.elim (nodeSites exampleLattice) (plaquetteSites exampleLattice) k))) = -1 := by
  obtain ⟨ω, -, -, -, hω, -⟩ := ExcitationTest.exists_toric_excitations hι
  exact ⟨ω, hω, fun k => by rw [apply_hamiltonianInteraction_sites _ _ _ hι, map_neg, hω.2]⟩

open LatticeConjectures.SignModel in
/-- **Semions**, in the unitary normalisation, where the semion has dimension one: on the square of
the boundary plane at the origin the interaction has the entry `-1/2` from the vacuum to itself
and to the loop, and carries a string through two legs from the first half of the square to the
second with the entry `-i/2`, back with `i/2`. The other crossing would give the conjugates. -/
theorem hamiltonianInteraction_semion :
    let E := fun (cyc cyc' leg : Fin 8 → ℤˣ) =>
      hamiltonianInteraction exampleLattice (signTheory true) (signBraiding true)
        (plaquetteSites exampleLattice ((0, 0, 0), 2))
        (EuclideanSpace.single (semionConfig (aroundSquare cyc leg) _) 1)
        (semionConfig (aroundSquare cyc' leg) _)
    E (fun _ => 1) (fun _ => 1) (fun _ => 1) = -(1 / 2) ∧
      E (fun _ => 1) (fun _ => -1) (fun _ => 1) = -(1 / 2) ∧
      E firstHalf (fun i => -firstHalf i) throughLegs = -(Complex.I / 2) ∧
      E (fun i => -firstHalf i) firstHalf throughLegs = Complex.I / 2 := by
  intro E
  obtain ⟨A, _, ι, hι⟩ :=
    exists_isQuasiLocalAlgebra (localDim (signTheory true)) (one_le_localDim _)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ExcitationTest.hamiltonianTerms_semion hι _ rfl
  have hE : ∀ cyc cyc' leg, E cyc cyc' leg = -plaquetteTerm exampleLattice (signTheory true)
      (signBraiding true) ((0, 0, 0), 2)
        (EuclideanSpace.single (semionConfig (aroundSquare cyc leg) _) 1)
        (semionConfig (aroundSquare cyc' leg) _) := fun cyc cyc' leg => by
    simp only [E, (hamiltonianInteraction_sites exampleLattice _ _).2]
    rfl
  refine ⟨(hE _ _ _).trans (congrArg _ h₁), (hE _ _ _).trans (congrArg _ h₂),
    (hE _ _ _).trans (congrArg _ h₃), (hE _ _ _).trans ((congrArg _ h₄).trans (by ring))⟩

open LatticeConjectures.SignModel in
/-- On the square of the boundary plane at the origin there is a semion flux, of energy zero. -/
theorem exists_hamiltonianInteraction_semion_flux :
    ∃ ψ, HasFlux exampleLattice (signTheory true) (signBraiding true) ((0, 0, 0), 2) (-1) ψ ∧
      ψ ≠ 0 ∧ hamiltonianInteraction exampleLattice _ (signBraiding true) _ ψ = 0 := by
  obtain ⟨ψ, h, hψ⟩ := exists_hasFlux_semion
  refine ⟨ψ, h, hψ, ?_⟩
  have hP : plaquetteTerm exampleLattice _ (signBraiding true) _ ψ = 0 := by
    rw [plaquetteTerm_eq_sum_loopTerm, smul_apply, sum_apply, UnitsInt.univ,
      Finset.sum_pair (by decide)]
    simp [h _, hopfChar_semion, qdim_signTheory]
  rw [(hamiltonianInteraction_sites _ _ _).2, neg_apply, hP, neg_zero]

/-- For the trivial theory every term is the unit, so a set gets minus the number of its terms. -/
theorem apply_hamiltonianInteraction_trivial (B : FusionTheory.trivial.Braiding)
    (hB : ∀ a b c i j, B.R a b c i j = 1) {A : Type} [CStarAlgebra A]
    {ι : ∀ X : Finset Site, VolumeOp (localDim FusionTheory.trivial) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim FusionTheory.trivial) ι) {X : Finset Site}
    {G : Finset TermIndex} (hG : ∀ k, k ∈ G ↔ Sum.elim (nodeSites S) (plaquetteSites S) k = X) :
    ι X (hamiltonianInteraction S FusionTheory.trivial B X) = -(G.card : A) := by
  rw [apply_hamiltonianInteraction S _ B hι hG, Finset.sum_eq_card_nsmul (b := 1), nsmul_one]
  rintro (x | P) -
  · simp only [hamiltonianTerms, Sum.elim_inl, vertexTerm_trivial, map_one]
  · simp only [hamiltonianTerms, Sum.elim_inr, plaquetteTerm_trivial S B hB, map_one]

/-- In the trivial theory two nodes more than four steps apart carry no term together. -/
theorem apply_hamiltonianInteraction_trivial_two_nodes (B : FusionTheory.trivial.Braiding)
    (hB : ∀ a b c i j, B.R a b c i j = 1) {A : Type} [CStarAlgebra A]
    {ι : ∀ X : Finset Site, VolumeOp (localDim FusionTheory.trivial) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim FusionTheory.trivial) ι) {x y : Node}
    (h : 4 < |x.1.1 - y.1.1|) :
    ι _ (hamiltonianInteraction S FusionTheory.trivial B (nodeSites S x ∪ nodeSites S y)) = 0 := by
  rw [apply_hamiltonianInteraction_trivial S B hB hι (G := ∅) fun k =>
    ⟨by simp, fun hk => absurd hk (ne_union_nodeSites S h k)⟩]
  simp

end FurtherTheory.WalkerWang.InteractionTest
