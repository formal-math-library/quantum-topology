/-
Residual finiteness of reducible manifolds from that of irreducible ones.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.KneserMilnor.Core
import Canon.Bridge.Proofs.KneserMilnor.Existence
import Canon.Bridge.Proofs.KneserMilnor.Nonseparating
import Canon.Bridge.Proofs.KneserMilnor.SphereSum
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.AtoroidalPiece
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.GroupTheory.CoprodResiduallyFinite
import Canon.Lemmas.Riemannian.Elliptisation.SumGroup
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Manifold3.ToroidalBoundary
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.HalfAtlas

/-!
# Residual finiteness passes to connected sums

A compact oriented 3-manifold with empty or toroidal boundary is an iterated connected sum of
prime ones, which again have empty or toroidal boundary.  A prime one is irreducible or the
product of the circle and the sphere, and the group of a sum is the free product of the groups of
the summands.  So all these groups are residually finite once those of the irreducible manifolds
are.

## Main results

* `Manifold3.nonempty_coprod_mulEquiv_of_isConnectedSum`: the group of a sum.
* `Manifold3.hasToroidalBoundary_of_copy`: a summand has empty or toroidal boundary.
* `Manifold3.residuallyFinite_of_irreducible`: the reduction to irreducible manifolds.
-/

noncomputable section

open Set Function Topology Metric TopManifold
open scoped Manifold ContDiff

namespace Manifold3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The group of a connected sum of connected three-manifolds is the free product of the groups
of the summands. -/
theorem nonempty_coprod_mulEquiv_of_isConnectedSum {A B M : OrientedManifold.{0} 3}
    [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    (h : TopManifold.IsConnectedSum A B M) (x : A.carrier) (y : B.carrier) (z : M.carrier) :
    Nonempty (Monoid.Coprod (FundamentalGroup A.carrier x) (FundamentalGroup B.carrier y) ≃*
      FundamentalGroup M.carrier z) := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  have := A.isTopologicalManifold.pathConnectedSpace
  have := B.isTopologicalManifold.pathConnectedSpace
  obtain ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, -, -, hcov, hinter, -⟩ := h
  refine nonempty_coprod_mulEquiv_of_copies (by simp) hi₁ hi₂ hj₁ hj₂ hcov ?_ x y z
  let c : ↥({0}ᶜ : Set E3) → M.carrier := fun v => j₁ (i₁ v)
  have hmem : ∀ v : ↥({0}ᶜ : Set E3), i₁ (v : E3) ∈ ({i₁ 0}ᶜ : Set A.carrier) :=
    fun v hv => v.2 (hi₁.injective hv)
  have hc : IsEmbedding c :=
    hj₁.isEmbedding.comp ((hi₁.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ hmem)
  have hrange : range c = j₁ '' (i₁ '' {0}ᶜ) := by
    rw [image_image]
    exact (image_eq_range (fun v => j₁ (i₁ v)) _).symm
  have : SimplyConnectedSpace ↥({0}ᶜ : Set E3) := by
    rw [compl_eq_univ_sdiff]
    exact convex_univ.isSimplyConnected_diff_singleton (by simp) isOpen_univ (mem_univ _)
  rw [hinter, ← hrange]
  exact hc.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- A compact manifold which is, off the centre of a ball, an open piece of a manifold with empty
or toroidal boundary has empty or toroidal boundary. -/
theorem hasToroidalBoundary_of_copy {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
    [T2Space M] [CompactSpace A] (hA : IsTopologicalManifold 3 A) (hM : HasToroidalBoundary M)
    {i : E3 → A} (hi : IsOpenEmbedding i) {j : A → M}
    (hj : IsOpenEmbedding (({i 0}ᶜ : Set A).domRestrict j)) : HasToroidalBoundary A := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := hM
  have := hA.t2Space
  have : CompactSpace (TopManifold.boundary 3 A) := isCompact_iff_compactSpace.1
    (isClosed_boundary_of_forall_exists_chart hA.exists_halfSpace_chart).isCompact
  have hne : ∀ a ∈ TopManifold.boundary 3 A, a ∈ ({i 0}ᶜ : Set A) := by
    rintro a ha rfl
    rw [mem_boundary_iff_of_isOpenEmbedding hi, boundary_euclideanSpace] at ha
    exact ha
  have hb : ∀ a (ha : a ∈ ({i 0}ᶜ : Set A)),
      j a ∈ TopManifold.boundary 3 M ↔ a ∈ TopManifold.boundary 3 A := fun a ha =>
    (mem_boundary_iff_of_isOpenEmbedding hj ⟨a, ha⟩).trans
      (mem_boundary_iff_of_isOpenEmbedding
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal ⟨a, ha⟩).symm
  let g : TopManifold.boundary 3 A → Fin k × (Circle × Circle) := fun a =>
    e ⟨j a, (hb _ (hne _ a.2)).2 a.2⟩
  have hgc : Continuous g := e.continuous.comp
    ((hj.continuous.comp (continuous_subtype_val.subtype_mk fun a => hne _ a.2)).subtype_mk _)
  have hgi : Injective g := fun a b h => Subtype.ext (congrArg Subtype.val
    (hj.injective (a₁ := ⟨a, hne _ a.2⟩) (a₂ := ⟨b, hne _ b.2⟩)
      (congrArg Subtype.val (e.injective h) :)) :)
  -- the image is open and closed
  have hopen : IsOpen (range g) := by
    have : range g = e '' (Subtype.val ⁻¹' range (({i 0}ᶜ : Set A).domRestrict j)) := by
      refine Subset.antisymm (range_subset_iff.2 fun a =>
        mem_image_of_mem e ⟨⟨a, hne _ a.2⟩, rfl⟩) ?_
      rintro _ ⟨m, ⟨⟨a, ha⟩, hja⟩, rfl⟩
      replace hja : j a = m := hja
      exact ⟨⟨a, (hb a ha).1 (hja ▸ m.2)⟩, congrArg e (Subtype.ext hja)⟩
    rw [this]
    exact e.isOpenMap _ (hj.isOpen_range.preimage continuous_subtype_val)
  have hclopen : IsClopen (range g) := ⟨(isCompact_range hgc).isClosed, hopen⟩
  -- so it consists of whole tori
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let I : Set (Fin k) := {l | (l, ((1 : Circle), (1 : Circle))) ∈ range g}
  have hI : range g = I ×ˢ univ := by
    ext ⟨l, t⟩
    have hslice : IsClopen {t : Circle × Circle | (l, t) ∈ range g} :=
      hclopen.preimage (Continuous.prodMk_right l)
    rw [mem_prod, and_iff_left (mem_univ _)]
    constructor
    · exact fun h => (hslice.eq_univ ⟨t, h⟩).ge (mem_univ ((1 : Circle), (1 : Circle)))
    · exact fun h => (hslice.eq_univ ⟨_, h⟩).ge (mem_univ t)
  let eI : ↥I ≃ₜ Fin (Nat.card I) :=
    ⟨Finite.equivFin I, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  exact ⟨_, ⟨(((hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hI)).trans (Homeomorph.Set.prod I univ)).trans
      (eI.prodCongr (Homeomorph.Set.univ _))⟩⟩

/-- A prime manifold has a residually finite group, given this for irreducible manifolds. -/
private theorem residuallyFinite_of_isPrime
    (hirr : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
      HasToroidalBoundary M → ∀ x : M, Group.ResiduallyFinite (FundamentalGroup M x))
    (P : OrientedManifold.{0} 3) [CompactSpace P.carrier] [ConnectedSpace P.carrier]
    (hP : IsPrime P) (hbd : HasToroidalBoundary P.carrier) (x : P.carrier) :
    Group.ResiduallyFinite (FundamentalGroup P.carrier x) := by
  have hm := P.isTopologicalManifold
  have := hm.t2Space
  have := hm.secondCountableTopology
  by_cases hi : IsIrreducible P.carrier
  · obtain ⟨cs, hsm⟩ := exists_smoothStructure_halfSpace hm
    let := cs
    have : IsManifold (𝓡∂ 3) ∞ P.carrier := hsm
    have : IsManifold (𝓡∂ 3) 1 P.carrier := IsManifold.of_le (n := ∞) (by simp)
    exact hirr P.carrier (Bridge.isOrientableB_halfSpace_of_isOrientableManifold
      (Export.isOrientableManifold_of_orientation (n := 3) (by norm_num) hm P.orientation))
      hi hbd x
  · obtain ⟨c, hc, hcb⟩ : ∃ c : sphere (0 : E3) 1 × ℝ → P.carrier,
        IsOpenEmbedding c ∧ ¬ BoundsBall (range fun y => c (y, 0)) := by
      by_contra hne
      exact hi fun c hc => by_contra fun hb => hne ⟨c, hc, hb⟩
    have hsep := fun (d : sphere (0 : E3) 1 × ℝ → P.carrier) (hd : IsOpenEmbedding d) =>
      KneserMilnor.boundsBall_of_isPrime hP hd
    obtain ⟨e⟩ := KneserMilnor.nonempty_homeomorph_circle_prod_sphere_of_nonseparating hsep hc
      (by_contra fun hs => hcb (hsep c hc hs)) hcb
    have : SimplyConnectedSpace (sphere (0 : E3) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    obtain ⟨f⟩ := AlgebraicTopology.nonempty_fundamentalGroup_circle_prod_mulEquiv
      (sphere (0 : E3) 1) (e x)
    have := Multiplicative.residuallyFinite_int
    exact Group.residuallyFinite_of_mulEquiv
      ((FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans f).symm

/-- An iterated connected sum of primes with empty or toroidal boundary has a residually finite
group, given this for irreducible manifolds. -/
private theorem residuallyFinite_of_isIteratedConnectedSum
    (hirr : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
      HasToroidalBoundary M → ∀ x : M, Group.ResiduallyFinite (FundamentalGroup M x)) :
    ∀ (L : List (OrientedManifold.{0} 3)) (M : OrientedManifold.{0} 3),
      CompactSpace M.carrier → ConnectedSpace M.carrier → L ≠ [] → (∀ P ∈ L, IsPrime P) →
      HasToroidalBoundary M.carrier → IsIteratedConnectedSum L M →
      ∀ z : M.carrier, Group.ResiduallyFinite (FundamentalGroup M.carrier z)
  | [], _, _, _, h, _, _, _, _ => absurd rfl h
  | [P], M, hc, hcc, _, hpr, ⟨k, ⟨f⟩⟩, ⟨e, _⟩, z => by
    have := e.symm.compactSpace
    have := e.symm.surjective.connectedSpace e.symm.continuous
    have hbd : HasToroidalBoundary P.carrier :=
      ⟨k, ⟨((e.image (TopManifold.boundary 3 P.carrier)).trans
        (Homeomorph.setCongr (TopManifold.image_boundary e))).trans f⟩⟩
    exact @Group.residuallyFinite_of_mulEquiv _ _ _ _
      (residuallyFinite_of_isPrime hirr P (hpr P List.mem_cons_self) hbd (e.symm z))
      (FundamentalGroup.mulEquivOfHomotopyEquiv e.symm.toHomotopyEquiv z).symm
  | P :: P' :: L, M, hc, hcc, _, hpr, hbd, ⟨K, hK, hsum⟩, z => by
    obtain ⟨⟨hPc, hPcc⟩, hKc, hKcc⟩ := KneserMilnor.compactSpace_connectedSpace_summands hsum
    have := M.isTopologicalManifold.t2Space
    obtain ⟨i₁, i₂, j₁, j₂, hi₁, hi₂, hj₁, hj₂, -, -, -, -, -⟩ := id hsum
    have hP := residuallyFinite_of_isPrime hirr P (hpr P List.mem_cons_self)
      (hasToroidalBoundary_of_copy P.isTopologicalManifold hbd hi₁ hj₁) (i₁ 0)
    have hK' := residuallyFinite_of_isIteratedConnectedSum hirr (P' :: L) K hKc hKcc (by simp)
      (fun Q hQ => hpr Q (List.mem_cons_of_mem _ hQ))
      (hasToroidalBoundary_of_copy K.isTopologicalManifold hbd hi₂ hj₂) hK (i₂ 0)
    obtain ⟨e⟩ := nonempty_coprod_mulEquiv_of_isConnectedSum hsum (i₁ 0) (i₂ 0) z
    have := Monoid.Coprod.residuallyFinite (G := FundamentalGroup P.carrier (i₁ 0))
      (H := FundamentalGroup K.carrier (i₂ 0))
    exact Group.residuallyFinite_of_mulEquiv e

/-- **Reduction to irreducible manifolds.**  If compact connected orientable irreducible
3-manifolds with empty or toroidal boundary have residually finite groups, then so do all compact
connected oriented 3-manifolds with empty or toroidal boundary. -/
theorem residuallyFinite_of_irreducible
    (hirr : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
      HasToroidalBoundary M → ∀ x : M, Group.ResiduallyFinite (FundamentalGroup M x))
    {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (hbd : HasToroidalBoundary N) (x₀ : N) :
    Group.ResiduallyFinite (FundamentalGroup N x₀) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have : IsManifold (𝓡∂ 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have hO := Bridge.isOrientableManifold_of_isOrientableB_halfSpace (n := 3) (M := N) ⟨o⟩
  obtain ⟨oT⟩ := Export.nonempty_orientation_of_isOrientableManifold hO
  let M : OrientedManifold.{0} 3 :=
    { carrier := N
      isTopologicalManifold := IsTopologicalManifold.ofOther hO.1
      orientation := oT }
  have : CompactSpace M.carrier := ‹CompactSpace N›
  have : ConnectedSpace M.carrier := ‹ConnectedSpace N›
  by_cases hS : Nonempty (M.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  · obtain ⟨e⟩ := hS
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    have : SimplyConnectedSpace N := e.toHomotopyEquiv.simplyConnectedSpace
    infer_instance
  obtain ⟨L, hL, hmem, hsum⟩ := KneserMilnor.exists_prime_decomposition M hS
    (KneserMilnor.exists_bound_nonplanarParts M.carrier M.isTopologicalManifold)
  exact residuallyFinite_of_isIteratedConnectedSum hirr L M ‹_› ‹_› hL
    (fun P hP => (hmem P hP).2.2.2) hbd hsum x₀

end Manifold3

end
