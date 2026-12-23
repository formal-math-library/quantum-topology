import Canon.Bridge.Proofs.MullerSkein.Fractions
import Canon.Bridge.Proofs.MullerSkein.Gluing
import Canon.Bridge.Proofs.MullerSkein.Seed
import Canon.Bridge.Proofs.MullerSkein.SeedBounds.Bounds
import Canon.Skein.Muller.Cluster
import Mathlib.Algebra.Field.ULift

/-!
# The seed and the bounds along a comparison isomorphism

When the skein algebra of a marked surface is isomorphic to the Muller algebra of a triangulated
marked surface, edge classes to edge links, it has a skew field of fractions, and in each of them
the seed of the triangulation, with the quantum cluster algebra inside the localised skein algebra
and this inside the quantum upper cluster algebra.

## Main results

* `Canon.IdealTriangulation.exists_isSkewFieldOfFractions_and_seed`.
-/

noncomputable section

open scoped Manifold ContDiff

universe w w'

namespace Canon.IdealTriangulation

open MarkedSurface _root_.Skein.MullerSkein

variable {M : MarkedSurface} (T₂ : IdealTriangulation M) {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : _root_.Manifold.Orientation (𝓡∂ 2) S} {U : TopologicalSpace.Opens S}
  {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
  (T : Surface.IdealTriangulation U F E)

/-- **The seed and the bounds in every skew field of fractions**, along an isomorphism of the
Muller algebra of a triangulated marked surface with the skein algebra that sends the links of
each edge to the class of the edge. -/
theorem exists_isSkewFieldOfFractions_and_seed (hb : M.BoundaryMarked) (hT : IsTriangulation o T)
    (eE : Fin T₂.numEdges ≃ E) (eF : Fin T₂.numFaces ≃ F)
    (hside : ∀ f k, eE (T₂.side f k) = T.side (eF f) k) {R : Type w} [CommRing R] [IsDomain R]
    {v : Rˣ}
    (ψ : MullerAlgebra M R v →ₐ[R] _root_.Skein.MullerSkein o ((U : Set S)ᶜ) R (v ^ 2))
    (hψ : Function.Bijective ψ)
    (hedge : ∀ i L x, T₂.IsEdgeLink i L →
      (IsEdgeClass o v T (eE i) x ↔ x = ψ (MullerAlgebra.mk R v L))) :
    (∃ (K : Type (max w w')) (_ : DivisionRing K) (_ : Algebra R K)
        (φ : _root_.Skein.MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type*} [DivisionRing K] [Algebra R K]
        (φ : _root_.Skein.MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra R K),
          _root_.Skein.MullerSkein.IsTriangulationSeed o v T φ Sd ∧ IsLocalizedAlgebra o v T φ L ∧
          Sd.clusterAlgebra ≤ L ∧ L ≤ Sd.upperClusterAlgebra ∧
          ((∀ x : M.carrier, ∃ p ∈ M.marked, ∃ p' ∈ M.marked,
              p ≠ p' ∧ p ∈ connectedComponent x ∧ p' ∈ connectedComponent x) →
            Sd.clusterAlgebra = L ∧ L = Sd.upperClusterAlgebra) := by
  classical
  obtain ⟨⟨D, _, _, ι₀, Q, hι₀, hQ₀⟩, hall⟩ := exists_seed_and_bounds_any hb v T₂
  choose Ln hLn using fun i => T₂.exists_isEdgeLink hb i
  -- the Muller algebra has common right multiples, as it sits in the torus of the edges
  have hright : ∀ a b : MullerAlgebra M R v, b ≠ 0 → ∃ c d, d ≠ 0 ∧ a * d = b * c := by
    obtain ⟨μ, hμ, hbal, hval⟩ := hb.hasBalancedTraces_any v T₂
    obtain ⟨τ, hτ, hτv, -⟩ := T₂.exists_torusEmbedding hb μ hμ hbal hval
    exact fun a b hb' => BasedQuantumTorus.exists_mul_eq_mul_of_apply_gen hτ
      (x := fun i => MullerAlgebra.mk R v (Ln i)) (fun i => hτv i _ (hLn i)) a
      fun h => hb' (hτ (h.trans (map_zero τ).symm))
  let Ψ := AlgEquiv.ofBijective ψ hψ
  refine ⟨?_, fun {K} _ _ φ hφ => ?_⟩
  · obtain ⟨hinj, hfrac⟩ := hι₀.isSkewFieldOfFractions hright
    let up : D ≃ₐ[R] ULift.{w'} D := ULift.algEquiv.symm
    refine ⟨ULift.{w'} D, inferInstance, inferInstance,
      up.toAlgHom.comp (ι₀.comp Ψ.symm.toAlgHom), up.injective.comp (hinj.comp Ψ.symm.injective),
      fun x => ?_⟩
    obtain ⟨a, b, hb', hx⟩ := hfrac (up.symm x)
    refine ⟨ψ a, ψ b, fun h => hb' (hψ.1 (h.trans (map_zero ψ).symm)), up.symm.injective ?_⟩
    simpa [Ψ, AlgEquiv.ofBijective_symm_apply_apply] using hx
  -- the fractions of the Muller algebra in `K`
  have hι : IsSkewFieldOfFractions (φ.comp ψ).toRingHom := by
    refine ⟨hφ.1.comp hψ.1, fun x => ?_⟩
    obtain ⟨a, b, hb', rfl⟩ := hφ.2 x
    refine ⟨Ψ.symm a, Ψ.symm b, fun h => hb' (Ψ.symm.injective (h.trans (map_zero Ψ.symm).symm)),
      ?_⟩
    show φ a * (φ b)⁻¹ = φ (Ψ (Ψ.symm a)) * (φ (Ψ (Ψ.symm b)))⁻¹
    rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply]
  obtain ⟨⟨Q', hQ⟩, hQall⟩ := hall (φ.comp ψ) (hι₀.of_isSkewFieldOfFractions hι)
  obtain ⟨e, -, hcomp, ⟨hlo, hup⟩, heq⟩ := hQall Q' hQ
  have he : ∀ i, eE i ∈ T₂.gluing.interiorEdges.map eE.toEmbedding ↔ i ∈ T₂.gluing.interiorEdges :=
    fun i => by
    simp
  have hint : ∀ i, i ∈ T₂.gluing.interiorEdges ↔ ¬T.IsBoundaryEdge (eE i) :=
    T₂.gluing.mem_interiorEdges_iff eE eF hside
  refine ⟨T₂.gluing.interiorEdges.map eE.toEmbedding, Cluster.QuantumSeed.ofOther eE he Q', e.range,
    ⟨hT, hφ, fun a => ?_, fun x hx => ⟨fun a => ?_, fun a b hb' hb'' => ?_, ?_, fun a => ?_⟩⟩,
    ⟨hT, hφ, ?_⟩, ?_, ?_, fun h2 => ?_⟩
  · obtain ⟨i, rfl⟩ := eE.surjective a
    exact ⟨_, (hedge i (Ln i) _ (hLn i)).2 rfl⟩
  · obtain ⟨i, rfl⟩ := eE.surjective a
    rw [he, hint]
  · obtain ⟨i, rfl⟩ := eE.surjective a
    obtain ⟨j, rfl⟩ := eE.surjective b
    show Q'.B (eE.symm (eE i)) ((Cluster.QuantumSeed.indexEquiv eE he).symm ⟨eE j, hb''⟩) = _
    rw [hQ.2.1, eE.symm_apply_apply]
    show -T₂.gluing.skewAdjacency i _ = T.skewAdjacency (eE i) (eE j)
    rw [Cluster.QuantumSeed.coe_indexEquiv_symm, eE.symm_apply_apply,
      T₂.gluing.skewAdjacency_eq_neg_of_labelling eE eF hside, neg_neg]
    rfl
  · ext a b
    show Q'.Λ (eE.symm a) (eE.symm b) = _
    rw [hQ.2.2.1, T₂.gluing.orientationMatrix_eq_of_labelling eE eF hside, eE.apply_symm_apply,
      eE.apply_symm_apply]
    rfl
  · obtain ⟨i, rfl⟩ := eE.surjective a
    show Q'.M (Pi.single (eE i) 1 ∘ eE) = φ (x (eE i))
    rw [(hedge i (Ln i) _ (hLn i)).1 (hx _),
      show (Pi.single (eE i) (1 : ℤ) : E → ℤ) ∘ eE = Pi.single i 1 by
        funext j; simp [Pi.single_apply]]
    exact (hQ.2.2.2 i).2 _ (hLn i)
  · refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨y, rfl⟩
      have hsurj : Function.Surjective (LocalizedSkeinAlgebra.ofFree M R v) :=
        RingQuot.mkAlgHom_surjective R _
      obtain ⟨z, rfl⟩ := hsurj y
      induction z using FreeAlgebra.induction with
      | grade0 r =>
        simp
      | mul a b ha hb => simpa [map_mul] using mul_mem ha hb
      | add a b ha hb => simpa [map_add] using add_mem ha hb
      | grade1 z =>
        rcases z with y | ⟨L, hL⟩
        · refine Algebra.subset_adjoin (Or.inl ⟨ψ y, ?_⟩)
          exact (AlgHom.congr_fun hcomp y).symm
        · obtain ⟨i, L', n, hi, hL', hn⟩ := T₂.exists_isEdgeLink_of_isBoundaryCurve hb hL R v
          have hbd : T.IsBoundaryEdge (eE i) :=
            (T₂.gluing.isBoundaryEdge_iff_existsUnique eE eF hside i).1 hi
          have hmem : (φ (ψ (MullerAlgebra.mk R v L')))⁻¹ ∈ IsLocalizedAlgebra.adjoinInv φ
              {x | ∃ a, T.IsBoundaryEdge a ∧ IsEdgeClass o v T a x} :=
            Algebra.subset_adjoin (Or.inr ⟨_, ⟨eE i, hbd, (hedge i L' _ hL').2 rfl⟩, rfl⟩)
          have h1 : e (LocalizedSkeinAlgebra.ofFree M R v (FreeAlgebra.ι R (.inr ⟨L, hL⟩))) *
              φ (ψ (MullerAlgebra.mk R v L)) = 1 := by
            rw [← AlgHom.comp_apply φ ψ, ← hcomp, AlgHom.comp_apply, ← map_mul]
            exact (congrArg e ((map_mul _ _ _).symm.trans ((LocalizedSkeinAlgebra.ofFree_rel
              (.inr (.inr (.inr (.inr ⟨⟨L, hL⟩, rfl, rfl⟩))))).trans (map_one _)))).trans
                (map_one e)
          show e (LocalizedSkeinAlgebra.ofFree M R v (FreeAlgebra.ι R (.inr ⟨L, hL⟩))) ∈ _
          rw [hn, map_smul, map_smul, mul_smul_comm] at h1
          have h2 := eq_inv_of_mul_eq_one_left ((smul_mul_assoc _ _ _).trans h1)
          have h3 := Subalgebra.smul_mem (IsLocalizedAlgebra.adjoinInv φ
            {x | ∃ a, T.IsBoundaryEdge a ∧ IsEdgeClass o v T a x}) hmem
            (((v ^ n)⁻¹ : Rˣ) : R)
          rw [← h2, smul_smul, Units.inv_mul, one_smul] at h3
          exact h3
    · rintro _ (⟨y, rfl⟩ | ⟨y, ⟨a, ha, hy⟩, rfl⟩)
      · obtain ⟨y, rfl⟩ := hψ.2 y
        exact ⟨_, AlgHom.congr_fun hcomp y⟩
      · obtain ⟨i, rfl⟩ := eE.surjective a
        obtain ⟨L, hL, hLb⟩ := T₂.exists_isEdgeLink_isBoundaryCurve hb
          (T₂.isBoundary_of_notMem_interiorEdges fun h => (hint i).1 h ha)
        obtain ⟨u, hu⟩ := isUnit_toLocalized_boundaryCurve (R := R) (v := v) L hLb
        refine ⟨↑u⁻¹, eq_inv_of_mul_eq_one_left ?_⟩
        show e ↑u⁻¹ * φ y = 1
        rw [(hedge i L y hL).1 hy, ← AlgHom.comp_apply φ ψ, ← hcomp, AlgHom.comp_apply, ← hu,
          ← map_mul, u.inv_mul, map_one]
  · exact (Cluster.QuantumSeed.clusterAlgebra_ofOther eE he Q').trans_le hlo
  · exact hup.trans_eq (Cluster.QuantumSeed.upperClusterAlgebra_ofOther eE he Q').symm
  · rw [Cluster.QuantumSeed.clusterAlgebra_ofOther, Cluster.QuantumSeed.upperClusterAlgebra_ofOther]
    exact heq h2

end Canon.IdealTriangulation

end
