/-
Tests for the Cheeger–Chern–Simons invariant of boundary-unipotent representations.
-/
import Canon.Gauge.CheegerChernSimons.Invariant
import Canon.Gauge.CheegerChernSimons.Sanity
import Canon.Gauge.ChernSimons.Witnesses.Unitary
import Canon.Gauge.ChernSimonsInvariantOfRepresentation
import Canon.Lemmas.Gauge.CheegerChernSimons.ClassSum
import Canon.Lemmas.Gauge.CheegerChernSimons.SolidTorus
import Canon.Lemmas.Gauge.Inclusion
import Canon.Lemmas.FurtherNotions.ComplexVolume.ClassValue
import Canon.Lemmas.Ptolemy.LensSpaceValue
import Canon.Lemmas.Ptolemy.SymPowerDerivative
import Canon.Lemmas.Ptolemy.SymPowerUnipotent
import Canon.Published3.Manifold3.SolidTorus

/-!
# Tests for `Gauge.IsCheegerChernSimonsInvariant`

* Exactly the boundary-unipotent representations have an invariant, and each has one. It is a sum of
  integrals that does not depend on the filling of the bar resolution, on the classifying map and on
  the fundamental cycle.
* The invariant is the Chern–Simons integral of the source: it is the value of the flat connections
  of the representation that are unipotent on the boundary, and of all its flat connections on a
  manifold without boundary.
* The invariant is the regulator of the source: for a generically decorated representation on an
  ordered triangulation it is the regulator of the signed sum of the tuples of cosets.
* The trivial representation, and every representation in upper unitriangular matrices, has the
  invariant zero. The invariant is unchanged by conjugation, changes sign with the orientation and
  is multiplied by `(n + 1).choose 3` by the irreducible representation of `SL(2, ℂ)`.
* On the solid torus the representation with value `a` on the longitude has an invariant if and only
  if `a` is conjugate to an upper unitriangular matrix. The lens space `L(4, 1)` has a
  representation with the invariant `π²`; for the other orientation the invariant is `-π²`, another
  class.
-/

noncomputable section

namespace Gauge.CheegerChernSimonsInvariantSanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Set Matrix

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ} {x₀ : M}
  (o : Manifold.Orientation (𝓡∂ 3) M) (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ)
  (v : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2))

/-- The invariant is the value of the Chern–Simons integral: `v` is the invariant of `ρ` if and
only if it is the value of a flat connection with strictly upper triangular boundary values whose
holonomy is conjugate to `ρ`. -/
theorem isCheegerChernSimonsInvariant_iff_exists_connection :
    IsCheegerChernSimonsInvariant o ρ v ↔
      ∃ (A : Connection (𝓡∂ 3) M (specialLinearMker n))
        (σ : FundamentalGroup M x₀ →* specialLinearMker n) (P : SpecialLinearGroup (Fin n) ℂ),
        A.IsFlat ∧ A.IsUnipotentOnBoundary ∧ A.HasHolonomy x₀ σ ∧
          (∀ p, (σ p : Matrix (Fin n) (Fin n) ℂ) = ↑(P * ρ p * P⁻¹)) ∧
          cheegerChernSimons o A = v := by
  rw [isCheegerChernSimonsInvariant_iff]
  exact ⟨fun h => h.2, fun ⟨A, σ, P, hf, hu, hh, hc, hv⟩ =>
    ⟨Connection.IsUnipotentOnBoundary.isUnipotentOn_of_hasHolonomy hu hf hh P hc,
      A, σ, P, hf, hu, hh, hc, hv⟩⟩

/-- Every boundary-unipotent representation has one invariant; the others have none. -/
theorem existsUnique_isCheegerChernSimonsInvariant_iff :
    (∃! v, IsCheegerChernSimonsInvariant o ρ v) ↔
      FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ := by
  simp only [isCheegerChernSimonsInvariant_iff]
  refine ⟨fun ⟨v, hv, _⟩ => hv.1, fun h => ?_⟩
  obtain ⟨v, hv⟩ := exists_isFlatConnectionValue_of_isUnipotentOn o x₀ ρ h
  exact ⟨v, hv, fun w hw => hw.eq_of_compactSpace hv⟩

/-- The choices are harmless: the invariant of a boundary-unipotent representation is a sum of
integrals over chains of matrices, and every filling of the bar resolution, every classifying map
and every fundamental cycle give it. -/
theorem isCheegerChernSimonsInvariant_iff_forall
    (hρ : FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ) :
    IsCheegerChernSimonsInvariant o ρ v ↔
      ∀ S, IsBarFilling S → ∀ (τ : PathTransport M (SpecialLinearGroup (Fin n) ℂ)) a z,
        (∀ {x y : M} (γ : Path x y), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
          τ.toFun γ ∈ Ptolemy.unipotentSubgroup n) →
        (∀ γ : Path x₀ x₀, τ.toFun γ =
          a * ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) * a⁻¹) →
        Manifold.IsFundamentalCycle o z →
          v = QuotientAddGroup.mk (z.sum fun s m =>
            m * (S 3 fun i => τ.edgeValue s i.castSucc i.succ).integral) := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨c, hc, -⟩ := existsUnique_isCheegerChernSimonsClass n
  have key : ∀ {S} (_ : IsBarFilling S) {τ : PathTransport M (SpecialLinearGroup (Fin n) ℂ)}
      (_ : ∀ {x y : M} (γ : Path x y), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
        τ.toFun γ ∈ Ptolemy.unipotentSubgroup n) {z} (_ : Manifold.IsFundamentalCycle o z),
      c (relativeGroupHomology.ofChain _ 3
        (z.mapDomain fun s i => τ.edgeValue s i.castSucc i.succ)) =
          QuotientAddGroup.mk (z.sum fun s m =>
            m * (S 3 fun i => τ.edgeValue s i.castSucc i.succ).integral) := fun hS τ hτ z hz =>
    (hc.apply_ofChain hS (relativeGroupChains.d_mk_edges hτ hz)).trans
      (congrArg _ (Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring))
  constructor
  · intro h S hS τ a z hτN hτρ hz
    rw [← key hS hτN hz]
    exact ((existsUnique_isCheegerChernSimonsInvariant_iff o ρ).2 hρ).unique h
      ⟨c, _, hc, ⟨τ, a, z, hτN, hτρ, hz, rfl⟩, rfl⟩
  · intro h
    obtain ⟨τ, hτN, a, hτρ⟩ := hρ.exists_pathTransport
    obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace o
    obtain ⟨S, hS⟩ := exists_isBarFilling n
    exact ⟨c, _, hc, ⟨τ, a, z, hτN, hτρ, hz, rfl⟩,
      (key hS hτN hz).trans (h S hS τ a z hτN hτρ hz).symm⟩

/-- Without boundary the invariant is the source's integral for a closed manifold. -/
theorem isCheegerChernSimonsInvariant_iff_of_boundary_eq_empty (hb : (𝓡∂ 3).boundary M = ∅) :
    IsCheegerChernSimonsInvariant o ρ v ↔
      ∃ (A : Connection (𝓡∂ 3) M (specialLinearMker n)) (σ : _) (P : SpecialLinearGroup (Fin n) ℂ),
        A.IsFlat ∧ A.HasHolonomy x₀ σ ∧
        (∀ p, (σ p : Matrix (Fin n) (Fin n) ℂ) = ↑(P * ρ p * P⁻¹)) ∧
        v = QuotientAddGroup.mk (1 / 2 * Manifold.integral (𝓡∂ 3) o (chernSimons.form A)) := by
  rw [isCheegerChernSimonsInvariant_iff_exists_connection]
  constructor
  · rintro ⟨A, σ, P, hf, -, hh, hc, rfl⟩
    exact ⟨A, σ, P, hf, hh, hc, CheegerChernSimonsSanity.cheegerChernSimons_eq_integral o A⟩
  · rintro ⟨A, σ, P, hf, hh, hc, rfl⟩
    exact ⟨A, σ, P, hf,
      CheegerChernSimonsSanity.isUnipotentOnBoundary_of_boundary_eq_empty hb A, hh, hc,
      CheegerChernSimonsSanity.cheegerChernSimons_eq_integral o A⟩

/-- The invariant changes sign with the orientation. -/
theorem isCheegerChernSimonsInvariant_neg :
    IsCheegerChernSimonsInvariant (-o) ρ (-v) ↔ IsCheegerChernSimonsInvariant o ρ v := by
  simp only [isCheegerChernSimonsInvariant_iff_exists_connection,
    CheegerChernSimonsSanity.cheegerChernSimons_neg_orientation, neg_inj]

/-- Conjugate representations have the same invariants. -/
theorem isCheegerChernSimonsInvariant_conj (a : SpecialLinearGroup (Fin n) ℂ) :
    IsCheegerChernSimonsInvariant o ((MulAut.conj a).toMonoidHom.comp ρ) v ↔
      IsCheegerChernSimonsInvariant o ρ v := by
  simp only [isCheegerChernSimonsInvariant_iff_exists_connection]
  constructor
  · rintro ⟨A, σ, P, hf, hu, hh, hc, hv⟩
    exact ⟨A, σ, P * a, hf, hu, hh, fun p => (hc p).trans (congrArg Subtype.val
      (show P * (a * ρ p * a⁻¹) * P⁻¹ = P * a * ρ p * (P * a)⁻¹ by group)), hv⟩
  · rintro ⟨A, σ, P, hf, hu, hh, hc, hv⟩
    exact ⟨A, σ, P * a⁻¹, hf, hu, hh, fun p => (hc p).trans (congrArg Subtype.val
      (show P * ρ p * P⁻¹ = P * a⁻¹ * (a * ρ p * a⁻¹) * (P * a⁻¹)⁻¹ by group)), hv⟩

/-- A representation with values in a conjugate of the group of upper unitriangular matrices, such
as the trivial one, has the invariant zero. -/
theorem isCheegerChernSimonsInvariant_zero (P : SpecialLinearGroup (Fin n) ℂ)
    (h : ∀ p, P⁻¹ * ρ p * P ∈ Ptolemy.unipotentSubgroup n) :
    IsCheegerChernSimonsInvariant o ρ 0 := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace o
  obtain ⟨c, hc, -⟩ := existsUnique_isCheegerChernSimonsClass n
  obtain ⟨τ, hτ⟩ := PathTransport.exists_apply_eq_symm (x₀ := x₀)
    (((MulAut.conj P⁻¹).toMonoidHom.comp ρ).codRestrict (Ptolemy.unipotentSubgroup n)
      fun p => by simpa using h p)
  refine ⟨c, 0, hc, ⟨τ.map (Subgroup.subtype _), P⁻¹, z, fun γ _ => (τ.toFun γ).2,
    fun γ => congrArg Subtype.val (hτ γ), hz, ?_⟩, map_zero c⟩
  rw [relativeGroupHomology.ofChain]
  refine .symm ((congrArg _ ((relativeGroupChains.mk_eq_zero_iff _ _).2 fun g hg i => ?_)).trans
    (AlgebraicTopology.cycleClass_zero _ _))
  classical
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  exact (τ.edgeValue s i.castSucc i.succ).2

/-- For a unitary representation with Chern–Simons invariant the class of `r` on a manifold without
boundary the invariant is the class of `4π² r`, read in `SL(n, ℂ)`. -/
theorem isCheegerChernSimonsInvariant_of_isChernSimonsInvariant (hb : (𝓡∂ 3).boundary M = ∅)
    (ρ' : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hρ : ∀ p, (ρ p : Matrix (Fin n) (Fin n) ℂ) = ρ' p) (r : ℝ)
    (h : IsChernSimonsInvariant o ρ' (r : AddCircle (1 : ℝ))) :
    IsCheegerChernSimonsInvariant o ρ (QuotientAddGroup.mk (4 * (π : ℂ) ^ 2 * r)) := by
  obtain ⟨A, a, hf, hh, hr⟩ := h
  have hle : Matrix.specialUnitaryGroup (Fin n) ℂ ≤ specialLinearMker n :=
    specialUnitaryGroup_le_mker_det
  let a' : SpecialLinearGroup (Fin n) ℂ := ⟨a, (Matrix.mem_specialUnitaryGroup_iff.1 a.2).2⟩
  refine (isCheegerChernSimonsInvariant_iff_exists_connection _ _ _).2 ⟨A.ofLE hle,
    (Submonoid.inclusion hle).comp ((MulAut.conj a).toMonoidHom.comp ρ'), a',
    (A.isFlat_ofLE_iff hle).2 hf,
    CheegerChernSimonsSanity.isUnipotentOnBoundary_of_boundary_eq_empty hb _, hh, fun p => ?_, ?_⟩
  · have hinv : ((a⁻¹ : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        ((a'⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
      left_inv_eq_right_inv (a := (a : Matrix (Fin n) (Fin n) ℂ))
        (congrArg Subtype.val (inv_mul_cancel a)) (congrArg Subtype.val (mul_inv_cancel a'))
    change (a : Matrix (Fin n) (Fin n) ℂ) * ρ' p * (↑(a⁻¹) : Matrix (Fin n) (Fin n) ℂ) = _
    rw [hinv, ← hρ]
    rfl
  · obtain ⟨k, hk⟩ := QuotientAddGroup.eq.1 hr
    simp only [zsmul_eq_mul, mul_one] at hk
    have hre : ((chernSimons o A).re : ℂ) = chernSimons o A := by
      rw [chernSimons_eq_ofReal_of_le_unitaryGroup specialUnitaryGroup_le_unitaryGroup o A,
        Complex.ofReal_re]
    refine QuotientAddGroup.eq.2 ⟨k, ?_⟩
    change k • (4 * (π : ℂ) ^ 2) = -(4 * (π : ℂ) ^ 2 * chernSimons o A) + 4 * (π : ℂ) ^ 2 * r
    have hkC := congrArg (fun t : ℝ => (t : ℂ)) hk
    push_cast at hkC
    rw [zsmul_eq_mul, ← hre]
    linear_combination (4 : ℂ) * (π : ℂ) ^ 2 * hkC

/-- The irreducible representation of `SL(2, ℂ)` in `SL(n, ℂ)` multiplies the invariant by
`(n + 1).choose 3`. -/
theorem isCheegerChernSimonsInvariant_symPowerRep
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin 2) ℂ)
    (h : IsCheegerChernSimonsInvariant o ρ v) (n : ℕ) :
    IsCheegerChernSimonsInvariant o ((Ptolemy.symPowerRep n).comp ρ) ((n + 1).choose 3 • v) := by
  rw [isCheegerChernSimonsInvariant_iff] at h ⊢
  exact Ptolemy.isFlatConnectionValue_symPowerRep h n (Ptolemy.isUnipotentOn_symPowerRep h.1 n)

/-- The relative class: for a generically decorated representation on an ordered triangulation
the invariant is the regulator of `∑ ε_t (g₀ N, g₁ N, g₂ N, g₃ N)`, the signed tuples of the
cosets at the vertices of a lift of each tetrahedron, which are the fundamental class of the
decorated representation. -/
theorem isCheegerChernSimonsInvariant_regulatorHom_sum_cosetClass {τ : Type*} [Fintype τ]
    (g : TetrahedralGluing τ) (hord : g.IsOrdered)
    (h : g.space ≃ₜ BoundaryCollapse M)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) (ε : τ → ℤ)
    (hε : Ptolemy.HasSigns o g (g.complementMap h hcone) ε) (hn : 2 ≤ n)
    {c ℓ : τ → Ptolemy.Index n → ℂ} (hc : c ∈ Ptolemy.variety g n)
    (hℓ : Ptolemy.IsLogarithm g c ℓ)
    (d : Ptolemy.DecoratedRepresentation g (g.complementMap h hcone) x₀ n) (hco : d.HasCoordinates c)
    (ξ : ∀ t, Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) :
    IsCheegerChernSimonsInvariant o d.rep
      (ExtendedBloch.regulatorHom (∑ t, ε t • Ptolemy.cosetClass (d.coset t (ξ t)))) := by
  have key := Ptolemy.isFlatConnectionValue_regulatorHom g o hord h hcone ε hε hn hc hℓ d hco
  rw [isCheegerChernSimonsInvariant_iff]
  rwa [d.sum_zsmul_simplexElement hn hord ε
    (fun f => Ptolemy.HasSigns.partner_eq_neg_complementMap hord hε f) hc hco hℓ ξ] at key

end Manifold

/-- On the solid torus the representation that sends the longitude to `a` has an invariant if and
only if `a` is conjugate to an upper unitriangular matrix, and then the invariant is zero. -/
theorem isCheegerChernSimonsInvariant_solidTorus_iff {n : ℕ} (a : SpecialLinearGroup (Fin n) ℂ)
    (v : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) :
    IsCheegerChernSimonsInvariant Published3.SolidTorus.orientation
        (Published3.SolidTorus.rep a) v ↔
      (∃ P, P⁻¹ * a * P ∈ Ptolemy.unipotentSubgroup n) ∧ v = 0 := by
  have key : ∀ P, P⁻¹ * a * P ∈ Ptolemy.unipotentSubgroup n →
      IsCheegerChernSimonsInvariant Published3.SolidTorus.orientation
        (Published3.SolidTorus.rep a) 0 := fun P hP =>
    isCheegerChernSimonsInvariant_zero _ _ P fun p => by
      obtain ⟨k, hk⟩ := Published3.SolidTorus.rep_mem_zpowers a p
      have h := (Ptolemy.unipotentSubgroup n).zpow_mem hP k
      rwa [← inv_inv P, inv_inv P⁻¹, conj_zpow, inv_inv, show a ^ k = _ from hk] at h
  constructor
  · intro h
    obtain ⟨P, hP⟩ := (Published3.SolidTorus.isUnipotentOn_rep_iff a).1
      (isCheegerChernSimonsInvariant_iff.1 h).1
    exact ⟨⟨P, hP⟩, ((existsUnique_isCheegerChernSimonsInvariant_iff _ _).2
      (isCheegerChernSimonsInvariant_iff.1 h).1).unique h (key P hP)⟩
  · rintro ⟨⟨P, hP⟩, rfl⟩
    exact key P hP

/-- The representation of the solid torus that sends the longitude to a shear has the invariant zero
and no other; the one that sends it to `diag (2, 1/2)` has none. -/
theorem isCheegerChernSimonsInvariant_solidTorus :
    (∀ v, IsCheegerChernSimonsInvariant Published3.SolidTorus.orientation
      (Published3.SolidTorus.rep Ptolemy.Sanity.shear) v ↔ v = 0) ∧
    ∀ v, ¬ IsCheegerChernSimonsInvariant Published3.SolidTorus.orientation
      (Published3.SolidTorus.rep Ptolemy.Sanity.stretch) v := by
  simp only [isCheegerChernSimonsInvariant_solidTorus_iff]
  refine ⟨fun v => and_iff_right ⟨1, ?_⟩, fun v ⟨⟨P, hP⟩, _⟩ => ?_⟩
  · simpa using Ptolemy.Sanity.unipotentSubgroup_two.1
  · have := Ptolemy.trace_eq_of_conj_mem_unipotentSubgroup hP
    simp [Ptolemy.Sanity.stretch, trace_fin_two] at this

/-- The lens space `L(4, 1)` has a representation with the invariant `π²`, which differs from `-π²`,
the invariant for the opposite orientation. -/
theorem exists_isCheegerChernSimonsInvariant_pi_sq :
    ∃ (o : Manifold.Orientation (𝓡∂ 3) Ptolemy.LensSpace.Space) (x₀ : Ptolemy.LensSpace.Space)
      (ρ : FundamentalGroup Ptolemy.LensSpace.Space x₀ →* SpecialLinearGroup (Fin 2) ℂ),
      (∀ v, IsCheegerChernSimonsInvariant o ρ v ↔ v = QuotientAddGroup.mk ((π : ℂ) ^ 2)) ∧
      (∀ v, IsCheegerChernSimonsInvariant (-o) ρ v ↔ v = QuotientAddGroup.mk (-(π : ℂ) ^ 2)) ∧
      (QuotientAddGroup.mk ((π : ℂ) ^ 2) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) ≠
        QuotientAddGroup.mk (-(π : ℂ) ^ 2) := by
  obtain ⟨o, x₀, ρ, h⟩ := Ptolemy.LensSpace.exists_isFlatConnectionValue_pi_sq
  have key : ∀ v, IsCheegerChernSimonsInvariant o ρ v ↔ v = QuotientAddGroup.mk ((π : ℂ) ^ 2) :=
    fun v => isCheegerChernSimonsInvariant_iff.trans
      ⟨fun hv => hv.eq_of_compactSpace h, fun hv => hv ▸ h⟩
  refine ⟨o, x₀, ρ, key, fun v => ?_, fun h0 => ?_⟩
  · rw [← neg_neg v, isCheegerChernSimonsInvariant_neg, key, neg_neg, neg_eq_iff_eq_neg]
    rfl
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h0)
    rw [zsmul_eq_mul] at hk
    have h1 : ((4 * k + 2 : ℤ) : ℂ) * (π : ℂ) ^ 2 = 0 := by push_cast; linear_combination hk
    have h2 := Int.cast_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right
      (pow_ne_zero _ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)))
    omega

end Gauge.CheegerChernSimonsInvariantSanity

end
