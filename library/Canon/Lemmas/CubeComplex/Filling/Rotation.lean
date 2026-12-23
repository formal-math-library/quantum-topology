/-
The rotation family of a prepared system.
-/
import Canon.Lemmas.CubeComplex.Filling.LinkedPath
import Canon.Lemmas.CubeComplex.Filling.PrepareCores
import Canon.Lemmas.CubeComplex.Filling.System
import Canon.Lemmas.GroupTheory.DehnFilling.RotationFamily

/-!
# Rotations about the cores of a prepared system

On the vertices of a prepared system, with the distance of the graph, the gate maps to the cores
are contracting projections with bounded mutual projections: with a deep family they form a
rotation family, with a constant that depends on the four-point and overlap constants only.
The groups of a deep family act coboundedly on their cores, uniformly in the core.

## Main results

* `CubeComplex.HalfspaceSystem.graphMetric`: the distance of the graph.
* `CubeComplex.HalfspaceSystem.IsGate.contracting`: gates contract.
* `CubeComplex.Filling.Setting.IsPrepared.exists_isRotationFamily`: the rotation family.
* `CubeComplex.HalfspaceSystem.exists_dist_smul_le_of_cofinite`,
  `CubeComplex.Filling.Setting.IsPrepared.exists_dist_smul_le`: cobounded rotation groups.
-/

open MulAction Pointwise

universe u

namespace CubeComplex.HalfspaceSystem

/-- The vertices of a halfspace system with the distance of its graph. -/
@[instance_reducible]
noncomputable def graphMetric {V P : Type*} [Nonempty V] (X : HalfspaceSystem V P) :
    PseudoMetricSpace V where
  dist v w := (X.graph.dist v w : ℝ)
  dist_self v := by simp
  dist_comm v w := by rw [SimpleGraph.dist_comm]
  dist_triangle u v w := by exact_mod_cast (connected_graph (X := X)).dist_triangle

variable {G V P : Type*} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}

/-- A group carrying steps to steps acts isometrically for the distance of the graph. -/
theorem isIsometricSMul_graphMetric [Nonempty V]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) :
    letI := X.graphMetric
    IsIsometricSMul G V := by
  let _ := X.graphMetric
  refine ⟨fun g => Isometry.of_dist_eq fun v w => ?_⟩
  change ((X.graph.dist (g • v) (g • w) : ℕ) : ℝ) = (X.graph.dist v w : ℝ)
  rw [dist_smul hstep]

/-- Two gates are close, or nearly on a geodesic between the vertices. -/
theorem IsGate.contracting {δ : ℕ}
    (hδ : ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
      max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ)
    {A : Set V} {v w g g' : V} (hg : X.IsGate A v g) (hg' : X.IsGate A w g') :
    X.graph.dist g g' ≤ δ ∨ X.graph.dist v g + X.graph.dist g g' + X.graph.dist g' w ≤
      X.graph.dist v w + δ := by
  have h₁ := hg.dist_eq hg'.1
  have h₂ := hg'.dist_eq hg.1
  rw [X.graph.dist_comm (u := g') (v := g), X.graph.dist_comm (u := w) (v := g)] at h₂
  have h₃ := hδ v g g' w
  rw [X.graph.dist_comm (u := g') (v := w)] at h₃ ⊢
  omega

omit [MulAction G P] in
/-- Convex sets with bounded overlaps and an equivariant family of subgroups moving their points
far form a rotation family. -/
theorem HasBoundedOverlaps.exists_isRotationFamily [Nonempty V] {ι : Type*} [MulAction G ι]
    {C : ι → Set V} {δ B L : ℕ} (hP : X.HasBoundedOverlaps C δ B)
    (hsm : ∀ (g : G) i, ∀ v ∈ C i, g • v ∈ C (g • i)) {N : ι → Subgroup G}
    (hstab : ∀ i, N i ≤ stabilizer G i)
    (hconj : ∀ (g : G) i, ∀ h ∈ N i, g * h * g⁻¹ ∈ N (g • i))
    (hdist : ∀ i, ∀ h ∈ N i, h ≠ 1 → ∀ v ∈ C i, L ≤ X.graph.dist v (h • v)) :
    letI := X.graphMetric
    ∃ π : ι → V → V, (∀ i v, X.IsGate (C i) v (π i v)) ∧
      DehnFilling.IsRotationFamily C π N (δ + B + 1 : ℕ) L := by
  let _ := X.graphMetric
  choose π hπ using fun i v => (hP.convex i).exists_isGate (hP.nonempty i) v
  refine ⟨π, hπ, ?_⟩
  refine
    { one_le := by exact_mod_cast Nat.le_add_left 1 (δ + B)
      smul_eq := fun g i => Set.ext fun v => ⟨fun hv => ⟨g⁻¹ • v, ?_, smul_inv_smul g v⟩, ?_⟩
      proj_mem := fun i v => (hπ i v).1
      dist_proj_le := fun i v y hy => ?_
      contracting := fun i v w => ?_
      proj_bounded := fun i j hij v hv w hw => ?_
      conj_mem := hconj
      smul_eq_self := fun i h hh => mem_stabilizer_iff.1 (hstab i hh)
      le_dist_smul := fun i h hh hne y hy => Nat.cast_le.2 (hdist i h hh hne y hy) }
  · simpa using hsm g⁻¹ _ v hv
  · rintro ⟨w, hw, rfl⟩
    exact hsm g i w hw
  · exact Nat.cast_le.2 ((Nat.le_add_right _ _).trans_eq ((hπ i v).dist_eq hy))
  · rcases (hπ i v).contracting hP.fourPoint (hπ i w) with h | h
    · exact Or.inl (Nat.cast_le.2 (h.trans (by omega)))
    · have h' : X.graph.dist v (π i v) + X.graph.dist (π i v) (π i w) +
          X.graph.dist (π i w) w ≤ X.graph.dist v w + (δ + B + 1) := by omega
      refine Or.inr ?_
      change (X.graph.dist v (π i v) : ℝ) + X.graph.dist (π i v) (π i w) +
        X.graph.dist (π i w) w ≤ X.graph.dist v w + _
      exact_mod_cast h'
  · refine Nat.cast_le.2 ?_
    exact (hP.overlap i j hij v hv w hw _ _ (hπ i v) (hπ i w)).trans (by omega)

/-- Equivariant subgroups of finite index in the stabilisers of cofinite sets are uniformly
cobounded on the sets. -/
theorem exists_dist_smul_le_of_cofinite {ι : Type*} [MulAction G ι]
    [Finite (orbitRel.Quotient G ι)]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    {C : ι → Set V} (hsm : ∀ (g : G) i, ∀ v ∈ C i, g • v ∈ C (g • i))
    (hcof : ∀ i, ∃ F : Set V, F.Finite ∧ ∀ v ∈ C i, ∃ g ∈ stabilizer G i, g • v ∈ F)
    {N : ι → Subgroup G} (hconj : ∀ (g : G) i, ∀ h ∈ N i, g * h * g⁻¹ ∈ N (g • i))
    (hrel : ∀ i, (N i).relIndex (stabilizer G i) ≠ 0) :
    ∃ D : ℕ, ∀ i, ∀ y ∈ C i, ∀ z ∈ C i, ∃ h ∈ N i, X.graph.dist z (h • y) ≤ D := by
  classical
    choose F hF hF' using hcof
  let rep : orbitRel.Quotient G ι → ι := fun o => o.out
  have hfin : ∀ o, Finite (stabilizer G (rep o) ⧸ (N (rep o)).subgroupOf (stabilizer G (rep o))) :=
    fun o => Nat.finite_of_card_ne_zero (hrel (rep o))
  let E : orbitRel.Quotient G ι → Set V := fun o =>
    ⋃ q : stabilizer G (rep o) ⧸ (N (rep o)).subgroupOf (stabilizer G (rep o)),
      ((q.out : G)⁻¹ • ·) '' F (rep o)
  have hE : ∀ o, (E o).Finite := fun o =>
    Set.finite_iUnion fun _ => (hF _).image _
  obtain ⟨D, hD⟩ := (Set.finite_iUnion fun o =>
    ((hE o).prod (hE o)).image fun x : V × V => X.graph.dist x.1 x.2).bddAbove
  refine ⟨D, fun i y hy z hz => ?_⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G ι) i)
  simp only at hg
  have hgi : g • i = rep ⟦i⟧ := hg
  -- move a point of the core of the representative into the finite set
  have hmove : ∀ x ∈ C i, ∃ n ∈ N (rep ⟦i⟧), n • g • x ∈ E ⟦i⟧ := by
    intro x hx
    obtain ⟨h, hh, hhx⟩ := hF' _ _ (hgi ▸ hsm g i x hx)
    set q : stabilizer G (rep ⟦i⟧) ⧸ (N (rep ⟦i⟧)).subgroupOf (stabilizer G (rep ⟦i⟧)) :=
      QuotientGroup.mk (⟨h, hh⟩ : stabilizer G (rep ⟦i⟧)) with hq
    refine ⟨(q.out : G)⁻¹ * h, ?_, Set.mem_iUnion.2 ⟨q, h • g • x, hhx, (mul_smul _ _ _).symm⟩⟩
    have := QuotientGroup.eq.1 (q.out_eq.trans hq)
    simpa [Subgroup.mem_subgroupOf] using this
  obtain ⟨a, ha, hay⟩ := hmove y hy
  obtain ⟨b, hb, hbz⟩ := hmove z hz
  refine ⟨g⁻¹ * (b⁻¹ * a) * g, ?_, ?_⟩
  · have h := hconj g⁻¹ _ _ ((N _).mul_mem ((N _).inv_mem hb) ha)
    rwa [inv_inv, ← hgi, inv_smul_smul] at h
  · rw [← dist_smul hstep (b * g)]
    simp only [mul_smul, smul_inv_smul]
    exact hD (Set.mem_iUnion.2 ⟨⟦i⟧, (b • g • z, a • g • y), ⟨hbz, hay⟩, rfl⟩)


end CubeComplex.HalfspaceSystem

namespace CubeComplex.Filling.Setting

open HalfspaceSystem (exists_dist_smul_le_of_cofinite)

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R L : ℕ} {N : ι → Subgroup G}

/-- The gates to the cores and a deep family form a rotation family. -/
theorem IsPrepared.exists_isRotationFamily [Nonempty V] (hS : S.IsPrepared G δ B R)
    (hN : S.IsDeep G N L) :
    letI := S.X.graphMetric
    ∃ π : ι → V → V, (∀ i v, S.X.IsGate (S.core i) v (π i v)) ∧
      DehnFilling.IsRotationFamily S.core π N (δ + B + 1 : ℕ) L := by
  exact (⟨hS.fourPoint, hS.convex_core, hS.core_nonempty, hS.overlap_core, hS.overlap_carrier⟩ :
    S.X.HasBoundedOverlaps S.core δ B).exists_isRotationFamily hS.smul_mem_core hN.le_stabilizer
      hN.conj_mem hN.le_dist

/-- The groups of a deep family are uniformly cobounded on their cores. -/
theorem IsPrepared.exists_dist_smul_le [Nonempty V] (hS : S.IsPrepared G δ B R)
    (hN : S.IsDeep G N L) :
    ∃ D : ℕ, ∀ i, ∀ y ∈ S.core i, ∀ z ∈ S.core i,
      ∃ h ∈ N i, S.X.graph.dist z (h • y) ≤ D := by
  have := hS.finite_cores
  exact exists_dist_smul_le_of_cofinite hS.smul_step hS.smul_mem_core hS.core_cofinite
    hN.conj_mem hN.relIndex_ne_zero

end CubeComplex.Filling.Setting
