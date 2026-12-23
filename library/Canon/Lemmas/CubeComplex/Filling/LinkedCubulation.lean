/-
Fillings by parity subgroups act properly and cofinitely on halfspace systems.
-/
import Canon.Lemmas.CubeComplex.Agol.ProperCofiniteSystem
import Canon.Lemmas.CubeComplex.Cubulation.Criterion
import Canon.Lemmas.CubeComplex.Filling.LinkedWallCount
import Canon.Lemmas.CubeComplex.Filling.ParitySubgroup
import Canon.Lemmas.CubeComplex.Filling.Rotation

/-!
# The cubulation of a filling

A group acts properly and cofinitely on a halfspace system with cores and linking groups whose
parity kernels detect nearby vertices, and a deep equivariant family of subgroups of finite index
in these kernels generates the normal subgroup `K`. Then the walls of the linked classes cubulate
the quotient by `K`.

## Main results

* `CubeComplex.Agol.hasProperCofiniteSystem_of_halfspaceSystem`: unused hyperplanes can be dropped.
* `CubeComplex.HalfspaceSystem.IsLinking.hasProperCofiniteSystem_quotient`: the filling.
-/

open MulAction CubeComplex.Filling Pointwise
open SimpleGraph (orbit_mk_eq_iff)

universe u

namespace CubeComplex.Agol

/-- A proper cofinite action gives one in which every hyperplane is dual to an edge. -/
theorem hasProperCofiniteSystem_of_halfspaceSystem {G V P : Type u} [Group G] [MulAction G V]
    [MulAction G P] (X : HalfspaceSystem V P)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)) [Nonempty V]
    [Finite (orbitRel.Quotient G V)] (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) : HasProperCofiniteSystem G := by
  have hused : ∀ {a b : V} {p : P}, X.side p a ≠ X.side p b → ∃ v w, X.Step v p w := fun hp => by
    obtain ⟨z, z', hs, -, -⟩ := HalfspaceSystem.exists_step_between hp
    exact ⟨z, z', hs⟩
  let Q : SubMulAction G P :=
    { carrier := {p | ∃ v w, X.Step v p w}
      smul_mem' := fun g p ⟨v, w, h⟩ => ⟨g • v, g • w, hstep g h⟩ }
  let Y : HalfspaceSystem V Q :=
    { side := fun p v => X.side p.1 v
      ext_side := fun v w h => X.ext_side v w fun p => by_contra fun hp => by
        exact hp (h ⟨p, hused hp⟩)
      finite_separating := fun v w =>
        (X.finite_separating v w).preimage Subtype.val_injective.injOn
      exists_step := fun v w hvw => by
        obtain ⟨u, p, hp, hu⟩ := X.exists_step v w hvw
        exact ⟨u, ⟨p, v, u, hu⟩, hp, fun q => (hu q.1).trans
          (Subtype.ext_iff (a2 := (⟨p, v, u, hu⟩ : Q))).symm⟩
      exists_square := fun u v w p q hp hq hcr => by
        have lift : ∀ {a b : V} {r : Q}, (∀ s : Q, X.side s.1 a ≠ X.side s.1 b ↔ s = r) →
            X.Step a r.1 b := fun {a b r} h s =>
          ⟨fun hs => congrArg Subtype.val ((h ⟨s, hused hs⟩).1 hs), fun hs => hs ▸ (h r).2 rfl⟩
        obtain ⟨x, hx⟩ := X.exists_square u v w p.1 q.1 (lift hp) (lift hq) hcr
        exact ⟨x, fun r => (hx r.1).trans Subtype.ext_iff.symm⟩ }
  have hto : ∀ {v w : V} {p : Q}, X.Step v p.1 w → Y.Step v p w := fun h q =>
    (h q.1).trans Subtype.ext_iff.symm
  have hof : ∀ {v w : V} {p : Q}, Y.Step v p w → X.Step v p.1 w := fun {v w p} h s =>
    ⟨fun hs => congrArg Subtype.val ((h ⟨s, hused hs⟩).1 hs), fun hs => hs ▸ (h p).2 rfl⟩
  refine ⟨V, Q, inferInstance, inferInstance, Y, fun g v p w h => hto (hstep g (hof h)),
    inferInstance, inferInstance, fun v => ?_, hstab, fun p => ?_⟩
  · refine ((hnext v).preimage Subtype.val_injective.injOn).subset ?_
    rintro p ⟨w, hw⟩
    exact ⟨w, hof hw⟩
  · obtain ⟨v, w, h⟩ := p.2
    exact ⟨v, w, hto h⟩

end CubeComplex.Agol

namespace CubeComplex.HalfspaceSystem

namespace IsLinking

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {X : HalfspaceSystem V P} {C : ι → Set V} {U N : ι → Subgroup G} {δ B R ρ ρ' L : ℕ}
  {K : Subgroup G}

/-- **Filled groups are cubulated.** -/
theorem hasProperCofiniteSystem_quotient [Nonempty V] [Finite (orbitRel.Quotient G V)]
    [Finite (orbitRel.Quotient G ι)] [K.Normal] (hL : X.IsLinking C U R)
    (hP : X.HasBoundedOverlaps C δ B) (hN : ∀ i, N i ≤ X.parityKernel (U i))
    (hK : K = ⨆ i, N i) (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite)
    (hcof : ∀ i, ∃ F : Set V, F.Finite ∧ ∀ v ∈ C i, ∃ g ∈ stabilizer G i, g • v ∈ F)
    (hconj : ∀ (g : G) i, ∀ h ∈ N i, g * h * g⁻¹ ∈ N (g • i))
    (hrel : ∀ i, (N i).relIndex (stabilizer G i) ≠ 0)
    (hdeep : ∀ i, ∀ h ∈ N i, h ≠ 1 → ∀ v ∈ C i, L ≤ X.graph.dist v (h • v))
    (hbig : 400 * (δ + B + 1) + 12 * δ + 5 ≤ L) (hρ : 40 * (δ + B + 1) ≤ ρ)
    (hR : 1000 * (δ + B + 1) ≤ R) (hR' : 2 * (ρ + ρ') < R)
    (hdet : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i,
      (∀ p : P, X.parityBetween (orbit (U i) p) u v ≠ 0 →
        ∃ q ∈ orbit (U i) p, ∃ z z', X.Step z q z' ∧
          (X.graph.dist u z ≤ ρ ∨ X.graph.dist v z ≤ ρ)) →
      ∃ e ∈ N i, X.graph.dist (e • u) v ≤ ρ') :
    Agol.HasProperCofiniteSystem (G ⧸ K) := by
  classical
  have hc := connected_graph (X := X)
  let _ := X.graphMetric
  have := isIsometricSMul_graphMetric (G := G) hL.smul_step
  have hbig' : 400 * (δ + B + 1) ≤ L := by omega
  have hstabN : ∀ i, N i ≤ stabilizer G i := fun i =>
    ((hN i).trans (parityKernel_le _)).trans (hL.le_stabilizer i)
  obtain ⟨D, hD⟩ := exists_dist_smul_le_of_cofinite hL.smul_step hL.smul_mem hcof hconj hrel
  obtain ⟨π, -, hF⟩ := hP.exists_isRotationFamily hL.smul_mem hstabN hconj hdeep
  have hadj : ∀ (g : G) u v, X.graph.Adj u v → X.graph.Adj (g • u) (g • v) :=
    fun g u v ⟨q, hq⟩ => ⟨g • q, hL.smul_step g hq⟩
  obtain ⟨k, hk⟩ := hF.exists_isCentredHyperbolic_orbitGraph (K := K) (δ := (δ : ℝ)) (D := (D : ℝ))
    hc (fun _ _ => rfl) hadj
    (fun x y z w => by
      change (X.graph.dist x z : ℝ) + X.graph.dist y w ≤ max ((X.graph.dist x y : ℝ) +
        X.graph.dist z w) ((X.graph.dist x w : ℝ) + X.graph.dist y z) + δ
      exact_mod_cast hP.fourPoint x y z w)
    (Nat.cast_nonneg δ) (by exact_mod_cast hbig)
    (fun i y hy z hz => (hD i y hy z hz).imp fun h hh => ⟨hh.1, Nat.cast_le.2 hh.2⟩) hK
  set Γ := X.graph.map (orbitNode K)
  have hk' : Γ.IsCentredHyperbolic k := hk
  -- the quotient group acts coboundedly with finite stabilisers on a locally finite graph
  have hadjQ : ∀ (g : G ⧸ K) (x y : OrbitNode K V), Γ.Adj x y → Γ.Adj (g • x) (g • y) := by
    rintro g x y ⟨hne, u, v, huv, rfl, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    exact ⟨fun h => hne (smul_left_cancel (g : G ⧸ K) h), g • u, g • v, hadj g u v huv,
      (coe_smul_orbitNode g u).symm, (coe_smul_orbitNode g v).symm⟩
  have hball : ∀ x n, {y : OrbitNode K V | Γ.dist x y ≤ n}.Finite := by
    intro x n
    obtain ⟨a, rfl⟩ := orbitNode_surjective x
    refine ((finite_setOf_dist_le hnext a n).image (orbitNode K)).subset fun y hy => ?_
    obtain ⟨w, hw⟩ := hk'.1.exists_walk_length_eq_dist (orbitNode K a) y
    obtain ⟨b, hb, hle⟩ := DehnFilling.exists_lift_orbit_walk hc hadj w a rfl
    exact ⟨b, (hle.trans_eq hw).trans hy, hb⟩
  obtain ⟨o⟩ := ‹Nonempty V›
  obtain ⟨D₀, hD₀⟩ := (Set.finite_range fun c : orbitRel.Quotient G V =>
    X.graph.dist o c.out).bddAbove
  have hcob : ∀ x, ∃ g : G ⧸ K, Γ.dist (g • orbitNode K o) x ≤ D₀ := by
    intro x
    obtain ⟨v, rfl⟩ := orbitNode_surjective x
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
    change g • v = _ at hg
    refine ⟨((g⁻¹ : G) : G ⧸ K), ?_⟩
    rw [coe_smul_orbitNode]
    refine (DehnFilling.dist_orbit_le hc _ v).trans ?_
    rw [← dist_smul hL.smul_step g, smul_inv_smul, hg]
    exact hD₀ ⟨⟦v⟧, rfl⟩
  have hstabQ : {g : G ⧸ K | g • orbitNode K o = orbitNode K o}.Finite := by
    refine ((hstab o).image ((↑) : G → G ⧸ K)).subset fun x hx => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h, hh, he⟩ := orbit_mk_eq_iff.1 ((coe_smul_orbitNode g o).symm.trans hx)
    refine ⟨h⁻¹ * g, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, ← he, inv_smul_smul]
    · rw [QuotientGroup.eq]
      simpa [mul_assoc] using ‹K.Normal›.conj_mem _ hh g⁻¹
  obtain ⟨M, hM⟩ := exists_ncard_hyperplanes_near_le hL.smul_step hnext (D + δ + δ)
  -- a long stretch that is nearly shortest has an odd orbit away from its ends
  have hodd : ∀ i g g', g ∈ C i → g' ∈ C i → R / 2 < X.graph.dist g g' →
      (∀ h ∈ N i, X.graph.dist g g' ≤ X.graph.dist g (h • g') + δ) →
      ∃ p, X.parityBetween (orbit (U i) p) g g' ≠ 0 ∧ ∀ q ∈ orbit (U i) p, ∀ z z',
        X.Step z q z' → ρ < X.graph.dist g z ∧ ρ < X.graph.dist g' z := by
    intro i g g' hg hg' hlong hmin
    by_contra hno
    push Not at hno
    obtain ⟨e, he, hd⟩ := hdet i g hg g' hg' fun p hp => by
      obtain ⟨q, hq, z, z', hs, hz⟩ := hno p hp
      exact ⟨q, hq, z, z', hs, or_iff_not_imp_left.2 fun h => hz (not_le.1 h)⟩
    have h₁ := hmin e⁻¹ (inv_mem he)
    rw [← dist_smul hL.smul_step e (v := g) (w := e⁻¹ • g'), smul_inv_smul] at h₁
    omega
  obtain ⟨V', P', _, _, Y, _, hstep', _, hnext', hstab'⟩ :=
    WallFamily.exists_halfspaceSystem_of_count hk' hadjQ hball
      (hL.exists_hasQuasiconvexFrontiers hP hN hK hR hconj hdeep hbig' hD) (hL.isLocallyFinite_wallFamily hP hN hK hnext) hcob
      M.succ_pos (hL.div_le_ncard_separating hP hN hK hR hconj hdeep hbig' hρ hnext hD hodd
        fun a => (hM a).trans M.le_succ) hstabQ
  exact Agol.hasProperCofiniteSystem_of_halfspaceSystem Y hstep' hnext' hstab'

end IsLinking

end CubeComplex.HalfspaceSystem
