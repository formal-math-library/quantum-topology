/-
The bound on each primitive character for a cyclic cover of the completed double cover.
-/
import Canon.Lemmas.CassonGordon.Signature.CutFixedPart
import Canon.Lemmas.CassonGordon.Signature.PrimitiveMoving
import Canon.Lemmas.CassonGordon.SliceBound.FixedWeight
import Canon.Lemmas.CassonGordon.SliceBound.WeightedBound
import Canon.Lemmas.CassonGordon.SliceCover.CoverPrimitive

/-!
# The bound on each character for covers of the double cover along a conical plane

Let the cyclic cover of the completed double cover along a conical plane be embedded
equivariantly in a closed oriented 4-manifold with an orientation preserving action.  If its end
has primitive defect `n` times the totient of the order, then on the classes supported in the
cover a weight negative on one pair of conjugate primitive characters changes the signature by at
most `4 (1 + n)`: the signature on each pair is bounded separately, not only their sum.

## Main results

* `CassonGordon.natAbs_signatureOn_weighted_sub_le_of_cover`.
-/

open Set Metric TopManifold Topology AlgebraicTopology Module LinearMap.BilinForm MonoidAlgebra
  Pointwise

noncomputable section

namespace CassonGordon

variable {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hcone : ∀ x (c : ℝ), 1 ≤ ‖x‖ → 0 < c → 1 ≤ ‖c • x‖ → (c • x ∈ range f ↔ x ∈ range f))
  {Edbl : Type} [TopologicalSpace Edbl] [PathConnectedSpace Edbl] {p : Edbl → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)
  {T : Edbl ≃ₜ Edbl} (hT : ∀ a, T (T a) = a) (hfree : ∀ a, T a ≠ a) (hpT : ∀ a, p (T a) = p a)
  (hfib : ∀ a b, p a = p b → b = a ∨ b = T a)
  {G : Type} [CommGroup G] [Fintype G] {P a : ℕ} (hP : P.Prime)
  (hcard : Fintype.card G = P ^ (a + 1))
  {Uh : Type} [TopologicalSpace Uh] [T2Space Uh] [PathConnectedSpace Uh] [MulAction G Uh]
  {q : C(Uh, Completion p)} (hq : IsQuotientCoveringMap q G)
  -- the closed manifold
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {O : singularChain X 4 → X → Prop} (hO : IsOrientation O)
  (hgO : ∀ h : G, MapsOrientation ((Homeomorph.smul h : X ≃ₜ X) : C(X, X)) O O)
  {j : C(Uh, X)} (hj : IsOpenEmbedding j) (hje : ∀ (h : G) x, j (h • x) = h • j x)

include hf hflat hcone hp h2 hT hfree hpT hfib hP hcard hq hO hgO hj hje in
/-- **The bound on each pair of conjugate primitive characters.**  See the module docstring. -/
theorem natAbs_signatureOn_weighted_sub_le_of_cover (g : G) (hg : orderOf g = P ^ (a + 1))
    {n : ℕ} (hend : HasPrimitiveEnd (Homeomorph.smul g⁻¹ : X ≃ₜ X) (P ^ (a + 1))
      (n * (P ^ (a + 1)).totient) (range j))
    {χ : G →* Circle} (hχ : Function.Injective χ) {w : ℚ[G]} (hu : IsUnit w)
    (hw : w.mapDomain (·⁻¹) = w) {i : ℕ} (hi : i < Fintype.card G) (hPi : ¬ P ∣ i)
    (hneg : ∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
      fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0)
    (hpos : ∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
      0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) :
    (((Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).weighted (cohomologyRep G X 2)
        w).signatureOn (classesIn (range j) 2) -
      (Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).signatureOn
        (classesIn (range j) 2)).natAbs ≤ 4 * (1 + n) := by
  have : FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ 2) :=
    Oriented.finiteDimensional_middle hO (by decide) rfl
  have hgen : ∀ x : G, x ∈ Subgroup.zpowers g := fun x => by
    rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers g)
      (by rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, hcard])]
    exact Subgroup.mem_top x
  obtain ⟨I, hIA, hIg, hI, hrad, hradI, hm⟩ := exists_isotropic_of_cover hf hflat hcone hp h2 hT
    hfree hpT hfib hP hcard hq hO hgO hj hje g hg hend
  have hinv : ∀ k : G, k • range j = range j := fun k => by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun ⟨u, hu⟩ => ⟨k • u, by rw [hje, hu, smul_inv_smul]⟩,
      fun ⟨u, hu⟩ => ⟨k⁻¹ • u, by rw [hje, hu]⟩⟩
  -- what is invariant under the generator is invariant under the group
  have hgroup : ∀ (S : Submodule ℚ (singularCohomologyB ℚ X ℚ 2)),
      (∀ x ∈ S, cohomologyRep G X 2 g x ∈ S) → ∀ k, ∀ x ∈ S, cohomologyRep G X 2 k x ∈ S := by
    intro S hS k x hx
    obtain ⟨m, rfl⟩ := (mem_powers_iff_mem_zpowers (x := g)).2 (hgen k)
    rw [map_pow]
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hS _ ih
  let : Fintype (Subgroup.zpowers (g ^ P ^ a)) := Fintype.ofFinite _
  have hk : ∃ k ∈ Subgroup.zpowers (g ^ P ^ a), (χ k : ℂ) ^ i ≠ 1 := by
    refine ⟨_, Subgroup.mem_zpowers _, fun h => hPi ?_⟩
    rw [← Circle.coe_pow, Circle.coe_eq_one, ← map_pow, ← pow_mul] at h
    have h' := orderOf_dvd_iff_pow_eq_one.2 (hχ (h.trans (map_one χ).symm))
    rw [hg, pow_succ] at h'
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hP.pos a)).1 h'
  rw [signatureOn_weighted_sub_eq_moving (Subgroup.zpowers (g ^ P ^ a)) χ hχ
      (Oriented.selfPairing_isSymm hO rfl (by decide)) (Oriented.selfPairing_cohomologyRep hO hgO rfl)
      hw hi hk hneg hpos fun k x hx => Oriented.cohomologyRep_mem_classesIn_self hinv k hx,
    movingPart_zpowers_eq_primitivePart _ hP hg]
  refine natAbs_signatureOn_weighted_sub_le hgen χ hχ
    (Oriented.selfPairing_isSymm hO rfl (by decide)) (Oriented.selfPairing_cohomologyRep hO hgO rfl)
    hu hw hi hneg hpos (by rw [hcard]; exact inf_le_right) (hgroup (classesIn (range j) 2 ⊓
      primitivePart (P ^ (a + 1)) (cohomologyRep G X 2 g)) fun x hx =>
      Submodule.mem_inf.2 ⟨Oriented.cohomologyRep_mem_classesIn_self hinv g (Submodule.mem_inf.1 hx).1,
        apply_mem_primitivePart _ (fun _ => rfl) (Submodule.mem_inf.1 hx).2⟩)
    (hgroup _ hIg) hIA hI (hrad.trans_le hradI) ?_
  rw [hrad, hcard, add_mul, one_mul]
  omega

end CassonGordon
