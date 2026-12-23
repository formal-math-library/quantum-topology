/-
Every charge on a surgery presentation presents exactly one Euler structure.
-/
import Canon.Bridge.Proofs.CGP.PresentationTriple.SmallModel
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Copy
import Canon.Lemmas.EulerStructure.Proofs.ChargeReading
import Canon.Lemmas.FurtherTheory.ChargeChern.MeridianRelations
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.Equivalence

/-!
# Euler structures and charges

Let a closed 3-manifold be obtained by surgery on a framed link of the 3-sphere.  Every charge `k`
on the link presents exactly one smooth Euler structure `e_k`, every smooth Euler structure is
presented by a charge, and `e_{k + 2 m}` is the translate of `e_k` by the class `∑ j, m j • μ j`,
where `μ j` is the class of the meridian of the `j`-th component.

## Main results

* `Manifold3.IsSurgeryMap.existsUnique_isChargeStructure`: every charge presents one structure.
* `Manifold3.IsSurgeryMap.exists_isChargeStructure`: every structure has a charge.
* `Manifold3.IsChargeStructure.exists_homologyAction`: the translations between them.
-/

open scoped Manifold ContDiff Real
open Set Metric Canon Matrix AlgebraicTopology Published3.Links.ChargeStructure
open FurtherTheory.ChargeChern FurtherTheory.IsEulerChernClass
open CGP.IsQuadraticLinkingValue (framedLinkingMatrix)

noncomputable section

namespace Manifold3

section Small

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Every smooth Euler structure is that of a field without zeros. -/
private theorem exists_ofField_eq (σ : SmoothEulerStructure (𝓡 3) M) :
    ∃ u : NonsingularVectorField 3 M, ofField u = σ := by
  obtain ⟨⟨G, hG⟩, rfl⟩ := Quotient.exists_rep σ
  exact ⟨⟨G, hG.1, hG.2.1⟩, rfl⟩

/-- The difference of two elements, from those to two others. -/
private theorem sub_eq_of_sub_eq {G : Type*} [AddCommGroup G] {a a' b b' x y z w : G}
    (h₁ : a - b = x) (h₂ : a' - b' = y) (h₃ : b' = z + b) (h : y + z = w + x) : a' - a = w := by
  rw [sub_eq_iff_eq_add.1 h₁, sub_eq_iff_eq_add.1 h₂, h₃, ← add_assoc, h]
  abel

/-- An element with a given difference from another one. -/
private theorem exists_sub_eq {S G : Type*} [AddCommGroup G] (δ : S ≃ G) (s : S) (x : G) :
    ∃ t, δ t - δ s = x :=
  ⟨δ.symm (x + δ s), by rw [δ.apply_symm_apply, add_sub_cancel_right]⟩

/-- **The difference of two presented structures.** -/
private theorem exists_sub_eq_sum {T : TriangulationB M} [Topology.CWComplex (univ : Set M)]
    [Topology.CWComplex.Finite (univ : Set M)] {e₀ : Topology.CWComplex.EulerStructure M}
    {δ : SmoothEulerStructure (𝓡 3) M ≃ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hcan : ∀ S, SmoothEulerStructure.IsCanonical (𝓡 3) T (δ S +ᵥ e₀) S)
    {k k' : Fin n → ℤ} {σ σ' : SmoothEulerStructure (𝓡 3) M} (h : IsChargeStructure o Tb φ k σ)
    (h' : IsChargeStructure o Tb φ k' σ') (μ : Fin n → C(stdSimplex ℝ (Fin 2), M))
    (hμ : ∀ j s, μ j s =
      φ (Tb j (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) :
    ∃ m : Fin n → ℤ, (∀ j, k' j = k j + 2 * m j) ∧
      δ σ' - δ σ = ∑ j, m j • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ j)) := by
  have hpair (σ : SmoothEulerStructure (𝓡 3) M) : ∃ (v : NonsingularVectorField 3 M)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun x => -v x),
      SmoothEulerStructure.mk _ hv = σ := by
    obtain ⟨u, rfl⟩ := exists_ofField_eq σ
    have e : (fun x => -(-u) x) = u.toFun := funext fun x => neg_neg (u x)
    refine ⟨-u, e ▸ isRelativeVectorField u, ?_⟩
    unfold ofField
    congr 1
  obtain ⟨v, hv, rfl⟩ := hpair σ
  obtain ⟨v', hv', rfl⟩ := hpair σ'
  obtain ⟨l, V, hl⟩ := Published3.Links.ChargeUnique.exists_knot_forall_hasCharge v hv h
  obtain ⟨l', V', hl'⟩ := Published3.Links.ChargeUnique.exists_knot_forall_hasCharge v' hv' h'
  obtain ⟨S, hS, hS'⟩ := Published3.Links.ChargeUnique.exists_avoiding Tb V V'
  obtain ⟨hmap, -, -, K, T', -, -, -, -, -, hdir, -⟩ := id h
  obtain ⟨s, hs, g⟩ := S.exists_isSurgeryGluing hmap hdir
  obtain ⟨kv, hkv⟩ := g.exists_hasCharge v
  obtain ⟨kv', hkv'⟩ := g.exists_hasCharge v'
  obtain ⟨d, hd⟩ := hl S hS _ kv hkv
  obtain ⟨d', hd'⟩ := hl' S hS' _ kv' hkv'
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  let X : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := o.toOther }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  let e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := Diffeomorph.refl (𝓡 3) M ∞
  have hpull (a : NonsingularVectorField 3 M) :
      SmoothEulerStructure.pullField e a.toFun (isRelativeVectorField a) = a :=
    NonsingularVectorField.ext (funext fun x => by
      have h := SmoothEulerStructure.mfderiv_pullField e a.toFun (isRelativeVectorField a) x
      rw [Diffeomorph.coe_refl, mfderiv_id] at h
      exact h)
  -- the classes of the meridians
  have hcont (j) : Continuous fun z : Circle => φ (Tb j (0, (z : ℂ))) := by
    obtain ⟨-, -, -, -, -, he, -⟩ := id hmap
    exact he.continuous.comp (f := fun z : Circle =>
      (⟨Tb j (0, (z : ℂ)), Tb.mem_complement j 0 z.coe_ne_zero⟩ : L.complement))
      (Continuous.subtype_mk ((Tb.contMDiff j).continuous.comp
        (continuous_const.prodMk continuous_subtype_val)) _)
  let ν : Fin n → C(Circle, M) := fun j => ⟨_, hcont j⟩
  have hcls (j) : cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (μ j)) = Canon.curveLoopClass (ν j) :=
    cycleClass_eq_curveLoopClass (ν j) _ fun s => by
      rw [hμ]
      show _ = φ (Tb j (0, ((Circle.exp _ : Circle) : ℂ)))
      rw [Circle.coe_exp]
      push_cast
      rfl
  have h1 := sub_eq_sum_of_isChargeStructure hcan (isRelativeVectorField v) hv h μ hμ
  have h2 := sub_eq_sum_of_isChargeStructure hcan (isRelativeVectorField v') hv' h' μ hμ
  simp only [hcls] at h1 h2 ⊢
  obtain ⟨m, hm, hm'⟩ := (hcan (ofField v')).exists_vadd_eq_of_hasCharge (hcan (ofField v)) X e
    S.link S.tube _ _ S.hasTubeFramings _ (isRelativeVectorField v') rfl _ (isRelativeVectorField v)
    rfl ((hpull v').symm ▸ hkv') ((hpull v).symm ▸ hkv)
    (fun i => Canon.curveLoopClass (ν (S.index.symm i)))
    fun i γ γ' hγ hγ' => by
      obtain ⟨j, rfl⟩ := S.index.surjective i
      rw [Equiv.symm_apply_apply,
        ← curveLoopClass_eq_of_isMeridianLoop h.1 S j hγ hγ' fun _ => rfl]
      rfl
  rw [vadd_vadd] at hm'
  have h3 := (Topology.CWComplex.EulerStructure.existsUnique_vadd_eq e₀ _).unique rfl hm'.symm
  rw [← S.index.sum_comp] at h3
  simp only [Equiv.symm_apply_apply] at h3
  have h0 := sum_mulVec_zsmul_eq_zero (L.linkingMatrix_isSymm _)
    (sum_linkingMatrix_zsmul_eq_zero hmap ν fun _ _ => rfl) (d' - d)
  have hk (j) : k' j - k j =
      2 * (-m (S.index j) + (framedLinkingMatrix Tb *ᵥ (d' - d)) j) := by
    rw [mulVec_sub, Pi.sub_apply, hd, hd', hm]
    ring
  refine ⟨fun j => -m (S.index j) + (framedLinkingMatrix Tb *ᵥ (d' - d)) j,
    fun j => by linarith [hk j], ?_⟩
  have h4 : ∑ j, (k' j - 1) • curveLoopClass (ν j) + ∑ j, m (S.index j) • curveLoopClass (ν j) =
      ∑ j, (-m (S.index j) + (framedLinkingMatrix Tb *ᵥ (d' - d)) j) • curveLoopClass (ν j) +
        ∑ j, (k j - 1) • curveLoopClass (ν j) := by
    refine Eq.trans ?_ (add_zero _)
    rw [← h0]
    simp only [← Finset.sum_add_distrib, ← add_zsmul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· • _) (by linarith [hk j])
  exact sub_eq_of_sub_eq h1 h2 h3 h4

/-- **Every charge presents exactly one structure**, for manifolds in the lowest universe. -/
private theorem existsUnique_of_small (h : IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ)
    {k : Fin n → ℤ} (hk : IsChargeStructure.IsCharge L k) :
    ∃! σ, IsChargeStructure o Tb φ k σ := by
  obtain ⟨T, hT⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡 3) (M := M)
  let cw := T.cwComplex
  have fin := T.finite_cwComplex
  obtain ⟨e₀, δ, hcan⟩ := SmoothEulerStructure.exists_isCanonical_vadd o hT
  have hcont (j) : Continuous fun z : Circle => φ (Tb j (0, (z : ℂ))) := by
    obtain ⟨-, -, -, -, -, he, -⟩ := id h
    exact he.continuous.comp (f := fun z : Circle =>
      (⟨Tb j (0, (z : ℂ)), Tb.mem_complement j 0 z.coe_ne_zero⟩ : L.complement))
      (Continuous.subtype_mk ((Tb.contMDiff j).continuous.comp
        (continuous_const.prodMk continuous_subtype_val)) _)
  let μ : Fin n → C(stdSimplex ℝ (Fin 2), M) := fun j =>
    ContinuousMap.comp ⟨_, hcont j⟩ Circle.loopSimplex
  have hμ (j s) : μ j s = φ (Tb j (0, Circle.exp (2 * π * (s : Fin 2 → ℝ) 1))) := by
    show φ (Tb j (0, (Circle.loopSimplex s : ℂ))) = _
    rw [Circle.loopSimplex_apply]
    rfl
  have hμ' (j s) : μ j s = φ (Tb j (0, Complex.exp (2 * π * (s : Fin 2 → ℝ) 1 * Complex.I))) := by
    rw [hμ, Circle.coe_exp]
    push_cast
    rfl
  obtain ⟨u₀, -⟩ := exists_ofField_eq (δ.symm 0)
  obtain ⟨k₀, hk₀⟩ := h.exists_forall_isChargeStructure u₀
  have h₀ : IsChargeStructure o Tb φ k₀ (ofField u₀) := by simpa using hk₀ 0
  have hm (j) : ∃ m : ℤ, k j = k₀ j + 2 * m := by
    obtain ⟨a, ha⟩ := hk j
    obtain ⟨b, hb⟩ := h₀.2.1 j
    exact ⟨a - b, by linarith⟩
  choose m hm using hm
  obtain ⟨σ, hσ⟩ := exists_sub_eq δ (ofField u₀) (∑ j, m j • cycleClass ℤ
    (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 (μ j)))
  obtain ⟨u, rfl⟩ := exists_ofField_eq σ
  obtain ⟨k₁, hk₁⟩ := h.exists_forall_isChargeStructure u
  have h₁ : IsChargeStructure o Tb φ k₁ (ofField u) := by simpa using hk₁ 0
  obtain ⟨m₁, hm₁, hδ⟩ := exists_sub_eq_sum hcan h₀ h₁ μ hμ'
  have hz : ∑ j, (m j - m₁ j) • cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 (μ j)) = 0 := by
    simp only [sub_zsmul, ← sub_eq_add_neg, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (hσ.symm.trans hδ)
  obtain ⟨v, hv⟩ := (sum_smul_meridian_eq_zero_iff h hμ _).1 hz
  have hu : IsChargeStructure o Tb φ k (ofField u) := by
    refine (congrArg (fun c => IsChargeStructure o Tb φ c (ofField u)) (funext fun j => ?_)).mp
      (hk₁ v)
    have h2 := congrFun hv j
    rw [← (L.linkingMatrix_isSymm _).eq, vecMul_transpose] at h2
    rw [hm, ← h2]
    linarith [hm₁ j]
  refine ⟨ofField u, hu, fun σ' h' => ?_⟩
  obtain ⟨m', hm', hδ'⟩ := exists_sub_eq_sum hcan hu h' μ hμ'
  refine δ.injective (sub_eq_zero.1 (hδ'.trans (Finset.sum_eq_zero fun j _ => ?_)))
  rw [show m' j = 0 by linarith [hm' j]]
  exact zero_zsmul _

end Small

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}

/-- **The translation between presented structures.**  The structure presented by `k + 2 m` is the
translate of that presented by `k` by the class `∑ j, m j • μ j` of the meridians. -/
theorem IsChargeStructure.exists_homologyAction {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {k k' : Fin n → ℤ} {σ σ' : SmoothEulerStructure (𝓡 3) M} (h : IsChargeStructure o Tb φ k σ)
    (h' : IsChargeStructure o Tb φ k' σ') (μ : Fin n → C(stdSimplex ℝ (Fin 2), M))
    (hμ : ∀ j s, μ j s =
      φ (Tb j (0, Complex.exp (2 * Real.pi * (s : Fin 2 → ℝ) 1 * Complex.I)))) :
    ∃ m : Fin n → ℤ, (∀ j, k' j = k j + 2 * m j) ∧
      HomologyAction (∑ j, m j • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 (μ j))) σ σ' := by
  have := h.1.1
  have := h.1.compactSpace_and_metrizableSpace.1
  have := pathConnectedSpace_of_isSurgeryMap h.1
  obtain ⟨T, hT⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡 3) (M := M)
  let cw := T.cwComplex
  have fin := T.finite_cwComplex
  obtain ⟨e₀, δ, hcan⟩ := SmoothEulerStructure.exists_isCanonical_vadd o hT
  obtain ⟨m, hm, hδ⟩ := exists_sub_eq_sum hcan h h' μ hμ
  exact ⟨m, hm, (homologyAction_iff o hcan _ _ _).2 hδ⟩

/-- A copy in the lowest universe of a manifold obtained by surgery. -/
private theorem exists_copy (h : IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ) :
    ∃ (X : Canon.ClosedOrientedManifold 3) (_ : ConnectedSpace X.carrier)
      (oX : Manifold.Orientation (𝓡 3) X.carrier) (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M),
      oX.Preserves o e ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 oX fun y => e.symm (φ y) := by
  have := h.1
  have := h.compactSpace_and_metrizableSpace.1
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace M := h.isOrientedDehnSurgery.pathConnectedSpace
  obtain ⟨X, e, he⟩ := CGP.exists_smallModel o
  have he' : (Manifold.Orientation.ofOther X.orientation).Preserves o e :=
    (Manifold.Orientation.preserves_toOther_iff _ o e).1
      (by rwa [Manifold.Orientation.toOther_ofOther])
  exact ⟨X, e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous, _, e,
    he', h.comp_diffeomorph e.symm he'.diffeomorph_symm⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A field carried forth and back. -/
private theorem pushField_symm_pushField {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (u : ∀ x : Y, TangentSpace (𝓡 3) x) :
    IsChargeStructure.pushField Φ.symm (IsChargeStructure.pushField Φ u) = u := by
  funext x
  have h1 := IsChargeStructure.pushField_apply Φ.symm (IsChargeStructure.pushField Φ u) (Φ x)
  have h2 := mfderiv_comp x (Φ.symm.mdifferentiable (by simp) (Φ x)) (Φ.mdifferentiable (by simp) x)
  rw [show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, mfderiv_id] at h2
  exact (congrArg (fun y => (IsChargeStructure.pushField Φ.symm
    (IsChargeStructure.pushField Φ u) y : EuclideanSpace ℝ (Fin 3)))
      (Φ.symm_apply_apply x)).symm.trans (h1.trans
        ((congrArg (mfderiv (𝓡 3) (𝓡 3) Φ.symm (Φ x))
          (IsChargeStructure.pushField_apply Φ u x)).trans (congrArg (fun A => A (u x)) h2).symm))

/-- **Every structure is presented by a charge.** -/
theorem IsSurgeryMap.exists_isChargeStructure
    (h : IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ)
    (σ : SmoothEulerStructure (𝓡 3) M) : ∃ k, IsChargeStructure o Tb φ k σ := by
  obtain ⟨X, hX, oX, e, he, hφ⟩ := exists_copy h
  obtain ⟨⟨G, hG⟩, rfl⟩ := Quotient.exists_rep σ
  have hφ' : (fun y => e (e.symm (φ y))) = φ := funext fun y => e.apply_symm_apply _
  obtain ⟨u, hu⟩ := exists_ofField_eq (SmoothEulerStructure.mk _ (hG.pushField e.symm))
  obtain ⟨k, hk⟩ := hφ.exists_forall_isChargeStructure u
  have h1 := IsChargeStructure.map e he (hG.pushField e.symm) (hu ▸ hk 0)
  rw [hφ'] at h1
  exact ⟨_, (congrArg (IsChargeStructure o Tb φ _) (congrArg (Quotient.mk _)
    (Subtype.ext (pushField_symm_pushField e.symm G)))).mp h1⟩

/-- **Every charge presents exactly one structure.** -/
theorem IsSurgeryMap.existsUnique_isChargeStructure
    (h : IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ) {k : Fin n → ℤ}
    (hk : IsChargeStructure.IsCharge L k) : ∃! σ, IsChargeStructure o Tb φ k σ := by
  obtain ⟨X, hX, oX, e, he, hφ⟩ := exists_copy h
  obtain ⟨σ, hσ, hu⟩ := existsUnique_of_small hφ hk
  obtain ⟨⟨G, hG⟩, rfl⟩ := Quotient.exists_rep σ
  have hφ' : (fun y => e (e.symm (φ y))) = φ := funext fun y => e.apply_symm_apply _
  refine ⟨SmoothEulerStructure.mk _ (hG.pushField e), hφ' ▸ IsChargeStructure.map e he hG hσ,
    fun σ' h' => ?_⟩
  obtain ⟨⟨G', hG'⟩, rfl⟩ := Quotient.exists_rep σ'
  have h1 := hu _ (IsChargeStructure.map e.symm he.diffeomorph_symm hG' h')
  have h2 := SmoothEulerStructure.mk_pushField_congr e (hG'.pushField e.symm) hG h1
  exact (congrArg (Quotient.mk _) (Subtype.ext (pushField_symm_pushField e.symm G').symm)).trans h2

end Manifold3
