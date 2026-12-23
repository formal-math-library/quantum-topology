/-
A periodic exterior is not a Seifert fibred space.
-/
import Canon.Bridge.Proofs.SmithConjecture.Parabolic
import Canon.Bridge.Proofs.SmithConjecture.Representation.ConeComplement
import Canon.Bridge.Proofs.SmithConjecture.Representation.TwoCone
import Canon.Lemmas.GroupTheory.TriangleTriple
import Canon.Lemmas.SmithConjecture.FreeImage
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.AnnulusTree
import Canon.Manifold3.TorusDecomposition.Proofs.SeifertTrees.FreeBase

/-!
# No Seifert fibred periodic exterior

Let a piece bounded by one torus have a peripheral element `m` with a homomorphism to `ℤ/p` that
takes it to a generator and has the normal closure of `m ^ p` as kernel.  Two exceptional fibres
would give a homomorphism to a triangle group or to `(ℤ/p)²` that `m` cannot normally generate.
With at most one, the loops off the exceptional points of the space of fibres form a cyclic group
and those that die there come from the boundary, so the group would be commutative.

## Main results

* `SmithConjecture.false_of_two_cones`: two exceptional fibres are too many.
* `SmithConjecture.commute_of_isCyclic_base`: a cyclic group of the space of fibres makes the
  group commutative.
* `SmithConjecture.commute_of_le_one_cone`: at most one exceptional fibre makes it commutative.
* `SmithConjecture.isEmpty_seifertFibration`: no Seifert fibration.
-/

open Set Topology unitInterval Manifold3
open NormalSurfaces.SeifertBase (HalfPlane cone baseInterior exceptional IsFibrePower)
open NormalSurfaces.TorusUniqueness (IsToralPiece exists_halfPlane_exceptional exists_freeQuotient)

noncomputable section

namespace SmithConjecture

/-- A conjugate of a power of an element killed by `k` is killed by `k`. -/
theorem conj_zpow_pow_eq_one {H : Type*} [Group H] {g : H} {k : ℕ} (hg : g ^ k = 1) (u : H)
    (n : ℤ) : (u * g ^ n * u⁻¹) ^ k = 1 := by
  rw [conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, hg, one_zpow,
    mul_one, mul_inv_cancel]

variable {X : Type*} [TopologicalSpace X] {S : SeifertFibration X}

/-- **Two exceptional fibres are too many.** -/
theorem false_of_two_cones [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    {j : HalfPlane → Quotient S.fibres} (hj : IsOpenEmbedding j)
    (him : ∀ z, j z ∈ baseInterior S ↔ 0 < (z : ℂ).im) {x₀ : X}
    (hx₀ : x₀ ∈ TopManifold.boundary 3 X) (h0 : j (conePoint 0) ∈ exceptional S)
    (h1 : j (conePoint 1) ∈ exceptional S) {p : ℕ} (hp : p.Prime)
    {φ : FundamentalGroup X x₀ →* Multiplicative (ZMod p)} {l : Path x₀ x₀}
    (hl : ∀ t, l t ∈ TopManifold.boundary 3 X) {m : FundamentalGroup X x₀}
    (hm : m = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
    (hφm : φ m = Multiplicative.ofAdd 1) (hker : φ.ker = Subgroup.normalClosure {m ^ p}) :
    False := by
  obtain ⟨a, b, ha, hb, hχ⟩ := exists_twoConeHom hj him hx₀
  -- a non-trivial value killed both by `p` and by a number prime to it
  have key : ∀ {H : Type} [Group H] (χ : FundamentalGroup X x₀ →* H) {g u : H} {k : ℕ} {n : ℤ}
      {d : FundamentalGroup X x₀}, ¬ p ∣ k → χ m ^ p = 1 → g ^ k = 1 →
      χ d = u * g ^ n * u⁻¹ → χ d = 1 := by
    intro H _ χ g u k n d hpk hmp hg hd
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
      (mem_zpowers_of_map_pow_eq_one hφm hker χ (by rw [map_pow, hmp]) d)
    have h1 : χ d ^ p = 1 := by
      rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hmp, one_zpow]
    have h2 : χ d ^ k = 1 := hd ▸ conj_zpow_pow_eq_one hg u n
    have h3 := pow_gcd_eq_one.2 ⟨h1, h2⟩
    rwa [((Nat.Prime.coprime_iff_not_dvd hp).2 hpk).gcd_eq_one, pow_one] at h3
  by_cases hpab : p ∣ a ∧ p ∣ b
  · obtain ⟨hpa, hpb⟩ := hpab
    let g : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (1, 0)
    let h : Multiplicative (ZMod p × ZMod p) := Multiplicative.ofAdd (0, 1)
    have := Fact.mk hp
    have hga : g ^ a = 1 := Multiplicative.toAdd.injective
      (by simp [g, (ZMod.natCast_eq_zero_iff a p).2 hpa])
    have hhb : h ^ b = 1 := Multiplicative.toAdd.injective
      (by simp [h, (ZMod.natCast_eq_zero_iff b p).2 hpb])
    obtain ⟨χ, hχb, hd, -⟩ := hχ g h hga hhb
    obtain ⟨u, n, hmu⟩ := hχb l hl
    rw [← hm] at hmu
    obtain ⟨d, -, hd1, v, k, hdv⟩ := hd fun e => by simpa [g] using congrArg Multiplicative.toAdd e
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
      (mem_zpowers_of_commute (normalClosure_singleton_eq_top hφm hker) χ d)
    rw [mul_inv_cancel_comm] at hmu hdv
    rw [hmu, hdv] at hi
    have hi' := congrArg Multiplicative.toAdd hi
    simp [g, h, Prod.ext_iff] at hi'
    refine hd1 (hdv.trans (Multiplicative.toAdd.injective ?_))
    simp [g, ← hi'.1, hi'.2]
  · obtain ⟨H, _, g, h, hg, hh, hgh, hg1, hh1⟩ :=
      exists_triangle_triple (ha h0) (hb h1) hp.two_le
    obtain ⟨χ, hχb, hdg, hdh, -⟩ := hχ g h hg hh
    obtain ⟨u, n, hmu⟩ := hχb l hl
    have hmp : χ m ^ p = 1 := by
      rw [hm, hmu]
      exact conj_zpow_pow_eq_one hgh u n
    rcases not_and_or.1 hpab with hpa | hpb
    · obtain ⟨d, -, hd1, v, k, hdv⟩ := hdg hg1
      exact hd1 (key χ hpa hmp hg hdv)
    · obtain ⟨d, -, hd1, v, k, hdv⟩ := hdh hh1
      exact hd1 (key χ hpb hmp hh hdv)

/-- **A cyclic group of the space of fibres makes the group commutative**, if a peripheral element
normally generates it. -/
theorem commute_of_isCyclic_base [CompactSpace X] {x₀ : X}
    (hx₀ : x₀ ∈ TopManifold.boundary 3 X) {m : FundamentalGroup X x₀}
    (htop : Subgroup.normalClosure {m} = ⊤)
    (hbd : ∀ η : Path x₀ x₀, (∀ t, η t ∈ TopManifold.boundary 3 X) →
      Commute m (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η)))
    {c : FundamentalGroup ↥(exceptional S)ᶜ ⟨S.fibreMk x₀, fibreMk_notMem_exceptional hx₀⟩}
    (hc : ∀ a, FundamentalGroup.map
      (⟨(exceptional S)ᶜ.restrictPreimage S.fibreMk,
        S.continuous_fibreMk.restrictPreimage⟩ : C(_, ↥(exceptional S)ᶜ))
      ⟨x₀, fibreMk_notMem_exceptional hx₀⟩ a ∈ Subgroup.zpowers c)
    (x y : FundamentalGroup X x₀) : Commute x y := by
  let U : Set X := S.fibreMk ⁻¹' (exceptional S)ᶜ
  let u₀ : U := ⟨x₀, fibreMk_notMem_exceptional hx₀⟩
  refine commute_of_surjective htop
    (f := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) u₀)
    (fun z => ?_) _ hc (fun a ha => ?_) x y
  · obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective z
    obtain ⟨r, hr, hγr⟩ := exists_homotopic_notMem_exceptional (S := S)
      (fibreMk_notMem_exceptional hx₀) (fibreMk_notMem_exceptional hx₀) γ
    let r' : Path u₀ u₀ :=
      { toFun := fun t => ⟨r t, hr t⟩
        continuous_toFun := r.continuous.subtype_mk _
        source' := Subtype.ext r.source
        target' := Subtype.ext r.target }
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r'), Quotient.sound
      (Path.Homotopic.of_forall_eq (p' := r) (q' := γ) (fun t => rfl) (fun t => rfl) hγr.symm)⟩
  · obtain ⟨γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    obtain ⟨η, hη, hγη⟩ := exists_homotopic_mem_boundary hx₀ (γ'.map continuous_subtype_val)
      (fun t => (γ' t).2)
      (Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl) (Quotient.exact ha))
    have e : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) u₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ')) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η) := Quotient.sound hγη
    exact (congrArg (Commute m) e).mpr (hbd η hη)

/-- **At most one exceptional fibre makes the group commutative**, if a peripheral element
normally generates it. -/
theorem commute_of_le_one_cone {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (S : SeifertFibration X) {x₀ : X} (hx₀ : x₀ ∈ TopManifold.boundary 3 X) {r : ℕ}
    {j : HalfPlane → Quotient S.fibres} (hj : IsOpenEmbedding j)
    (hE : exceptional S = range (j ∘ cone (r := r)))
    (him : ∀ z, j z ∈ baseInterior S ↔ 0 < (z : ℂ).im) (hr : r ≤ 1)
    {m : FundamentalGroup X x₀} (htop : Subgroup.normalClosure {m} = ⊤)
    (hbd : ∀ η : Path x₀ x₀, (∀ t, η t ∈ TopManifold.boundary 3 X) →
      Commute m (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η)))
    (x y : FundamentalGroup X x₀) : Commute x y := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcone : ∀ k : Fin r, cone k = conePoint (k : ℕ) := fun k =>
    Subtype.ext (Complex.ext (by simp [cone, conePoint]) (by simp [cone, conePoint]))
  obtain ⟨α, ρ, hρπ, hρh⟩ := exists_freeQuotient hX S x₀
  obtain ⟨ψ, hψρ⟩ := exists_exponent htop ρ
  let π : C(X, Quotient S.fibres) := ⟨S.fibreMk, S.continuous_fibreMk⟩
  have hψπ : ∀ g, ψ g = 1 → FundamentalGroup.map π x₀ g = 1 := fun g hg => hρπ g ((hψρ g).1 hg)
  let res : C(S.fibreMk ⁻¹' (exceptional S)ᶜ, ↥(exceptional S)ᶜ) :=
    ⟨(exceptional S)ᶜ.restrictPreimage S.fibreMk, S.continuous_fibreMk.restrictPreimage⟩
  let P := FundamentalGroup.map res ⟨x₀, fibreMk_notMem_exceptional hx₀⟩
  suffices hP : IsCyclic P.range by
    obtain ⟨⟨c, hc⟩, hgen⟩ := IsCyclic.exists_generator (α := P.range)
    exact commute_of_isCyclic_base hx₀ htop hbd (c := c) (fun a => by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨P a, a, rfl⟩)
      exact Subgroup.mem_zpowers_iff.2 ⟨n, congrArg Subtype.val hn⟩) x y
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · have hEe : exceptional S = ∅ := by
      rw [hE, range_eq_empty_iff]
      infer_instance
    let incl : C(↥(exceptional S)ᶜ, Quotient S.fibres) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    have hmem : ∀ z, z ∈ (exceptional S)ᶜ := fun z => by simp [hEe]
    let back : C(Quotient S.fibres, ↥(exceptional S)ᶜ) :=
      ⟨fun z => ⟨z, hmem z⟩, continuous_id.subtype_mk hmem⟩
    have hπc : IsCyclic (FundamentalGroup.map π x₀).range := by
      obtain ⟨⟨_, g₀, rfl⟩, hg₀⟩ := IsCyclic.exists_generator (α := ψ.range)
      refine ⟨⟨_, g₀, rfl⟩, ?_⟩
      rintro ⟨_, g, rfl⟩
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg₀ ⟨ψ g, g, rfl⟩)
      have h1 : ψ (g₀ ^ n / g) = 1 := by
        rw [map_div, map_zpow, show ψ g₀ ^ n = ψ g from congrArg Subtype.val hn, div_self']
      refine Subgroup.mem_zpowers_iff.2 ⟨n, Subtype.ext ?_⟩
      show FundamentalGroup.map π x₀ g₀ ^ n = FundamentalGroup.map π x₀ g
      rw [← map_zpow, ← div_eq_one, ← map_div]
      exact hψπ _ h1
    have hsub : P.range.map (FundamentalGroup.map incl _) ≤ (FundamentalGroup.map π x₀).range := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      let val : C(S.fibreMk ⁻¹' (exceptional S)ᶜ, X) := ⟨Subtype.val, continuous_subtype_val⟩
      exact ⟨FundamentalGroup.map val _ a, (FundamentalGroup.map_comp_apply π val _ a).symm.trans
        (FundamentalGroup.map_comp_apply incl res _ a)⟩
    have hinj : Function.Injective (FundamentalGroup.map incl
        (⟨S.fibreMk x₀, fibreMk_notMem_exceptional hx₀⟩ : ↥(exceptional S)ᶜ)) :=
      Function.LeftInverse.injective (g := FundamentalGroup.map back (S.fibreMk x₀)) fun a => by
        show FundamentalGroup.map back (incl _) (FundamentalGroup.map incl _ a) = a
        rw [← FundamentalGroup.map_comp_apply]
        exact FundamentalGroup.map_id_apply _ a
    have := @Subgroup.isCyclic_of_le _ _ _ _ hsub hπc
    exact (Subgroup.equivMapOfInjective P.range _ hinj).isCyclic.2 this
  · have hψ : ∀ g, ψ g = 1 := by
      obtain ⟨a, b', ha, -, hχ⟩ := exists_twoConeHom hj him hx₀
      have ha2 : 2 ≤ a := ha (hE.symm ▸ ⟨0, by simp [hcone]⟩)
      have := Fact.mk (show 1 < a by omega)
      let g : Multiplicative (ZMod a) := Multiplicative.ofAdd 1
      obtain ⟨χ, -, hd, -⟩ := hχ g 1 (Multiplicative.toAdd.injective (by simp [g])) (one_pow _)
      obtain ⟨d, hdf, hd1, -⟩ := hd fun e =>
        one_ne_zero (α := ZMod a) (congrArg Multiplicative.toAdd e)
      have hψd : ψ d = 1 := by
        obtain ⟨d', hd', n, hn, k, hk⟩ := hdf
        have h1 : ψ d ^ n = 1 := by
          have hk' : d' ^ k = d ^ n := hk
          rw [← map_zpow, ← hk', map_zpow, (hψρ d').2 (hρh d' hd'), one_zpow]
        refine Multiplicative.toAdd.injective ?_
        simpa [hn] using congrArg Multiplicative.toAdd h1
      have hmem := mem_zpowers_of_commute htop (ψ.prod χ)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hmem d)
      have hψm : ψ m = 1 := by
        by_contra hne
        have h1 : ψ m ^ k = 1 := (congrArg Prod.fst hk).trans hψd
        have hk0 : k = 0 := by
          have h2 := congrArg Multiplicative.toAdd h1
          simpa [show (ψ m).toAdd ≠ 0 from fun h => hne (Multiplicative.toAdd.injective h)]
            using h2
        exact hd1 ((congrArg Prod.snd hk).symm.trans (by simp [hk0]))
      intro g'
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_commute htop ψ g')
      rw [← hi, hψm, one_zpow]
    have hπ : ∀ z g, FundamentalGroup.map π z g = 1 := fun z g => by
      let q := PathConnectedSpace.somePath x₀ z
      obtain ⟨g', rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath q).surjective g
      rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hψπ g' (hψ g')]
      exact map_one _
    exact @Subgroup.isCyclic _ _ (isCyclic_compl_exceptional hj hE hπ
      ⟨S.fibreMk x₀, fibreMk_notMem_exceptional hx₀⟩) P.range

/-- **A periodic exterior is not a Seifert fibred space.** -/
theorem isEmpty_seifertFibration {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    (hT : Nonempty (Canon.manifoldBoundary 3 X ≃ₜ Canon.Torus))
    {b : Canon.manifoldBoundary 3 X} {m : FundamentalGroup X (b : X)}
    (hm : m ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) b).range)
    {p : ℕ} (hp : p.Prime) {φ : FundamentalGroup X (b : X) →* Multiplicative (ZMod p)}
    (hφm : φ m = Multiplicative.ofAdd 1) (hker : φ.ker = Subgroup.normalClosure {m ^ p}) :
    IsEmpty (SeifertFibration X) := by
  refine ⟨fun S => ?_⟩
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hbe : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hX.isIrreducible.1
  have hx₀ : (b : X) ∈ TopManifold.boundary 3 X := hbe.symm.subset b.2
  obtain ⟨φT⟩ := hT
  obtain ⟨ε⟩ := Canon.CharacterVariety.nonempty_fundamentalGroup_torus φT b
  set ι := FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) b
  obtain ⟨x, y, hxy⟩ := exists_not_commute hp.ne_zero hker (ι := ι.comp ε.symm.toMonoidHom)
    ((hX.isPi1Injective b).comp ε.symm.injective)
  have htop := normalClosure_singleton_eq_top hφm hker
  obtain ⟨a₀, ha₀⟩ := hm
  have hbd : ∀ η : Path (b : X) b, (∀ t, η t ∈ TopManifold.boundary 3 X) →
      Commute m (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η)) := fun η hη => by
    let η' : Path b b :=
      { toFun := fun t => ⟨η t, hbe.subset (hη t)⟩
        continuous_toFun := η.continuous.subtype_mk _
        source' := Subtype.ext η.source
        target' := Subtype.ext η.target }
    have h : Commute a₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η')) :=
      ε.injective (by rw [map_mul, map_mul, mul_comm])
    have h' := h.map ι
    rw [ha₀] at h'
    have e : ι (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η')) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η) :=
      congrArg (fun z => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk z))
        (Path.ext rfl : η'.map continuous_subtype_val = η)
    exact (congrArg (Commute m) e).mp h'
  obtain ⟨r, j, hj, hE, him⟩ := exists_halfPlane_exceptional hX S
  have hcone : ∀ k : Fin r, cone k = conePoint (k : ℕ) := fun k =>
    Subtype.ext (Complex.ext (by simp [cone, conePoint]) (by simp [cone, conePoint]))
  -- two cones
  by_cases hr : 2 ≤ r
  · obtain ⟨l₀, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a₀
    exact false_of_two_cones hj him hx₀
      (hE.symm ▸ ⟨⟨0, by omega⟩, by simp [hcone]⟩) (hE.symm ▸ ⟨⟨1, by omega⟩, by simp [hcone]⟩)
      hp (l := l₀.map continuous_subtype_val) (fun t => hbe.symm.subset (l₀ t).2) ha₀.symm hφm hker
  -- at most one cone
  exact hxy (commute_of_le_one_cone hX S hx₀ hj hE him (by omega) htop hbd x y)

end SmithConjecture
