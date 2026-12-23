import Canon.AlgebraicTopology.HQFT.LatticeStateSum
import Canon.Lemmas.ComplementaryLemmas.HQFT.ClosedBlock
import Canon.RingTheory.GradedAlgebra.NonDegenerate.Sanity

noncomputable section

open Set Topology Topology.CWComplex

universe u v

namespace Topology.CWComplex.LatticeStateSumSanity

variable {Y : Type*} [TopologicalSpace Y] {C : Set Y} [CWComplex C] {π : Type*} [Group π]

/-- `F_T ≅ π^{n_T}`: the gauge group has order `|π|` to the number of non-base vertices.
Catalogue: qt-con-ft-the-group-of-valued-maps-on-vert-t-trivial-at-the-base-ve. -/
theorem card_gaugeGroup [_root_.Finite (vertices C)] (B : BaseVertices C) :
    Nat.card (gaugeGroup C π B) = Nat.card π ^ Nat.card ↥Bᶜ := by
  classical
  rw [← Nat.card_fun]
  refine Nat.card_congr
    { toFun := fun γ v => (γ : vertices C → π) v
      invFun := fun f => ⟨fun v => if hv : v ∈ B then 1 else f ⟨v, hv⟩,
        (Subgroup.mem_pi B).2 fun v hv => by simp only [hv, ↓reduceDIte, one_mem]⟩
      left_inv := fun γ => Subtype.ext (funext fun v => ?_)
      right_inv := fun f => funext fun v => dif_neg v.2 }
  by_cases hv : v ∈ B
  · simp only [dif_pos hv]
    exact (Subgroup.mem_bot.1 ((Subgroup.mem_pi B).1 γ.2 v hv)).symm
  · simp only [dif_neg hv]

/-- Agreement with §9.2: a map `γ : Vert(T) → π` lies in `F_T = gaugeGroup C π B` exactly when
it takes the value `1 ∈ π` on every base vertex.
Catalogue: qt-con-ft-the-group-of-valued-maps-on-vert-t-trivial-at-the-base-ve. -/
theorem mem_gaugeGroup_iff (B : BaseVertices C) (γ : vertices C → π) :
    γ ∈ gaugeGroup C π B ↔ ∀ v ∈ B, γ v = 1 := by
  simp only [gaugeGroup, Subgroup.mem_pi, Subgroup.mem_bot]

/-- Agreement with §9.2, as sets: the carrier of `F_T` is the set of maps `Vert(T) → π` equal to
`1` on the base vertices (the group law is the pointwise one of `vertices C → π`).
Catalogue: qt-con-ft-the-group-of-valued-maps-on-vert-t-trivial-at-the-base-ve. -/
theorem coe_gaugeGroup (B : BaseVertices C) :
    (gaugeGroup C π B : Set (vertices C → π)) = {γ | ∀ v ∈ B, γ v = 1} :=
  Set.ext fun γ => mem_gaugeGroup_iff B γ

end Topology.CWComplex.LatticeStateSumSanity

namespace HQFT.LatticeStateSumSanity

/-- Orbit counting: summing `S (γ • b)` over a finite group is summing `S` over the orbit of `b`,
each term `|G| / |orbit|` (the order of the stabilizer) times. -/
theorem sum_smul_eq {G α M : Type*} [Group G] [Fintype G] [MulAction G α] [DecidableEq α]
    [AddCommMonoid M] (b : α) (S : α → M) :
    ∑ γ : G, S (γ • b) = (Fintype.card G / (Finset.univ.image fun γ : G => γ • b).card) •
      ∑ y ∈ Finset.univ.image (fun γ : G => γ • b), S y := by
  have hfib : ∀ y ∈ Finset.univ.image (fun γ : G => γ • b),
      (Finset.univ.filter fun γ : G => γ • b = y).card =
        (Finset.univ.filter fun γ : G => γ • b = b).card := by
    intro y hy
    obtain ⟨γ₀, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.card_equiv (Equiv.mulLeft γ₀⁻¹) fun γ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, mul_smul,
        inv_smul_eq_iff]
  have hcard : Fintype.card G = (Finset.univ.image fun γ : G => γ • b).card *
      (Finset.univ.filter fun γ : G => γ • b = b).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image (fun γ : G => γ • b) Finset.univ,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hpos : 0 < (Finset.univ.image fun γ : G => γ • b).card :=
    Finset.card_pos.2 ⟨b, Finset.mem_image.2 ⟨1, Finset.mem_univ _, one_smul _ _⟩⟩
  calc ∑ γ : G, S (γ • b)
      = ∑ y ∈ Finset.univ.image (fun γ : G => γ • b),
          (Finset.univ.filter fun γ : G => γ • b = y).card • S y :=
        Finset.sum_comp S _
    _ = ∑ y ∈ Finset.univ.image (fun γ : G => γ • b),
          (Finset.univ.filter fun γ : G => γ • b = b).card • S y :=
        Finset.sum_congr rfl fun y hy => by rw [hfib y hy]
    _ = _ := by rw [← Finset.smul_sum, hcard, Nat.mul_div_cancel_left _ hpos]

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [DecidableEq π] {X : Type v} [TopologicalSpace X] {x : X}
  (h : IsBiangularAlgebra 𝒜) {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)]
  [IsEmpty W.base₀.M] [IsEmpty W.base₁.M] {m : ℕ} (P : W.FlagPresentation 0 m 0)
  (φ : (FundamentalGroup X x)ᵐᵒᵖ ≃* π)

omit [CWComplex (univ : Set W.W)] in
/-- A closed X-surface has no base points, so its CW-decompositions have no base vertices. -/
theorem basepoints_eq_empty : W.basepoints = ∅ := by
  simp only [XCobordism.basepoints, Set.eq_empty_of_isEmpty W.base₀.basepoints,
    Set.eq_empty_of_isEmpty W.base₁.basepoints, Set.image_empty, Set.union_empty]

end HQFT.LatticeStateSumSanity

namespace HQFT.LatticeStateSumSanity

/-- Flag data of the sphere with one face and no edge. -/
def sphereFlag : FlagData 0 0 0 where
  Cell := Unit
  sides := fun _ => 0
  flag := @Equiv.equivOfIsEmpty _ _ ⟨fun p => p.2.elim0⟩
    ⟨fun s => Sum.elim (fun i => i.elim0) (Sum.elim (fun p => p.1.elim0) (fun i => i.elim0)) s⟩

/-- A face with no side (any `n` equal to `0`) has §9.1 face form `η (1_L, 1_L) = Tr (id | L)`. -/
theorem faceForm_of_eq_zero {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L]
    {𝒜 : π → Submodule K L} [Finite π] (h : IsGroupGradedAlgebra 𝒜) {n : ℕ} (hn : n = 0)
    (v : Fin n → L) :
    ((h.regularTrace ∘ₗ (Algebra.lmul K L).toLinearMap).compMultilinearMap
      (MultilinearMap.mkPiAlgebraFin K n L)) v = h.regularTrace LinearMap.id := by
  subst hn
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
    LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, List.ofFn_zero,
    List.prod_nil, map_one]
  rfl

/-- Closed flag data without edges have only zero-sided faces, so the non-degenerate state sum is
`η (1_L, 1_L) ^ #cells = Tr (id | L) ^ #cells`. -/
theorem nonDeg_stateSum_of_edgeless {π K L : Type*} [Group π] [CommRing K] [Ring L]
    [Algebra K L] {𝒜 : π → Submodule K L} [Finite π] (h : IsNonDegenerateAlgebra 𝒜)
    (d : FlagData 0 0 0) (g : Fin 0 → π) :
    h.stateSum d g = h.toIsGroupGradedAlgebra.regularTrace LinearMap.id ^ Fintype.card d.Cell := by
  have hs : ∀ c, d.sides c = 0 := fun c => by
    by_contra hc
    rcases d.flag ⟨c, ⟨0, Nat.pos_of_ne_zero hc⟩⟩ with i | ⟨i, -⟩ | i <;> exact i.elim0
  unfold IsNonDegenerateAlgebra.stateSum IsNonDegenerateAlgebra.amplitude
  simp only [TensorPower.algebraMap₀, LinearEquiv.symm_symm, List.ofFn_zero, List.prod_nil, mul_one,
    LinearMap.mulRight_one, LinearMap.id_comp, DirectSum.component_comp_lof_same, LinearMap.comp_id,
    PiTensorProduct.isEmptyEquiv_symm_apply, one_smul, PiTensorProduct.lift.tprod,
    LinearMap.compMultilinearMap_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul,
    PiTensorProduct.isEmptyEquiv_apply_tprod, smul_eq_mul]
  rw [MultilinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Finset.prod_congr rfl fun c _ => faceForm_of_eq_zero h.toIsGroupGradedAlgebra (hs c) _,
    Finset.prod_const, Finset.card_univ]

/-- In `ℚ[C₂]`, `Tr (id | ℚ[C₂]) = |C₂| = 2`. -/
theorem regularTrace_id_groupRing_ratC2 :
    (NonDegenerateSanity.groupRing_isGroupGradedAlgebra (Multiplicative (ZMod 2)) ℚ).regularTrace
      LinearMap.id = 2 := by
  have h := NonDegenerateSanity.groupRing_regularTrace (Multiplicative (ZMod 2)) ℚ 1
  rw [map_one, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h
  rw [← Module.End.one_eq_id, h, show Fintype.card (Multiplicative (ZMod 2)) = 2 from rfl]
  norm_num

variable {π K L : Type*} [Group π] [CommRing K] [Ring L] [Algebra K L] {𝒜 : π → Submodule K L}
  [Finite π] {X : Type v} [TopologicalSpace X] {x : X}
  (h : IsNonDegenerateAlgebra 𝒜) {W : XSurface.{u} X x} [CWComplex (univ : Set W.W)]
  [IsEmpty W.base₀.M] [IsEmpty W.base₁.M] {m : ℕ} (P : W.FlagPresentation 0 m 0)
  (φ : (FundamentalGroup X x)ᵐᵒᵖ ≃* π)

/-- If `g₀` is the only characteristic π-system, `⟨W⟩_L = ⟨g₀⟩`, the state sum of §9.3 with the
§9.1 inner product. This follows the corresponding statement of the source, with a repair: it takes
`L` non-degenerate (over a finite `π`) and sums `latticeStateSum9` in place of the §7.1-valued
`latticeStateSum`.
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
theorem totalLatticeStateSum_of_unique_nonDeg
    (g₀ : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ)
    (hG : ∀ g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ,
      (∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints) ↔ g = g₀) :
    XSurface.totalLatticeStateSum h P φ = XSurface.latticeStateSum9 h P φ.toMonoidHom g₀ := by
  unfold XSurface.totalLatticeStateSum
  refine (finsum_congr fun g => finsum_congr_Prop (propext (hG g)) fun _ => rfl).trans ?_
  exact finsum_cond_eq_left

/-- With no characteristic π-system, `⟨W⟩_L = 0`. This follows the corresponding statement of the
source, with a repair: it takes `L` non-degenerate over a finite `π`.
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
theorem totalLatticeStateSum_of_forall_not_nonDeg
    (hG : ∀ g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ,
      ¬ ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints) :
    XSurface.totalLatticeStateSum h P φ = 0 := by
  unfold XSurface.totalLatticeStateSum
  refine finsum_eq_zero_of_forall_eq_zero fun g => ?_
  have : IsEmpty (∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints) :=
    ⟨hG g⟩
  exact finsum_of_isEmpty _

/-- (9.3.a): `τ(W) = (|π|^{n_T} / card G) ⟨W⟩_L` with `n_T` the number of vertices of `T`.
This follows the corresponding statement of the source, with a repair: it takes `L`
non-degenerate over a finite `π`; the factor is unchanged.
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
theorem renormalizedLatticeStateSum_eq_pow_nonDeg [Finite (vertices (univ : Set W.W))] :
    XSurface.renormalizedLatticeStateSum h P φ =
      (Nat.card π ^ Nat.card (vertices (univ : Set W.W)) /
        Nat.card {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ //
          ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints}) •
        XSurface.totalLatticeStateSum h P φ := by
  have hF : Nat.card (gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
      (Subtype.val ⁻¹' W.basepoints)) = Nat.card π ^ Nat.card (vertices (univ : Set W.W)) := by
    rw [basepoints_eq_empty, Set.preimage_empty, gaugeGroup, Subgroup.pi_empty, Subgroup.card_top,
      Nat.card_fun, Nat.card_congr φ.toEquiv]
  unfold XSurface.renormalizedLatticeStateSum
  rw [hF]

/-- The source's equivalent form: if the characteristic π-systems form the `F_T`-orbit of `g₀`,
then `τ(W) = Σ_{γ ∈ F_T} ⟨γ g₀⟩`, each `⟨γ g₀⟩` the state sum with the §9.1 inner product. Here `L` is non-degenerate and the summand is `IsNonDegenerateAlgebra.stateSum`.
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
theorem renormalizedLatticeStateSum_eq_sum_gauge_nonDeg [Finite (vertices (univ : Set W.W))]
    (g₀ : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ)
    (hG : (fun g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ =>
        (g : OrientedEdge (univ : Set W.W) → (FundamentalGroup X x)ᵐᵒᵖ)) ''
        {g | ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints} =
      MulAction.orbit (gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ
        (Subtype.val ⁻¹' W.basepoints)) ⇑g₀) :
    XSurface.renormalizedLatticeStateSum h P φ =
      ∑ᶠ γ : gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ (Subtype.val ⁻¹' W.basepoints),
        h.stateSum P.toFlagData fun e => φ ((γ • ⇑g₀) (P.edge (.inr (.inl (e, 0))))) := by
  classical
  unfold XSurface.renormalizedLatticeStateSum
  set F := gaugeGroup (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ (Subtype.val ⁻¹' W.basepoints)
  set b : OrientedEdge (univ : Set W.W) → (FundamentalGroup X x)ᵐᵒᵖ := ⇑g₀
  have : Finite (FundamentalGroup X x)ᵐᵒᵖ := Finite.of_equiv π φ.symm.toEquiv
  let := Fintype.ofFinite F
  have hinj : Function.Injective fun g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ =>
      (g : OrientedEdge (univ : Set W.W) → (FundamentalGroup X x)ᵐᵒᵖ) := DFunLike.coe_injective
  have hOrb : MulAction.orbit F b = ↑(Finset.univ.image fun γ : F => γ • b) := by
    ext y
    simp only [MulAction.mem_orbit_iff, Subtype.exists, Finset.coe_image, Finset.coe_univ,
      image_univ, mem_range]
  have hTotal : XSurface.totalLatticeStateSum h P φ = ∑ y ∈ Finset.univ.image (fun γ : F => γ • b),
      h.stateSum P.toFlagData fun e => φ (y (P.edge (.inr (.inl (e, 0))))) := by
    unfold XSurface.totalLatticeStateSum
    rw [← finsum_mem_coe_finset, ← hOrb, ← hG, finsum_mem_image hinj.injOn]
    rfl
  have hCardG : Nat.card {g : PiSystem (univ : Set W.W) (FundamentalGroup X x)ᵐᵒᵖ //
      ∃ f : C(W.W, X), g.IsAssociatedMap f ∧ f.HomotopicRel W.charMap W.basepoints} =
      (Finset.univ.image fun γ : F => γ • b).card := by
    have h1 : Nat.card (MulAction.orbit F b) = (Finset.univ.image fun γ : F => γ • b).card := by
      rw [hOrb]
      exact Nat.card_eq_finsetCard _
    rw [← h1, ← hG, Nat.card_image_of_injective hinj]
    rfl
  rw [hCardG, hTotal, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  exact (sum_smul_eq b fun y => h.stateSum P.toFlagData fun e =>
    φ (y (P.edge (.inr (.inl (e, 0)))))).symm

open scoped TensorProduct in
/-- Agreement with the lattice cobordism homomorphism: the block of a closed `W` (between the lines
`A(∅) = K`) multiplies by the renormalized state sum `τ(W)`.
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
theorem latticeBlock_eq_renormalizedLatticeStateSum [CWComplex (univ : Set W.xBase₀.M)]
    [CWComplex (univ : Set W.xBase₁.M)] (s₀ : W.xBase₀.CharacteristicEnrichedSystem)
    (s₁ : W.xBase₁.CharacteristicEnrichedSystem) (v₀) (v₁) :
    XSurface.latticeBlock (d₀ := ComplementaryLemmas.emptyDecomposition W.xBase₀)
        (d₁ := ComplementaryLemmas.emptyDecomposition W.xBase₁) h P φ.toMonoidHom s₀ s₁
        (PiTensorProduct.tprod K v₀) =
      XSurface.renormalizedLatticeStateSum h P φ • PiTensorProduct.tprod K v₁ :=
  ComplementaryLemmas.latticeBlock_closed h φ P s₀ s₁ v₀ v₁

/-- Characterisation (`⟨S²⟩ = η (1_L, 1_L)`): the one-face sphere has state sum `Tr (id | L)`,
the trace on all of `L` of §9.1, not the trace `Tr (id | L₁)` on `L₁` of §7.1.
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
theorem stateSum_sphere_eq_regularTrace :
    h.stateSum sphereFlag Fin.elim0 = h.toIsGroupGradedAlgebra.regularTrace LinearMap.id := by
  rw [nonDeg_stateSum_of_edgeless, show Fintype.card sphereFlag.Cell = 1 from rfl, pow_one]

/-- At concrete parameters: in `ℚ[C₂]` every closed one-face flag datum without edges has
state sum `Tr (id | ℚ[C₂]) = 2 = |π| · rank L₁`; the §7.1 form would give `rank L₁ = 1`.
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
theorem stateSum_edgeless_groupRing_ratC2 :
    ∀ (h : IsNonDegenerateAlgebra (MonoidAlgebra.grade ℚ (A := ℚ) (Multiplicative (ZMod 2))))
      (d : FlagData 0 0 0), Fintype.card d.Cell = 1 → h.stateSum d Fin.elim0 = 2 := by
  intro h d hd
  rw [nonDeg_stateSum_of_edgeless, hd, pow_one]
  exact regularTrace_id_groupRing_ratC2

/-- The source's sphere: for the group ring `ℚ[C₂]`, `⟨S²⟩ = 2` on the one-face sphere.
Catalogue: qt-con-renormalized-lattice-state-sum-w-of-a-closed-x-surface. -/
theorem stateSum_sphere_groupRing_ratC2 :
    NonDegenerateSanity.groupRing_ratC2_nonDeg.stateSum sphereFlag Fin.elim0 = (2 : ℚ) :=
  stateSum_edgeless_groupRing_ratC2 _ _ rfl

end HQFT.LatticeStateSumSanity

end
