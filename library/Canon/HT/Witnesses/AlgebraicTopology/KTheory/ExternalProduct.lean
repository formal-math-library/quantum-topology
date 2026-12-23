import Canon.AlgebraicTopology.KTheory.ExternalProduct
import Canon.AlgebraicTopology.KTheory.ExternalProduct.Sanity

open Bundle Bundle.ComplexVectorBundle Bundle.ComplexKTheory Topology TensorProduct

namespace HT.Witnesses.AlgebraicTopology.KTheory.ExternalProduct

section Discrete

variable {X : Type} [TopologicalSpace X]

/-- Over a discrete base, a map out of a total space is continuous once it is continuous on each
fibre, read through any linear identification of the fibre with a finite-dimensional space. -/
theorem continuous_of_fibre [DiscreteTopology X] (ξ : ComplexVectorBundle X) {Z : Type*}
    [TopologicalSpace Z] (f : TotalSpace ℂ ξ.E → Z)
    (hf : ∀ (x : X) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (L : ξ.E x ≃ₗ[ℂ] F), Continuous fun w => f ⟨x, L.symm w⟩) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, c, -⟩ := ξ.locallyTrivial p.proj
  let L : ξ.E p.proj ≃ₗ[ℂ] F := LinearEquiv.ofLinearMap (φ p.proj) (ψ p.proj)
    (LinearMap.ext (h₂ p.proj hx)) (LinearMap.ext (h₁ p.proj hx))
  have hS : IsOpen (TotalSpace.proj ⁻¹' {p.proj} : Set (TotalSpace ℂ ξ.E)) :=
    (isOpen_discrete _).preimage ξ.continuous_proj
  have hsub : (TotalSpace.proj ⁻¹' {p.proj} : Set (TotalSpace ℂ ξ.E)) ⊆
      TotalSpace.proj ⁻¹' U := fun q hq => by
    rw [Set.mem_preimage, Set.mem_singleton_iff.1 hq]; exact hx
  have hc : ContinuousOn (fun q : TotalSpace ℂ ξ.E => (fun w => f ⟨p.proj, L.symm w⟩)
      (φ q.proj q.snd)) (TotalSpace.proj ⁻¹' {p.proj}) :=
    (hf p.proj F L).comp_continuousOn (continuous_snd.comp_continuousOn (c.mono hsub))
  refine (hc.congr fun q hq => ?_).continuousAt (hS.mem_nhds rfl)
  obtain ⟨y, v⟩ := q
  obtain rfl : y = p.proj := hq
  show f ⟨p.proj, v⟩ = f ⟨p.proj, ψ p.proj (φ p.proj v)⟩
  rw [h₁ _ hx v]

/-- A map into a single fibre of a total space is continuous once it is continuous read through
every linear identification of the fibre with a finite-dimensional space. -/
theorem continuous_into_fibre (η : ComplexVectorBundle X) (x : X) {Z : Type*}
    [TopologicalSpace Z] (g : Z → η.E x)
    (hg : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      (L : η.E x ≃ₗ[ℂ] F), Continuous fun z => L (g z)) :
    Continuous fun z => (⟨x, g z⟩ : TotalSpace ℂ η.E) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, -, c'⟩ := η.locallyTrivial x
  let L : η.E x ≃ₗ[ℂ] F := LinearEquiv.ofLinearMap (φ x) (ψ x)
    (LinearMap.ext (h₂ x hx)) (LinearMap.ext (h₁ x hx))
  refine (c'.comp_continuous (continuous_const.prodMk (hg F L)) fun _ => ⟨hx, trivial⟩).congr
    fun z => ?_
  show (⟨x, ψ x (φ x (g z))⟩ : TotalSpace ℂ η.E) = ⟨x, g z⟩
  rw [h₁ x hx]

/-- Over a discrete base, bundles with the same rank at every point are isomorphic. -/
theorem isomorphic_of_finrank_eq [DiscreteTopology X] (ξ η : ComplexVectorBundle X)
    (h : ∀ x, Module.finrank ℂ (ξ.E x) = Module.finrank ℂ (η.E x)) : ξ.Isomorphic η := by
  have := ExternalProductSanity.finite_fibre ξ
  have := ExternalProductSanity.finite_fibre η
  let e : ∀ x, ξ.E x ≃ₗ[ℂ] η.E x := fun x => LinearEquiv.ofFinrankEq _ _ (h x)
  refine ⟨e, ?_, ?_⟩
  · refine continuous_of_fibre ξ _ fun x F _ _ _ L => continuous_into_fibre η x _
      fun F' _ _ _ L' => ?_
    exact (L'.toLinearMap ∘ₗ (e x).toLinearMap ∘ₗ
      L.symm.toLinearMap).continuous_of_finiteDimensional
  · refine continuous_of_fibre η _ fun x F _ _ _ L => continuous_into_fibre ξ x _
      fun F' _ _ _ L' => ?_
    exact (L'.toLinearMap ∘ₗ (e x).symm.toLinearMap ∘ₗ
      L.symm.toLinearMap).continuous_of_finiteDimensional

end Discrete

section Rank

variable {B : Type} [TopologicalSpace B]

/-- The rank of `ξ ⊕ η` at `x` is the sum of the ranks. -/
theorem finrank_whitneySum (ξ η : ComplexVectorBundle B) (x : B) :
    Module.finrank ℂ ((ξ.whitneySum η).E x) =
      Module.finrank ℂ (ξ.E x) + Module.finrank ℂ (η.E x) :=
  haveI := ExternalProductSanity.finite_fibre ξ x
  haveI := ExternalProductSanity.finite_fibre η x
  Module.finrank_prod

/-- The rank at `x`, `Vect(B) → ℤ`, additive. -/
noncomputable def vectRankAt (x : B) : Vect B →+ ℤ where
  toFun := Quotient.lift (fun ξ : ComplexVectorBundle B => (Module.finrank ℂ (ξ.E x) : ℤ))
    fun _ _ ⟨h, _, _⟩ => by simp only [(h x).finrank_eq]
  map_zero' := by
    show (Module.finrank ℂ ((trivial 0 : ComplexVectorBundle B).E x) : ℤ) = 0
    rw [ExternalProductSanity.finrank_trivial, Nat.cast_zero]
  map_add' a b := Quotient.inductionOn₂ a b fun ξ η => by
    show (Module.finrank ℂ ((ξ.whitneySum η).E x) : ℤ) =
      Module.finrank ℂ (ξ.E x) + Module.finrank ℂ (η.E x)
    rw [finrank_whitneySum, Nat.cast_add]

/-- The rank at `x`, `K(B) → ℤ`. -/
noncomputable def rankAt (x : B) : ComplexKTheory B →+ ℤ :=
  Algebra.GrothendieckAddGroup.lift (vectRankAt x)

theorem rankAt_of (x : B) (a : Vect B) :
    rankAt x (Algebra.GrothendieckAddGroup.of a) = vectRankAt x a :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) a

/-- Two additive maps out of `K(B)` agreeing on classes of bundles agree. -/
theorem kHom_ext {G : Type*} [AddCommGroup G] {f g : ComplexKTheory B →+ G}
    (h : ∀ ξ : ComplexVectorBundle B,
      f (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)) =
        g (Algebra.GrothendieckAddGroup.of (Vect.mk ξ))) : f = g :=
  Algebra.GrothendieckAddGroup.lift.symm.injective
    (AddMonoidHom.ext fun a => Quotient.inductionOn a h)

variable {C : Type} [TopologicalSpace C]

/-- The rank is natural: `rank_y (f^*m) = rank_{f y} m`. -/
theorem rankAt_pullback (f : C(C, B)) (y : C) (m : ComplexKTheory B) :
    rankAt y (ComplexKTheory.pullback f m) = rankAt (f y) m :=
  DFunLike.congr_fun (kHom_ext (f := (rankAt y).comp (ComplexKTheory.pullback f))
    (g := rankAt (f y)) fun ξ => by
      simp only [AddMonoidHom.comp_apply, ExternalProductSanity.kPullback_of, rankAt_of]
      rfl) m

/-- The rank is multiplicative for the ring structure of any tensor structure. -/
theorem rankAt_mul (T : TensorProductData B) (x : B) (u v : ComplexKTheory B) :
    rankAt x (letI := T.commRing; u * v) = rankAt x u * rankAt x v := by
  let _ := T.commRing
  let _ := T.vectCommSemiring
  have base : ∀ ξ η : ComplexVectorBundle B,
      rankAt x (Algebra.GrothendieckAddGroup.of (Vect.mk ξ) *
        Algebra.GrothendieckAddGroup.of (Vect.mk η)) =
      rankAt x (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)) *
        rankAt x (Algebra.GrothendieckAddGroup.of (Vect.mk η)) := fun ξ η => by
    rw [show Algebra.GrothendieckAddGroup.of (Vect.mk ξ) *
        Algebra.GrothendieckAddGroup.of (Vect.mk η) =
        Algebra.GrothendieckAddGroup.of (Vect.mk ξ * Vect.mk η) from
      (map_mul (Algebra.GrothendieckAddGroup.ofRingHom (M := Vect B)) _ _).symm,
      rankAt_of, rankAt_of, rankAt_of]
    show (Module.finrank ℂ ((T.tensor ξ η).E x) : ℤ) =
      Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x)
    rw [ExternalProductSanity.finrank_tensor, Nat.cast_mul]
  have h := kHom_ext (f := (rankAt x).comp (AddMonoidHom.mulRight v))
    (g := (AddMonoidHom.mulRight (rankAt x v)).comp (rankAt x)) fun ξ => by
      simpa using DFunLike.congr_fun (kHom_ext
        (f := (rankAt x).comp (AddMonoidHom.mulLeft (Algebra.GrothendieckAddGroup.of (Vect.mk ξ))))
        (g := (AddMonoidHom.mulLeft (rankAt x (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)))).comp
          (rankAt x)) fun η => by simpa using base ξ η) v
  simpa using DFunLike.congr_fun h u

/-- Over a discrete base a class in `K` is determined by its ranks. -/
theorem eq_of_rankAt [DiscreteTopology B] (m m' : ComplexKTheory B)
    (h : ∀ x, rankAt x m = rankAt x m') : m = m' := by
  rw [← sub_eq_zero]
  have h0 : ∀ x, rankAt x (m - m') = 0 := fun x => by rw [map_sub, h x, sub_self]
  generalize m - m' = d at h0
  revert h0
  refine AddLocalization.ind (fun y => ?_) d
  obtain ⟨a, s, hs⟩ := y
  intro h0
  have ho : ∀ v : Vect B, Algebra.GrothendieckAddGroup.of v =
      (AddLocalization.mk v 0 : ComplexKTheory B) :=
    fun v => (AddLocalization.mk_zero_eq_addMonoidOf_mk v).symm
  have e : (AddLocalization.mk a ⟨s, hs⟩ : ComplexKTheory B) =
      Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of s := by
    rw [eq_sub_iff_add_eq, ho, ho, AddLocalization.mk_add, AddLocalization.mk_eq_mk_iff,
      AddLocalization.r_iff_exists]
    exact ⟨0, by simp [add_comm]⟩
  rw [e] at h0 ⊢
  obtain ⟨ξ, rfl⟩ : ∃ ξ, a = Vect.mk ξ := (Quotient.exists_rep a).imp fun _ h => h.symm
  obtain ⟨η, rfl⟩ : ∃ η, s = Vect.mk η := (Quotient.exists_rep s).imp fun _ h => h.symm
  have hr : ∀ x, Module.finrank ℂ (ξ.E x) = Module.finrank ℂ (η.E x) := fun x => by
    have hx := h0 x
    rw [map_sub, rankAt_of, rankAt_of, sub_eq_zero] at hx
    exact Nat.cast_inj.1 hx
  have hq : Vect.mk ξ = Vect.mk η := Quotient.sound (isomorphic_of_finrank_eq ξ η hr)
  rw [hq, sub_self]

end Rank

section Tensor

variable {X : Type} [TopologicalSpace X]

/-- Over a discrete base, subspaces `V x` of a fixed finite-dimensional `W` form a complex vector
bundle, its total space topologised as a subspace of `X × W`. -/
noncomputable def ofSubspaces [DiscreteTopology X] (W : Type) [NormedAddCommGroup W]
    [NormedSpace ℂ W] [FiniteDimensional ℂ W] (V : X → Submodule ℂ W) : ComplexVectorBundle X :=
  letI : TopologicalSpace (TotalSpace ℂ fun x => V x) :=
    TopologicalSpace.induced (fun p => (p.proj, (p.snd : W))) inferInstance
  have hc : IsInducing fun p : TotalSpace ℂ (fun x => V x) => (p.proj, (p.snd : W)) :=
    IsInducing.induced _
  { E := fun x => V x
    continuous_proj := continuous_fst.comp hc.continuous
    locallyTrivial := fun x => by
      have P : ∀ y, ∃ C : Submodule ℂ W, IsCompl (V y) C := fun y => Submodule.exists_isCompl _
      let π' : ∀ y, W →ₗ[ℂ] V y := fun y =>
        Submodule.projectionOnto (V y) _ (P y).choose_spec
      have hπ : ∀ y (v : V y), π' y v = v := fun y v => by simp [π']
      refine ⟨V x, inferInstance, inferInstance, inferInstance, {x},
        fun y => π' x ∘ₗ (V y).subtype, fun y => π' y ∘ₗ (V x).subtype, isOpen_discrete _, rfl,
        ?_, ?_, ?_, ?_⟩
      · rintro y hy v
        obtain rfl : y = x := hy
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, hπ]
      · rintro y hy w
        obtain rfl : y = x := hy
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, hπ]
      · exact ((continuous_fst.comp hc.continuous).prodMk
          ((π' x).continuous_of_finiteDimensional.comp
            (continuous_snd.comp hc.continuous))).continuousOn
      · refine hc.continuousOn_iff.2 (ContinuousOn.congr (f := fun q : X × V x => (q.1, (q.2 : W)))
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn ?_)
        rintro ⟨y, w⟩ ⟨hy, -⟩
        obtain rfl : y = x := hy
        show (y, ((π' y (w : W) : V y) : W)) = (y, (w : W))
        rw [hπ] }

variable [Fintype X] [DecidableEq X] [DiscreteTopology X]

/-- The rank `rank ξ_x · rank η_x` of `ξ ⊗ η` at `x`. -/
noncomputable def tensorRank (ξ η : ComplexVectorBundle X) (x : X) : ℕ :=
  Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x)

/-- The ambient space `∏ₓ ℂ^{rank ξ_x · rank η_x}` of the fibres of `ξ ⊗ η`. -/
abbrev TensorModel (ξ η : ComplexVectorBundle X) : Type :=
  ∀ x, Fin (tensorRank ξ η x) → ℂ

/-- The fibre of `ξ ⊗ η` over `x`: the `x`-th summand of `TensorModel ξ η`. -/
noncomputable def tensorFibre (ξ η : ComplexVectorBundle X) (x : X) :
    Submodule ℂ (TensorModel ξ η) :=
  LinearMap.range (LinearMap.single ℂ (fun x => Fin (tensorRank ξ η x) → ℂ) x)

/-- The tensor product bundle `ξ ⊗ η` over a finite discrete space. -/
noncomputable def tensor (ξ η : ComplexVectorBundle X) : ComplexVectorBundle X :=
  ofSubspaces (TensorModel ξ η) (tensorFibre ξ η)

omit [Fintype X] [DiscreteTopology X] in
/-- The `x`-th summand of `TensorModel ξ η` has dimension `rank ξ_x · rank η_x`. -/
theorem finrank_tensorFibre (ξ η : ComplexVectorBundle X) (x : X) :
    Module.finrank ℂ (tensorFibre ξ η x) = tensorRank ξ η x := by
  rw [tensorFibre, LinearMap.finrank_range_of_inj
    (f := LinearMap.single ℂ (fun x => Fin (tensorRank ξ η x) → ℂ) x)
    fun _ _ h => Pi.single_injective x h,
    Module.finrank_fin_fun]

/-- The rank of `ξ ⊗ η` is the product of the ranks. -/
theorem finrank_tensor (ξ η : ComplexVectorBundle X) (x : X) :
    Module.finrank ℂ ((tensor ξ η).E x) =
      Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x) :=
  finrank_tensorFibre ξ η x

/-- The fibre of `ξ ⊗ η` over `x` is `ξ_x ⊗ η_x`. -/
noncomputable def fiberEquiv (ξ η : ComplexVectorBundle X) (x : X) :
    (tensor ξ η).E x ≃ₗ[ℂ] ξ.E x ⊗[ℂ] η.E x :=
  haveI := ExternalProductSanity.finite_fibre ξ x
  haveI := ExternalProductSanity.finite_fibre η x
  haveI := ExternalProductSanity.finite_fibre (tensor ξ η) x
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_tensor, Module.finrank_tensorProduct])

/-- `(v, w) ↦ v ⊗ w` is continuous from `ξ ⊕ η` to `ξ ⊗ η`. -/
theorem continuous_tmul (ξ η : ComplexVectorBundle X) :
    Continuous fun p : TotalSpace ℂ (fun x => ξ.E x × η.E x) =>
      (⟨p.proj, (fiberEquiv ξ η p.proj).symm (p.snd.1 ⊗ₜ p.snd.2)⟩ :
        TotalSpace ℂ (tensor ξ η).E) := by
  have hι : IsInducing fun p : TotalSpace ℂ (tensor ξ η).E =>
      (p.proj, ((id p.snd : tensorFibre ξ η p.proj) : TensorModel ξ η)) := IsInducing.induced _
  refine continuous_of_fibre (ξ.whitneySum η) _ fun x F _ _ _ L => ?_
  refine hι.continuous_iff.2 (continuous_const.prodMk ?_)
  let β : ξ.E x →ₗ[ℂ] η.E x →ₗ[ℂ] TensorModel ξ η := (TensorProduct.mk ℂ _ _).compr₂
    ((tensorFibre ξ η x).subtype ∘ₗ (fiberEquiv ξ η x).symm.toLinearMap)
  let γ : F →ₗ[ℂ] F →ₗ[ℂ] TensorModel ξ η :=
    (β ∘ₗ (LinearMap.fst ℂ _ _ ∘ₗ L.symm.toLinearMap)).compl₂
      (LinearMap.snd ℂ _ _ ∘ₗ L.symm.toLinearMap)
  let Γ : F →ₗ[ℂ] F →L[ℂ] TensorModel ξ η :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ γ
  exact (Γ.continuous_of_finiteDimensional.clm_apply continuous_id).congr fun w => rfl

/-- The tensor product of complex vector bundles over a finite discrete space, fibre
`ξ_x ⊗ η_x` over `x`, with its laws. -/
noncomputable def tensorProductData : TensorProductData X where
  tensor := tensor
  fiberEquiv := fiberEquiv
  continuous_tmul := continuous_tmul
  congr := fun ⟨h, _, _⟩ ⟨k, _, _⟩ => isomorphic_of_finrank_eq _ _ fun x => by
    rw [finrank_tensor, finrank_tensor, (h x).finrank_eq, (k x).finrank_eq]
  assoc ξ η ζ := isomorphic_of_finrank_eq _ _ fun x => by
    simp only [finrank_tensor, mul_assoc]
  comm ξ η := isomorphic_of_finrank_eq _ _ fun x => by
    simp only [finrank_tensor, mul_comm]
  one_tensor ξ := isomorphic_of_finrank_eq _ _ fun x => by
    rw [finrank_tensor, ExternalProductSanity.finrank_trivial, one_mul]
  zero_tensor ξ := isomorphic_of_finrank_eq _ _ fun x => by
    rw [finrank_tensor, ExternalProductSanity.finrank_trivial, zero_mul]
  tensor_whitneySum ξ η ζ := isomorphic_of_finrank_eq _ _ fun x => by
    rw [finrank_tensor, finrank_whitneySum, finrank_whitneySum, finrank_tensor, finrank_tensor,
      mul_add]

end Tensor

section Reduced

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A reduced class has rank `0` at the basepoint. -/
theorem rankAt_reduced (x₀ : X) (a : reduced x₀) : rankAt x₀ (a : ComplexKTheory X) = 0 := by
  have ha : ComplexKTheory.pullback (ContinuousMap.const Unit x₀) a = 0 := a.2
  have hr := rankAt_pullback (ContinuousMap.const Unit x₀) () (a : ComplexKTheory X)
  rw [ha, map_zero] at hr
  exact hr.symm

/-- The rank of `a ∗ b` at `(x, y)` is `rank_x a · rank_y b`. -/
theorem rankAt_externalProduct (T : TensorProductData (X × Y)) (a : ComplexKTheory X)
    (b : ComplexKTheory Y) (p : X × Y) :
    rankAt p (externalProduct T (a ⊗ₜ[ℤ] b)) = rankAt p.1 a * rankAt p.2 b := by
  change rankAt p (letI := T.commRing
    ComplexKTheory.pullback (ContinuousMap.fst : C(X × Y, X)) a *
      ComplexKTheory.pullback (ContinuousMap.snd : C(X × Y, Y)) b) = _
  rw [rankAt_mul, rankAt_pullback, rankAt_pullback]
  rfl

end Reduced

/-- `(x, y) ↦ (x ∧ y, x ∧ y)`: constant `(false, false)` on the wedge `S⁰ ∨ S⁰`. -/
def smashSectionFun (p : Bool × Bool) : Bool × Bool :=
  if p.1 && p.2 then (true, true) else (false, false)

/-- The section `s : S⁰ ∧ S⁰ → S⁰ × S⁰` of the quotient map: `s(true ∧ true) = (true, true)`,
`s(base) = (false, false)`. -/
def smashSection : C(SmashProduct false false, Bool × Bool) :=
  ⟨Quot.lift smashSectionFun (by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨h, h'⟩
    simp only at h h'
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [smashSectionFun]),
    continuous_quot_lift _ continuous_of_discreteTopology⟩

/-- The quotient map `q : S⁰ × S⁰ → S⁰ ∧ S⁰`. -/
def smashQuot : C(Bool × Bool, SmashProduct false false) :=
  ⟨fun p => SmashProduct.mk false false p.1 p.2, continuous_quot_mk⟩

/-- The external product on reduced classes, before restricting the codomain. -/
noncomputable def extReduced (T : TensorProductData (Bool × Bool)) :
    reduced false ⊗[ℤ] reduced false →+ ComplexKTheory (Bool × Bool) :=
  ((externalProduct T).comp (TensorProduct.map (reduced false).subtype.toIntLinearMap
    (reduced false).subtype.toIntLinearMap)).toAddMonoidHom

theorem extReduced_tmul (T : TensorProductData (Bool × Bool)) (a b : reduced false) :
    extReduced T (a ⊗ₜ b) =
      externalProduct T ((a : ComplexKTheory Bool) ⊗ₜ (b : ComplexKTheory Bool)) :=
  rfl

/-- The external product of reduced classes has rank `0` on the wedge. -/
theorem rankAt_extReduced (T : TensorProductData (Bool × Bool))
    (t : reduced false ⊗[ℤ] reduced false) (p : Bool × Bool) (hp : p.1 = false ∨ p.2 = false) :
    rankAt p (extReduced T t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a b =>
    rw [extReduced_tmul, rankAt_externalProduct]
    rcases hp with h | h
    · rw [h, rankAt_reduced, zero_mul]
    · rw [h, rankAt_reduced, mul_zero]
  | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]

/-- `s^*(a ∗ b)` is reduced at the basepoint of `S⁰ ∧ S⁰`. -/
theorem mem_reduced_smash (T : TensorProductData (Bool × Bool))
    (t : reduced false ⊗[ℤ] reduced false) :
    ComplexKTheory.pullback smashSection (extReduced T t) ∈
      reduced (SmashProduct.base false false) := by
  show ComplexKTheory.pullback (ContinuousMap.const Unit (SmashProduct.base false false))
    (ComplexKTheory.pullback smashSection (extReduced T t)) = 0
  refine eq_of_rankAt _ _ fun u => ?_
  rw [rankAt_pullback, rankAt_pullback, (rankAt u).map_zero]
  exact rankAt_extReduced T t (smashSection (SmashProduct.base false false)) (Or.inl rfl)

/-- The map `K̃(S⁰) ⊗ K̃(S⁰) → K̃(S⁰ ∧ S⁰)`, `a ⊗ b ↦ s^*(p₁^*a · p₂^*b)`. -/
noncomputable def reducedMap (T : TensorProductData (Bool × Bool)) :
    reduced false ⊗[ℤ] reduced false →ₗ[ℤ] reduced (SmashProduct.base false false) :=
  (((ComplexKTheory.pullback smashSection).comp (extReduced T)).codRestrict
    (reduced (SmashProduct.base false false)) (mem_reduced_smash T)).toIntLinearMap

/-- The law `q^*(a * b) = p₁^*a · p₂^*b` for `s^*`: over the discrete `S⁰ × S⁰` both sides have
the same rank everywhere (`q ∘ s` moves only points of the wedge, where both ranks vanish). -/
theorem reducedMap_pullback (T : TensorProductData (Bool × Bool)) (a b : reduced false) :
    ComplexKTheory.pullback (⟨fun p => SmashProduct.mk false false p.1 p.2, continuous_quot_mk⟩ :
      C(Bool × Bool, SmashProduct false false))
      (reducedMap T (a ⊗ₜ b) : ComplexKTheory (SmashProduct false false)) =
      externalProduct T ((a : ComplexKTheory Bool) ⊗ₜ (b : ComplexKTheory Bool)) := by
  rw [← extReduced_tmul]
  refine eq_of_rankAt _ _ fun p => ?_
  show rankAt p (ComplexKTheory.pullback smashQuot
    (ComplexKTheory.pullback smashSection (extReduced T (a ⊗ₜ b)))) = _
  rw [rankAt_pullback, rankAt_pullback]
  obtain ⟨x, y⟩ := p
  cases x <;> cases y
  · exact (rankAt_extReduced T _ _ (Or.inl rfl)).trans (rankAt_extReduced T _ _ (Or.inl rfl)).symm
  · exact (rankAt_extReduced T _ _ (Or.inl rfl)).trans (rankAt_extReduced T _ _ (Or.inl rfl)).symm
  · exact (rankAt_extReduced T _ _ (Or.inl rfl)).trans (rankAt_extReduced T _ _ (Or.inr rfl)).symm
  · rfl

/-- The tensor structure on `S⁰ × S⁰ = Bool × Bool` (discrete): fibre `ξ_p ⊗ η_p` over `p`. -/
noncomputable def tensorProductDataSZero : TensorProductData (Bool × Bool) :=
  tensorProductData

/-- The reduced external product `K̃(S⁰) ⊗ K̃(S⁰) → K̃(S⁰ ∧ S⁰)` (`S⁰ = Bool`, basepoint `false`,
`K̃(S⁰) ≅ ℤ`), with the tensor structure of `S⁰ × S⁰`; non-zero on the generator
(`reducedExternalProductSZero_generator_ne_zero`).
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, §3.3.2. -/
noncomputable def reducedExternalProductSZero :
    ReducedExternalProduct tensorProductDataSZero false false where
  toLinearMap := reducedMap tensorProductDataSZero
  pullback_quotient := reducedMap_pullback tensorProductDataSZero

/-- The line over `true`, zero over `false`: rank `1` at `true`, `0` at `false`. -/
noncomputable def lineAtTrue : ComplexVectorBundle Bool :=
  ofSubspaces ℂ fun b => if b then ⊤ else ⊥

/-- The generator `[line at true] ∈ K̃(S⁰)`. -/
noncomputable def generator : reduced false :=
  ⟨.of (Vect.mk lineAtTrue), by
    show ComplexKTheory.pullback (ContinuousMap.const Unit false) _ = 0
    refine eq_of_rankAt _ _ fun u => ?_
    rw [rankAt_pullback, rankAt_of, (rankAt u).map_zero]
    show ((Module.finrank ℂ ↥(if false = true then (⊤ : Submodule ℂ ℂ) else ⊥) : ℕ) : ℤ) = 0
    simp⟩

/-- Non-degeneracy: the generator squared is non-zero, of rank `1` at `true ∧ true`. -/
theorem reducedExternalProductSZero_generator_ne_zero :
    reducedExternalProductSZero.toLinearMap (generator ⊗ₜ generator) ≠ 0 := by
  intro h
  have h' := congrArg (fun z : reduced (SmashProduct.base false false) =>
    rankAt (SmashProduct.mk false false true true) (z : ComplexKTheory _)) h
  simp only [ZeroMemClass.coe_zero, map_zero] at h'
  change rankAt (SmashProduct.mk false false true true)
    (ComplexKTheory.pullback smashSection (extReduced tensorProductDataSZero
      (generator ⊗ₜ generator))) = 0 at h'
  rw [rankAt_pullback, extReduced_tmul, rankAt_externalProduct] at h'
  change rankAt true (.of (Vect.mk lineAtTrue)) * rankAt true (.of (Vect.mk lineAtTrue)) = 0 at h'
  rw [rankAt_of] at h'
  change ((Module.finrank ℂ ↥(if true = true then (⊤ : Submodule ℂ ℂ) else ⊥) : ℕ) : ℤ) *
    ((Module.finrank ℂ ↥(if true = true then (⊤ : Submodule ℂ ℂ) else ⊥) : ℕ) : ℤ) = 0 at h'
  simp at h'

end HT.Witnesses.AlgebraicTopology.KTheory.ExternalProduct
