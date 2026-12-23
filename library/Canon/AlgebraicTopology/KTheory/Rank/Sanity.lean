import Canon.AlgebraicTopology.KTheory.Rank

open Bundle Bundle.ComplexVectorBundle Topology

namespace Bundle.RankSanity

/-- The dimension of `εⁿ` is `n` at every point. -/
theorem finrank_trivial {X : Type*} [TopologicalSpace X] (n : ℕ) (x : X) :
    Module.finrank ℂ ((trivial n : ComplexVectorBundle X).E x) = n :=
  Module.finrank_fin_fun ℂ

/-- Every fibre is finite-dimensional. -/
theorem finite_fibre {X : Type*} [TopologicalSpace X] (ξ : ComplexVectorBundle X) (x : X) :
    Module.Finite ℂ (ξ.E x) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, -, -⟩ := ξ.locallyTrivial x
  exact Module.Finite.equiv (LinearEquiv.ofLinearMap (φ x) (ψ x) (LinearMap.ext (h₂ x hx))
    (LinearMap.ext (h₁ x hx))).symm

/-- The tensor product multiplies ranks. -/
theorem finrank_tensor {X : Type*} [TopologicalSpace X] (T : TensorProductData X)
    (ξ η : ComplexVectorBundle X) (x : X) :
    Module.finrank ℂ ((T.tensor ξ η).E x) =
      Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x) := by
  have := finite_fibre ξ x
  have := finite_fibre η x
  rw [(T.fiberEquiv ξ η x).finrank_eq, Module.finrank_tensorProduct]

/-- The total space of `εⁿ` is `X × ℂⁿ`. -/
theorem isInducing_trivial {X : Type*} [TopologicalSpace X] (n : ℕ) :
    IsInducing fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle X).E =>
      (p.proj, (p.snd : Fin n → ℂ)) :=
  (Trivial.isInducing_toProd X (Fin n → ℂ)).comp (IsInducing.induced
    fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle X).E =>
      (⟨p.1, p.2⟩ : TotalSpace (Fin n → ℂ) (Trivial X (Fin n → ℂ))))

/-- Over a point every complex vector bundle is isomorphic to `εⁿ`, `n` its rank. -/
theorem iso_trivial_of_unit (ξ : ComplexVectorBundle Unit) :
    ξ.Isomorphic (trivial (Module.finrank ℂ (ξ.E ()))) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hU, h₁, h₂, c, c'⟩ := ξ.locallyTrivial ()
  have hU' : ∀ y, y ∈ U := fun _ => hU
  obtain rfl : U = Set.univ := Set.eq_univ_of_forall hU'
  rw [Set.preimage_univ, continuousOn_univ] at c
  rw [Set.univ_prod_univ, continuousOn_univ] at c'
  let L : ∀ y, ξ.E y ≃ₗ[ℂ] F := fun y => LinearEquiv.ofLinearMap (φ y) (ψ y)
    (LinearMap.ext (h₂ y trivial)) (LinearMap.ext (h₁ y trivial))
  let A : F ≃L[ℂ] (Fin (Module.finrank ℂ (ξ.E ())) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun]; exact (L ()).finrank_eq.symm)
  have t := isInducing_trivial (X := Unit) (Module.finrank ℂ (ξ.E ()))
  refine ⟨fun y => (L y).trans A.toLinearEquiv, ?_, ?_⟩
  · exact t.continuous_iff.2 (((continuous_fst.comp c).prodMk
      (A.continuous.comp (continuous_snd.comp c))).congr fun _ => rfl)
  · exact (c'.comp ((continuous_fst.comp t.continuous).prodMk
      (A.symm.continuous.comp (continuous_snd.comp t.continuous)))).congr fun _ => rfl

/-- Over a point, bundles of equal rank have equal classes. -/
theorem vect_unit_mk_eq (ξ η : ComplexVectorBundle Unit)
    (h : Module.finrank ℂ (ξ.E ()) = Module.finrank ℂ (η.E ())) : Vect.mk ξ = Vect.mk η := by
  have h₁ := iso_trivial_of_unit ξ
  rw [h] at h₁
  exact Quotient.sound ((isoSetoid Unit).iseqv.trans h₁
    ((isoSetoid Unit).iseqv.symm (iso_trivial_of_unit η)))

/-- The rank of a class of `Vect(∗)`, computed without `Vect.dimension`. -/
noncomputable def vectUnitRank : Vect Unit → ℕ :=
  Quotient.lift (fun ξ : ComplexVectorBundle Unit => Module.finrank ℂ (ξ.E ()))
    fun _ _ (h : ComplexVectorBundle.Isomorphic _ _) => (h.choose ()).finrank_eq

/-- Over a point a class of `Vect(∗)` is determined by its rank. -/
theorem vect_unit_eq_of_rank (a b : Vect Unit) (h : vectUnitRank a = vectUnitRank b) :
    a = b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact vect_unit_mk_eq _ _ h

/-- Over a discrete space, subspaces `V x ⊆ ℂ` form a complex vector bundle. -/
noncomputable def ofSubspaces {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (V : X → Submodule ℂ ℂ) : ComplexVectorBundle X :=
  letI : TopologicalSpace (TotalSpace ℂ fun x => V x) :=
    TopologicalSpace.induced (fun p => (p.proj, (p.snd : ℂ))) inferInstance
  have hc : IsInducing fun p : TotalSpace ℂ (fun x => V x) => (p.proj, (p.snd : ℂ)) :=
    IsInducing.induced _
  { E := fun x => V x
    continuous_proj := continuous_fst.comp hc.continuous
    locallyTrivial := fun x => by
      have P : ∀ y, ∃ C : Submodule ℂ ℂ, IsCompl (V y) C := fun y => Submodule.exists_isCompl _
      let π' : ∀ y, ℂ →ₗ[ℂ] V y := fun y =>
        Submodule.projectionOnto (V y) _ (P y).choose_spec
      have hπ : ∀ y (v : V y), π' y v = v := fun y v => by
        simp only [π', Submodule.projectionOnto_apply_left]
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
      · refine hc.continuousOn_iff.2 (ContinuousOn.congr (f := fun q : X × V x => (q.1, (q.2 : ℂ)))
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn ?_)
        rintro ⟨y, w⟩ ⟨hy, -⟩
        obtain rfl : y = x := hy
        show (y, ((π' y (w : ℂ) : V y) : ℂ)) = (y, (w : ℂ))
        rw [hπ] }

/-- The bundle over two points with fibre `0` over `0` and `ℂ` over `1`. -/
noncomputable def rankZeroOne : ComplexVectorBundle (Fin 2) :=
  ofSubspaces fun i => if i = 0 then ⊥ else ⊤

/-- `rankZeroOne` has rank `0` over `0`. -/
theorem finrank_rankZeroOne_zero : Module.finrank ℂ (rankZeroOne.E 0) = 0 := by
  show Module.finrank ℂ ↥(if (0 : Fin 2) = 0 then (⊥ : Submodule ℂ ℂ) else ⊤) = 0
  simp only [Fin.isValue, ↓dreduceIte, finrank_bot]

/-- `rankZeroOne` has rank `1` over `1`. -/
theorem finrank_rankZeroOne_one : Module.finrank ℂ (rankZeroOne.E 1) = 1 := by
  show Module.finrank ℂ ↥(if (1 : Fin 2) = 0 then (⊥ : Submodule ℂ ℂ) else ⊤) = 1
  simp only [Fin.isValue, one_ne_zero, ↓dreduceIte, finrank_top, Module.finrank_self]

/-- `d(n) = n` for the virtual bundle `n = [εⁿ]`, at every basepoint of every space.
Catalogue: ht-def-the-dimension-homomorphism-d-k-x-z. -/
theorem ComplexKTheory.dimension_trivial {X : Type*} [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    ComplexKTheory.dimension x₀ (Algebra.GrothendieckAddGroup.of (Vect.mk (trivial n))) = n := by
  rw [ComplexKTheory.dimension_of, Vect.dimension_mk, finrank_trivial]

/-- Degenerate case: over a point `d : K(∗) → ℤ` is bijective, i.e. an isomorphism `K(∗) ≅ ℤ`.
Catalogue: ht-def-the-dimension-homomorphism-d-k-x-z. -/
theorem ComplexKTheory.dimension_bijective_unit :
    Function.Bijective (ComplexKTheory.dimension () : ComplexKTheory Unit →+ ℤ) := by
  let e : ComplexKTheory Unit := Algebra.GrothendieckAddGroup.of (Vect.mk (trivial 1))
  have he : ComplexKTheory.dimension () e = 1 := by
    simp only [e, ComplexKTheory.dimension_of, Vect.dimension_mk, finrank_trivial, Nat.cast_one]
  have key : (zmultiplesHom _ e).comp (ComplexKTheory.dimension ()) = AddMonoidHom.id _ := by
    refine Algebra.GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext fun a => ?_)
    simp only [Algebra.GrothendieckAddGroup.lift_symm_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply, ComplexKTheory.dimension_of, zmultiplesHom_apply, natCast_zsmul, e,
      ← map_nsmul]
    refine congrArg _ (vect_unit_eq_of_rank _ _ ?_)
    have h := Vect.dimension_mk () (trivial 1 : ComplexVectorBundle Unit)
    rw [finrank_trivial] at h
    have hr : ∀ b : Vect Unit, vectUnitRank b = Vect.dimension () b := fun b =>
      Quotient.inductionOn b fun ξ => (Vect.dimension_mk () ξ).symm
    rw [hr, hr, map_nsmul, h, smul_eq_mul, mul_one]
  refine ⟨fun x y hxy => ?_, fun n => ⟨n • e, by rw [map_zsmul, he, smul_eq_mul, mul_one]⟩⟩
  have hx := DFunLike.congr_fun key x
  have hy := DFunLike.congr_fun key y
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at hx hy
  calc x = zmultiplesHom _ e (ComplexKTheory.dimension () x) := hx.symm
    _ = zmultiplesHom _ e (ComplexKTheory.dimension () y) := by rw [hxy]
    _ = y := hy

/-- The basepoint matters: over two points, the bundle with fibre `0` over `0` and `ℂ` over `1`
has `d = 0` at the basepoint `0` and `d = 1` at the basepoint `1`.
Catalogue: ht-def-the-dimension-homomorphism-d-k-x-z. -/
theorem ComplexKTheory.dimension_rankZeroOne :
    ComplexKTheory.dimension 0 (Algebra.GrothendieckAddGroup.of (Vect.mk rankZeroOne)) = 0 ∧
      ComplexKTheory.dimension 1 (Algebra.GrothendieckAddGroup.of (Vect.mk rankZeroOne)) = 1 := by
  simp only [ComplexKTheory.dimension_of, Vect.dimension_mk, finrank_rankZeroOne_zero,
    finrank_rankZeroOne_one, Nat.cast_zero, Nat.cast_one, and_self]

/-- `d` is multiplicative and unital on classes of bundles, for every tensor product structure:
`d([ξ] · [η]) = d[ξ] · d[η]` and `d(1) = 1` in the ring `K(X)` of `T`.
Catalogue: ht-def-the-dimension-homomorphism-d-k-x-z. -/
theorem ComplexKTheory.dimension_mul_of {X : Type*} [TopologicalSpace X]
    (T : TensorProductData X) (x₀ : X) (ξ η : ComplexVectorBundle X) :
    letI := T.commRing
    ComplexKTheory.dimension x₀ (Algebra.GrothendieckAddGroup.of (Vect.mk ξ) *
        Algebra.GrothendieckAddGroup.of (Vect.mk η)) =
      ComplexKTheory.dimension x₀ (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)) *
        ComplexKTheory.dimension x₀ (Algebra.GrothendieckAddGroup.of (Vect.mk η)) ∧
    ComplexKTheory.dimension x₀ 1 = 1 := by
  let _ : CommSemiring (Vect X) := T.vectCommSemiring
  have hmul := (map_mul (Algebra.GrothendieckAddGroup.ofRingHom (M := Vect X))
    (Vect.mk ξ) (Vect.mk η)).symm
  refine ⟨(congrArg (ComplexKTheory.dimension x₀) hmul).trans ?_, ?_⟩
  · show ComplexKTheory.dimension x₀ (Algebra.GrothendieckAddGroup.of (Vect.mk (T.tensor ξ η))) = _
    simp only [ComplexKTheory.dimension_of, Vect.dimension_mk, finrank_tensor, Nat.cast_mul]
  · show ComplexKTheory.dimension x₀ (Algebra.GrothendieckAddGroup.of (Vect.mk (trivial 1))) = 1
    simp only [ComplexKTheory.dimension_of, Vect.dimension_mk, finrank_trivial, Nat.cast_one]

end Bundle.RankSanity
