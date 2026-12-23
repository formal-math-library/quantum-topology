import Canon.AlgebraicTopology.KTheory.ExternalProduct

open Bundle Bundle.ComplexVectorBundle Bundle.ComplexKTheory OnePoint TensorProduct Topology
open scoped Bundle.ComplexKTheory

namespace Bundle.ExternalProductSanity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The total space of `εⁿ` is `B × ℂⁿ`. -/
theorem isInducing_trivial {B : Type*} [TopologicalSpace B] (n : ℕ) :
    IsInducing fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle B).E =>
      (p.proj, (p.snd : Fin n → ℂ)) :=
  (Trivial.isInducing_toProd B (Fin n → ℂ)).comp (IsInducing.induced
    fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle B).E =>
      (⟨p.1, p.2⟩ : TotalSpace (Fin n → ℂ) (Trivial B (Fin n → ℂ))))

/-- Every fibre is finite-dimensional. -/
theorem finite_fibre (ξ : ComplexVectorBundle X) (x : X) : Module.Finite ℂ (ξ.E x) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, -, -⟩ := ξ.locallyTrivial x
  exact Module.Finite.equiv (LinearEquiv.ofLinearMap (φ x) (ψ x) (LinearMap.ext (h₂ x hx))
    (LinearMap.ext (h₁ x hx))).symm

/-- The tensor product multiplies ranks. -/
theorem finrank_tensor (T : TensorProductData X) (ξ η : ComplexVectorBundle X) (x : X) :
    Module.finrank ℂ ((T.tensor ξ η).E x) =
      Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x) := by
  have := finite_fibre ξ x
  have := finite_fibre η x
  rw [(T.fiberEquiv ξ η x).finrank_eq, Module.finrank_tensorProduct]

/-- Over a one-point space every bundle is isomorphic to `εⁿ`, `n` its rank. -/
theorem iso_trivial_of_unique {B : Type*} [TopologicalSpace B] [Unique B]
    (ξ : ComplexVectorBundle B) : ξ.Isomorphic (trivial (Module.finrank ℂ (ξ.E default))) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hU, h₁, h₂, c, c'⟩ := ξ.locallyTrivial default
  obtain rfl : U = Set.univ := Set.eq_univ_of_forall fun y => by rw [Unique.eq_default y]; exact hU
  rw [Set.preimage_univ, continuousOn_univ] at c
  rw [Set.univ_prod_univ, continuousOn_univ] at c'
  let L : ∀ y, ξ.E y ≃ₗ[ℂ] F := fun y => LinearEquiv.ofLinearMap (φ y) (ψ y)
    (LinearMap.ext (h₂ y (Set.mem_univ y))) (LinearMap.ext (h₁ y (Set.mem_univ y)))
  let A : F ≃L[ℂ] (Fin (Module.finrank ℂ (ξ.E default)) → ℂ) := ContinuousLinearEquiv.ofFinrankEq
    (by rw [Module.finrank_fin_fun]; exact (L default).finrank_eq.symm)
  have t := isInducing_trivial (B := B) (Module.finrank ℂ (ξ.E default))
  refine ⟨fun y => (L y).trans A.toLinearEquiv, ?_, ?_⟩
  · exact t.continuous_iff.2 (((continuous_fst.comp c).prodMk
      (A.continuous.comp (continuous_snd.comp c))).congr fun _ => rfl)
  · exact (c'.comp ((continuous_fst.comp t.continuous).prodMk
      (A.symm.continuous.comp (continuous_snd.comp t.continuous)))).congr fun _ => rfl

/-- Over a one-point space bundles of equal rank have equal classes. -/
theorem vect_mk_eq_of_finrank {B : Type*} [TopologicalSpace B] [Unique B]
    (ξ η : ComplexVectorBundle B)
    (h : Module.finrank ℂ (ξ.E default) = Module.finrank ℂ (η.E default)) :
    Vect.mk ξ = Vect.mk η := by
  have h₁ := iso_trivial_of_unique ξ
  rw [h] at h₁
  exact Quotient.sound ((isoSetoid B).iseqv.trans h₁
    ((isoSetoid B).iseqv.symm (iso_trivial_of_unique η)))

/-- `f^*[ξ] = [f^*ξ]` in `K`. -/
theorem kPullback_of (f : C(X, Y)) (a : Vect Y) :
    ComplexKTheory.pullback f (.of a) = .of (Vect.pullback f a) :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) a

/-- `f^*εⁿ ≅ εⁿ`. -/
theorem vect_pullback_trivial (f : C(X, Y)) (n : ℕ) :
    Vect.pullback f (Vect.mk (trivial n)) = Vect.mk (trivial n) :=
  have ι := (IsInducing.induced _ : IsInducing
    fun p : TotalSpace ℂ (ComplexVectorBundle.pullback f (trivial n)).E =>
    (p.proj, (⟨f p.proj, p.snd⟩ : TotalSpace ℂ (trivial n : ComplexVectorBundle Y).E)))
  have tX := isInducing_trivial (B := X) n
  have tY := isInducing_trivial (B := Y) n
  have gY : Continuous fun q : X × (Fin n → ℂ) =>
      (⟨f q.1, q.2⟩ : TotalSpace ℂ (trivial n : ComplexVectorBundle Y).E) :=
    tY.continuous_iff.2 ((f.continuous.comp continuous_fst).prodMk continuous_snd)
  Quotient.sound ⟨fun _ => LinearEquiv.refl ℂ (Fin n → ℂ),
    tX.continuous_iff.2 ((continuous_fst.comp ι.continuous).prodMk
      (continuous_snd.comp (tY.continuous.comp (continuous_snd.comp ι.continuous)))),
    ι.continuous_iff.2 ((continuous_fst.prodMk gY).comp tX.continuous)⟩

/-- `1^* = 1` on `Vect(X)`. -/
theorem vect_pullback_id (a : Vect X) : Vect.pullback (ContinuousMap.id X) a = a :=
  Quotient.inductionOn a fun ξ =>
    have ι := (IsInducing.induced _ : IsInducing
      fun p : TotalSpace ℂ (ComplexVectorBundle.pullback (ContinuousMap.id X) ξ).E =>
        (p.proj, (⟨p.proj, p.snd⟩ : TotalSpace ℂ ξ.E)))
    Quotient.sound ⟨fun x => LinearEquiv.refl ℂ (ξ.E x), continuous_snd.comp ι.continuous,
      ι.continuous_iff.2 (ξ.continuous_proj.prodMk continuous_id)⟩

/-- `1^* = 1` on `K(X)`. -/
theorem kPullback_id :
    ComplexKTheory.pullback (ContinuousMap.id X) = AddMonoidHom.id (ComplexKTheory X) := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  ext a
  simp only [ComplexKTheory.pullback, Equiv.symm_apply_apply,
    Algebra.GrothendieckAddGroup.lift_symm_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.id_apply, vect_pullback_id]

/-- The rank of `εⁿ` is `n`. -/
theorem finrank_trivial {B : Type*} [TopologicalSpace B] (n : ℕ) (x : B) :
    Module.finrank ℂ ((trivial n : ComplexVectorBundle B).E x) = n :=
  Module.finrank_fin_fun ℂ

/-- The rank at `x`, `Vect(X) → ℤ`, additive. -/
noncomputable def vectRankAt (x : X) : Vect X →+ ℤ where
  toFun := Quotient.lift (fun ξ : ComplexVectorBundle X => (Module.finrank ℂ (ξ.E x) : ℤ))
    fun _ _ ⟨h, _, _⟩ => by simp only [(h x).finrank_eq]
  map_zero' := by
    show (Module.finrank ℂ ((trivial 0 : ComplexVectorBundle X).E x) : ℤ) = 0
    rw [finrank_trivial, Nat.cast_zero]
  map_add' a b := Quotient.inductionOn₂ a b fun ξ η => by
    have := finite_fibre ξ x
    have := finite_fibre η x
    show (Module.finrank ℂ ((ξ.whitneySum η).E x) : ℤ) =
      Module.finrank ℂ (ξ.E x) + Module.finrank ℂ (η.E x)
    rw [show Module.finrank ℂ ((ξ.whitneySum η).E x) =
      Module.finrank ℂ (ξ.E x) + Module.finrank ℂ (η.E x) from Module.finrank_prod, Nat.cast_add]

/-- The rank at `x`, `K(X) → ℤ`. -/
noncomputable def rankAt (x : X) : ComplexKTheory X →+ ℤ :=
  Algebra.GrothendieckAddGroup.lift (vectRankAt x)

/-- The rank of a class of bundles. -/
theorem rankAt_of (x : X) (a : Vect X) :
    rankAt x (Algebra.GrothendieckAddGroup.of a) = vectRankAt x a :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) a

/-- Additive maps out of `K(X)` agreeing on classes of bundles agree. -/
theorem kHom_ext {G : Type*} [AddCommGroup G] {f g : ComplexKTheory X →+ G}
    (h : ∀ ξ : ComplexVectorBundle X,
      f (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)) =
        g (Algebra.GrothendieckAddGroup.of (Vect.mk ξ))) : f = g :=
  Algebra.GrothendieckAddGroup.lift.symm.injective
    (AddMonoidHom.ext fun a => Quotient.inductionOn a h)

/-- The rank is natural, `rank_y (f^*m) = rank_{f y} m`. -/
theorem rankAt_pullback (f : C(Y, X)) (y : Y) (m : ComplexKTheory X) :
    rankAt y (ComplexKTheory.pullback f m) = rankAt (f y) m :=
  DFunLike.congr_fun (kHom_ext (f := (rankAt y).comp (ComplexKTheory.pullback f))
    (g := rankAt (f y)) fun ξ => by
      simp only [AddMonoidHom.comp_apply, kPullback_of, rankAt_of]
      rfl) m

/-- The rank is multiplicative for the ring structure of any tensor structure. -/
theorem rankAt_mul (T : TensorProductData X) (x : X) (u v : ComplexKTheory X) :
    rankAt x (letI := T.commRing; u * v) = rankAt x u * rankAt x v := by
  let _ := T.commRing
  let _ := T.vectCommSemiring
  have base : ∀ ξ η : ComplexVectorBundle X,
      rankAt x (Algebra.GrothendieckAddGroup.of (Vect.mk ξ) *
        Algebra.GrothendieckAddGroup.of (Vect.mk η)) =
      rankAt x (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)) *
        rankAt x (Algebra.GrothendieckAddGroup.of (Vect.mk η)) := fun ξ η => by
    rw [show Algebra.GrothendieckAddGroup.of (Vect.mk ξ) *
        Algebra.GrothendieckAddGroup.of (Vect.mk η) =
        Algebra.GrothendieckAddGroup.of (Vect.mk ξ * Vect.mk η) from
      (map_mul (Algebra.GrothendieckAddGroup.ofRingHom (M := Vect X)) _ _).symm,
      rankAt_of, rankAt_of, rankAt_of]
    show (Module.finrank ℂ ((T.tensor ξ η).E x) : ℤ) =
      Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x)
    rw [finrank_tensor, Nat.cast_mul]
  have h := kHom_ext (f := (rankAt x).comp (AddMonoidHom.mulRight v))
    (g := (AddMonoidHom.mulRight (rankAt x v)).comp (rankAt x)) fun ξ => by
      simpa using DFunLike.congr_fun (kHom_ext
        (f := (rankAt x).comp (AddMonoidHom.mulLeft (Algebra.GrothendieckAddGroup.of (Vect.mk ξ))))
        (g := (AddMonoidHom.mulLeft (rankAt x (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)))).comp
          (rankAt x)) fun η => by simpa using base ξ η) v
  simpa using DFunLike.congr_fun h u

/-- The rank of `a ∗ b` at `(x, y)` is `rank_x a · rank_y b`. -/
theorem rankAt_externalProduct (T : TensorProductData (X × Y)) (a : ComplexKTheory X)
    (b : ComplexKTheory Y) (p : X × Y) :
    rankAt p (externalProduct T (a ⊗ₜ[ℤ] b)) = rankAt p.1 a * rankAt p.2 b := by
  change rankAt p (letI := T.commRing
    ComplexKTheory.pullback (ContinuousMap.fst : C(X × Y, X)) a *
      ComplexKTheory.pullback (ContinuousMap.snd : C(X × Y, Y)) b) = _
  rw [rankAt_mul, rankAt_pullback, rankAt_pullback]
  rfl

/-- A reduced class has rank `0` at the basepoint. -/
theorem rankAt_reduced (x₀ : X) (a : reduced x₀) : rankAt x₀ (a : ComplexKTheory X) = 0 := by
  have ha : ComplexKTheory.pullback (ContinuousMap.const Unit x₀) a = 0 := a.2
  have hr := rankAt_pullback (ContinuousMap.const Unit x₀) () (a : ComplexKTheory X)
  rw [ha, map_zero] at hr
  exact hr.symm

/-- Over a point a class in `K` of rank `0` is zero. -/
theorem eq_zero_of_rankAt_unit (m : ComplexKTheory Unit) (h : rankAt () m = 0) : m = 0 := by
  revert h
  refine AddLocalization.ind (fun y => ?_) m
  obtain ⟨a, s, hs⟩ := y
  intro h0
  have ho : ∀ v : Vect Unit, Algebra.GrothendieckAddGroup.of v =
      (AddLocalization.mk v 0 : ComplexKTheory Unit) :=
    fun v => (AddLocalization.mk_zero_eq_addMonoidOf_mk v).symm
  have e : (AddLocalization.mk a ⟨s, hs⟩ : ComplexKTheory Unit) =
      Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of s := by
    rw [eq_sub_iff_add_eq, ho, ho, AddLocalization.mk_add, AddLocalization.mk_eq_mk_iff,
      AddLocalization.r_iff_exists]
    exact ⟨0, by simp [add_comm]⟩
  rw [e] at h0 ⊢
  obtain ⟨ξ, rfl⟩ : ∃ ξ, a = Vect.mk ξ := (Quotient.exists_rep a).imp fun _ h => h.symm
  obtain ⟨η, rfl⟩ : ∃ η, s = Vect.mk η := (Quotient.exists_rep s).imp fun _ h => h.symm
  rw [map_sub, rankAt_of, rankAt_of, sub_eq_zero] at h0
  rw [vect_mk_eq_of_finrank ξ η (Nat.cast_inj.1 h0), sub_self]

/-- Over a discrete base, subspaces `V x` of a fixed finite-dimensional `W` form a complex
vector bundle, its total space topologised as a subspace of `X × W`. -/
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

/-- The line over `true`, zero over `false`, on `S⁰ = Bool`. -/
noncomputable def lineAtTrue : ComplexVectorBundle Bool :=
  ofSubspaces ℂ fun b => if b then ⊤ else ⊥

/-- The rank of `lineAtTrue` at `b` is `1` at `true` and `0` at `false`. -/
theorem rankAt_lineAtTrue (b : Bool) :
    rankAt b (.of (Vect.mk lineAtTrue) : ComplexKTheory Bool) = if b then 1 else 0 := by
  rw [rankAt_of]
  show ((Module.finrank ℂ ↥(if b = true then (⊤ : Submodule ℂ ℂ) else ⊥) : ℕ) : ℤ) = _
  cases b <;> simp

/-- The generator `g = [line at true]` of `K̃(S⁰) ≅ ℤ` (basepoint `false`). -/
noncomputable def generator : reduced false :=
  ⟨.of (Vect.mk lineAtTrue), by
    refine eq_zero_of_rankAt_unit _ ?_
    rw [rankAt_pullback, rankAt_lineAtTrue]
    rfl⟩

/-- Characterisation: `µ(a ⊗ 1) = p₁^*a`, the external product with the unit `1 = [ε¹]` of `K(Y)`
is the pullback along the first projection.
Catalogue: ht-con-external-product-in-k-theory. -/
theorem externalProduct_tmul_one (T : TensorProductData (X × Y)) (a : ComplexKTheory X) :
    externalProduct T (a ⊗ₜ[ℤ] (.of (Vect.mk (trivial 1)) : ComplexKTheory Y)) =
      ComplexKTheory.pullback ContinuousMap.fst a := by
  let _ : CommRing (ComplexKTheory (X × Y)) := T.commRing
  change (letI := T.commRing
    ComplexKTheory.pullback (ContinuousMap.fst : C(X × Y, X)) a *
      ComplexKTheory.pullback (ContinuousMap.snd : C(X × Y, Y)) (.of (Vect.mk (trivial 1)))) = _
  simp only [kPullback_of, vect_pullback_trivial]
  exact mul_one (ComplexKTheory.pullback (ContinuousMap.fst : C(X × Y, X)) a)

/-- Characterisation: `µ(1 ⊗ b) = p₂^*b`, the external product with the unit `1 = [ε¹]` of `K(X)`
is the pullback along the second projection.
Catalogue: ht-con-external-product-in-k-theory. -/
theorem externalProduct_one_tmul (T : TensorProductData (X × Y)) (b : ComplexKTheory Y) :
    externalProduct T ((.of (Vect.mk (trivial 1)) : ComplexKTheory X) ⊗ₜ[ℤ] b) =
      ComplexKTheory.pullback ContinuousMap.snd b := by
  let _ : CommRing (ComplexKTheory (X × Y)) := T.commRing
  change (letI := T.commRing
    ComplexKTheory.pullback (ContinuousMap.fst : C(X × Y, X)) (.of (Vect.mk (trivial 1))) *
      ComplexKTheory.pullback (ContinuousMap.snd : C(X × Y, Y)) b) = _
  simp only [kPullback_of, vect_pullback_trivial]
  exact one_mul (ComplexKTheory.pullback (ContinuousMap.snd : C(X × Y, Y)) b)

/-- Over a point `K(pt) ⊗ K(pt) → K(pt × pt)` is the product of `ℤ`:
`[εᵐ] ∗ [εⁿ] = [εᵐⁿ]`, for every tensor structure.
Catalogue: ht-not-notation-a-b-for-the-k-theory-external-product-a-b. -/
theorem trivial_extMul_trivial (T : TensorProductData (Unit × Unit)) (m n : ℕ) :
    (.of (Vect.mk (trivial m)) : ComplexKTheory Unit) ∗[T]
      (.of (Vect.mk (trivial n)) : ComplexKTheory Unit) = .of (Vect.mk (trivial (m * n))) := by
  let _ : CommRing (ComplexKTheory (Unit × Unit)) := T.commRing
  let _ : CommSemiring (Vect (Unit × Unit)) := T.vectCommSemiring
  change (letI := T.commRing
    ComplexKTheory.pullback (ContinuousMap.fst : C(Unit × Unit, Unit))
        (.of (Vect.mk (trivial m))) *
      ComplexKTheory.pullback (ContinuousMap.snd : C(Unit × Unit, Unit))
        (.of (Vect.mk (trivial n)))) = _
  simp only [kPullback_of, vect_pullback_trivial]
  have _ : Unique (Unit × Unit) := { default := ((), ()), uniq := fun _ => rfl }
  have hv : Vect.mk (trivial m) * Vect.mk (trivial n) =
      (Vect.mk (trivial (m * n)) : Vect (Unit × Unit)) :=
    vect_mk_eq_of_finrank (T.tensor (trivial m) (trivial n)) (trivial (m * n)) (by
      rw [finrank_tensor, finrank_trivial, finrank_trivial, finrank_trivial])
  rw [← hv]
  exact (map_mul (Algebra.GrothendieckAddGroup.ofRingHom (M := Vect (Unit × Unit))) _ _).symm

/-- The unit: `1 ∗ 1 = 1`, `1 = [ε¹]`.
Catalogue: ht-not-notation-a-b-for-the-k-theory-external-product-a-b. -/
theorem one_extMul_one (T : TensorProductData (X × Y)) :
    (.of (Vect.mk (trivial 1)) : ComplexKTheory X) ∗[T]
      (.of (Vect.mk (trivial 1)) : ComplexKTheory Y) = .of (Vect.mk (trivial 1)) := by
  let _ : CommRing (ComplexKTheory (X × Y)) := T.commRing
  change (letI := T.commRing
    ComplexKTheory.pullback (ContinuousMap.fst : C(X × Y, X)) (.of (Vect.mk (trivial 1))) *
      ComplexKTheory.pullback (ContinuousMap.snd : C(X × Y, Y)) (.of (Vect.mk (trivial 1)))) = _
  simp only [kPullback_of, vect_pullback_trivial]
  exact mul_one (Algebra.GrothendieckAddGroup.of (Vect.mk (trivial 1)) : ComplexKTheory (X × Y))

/-- Degenerate case: `K̃(pt) = Ker(K(pt) → K(pt)) = 0`.
Catalogue: ht-con-reduced-external-product-in-k-theory. -/
theorem reduced_unit : ComplexKTheory.reduced () = ⊥ := by
  have h : ContinuousMap.const Unit () = ContinuousMap.id Unit := ContinuousMap.ext fun _ => rfl
  rw [ComplexKTheory.reduced, h, kPullback_id]
  ext a
  simp

/-- This restates the field `pullback_quotient` by linearity: any two
reduced external products have the same `q^*β(t)`. -/
theorem ReducedExternalProduct.pullback_unique {T : TensorProductData (X × Y)} {x₀ : X} {y₀ : Y}
    (μ μ' : ReducedExternalProduct T x₀ y₀) (t : reduced x₀ ⊗[ℤ] reduced y₀) :
    ComplexKTheory.pullback (⟨fun p => SmashProduct.mk x₀ y₀ p.1 p.2, continuous_quot_mk⟩ :
      C(X × Y, SmashProduct x₀ y₀)) (μ.toLinearMap t : ComplexKTheory (SmashProduct x₀ y₀)) =
    ComplexKTheory.pullback (⟨fun p => SmashProduct.mk x₀ y₀ p.1 p.2, continuous_quot_mk⟩ :
      C(X × Y, SmashProduct x₀ y₀)) (μ'.toLinearMap t : ComplexKTheory (SmashProduct x₀ y₀)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | tmul a b => rw [μ.pullback_quotient, μ'.pullback_quotient]
  | add s t hs ht => simp only [map_add, AddMemClass.coe_add, hs, ht]

/-- Degenerate case: for `X` a point, `K̃(pt) = 0` and the zero map is a reduced external product.
Catalogue: ht-con-reduced-external-product-in-k-theory. -/
theorem nonempty_reducedExternalProduct_unit (T : TensorProductData (Unit × Y)) (y₀ : Y) :
    Nonempty (ReducedExternalProduct T () y₀) := by
  have h0 : ∀ x ∈ ComplexKTheory.reduced (), x = 0 := fun x hx => by
    rw [reduced_unit] at hx
    exact AddSubgroup.mem_bot.1 hx
  refine ⟨⟨0, fun a b => ?_⟩⟩
  simp only [h0 a a.2, zero_tmul, map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]

/-- Non-instance: the unit `[ε¹]` is not reduced (it has rank one at the basepoint).
Catalogue: ht-con-reduced-external-product-in-k-theory. -/
theorem one_not_mem_reduced (x₀ : X) :
    (.of (Vect.mk (trivial 1)) : ComplexKTheory X) ∉ ComplexKTheory.reduced x₀ := by
  intro h
  have hr := rankAt_reduced x₀ ⟨_, h⟩
  rw [rankAt_of] at hr
  change ((Module.finrank ℂ ((trivial 1 : ComplexVectorBundle X).E x₀) : ℕ) : ℤ) = 0 at hr
  rw [finrank_trivial, Nat.cast_one] at hr
  exact one_ne_zero hr

/-- Exclusion: on `S⁰ = Bool` (basepoint `false`), for every tensor structure `T`, every reduced
external product sends `g ⊗ g` to a non-zero class, `g` the generator of `K̃(S⁰)`: its pullback to
`S⁰ × S⁰` has rank `1` at `(true, true)`. So the zero map is not a reduced external product.
Catalogue: ht-con-reduced-external-product-in-k-theory. -/
theorem reducedExternalProduct_generator_ne_zero (T : TensorProductData (Bool × Bool))
    (μ : ReducedExternalProduct T false false) :
    μ.toLinearMap (generator ⊗ₜ generator) ≠ 0 := by
  intro h
  have hq := μ.pullback_quotient generator generator
  rw [h, ZeroMemClass.coe_zero, map_zero] at hq
  have hr := congrArg (rankAt ((true, true) : Bool × Bool)) hq
  rw [map_zero, rankAt_externalProduct] at hr
  change 0 = rankAt true (.of (Vect.mk lineAtTrue) : ComplexKTheory Bool) *
    rankAt true (.of (Vect.mk lineAtTrue) : ComplexKTheory Bool) at hr
  rw [rankAt_lineAtTrue] at hr
  exact zero_ne_one hr

/-- Characterisation: `H` is the tautological line: the point `λ(1, z)` of the line over `[1 : z]`
has chart-`0` coordinate `λ` and chart-`1` coordinate its second coordinate `λ z`.
Catalogue: ht-con-bott-map. -/
theorem canonicalLineCore_coordChange (z c : ℂ) :
    canonicalLineCore.coordChange 0 1 (z : OnePoint ℂ) c = (c • ![1, z]) 1 := by
  simp [canonicalLineCore, canonicalLineCoord, mul_comm]

/-- Non-instance: `H` is not glued by the identity (it is not the trivial line's core): the chart
change at `z = 2` is not the identity.
Catalogue: ht-con-bott-map. -/
theorem canonicalLineCore_coordChange_ne_id :
    canonicalLineCore.coordChange 0 1 ((2 : ℂ) : OnePoint ℂ) ≠ ContinuousLinearMap.id ℂ ℂ := by
  intro h
  have := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) h
  norm_num [canonicalLineCore, canonicalLineCoord] at this

/-- Characterisation (this is the field `pullback_quotient` at `H − 1`):
`q^*β(a) = (H − 1) * a` in `K(S² × X)`, `q : S² × X → S² ∧ X`.
Catalogue: ht-con-bott-map. -/
theorem bottMap_pullback {T : TensorProductData (OnePoint ℂ × X)} {x₀ : X}
    (μ : ReducedExternalProduct T ∞ x₀) (a : reduced x₀) :
    ComplexKTheory.pullback (⟨fun p => SmashProduct.mk (∞ : OnePoint ℂ) x₀ p.1 p.2,
      continuous_quot_mk⟩ : C(OnePoint ℂ × X, SmashProduct (∞ : OnePoint ℂ) x₀))
      (bottMap μ a : ComplexKTheory (SmashProduct (∞ : OnePoint ℂ) x₀)) =
      externalProduct T ((.of (Vect.mk canonicalLine) - .of (Vect.mk (trivial 1))) ⊗ₜ[ℤ]
        (a : ComplexKTheory X)) :=
  μ.pullback_quotient canonicalLineReduced a

/-- Degenerate case: for `X` a point, `K̃(pt) = 0`, so the Bott map is zero.
Catalogue: ht-con-bott-map. -/
theorem bottMap_unit {T : TensorProductData (OnePoint ℂ × Unit)}
    (μ : ReducedExternalProduct T ∞ ()) : bottMap μ = 0 := by
  have h0 : ∀ x ∈ ComplexKTheory.reduced (), x = 0 := fun x hx => by
    rw [reduced_unit] at hx
    exact AddSubgroup.mem_bot.1 hx
  refine LinearMap.ext fun a => ?_
  rw [show a = 0 from Subtype.ext (h0 a a.2), map_zero, LinearMap.zero_apply]

/-- `H` has rank `1` at every point. -/
theorem finrank_canonicalLine (x : OnePoint ℂ) : Module.finrank ℂ (canonicalLine.E x) = 1 :=
  Module.finrank_self ℂ

/-- Catalogue: ht-con-bott-map. -/
theorem rankAt_canonicalLineReduced (x : OnePoint ℂ) :
    rankAt x (canonicalLineReduced : ComplexKTheory (OnePoint ℂ)) = 0 := by
  change rankAt x (.of (Vect.mk canonicalLine) - .of (Vect.mk (trivial 1))) = 0
  rw [map_sub, rankAt_of, rankAt_of, sub_eq_zero]
  change ((Module.finrank ℂ (canonicalLine.E x) : ℕ) : ℤ) =
    ((Module.finrank ℂ ((trivial 1 : ComplexVectorBundle (OnePoint ℂ)).E x) : ℕ) : ℤ)
  rw [finrank_canonicalLine, finrank_trivial]

end Bundle.ExternalProductSanity

