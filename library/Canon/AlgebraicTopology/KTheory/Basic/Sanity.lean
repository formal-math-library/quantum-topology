import Canon.AlgebraicTopology.KTheory.Basic
import Canon.Topology.VectorBundle.Classical.Operations
import Canon.Topology.VectorBundle.Classical.Defs
import Canon.Models.TautologicalLineOnePoint

open Bundle Bundle.ComplexVectorBundle Topology

namespace Algebra.GrothendieckAddGroup

/-- A commutative monoid isomorphic to `ℕ` has Grothendieck group `ℤ`, compatibly with `of`. -/
theorem exists_addEquiv_int {M : Type*} [AddCommMonoid M] (e : M ≃+ ℕ) :
    ∃ φ : GrothendieckAddGroup M ≃+ ℤ, ∀ m, φ (of m) = (e m : ℤ) := by
  set g₀ : M →+ ℤ := (Nat.castAddMonoidHom ℤ).comp e.toAddMonoidHom
  set f := lift g₀
  have hf : ∀ m, f (of m) = (e m : ℤ) := fun m =>
    DFunLike.congr_fun (lift.symm_apply_apply g₀) m
  set g : ℤ →+ GrothendieckAddGroup M := zmultiplesHom _ (of (e.symm 1))
  refine ⟨AddMonoidHom.toAddEquiv f g ?_ ?_, hf⟩
  · apply lift.symm.injective
    ext m
    show g (f (of m)) = of m
    rw [hf m, zmultiplesHom_apply, natCast_zsmul, ← map_nsmul, ← map_nsmul, smul_eq_mul, mul_one,
      AddEquiv.symm_apply_apply]
  · refine AddMonoidHom.ext_int ?_
    show f (g 1) = 1
    rw [zmultiplesHom_apply, one_zsmul, hf, AddEquiv.apply_symm_apply, Nat.cast_one]

/-- Test for the Grothendieck group: `G(ℕ) ≅ ℤ`, with `of n ↦ n`. -/
theorem exists_addEquiv_int_nat :
    ∃ φ : GrothendieckAddGroup ℕ ≃+ ℤ, ∀ n : ℕ, φ (of n) = n :=
  exists_addEquiv_int (AddEquiv.refl ℕ)

/-- If `A` is already an abelian group, `of : A → G(A)` is an isomorphism, with inverse
`[x] - [y] ↦ x - y`. -/
theorem exists_addEquiv_self (A : Type*) [AddCommGroup A] :
    ∃ φ : GrothendieckAddGroup A ≃+ A, ∀ a, φ (of a) = a := by
  set f := lift (AddMonoidHom.id A)
  have hf : ∀ a, f (of a) = a := fun a =>
    DFunLike.congr_fun (lift.symm_apply_apply (AddMonoidHom.id A)) a
  refine ⟨AddMonoidHom.toAddEquiv f of ?_ ?_, hf⟩
  · apply lift.symm.injective
    ext a
    show of (f (of a)) = of a
    rw [hf]
  · exact AddMonoidHom.ext hf

/-- Degenerate case: in the non-cancellative monoid `ℕ∞` (`⊤ + 1 = ⊤ + 0`), `of` is not
injective. -/
theorem not_injective_of_enat : ¬ Function.Injective (of : ℕ∞ →+ GrothendieckAddGroup ℕ∞) := by
  intro h
  have h1 : of (⊤ + 1 : ℕ∞) = of (⊤ + 0 : ℕ∞) := by simp
  rw [map_add, map_add] at h1
  exact one_ne_zero (h (add_left_cancel h1))

/-- In the Grothendieck ring `G(ℕ)`, `of n` is the natural-number cast `n`. -/
theorem of_nat_eq_natCast (n : ℕ) :
    (of n : GrothendieckAddGroup ℕ) = (n : GrothendieckAddGroup ℕ) :=
  map_natCast (ofRingHom : ℕ →+* GrothendieckAddGroup ℕ) n

/-- Test for the Grothendieck RING: `G(ℕ) ≅ ℤ` as rings, with `of n ↦ n`. -/
theorem exists_ringEquiv_int_nat :
    ∃ φ : GrothendieckAddGroup ℕ ≃+* ℤ, ∀ n : ℕ, φ (of n) = n := by
  obtain ⟨ψ, hψ⟩ := exists_addEquiv_int_nat
  have h : ∀ z : ℤ, ψ (z : GrothendieckAddGroup ℕ) = z := fun z => by
    have : (ψ.toAddMonoidHom.comp (Int.castAddHom (GrothendieckAddGroup ℕ))) =
        AddMonoidHom.id ℤ := AddMonoidHom.ext_int (by
      show ψ ((1 : ℤ) : GrothendieckAddGroup ℕ) = 1
      rw [Int.cast_one]
      exact (hψ 1).trans Nat.cast_one)
    exact DFunLike.congr_fun this z
  have hb : Function.Bijective (Int.castRingHom (GrothendieckAddGroup ℕ)) :=
    ⟨fun a b hab => (h a).symm.trans ((congrArg ψ hab).trans (h b)),
      fun x => ⟨ψ x, ψ.injective (h (ψ x))⟩⟩
  refine ⟨(RingEquiv.ofBijective _ hb).symm, fun n => ?_⟩
  rw [RingEquiv.symm_apply_eq]
  show of n = ((n : ℤ) : GrothendieckAddGroup ℕ)
  rw [Int.cast_natCast, of_nat_eq_natCast]

/-- Test for the Grothendieck RING: for a commutative ring `A`, `ofRingHom : A →+* G(A)` is a
ring isomorphism `A ≃+* G(A)`. -/
theorem exists_ringEquiv_self (A : Type*) [CommRing A] :
    ∃ φ : A ≃+* GrothendieckAddGroup A, (φ : A →+* GrothendieckAddGroup A) = ofRingHom := by
  obtain ⟨ψ, hψ⟩ := exists_addEquiv_self A
  have hb : Function.Bijective (ofRingHom : A →+* GrothendieckAddGroup A) :=
    ⟨fun a b hab => (hψ a).symm.trans ((congrArg ψ hab).trans (hψ b)),
      fun x => ⟨ψ x, ψ.injective (hψ (ψ x))⟩⟩
  exact ⟨RingEquiv.ofBijective _ hb, rfl⟩

/-- The product of the Grothendieck ring `G(ℕ)` is that of `ℕ`: `of 2 * of 3 = of 6`. -/
theorem of_two_mul_of_three : (of 2 * of 3 : GrothendieckAddGroup ℕ) = of 6 :=
  (map_mul ofRingHom 2 3).symm

end Algebra.GrothendieckAddGroup

namespace Bundle

/-- The dimension of `εⁿ` is `n` at every point. -/
theorem finrank_trivial {X : Type*} [TopologicalSpace X] (n : ℕ) (x : X) :
    Module.finrank ℂ ((trivial n : ComplexVectorBundle X).E x) = n :=
  Module.finrank_fin_fun ℂ

/-- Every fibre is finite-dimensional (it is linearly isomorphic to a model fibre). -/
theorem finite_fibre {X : Type*} [TopologicalSpace X] (ξ : ComplexVectorBundle X) (x : X) :
    Module.Finite ℂ (ξ.E x) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, -, -⟩ := ξ.locallyTrivial x
  exact Module.Finite.equiv (LinearEquiv.ofLinear (φ x) (ψ x) (LinearMap.ext (h₂ x hx))
    (LinearMap.ext (h₁ x hx))).symm

/-- Dimension is additive under Whitney sum. -/
theorem finrank_whitneySum {X : Type*} [TopologicalSpace X] (ξ η : ComplexVectorBundle X)
    (x : X) : Module.finrank ℂ ((ξ.whitneySum η).E x) =
      Module.finrank ℂ (ξ.E x) + Module.finrank ℂ (η.E x) :=
  haveI := finite_fibre ξ x
  haveI := finite_fibre η x
  Module.finrank_prod

/-- The total space of `εⁿ` is `X × ℂⁿ`. -/
theorem isInducing_trivial {X : Type*} [TopologicalSpace X] (n : ℕ) :
    IsInducing fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle X).E =>
      (p.proj, (p.snd : Fin n → ℂ)) :=
  (Trivial.isInducing_toProd X (Fin n → ℂ)).comp (IsInducing.induced
    fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle X).E =>
      (⟨p.1, p.2⟩ : TotalSpace (Fin n → ℂ) (Trivial X (Fin n → ℂ))))

/-- Over a point every complex vector bundle is isomorphic to the trivial bundle `εⁿ`,
`n` the dimension of its fibre. -/
theorem iso_trivial_of_unit (ξ : ComplexVectorBundle Unit) :
    ξ.Isomorphic (trivial (Module.finrank ℂ (ξ.E ()))) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hU, h₁, h₂, c, c'⟩ := ξ.locallyTrivial ()
  have hU' : ∀ y, y ∈ U := fun _ => hU
  obtain rfl : U = Set.univ := Set.eq_univ_of_forall hU'
  rw [Set.preimage_univ, continuousOn_univ] at c
  rw [Set.univ_prod_univ, continuousOn_univ] at c'
  let L : ∀ y, ξ.E y ≃ₗ[ℂ] F := fun y => LinearEquiv.ofLinear (φ y) (ψ y)
    (LinearMap.ext (h₂ y trivial)) (LinearMap.ext (h₁ y trivial))
  let A : F ≃L[ℂ] (Fin (Module.finrank ℂ (ξ.E ())) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun]; exact (L ()).finrank_eq.symm)
  have t := isInducing_trivial (X := Unit) (Module.finrank ℂ (ξ.E ()))
  refine ⟨fun y => (L y).trans A.toLinearEquiv, ?_, ?_⟩
  · exact t.continuous_iff.2 (((continuous_fst.comp c).prodMk
      (A.continuous.comp (continuous_snd.comp c))).congr fun _ => rfl)
  · exact (c'.comp ((continuous_fst.comp t.continuous).prodMk
      (A.symm.continuous.comp (continuous_snd.comp t.continuous)))).congr fun _ => rfl

/-- `Vect(pt) = ℕ`: over a point, `[ξ] = [η]` exactly when the fibres of `ξ` and `η` have
the same dimension. -/
theorem vect_unit_mk_eq_iff (ξ η : ComplexVectorBundle Unit) :
    Vect.mk ξ = Vect.mk η ↔ Module.finrank ℂ (ξ.E ()) = Module.finrank ℂ (η.E ()) := by
  constructor
  · intro h
    obtain ⟨k, -, -⟩ := Quotient.exact h
    exact (k ()).finrank_eq
  · intro h
    have h₁ := iso_trivial_of_unit ξ
    rw [h] at h₁
    exact Quotient.sound ((isoSetoid Unit).iseqv.trans h₁
      ((isoSetoid Unit).iseqv.symm (iso_trivial_of_unit η)))

/-- Over a point, `[ε¹] + [ε¹] = [ε²]`: Whitney sum adds dimensions. -/
theorem vect_unit_trivial_one_add_one :
    Vect.mk (trivial 1 : ComplexVectorBundle Unit) + Vect.mk (trivial 1) = Vect.mk (trivial 2) :=
  (vect_unit_mk_eq_iff ((trivial 1).whitneySum (trivial 1)) (trivial 2)).2 (by
    rw [finrank_whitneySum, finrank_trivial, finrank_trivial])

/-- Over a point, `0 = [ε⁰] ≠ [ε¹]`. -/
theorem vect_unit_zero_ne_trivial_one : (0 : Vect Unit) ≠ Vect.mk (trivial 1) := fun h =>
  absurd ((vect_unit_mk_eq_iff (trivial 0) (trivial 1)).1 h) (by
    rw [finrank_trivial, finrank_trivial]; exact zero_ne_one)

/-- `Vect(∅)` has exactly one element: any two bundles over the empty space are isomorphic. -/
theorem subsingleton_vect_empty : Subsingleton (Vect Empty) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun ξ η =>
    haveI : IsEmpty (TotalSpace ℂ ξ.E) := ⟨fun p => p.proj.elim⟩
    haveI : IsEmpty (TotalSpace ℂ η.E) := ⟨fun p => p.proj.elim⟩
    Quotient.sound ⟨fun x => x.elim,
      ⟨fun s _ => by convert isOpen_empty; exact Set.eq_empty_of_isEmpty _⟩,
      ⟨fun s _ => by convert isOpen_empty; exact Set.eq_empty_of_isEmpty _⟩⟩⟩

/-- Over a discrete space, subspaces `V x ⊆ ℂ` form a complex vector bundle with fibres
`V x` (total space `⊆ X × ℂ`); the rank `dim V x` may vary. -/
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
      let π' : ∀ y, ℂ →ₗ[ℂ] V y := fun y => (V y).linearProjOfIsCompl _ (P y).choose_spec
      have hπ : ∀ y (v : V y), π' y v = v := fun y v =>
        Submodule.linearProjOfIsCompl_apply_left _ v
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

/-- The dimension of a bundle is the same at any two points of one component of the base. -/
theorem finrank_eq_of_mem_connectedComponent {X : Type*} [TopologicalSpace X]
    (ξ : ComplexVectorBundle X) {x y : X} (hy : y ∈ connectedComponent x) :
    Module.finrank ℂ (ξ.E y) = Module.finrank ℂ (ξ.E x) := by
  have hl : IsLocallyConstant fun z => Module.finrank ℂ (ξ.E z) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      obtain ⟨F, _, _, _, U, φ, ψ, hU, hz, h, h', -⟩ := ξ.locallyTrivial z
      have d : ∀ w ∈ U, Module.finrank ℂ (ξ.E w) = Module.finrank ℂ F := fun w hw =>
        LinearEquiv.finrank_eq { φ w with
          invFun := ψ w, left_inv := h w hw, right_inv := h' w hw }
      filter_upwards [hU.mem_nhds hz] with w hw using (d w hw).trans (d z hz).symm
  exact hl.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent

/-- Non-example. The images of multiplication by `t` on the complex line, for `t` in the real line,
are the fibres of no bundle: the image is zero for `t = 0` and the whole line for `t = 1`. -/
theorem not_exists_equiv_range_smul :
    ¬ ∃ ξ : ComplexVectorBundle ℝ, ∀ t, Nonempty
      (ξ.E t ≃ₗ[ℂ] LinearMap.range ((t : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ)) := by
  rintro ⟨ξ, h⟩
  have h₀ : LinearMap.range (((0 : ℝ) : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ) = ⊥ := by simp
  have h₁ : LinearMap.range (((1 : ℝ) : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ) = ⊤ := by simp
  have d := finrank_eq_of_mem_connectedComponent ξ
    (PreconnectedSpace.connectedComponent_eq_univ (0 : ℝ) ▸ Set.mem_univ 1)
  rw [(h 0).some.finrank_eq, (h 1).some.finrank_eq, h₀, h₁, finrank_top, finrank_bot] at d
  simp at d

/-- The zero section of a bundle is continuous. -/
theorem continuous_zeroSection_total {X : Type*} [TopologicalSpace X] (ξ : ComplexVectorBundle X) :
    Continuous (zeroSection ℂ ξ.E) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨F, _, _, _, U, φ, ψ, hU, hx, -, -, -, c⟩ := ξ.locallyTrivial x
  refine ContinuousOn.continuousAt (s := U) ?_ (hU.mem_nhds hx)
  exact (c.comp (continuous_id.prodMk (continuous_const (y := (0 : F)))).continuousOn
    fun y hy => ⟨hy, ⟨⟩⟩).congr fun y _ => by simp [zeroSection]

/-- The total space of a bundle over a Hausdorff space is Hausdorff. -/
theorem t2Space_totalSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    (ξ : ComplexVectorBundle X) : T2Space (TotalSpace ℂ ξ.E) := by
  refine ⟨fun p q hpq => ?_⟩
  by_cases hq : p.proj = q.proj
  · obtain ⟨x, v⟩ := p
    obtain ⟨y, w⟩ := q
    obtain rfl : x = y := hq
    obtain ⟨F, _, _, _, U, φ, ψ, hU, hx, h, -, c, -⟩ := ξ.locallyTrivial x
    obtain ⟨A, B, hA, hB, hv, hw, hAB⟩ := t2_separation (x := (x, φ x v)) (y := (x, φ x w))
      fun e => hpq (congrArg (TotalSpace.mk x)
        (((h x hx v).symm.trans (congrArg (fun q => ψ x q.2) e)).trans (h x hx w)))
    have hV := hU.preimage ξ.continuous_proj
    exact ⟨_, _, c.isOpen_inter_preimage hV hA, c.isOpen_inter_preimage hV hB, ⟨hx, hv⟩,
      ⟨hx, hw⟩, (hAB.preimage _).mono Set.inter_subset_right Set.inter_subset_right⟩
  · obtain ⟨A, B, hA, hB, hpA, hqB, hAB⟩ := t2_separation hq
    exact ⟨_, _, hA.preimage ξ.continuous_proj, hB.preimage ξ.continuous_proj, hpA, hqB,
      hAB.preimage _⟩

/-- The rank is only locally constant: over the two-point space `Fin 2` some complex vector
bundle has rank `0` at `0` and rank `1` at `1` (so `Vect(2 pts)` is not `ℕ`). -/
theorem exists_finrank_zero_finrank_one :
    ∃ ξ : ComplexVectorBundle (Fin 2),
      Module.finrank ℂ (ξ.E 0) = 0 ∧ Module.finrank ℂ (ξ.E 1) = 1 :=
  ⟨ofSubspaces fun i => if i = 0 then ⊥ else ⊤, by
    show Module.finrank ℂ ↥(if (0 : Fin 2) = 0 then (⊥ : Submodule ℂ ℂ) else ⊤) = 0
    simp, by
    show Module.finrank ℂ ↥(if (1 : Fin 2) = 0 then (⊥ : Submodule ℂ ℂ) else ⊤) = 1
    simp⟩

/-- The coordinates of `v ∈ ℂⁿ` as a sequence `ℕ → ℂ`, zero from `n` on. -/
def seqOfFin (n : ℕ) (v : Fin n → ℂ) : ℕ → ℂ := fun i => if h : i < n then v ⟨i, h⟩ else 0

/-- The linear map `ℂⁿ → ℂᵐ` keeping the first `min n m` coordinates, padding by `0`. -/
def finTrunc (n m : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
  LinearMap.pi fun i : Fin m => if h : (i : ℕ) < n then LinearMap.proj ⟨i, h⟩ else 0

/-- The coordinates of `finTrunc n m v`. -/
theorem finTrunc_apply (n m : ℕ) (v : Fin n → ℂ) (i : Fin m) :
    finTrunc n m v i = seqOfFin n v i := by
  unfold finTrunc seqOfFin
  rw [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- `finTrunc n n` is the identity. -/
theorem finTrunc_self (n : ℕ) (v : Fin n → ℂ) : finTrunc n n v = v := funext fun i => by
  rw [finTrunc_apply, seqOfFin, dif_pos i.isLt]

/-- Over the discrete, non-compact `ℕ`, the bundle with fibre `ℂⁿ` over `n` (total space
`⊆ ℕ × (ℕ → ℂ)`, coordinates padded by zeros); its rank is unbounded. -/
noncomputable def natRankBundle : ComplexVectorBundle ℕ :=
  letI : TopologicalSpace (TotalSpace ℂ fun n : ℕ => Fin n → ℂ) :=
    TopologicalSpace.induced (fun p => (p.proj, seqOfFin p.proj p.snd)) inferInstance
  have hc : IsInducing fun p : TotalSpace ℂ (fun n : ℕ => Fin n → ℂ) =>
      (p.proj, seqOfFin p.proj p.snd) := IsInducing.induced _
  { E := fun n => Fin n → ℂ
    continuous_proj := continuous_fst.comp hc.continuous
    locallyTrivial := fun x => by
      refine ⟨Fin x → ℂ, inferInstance, inferInstance, inferInstance, {x},
        fun y => finTrunc y x, fun y => finTrunc x y, isOpen_discrete _, rfl, ?_, ?_, ?_, ?_⟩
      · rintro y (rfl : y = x) v
        rw [finTrunc_self, finTrunc_self]
      · rintro y (rfl : y = x) w
        rw [finTrunc_self, finTrunc_self]
      · refine ((continuous_fst.comp hc.continuous).prodMk (continuous_pi fun i => ?_)).continuousOn
        exact ((continuous_apply (i : ℕ)).comp (continuous_snd.comp hc.continuous)).congr
          fun p => (finTrunc_apply _ _ _ _).symm
      · have g : Continuous fun q : ℕ × (Fin x → ℂ) => (q.1, seqOfFin x q.2) :=
          continuous_fst.prodMk (continuous_pi fun i => by
            by_cases h : i < x
            · simp only [seqOfFin, dif_pos h]
              exact (continuous_apply _).comp continuous_snd
            · simp only [seqOfFin, dif_neg h]
              exact continuous_const)
        refine hc.continuousOn_iff.2 (g.continuousOn.congr ?_)
        rintro ⟨y, w⟩ ⟨(rfl : y = x), -⟩
        show (y, seqOfFin y (finTrunc y y w)) = (y, seqOfFin y w)
        rw [finTrunc_self] }

/-- Inside May's regime (`X` compact), at a point: every complex vector bundle `ξ` has a complement,
`ξ ⊕ η ≅ εᵠ` for some bundle `η` and some `q`. -/
theorem exists_whitneySum_isomorphic_trivial_of_unit :
    ∀ ξ : ComplexVectorBundle Unit, ∃ (η : ComplexVectorBundle Unit) (q : ℕ),
      (ξ.whitneySum η).Isomorphic (trivial q) := fun ξ =>
  ⟨trivial 0, Module.finrank ℂ (ξ.E ()), Quotient.exact ((vect_unit_mk_eq_iff _ _).2 (by
    rw [finrank_whitneySum, finrank_trivial, finrank_trivial, add_zero]))⟩

/-- Outside May's regime (`X` compact): over the discrete, non-compact `ℕ` some complex vector
bundle `ξ` has no complement: `ξ ⊕ η ≅ εᵠ` for no bundle `η` and no `q` (the rank of `ξ` at `q + 1`
is `q + 1 > q`). So `Vect(X)` is defined for every `X`, and statements needing a complement assume
compactness. -/
theorem exists_not_whitneySum_isomorphic_trivial_nat :
    ∃ ξ : ComplexVectorBundle ℕ, ∀ (η : ComplexVectorBundle ℕ) (q : ℕ),
      ¬ (ξ.whitneySum η).Isomorphic (trivial q) :=
  ⟨natRankBundle, fun η q ⟨h, _, _⟩ => by
    have e := (h (q + 1)).finrank_eq
    rw [finrank_whitneySum, finrank_trivial] at e
    have r : Module.finrank ℂ (natRankBundle.E (q + 1)) = q + 1 := Module.finrank_fin_fun ℂ
    omega⟩

/-- `Isomorphic` agrees with the library's `Bundle.VectorBundleIso`
(ht-def-vector-bundle-isomorphism) on Mathlib vector bundles. -/
theorem ofVectorBundle_isomorphic_iff {X : Type*} [TopologicalSpace X] (F₁ : Type)
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁] (E₁ : X → Type)
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
    (F₂ : Type) [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
    (E₂ : X → Type) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
    [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
    [VectorBundle ℂ F₂ E₂] :
    (ofVectorBundle F₁ E₁).Isomorphic (ofVectorBundle F₂ E₂) ↔
      Nonempty (VectorBundleIso ℂ F₁ E₁ F₂ E₂) := by
  have i₁ : IsInducing fun p : TotalSpace ℂ (ofVectorBundle F₁ E₁).E =>
      (⟨p.1, p.2⟩ : TotalSpace F₁ E₁) :=
    IsInducing.induced fun p : TotalSpace ℂ (ofVectorBundle F₁ E₁).E =>
      (⟨p.1, p.2⟩ : TotalSpace F₁ E₁)
  have i₂ : IsInducing fun p : TotalSpace ℂ (ofVectorBundle F₂ E₂).E =>
      (⟨p.1, p.2⟩ : TotalSpace F₂ E₂) :=
    IsInducing.induced fun p : TotalSpace ℂ (ofVectorBundle F₂ E₂).E =>
      (⟨p.1, p.2⟩ : TotalSpace F₂ E₂)
  have j₁ : Continuous fun p : TotalSpace F₁ E₁ =>
      (⟨p.1, p.2⟩ : TotalSpace ℂ (ofVectorBundle F₁ E₁).E) :=
    i₁.continuous_iff.2 continuous_id
  have j₂ : Continuous fun p : TotalSpace F₂ E₂ =>
      (⟨p.1, p.2⟩ : TotalSpace ℂ (ofVectorBundle F₂ E₂).E) :=
    i₂.continuous_iff.2 continuous_id
  constructor
  · rintro ⟨h, c, c'⟩
    exact ⟨⟨h, (i₂.continuous.comp (c.comp j₁)).congr fun _ => rfl,
      (i₁.continuous.comp (c'.comp j₂)).congr fun _ => rfl⟩⟩
  · rintro ⟨H⟩
    exact ⟨H.fiberEquiv, i₂.continuous_iff.2 ((H.continuous_toFun.comp i₁.continuous).congr
      fun _ => rfl), i₁.continuous_iff.2 ((H.continuous_invFun.comp i₂.continuous).congr
      fun _ => rfl)⟩

/-- Agreement with the library's vector bundle (ht-def-vector-bundle): every complex vector bundle
`ξ`, with its total-space topology, satisfies `Bundle.IsLocallyTrivialVectorBundle ℂ ℂ ξ.E`. -/
theorem ComplexVectorBundle.isLocallyTrivialVectorBundle {X : Type*} [TopologicalSpace X]
    (ξ : ComplexVectorBundle X) : IsLocallyTrivialVectorBundle ℂ ℂ ξ.E := fun x => by
  obtain ⟨F, _, _, _, U, φ, ψ, hU, hx, h₁, h₂, c, c'⟩ := ξ.locallyTrivial x
  let A : F ≃L[ℂ] (Fin (Module.finrank ℂ F) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  have hs : IsOpen (TotalSpace.proj ⁻¹' U : Set (TotalSpace ℂ ξ.E)) :=
    hU.preimage ξ.continuous_proj
  let e : Trivialization (Fin (Module.finrank ℂ F) → ℂ) (π ℂ ξ.E) :=
    { toFun := fun p => (p.proj, A (φ p.proj p.snd))
      invFun := fun q => ⟨q.1, ψ q.1 (A.symm q.2)⟩
      source := TotalSpace.proj ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun _ hp => ⟨hp, Set.mem_univ _⟩
      map_target' := fun _ hq => hq.1
      left_inv' := fun p hp => by
        show (⟨p.proj, ψ p.proj (A.symm (A (φ p.proj p.snd)))⟩ : TotalSpace ℂ ξ.E) = p
        rw [ContinuousLinearEquiv.symm_apply_apply, h₁ _ hp]
      right_inv' := fun q hq => by
        show (q.1, A (φ q.1 (ψ q.1 (A.symm q.2)))) = q
        rw [h₂ _ hq.1, ContinuousLinearEquiv.apply_symm_apply]
      open_source := hs
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := (continuous_fst.comp_continuousOn c).prodMk
        (A.continuous.comp_continuousOn (continuous_snd.comp_continuousOn c))
      continuousOn_invFun := c'.comp (continuous_fst.prodMk
        (A.symm.continuous.comp continuous_snd)).continuousOn fun q hq => ⟨hq.1, Set.mem_univ _⟩
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  refine ⟨Module.finrank ℂ F, e, hx, fun y _ => ?_⟩
  exact ((A.toLinearMap.comp (φ y)).isLinear)

/-- A family over `X` satisfying the library's `IsLocallyTrivialVectorBundle ℂ ℂ E`, as a
`ComplexVectorBundle` with the same fibres, module structures and total-space topology. -/
noncomputable def ofIsLocallyTrivialVectorBundle {X : Type*} [TopologicalSpace X] (E : X → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    (h : IsLocallyTrivialVectorBundle ℂ ℂ E) : ComplexVectorBundle X where
  E := E
  continuous_proj := continuous_iff_continuousAt.2 fun p => by
    obtain ⟨n, e, he, -⟩ := h p.proj
    exact e.continuousAt_proj (e.mem_source.2 he)
  locallyTrivial x := by
    classical
    obtain ⟨n, e, he, hl⟩ := h x
    have hinj : ∀ y ∈ e.baseSet, Function.Injective fun v : E y => (e ⟨y, v⟩).2 :=
      fun y hy v v' hv => TotalSpace.mk_inj.1 (e.toOpenPartialHomeomorph.injOn
        (e.mem_source.2 hy) (e.mem_source.2 hy)
        (Prod.ext ((e.coe_fst' (x := ⟨y, v⟩) hy).trans
          (e.coe_fst' (x := ⟨y, v'⟩) hy).symm) hv))
    have hsurj : ∀ y ∈ e.baseSet, Function.Surjective fun v : E y => (e ⟨y, v⟩).2 :=
      fun y hy w => by
        have hq : (y, w) ∈ e.target := e.mem_target.2 hy
        have h₁ := e.proj_symm_apply hq
        have h₂ := e.apply_symm_apply hq
        revert h₁ h₂
        generalize e.toOpenPartialHomeomorph.symm (y, w) = p
        obtain ⟨y', v⟩ := p
        rintro (rfl : y' = y) h₂
        exact ⟨v, congrArg Prod.snd h₂⟩
    let L : ∀ y ∈ e.baseSet, E y ≃ₗ[ℂ] (Fin n → ℂ) := fun y hy =>
      LinearEquiv.ofBijective (IsLinearMap.mk' _ (hl y hy)) ⟨hinj y hy, hsurj y hy⟩
    have hL : ∀ y (hy : y ∈ e.baseSet) (v : E y), L y hy v = (e ⟨y, v⟩).2 := fun _ _ _ => rfl
    refine ⟨Fin n → ℂ, inferInstance, inferInstance, inferInstance, e.baseSet,
      fun y => if hy : y ∈ e.baseSet then (L y hy).toLinearMap else 0,
      fun y => if hy : y ∈ e.baseSet then (L y hy).symm.toLinearMap else 0, e.open_baseSet, he,
      fun y hy v => ?_, fun y hy w => ?_, ?_, ?_⟩
    · simp only [dif_pos hy, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    · simp only [dif_pos hy, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    · rw [← e.source_eq]
      refine e.toOpenPartialHomeomorph.continuousOn.congr fun p hp => ?_
      have hp' : p.proj ∈ e.baseSet := e.mem_source.1 hp
      simp only [dif_pos hp', LinearEquiv.coe_coe, hL]
      exact Prod.ext (e.coe_fst' hp').symm rfl
    · rw [← e.target_eq]
      refine e.toOpenPartialHomeomorph.continuousOn_symm.congr fun q hq => ?_
      have hq₁ : q.1 ∈ e.baseSet := e.mem_target.1 hq
      simp only [dif_pos hq₁, LinearEquiv.coe_coe]
      refine e.toOpenPartialHomeomorph.injOn (e.mem_source.2 hq₁) (e.map_target hq) ?_
      rw [e.toOpenPartialHomeomorph.right_inv hq]
      refine Prod.ext (e.coe_fst' hq₁) ?_
      show (e ⟨q.1, (L q.1 hq₁).symm q.2⟩).2 = q.2
      rw [← hL q.1 hq₁, LinearEquiv.apply_symm_apply]

/-- Agreement, converse: `ofIsLocallyTrivialVectorBundle E h` has the fibres `E`. -/
theorem ofIsLocallyTrivialVectorBundle_E {X : Type*} [TopologicalSpace X] (E : X → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    (h : IsLocallyTrivialVectorBundle ℂ ℂ E) : (ofIsLocallyTrivialVectorBundle E h).E = E := rfl

/-- Agreement, converse: `ofIsLocallyTrivialVectorBundle E h` has the given total-space topology. -/
theorem ofIsLocallyTrivialVectorBundle_totalSpace {X : Type*} [TopologicalSpace X]
    (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [t : TopologicalSpace (TotalSpace ℂ E)] (h : IsLocallyTrivialVectorBundle ℂ ℂ E) :
    (ofIsLocallyTrivialVectorBundle E h).totalSpace = t := rfl

/-- Agreement, converse: `ofIsLocallyTrivialVectorBundle E h` has the given module structures. -/
theorem ofIsLocallyTrivialVectorBundle_module {X : Type*} [TopologicalSpace X]
    (E : X → Type) [∀ x, AddCommGroup (E x)] [m : ∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace ℂ E)] (h : IsLocallyTrivialVectorBundle ℂ ℂ E) :
    (ofIsLocallyTrivialVectorBundle E h).module = m := rfl

/-- A bundle isomorphic, by fibrewise linear maps continuous in both directions, to Mathlib
families `E₁`, `E₂` is `Isomorphic` exactly when `E₁ ≈ E₂` in the library's sense. -/
theorem isomorphic_iff_nonempty_vectorBundleIso_of_equiv {X : Type*} [TopologicalSpace X]
    (ξ η : ComplexVectorBundle X) {F₁ F₂ : Type*} (E₁ E₂ : X → Type*)
    [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, AddCommMonoid (E₂ x)]
    [∀ x, Module ℂ (E₂ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] (u : ∀ x, ξ.E x ≃ₗ[ℂ] E₁ x)
    (w : ∀ x, η.E x ≃ₗ[ℂ] E₂ x)
    (hu : Continuous fun p : TotalSpace ℂ ξ.E => (⟨p.1, u p.1 p.2⟩ : TotalSpace F₁ E₁))
    (hu' : Continuous fun p : TotalSpace F₁ E₁ => (⟨p.1, (u p.1).symm p.2⟩ : TotalSpace ℂ ξ.E))
    (hw : Continuous fun p : TotalSpace ℂ η.E => (⟨p.1, w p.1 p.2⟩ : TotalSpace F₂ E₂))
    (hw' : Continuous fun p : TotalSpace F₂ E₂ => (⟨p.1, (w p.1).symm p.2⟩ : TotalSpace ℂ η.E)) :
    ξ.Isomorphic η ↔ Nonempty (VectorBundleIso ℂ F₁ E₁ F₂ E₂) := by
  constructor
  · rintro ⟨h, c, c'⟩
    exact ⟨⟨fun x => ((u x).symm.trans (h x)).trans (w x),
      (hw.comp (c.comp hu')).congr fun _ => rfl, (hu.comp (c'.comp hw')).congr fun _ => rfl⟩⟩
  · rintro ⟨H⟩
    exact ⟨fun x => ((u x).trans (H.fiberEquiv x)).trans (w x).symm,
      (hw'.comp (H.continuous_toFun.comp hu)).congr fun _ => rfl,
      (hu'.comp (H.continuous_invFun.comp hw)).congr fun _ => rfl⟩

/-- `E ⊕ εᵃ` in this module and `E ×ᵇ εᵃ` in the library (fibre `EuclideanSpace ℂ (Fin a)`)
are identified by a fibrewise linear map continuous in both directions. -/
theorem continuous_whitneySum_trivial_equiv {X : Type*} [TopologicalSpace X] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (E : X → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℂ F E] (a : ℕ) :
    (Continuous fun p : TotalSpace ℂ ((ofVectorBundle F E).whitneySum (trivial a)).E =>
      (⟨p.1, ((LinearEquiv.refl ℂ (E p.1)).prodCongr
        (EuclideanSpace.equiv (Fin a) ℂ).symm.toLinearEquiv) p.2⟩ :
        TotalSpace (F × EuclideanSpace ℂ (Fin a)) (E ×ᵇ TrivialOfRank ℂ X a))) ∧
    Continuous fun p : TotalSpace (F × EuclideanSpace ℂ (Fin a)) (E ×ᵇ TrivialOfRank ℂ X a) =>
      (⟨p.1, ((LinearEquiv.refl ℂ (E p.1)).prodCongr
        (EuclideanSpace.equiv (Fin a) ℂ).symm.toLinearEquiv).symm p.2⟩ :
        TotalSpace ℂ ((ofVectorBundle F E).whitneySum (trivial a)).E) := by
  have d : IsInducing fun p : TotalSpace ℂ
      (fun x => (ofVectorBundle F E).E x × (trivial a : ComplexVectorBundle X).E x) =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ (ofVectorBundle F E).E),
        (⟨p.1, p.2.2⟩ : TotalSpace ℂ (trivial a : ComplexVectorBundle X).E)) :=
    IsInducing.induced _
  have cF : IsInducing fun p : TotalSpace ℂ (ofVectorBundle F E).E =>
      (⟨p.1, p.2⟩ : TotalSpace F E) :=
    IsInducing.induced fun p : TotalSpace ℂ (ofVectorBundle F E).E =>
      (⟨p.1, p.2⟩ : TotalSpace F E)
  have tE := Trivial.isInducing_toProd X (EuclideanSpace ℂ (Fin a))
  have dt := FiberBundle.Prod.isInducing_diag F E (EuclideanSpace ℂ (Fin a)) (TrivialOfRank ℂ X a)
  have ta := isInducing_trivial (X := X) a
  have q := EuclideanSpace.equiv (Fin a) ℂ
  constructor
  · refine dt.continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · exact (cF.continuous.comp (continuous_fst.comp d.continuous)).congr fun _ => rfl
    · refine tE.continuous_iff.2 (Continuous.prodMk ?_ ?_)
      · exact ((continuous_fst.comp ta.continuous).comp
          (continuous_snd.comp d.continuous)).congr fun _ => rfl
      · exact ((EuclideanSpace.equiv (Fin a) ℂ).symm.continuous.comp
          ((continuous_snd.comp ta.continuous).comp (continuous_snd.comp d.continuous))).congr
          fun _ => rfl
  · refine d.continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · exact cF.continuous_iff.2 ((continuous_fst.comp dt.continuous).congr fun _ => rfl)
    · refine ta.continuous_iff.2 (Continuous.prodMk ?_ ?_)
      · exact ((continuous_fst.comp tE.continuous).comp
          (continuous_snd.comp dt.continuous)).congr fun _ => rfl
      · exact ((EuclideanSpace.equiv (Fin a) ℂ).continuous.comp
          ((continuous_snd.comp tE.continuous).comp (continuous_snd.comp dt.continuous))).congr
          fun _ => rfl

/-- Stable equivalence here agrees with the library's `Bundle.StablyEquivalent`
(ht-def-stable-equivalence-of-vector-bundles) on Mathlib vector bundles. -/
theorem ofVectorBundle_stablyEquivalent_iff {X : Type*} [TopologicalSpace X] (F₁ : Type)
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [FiniteDimensional ℂ F₁] (E₁ : X → Type)
    [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
    [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℂ F₁ E₁]
    (F₂ : Type) [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [FiniteDimensional ℂ F₂]
    (E₂ : X → Type) [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
    [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂]
    [VectorBundle ℂ F₂ E₂] :
    (ofVectorBundle F₁ E₁).StablyEquivalent (ofVectorBundle F₂ E₂) ↔
      Bundle.StablyEquivalent ℂ F₁ E₁ F₂ E₂ := by
  constructor
  · rintro ⟨a, b, -, h⟩
    obtain ⟨hu, hu'⟩ := continuous_whitneySum_trivial_equiv F₁ E₁ a
    obtain ⟨hw, hw'⟩ := continuous_whitneySum_trivial_equiv F₂ E₂ b
    exact ⟨a, b, (isomorphic_iff_nonempty_vectorBundleIso_of_equiv _ _ _ _
      (fun x => (LinearEquiv.refl ℂ (E₁ x)).prodCongr
      (EuclideanSpace.equiv (Fin a) ℂ).symm.toLinearEquiv)
      (fun x => (LinearEquiv.refl ℂ (E₂ x)).prodCongr
        (EuclideanSpace.equiv (Fin b) ℂ).symm.toLinearEquiv) hu hu' hw hw').1 h⟩
  · rintro ⟨a, b, h⟩
    obtain ⟨hu, hu'⟩ := continuous_whitneySum_trivial_equiv F₁ E₁ a
    obtain ⟨hw, hw'⟩ := continuous_whitneySum_trivial_equiv F₂ E₂ b
    have h' := (isomorphic_iff_nonempty_vectorBundleIso_of_equiv
      ((ofVectorBundle F₁ E₁).whitneySum (trivial a))
      ((ofVectorBundle F₂ E₂).whitneySum (trivial b)) _ _
      (fun x => (LinearEquiv.refl ℂ (E₁ x)).prodCongr
      (EuclideanSpace.equiv (Fin a) ℂ).symm.toLinearEquiv)
      (fun x => (LinearEquiv.refl ℂ (E₂ x)).prodCongr
        (EuclideanSpace.equiv (Fin b) ℂ).symm.toLinearEquiv) hu hu' hw hw').2 h
    refine ⟨a, b, fun x => ?_, h'⟩
    obtain ⟨k, -, -⟩ := h'
    have := (k x).finrank_eq
    rwa [finrank_whitneySum, finrank_whitneySum, finrank_trivial, finrank_trivial] at this

/-- `Vect(pt) ≃+ ℕ`, `[ξ] ↦ dim ξ`. -/
noncomputable def vectUnitAddEquiv : Vect Unit ≃+ ℕ where
  toFun := Quotient.lift (fun ξ : ComplexVectorBundle Unit => Module.finrank ℂ (ξ.E ()))
    fun ξ η h => (vect_unit_mk_eq_iff ξ η).1 (Quotient.sound h)
  invFun n := Vect.mk (trivial n)
  left_inv := fun a => Quotient.inductionOn a fun ξ =>
    (vect_unit_mk_eq_iff _ ξ).2 (finrank_trivial _ ())
  right_inv n := finrank_trivial n ()
  map_add' a b := Quotient.inductionOn₂ a b fun ξ η => finrank_whitneySum ξ η ()

/-- `K(pt) ≅ ℤ`. -/
theorem nonempty_complexKTheory_unit_addEquiv_int : Nonempty (ComplexKTheory Unit ≃+ ℤ) :=
  let ⟨φ, _⟩ := Algebra.GrothendieckAddGroup.exists_addEquiv_int vectUnitAddEquiv
  ⟨φ⟩

/-- `K(pt) ≅ ℤ` via the dimension: `[ξ] ↦ dim ξ`. -/
theorem complexKTheory_unit_rank :
    ∃ φ : ComplexKTheory Unit ≃+ ℤ, ∀ ξ : ComplexVectorBundle Unit,
      φ (Algebra.GrothendieckAddGroup.of (Vect.mk ξ)) = Module.finrank ℂ (ξ.E ()) :=
  let ⟨φ, hφ⟩ := Algebra.GrothendieckAddGroup.exists_addEquiv_int vectUnitAddEquiv
  ⟨φ, fun ξ => hφ (Vect.mk ξ)⟩

/-- Degenerate case: `K(∅) = 0`. -/
theorem subsingleton_complexKTheory_empty : Subsingleton (ComplexKTheory Empty) := by
  haveI := subsingleton_vect_empty
  have h : AddMonoidHom.id (ComplexKTheory Empty) = 0 :=
    Algebra.GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext fun m => by
      show Algebra.GrothendieckAddGroup.of m = 0
      rw [Subsingleton.elim m 0, map_zero])
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm⟩

/-- The rank at a point `x₀`, `Vect(X) →+ ℕ`, `[ξ] ↦ dim ξ_{x₀}`. -/
noncomputable def rankAt {X : Type*} [TopologicalSpace X] (x₀ : X) : Vect X →+ ℕ where
  toFun := Quotient.lift (fun ξ : ComplexVectorBundle X => Module.finrank ℂ (ξ.E x₀))
    fun _ _ ⟨h, _, _⟩ => (h x₀).finrank_eq
  map_zero' := finrank_trivial 0 x₀
  map_add' a b := Quotient.inductionOn₂ a b fun ξ η => finrank_whitneySum ξ η x₀

/-- Non-degeneracy: over a nonempty `X`, `[ε¹] ≠ 0` in `K(X)`. -/
theorem complexKTheory_trivial_one_ne_zero {X : Type*} [TopologicalSpace X] [Nonempty X] :
    (Algebra.GrothendieckAddGroup.of (Vect.mk (trivial 1 : ComplexVectorBundle X)) :
      ComplexKTheory X) ≠ 0 := by
  intro h
  set f : Vect X →+ ℤ := (Nat.castAddMonoidHom ℤ).comp (rankAt (Classical.arbitrary X))
  have h₁ : Algebra.GrothendieckAddGroup.lift f
      (Algebra.GrothendieckAddGroup.of (Vect.mk (trivial 1 : ComplexVectorBundle X))) =
        f (Vect.mk (trivial 1)) :=
    DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) _
  rw [h, map_zero] at h₁
  have h₂ : f (Vect.mk (trivial 1 : ComplexVectorBundle X)) = 1 := by
    show ((Module.finrank ℂ ((trivial 1 : ComplexVectorBundle X).E (Classical.arbitrary X)) :
      ℕ) : ℤ) = 1
    rw [finrank_trivial, Nat.cast_one]
  exact one_ne_zero (h₂.symm.trans h₁.symm)

/-- `ε¹` and `ε⁰` are stably equivalent (`ε¹ ⊕ ε⁰ ≅ ε⁰ ⊕ ε¹`): stable equivalence forgets rank. -/
theorem stablyEquivalent_trivial_one_zero (X : Type) [TopologicalSpace X] :
    (trivial 1 : ComplexVectorBundle X).StablyEquivalent (trivial 0) :=
  ⟨0, 1, fun x => by rw [finrank_trivial, finrank_trivial],
    Quotient.exact (add_comm (Vect.mk (trivial 1 : ComplexVectorBundle X)) (Vect.mk (trivial 0)))⟩

/-- `[ε^(m+k)] = [εᵐ] + [εᵏ]` over any base. -/
theorem vect_mk_trivial_add {X : Type*} [TopologicalSpace X] (m k : ℕ) :
    Vect.mk (trivial (X := X) (m + k)) = Vect.mk (trivial m) + Vect.mk (trivial k) := by
  let L : (Fin (m + k) → ℂ) ≃L[ℂ] (Fin m → ℂ) × (Fin k → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have t := fun n => isInducing_trivial (X := X) n
  have d : IsInducing fun p : TotalSpace ℂ (fun x =>
      (trivial m : ComplexVectorBundle X).E x × (trivial k : ComplexVectorBundle X).E x) =>
      ((⟨p.1, p.2.1⟩ : TotalSpace ℂ (trivial m : ComplexVectorBundle X).E),
        (⟨p.1, p.2.2⟩ : TotalSpace ℂ (trivial k : ComplexVectorBundle X).E)) :=
    IsInducing.induced _
  have s := (t (m + k)).continuous
  refine Quotient.sound ⟨fun _ => L.toLinearEquiv, ?_, ?_⟩
  · refine d.continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · exact (t m).continuous_iff.2 (((continuous_fst.comp s).prodMk (continuous_fst.comp
        (L.continuous.comp (continuous_snd.comp s)))).congr fun _ => rfl)
    · exact (t k).continuous_iff.2 (((continuous_fst.comp s).prodMk (continuous_snd.comp
        (L.continuous.comp (continuous_snd.comp s)))).congr fun _ => rfl)
  · have a := (t m).continuous.comp (continuous_fst.comp d.continuous)
    have b := (t k).continuous.comp (continuous_snd.comp d.continuous)
    exact (t (m + k)).continuous_iff.2 (((continuous_fst.comp a).prodMk (L.symm.continuous.comp
      ((continuous_snd.comp a).prodMk (continuous_snd.comp b)))).congr fun _ => rfl)

/-- Stable equivalence is an equivalence relation. -/
theorem stablyEquivalent_equivalence (X : Type*) [TopologicalSpace X] :
    Equivalence (ComplexVectorBundle.StablyEquivalent (X := X)) where
  refl ξ := ⟨0, 0, fun _ => rfl, (isoSetoid X).refl _⟩
  symm := fun ⟨a, b, hd, hi⟩ => ⟨b, a, fun x => (hd x).symm, (isoSetoid X).symm hi⟩
  trans := fun {ζ ξ η} ⟨a, b, hd, hi⟩ ⟨a', b', hd', hi'⟩ => by
    refine ⟨a + a', b + b', fun x => by linarith [hd x, hd' x], ?_⟩
    have e₁ : Vect.mk ζ + Vect.mk (trivial a) = Vect.mk ξ + Vect.mk (trivial b) :=
      Quotient.sound hi
    have e₂ : Vect.mk ξ + Vect.mk (trivial a') = Vect.mk η + Vect.mk (trivial b') :=
      Quotient.sound hi'
    refine Quotient.exact (?_ : Vect.mk ζ + Vect.mk (trivial (a + a')) =
      Vect.mk η + Vect.mk (trivial (b + b')))
    rw [vect_mk_trivial_add, vect_mk_trivial_add, ← add_assoc, e₁, add_right_comm, e₂]
    abel

/-- Over a point every bundle is stably equivalent to `ε⁰`. -/
theorem stablyEquivalent_trivial_zero_of_unit (ξ : ComplexVectorBundle Unit) :
    ξ.StablyEquivalent (trivial 0) := by
  have e : Vect.mk ξ + Vect.mk (trivial 0) =
      Vect.mk (trivial 0) + Vect.mk (trivial (Module.finrank ℂ (ξ.E ()))) := by
    rw [add_comm]
    exact congrArg (Vect.mk (trivial 0) + ·)
      (Quotient.sound (iso_trivial_of_unit ξ) : Vect.mk ξ = Vect.mk _)
  exact ⟨0, Module.finrank ℂ (ξ.E ()), fun ⟨⟩ => by rw [finrank_trivial, add_zero, zero_add],
    Quotient.exact e⟩

/-- `EU(pt)` is a single point. -/
theorem subsingleton_stableVect_unit : Subsingleton (StableVect Unit) :=
  ⟨fun a b => Quot.inductionOn a fun ξ => Quot.inductionOn b fun η =>
    (Quot.sound (stablyEquivalent_trivial_zero_of_unit ξ)).trans
      (Quot.sound (stablyEquivalent_trivial_zero_of_unit η)).symm⟩

/-- Degenerate case, disconnected base: `EU(2 pts)` is not a single point. The rank difference is a
stable invariant (`EU(2 pts) ≅ ℤ`), so `EU(X) ≅ [X, BU]` needs `X` connected. -/
theorem not_subsingleton_stableVect_fin_two : ¬ Subsingleton (StableVect (Fin 2)) := by
  rintro ⟨h⟩
  obtain ⟨ξ, h0, h1⟩ := Bundle.exists_finrank_zero_finrank_one
  have e := h (Quot.mk _ ξ) (Quot.mk _ (trivial 0))
  obtain ⟨a, b, hd, -⟩ := (Equivalence.eqvGen_iff
    (Bundle.stablyEquivalent_equivalence (Fin 2))).1 (Quot.eqvGen_exact e)
  have e0 := hd 0
  have e1 := hd 1
  rw [h0, Bundle.finrank_trivial] at e0
  rw [h1, Bundle.finrank_trivial] at e1
  omega

end Bundle

namespace BU

/-- `i₀ : BU(0) → BU(1)` sends the point `0` to the line `ℂe₀`. -/
theorem inclusion_bot :
    (inclusion (⟨⊥, rank_bot ℂ ComplexInfinity⟩ : BU 0)).1 =
      Submodule.span ℂ {(Finsupp.single 0 1 : ComplexInfinity)} := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
    (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨0, rfl⟩))
  obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
  exact Submodule.mem_span_singleton_self (R := ℂ) (Finsupp.single 0 1 : ComplexInfinity)

/-- In `BU = colim BU(n)` the point `0 ∈ BU(0)` and the line `ℂe₀ ∈ BU(1)` are one point. -/
theorem Colimit.ι_one_span_single_zero (h : Module.rank ℂ
    (Submodule.span ℂ {(Finsupp.single 0 1 : ComplexInfinity)}) = 1) :
    Colimit.ι 1 ⟨_, h⟩ = Colimit.ι 0 ⟨⊥, rank_bot ℂ ComplexInfinity⟩ :=
  (Quot.sound (a := (⟨0, ⟨⊥, rank_bot ℂ ComplexInfinity⟩⟩ : Σ n, BU n)) (b := ⟨1, ⟨_, h⟩⟩)
    (congrArg (Sigma.mk 1) (Subtype.ext inclusion_bot.symm))).symm

/-- The shift `σ : eⱼ ↦ eⱼ₊₁` of `ℂ^∞`. -/
noncomputable def shift : ComplexInfinity →ₗ[ℂ] ComplexInfinity := Finsupp.lmapDomain ℂ ℂ Nat.succ

/-- The first basis vector `e₀` of `ℂ^∞`. -/
noncomputable def eZero : ComplexInfinity := Finsupp.single 0 1

/-- `iₙ W = ℂe₀ ⊕ σW`, `σ` the shift `eⱼ ↦ eⱼ₊₁`. -/
theorem inclusion_val {n : ℕ} (W : BU n) :
    (inclusion W).1 = Submodule.span ℂ {eZero} ⊔ W.1.map shift := by
  have := FiniteDimensional.of_rank_eq_nat W.2
  let b := Module.finBasisOfFinrankEq ℂ W.1 (Module.finrank_eq_of_rank_eq W.2)
  have h : (inclusion W).1 = Submodule.span ℂ (Set.range (Fin.cons (α := fun _ => ComplexInfinity)
      eZero fun j => shift (b j))) := rfl
  rw [h, Fin.range_cons, Submodule.span_insert]
  congr 1
  have : Set.range (fun j => shift (b j)) = shift '' (W.1.subtype '' Set.range b) := by
    rw [Set.image_image, ← Set.range_comp]; rfl
  rw [this, Submodule.span_image, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]

/-- The level-`n` coordinates `eⱼ ↦ f_{j-n}` of `ℂ^∞` in `ℂ^(ℤ)`. -/
noncomputable def shiftEmb (n : ℕ) : ComplexInfinity →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ fun j : ℕ => (j : ℤ) - n

/-- An invariant of the colimit relation, `⟨n, W⟩ ↦ W ⊕ span {f_k | k < -n}` in
`ℂ^(ℤ)` with `W` placed in degrees `≥ -n`. -/
noncomputable def stableImage (a : Σ n, BU n) : Submodule ℂ (ℤ →₀ ℂ) :=
  a.2.1.map (shiftEmb a.1) ⊔ Finsupp.supported ℂ ℂ {k : ℤ | k < -(a.1 : ℤ)}

/-- `stableImage` is constant along `W ∼ iₙ W`. -/
theorem stableImage_inclusion {n : ℕ} (W : BU n) :
    stableImage ⟨n + 1, inclusion W⟩ = stableImage ⟨n, W⟩ := by
  have h₁ : (shiftEmb (n + 1)).comp shift = shiftEmb n := LinearMap.ext fun f => by
    refine (Finsupp.mapDomain_comp (f := Nat.succ) (g := fun j : ℕ => (j : ℤ) - (n + 1 : ℕ))
      (v := (f : ℕ →₀ ℂ))).symm.trans
      (congrArg (Finsupp.mapDomain · (f : ℕ →₀ ℂ)) (funext fun j => ?_))
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    ring
  have h₂ : Submodule.span ℂ {shiftEmb (n + 1) eZero} =
      Finsupp.supported ℂ ℂ {-((n + 1 : ℕ) : ℤ)} := by
    rw [Finsupp.supported_eq_span_single, Set.image_singleton]
    congr 2
    show Finsupp.mapDomain _ (Finsupp.single 0 1) = _
    rw [Finsupp.mapDomain_single, Nat.cast_zero, zero_sub]
  have h₃ : ({-((n + 1 : ℕ) : ℤ)} ∪ {k : ℤ | k < -((n + 1 : ℕ) : ℤ)}) =
      {k : ℤ | k < -(n : ℤ)} := by
    ext k
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    omega
  show (inclusion W).1.map (shiftEmb (n + 1)) ⊔
      Finsupp.supported ℂ ℂ {k : ℤ | k < -((n + 1 : ℕ) : ℤ)} =
    W.1.map (shiftEmb n) ⊔ Finsupp.supported ℂ ℂ {k : ℤ | k < -(n : ℤ)}
  rw [inclusion_val, Submodule.map_sup, Submodule.map_span, Set.image_singleton, h₂,
    ← Submodule.map_comp, h₁, sup_comm (Finsupp.supported ℂ ℂ _), sup_assoc,
    ← Finsupp.supported_union, h₃]

/-- On one level, `stableImage` is injective. -/
theorem stableImage_injective (n : ℕ) {W W' : BU n}
    (h : stableImage ⟨n, W⟩ = stableImage ⟨n, W'⟩) : W = W' := by
  have hinj : Function.Injective fun j : ℕ => (j : ℤ) - n := fun i j hij => by
    simpa using hij
  let P : (ℤ →₀ ℂ) →ₗ[ℂ] ComplexInfinity := Finsupp.lcomapDomain _ hinj
  have hP : P.comp (shiftEmb n) = LinearMap.id :=
    LinearMap.ext (Finsupp.leftInverse_lcomapDomain_mapDomain (R := ℂ) (M := ℂ) _ hinj)
  have hT : (Finsupp.supported ℂ ℂ {k : ℤ | k < -(n : ℤ)}).map P = ⊥ := by
    refine eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 fun f hf => ?_)
    refine (Submodule.mem_comap).2 ((Submodule.mem_bot ℂ).2 (Finsupp.ext fun j => ?_))
    show f ((j : ℤ) - n) = 0
    exact (Finsupp.mem_supported' ℂ f).1 hf _ (by simp only [Set.mem_ofPred_eq]; omega)
  have key : ∀ V : BU n, (stableImage ⟨n, V⟩).map P = V.1 := fun V => by
    show (V.1.map (shiftEmb n) ⊔ _).map P = V.1
    rw [Submodule.map_sup, hT, sup_bot_eq, ← Submodule.map_comp, hP, Submodule.map_id]
  exact Subtype.ext ((key W).symm.trans ((congrArg _ h).trans (key W')))

/-- `iₙ : BU(n) → BU(n+1)` is injective. -/
theorem inclusion_injective {n : ℕ} : Function.Injective (inclusion (n := n)) := fun W W' h =>
  stableImage_injective n ((stableImage_inclusion W).symm.trans
    ((congrArg (fun V => stableImage ⟨n + 1, V⟩) h).trans (stableImage_inclusion W')))

/-- Non-collapse of `BU = colim BU(n)`: each canonical map `BU(n) → BU` is injective. -/
theorem Colimit.ι_injective (n : ℕ) : Function.Injective (Colimit.ι n) := fun W W' h =>
  stableImage_injective n (congrArg (Quot.lift stableImage fun a b (hab : b = _) => by
    subst hab; exact (stableImage_inclusion a.2).symm) h)

end BU

namespace Bundle

open Canon.Models.TautologicalLineOnePoint OnePoint

/-- The *canonical line bundle* `γ¹` over `S² ≅ ℂP¹ = OnePoint ℂ`: glued from `U₀ × ℂ` (`U₀ = ℂ`)
and `U₁ × ℂ` (`U₁ = ℂP¹ ∖ {0}`) by the clutching function `z` on `U₀ ∩ U₁ = ℂˣ`; over `[1 : z]` the
coordinate `a` is the point `a (1, z)` of the line `ℂ (1, z)`, over `∞ = [0 : 1]` the coordinate `b`
is the point `(0, b)`.
See more: May, A concise course in algebraic topology, Ch. 24, unnumbered, prose (p. 206,
pdf p. 214).
Catalogue: ht-def-vect-x-the-semi-ring-of-vector-bundles-over-x. -/
noncomputable def gamma1 : ComplexVectorBundle (OnePoint ℂ) :=
  ComplexVectorBundle.ofVectorBundle ℂ tautologicalCore.Fiber

/-- `γ¹` is a line bundle: every fibre has complex dimension `1`. -/
theorem finrank_gamma1 (x : OnePoint ℂ) : Module.finrank ℂ (gamma1.E x) = 1 :=
  Module.finrank_self ℂ

/-- A continuous map from the total space of `γ¹` to May's pairs (a line `L ⊆ ℂ²`, a point of
`L`), injective on each fibre by the two formulas, not shown to be an embedding: the map
`p ↦ (π p, toLine p)` from the total space of `γ¹` to `ℂP¹ × ℂ²` is continuous, and sends the
coordinate `a` over `[1 : z]` to `a (1, z)`, the coordinate `b` over `∞` to `b (0, 1)`. -/
theorem gamma1_points :
    Continuous (fun p : TotalSpace ℂ gamma1.E => (p.1, toLine ⟨p.1, p.2⟩)) ∧
      (∀ z a : ℂ, toLine ⟨(z : OnePoint ℂ), a⟩ = a • ((1 : ℂ), z)) ∧
      ∀ b : ℂ, toLine ⟨(∞ : OnePoint ℂ), b⟩ = b • ((0 : ℂ), (1 : ℂ)) :=
  ⟨continuous_toLine.comp (Topology.IsInducing.induced
    fun p : TotalSpace ℂ gamma1.E => (⟨p.1, p.2⟩ : TotalSpace ℂ tautologicalCore.Fiber)).continuous,
    toLine_coe, toLine_infty⟩

/-- Rank check at `γ¹`: `d([γ¹] + [γ¹]) = 2` at the basepoint `∞`, by additivity of `rankAt`.
The rank does not see the twist: `ε¹` passes the same check. The statement proper to `γ¹` is
`gamma1_not_isomorphic_trivial_one`.
See more: May, A concise course in algebraic topology, Ch. 24 §1 (p. 204, pdf p. 212). -/
theorem rankAt_gamma1_add_gamma1 :
    rankAt (∞ : OnePoint ℂ) (Vect.mk gamma1 + Vect.mk gamma1) = 2 := by
  rw [map_add]
  show Module.finrank ℂ (gamma1.E ∞) + Module.finrank ℂ (gamma1.E ∞) = 2
  rw [finrank_gamma1]

/-- The degenerate term on record: the zero bundle `ε⁰` over `ℂP¹` (fibres `ℂ⁰`, the `0` of
`Vect(ℂP¹)`), in which local triviality holds with the zero model and one chart. -/
noncomputable def zeroBundleSphere : ComplexVectorBundle (OnePoint ℂ) :=
  ComplexVectorBundle.trivial 0

/-- Separation from the degenerate term `ε⁰` (the zero bundle, `0` of `Vect`): `γ¹` is not
isomorphic to `ε⁰`, since its fibres are lines (rank only: every bundle with a nonzero fibre passes;
the separation in earnest is `gamma1_not_isomorphic_trivial_one`). -/
theorem gamma1_not_isomorphic_zeroBundleSphere : ¬ gamma1.Isomorphic zeroBundleSphere :=
  fun ⟨h, _, _⟩ =>
  absurd ((h ∞).finrank_eq.symm.trans (finrank_gamma1 ∞)) (by
    rw [show Module.finrank ℂ (zeroBundleSphere.E ∞) = 0 from finrank_trivial 0 ∞]
    exact zero_ne_one)

/-- Separation, in `Vect(ℂP¹)`: `[γ¹] ≠ 0`. -/
theorem vect_mk_gamma1_ne_zero : Vect.mk gamma1 ≠ 0 := fun h =>
  gamma1_not_isomorphic_zeroBundleSphere (Quotient.exact h)

/-- Helper, not evidence of non-triviality (a trivial bundle admits such a cocycle): in the
chosen core the transition from `U₀` to `U₁` over `↑2` multiplies by `2`
(`coordChange_zero_one_two`); stated here only as `≠ 1`. -/
theorem gamma1_coordChange_ne_one :
    tautologicalCore.coordChange 0 1 ((2 : ℂ) : OnePoint ℂ) 1 ≠ 1 := by
  rw [coordChange_zero_one_two]; norm_num

/-- Separation clause at the witness. `γ¹` is not trivial: it is not isomorphic to the trivial line
bundle `ε¹`. An isomorphism `ε¹ ≅ γ¹` would carry the section `x ↦ 1` to a nowhere-vanishing
section of `γ¹`, i.e. a continuous `F : ℂP¹ → ℂ²`, nowhere `0`, with `F x` on the line `x`; there
is none, as `z` has no continuous logarithm on `ℂ ∖ {0}`. -/
theorem gamma1_not_isomorphic_trivial_one :
    ¬ gamma1.Isomorphic (ComplexVectorBundle.trivial 1) := by
  rintro ⟨h, -, c'⟩
  have hs : Continuous fun x : OnePoint ℂ =>
      (⟨x, fun _ => 1⟩ : TotalSpace ℂ (ComplexVectorBundle.trivial 1 : ComplexVectorBundle _).E) :=
    (isInducing_trivial (X := OnePoint ℂ) 1).continuous_iff.2
      ((continuous_id.prodMk continuous_const).congr fun _ => rfl)
  set v : OnePoint ℂ → ℂ := fun x => show ℂ from (h x).symm fun _ => 1
  have hv : ∀ x, v x ≠ 0 := fun x hx =>
    one_ne_zero (congrFun ((h x).symm.map_eq_zero_iff.1 hx) 0)
  refine not_exists_nonvanishing_line_section ⟨fun x => toLine ⟨x, v x⟩,
    continuous_snd.comp (gamma1_points.1.comp (c'.comp hs)), fun x => ?_, fun z => ?_, ?_⟩
  · induction x using OnePoint.rec with
    | infty => exact fun e => hv ∞ (congrArg Prod.snd e : _)
    | coe z => exact fun e => hv z (congrArg Prod.fst e : _)
  · rfl
  · rfl

/-- In `Vect(ℂP¹)`, `[γ¹] ≠ [ε¹]`. -/
theorem vect_mk_gamma1_ne_trivial_one :
    Vect.mk gamma1 ≠ Vect.mk (ComplexVectorBundle.trivial 1) := fun h =>
  gamma1_not_isomorphic_trivial_one (Quotient.exact h)

end Bundle

