import Canon.AlgebraicTopology.KTheory.Reduced
import Canon.Models.LowerHalfInterval
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Bundle Bundle.ComplexVectorBundle Topology

namespace Bundle.ReducedKTheorySanity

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

/-- Over a point, `[ξ] = [η]` iff the ranks agree. -/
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

/-- Over `Fin 2` some complex bundle has rank `0` at `0` and rank `1` at `1`. -/
theorem exists_finrank_zero_finrank_one :
    ∃ ξ : ComplexVectorBundle (Fin 2),
      Module.finrank ℂ (ξ.E 0) = 0 ∧ Module.finrank ℂ (ξ.E 1) = 1 :=
  ⟨ofSubspaces fun i => if i = 0 then ⊥ else ⊤, by
    show Module.finrank ℂ ↥(if (0 : Fin 2) = 0 then (⊥ : Submodule ℂ ℂ) else ⊤) = 0
    simp only [Fin.isValue, ↓dreduceIte, finrank_bot], by
    show Module.finrank ℂ ↥(if (1 : Fin 2) = 0 then (⊥ : Submodule ℂ ℂ) else ⊤) = 1
    simp only [Fin.isValue, one_ne_zero, ↓dreduceIte, finrank_top, Module.finrank_self]⟩

/-- The rank difference `rank_1 − rank_0 : Vect(2 pts) → ℤ`, additive. -/
noncomputable def rankDiff : Vect (Fin 2) →+ ℤ where
  toFun := Quotient.lift (fun ξ : ComplexVectorBundle (Fin 2) =>
    (Module.finrank ℂ (ξ.E 1) : ℤ) - Module.finrank ℂ (ξ.E 0))
    fun ξ η ⟨h, _, _⟩ => by simp only [(h 1).finrank_eq, (h 0).finrank_eq]
  map_zero' := by
    show (Module.finrank ℂ ((trivial 0 : ComplexVectorBundle (Fin 2)).E 1) : ℤ) -
      Module.finrank ℂ ((trivial 0 : ComplexVectorBundle (Fin 2)).E 0) = 0
    simp only [finrank_trivial, CharP.cast_eq_zero, sub_self]
  map_add' a b := Quotient.inductionOn₂ a b fun ξ η => by
    show (Module.finrank ℂ ((ξ.whitneySum η).E 1) : ℤ) - Module.finrank ℂ ((ξ.whitneySum η).E 0)
      = ((Module.finrank ℂ (ξ.E 1) : ℤ) - Module.finrank ℂ (ξ.E 0)) +
        ((Module.finrank ℂ (η.E 1) : ℤ) - Module.finrank ℂ (η.E 0))
    rw [finrank_whitneySum, finrank_whitneySum]
    push_cast
    ring

/-- `εᵃ ∼ εᵇ` stably (`εᵃ ⊕ εᵇ ≅ εᵇ ⊕ εᵃ`). -/
theorem realTrivial_stablyEquivalent (X : Type*) [TopologicalSpace X] (a b : ℕ) :
    StablyEquivalent ℝ ℝ (RealVectorBundle.trivial X a).E ℝ (RealVectorBundle.trivial X b).E := by
  have iR := fun k : ℕ => (IsInducing.induced _ : IsInducing
    fun p : TotalSpace ℝ (RealVectorBundle.trivial X k).E =>
      (p.proj, (p.snd : EuclideanSpace ℝ (Fin k))))
  have iT := fun k : ℕ => Trivial.isInducing_toProd X (EuclideanSpace ℝ (Fin k))
  have d := fun j k : ℕ => FiberBundle.Prod.isInducing_diag ℝ (RealVectorBundle.trivial X j).E
    (EuclideanSpace ℝ (Fin k)) (TrivialOfRank ℝ X k)
  refine ⟨b, a, ⟨⟨fun _ => LinearEquiv.prodComm ℝ _ _, ?_, ?_⟩⟩⟩
  · exact (d b a).continuous_iff.2 (Continuous.prodMk
      ((iR b).continuous_iff.2 ((iT b).continuous.comp (continuous_snd.comp (d a b).continuous)))
      ((iT a).continuous_iff.2 ((iR a).continuous.comp (continuous_fst.comp (d a b).continuous))))
  · exact (d a b).continuous_iff.2 (Continuous.prodMk
      ((iR a).continuous_iff.2 ((iT a).continuous.comp (continuous_snd.comp (d b a).continuous)))
      ((iT b).continuous_iff.2 ((iR b).continuous.comp (continuous_fst.comp (d b a).continuous))))

/-- The identity trivialization of `εⁿ` over any `A`. -/
noncomputable def trivialTrivializationOver (X : Type*) [TopologicalSpace X] (A : Set X)
    (n : ℕ) : (trivial n : ComplexVectorBundle X).TrivializationOver A n where
  equiv _ := LinearEquiv.refl ℂ (Fin n → ℂ)
  continuous_toFun :=
    continuous_snd.comp ((isInducing_trivial n).continuous.comp continuous_subtype_val)
  continuous_invFun := (isInducing_trivial n).continuous_iff.2
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- The (unique) trivialization over `A = ∅`. -/
noncomputable def emptyTrivializationOver {X : Type*} [TopologicalSpace X]
    (ξ : ComplexVectorBundle X) : ξ.TrivializationOver ∅ 0 where
  equiv x := ((Set.mem_empty_iff_false _).1 x.2).elim
  continuous_toFun := ⟨fun s _ => by
    convert isOpen_empty
    ext ⟨p, hp⟩
    exact ((Set.mem_empty_iff_false _).1 hp).elim⟩
  continuous_invFun := ⟨fun s _ => by
    convert isOpen_empty
    ext ⟨x, v⟩
    exact ((Set.mem_empty_iff_false _).1 x.2).elim⟩

/-- Every fibre of a real vector bundle is finite-dimensional. -/
theorem finite_fibre_real {X : Type*} [TopologicalSpace X] (ξ : RealVectorBundle X) (x : X) :
    Module.Finite ℝ (ξ.E x) := by
  obtain ⟨F, _, _, _, U, φ, ψ, -, hx, h₁, h₂, -, -⟩ := ξ.locallyTrivial x
  exact Module.Finite.equiv (LinearEquiv.ofLinearMap (φ x) (ψ x) (LinearMap.ext (h₂ x hx))
    (LinearMap.ext (h₁ x hx))).symm

/-- Over a discrete space, subspaces `V x ⊆ ℝ` form a real vector bundle. -/
noncomputable def realOfSubspaces {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (V : X → Submodule ℝ ℝ) : RealVectorBundle X :=
  letI : TopologicalSpace (TotalSpace ℝ fun x => V x) :=
    TopologicalSpace.induced (fun p => (p.proj, (p.snd : ℝ))) inferInstance
  have hc : IsInducing fun p : TotalSpace ℝ (fun x => V x) => (p.proj, (p.snd : ℝ)) :=
    IsInducing.induced _
  { E := fun x => V x
    continuous_proj := continuous_fst.comp hc.continuous
    locallyTrivial := fun x => by
      have P : ∀ y, ∃ C : Submodule ℝ ℝ, IsCompl (V y) C := fun y => Submodule.exists_isCompl _
      let π' : ∀ y, ℝ →ₗ[ℝ] V y := fun y =>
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
      · refine hc.continuousOn_iff.2 (ContinuousOn.congr (f := fun q : X × V x => (q.1, (q.2 : ℝ)))
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn ?_)
        rintro ⟨y, w⟩ ⟨hy, -⟩
        obtain rfl : y = x := hy
        show (y, ((π' y (w : ℝ) : V y) : ℝ)) = (y, (w : ℝ))
        rw [hπ] }

/-- The real bundle over two points with fibre `0` over `0` and `ℝ` over `1`: ranks `(0, 1)`
(`finrank_realRanksZeroOne_zero`, `finrank_realRanksZeroOne_one`); that it is isomorphic to no
`εⁿ` is not stated here.
This is a bundle whose fibre dimension varies over the base, as allowed in Hatcher, Vector
bundles and K-theory, §2.1, p. 39 (pdf 43), where this is said of complex bundles. -/
noncomputable def realRanksZeroOne : RealVectorBundle (Fin 2) :=
  realOfSubspaces fun i => if i = 0 then ⊥ else ⊤

/-- The fibre of `realRanksZeroOne` over `0` is the zero space. -/
theorem finrank_realRanksZeroOne_zero : Module.finrank ℝ (realRanksZeroOne.E 0) = 0 := by
  show Module.finrank ℝ ↥(if (0 : Fin 2) = 0 then (⊥ : Submodule ℝ ℝ) else ⊤) = 0
  simp only [Fin.isValue, ↓dreduceIte, finrank_bot]

/-- The fibre of `realRanksZeroOne` over `1` is a line. -/
theorem finrank_realRanksZeroOne_one : Module.finrank ℝ (realRanksZeroOne.E 1) = 1 := by
  show Module.finrank ℝ ↥(if (1 : Fin 2) = 0 then (⊥ : Submodule ℝ ℝ) else ⊤) = 1
  simp only [Fin.isValue, one_ne_zero, ↓dreduceIte, finrank_top, Module.finrank_self]

/-- Over the discrete two-point base continuity tests nothing: every choice of vectors
`v i ∈ E_i` of `realRanksZeroOne` is a continuous section (compare
`mobius_no_nonvanishing_section`). -/
theorem realRanksZeroOne_continuous_section (v : ∀ i, realRanksZeroOne.E i) :
    Continuous fun i => (⟨i, v i⟩ : TotalSpace ℝ realRanksZeroOne.E) :=
  continuous_of_discreteTopology

/-- The fibre of the Möbius bundle over `z ∈ S¹`, the real line `{w ∈ ℂ | z · w̄ = w}`
fixed by the reflection `w ↦ z · w̄` (the line through either square root of `z`). -/
def mobiusLine (z : Circle) : Submodule ℝ ℂ where
  carrier := {w | (z : ℂ) * (starRingEnd ℂ) w = w}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
    rw [ha, hb]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, mul_zero]
  smul_mem' := fun c w hw => by
    simp only [Set.mem_ofPred_eq, Complex.real_smul, map_mul, Complex.conj_ofReal] at *
    rw [mul_left_comm, hw]

/-- A point `z` of the circle times its conjugate is `1`. -/
theorem circle_mul_conj (z : Circle) : (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1 := by
  rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

/-- A nonzero `a` in the line over `z` spans it: every `w` in it is
`(Re (w · ā) / |a|²) · a`. -/
theorem mobiusLine_eq_smul {z : Circle} {a w : ℂ} (ha : a ∈ mobiusLine z)
    (hw : w ∈ mobiusLine z) (ha0 : a ≠ 0) :
    ((w * starRingEnd ℂ a).re / Complex.normSq a) • a = w := by
  have ha' : (z : ℂ) * starRingEnd ℂ a = a := ha
  have hw' : (z : ℂ) * starRingEnd ℂ w = w := hw
  have hreal : starRingEnd ℂ (w * starRingEnd ℂ a) = w * starRingEnd ℂ a := by
    rw [map_mul, Complex.conj_conj]
    calc starRingEnd ℂ w * a = starRingEnd ℂ w * ((z : ℂ) * starRingEnd ℂ a) := by rw [ha']
      _ = ((z : ℂ) * starRingEnd ℂ w) * starRingEnd ℂ a := by ring
      _ = w * starRingEnd ℂ a := by rw [hw']
  have hre : ((w * starRingEnd ℂ a).re : ℂ) = w * starRingEnd ℂ a :=
    Complex.conj_eq_iff_re.1 hreal
  have hn : (Complex.normSq a : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 ha0).ne'
  rw [Complex.real_smul, Complex.ofReal_div, hre, div_mul_eq_mul_div, mul_assoc,
    ← Complex.normSq_eq_conj_mul_self, mul_div_assoc, div_self hn, mul_one]

/-- The coordinate `w ↦ Re (w · ā) / |a|²` on a real subspace of `ℂ`. -/
noncomputable def mobiusCoord (a : ℂ) (V : Submodule ℝ ℂ) : V →ₗ[ℝ] ℝ where
  toFun w := ((w : ℂ) * starRingEnd ℂ a).re / Complex.normSq a
  map_add' v w := by
    simp only [Submodule.coe_add, add_mul, Complex.add_re, add_div]
  map_smul' c w := by
    simp only [Submodule.coe_smul, Complex.real_smul, mul_assoc, Complex.re_ofReal_mul,
      RingHom.id_apply, smul_eq_mul, mul_div_assoc]

/-- The Möbius bundle over the circle `S¹ ⊆ ℂ`: over `z` the real line `{w | z · w̄ = w}`
(`mobiusLine`), the total space topologised as a subspace of `S¹ × ℂ`. Local triviality uses the
two sections `z ↦ 1 + z` (nonzero off `-1`) and `z ↦ i(1 - z)` (nonzero off `1`), so the charts
are not the identity and the base is not discrete. Its twist is
`mobius_no_nonvanishing_section`.
Original citation: Hatcher, Vector Bundles and K-Theory, p. 1.
See more: Robbin–Salamon, Introduction to Differential Topology, Example 7.1.6; Bauer, Characteristic
classes in topology, geometry, and algebra, Example 2.1.2, where the Möbius bundle is introduced. -/
noncomputable def mobius : RealVectorBundle Circle :=
  letI : TopologicalSpace (TotalSpace ℝ fun z => mobiusLine z) :=
    TopologicalSpace.induced (fun p => (p.proj, (p.snd : ℂ))) inferInstance
  have hP : IsInducing fun p : TotalSpace ℝ (fun z => mobiusLine z) => (p.proj, (p.snd : ℂ)) :=
    IsInducing.induced _
  { E := fun z => mobiusLine z
    continuous_proj := continuous_fst.comp hP.continuous
    locallyTrivial := fun x => by
      obtain ⟨s, hc, hs, hx⟩ : ∃ s : Circle → ℂ, Continuous s ∧ (∀ y, s y ∈ mobiusLine y) ∧
          s x ≠ 0 := by
        by_cases h : (1 : ℂ) + x = 0
        · refine ⟨fun y => Complex.I * (1 - y),
            continuous_const.mul (continuous_const.sub continuous_subtype_val), fun y => ?_, ?_⟩
          · show (y : ℂ) * starRingEnd ℂ (Complex.I * (1 - y)) = Complex.I * (1 - y)
            rw [map_mul, map_sub, map_one, Complex.conj_I]
            linear_combination Complex.I * circle_mul_conj y
          · refine mul_ne_zero Complex.I_ne_zero fun h' => ?_
            have h2 : (2 : ℂ) = 0 := by linear_combination h + h'
            norm_num at h2
        · refine ⟨fun y => 1 + y, continuous_const.add continuous_subtype_val, fun y => ?_, h⟩
          show (y : ℂ) * starRingEnd ℂ (1 + y) = 1 + y
          rw [map_add, map_one]
          linear_combination circle_mul_conj y
      have hP' := hP.continuous
      refine ⟨ℝ, inferInstance, inferInstance, inferInstance, {y | s y ≠ 0},
        fun y => mobiusCoord (s y) (mobiusLine y),
        fun y => LinearMap.toSpanSingleton ℝ _ ⟨s y, hs y⟩,
        isOpen_ne_fun hc continuous_const, hx, fun y hy v => ?_, fun y hy t => ?_, ?_, ?_⟩
      · exact Subtype.ext (mobiusLine_eq_smul (hs y) v.2 hy)
      · show (((t • s y) * starRingEnd ℂ (s y)).re / Complex.normSq (s y)) = t
        have hn : Complex.normSq (s y) ≠ 0 := (Complex.normSq_pos.2 hy).ne'
        rw [Complex.real_smul, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul,
          Complex.ofReal_re, mul_div_assoc, div_self hn, mul_one]
      · have hproj := continuous_fst.comp hP'
        have hnum := Complex.continuous_re.comp ((continuous_snd.comp hP').mul
          (Complex.continuous_conj.comp (hc.comp hproj)))
        have hden := Complex.continuous_normSq.comp (hc.comp hproj)
        exact hproj.continuousOn.prodMk (hnum.continuousOn.div hden.continuousOn
          fun p hp => (Complex.normSq_pos.2 hp).ne')
      · exact (hP.continuous_iff.2 (continuous_fst.prodMk
          (continuous_snd.smul (hc.comp continuous_fst)))).continuousOn }

/-- By definition (not stated here) `mobius.E z` is `mobiusLine z`, the line
`{w ∈ ℂ | z · w̄ = w}`; over `1 ∈ S¹` it is the real axis. -/
theorem mobius_E_one (w : ℂ) : w ∈ mobiusLine 1 ↔ w.im = 0 := by
  show (((1 : Circle) : ℂ) * starRingEnd ℂ w = w) ↔ w.im = 0
  rw [Circle.coe_one, one_mul]
  exact Complex.conj_eq_iff_im

/-- The point of `ℂ` underlying a point of the total space of `mobius`. -/
def mobiusVal (p : TotalSpace ℝ mobius.E) : ℂ := ((show mobiusLine p.proj from p.snd) : ℂ)

/-- The point of `ℂ` underlying a point over `z` lies in the line over `z`. -/
theorem mobiusVal_mem (p : TotalSpace ℝ mobius.E) : mobiusVal p ∈ mobiusLine p.proj :=
  (show mobiusLine p.proj from p.snd).2

/-- The total space of `mobius` is a subspace of `S¹ × ℂ`. -/
theorem isInducing_mobius :
    IsInducing fun p : TotalSpace ℝ mobius.E => (p.proj, mobiusVal p) :=
  IsInducing.induced _

/-- The twist of the Möbius bundle, the separation from `ε¹`: it has no continuous section that
is nowhere zero. Along `θ ∈ [0, 2π]`, such a section is `f(θ) · e^{iθ/2}` with `f` real and
continuous, and `f(2π) = -f(0)`; so `f` vanishes somewhere. That `mobius` is isomorphic to no
`ε¹` is not stated here. -/
theorem mobius_no_nonvanishing_section :
    ¬ ∃ σ : Circle → TotalSpace ℝ mobius.E, Continuous σ ∧ (∀ z, (σ z).proj = z) ∧
      ∀ z, (σ z).snd ≠ 0 := by
  rintro ⟨σ, hσ, hp, hn⟩
  let s : Circle → ℂ := fun z => mobiusVal (σ z)
  have hs : Continuous s := continuous_snd.comp (isInducing_mobius.continuous.comp hσ)
  have key : ∀ (p : TotalSpace ℝ mobius.E) (z : Circle), p.proj = z →
      mobiusVal p ∈ mobiusLine z := by
    rintro p z rfl
    exact mobiusVal_mem p
  have hmem : ∀ z, s z ∈ mobiusLine z := fun z => key (σ z) z (hp z)
  have hne : ∀ z, s z ≠ 0 := fun z h => hn z (Subtype.ext h)
  let u : ℝ → Circle := fun θ => Circle.exp (θ / 2)
  have hu : ∀ θ, (Circle.exp θ : ℂ) = (u θ : ℂ) * (u θ : ℂ) := fun θ => by
    rw [← Circle.coe_mul, ← Circle.exp_add, add_halves]
  have hum : ∀ θ, ((u θ : ℂ)) ∈ mobiusLine (Circle.exp θ) := fun θ => by
    show (Circle.exp θ : ℂ) * starRingEnd ℂ (u θ : ℂ) = u θ
    rw [hu, mul_assoc, circle_mul_conj, mul_one]
  let g : ℝ → ℝ := fun θ => (s (Circle.exp θ) * starRingEnd ℂ (u θ : ℂ)).re
  have hg : Continuous g := Complex.continuous_re.comp ((hs.comp Circle.exp.continuous).mul
    (Complex.continuous_conj.comp (continuous_subtype_val.comp
      (Circle.exp.continuous.comp (continuous_id.div_const 2)))))
  have h1 : s 1 = ((s 1).re : ℂ) := by
    have := (mobius_E_one (s 1)).1 (hmem 1)
    exact Complex.ext rfl (by rw [this, Complex.ofReal_im])
  have hre : (s 1).re ≠ 0 := fun h => hne 1 (by rw [h1, h, Complex.ofReal_zero])
  have g0 : g 0 = (s 1).re := by
    show (s (Circle.exp 0) * starRingEnd ℂ (Circle.exp (0 / 2) : ℂ)).re = (s 1).re
    rw [zero_div, Circle.exp_zero, Circle.coe_one, map_one, mul_one]
  have g2 : g (2 * Real.pi) = -(s 1).re := by
    show (s (Circle.exp (2 * Real.pi)) *
      starRingEnd ℂ (Circle.exp (2 * Real.pi / 2) : ℂ)).re = -(s 1).re
    rw [Circle.exp_two_pi, mul_div_cancel_left₀ _ two_ne_zero, Circle.coe_exp,
      Complex.exp_pi_mul_I, map_neg, map_one, mul_neg_one, Complex.neg_re]
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Set.Icc 0 (2 * Real.pi), g θ = 0 := by
    rcases lt_or_gt_of_ne hre with h | h
    · exact intermediate_value_Icc hpi hg.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (g 0) (g (2 * Real.pi)) by
          rw [g0, g2]; constructor <;> linarith)
    · exact intermediate_value_Icc' hpi hg.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (g (2 * Real.pi)) (g 0) by
          rw [g0, g2]; constructor <;> linarith)
  apply hne (Circle.exp θ)
  rw [← mobiusLine_eq_smul (hum θ) (hmem (Circle.exp θ)) (Circle.coe_ne_zero _)]
  change (g θ / Complex.normSq (u θ : ℂ)) • (u θ : ℂ) = 0
  rw [hθ, zero_div, zero_smul]

/-- The separation from `mobius`, seen at `ε¹` over the circle: the product bundle has a
continuous section that is nowhere zero. -/
theorem trivial_one_nonvanishing_section :
    ∃ σ : Circle → TotalSpace ℝ (RealVectorBundle.trivial Circle 1).E, Continuous σ ∧
      (∀ z, (σ z).proj = z) ∧ ∀ z, (σ z).snd ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 1), v ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.1 (by rw [finrank_euclideanSpace_fin]; norm_num)
  have ι := (IsInducing.induced _ : IsInducing
    fun p : TotalSpace ℝ (RealVectorBundle.trivial Circle 1).E =>
      (p.proj, (p.snd : EuclideanSpace ℝ (Fin 1))))
  exact ⟨fun z => ⟨z, v⟩, ι.continuous_iff.2 (continuous_id.prodMk continuous_const),
    fun _ => rfl, fun _ => hv⟩

/-- The scalar `1 + t ∈ ℂ` at `t ∈ I`; it is `1` at `0` and `2` at `1`. -/
noncomputable def clutchScalar (t : unitInterval) : ℂ := 1 + ((t : ℝ) : ℂ)

/-- The scalar `1 + t` is never zero on `I`. -/
theorem clutchScalar_ne_zero (t : unitInterval) : clutchScalar t ≠ 0 := fun h => by
  have h' := congrArg Complex.re h
  simp only [clutchScalar, Complex.add_re, Complex.one_re, Complex.ofReal_re,
    Complex.zero_re] at h'
  linarith [t.2.1]

/-- The scalar `1 + t` depends continuously on `t`. -/
theorem continuous_clutchScalar : Continuous clutchScalar :=
  continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val)

/-- The trivialization of the product line bundle `I × ℂ` over `∂I = {0, 1} ⊆ I` (`I` compact
Hausdorff, `∂I` closed) with `h_0 = id` and `h_1` multiplication by `2`. Since `∂I` is
discrete, continuity imposes no condition (`exists_boundary_trivializationOver`), so this
example is degenerate. -/
noncomputable def clutchingTrivializationOver :
    (trivial 1 : ComplexVectorBundle unitInterval).TrivializationOver {0, 1} 1 where
  equiv x := LinearEquiv.smulOfNeZero ℂ (Fin 1 → ℂ) (clutchScalar x) (clutchScalar_ne_zero x)
  continuous_toFun :=
    (continuous_clutchScalar.comp
      ((trivial 1 : ComplexVectorBundle unitInterval).continuous_proj.comp
        continuous_subtype_val)).smul
      (continuous_snd.comp ((isInducing_trivial 1).continuous.comp continuous_subtype_val))
  continuous_invFun := (isInducing_trivial 1).continuous_iff.2
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (((continuous_clutchScalar.comp (continuous_subtype_val.comp continuous_fst)).inv₀
        fun _ => clutchScalar_ne_zero _).smul continuous_snd))

/-- The trivialization of the product line bundle `ε¹ = I × ℂ` over the closed lower half
`A = [0, 1/2]` of the unit interval, `h_t = (1 + t)·` on the fibre over `t ∈ A` (so `h_0 = id`,
`h_{1/2} = (3/2)·id`). `A` is closed and connected (`isClosed_lowerHalf`,
`isPreconnected_lowerHalf`; contractibility is not formalized here) in the compact Hausdorff
space `I`, so the continuity of `h` on `p⁻¹(A)` and of `h⁻¹` on `A × ℂ` are not automatic (a
jumping family of fibrewise isomorphisms, `jumpScalar_ne_zero`, fails the first:
`not_exists_jump_trivializationOver`). `h` extends over `I`, so `E/h` is a trivial bundle; `ε¹`
is a product and `A` is contractible, so by a standard lemma `E/h` does not depend on `h`: its
twist is not exercised. It is an instance of the trivialization `h` over `A` that the usual proof
chooses once `E` is trivial over `A`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, proof of Proposition 3.3.2. -/
noncomputable def lowerHalfTrivOver :
    (trivial 1 : ComplexVectorBundle unitInterval).TrivializationOver
      Canon.Models.LowerHalfInterval.lowerHalf 1 where
  equiv x := LinearEquiv.smulOfNeZero ℂ (Fin 1 → ℂ) (clutchScalar x) (clutchScalar_ne_zero x)
  continuous_toFun :=
    (continuous_clutchScalar.comp
      ((trivial 1 : ComplexVectorBundle unitInterval).continuous_proj.comp
        continuous_subtype_val)).smul
      (continuous_snd.comp ((isInducing_trivial 1).continuous.comp continuous_subtype_val))
  continuous_invFun := (isInducing_trivial 1).continuous_iff.2
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (((continuous_clutchScalar.comp (continuous_subtype_val.comp continuous_fst)).inv₀
        fun _ => clutchScalar_ne_zero _).smul continuous_snd))

/-- What the term is: over `t ∈ [0, 1/2]` the isomorphism `h_t : ℂ → ℂ` is multiplication by
`1 + t`. -/
theorem lowerHalfTrivOver_equiv_apply (x : Canon.Models.LowerHalfInterval.lowerHalf)
    (v : Fin 1 → ℂ) :
    lowerHalfTrivOver.equiv x v = (1 + (((x : unitInterval) : ℝ) : ℂ)) • v :=
  rfl

/-- The gluing in the source's quotient `E/h`, at this term: in `E/h`
the point `(0, v) = h⁻¹(0, v)` is glued to `(1/2, (2/3)v) = h⁻¹(1/2, v)`. -/
theorem lowerHalfTrivOver_glue (v : Fin 1 → ℂ) :
    (Quot.mk _ ⟨0, v⟩ : lowerHalfTrivOver.QuotientBundle) =
      Quot.mk _ ⟨(Canon.Models.LowerHalfInterval.half : unitInterval), (2 / 3 : ℂ) • v⟩ :=
  Quot.sound ⟨Canon.Models.LowerHalfInterval.zero.2, Canon.Models.LowerHalfInterval.half.2, by
    show (1 + (((0 : unitInterval) : ℝ) : ℂ)) • v = (1 + ((1 / 2 : ℝ) : ℂ)) • (2 / 3 : ℂ) • v
    rw [smul_smul]
    congr 1
    push_cast
    norm_num⟩

/-- True of every `h` over `A` (no field of the term is used): the module's
`quotientProj`, the source's projection `E/h → X/A`, sends `[(0, v)]` and
`[(1/2, w)]` to the one point `A/A` of `X/A`. -/
theorem lowerHalfTrivOver_quotientProj (v w : Fin 1 → ℂ) :
    lowerHalfTrivOver.quotientProj (Quot.mk _ ⟨0, v⟩) =
      lowerHalfTrivOver.quotientProj
        (Quot.mk _ ⟨(Canon.Models.LowerHalfInterval.half : unitInterval), w⟩) :=
  Quot.sound ⟨Canon.Models.LowerHalfInterval.zero.2, Canon.Models.LowerHalfInterval.half.2⟩

/-- True of every trivialization (each `h_x` is injective). This is the injectivity half of
the source's statement, specialised to this term (it holds of every `h`): two points
of one fibre are glued in `E/h` only if they are equal. -/
theorem lowerHalfTrivOver_mk_injective (x : unitInterval) (v w : Fin 1 → ℂ)
    (h : (Quot.mk _ ⟨x, v⟩ : lowerHalfTrivOver.QuotientBundle) = Quot.mk _ ⟨x, w⟩) :
    v = w := by
  classical
  let F : TotalSpace ℂ (trivial 1 : ComplexVectorBundle unitInterval).E → (Fin 1 → ℂ) :=
    fun p => if p.proj ∈ Canon.Models.LowerHalfInterval.lowerHalf then
      clutchScalar p.proj • (p.snd : Fin 1 → ℂ) else p.snd
  have hF : F ⟨x, v⟩ = F ⟨x, w⟩ := congrArg (Quot.lift F fun p q ⟨hp, hq, hpq⟩ => by
    simp only [F, hp, hq]
    exact hpq) h
  by_cases hx : x ∈ Canon.Models.LowerHalfInterval.lowerHalf
  · have e : ∀ u : Fin 1 → ℂ, F ⟨x, u⟩ = clutchScalar x • u := fun _ => if_pos hx
    rw [e, e] at hF
    exact smul_right_injective _ (clutchScalar_ne_zero x) hF
  · have e : ∀ u : Fin 1 → ℂ, F ⟨x, u⟩ = u := fun _ => if_neg hx
    rwa [e, e] at hF

/-- The gluing at the term, as an equivalence: in `E/h` the point `(0, v)` is glued to
`(1/2, w)` exactly when `w = (2/3)v`. -/
theorem lowerHalfTrivOver_glue_iff (v w : Fin 1 → ℂ) :
    (Quot.mk _ ⟨0, v⟩ : lowerHalfTrivOver.QuotientBundle) =
      Quot.mk _ ⟨(Canon.Models.LowerHalfInterval.half : unitInterval), w⟩ ↔
      w = (2 / 3 : ℂ) • v := by
  classical
  constructor
  · intro h
    let F : TotalSpace ℂ (trivial 1 : ComplexVectorBundle unitInterval).E → (Fin 1 → ℂ) :=
      fun p => if p.proj ∈ Canon.Models.LowerHalfInterval.lowerHalf then
        clutchScalar p.proj • (p.snd : Fin 1 → ℂ) else p.snd
    have hF := congrArg (Quot.lift F fun p q ⟨hp, hq, hpq⟩ => by
      simp only [F, hp, hq]
      exact hpq) h
    have h0 : F ⟨0, v⟩ = clutchScalar 0 • v := if_pos Canon.Models.LowerHalfInterval.zero.2
    have h1 : F ⟨(Canon.Models.LowerHalfInterval.half : unitInterval), w⟩ =
        clutchScalar (Canon.Models.LowerHalfInterval.half : unitInterval) • w :=
      if_pos Canon.Models.LowerHalfInterval.half.2
    change F ⟨0, v⟩ = F ⟨(Canon.Models.LowerHalfInterval.half : unitInterval), w⟩ at hF
    rw [h0, h1] at hF
    change (1 + (((0 : unitInterval) : ℝ) : ℂ)) • v = (1 + ((1 / 2 : ℝ) : ℂ)) • w at hF
    have e0 : (1 + (((0 : unitInterval) : ℝ) : ℂ)) = 1 := by norm_num
    rw [e0, one_smul] at hF
    rw [hF, smul_smul, show (2 / 3 : ℂ) * (1 + ((1 / 2 : ℝ) : ℂ)) = 1 by push_cast; norm_num,
      one_smul]
  · rintro rfl
    exact lowerHalfTrivOver_glue v

/-- The usual local trivialization of `E/h`, at this term with
`U = X = I`: the continuous map `G : E/h → ℂ`, `[(t, v)] ↦ (1 + t)v`, together with the projection
`E/h → X/A`, is a bijection `E/h → X/A × ℂ`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.2.
See more: Randal-Williams, Characteristic classes and K-theory, proof of Proposition 3.3.2. Continuity
of the inverse is not stated. -/
theorem lowerHalfTrivOver_trivializes :
    ∃ G : C(lowerHalfTrivOver.QuotientBundle, Fin 1 → ℂ),
      (∀ t v, G (Quot.mk _ ⟨t, v⟩) = clutchScalar t • v) ∧
      Function.Bijective fun e => (lowerHalfTrivOver.quotientProj e, G e) := by
  classical
  let g : TotalSpace ℂ (trivial 1 : ComplexVectorBundle unitInterval).E → (Fin 1 → ℂ) :=
    fun p => clutchScalar p.proj • (p.snd : Fin 1 → ℂ)
  have hg : Continuous g := (continuous_clutchScalar.comp
    (trivial 1 : ComplexVectorBundle unitInterval).continuous_proj).smul
      (continuous_snd.comp (isInducing_trivial 1).continuous)
  let G : C(lowerHalfTrivOver.QuotientBundle, Fin 1 → ℂ) :=
    ⟨Quot.lift g fun p q ⟨_, _, hpq⟩ => hpq, continuous_quot_lift _ hg⟩
  have hG : ∀ t v, G (Quot.mk _ ⟨t, v⟩) = clutchScalar t • v := fun _ _ => rfl
  let c : unitInterval → Option unitInterval :=
    fun x => if x ∈ Canon.Models.LowerHalfInterval.lowerHalf then none else some x
  have hc : ∀ x y, (Quot.mk (fun x y : unitInterval => x ∈ Canon.Models.LowerHalfInterval.lowerHalf
      ∧ y ∈ Canon.Models.LowerHalfInterval.lowerHalf) x) = Quot.mk _ y → c x = c y :=
    fun x y h => congrArg (Quot.lift c fun a b ⟨ha, hb⟩ => by simp only [c, ha, hb, ↓reduceIte]) h
  refine ⟨G, hG, ?_, ?_⟩
  · rintro e e' h
    induction e using Quot.ind with | mk p => ?_
    induction e' using Quot.ind with | mk q => ?_
    obtain ⟨x, v⟩ := p
    obtain ⟨y, w⟩ := q
    have h1 := hc x y (congrArg Prod.fst h)
    have h2 : clutchScalar x • v = clutchScalar y • w := congrArg Prod.snd h
    by_cases hx : x ∈ Canon.Models.LowerHalfInterval.lowerHalf
    · by_cases hy : y ∈ Canon.Models.LowerHalfInterval.lowerHalf
      · exact Quot.sound ⟨hx, hy, h2⟩
      · simp only [c, hx, hy, ↓reduceIte] at h1
        cases h1
    · by_cases hy : y ∈ Canon.Models.LowerHalfInterval.lowerHalf
      · simp only [c, hx, hy, ↓reduceIte] at h1
        cases h1
      · simp only [c, hx, hy, ↓reduceIte, Option.some.injEq] at h1
        subst h1
        rw [smul_right_injective _ (clutchScalar_ne_zero x) h2]
  · rintro ⟨a, w⟩
    induction a using Quot.ind with | mk x => ?_
    refine ⟨Quot.mk _ ⟨x, (clutchScalar x)⁻¹ • w⟩, ?_⟩
    refine Prod.ext rfl ?_
    show clutchScalar x • (clutchScalar x)⁻¹ • w = w
    rw [smul_smul, mul_inv_cancel₀ (clutchScalar_ne_zero x), one_smul]

/-- Separation from the identity trivialization (the degenerate term on record): at `t = 1/2`
the term is multiplication by `3/2`, not the identity. -/
theorem lowerHalfTrivOver_ne_trivial :
    lowerHalfTrivOver.equiv Canon.Models.LowerHalfInterval.half ≠
      (trivialTrivializationOver unitInterval Canon.Models.LowerHalfInterval.lowerHalf 1).equiv
        Canon.Models.LowerHalfInterval.half := fun h => by
  have h2 := congrFun (LinearEquiv.congr_fun h fun _ => (1 : ℂ)) 0
  change (1 + ((1 / 2 : ℝ) : ℂ)) * 1 = 1 at h2
  norm_num at h2

/-- A failing competitor at the term: the fibrewise isomorphisms `h_0 = id`, `h_t = 2·id`
(`t ∈ (0, 1/2]`) of `ε¹` over `[0, 1/2]` form no trivialization, since `A` is connected and the
continuity of `h` on `p⁻¹(A)` forbids the jump. -/
theorem not_exists_jump_trivializationOver :
    ¬ ∃ h : (trivial 1 : ComplexVectorBundle unitInterval).TrivializationOver
        Canon.Models.LowerHalfInterval.lowerHalf 1,
      ∀ x v, h.equiv x v = Canon.Models.LowerHalfInterval.jumpScalar x • v := by
  rintro ⟨h, hh⟩
  apply Canon.Models.LowerHalfInterval.not_continuous_jumpScalar
  have hs : Continuous fun t : Canon.Models.LowerHalfInterval.lowerHalf =>
      (⟨⟨(t : unitInterval), fun _ => (1 : ℂ)⟩, t.2⟩ :
        {p : TotalSpace ℂ (trivial 1 : ComplexVectorBundle unitInterval).E //
          p.proj ∈ Canon.Models.LowerHalfInterval.lowerHalf}) :=
    Continuous.subtype_mk ((isInducing_trivial 1).continuous_iff.2
      (continuous_subtype_val.prodMk continuous_const)) _
  refine ((continuous_apply 0).comp (h.continuous_toFun.comp hs)).congr fun t => ?_
  exact (congrFun (hh ⟨(t : unitInterval), t.2⟩ fun _ => (1 : ℂ)) 0).trans (mul_one _)

/-- Over the discrete boundary `A = {0, 1}` the continuity fields are no condition: every family
of nonzero scalars `g` gives a trivialization of `ε¹` over `{0, 1}` with `h_x = g(x)·`. -/
theorem exists_boundary_trivializationOver (g : ({0, 1} : Set unitInterval) → ℂ)
    (hg : ∀ x, g x ≠ 0) :
    ∃ h : (trivial 1 : ComplexVectorBundle unitInterval).TrivializationOver {0, 1} 1,
      ∀ x v, h.equiv x v = g x • v := by
  have hc : Continuous g := continuous_of_discreteTopology
  have hp : Continuous fun p : {p : TotalSpace ℂ (trivial 1 : ComplexVectorBundle unitInterval).E //
      p.proj ∈ ({0, 1} : Set unitInterval)} => (⟨p.1.proj, p.2⟩ : ({0, 1} : Set unitInterval)) :=
    ((trivial 1 : ComplexVectorBundle unitInterval).continuous_proj.comp
      continuous_subtype_val).subtype_mk _
  exact ⟨{ equiv := fun x => LinearEquiv.smulOfNeZero ℂ (Fin 1 → ℂ) (g x) (hg x)
           continuous_toFun := (hc.comp hp).smul
             (continuous_snd.comp ((isInducing_trivial 1).continuous.comp continuous_subtype_val))
           continuous_invFun := (isInducing_trivial 1).continuous_iff.2
             ((continuous_subtype_val.comp continuous_fst).prodMk
               (((hc.comp continuous_fst).inv₀ fun _ => hg _).smul continuous_snd)) },
    fun _ _ => rfl⟩

/-- On the boundary `{0, 1}`, `clutchingTrivializationOver` is the jumping family: `id` at `0`
and `2·id` at `1`; by `exists_boundary_trivializationOver` nothing there tests its continuity. -/
theorem clutchingTrivializationOver_equiv_eq_jump (x : ({0, 1} : Set unitInterval))
    (v : Fin 1 → ℂ) :
    clutchingTrivializationOver.equiv x v =
      (if ((x : unitInterval) : ℝ) = 0 then (1 : ℂ) else 2) • v := by
  obtain ⟨x, hx | hx⟩ := x
  · subst hx
    show (1 + (((0 : unitInterval) : ℝ) : ℂ)) • v = _
    norm_num
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    show (1 + (((1 : unitInterval) : ℝ) : ℂ)) • v = _
    norm_num

end Bundle.ReducedKTheorySanity

namespace Bundle

open ReducedKTheorySanity

/-- In `K̃(X)` every trivial bundle has class zero: `[εⁿ] = 0`.
Catalogue: ht-con-reduced-complex-topological-k-theory. -/
theorem ReducedComplexKTheory.trivial_eq_zero (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ((Vect.mk (trivial n) : Vect X) : ReducedComplexKTheory X) = 0 :=
  (AddCon.eq _).2 ⟨0, zero_mem _, Vect.mk (trivial n), AddSubmonoid.subset_closure ⟨n, rfl⟩,
    by rw [add_zero, zero_add]⟩

/-- `K̃(pt) = 0`: over a point every bundle is stably trivial.
Catalogue: ht-con-reduced-complex-topological-k-theory. -/
theorem ReducedComplexKTheory.subsingleton_unit : Subsingleton (ReducedComplexKTheory Unit) := by
  suffices h : ∀ a : ReducedComplexKTheory Unit, a = 0 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro a
  refine AddCon.induction_on a fun v => Quotient.inductionOn v fun ξ => ?_
  show ((Vect.mk ξ : Vect Unit) : ReducedComplexKTheory Unit) = 0
  rw [show Vect.mk ξ = Vect.mk (trivial (Module.finrank ℂ (ξ.E ()))) from
    Quotient.sound (iso_trivial_of_unit ξ)]
  exact ReducedComplexKTheory.trivial_eq_zero Unit _

/-- Example `K̃(S⁰) ≅ ℤ ≠ 0`: over two points, a bundle of ranks `(0, 1)` is not stably trivial.
Catalogue: ht-con-reduced-complex-topological-k-theory. -/
theorem ReducedComplexKTheory.exists_ne_zero_fin_two :
    ∃ a : ReducedComplexKTheory (Fin 2), a ≠ 0 := by
  obtain ⟨ξ, h0, h1⟩ := exists_finrank_zero_finrank_one
  refine ⟨((Vect.mk ξ : Vect (Fin 2)) : ReducedComplexKTheory (Fin 2)), fun h => ?_⟩
  have hT : ∀ s ∈ Vect.trivialClasses (Fin 2), rankDiff s = 0 := fun s hs => by
    induction hs using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      show (Module.finrank ℂ ((trivial n : ComplexVectorBundle (Fin 2)).E 1) : ℤ) -
        Module.finrank ℂ ((trivial n : ComplexVectorBundle (Fin 2)).E 0) = 0
      rw [finrank_trivial, finrank_trivial, sub_self]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  obtain ⟨s, hs, t, ht, hst⟩ := (AddCon.eq _).1 (h.trans AddCon.coe_zero.symm)
  have key := congrArg rankDiff hst
  have hξ : rankDiff (Vect.mk ξ) = 1 := by
    show (Module.finrank ℂ (ξ.E 1) : ℤ) - Module.finrank ℂ (ξ.E 0) = 1
    rw [h0, h1]
    rfl
  rw [map_add, map_add, hT s hs, hT t ht, map_zero, hξ] at key
  norm_num at key

/-- In `K̃O(X)` every trivial bundle has class zero: `[εⁿ] = 0` (`εⁿ ∼ ε⁰` stably).
Catalogue: ht-con-reduced-real-topological-k-theory. -/
theorem ReducedRealKTheory.trivial_eq_zero (X : Type*) [TopologicalSpace X] (n : ℕ) :
    (({RealVectorBundle.trivial X n} : Multiset (RealVectorBundle X)) :
      ReducedRealKTheory X) = 0 := by
  have h0 : (({RealVectorBundle.trivial X 0} : Multiset (RealVectorBundle X)) :
      ReducedRealKTheory X) = 0 := by
    rw [← AddCon.coe_zero]
    exact (AddCon.eq _).2 (AddConGen.Rel.of _ _ (ReducedRealKTheory.Rel.zero fun _ =>
      (EuclideanSpace.equiv (Fin 0) ℝ).toLinearEquiv.toEquiv.subsingleton))
  rw [← h0]
  exact (AddCon.eq _).2 (AddConGen.Rel.of _ _
    (ReducedRealKTheory.Rel.stable (realTrivial_stablyEquivalent X n 0)))

/-- Degenerate case `K̃O(∅) = 0`: over the empty space every bundle is the zero bundle.
Catalogue: ht-con-reduced-real-topological-k-theory. -/
theorem ReducedRealKTheory.subsingleton_empty : Subsingleton (ReducedRealKTheory Empty) := by
  have h : ∀ s : Multiset (RealVectorBundle Empty), (s : ReducedRealKTheory Empty) = 0 :=
    fun s => by
      induction s using Multiset.induction_on with
      | empty => exact AddCon.coe_zero
      | cons ξ s ih =>
        rw [← Multiset.singleton_add, AddCon.coe_add, ih, add_zero, ← AddCon.coe_zero]
        exact (AddCon.eq _).2 (AddConGen.Rel.of _ _ (ReducedRealKTheory.Rel.zero fun x => x.elim))
  exact ⟨fun a b => AddCon.induction_on₂ a b fun s t => (h s).trans (h t).symm⟩

/-- The rank difference `rank_1 − rank_0` on formal sums of real bundles over two points,
additive. -/
noncomputable def realRankDiff : Multiset (RealVectorBundle (Fin 2)) →+ ℤ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun ξ : RealVectorBundle (Fin 2) =>
    (Module.finrank ℝ (ξ.E 1) : ℤ) - Module.finrank ℝ (ξ.E 0))

/-- The rank difference of a single bundle. -/
theorem realRankDiff_singleton (ξ : RealVectorBundle (Fin 2)) :
    realRankDiff {ξ} = (Module.finrank ℝ (ξ.E 1) : ℤ) - Module.finrank ℝ (ξ.E 0) := by
  simp only [realRankDiff, AddMonoidHom.coe_comp, Function.comp_apply,
    Multiset.mapAddMonoidHom_apply, Multiset.map_singleton, Multiset.coe_sumAddMonoidHom,
    Multiset.sum_singleton]

/-- The rank difference respects the relations presenting `K̃O(2 pts)`. -/
theorem realRankDiff_rel {a b : Multiset (RealVectorBundle (Fin 2))}
    (hr : ReducedRealKTheory.Rel a b) : realRankDiff a = realRankDiff b := by
  cases hr with
  | @stable ξ η h =>
    obtain ⟨n, m, ⟨e⟩⟩ := h
    have key : ∀ x, Module.finrank ℝ (ξ.E x) + n = Module.finrank ℝ (η.E x) + m := fun x => by
      have := finite_fibre_real ξ x
      have := finite_fibre_real η x
      have hT : ∀ k, Module.finrank ℝ (TrivialOfRank ℝ (Fin 2) k x) = k := fun _ =>
        finrank_euclideanSpace_fin
      have h := (e.fiberEquiv x).finrank_eq
      rwa [Module.finrank_prod, Module.finrank_prod, hT, hT] at h
    rw [realRankDiff_singleton, realRankDiff_singleton]
    have h1 := key 1
    have h0 := key 0
    omega
  | @whitneySum ζ ξ η h =>
    obtain ⟨e⟩ := h
    have key : ∀ x, Module.finrank ℝ (ζ.E x) =
        Module.finrank ℝ (ξ.E x) + Module.finrank ℝ (η.E x) := fun x => by
      have := finite_fibre_real ξ x
      have := finite_fibre_real η x
      rw [(e.fiberEquiv x).finrank_eq]
      exact Module.finrank_prod
    rw [map_add, realRankDiff_singleton, realRankDiff_singleton, realRankDiff_singleton, key 1,
      key 0]
    push_cast
    ring
  | @zero ξ h =>
    have := h 1
    have := h 0
    rw [realRankDiff_singleton, map_zero, Module.finrank_zero_of_subsingleton (M := ξ.E 1),
      Module.finrank_zero_of_subsingleton (M := ξ.E 0), Nat.cast_zero, sub_self]

/-- Non-vanishing `K̃O(S⁰) ≠ 0`: over two points, the real bundle of ranks `(0, 1)` is not stably
trivial (its rank difference is `1`, and every relation of `K̃O` preserves rank differences).
Catalogue: ht-con-reduced-real-topological-k-theory. -/
theorem ReducedRealKTheory.exists_ne_zero_fin_two :
    ∃ a : ReducedRealKTheory (Fin 2), a ≠ 0 := by
  refine ⟨(({realRanksZeroOne} : Multiset (RealVectorBundle (Fin 2))) :
    ReducedRealKTheory (Fin 2)), fun h => ?_⟩
  have h2 : addConGen ReducedRealKTheory.Rel {realRanksZeroOne} 0 :=
    (AddCon.eq _).1 (h.trans AddCon.coe_zero.symm)
  have hle : addConGen (ReducedRealKTheory.Rel (X := Fin 2)) ≤ AddCon.ker realRankDiff :=
    AddCon.addConGen_le.2 fun a b hr => (AddCon.ker_rel _).2 (realRankDiff_rel hr)
  have h3 := (AddCon.ker_rel _).1 (hle h2)
  rw [realRankDiff_singleton, map_zero, finrank_realRanksZeroOne_zero,
    finrank_realRanksZeroOne_one] at h3
  exact one_ne_zero h3

/-- Agreement with the library's vector bundle (ht-def-vector-bundle): every real vector bundle
`ξ`, with its total-space topology, satisfies `Bundle.IsLocallyTrivialVectorBundle ℝ ℝ ξ.E`.
Catalogue: ht-con-reduced-real-topological-k-theory. -/
theorem RealVectorBundle.isLocallyTrivialVectorBundle {X : Type*} [TopologicalSpace X]
    (ξ : RealVectorBundle X) : IsLocallyTrivialVectorBundle ℝ ℝ ξ.E := fun x => by
  obtain ⟨F, _, _, _, U, φ, ψ, hU, hx, h₁, h₂, c, c'⟩ := ξ.locallyTrivial x
  let A : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hs : IsOpen (TotalSpace.proj ⁻¹' U : Set (TotalSpace ℝ ξ.E)) :=
    hU.preimage ξ.continuous_proj
  let e : Trivialization (Fin (Module.finrank ℝ F) → ℝ) (π ℝ ξ.E) :=
    { toFun := fun p => (p.proj, A (φ p.proj p.snd))
      invFun := fun q => ⟨q.1, ψ q.1 (A.symm q.2)⟩
      source := TotalSpace.proj ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun _ hp => ⟨hp, Set.mem_univ _⟩
      map_target' := fun _ hq => hq.1
      left_inv' := fun p hp => by
        show (⟨p.proj, ψ p.proj (A.symm (A (φ p.proj p.snd)))⟩ : TotalSpace ℝ ξ.E) = p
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
  exact ⟨Module.finrank ℝ F, e, hx, fun y _ => (A.toLinearMap.comp (φ y)).isLinear⟩

/-- A family over `X` satisfying the library's `IsLocallyTrivialVectorBundle ℝ ℝ E`, as a
`RealVectorBundle` with the same fibres, module structures and total-space topology. -/
noncomputable def RealVectorBundle.ofIsLocallyTrivialVectorBundle {X : Type*}
    [TopologicalSpace X] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace ℝ E)] (h : IsLocallyTrivialVectorBundle ℝ ℝ E) :
    RealVectorBundle X where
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
    let L : ∀ y ∈ e.baseSet, E y ≃ₗ[ℝ] (Fin n → ℝ) := fun y hy =>
      LinearEquiv.ofBijective (IsLinearMap.mk' _ (hl y hy)) ⟨hinj y hy, hsurj y hy⟩
    have hL : ∀ y (hy : y ∈ e.baseSet) (v : E y), L y hy v = (e ⟨y, v⟩).2 := fun _ _ _ => rfl
    refine ⟨Fin n → ℝ, inferInstance, inferInstance, inferInstance, e.baseSet,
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

/-- Agreement, converse: `RealVectorBundle.ofIsLocallyTrivialVectorBundle E h` has the fibres `E`.
Catalogue: ht-con-reduced-real-topological-k-theory. -/
theorem RealVectorBundle.ofIsLocallyTrivialVectorBundle_E {X : Type*} [TopologicalSpace X]
    (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace ℝ E)] (h : IsLocallyTrivialVectorBundle ℝ ℝ E) :
    (RealVectorBundle.ofIsLocallyTrivialVectorBundle E h).E = E := rfl

/-- Agreement, converse: `RealVectorBundle.ofIsLocallyTrivialVectorBundle E h` has the given
total-space topology.
Catalogue: ht-con-reduced-real-topological-k-theory. -/
theorem RealVectorBundle.ofIsLocallyTrivialVectorBundle_totalSpace {X : Type*}
    [TopologicalSpace X] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [t : TopologicalSpace (TotalSpace ℝ E)] (h : IsLocallyTrivialVectorBundle ℝ ℝ E) :
    (RealVectorBundle.ofIsLocallyTrivialVectorBundle E h).totalSpace = t := rfl

/-- Agreement, converse: `RealVectorBundle.ofIsLocallyTrivialVectorBundle E h` has the given
module structures.
Catalogue: ht-con-reduced-real-topological-k-theory. -/
theorem RealVectorBundle.ofIsLocallyTrivialVectorBundle_module {X : Type*} [TopologicalSpace X]
    (E : X → Type) [∀ x, AddCommGroup (E x)] [m : ∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace ℝ E)] (h : IsLocallyTrivialVectorBundle ℝ ℝ E) :
    (RealVectorBundle.ofIsLocallyTrivialVectorBundle E h).module = m := rfl

/-- In `E/h` for `A = X`, `h⁻¹(x, v)` and `h⁻¹(y, v)` are identified.
Catalogue: ht-con-quotient-bundle-e-h-over-x-a-from-a-trivialization-over-a. -/
theorem TrivializationOver.mk_eq_mk_univ {X : Type*} [TopologicalSpace X] {n : ℕ} (x y : X)
    (v : Fin n → ℂ) :
    (Quot.mk _ ⟨x, v⟩ : (trivialTrivializationOver X Set.univ n).QuotientBundle) =
      Quot.mk _ ⟨y, v⟩ :=
  Quot.sound ⟨Set.mem_univ x, Set.mem_univ y, rfl⟩

/-- In `E/h` for `A = X`, points with different `h`-coordinates are not identified (`E/h` is not
`E` with `p⁻¹(A)` collapsed).
Catalogue: ht-con-quotient-bundle-e-h-over-x-a-from-a-trivialization-over-a. -/
theorem TrivializationOver.mk_ne_mk_univ {X : Type*} [TopologicalSpace X] {n : ℕ} (x : X)
    (v w : Fin n → ℂ) (hvw : v ≠ w) :
    (Quot.mk _ ⟨x, v⟩ : (trivialTrivializationOver X Set.univ n).QuotientBundle) ≠
      Quot.mk _ ⟨x, w⟩ := fun h =>
  hvw (congrArg (Quot.lift (fun p : TotalSpace ℂ (trivial n : ComplexVectorBundle X).E =>
    (p.snd : Fin n → ℂ)) fun _ _ ⟨_, _, hpq⟩ => hpq) h)

/-- Degenerate case `A = ∅`: `E → E/h` is injective (nothing is identified).
Catalogue: ht-con-quotient-bundle-e-h-over-x-a-from-a-trivialization-over-a. -/
theorem TrivializationOver.mk_injective_empty {X : Type*} [TopologicalSpace X]
    (ξ : ComplexVectorBundle X) :
    Function.Injective
      (Quot.mk _ : TotalSpace ℂ ξ.E → (emptyTrivializationOver ξ).QuotientBundle) :=
  fun _ _ h => congrArg (Quot.lift id fun _ _ ⟨hp, _⟩ =>
    ((Set.mem_empty_iff_false _).1 hp).elim) h

/-- The tensor product multiplies ranks: `rank (ξ ⊗ η)_x = rank ξ_x · rank η_x`.
Catalogue: ht-con-ring-structure-on-k-theory-tensor-product. -/
theorem TensorProductData.finrank_tensor {X : Type*} [TopologicalSpace X]
    (T : TensorProductData X) (ξ η : ComplexVectorBundle X) (x : X) :
    Module.finrank ℂ ((T.tensor ξ η).E x) =
      Module.finrank ℂ (ξ.E x) * Module.finrank ℂ (η.E x) := by
  have := finite_fibre ξ x
  have := finite_fibre η x
  rw [(T.fiberEquiv ξ η x).finrank_eq, Module.finrank_tensorProduct]

/-- In `K(pt)`, `[εᵐ] · [εⁿ] = [εᵐⁿ]`, for every tensor structure.
Catalogue: ht-con-ring-structure-on-k-theory-tensor-product. -/
theorem TensorProductData.of_trivial_mul (T : TensorProductData Unit) (m n : ℕ) :
    letI := T.commRing
    Algebra.GrothendieckAddGroup.of (Vect.mk (trivial m)) *
      Algebra.GrothendieckAddGroup.of (Vect.mk (trivial n)) =
      (Algebra.GrothendieckAddGroup.of (Vect.mk (trivial (m * n))) : ComplexKTheory Unit) := by
  let _ : CommSemiring (Vect Unit) := T.vectCommSemiring
  have hv :
      Vect.mk (trivial m) * Vect.mk (trivial n) = (Vect.mk (trivial (m * n)) : Vect Unit) :=
    (vect_unit_mk_eq_iff (T.tensor (trivial m) (trivial n)) (trivial (m * n))).2 (by
      rw [TensorProductData.finrank_tensor, finrank_trivial, finrank_trivial, finrank_trivial])
  have key := (map_mul (Algebra.GrothendieckAddGroup.ofRingHom (M := Vect Unit))
    (Vect.mk (trivial m)) (Vect.mk (trivial n))).symm
  rw [hv] at key
  exact key

/-- Functoriality, `1^* = 1` on `Vect(X)`: pulling back along the identity changes no class.
Catalogue: ht-con-k-x-and-k-x-as-contravariant-functors-in-x. -/
theorem Vect.pullback_id {X : Type*} [TopologicalSpace X] (a : Vect X) :
    Vect.pullback (ContinuousMap.id X) a = a :=
  Quotient.inductionOn a fun ξ =>
    have ι := (IsInducing.induced _ : IsInducing
      fun p : TotalSpace ℂ (ComplexVectorBundle.pullback (ContinuousMap.id X) ξ).E =>
        (p.proj, (⟨p.proj, p.snd⟩ : TotalSpace ℂ ξ.E)))
    Quotient.sound ⟨fun x => LinearEquiv.refl ℂ (ξ.E x), continuous_snd.comp ι.continuous,
      ι.continuous_iff.2 (ξ.continuous_proj.prodMk continuous_id)⟩

/-- Functoriality, `1^* = 1` on `K(X)`.
Catalogue: ht-con-k-x-and-k-x-as-contravariant-functors-in-x. -/
theorem ComplexKTheory.pullback_id {X : Type*} [TopologicalSpace X] :
    ComplexKTheory.pullback (ContinuousMap.id X) = AddMonoidHom.id (ComplexKTheory X) := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  ext a
  simp only [ComplexKTheory.pullback, Equiv.symm_apply_apply,
    Algebra.GrothendieckAddGroup.lift_symm_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.id_apply, Vect.pullback_id]

/-- The total space of `f^*ξ` is a subspace of `X × E(ξ)`. -/
theorem isInducing_pullback {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (ξ : ComplexVectorBundle Y) :
    IsInducing fun p : TotalSpace ℂ (ComplexVectorBundle.pullback f ξ).E =>
      (p.proj, (⟨f p.proj, p.snd⟩ : TotalSpace ℂ ξ.E)) :=
  IsInducing.induced _

/-- `(g ∘ f)^* = f^* ∘ g^*` on `Vect`. -/
theorem Vect.pullback_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (a : Vect Z) :
    Vect.pullback (g.comp f) a = Vect.pullback f (Vect.pullback g a) :=
  Quotient.inductionOn a fun ξ =>
    have ιgf := isInducing_pullback (g.comp f) ξ
    have ιg := isInducing_pullback g ξ
    have ιf := isInducing_pullback f (ComplexVectorBundle.pullback g ξ)
    have hproj := continuous_fst.comp ιgf.continuous
    Quotient.sound ⟨fun _ => LinearEquiv.refl ℂ _,
      ιf.continuous_iff.2 (hproj.prodMk (ιg.continuous_iff.2
        ((f.continuous.comp hproj).prodMk (continuous_snd.comp ιgf.continuous)))),
      ιgf.continuous_iff.2 ((continuous_fst.comp ιf.continuous).prodMk
        ((continuous_snd.comp ιg.continuous).comp (continuous_snd.comp ιf.continuous)))⟩

/-- Functoriality, `1^* = 1` on `K̃(X)`.
Catalogue: ht-con-k-x-and-k-x-as-contravariant-functors-in-x. -/
theorem ReducedComplexKTheory.pullback_id {X : Type*} [TopologicalSpace X] :
    ReducedComplexKTheory.pullback (ContinuousMap.id X) =
      AddMonoidHom.id (ReducedComplexKTheory X) := by
  ext a
  show (Vect.trivialClasses X).stableAddCon.mk' (Vect.pullback (ContinuousMap.id X) a) =
    (Vect.trivialClasses X).stableAddCon.mk' a
  rw [Vect.pullback_id]

/-- Functoriality, `(g ∘ f)^* = f^* ∘ g^*` on `K̃`.
Catalogue: ht-con-k-x-and-k-x-as-contravariant-functors-in-x. -/
theorem ReducedComplexKTheory.pullback_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    ReducedComplexKTheory.pullback (g.comp f) =
      (ReducedComplexKTheory.pullback f).comp (ReducedComplexKTheory.pullback g) := by
  ext a
  show (Vect.trivialClasses X).stableAddCon.mk' (Vect.pullback (g.comp f) a) =
    (Vect.trivialClasses X).stableAddCon.mk' (Vect.pullback f (Vect.pullback g a))
  rw [Vect.pullback_comp]

end Bundle
