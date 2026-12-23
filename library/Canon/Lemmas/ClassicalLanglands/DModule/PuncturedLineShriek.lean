import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.ClassicalLanglands.DModule.AffineModule
import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicLocal
import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization
import Canon.Lemmas.ClassicalLanglands.DModule.PuncturedLineExtension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization

/-!
# The module `D/D x∂` on the affine line

It is holonomic, it is `O` on the punctured line, it maps by zero only to quasi-coherent modules
on the origin, and it receives a non-zero map from `D/Dx`.

## Main results

* `ClassicalLanglands.exists_puncturedLineShriek`
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra operatorsRing

section RightMul

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- A map from the free module of rank one is given by the image of `1` in global sections. -/
theorem app_unit_eq {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : SheafOfModules.unit (differentialOperatorSheaf X) ⟶ M) (V : X.left.Opens)
    (P : differentialOperatorsOn X V) :
    (g.val.app (op V)).hom P = P • restrictModule X M (le_top : V ≤ ⊤)
      ((g.val.app (op ⊤)).hom (1 : differentialOperatorsOn X ⊤)) := by
  refine (congrArg _ (mul_one P).symm).trans (((g.val.app (op V)).hom.map_smul P _).trans
    (congrArg (P • ·) ?_))
  refine Eq.trans (congrArg _ (map_one (restrictOperators X (le_top : V ≤ ⊤))).symm) ?_
  exact PresheafOfModules.naturality_apply g.val (homOfLE (le_top : V ≤ ⊤)).op
    (1 : differentialOperatorsOn X ⊤)

/-- Right multiplication by a global operator on the free module of rank one. -/
theorem exists_rightMul [Smooth X.hom] (hT : IsAffineOpen (⊤ : X.left.Opens))
    (Q : differentialOperatorsOn X ⊤) :
    ∃ ψ : SheafOfModules.unit (differentialOperatorSheaf X) ⟶
        SheafOfModules.unit (differentialOperatorSheaf X),
      ∀ (V : X.left.Opens) (P : differentialOperatorsOn X V),
        (ψ.val.app (op V)).hom P = P * restrictOperators X (le_top : V ≤ ⊤) Q := by
  obtain ⟨ψ, hψ⟩ := exists_hom_app_eq_top hT isQuasicoherentDModule_unit
    (N := SheafOfModules.unit (differentialOperatorSheaf X))
    (LinearMap.toSpanSingleton (differentialOperatorsOn X ⊤) _ Q)
  refine ⟨ψ, fun V P => (app_unit_eq ψ V P).trans ?_⟩
  exact congrArg (fun R => P * restrictOperators X (le_top : V ≤ ⊤) R)
    ((hψ (1 : differentialOperatorsOn X ⊤)).trans (one_mul Q))

variable [Smooth X.hom]
  {ψ : SheafOfModules.unit (differentialOperatorSheaf X) ⟶
    SheafOfModules.unit (differentialOperatorSheaf X)}
  {Q : differentialOperatorsOn X ⊤}

/-- The projection of the operators on an open to the cokernel of an endomorphism of the free
module of rank one. -/
abbrev rightMulπ (ψ : SheafOfModules.unit (differentialOperatorSheaf X) ⟶
      SheafOfModules.unit (differentialOperatorSheaf X)) (V : X.left.Opens) :
    differentialOperatorsOn X V →ₗ[differentialOperatorsOn X V] dSections (cokernel ψ) V :=
  dSectionsMap (cokernel.π ψ) V

/-- The sections of the cokernel of right multiplication by `Q` are the operators modulo `Q`. -/
theorem ker_cokernel_π_rightMul (hψ : ∀ (V : X.left.Opens) (P : differentialOperatorsOn X V),
      (ψ.val.app (op V)).hom P = P * restrictOperators X (le_top : V ≤ ⊤) Q)
    {V : X.left.Opens} (hV : IsAffineOpen V) :
    LinearMap.ker (rightMulπ ψ V) = Submodule.span (differentialOperatorsOn X V)
      {restrictOperators X (le_top : V ≤ ⊤) Q} := by
  ext (P : differentialOperatorsOn X V)
  refine Iff.trans ?_ Submodule.mem_span_singleton.symm
  exact (app_cokernel_π_eq_zero_iff hV ψ isQuasicoherentDModule_unit
    isQuasicoherentDModule_unit P).trans (exists_congr fun R => by
      rw [show (ψ.val.app (op V)) R = _ from hψ V R]; rfl)

omit [CharZero k] [Smooth X.hom] in
/-- Restriction to the whole is the identity. -/
theorem restrictOperators_self (R : differentialOperatorsOn X ⊤) :
    restrictOperators X (le_refl (⊤ : X.left.Opens)) R = R :=
  rfl

/-- The generator of the cokernel of right multiplication by `Q` is killed by `Q`. -/
theorem smul_generator_rightMul (hψ : ∀ (V : X.left.Opens) (P : differentialOperatorsOn X V),
      (ψ.val.app (op V)).hom P = P * restrictOperators X (le_top : V ≤ ⊤) Q)
    (hT : IsAffineOpen (⊤ : X.left.Opens)) :
    Q • rightMulπ ψ ⊤ (1 : differentialOperatorsOn X ⊤) = 0 := by
  refine ((rightMulπ ψ ⊤).map_smul Q _).symm.trans ?_
  rw [← LinearMap.mem_ker, ker_cokernel_π_rightMul hψ hT]
  refine Submodule.mem_span_singleton.2 ⟨1, ?_⟩
  change (1 : differentialOperatorsOn X ⊤) * restrictOperators X le_rfl Q = Q * 1
  rw [one_mul, mul_one, restrictOperators_self]

/-- The generator of the cokernel of right multiplication generates. -/
theorem span_generator_rightMul (hT : IsAffineOpen (⊤ : X.left.Opens)) :
    Submodule.span (differentialOperatorsOn X ⊤)
      {rightMulπ ψ ⊤ (1 : differentialOperatorsOn X ⊤)} = ⊤ := by
  refine eq_top_iff.2 fun y _ => Submodule.mem_span_singleton.2 ?_
  obtain ⟨P, hP⟩ := app_surjective_of_epi hT (cokernel.π ψ) isQuasicoherentDModule_unit
    (isQuasicoherentDModule_cokernel ψ isQuasicoherentDModule_unit isQuasicoherentDModule_unit) y
  exact ⟨P, ((rightMulπ ψ ⊤).map_smul P _).symm.trans
    ((congrArg (rightMulπ ψ ⊤)
      (mul_one (show differentialOperatorsOn X ⊤ from P))).trans hP)⟩

omit [CharZero k] [Smooth X.hom] in
/-- The cokernel of right multiplication by an operator that is a unit on the opens inside `W` is
zero on `W`. -/
theorem isZeroOn_cokernel_rightMul (hψ : ∀ (V : X.left.Opens) (P : differentialOperatorsOn X V),
      (ψ.val.app (op V)).hom P = P * restrictOperators X (le_top : V ≤ ⊤) Q)
    {W : X.left.Opens} (hQ : ∀ V ≤ W, IsUnit (restrictOperators X (le_top : V ≤ ⊤) Q)) :
    IsZeroOn (cokernel ψ) W := by
  refine (SheafOfModules.isZero_over_iff (W := W) _).1 ?_
  let F := SheafOfModules.overFunctor (differentialOperatorSheaf X) W
  let G := SheafOfModules.forget ((differentialOperatorSheaf X).over W) ⋙
    PresheafOfModules.toPresheaf _
  have hbij : ∀ V ≤ W, Function.Bijective (ψ.val.app (op V)) := fun V hV => by
    obtain ⟨u, hu⟩ := hQ V hV
    refine ⟨fun (a b : differentialOperatorsOn X V) hab => ?_,
      fun (b : differentialOperatorsOn X V) => ⟨b * ((u⁻¹ : (differentialOperatorsOn X V)ˣ) :
        differentialOperatorsOn X V), ?_⟩⟩
    · have h := ((hψ V a).symm.trans hab).trans (hψ V b)
      rw [← hu] at h
      exact (Units.mul_left_inj u).1 h
    · refine (hψ V _).trans ?_
      rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  have : ∀ T, IsIso ((G.map (F.map ψ)).app T) := fun T =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hbij T.unop.left (leOfHom T.unop.hom))
  have : IsIso (G.map (F.map ψ)) := NatIso.isIso_of_isIso_app _
  have : IsIso (F.map ψ) := isIso_of_reflects_iso _ G
  exact (isZero_cokernel_of_epi (F.map ψ)).of_iso (PreservesCokernel.iso F ψ)

omit [CharZero k] [Smooth X.hom] in
/-- A map out of the cokernel of right multiplication that kills the generator is zero. -/
theorem eq_zero_of_generator {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : cokernel ψ ⟶ N)
    (h : (g.val.app (op ⊤)).hom
      (rightMulπ ψ ⊤ (1 : differentialOperatorsOn X ⊤)) = 0) : g = 0 := by
  refine (cancel_epi (cokernel.π ψ)).1 (Eq.trans ?_ comp_zero.symm)
  exact SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun ⟨V⟩ =>
    ModuleCat.hom_ext (LinearMap.ext fun P => (app_unit_eq (cokernel.π ψ ≫ g) V P).trans
      ((congrArg (fun z => (show differentialOperatorsOn X V from P) •
        restrictModule X N (le_top : V ≤ ⊤) z) h).trans (by rw [map_zero, smul_zero]; rfl))))

end RightMul

/-- A cyclic module whose generator is killed by `x ∂` has `x ξ` in the annihilator of its graded
module. -/
theorem mem_annihilator_spanFiltration_coeff_mul_op {R D M : Type*} [CommRing R] [Ring D] {m : ℕ}
    [AddCommGroup M] [Module D M] (Φ : DifferentialFrame R D m) {a : R} {i : Fin m} {g : M}
    (hg : (Φ.coeff a * Φ.op i) • g = 0) (hs : Submodule.span D ({g} : Set M) = ⊤) :
    MvPolynomial.C a * MvPolynomial.X i ∈ Module.annihilator (MvPolynomial (Fin m) R)
      (Φ.spanFiltration ({g} : Set M) hs).Gr := by
  rw [DifferentialFrame.Filtration.mem_annihilator_iff _
    ((MvPolynomial.isHomogeneous_C _ a).mul (MvPolynomial.isHomogeneous_X _ i))]
  intro j y hy
  rw [Φ.nf_C_mul, Φ.nf_X]
  induction hy using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨P, hP, g', hg', rfl⟩ := hz
    obtain rfl : g' = g := hg'
    refine AddSubgroup.subset_closure
      ⟨Φ.coeff a * Φ.op i * P - P * (Φ.coeff a * Φ.op i), ?_, g', rfl, ?_⟩
    · have hQ : Φ.coeff a * Φ.op i ∈ Φ.orderLT (1 + 1) :=
        Φ.coeff_mul_mem_orderLT (Φ.op_mem_orderLT i) a
      simpa [Nat.add_comm] using Φ.commutator_mem_orderLT hQ hP
    · rw [sub_smul, mul_smul P, hg, smul_zero, sub_zero, mul_smul, mul_smul, mul_smul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx

/-- A function that is not a unit has no left inverse among the operators. -/
theorem mul_coeff_ne_one {R D : Type*} [CommRing R] [IsDomain R] [Ring D] {m : ℕ}
    (Φ : DifferentialFrame R D m) {a : R} (ha : ¬ IsUnit a) (hne : a ≠ 0) (P : D) :
    P * Φ.coeff a ≠ 1 := by
  intro h
  obtain ⟨d, hd⟩ := Φ.exists_mem_orderLT P
  induction d with
  | zero =>
    have h2 := Φ.sub_nf_symbol_mem hd
    rw [DifferentialFrame.orderLT_zero, AddSubgroup.mem_bot, sub_eq_zero,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
        (Nat.le_zero.1 (Φ.symbol_isHomogeneous 0 P).totalDegree_le), Φ.nf_C] at h2
    rw [h2, ← map_mul, ← map_one Φ.coeff] at h
    exact ha (IsUnit.of_mul_eq_one_right _ (Φ.coeff_injective h))
  | succ d ih =>
    refine ih (Φ.mem_orderLT_of_symbol_eq_zero hd ?_)
    have h2 := Φ.symbol_mul hd (Φ.coeff_mem_orderLT a)
    rw [add_zero, h, Φ.symbol_eq_zero (Φ.orderLT_mono (by omega) Φ.one_mem_orderLT),
      show Φ.symbol 0 (Φ.coeff a) = MvPolynomial.C a by
        rw [← Φ.nf_C, Φ.symbol_nf (MvPolynomial.isHomogeneous_C _ a)]] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_right (by simpa using hne)

/-- An element killed by a power of `x` and by `x ∂`, where `∂ x = 1`, is zero. -/
theorem eq_zero_of_pow_and_coeff_mul_op {R D M : Type*} [CommRing R] [Ring D] {m : ℕ}
    [AddCommGroup M] [Module D M] (Φ : DifferentialFrame R D m) {x : R} {i : Fin m}
    (hx : ∀ j : ℕ, Φ.der i (x ^ (j + 1)) = (j + 1 : R) * x ^ j)
    (hu : ∀ j : ℕ, IsUnit (j + 1 : R)) {z : M} (hop : (Φ.coeff x * Φ.op i) • z = 0)
    {j : ℕ} (hj : Φ.coeff (x ^ j) • z = 0) : z = 0 := by
  induction j with
  | zero => simpa using hj
  | succ j ih =>
    refine ih ?_
    have hop' : Φ.coeff (x ^ (j + 1)) • Φ.op i • z = 0 := by
      rw [pow_succ, map_mul, mul_smul, ← mul_smul _ (Φ.op i), hop, smul_zero]
    have h := congrArg (· • z) (Φ.op_coeff i (x ^ (j + 1)))
    simp only [add_smul, mul_smul, hop', hj, smul_zero, zero_add, hx j, map_mul] at h
    exact ((hu j).map Φ.coeff).smul_eq_zero.1 h.symm

/-- A unit times the one derivation generates the left ideal of the derivations. -/
theorem span_singleton_mul_eq_span_range {D : Type*} [Ring D] {u : D} (hu : IsUnit u)
    (op : Fin 1 → D) : Submodule.span D {u * op 0} = Submodule.span D (Set.range op) := by
  rw [Set.range_unique]
  exact Submodule.span_singleton_smul_eq hu (op 0)

variable (k : Type u) [Field k]

/-- The functions on the affine line. -/
def lineFunctions : MvPolynomial (Fin 1) k ≃+* Γ((affineLineOver k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 1) k))).symm.commRingCatIsoToRingEquiv

theorem lineFunctions_C (c : k) :
    lineFunctions k (MvPolynomial.C c) = algebraMap k Γ((affineLineOver k).left, ⊤) c :=
  DifferentialOperatorSheafTests.germ_injective fun x =>
    (DifferentialOperatorSheafTests.germ_algebraMap c x).symm

theorem lineFunctions_X :
    lineFunctions k (MvPolynomial.X 0) = (affineLineCoordinate k).coord 0 :=
  rfl

variable [CharZero k]

/-- A cyclic module on the affine line whose generator is killed by `x ∂` has a characteristic
variety of dimension at most one. -/
theorem hasCharDimLE_one_of_coeff_mul_op {M : Type u} [AddCommGroup M]
    (hV : IsAffineOpen (⊤ : (affineLineOver k).left.Opens))
    [Module (differentialOperatorsOn (affineLineOver k) ⊤) M] {g : M}
    (hg : ((differentialFrameOn (affineLineOver k) hV (affineLineCoordinate k)).coeff
      ((affineLineCoordinate k).coord 0) *
        (differentialFrameOn (affineLineOver k) hV (affineLineCoordinate k)).op 0) • g = 0)
    (hs : Submodule.span (differentialOperatorsOn (affineLineOver k) ⊤) ({g} : Set M) = ⊤) :
    (differentialFrameOn (affineLineOver k) hV (affineLineCoordinate k)).HasCharDimLE M 1 := by
  classical
  let Φ := differentialFrameOn (affineLineOver k) hV (affineLineCoordinate k)
  let a := (affineLineCoordinate k).coord 0
  have hs' : Submodule.span (differentialOperatorsOn (affineLineOver k) ⊤)
      (({g} : Finset M) : Set M) = ⊤ := by rwa [Finset.coe_singleton]
  refine DifferentialFrame.hasCharDimLE_of_isGood
    (DifferentialFrame.spanFiltration_isGood (Φ := Φ) {g} hs') fun P hprime hP => ?_
  have ha : MvPolynomial.C a * MvPolynomial.X 0 ∈ P := by
    refine hP ?_
    convert mem_annihilator_spanFiltration_coeff_mul_op Φ hg hs using 4 <;> simp
  rcases hprime.mem_or_mem ha with ha | ha
  · let φ : MvPolynomial (Fin 1) k →+*
        MvPolynomial (Fin 1) Γ((affineLineOver k).left, ⊤) ⧸ P :=
      (Ideal.Quotient.mk P).comp (MvPolynomial.map (algebraMap k _))
    have hC : ∀ q : MvPolynomial (Fin 1) k, Ideal.Quotient.mk P
        (MvPolynomial.C (lineFunctions k q)) =
          φ (MvPolynomial.C (MvPolynomial.constantCoeff q)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        simp only [φ, MvPolynomial.constantCoeff_C, RingHom.comp_apply, MvPolynomial.map_C,
          lineFunctions_C]
      | add q r hq hr => simp only [map_add, hq, hr]
      | mul_X q i _ =>
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [map_mul, lineFunctions_X, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 ha,
          mul_zero, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero, map_zero]
    refine (ringKrullDim_le_of_surjective φ fun q => ?_).trans ?_
    · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction s using MvPolynomial.induction_on with
      | C b =>
        obtain ⟨r, rfl⟩ := (lineFunctions k).surjective b
        exact ⟨_, (hC r).symm⟩
      | add q r hq hr =>
        obtain ⟨u, hu⟩ := hq
        obtain ⟨v, hv⟩ := hr
        exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩
      | mul_X q i hq =>
        obtain ⟨u, hu⟩ := hq
        exact ⟨u * MvPolynomial.X i, by
          rw [map_mul, hu, map_mul]; simp [φ, MvPolynomial.map_X]⟩
    · rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
      simp
  · refine (ringKrullDim_le_of_surjective ((Ideal.Quotient.mk P).comp
      (MvPolynomial.C.comp (lineFunctions k).toRingHom)) fun q => ?_).trans ?_
    · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction s using MvPolynomial.induction_on with
      | C b =>
        obtain ⟨r, rfl⟩ := (lineFunctions k).surjective b
        exact ⟨r, rfl⟩
      | add q r hq hr =>
        obtain ⟨u, hu⟩ := hq
        obtain ⟨v, hv⟩ := hr
        exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩
      | mul_X q i _ =>
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ⟨0, by rw [map_zero, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 ha, mul_zero]⟩
    · rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
      simp

set_option maxHeartbeats 400000 in
/-- `∂` is not a left multiple of `x ∂`. -/
theorem mul_coeff_mul_op_ne_op (hV : IsAffineOpen (⊤ : (affineLineOver k).left.Opens))
    (P : differentialOperatorsOn (affineLineOver k) ⊤) :
    P * ((differentialFrameOn (affineLineOver k) hV (affineLineCoordinate k)).coeff
        ((affineLineCoordinate k).coord 0) *
      (differentialFrameOn (affineLineOver k) hV (affineLineCoordinate k)).op 0) ≠
      (differentialFrameOn (affineLineOver k) hV (affineLineCoordinate k)).op 0 := by
  intro h
  have : IsDomain Γ((affineLineOver k).left, ⊤) :=
    MulEquiv.isDomain _ (lineFunctions k).symm.toMulEquiv
  let Φ := differentialFrameOn (affineLineOver k) hV (affineLineCoordinate k)
  let a := (affineLineCoordinate k).coord 0
  have h1 : P * Φ.coeff a = 1 := by
    have h0 : (P * Φ.coeff a - 1) * Φ.op 0 = 0 := by
      rw [sub_mul, one_mul, mul_assoc, h, sub_self]
    obtain ⟨s, hs⟩ := Φ.nf.surjective (P * Φ.coeff a - 1)
    rw [← hs, ← Φ.nf_mul_X, AddEquiv.map_eq_zero_iff] at h0
    have : s = 0 := (mul_eq_zero.1 h0).resolve_right (MvPolynomial.X_ne_zero 0)
    rwa [this, map_zero, eq_comm, sub_eq_zero] at hs
  refine mul_coeff_ne_one Φ (fun hu => ?_) (fun h => (affineLineCoordinate k).basis.ne_zero 0
    (by rw [(affineLineCoordinate k).basis_apply,
      show (affineLineCoordinate k).coord 0 = 0 from h, map_zero])) P h1
  have hu' : IsUnit (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) :=
    (MulEquiv.isUnit_map (lineFunctions k)).1 hu
  simpa using hu'.map (MvPolynomial.eval fun _ => (0 : k))

/-- A global section of a quasi-coherent module on the affine line killed by `x ∂` that vanishes
off the origin is zero. -/
theorem eq_zero_of_coeff_mul_op
    {N : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k))}
    (hN : isQuasicoherentDModule _ N) (hV : IsAffineOpen (⊤ : (affineLineOver k).left.Opens))
    (z : dSections N ⊤)
    (hop : ((differentialFrameOn (affineLineOver k) hV (affineLineCoordinate k)).coeff
      ((affineLineCoordinate k).coord 0) *
        (differentialFrameOn (affineLineOver k) hV (affineLineCoordinate k)).op 0) • z = 0)
    (h0 : IsZeroOn N (puncturedLine k)) : z = 0 := by
  let c := affineLineCoordinate k
  let Φ := differentialFrameOn (affineLineOver k) hV c
  obtain ⟨j, hj⟩ := exists_pow_smul_eq_zero (M := N) hN hV (c.coord 0) z ((h0 _ le_rfl).elim _ _)
  rw [← coe_differentialFrameOn_coeff _ hV c] at hj
  refine eq_zero_of_pow_and_coeff_mul_op Φ (fun j => ?_) (fun j => ?_) hop hj
  · change c.deriv 0 (c.coord 0 ^ (j + 1)) = _
    rw [Derivation.leibniz_pow, c.deriv_coord, if_pos rfl, smul_eq_mul, mul_one,
      nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_succ]
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap k Γ((affineLineOver k).left, ⊤))]
    exact (Ne.isUnit (Nat.cast_ne_zero.2 j.succ_ne_zero)).map _

variable {ψ : SheafOfModules.unit (differentialOperatorSheaf (affineLineOver k)) ⟶
    SheafOfModules.unit (differentialOperatorSheaf (affineLineOver k))}
  (hT : IsAffineOpen (⊤ : (affineLineOver k).left.Opens))
  (hψ : ∀ (V : (affineLineOver k).left.Opens)
    (P : differentialOperatorsOn (affineLineOver k) V),
    (ψ.val.app (op V)).hom P = P * restrictOperators (affineLineOver k) (le_top : V ≤ ⊤)
      ((differentialFrameOn (affineLineOver k) hT (affineLineCoordinate k)).coeff
          ((affineLineCoordinate k).coord 0) *
        (differentialFrameOn (affineLineOver k) hT (affineLineCoordinate k)).op 0))

include hψ in
/-- `D/D x∂` is holonomic. -/
theorem isHolonomicDModule_shriek : IsHolonomicDModule (cokernel ψ) := by
  have := smooth_affineLineOver k
  have hM : isQuasicoherentDModule _ (cokernel ψ) :=
    isQuasicoherentDModule_cokernel ψ isQuasicoherentDModule_unit isQuasicoherentDModule_unit
  refine isHolonomicDModule_of_forall_exists ⟨hM, fun y => ⟨⊤, trivial, hT, ?_⟩⟩
    fun _ => ⟨⟨⊤, hT⟩, 1, affineLineCoordinate k, trivial, ?_⟩
  · exact Module.Finite.of_surjective (rightMulπ ψ ⊤)
      (app_surjective_of_epi hT (cokernel.π ψ) isQuasicoherentDModule_unit hM)
  · exact hasCharDimLE_one_of_coeff_mul_op k hT (smul_generator_rightMul hψ hT)
      (span_generator_rightMul hT)

include hψ in
/-- `D/D x∂` maps by zero only to quasi-coherent modules on the origin. -/
theorem eq_zero_shriek {N : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k))}
    (hN : isQuasicoherentDModule _ N) (hNW : IsZeroOn N (puncturedLine k))
    (g : cokernel ψ ⟶ N) : g = 0 :=
  have := smooth_affineLineOver k
  eq_zero_of_generator g (eq_zero_of_coeff_mul_op k hN hT _
    (((g.val.app (op ⊤)).hom.map_smul _ _).symm.trans
      ((congrArg _ (smul_generator_rightMul hψ hT)).trans (map_zero _))) hNW)

include hψ in
/-- `D/D x∂` is `O` on the punctured line. -/
theorem nonempty_equiv_shriek :
    Nonempty ((differentialOperatorsOn (affineLineOver k) (puncturedLine k) ⧸
        Submodule.span (differentialOperatorsOn (affineLineOver k) (puncturedLine k))
          (Set.range (differentialFrameOn (affineLineOver k) (hT.basicOpen _)
            (basicOpenCoordinates (affineLineOver k) hT ((affineLineCoordinate k).coord 0)
              (affineLineCoordinate k))).op))
      ≃ₗ[differentialOperatorsOn (affineLineOver k) (puncturedLine k)]
        dSections (cokernel ψ) (puncturedLine k)) := by
  have := smooth_affineLineOver k
  let X := affineLineOver k
  let c := affineLineCoordinate k
  have hW : IsAffineOpen (puncturedLine k) := hT.basicOpen _
  have hu : IsUnit ((differentialFrameBasicOpen X hT (c.coord 0) c).coeff
      (restrictSections X (X.left.basicOpen_le (c.coord 0)) (c.coord 0))) :=
    (X.left.toRingedSpace.isUnit_res_basicOpen (c.coord 0)).map _
  have hres : restrictOperators X (le_top : puncturedLine k ≤ ⊤)
      ((differentialFrameOn X hT c).coeff (c.coord 0) * (differentialFrameOn X hT c).op 0) =
      (differentialFrameBasicOpen X hT (c.coord 0) c).coeff
          (restrictSections X (X.left.basicOpen_le (c.coord 0)) (c.coord 0)) *
        (differentialFrameBasicOpen X hT (c.coord 0) c).op 0 :=
    (map_mul _ _ _).trans (congrArg₂ (· * ·) (restrictOperators_coeff X hT (c.coord 0) c _)
      (restrictOperators_op X hT (c.coord 0) c 0))
  have hker := ker_cokernel_π_rightMul hψ hW
  have heq := hker.trans ((congrArg (fun R => Submodule.span
    (differentialOperatorsOn X (puncturedLine k)) ({R} : Set _)) hres).trans
      (span_singleton_mul_eq_span_range hu _))
  exact ⟨(Submodule.quotEquivOfEq _ _ heq.symm).trans
    ((rightMulπ ψ (puncturedLine k)).quotKerEquivOfSurjective
      (app_surjective_of_epi hW (cokernel.π ψ) isQuasicoherentDModule_unit
        (isQuasicoherentDModule_cokernel ψ isQuasicoherentDModule_unit
          isQuasicoherentDModule_unit)))⟩

include hψ in
/-- `D/Dx`, which lives on the origin, maps non-trivially to `D/D x∂`. -/
theorem exists_ne_zero_map_shriek :
    ∃ N, isQuasicoherentDModule _ N ∧ IsZeroOn N (puncturedLine k) ∧
      ∃ f : N ⟶ cokernel ψ, f ≠ 0 := by
  have := smooth_affineLineOver k
  let X := affineLineOver k
  let x := (affineLineCoordinate k).coord 0
  obtain ⟨ψx, hψx⟩ := exists_rightMul hT
    ((differentialFrameOn X hT (affineLineCoordinate k)).coeff x)
  obtain ⟨ψd, hψd⟩ := exists_rightMul hT
    ((differentialFrameOn X hT (affineLineCoordinate k)).op 0)
  have hcomp : ψx ≫ ψd = ψ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun ⟨V⟩ =>
    ModuleCat.hom_ext (LinearMap.ext fun P => by
      change (ψd.val.app (op V)).hom ((ψx.val.app (op V)).hom P) = (ψ.val.app (op V)).hom P
      refine (congrArg (ψd.val.app (op V)).hom (hψx V P)).trans ((hψd V _).trans
        (Eq.trans ?_ (hψ V P).symm))
      exact (mul_assoc (show differentialOperatorsOn X V from P) _ _).trans
        (congrArg ((show differentialOperatorsOn X V from P) * ·) (map_mul _ _ _).symm)))
  have hw : ψx ≫ ψd ≫ cokernel.π ψ = 0 := by
    rw [← Category.assoc, hcomp, cokernel.condition]
  refine ⟨cokernel ψx, isQuasicoherentDModule_cokernel ψx isQuasicoherentDModule_unit
      isQuasicoherentDModule_unit, isZeroOn_cokernel_rightMul hψx fun V hV => ?_,
    cokernel.desc ψx (ψd ≫ cokernel.π ψ) hw, fun h0 => ?_⟩
  · rw [coe_differentialFrameOn_coeff, restrictOperators_mulOn]
    refine IsUnit.map _ ?_
    rw [← restrictSections_restrictSections X (X.left.basicOpen_le x) hV x]
    exact (X.left.toRingedSpace.isUnit_res_basicOpen x).map _
  · have h1 : ψd ≫ cokernel.π ψ = 0 := by
      rw [← cokernel.π_desc ψx (ψd ≫ cokernel.π ψ) hw, h0, comp_zero]
    have h2 : rightMulπ ψ ⊤
        ((ψd.val.app (op ⊤)).hom (1 : differentialOperatorsOn X ⊤)) = 0 :=
      congr(($h1).val.app (op ⊤) (1 : differentialOperatorsOn X ⊤))
    rw [hψd, one_mul, ← LinearMap.mem_ker, ker_cokernel_π_rightMul hψ hT,
      Submodule.mem_span_singleton] at h2
    obtain ⟨P, hP⟩ := h2
    exact mul_coeff_mul_op_ne_op k hT P hP

omit hT hψ in
/-- On the affine line there is a holonomic module that is `O` on the punctured line, has no
non-zero map to a quasi-coherent module on the origin, and receives one from such a module. -/
theorem exists_puncturedLineShriek :
    ∃ M : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)),
      IsHolonomicDModule M ∧
        (∀ N, isQuasicoherentDModule _ N → IsZeroOn N (puncturedLine k) →
          ∀ g : M ⟶ N, g = 0) ∧
        (∃ (hW : IsAffineOpen (puncturedLine k))
          (c : CoordinateSystem k Γ((affineLineOver k).left, puncturedLine k) (Fin 1)),
          Nonempty ((differentialOperatorsOn (affineLineOver k) (puncturedLine k) ⧸
              Submodule.span (differentialOperatorsOn (affineLineOver k) (puncturedLine k))
                (Set.range (differentialFrameOn (affineLineOver k) hW c).op))
            ≃ₗ[differentialOperatorsOn (affineLineOver k) (puncturedLine k)]
              dSections M (puncturedLine k))) ∧
        ∃ N, isQuasicoherentDModule _ N ∧ IsZeroOn N (puncturedLine k) ∧ ∃ f : N ⟶ M, f ≠ 0 := by
  have := smooth_affineLineOver k
  have : IsAffine (affineLineOver k).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))
  obtain ⟨ψ, hψ⟩ := exists_rightMul (isAffineOpen_top (affineLineOver k).left)
    ((differentialFrameOn (affineLineOver k) (isAffineOpen_top _) (affineLineCoordinate k)).coeff
        ((affineLineCoordinate k).coord 0) *
      (differentialFrameOn (affineLineOver k) (isAffineOpen_top _) (affineLineCoordinate k)).op 0)
  exact ⟨cokernel ψ, isHolonomicDModule_shriek k _ hψ,
    fun N hN hNW g => eq_zero_shriek k _ hψ hN hNW g,
    ⟨_, _, nonempty_equiv_shriek k _ hψ⟩, exists_ne_zero_map_shriek k _ hψ⟩

end ClassicalLanglands

end
