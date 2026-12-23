import Canon.HigherFusion.FusionTwo.Supercohomology
import Canon.HigherFusion.FusionTwo.Supergroup.Sanity
import Canon.Lemmas.CliffordAlgebra.Supercentre
import Canon.Lemmas.Manifold.StandardFrame
import Canon.Manifold.Models.FlatSpinFrame
import Canon.Topology.VectorBundle.StringStructure.Sanity

/-!
# Tests for twisted equivariant supercohomology in degree four

The symmetry group of fermion parity alone is `Spin(6)`; that of the point is `Spin(6)/±1`, which
the rotation identifies with the special orthogonal group.  The group of fermion parity alone is
trivial, the reduced group of the point is trivial, and pullback is functorial: along an
isomorphism it is bijective, and along the inversion of `(ℤ/4, 2)` it is an involution.
-/

namespace HigherFusion.FiniteSupergroup

open InnerProductSpace CliffordAlgebra

/-- In the symmetry group `(-1, 1)` is the class of `(1, ε)`: spin `-1` is fermion parity. -/
theorem mk_spinSign (S : FiniteSupergroup.{0}) :
    (QuotientGroup.mk (spinSign, (1 : S.carrier)) : S.SymmetryGroup) =
      QuotientGroup.mk (1, S.parity) := by
  rw [QuotientGroup.eq, signSubgroup, Subgroup.mem_zpowers_iff]
  refine ⟨1, ?_⟩
  rw [zpow_one]
  refine Prod.ext ?_ ?_
  · show spinSign = spinSign⁻¹ * 1
    rw [mul_one]
    exact (inv_eq_of_mul_eq_one_right (Subtype.ext (neg_mul_neg 1 1 |>.trans (one_mul 1)))).symm
  · show S.parity = (1 : S.carrier)⁻¹ * S.parity
    rw [inv_one, one_mul]

/-- The element `-1` of the spin group is not the unit. -/
theorem spinSign_ne_one : spinSign ≠ 1 :=
  spinNegOne_ne_one _

/-- The subgroup divided out has the two elements `1` and `(-1, ε)`. -/
theorem eq_one_or_eq_of_mem_signSubgroup (S : FiniteSupergroup.{0})
    {x : spin (EuclideanSpace ℝ (Fin 6)) × S.carrier} (hx : x ∈ S.signSubgroup) :
    x = 1 ∨ x = (spinSign, S.parity) := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have hs : spinSign * spinSign = 1 := Subtype.ext (neg_mul_neg 1 1 |>.trans (one_mul 1))
  have h2 : S.signElement * S.signElement = 1 := Prod.ext hs S.parity_mul_self
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact Or.inl (by rw [← two_mul, zpow_mul, zpow_two, h2, one_zpow])
  · exact Or.inr (by rw [zpow_add, zpow_mul, zpow_two, h2, one_zpow, one_mul, zpow_one]; rfl)

/-- The rotation of the symmetry group hits every special orthogonal matrix. -/
theorem exists_symmetryRotation_eq (S : FiniteSupergroup.{0})
    (A : Matrix (Fin 6) (Fin 6) ℝ) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 6) ℝ) :
    ∃ h, (S.symmetryRotation h : Matrix (Fin 6) (Fin 6) ℝ) = A := by
  obtain ⟨g, hg⟩ := exists_spinAd_eq_matrix A hA
  exact ⟨QuotientGroup.mk (g, 1), Matrix.ext hg⟩

/-- The internal symmetries: `G` is in the kernel of the rotation, and `g ↦ [1, g]` is
injective. -/
theorem internal_injective (S : FiniteSupergroup.{0}) :
    (∀ g : S.carrier,
      S.symmetryRotation (QuotientGroup.mk (1, g) : S.SymmetryGroup) = 1) ∧
      Function.Injective fun g : S.carrier =>
        (QuotientGroup.mk (1, g) : S.SymmetryGroup) := by
  refine ⟨fun g => map_one spinRotation, fun a b h => ?_⟩
  rcases eq_one_or_eq_of_mem_signSubgroup S (QuotientGroup.eq.1 h) with h1 | h1
  · exact inv_mul_eq_one.1 (congrArg Prod.snd h1)
  · have h2 : (1 : spin (EuclideanSpace ℝ (Fin 6)))⁻¹ * 1 = spinSign := congrArg Prod.fst h1
    rw [inv_one, one_mul] at h2
    exact absurd h2.symm spinSign_ne_one

/-- Multiplying the spin component by `-1` is multiplying the other component by `ε`. -/
theorem mk_mul_spinSign (S : FiniteSupergroup.{0}) (x : spin (EuclideanSpace ℝ (Fin 6))) :
    (QuotientGroup.mk (x * spinSign, (1 : S.carrier)) : S.SymmetryGroup) =
      QuotientGroup.mk (x, S.parity) := by
  have h := congrArg (fun z => (QuotientGroup.mk (x, (1 : S.carrier)) : S.SymmetryGroup) * z)
    (mk_spinSign S)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul] at h
  rwa [Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_one] at h

/-- The symmetry group of fermion parity alone is `Spin(6)`. -/
theorem bijective_spin_to_fermionParity :
    Function.Bijective fun x : spin (EuclideanSpace ℝ (Fin 6)) =>
      (QuotientGroup.mk (x, (1 : ℤˣ)) : fermionParity.SymmetryGroup) := by
  constructor
  · intro a b h
    rcases eq_one_or_eq_of_mem_signSubgroup fermionParity (QuotientGroup.eq.1 h) with h1 | h1
    · exact inv_mul_eq_one.1 (congrArg Prod.fst h1)
    · exact absurd (congrArg Prod.snd h1) (show ((1 : ℤˣ)⁻¹ * 1) ≠ -1 by decide)
  · intro h
    induction h using QuotientGroup.induction_on with
    | _ p =>
      obtain ⟨x, u⟩ := p
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨x, rfl⟩
      · exact ⟨x * spinSign, mk_mul_spinSign fermionParity x⟩

/-- When `ε = 1` the spin sign dies: the symmetry group is `Spin(6)/±1 × G`. -/
theorem mk_spinSign_of_parity_eq_one (S : FiniteSupergroup.{0}) (h : S.parity = 1) :
    (QuotientGroup.mk (spinSign, (1 : S.carrier)) : S.SymmetryGroup) = 1 :=
  (mk_spinSign S).trans (by rw [h]; rfl)

/-- An element of `Spin(6)` that fixes every vector is `1` or `-1`. -/
theorem eq_one_or_spinSign_of_spinRotation_eq_one (x : spin (EuclideanSpace ℝ (Fin 6)))
    (hx : spinRotation x = 1) : x = 1 ∨ x = spinSign := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let V := EuclideanSpace ℝ (Fin 6)
  have hAd : ∀ v : V, spinAd x v = v := by
    have hb : spinAd x = LinearMap.id := by
      refine (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis.ext fun j => ?_
      ext i
      have := congrFun (congrFun (congrArg Subtype.val hx) i) j
      simpa [spinRotation, Matrix.one_apply] using this
    intro v; rw [hb]; rfl
  have hcomm : ∀ v : V, Commute (↑x.1 : CliffordAlgebra (negNormSq V)) (ι _ v) := fun v => by
    have h := ι_spinAd_eq_conj x v
    rw [hAd] at h
    have := congrArg (· * (↑x.1 : CliffordAlgebra (negNormSq V))) h
    simp only [mul_assoc, Units.inv_mul, mul_one] at this
    exact this.symm
  have heven : involute (↑x.1 : CliffordAlgebra (negNormSq V)) = ↑x.1 :=
    involute_eq_of_mem_even
      (((mem_spin_iff_mem_pin_even x.1).1 x.2).2)
  let e : (Fin 6 → ℝ) ≃ₗ[ℝ] V := (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)).symm
  let Q : QuadraticForm ℝ (Fin 6 → ℝ) := (negNormSq V).comp e.toLinearMap
  let φ : CliffordAlgebra Q ≃ₐ[ℝ] CliffordAlgebra (negNormSq V) :=
    equivOfIsometry ⟨e, fun _ => rfl⟩
  have hcontract : ∀ j : Fin 6, contractLeft (LinearMap.proj j : Module.Dual ℝ (Fin 6 → ℝ))
      (φ.symm ↑x.1) = 0 := fun j => by
    have hz : contractLeft (QuadraticMap.polarBilin Q (Pi.single j 1)) (φ.symm ↑x.1) = 0 := by
      rw [← ι_mul_sub_involute_mul_ι]
      apply φ.injective
      have hinv : φ (involute (φ.symm ↑x.1)) = ↑x.1 := by
        have h : (φ.toAlgHom.comp involute) = involute.comp φ.toAlgHom :=
          CliffordAlgebra.hom_ext (LinearMap.ext fun m => by simp [φ])
        have h' := AlgHom.congr_fun h (φ.symm ↑x.1)
        simpa [heven] using h'
      simp only [map_sub, map_mul, map_zero, AlgEquiv.apply_symm_apply, hinv]
      rw [show φ (ι Q (Pi.single j 1)) = ι (negNormSq V) (e (Pi.single j 1)) by simp [φ]; rfl,
        (hcomm _).eq, sub_self]
    have hpol : QuadraticMap.polarBilin Q (Pi.single j 1) =
        (-2 : ℝ) • (LinearMap.proj j : Module.Dual ℝ (Fin 6 → ℝ)) := by
      ext i
      have hp : ∀ a b : Fin 6 → ℝ, QuadraticMap.polar Q a b = -2 * inner ℝ (e a) (e b) := by
        intro a b
        simp only [QuadraticMap.polar, Q, QuadraticMap.comp_apply, negNormSq,
          neg_apply, LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply,
          LinearEquiv.coe_coe, map_add, LinearMap.add_apply]
        rw [real_inner_comm (e a) (e b)]
        ring
      have hin : ∀ k : Fin 6, inner ℝ (e (Pi.single j 1)) (e (Pi.single k 1)) =
          if j = k then (1 : ℝ) else 0 := fun k => by
        rw [show e (Pi.single j 1) = EuclideanSpace.basisFun (Fin 6) ℝ j by
            rw [EuclideanSpace.basisFun_apply]; rfl,
          show e (Pi.single k 1) = EuclideanSpace.basisFun (Fin 6) ℝ k by
            rw [EuclideanSpace.basisFun_apply]; rfl]
        exact orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 6) ℝ).orthonormal j k
      simp [hp, hin, Pi.single_apply]
      by_cases h : j = i <;> simp [h]
    rw [hpol, map_smul, LinearMap.smul_apply] at hz
    exact (smul_eq_zero.1 hz).resolve_left (by norm_num)
  obtain ⟨c, hc⟩ := mem_range_algebraMap_of_contractLeft_eq_zero Q _ hcontract
  have hc' : (↑x.1 : CliffordAlgebra (negNormSq V)) = algebraMap ℝ _ c := by
    have := congrArg φ hc
    rw [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rcases eq_one_or_neg_one_of_algebraMap_mem_spin x.1 x.2 c hc' with rfl | rfl
  · exact Or.inl (Subtype.ext (Units.ext (by rw [hc', map_one]; rfl)))
  · exact Or.inr (Subtype.ext (Units.ext (by rw [hc']; simp [spinSign])))

/-- For a supergroup with one element the rotation of the symmetry group is injective: the
symmetry group is `SO(6)`. -/
theorem injective_symmetryRotation (S : FiniteSupergroup.{0}) [Subsingleton S.carrier] :
    Function.Injective S.symmetryRotation := by
  refine (injective_iff_map_eq_one S.symmetryRotation.toMonoidHom).2 fun h => ?_
  induction h using QuotientGroup.induction_on with
  | _ p =>
    obtain ⟨x, u⟩ := p
    intro hx
    obtain rfl : u = 1 := Subsingleton.elim _ _
    rcases eq_one_or_spinSign_of_spinRotation_eq_one x hx with rfl | rfl
    · rfl
    · exact mk_spinSign_of_parity_eq_one S (Subsingleton.elim _ _)

/-- For the point the symmetry group is `SO(6)`: the rotation is injective. -/
theorem injective_symmetryRotation_point : Function.Injective point.symmetryRotation :=
  haveI : Subsingleton point.carrier := inferInstanceAs (Subsingleton Unit)
  injective_symmetryRotation point

/-- The rotation of the symmetry group has determinant one. -/
theorem det_symmetryRotation (S : FiniteSupergroup.{0}) (h : S.SymmetryGroup) :
    (S.symmetryRotation h : Matrix (Fin 6) (Fin 6) ℝ).det = 1 := by
  induction h using QuotientGroup.induction_on with
  | _ p =>
    obtain ⟨x, u⟩ := p
    have hm : (S.symmetryRotation (QuotientGroup.mk (x, u)) : Matrix (Fin 6) (Fin 6) ℝ) =
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis (spinAd x) := by
      ext i j
      simp [LinearMap.toMatrix_apply]
      rfl
    rw [hm, LinearMap.det_toMatrix, det_spinAd]

/-- When `ε = 1` a symmetry is exactly a rotation and an element of `G`: the symmetry group is
`SO(6) × G`, so the structures are orientations with a map to `BG`, as for an untwisted action. -/
theorem existsUnique_of_parity_eq_one (S : FiniteSupergroup.{0}) (h : S.parity = 1)
    (A : Matrix (Fin 6) (Fin 6) ℝ) (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 6) ℝ)
    (g : S.carrier) :
    ∃! q : S.SymmetryGroup, (S.symmetryRotation q : Matrix (Fin 6) (Fin 6) ℝ) = A ∧
      ∃ x, q = QuotientGroup.mk (x, g) := by
  obtain ⟨x, hx⟩ := exists_spinAd_eq_matrix A hA
  refine ⟨QuotientGroup.mk (x, g), ⟨Matrix.ext hx, x, rfl⟩, ?_⟩
  rintro q ⟨hq, y, rfl⟩
  have hy : spinRotation y = spinRotation x :=
    Subtype.ext (hq.trans (Matrix.ext hx).symm)
  have hk : spinRotation (x⁻¹ * y) = 1 := by
    rw [map_mul, hy, ← map_mul, inv_mul_cancel, map_one]
  have hz : y = x * (x⁻¹ * y) := (mul_inv_cancel_left x y).symm
  rcases eq_one_or_spinSign_of_spinRotation_eq_one _ hk with he | he <;> rw [he] at hz
  · rw [hz, mul_one]
  · refine QuotientGroup.eq.2 ?_
    rw [hz, signSubgroup, Subgroup.mem_zpowers_iff]
    refine ⟨-1, ?_⟩
    rw [zpow_neg_one]
    refine Prod.ext ?_ ?_
    · show spinSign⁻¹ = (x * spinSign)⁻¹ * x
      rw [mul_inv_rev, inv_mul_cancel_right]
    · show S.parity⁻¹ = g⁻¹ * g
      rw [inv_mul_cancel, h, inv_one]

end HigherFusion.FiniteSupergroup

namespace HigherFusion

open FiniteSupergroup

/-- The identity of a supergroup acts as the identity on `π₄`. -/
theorem bordismMap_id (S : FiniteSupergroup.{0}) :
    Hom.bordismMap (⟨MonoidHom.id _, rfl⟩ : Hom S S) = MonoidHom.id _ := by
  have hjoin : ∀ p : MilnorJoin S.SymmetryGroup,
      MilnorJoin.mapFun (Hom.symmetryMap (⟨MonoidHom.id _, rfl⟩ : Hom S S)) p = p := by
    intro p
    have h : Hom.symmetryMap (⟨MonoidHom.id _, rfl⟩ : Hom S S) =
        MonoidHom.id S.SymmetryGroup :=
      MonoidHom.ext fun h => by induction h using QuotientGroup.induction_on; rfl
    rw [h]
    exact MilnorJoin.mapFun_id p
  exact (congrArg (SequentialSpectrum.Hom.homotopyGroupMap · 4)
    (spectrumMap_id _ _ _ hjoin true)).trans (homotopyGroupMap_id _ 4)

/-- A class is a character that is trivial on spin bordism. -/
theorem mem_twistedSupercohomologyFour_iff (S : FiniteSupergroup.{0})
    (χ : S.bordismFour →* ℂˣ) :
    χ ∈ twistedSupercohomologyFour S ↔
      ∀ x : fermionParity.bordismFour, χ (Hom.bordismMap S.ofFermionParity x) = 1 :=
  ⟨fun h x => DFunLike.congr_fun h x, fun h => MonoidHom.ext h⟩

/-- The group of fermion parity alone is trivial: its classes, being trivial on spin bordism, are
trivial on all of its `π₄`. -/
theorem subsingleton_fermionParity : Subsingleton (twistedSupercohomologyFour fermionParity) := by
  have h : ∀ χ : twistedSupercohomologyFour fermionParity, χ = 1 := by
    intro χ
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    have hx := (mem_twistedSupercohomologyFour_iff _ χ.1).1 χ.2 x
    rwa [← Hom.eq_ofFermionParity (⟨MonoidHom.id _, rfl⟩ : Hom fermionParity fermionParity),
      bordismMap_id, MonoidHom.id_apply] at hx
  exact ⟨fun a b => (h a).trans (h b).symm⟩

/-- Pulling back along the identity changes no class. -/
theorem pullback_id (S : FiniteSupergroup.{0}) (χ : twistedSupercohomologyFour S) :
    twistedSupercohomologyFour.pullback (⟨MonoidHom.id _, rfl⟩ : Hom S S) χ = χ := by
  refine Subtype.ext ?_
  rw [twistedSupercohomologyFour.coe_pullback, bordismMap_id, MonoidHom.comp_id]

/-- The reduced group of the point is trivial. -/
theorem subsingleton_reduced_point : Subsingleton (SupercohomologyFourModPoint point) := by
  refine ⟨fun a b => ?_⟩
  induction a using QuotientGroup.induction_on with
  | _ a =>
    induction b using QuotientGroup.induction_on with
    | _ b =>
      refine QuotientGroup.eq.2 ?_
      refine MonoidHom.mem_range.2 ⟨a⁻¹ * b, ?_⟩
      show twistedSupercohomologyFour.pullback point.toPoint (a⁻¹ * b) = a⁻¹ * b
      rw [show point.toPoint = (⟨MonoidHom.id _, rfl⟩ : Hom point point) from
        Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim (α := Unit) _ _), pullback_id]

/-- The reduced group of fermion parity alone is trivial. -/
theorem subsingleton_reduced_fermionParity :
    Subsingleton (SupercohomologyFourModPoint fermionParity) := by
  refine @Function.Surjective.subsingleton _ _ QuotientGroup.mk subsingleton_fermionParity
    QuotientGroup.mk_surjective

/-- The pullback of reduced classes is induced by that of classes. -/
theorem reduced_pullback_mk {S T : FiniteSupergroup.{0}} (f : Hom S T)
    (χ : twistedSupercohomologyFour T) :
    SupercohomologyFourModPoint.pullback f (QuotientGroup.mk χ) =
      QuotientGroup.mk (twistedSupercohomologyFour.pullback f χ) :=
  rfl

/-- Pulling back reduced classes along the identity changes none. -/
theorem reduced_pullback_id (S : FiniteSupergroup.{0}) (x : SupercohomologyFourModPoint S) :
    SupercohomologyFourModPoint.pullback (⟨MonoidHom.id _, rfl⟩ : Hom S S) x = x := by
  induction x using QuotientGroup.induction_on with
  | _ χ => exact (reduced_pullback_mk _ χ).trans (congrArg QuotientGroup.mk (pullback_id S χ))

/-- An isomorphism of supergroups identifies the reduced groups. -/
theorem bijective_reduced_pullback {S T : FiniteSupergroup.{0}} (e : Iso S T) :
    Function.Bijective (SupercohomologyFourModPoint.pullback e.toHom) := by
  have key : ∀ {A B : FiniteSupergroup.{0}} (u : Iso A B) (x : SupercohomologyFourModPoint A),
      SupercohomologyFourModPoint.pullback u.toHom
        (SupercohomologyFourModPoint.pullback (Iso.symm u).toHom x) = x := by
    intro A B u x
    induction x using QuotientGroup.induction_on with
    | _ χ =>
      refine congrArg (QuotientGroup.mk (s := _)) (?_ :
        twistedSupercohomologyFour.pullback u.toHom
          (twistedSupercohomologyFour.pullback (Iso.symm u).toHom χ) = χ)
      rw [← twistedSupercohomologyFour.pullback_comp,
        show Hom.comp (Iso.symm u).toHom u.toHom = (⟨MonoidHom.id _, rfl⟩ : Hom A A) from
          Subtype.ext (MonoidHom.ext fun g => u.1.symm_apply_apply g), pullback_id]
  have hs : Iso.symm (Iso.symm e) = e := Subtype.ext (MulEquiv.symm_symm _)
  refine ⟨fun a b h => ?_, fun x => ⟨_, key e x⟩⟩
  have h2 := congrArg (SupercohomologyFourModPoint.pullback (Iso.symm e).toHom) h
  have ka := key (Iso.symm e) a
  have kb := key (Iso.symm e) b
  rw [hs] at ka kb
  rwa [ka, kb] at h2

/-- With `ε = 1` the reduced group is the part that vanishes on the point: every class is a
pulled back one times one that restricts trivially, and only the trivial class is both. -/
theorem split_of_parity_eq_one (S : FiniteSupergroup.{0}) (s : Hom point S)
    (χ : twistedSupercohomologyFour S) :
    (∃ (c : twistedSupercohomologyFour point) (r : twistedSupercohomologyFour S),
      twistedSupercohomologyFour.pullback s r = 1 ∧
        χ = twistedSupercohomologyFour.pullback S.toPoint c * r) ∧
      (twistedSupercohomologyFour.pullback s χ = 1 →
        χ ∈ (twistedSupercohomologyFour.pullback S.toPoint).range → χ = 1) := by
  have hs : Hom.comp S.toPoint s = (⟨MonoidHom.id _, rfl⟩ : Hom point point) :=
    Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim (α := Unit) _ _)
  have sect : ∀ c, twistedSupercohomologyFour.pullback s
      (twistedSupercohomologyFour.pullback S.toPoint c) = c := fun c => by
    rw [← twistedSupercohomologyFour.pullback_comp, hs, pullback_id]
  refine ⟨⟨twistedSupercohomologyFour.pullback s χ,
    (twistedSupercohomologyFour.pullback S.toPoint
      (twistedSupercohomologyFour.pullback s χ))⁻¹ * χ, ?_, ?_⟩, ?_⟩
  · rw [map_mul, map_inv, sect, inv_mul_cancel]
  · rw [mul_inv_cancel_left]
  · intro h1 h2
    obtain ⟨c, rfl⟩ := MonoidHom.mem_range.1 h2
    rw [sect] at h1
    rw [h1, map_one]

end HigherFusion

namespace HigherFusion

/-- The character of `ℤ` with value `-1` at `1`. -/
noncomputable def signCharacter : Multiplicative ℤ →* ℂˣ :=
  zpowersHom ℂˣ (-1)

/-- The sign character is not trivial. -/
theorem signCharacter_ne_one : signCharacter ≠ 1 := by
  intro h
  have h1 : (-1 : ℂˣ) = 1 := by
    simpa [signCharacter] using DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ))
  norm_num at h1

/-- A surjection leaves no character: no class when spin bordism exhausts the twisted one. -/
theorem charactersTrivialOn_of_surjective {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B)
    (hf : Function.Surjective f) : charactersTrivialOn f = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun χ hχ => MonoidHom.ext fun b => ?_
  obtain ⟨a, rfl⟩ := hf b
  exact DFunLike.congr_fun hχ a

/-- The characters of `ℤ` trivial on `16 ℤ` are those with a sixteenth root of unity at `1`: the
shape of the group of the point, where spin signatures are the multiples of `16`. -/
theorem mem_charactersTrivialOn_zpow_sixteen (χ : Multiplicative ℤ →* ℂˣ) :
    χ ∈ charactersTrivialOn (zpowGroupHom (α := Multiplicative ℤ) 16) ↔
      χ (Multiplicative.ofAdd 1) ^ 16 = 1 := by
  have h16 : ∀ x : Multiplicative ℤ,
      χ (zpowGroupHom (α := Multiplicative ℤ) 16 x) = χ x ^ 16 := by
    intro x
    rw [zpowGroupHom_apply, map_zpow]
    exact zpow_natCast (χ x) 16
  refine ⟨fun h => (h16 _).symm.trans (DFunLike.congr_fun h _), fun h => ?_⟩
  refine MonoidHom.ext_mint (?_ : χ _ = 1)
  rw [h16]
  exact h

/-- There is a class of that shape. -/
theorem signCharacter_mem_zpow_sixteen :
    signCharacter ∈ charactersTrivialOn (zpowGroupHom (α := Multiplicative ℤ) 16) := by
  rw [mem_charactersTrivialOn_zpow_sixteen]
  refine Units.ext ?_
  simp [signCharacter]
  norm_num

/-- Restriction along the identity is the identity. -/
theorem restrict_id {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B)
    (χ : charactersTrivialOn f) :
    charactersTrivialOn.restrict (MonoidHom.id B) (MonoidHom.id_comp f) χ = χ :=
  Subtype.ext (MonoidHom.comp_id _)

/-- Along the identity every character is pulled back, as for the point. -/
theorem pulledBack_id {A B : Type} [CommGroup A] [CommGroup B] (f : A →* B) :
    charactersTrivialOn.pulledBack (MonoidHom.id B) (MonoidHom.id_comp f) = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun χ => MonoidHom.mem_range.2 ⟨χ, restrict_id f χ⟩

/-- The map of quotients induced by an identity is injective. -/
theorem injective_cokernelMap_id {A B B' : Type} [CommGroup A] [CommGroup B] [CommGroup B']
    {f : A →* B} {f' : A →* B'} {g : B →* B'} (h : g.comp f = f') :
    Function.Injective (charactersTrivialOn.cokernelMap (h := h) (h₁ := h) (MonoidHom.id B)
      (MonoidHom.id_comp f) (MonoidHom.comp_id g)) := by
  have hid : ∀ x, charactersTrivialOn.cokernelMap (h := h) (h₁ := h) (MonoidHom.id B)
      (MonoidHom.id_comp f) (MonoidHom.comp_id g) x = x := by
    intro x
    induction x using QuotientGroup.induction_on with
    | _ χ => exact congrArg QuotientGroup.mk (restrict_id f χ)
  exact fun a b hab => (hid a).symm.trans (hab.trans (hid b))

/-- A homomorphism of supergroups acts on the internal symmetries as itself. -/
theorem symmetryMap_mk {S T : FiniteSupergroup.{0}} (f : FiniteSupergroup.Hom S T)
    (g : S.carrier) :
    FiniteSupergroup.Hom.symmetryMap f (QuotientGroup.mk (1, g)) = QuotientGroup.mk (1, f.1 g) :=
  rfl

/-- When fermion parity splits off, `G_f = G × ℤ/2`, a class is the same as a character of the
reduced twisted bordism, the kernel of the map to spin bordism. -/
theorem bijective_restrict_ker {S : FiniteSupergroup.{0}}
    (r : FiniteSupergroup.Hom S FiniteSupergroup.fermionParity) :
    Function.Bijective fun χ : twistedSupercohomologyFour S =>
      χ.1.comp (FiniteSupergroup.Hom.bordismMap r).ker.subtype := by
  let i := FiniteSupergroup.Hom.bordismMap S.ofFermionParity
  let p := FiniteSupergroup.Hom.bordismMap r
  have hpi : ∀ x, p (i x) = x := fun x => by
    have h : FiniteSupergroup.Hom.bordismMap FiniteSupergroup.fermionParity.ofFermionParity =
        MonoidHom.id _ := by
      rw [← FiniteSupergroup.Hom.eq_ofFermionParity
        (⟨MonoidHom.id _, rfl⟩ : FiniteSupergroup.Hom FiniteSupergroup.fermionParity _),
        bordismMap_id]
    exact DFunLike.congr_fun ((bordismMap_comp_ofFermionParity r).trans h) x
  let q : S.bordismFour →* p.ker :=
    { toFun := fun y => ⟨y * (i (p y))⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hpi,
        mul_inv_cancel]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        simp only [map_mul, mul_inv_rev, Subgroup.coe_mul]
        ac_rfl) }
  refine ⟨fun a b hab => Subtype.ext (MonoidHom.ext fun y => ?_), fun c => ⟨⟨c.comp q, ?_⟩, ?_⟩⟩
  · have h := DFunLike.congr_fun hab (q y)
    simpa [q, i, (mem_twistedSupercohomologyFour_iff S a.1).1 a.2,
      (mem_twistedSupercohomologyFour_iff S b.1).1 b.2] using h
  · refine (mem_twistedSupercohomologyFour_iff S _).2 fun x => ?_
    have hq : q (i x) = 1 := Subtype.ext (by simp [q, hpi])
    show c (q (i x)) = 1
    rw [hq, map_one]
  · refine MonoidHom.ext fun k => ?_
    have hk : q k.1 = k := Subtype.ext (by simp [q, show p k.1 = 1 from k.2])
    exact congrArg c hk

/-- A square root of `ε` squares to the spin sign in the symmetry group. -/
theorem mk_mul_self_of_mul_self_eq_parity (S : FiniteSupergroup.{0}) (g : S.carrier)
    (hg : g * g = S.parity) :
    (QuotientGroup.mk (1, g) : S.SymmetryGroup) * QuotientGroup.mk (1, g) =
      QuotientGroup.mk (FiniteSupergroup.spinSign, (1 : S.carrier)) :=
  ((QuotientGroup.mk_mul _ _ _).symm.trans
    (congrArg QuotientGroup.mk (Prod.ext (one_mul _) hg))).trans
    (FiniteSupergroup.mk_spinSign S).symm

/-- For `(ℤ/4, 2)` the symmetry group is a non-split extension: twice the generator is the spin
sign, which is not the unit. -/
theorem cyclicFour_not_split :
    (∃ g : FiniteSupergroup.cyclicFour.carrier, g * g = FiniteSupergroup.cyclicFour.parity) ∧
      (QuotientGroup.mk (1, FiniteSupergroup.cyclicFour.parity) :
        FiniteSupergroup.cyclicFour.SymmetryGroup) ≠ QuotientGroup.mk (1, 1) :=
  ⟨⟨Multiplicative.ofAdd (1 : ZMod 4), rfl⟩, fun h => FiniteSupergroup.isFermionic_cyclicFour
    ((FiniteSupergroup.internal_injective FiniteSupergroup.cyclicFour).2 h)⟩

/-- Every class pulls back to the trivial one of fermion parity alone. -/
theorem pullback_ofFermionParity (S : FiniteSupergroup.{0})
    (χ : twistedSupercohomologyFour S) :
    twistedSupercohomologyFour.pullback S.ofFermionParity χ = 1 :=
  @Subsingleton.elim _ subsingleton_fermionParity _ _

/-- The pullback of reduced classes is functorial. -/
theorem reduced_pullback_comp {S T U : FiniteSupergroup.{0}} (g : FiniteSupergroup.Hom T U)
    (f : FiniteSupergroup.Hom S T) (x : SupercohomologyFourModPoint U) :
    SupercohomologyFourModPoint.pullback (FiniteSupergroup.Hom.comp g f) x =
      SupercohomologyFourModPoint.pullback f (SupercohomologyFourModPoint.pullback g x) := by
  induction x using QuotientGroup.induction_on with
  | _ χ => exact congrArg QuotientGroup.mk (twistedSupercohomologyFour.pullback_comp g f χ)

/-- The inversion of `(ℤ/4, 2)`, which moves a generator and fixes `ε`. -/
def inversionFour : FiniteSupergroup.Iso FiniteSupergroup.cyclicFour FiniteSupergroup.cyclicFour :=
  ⟨MulEquiv.inv (Multiplicative (ZMod 4)), rfl⟩

/-- Pulling reduced classes back along an isomorphism and then along its inverse changes none;
the inversion of `(ℤ/4, 2)`, which is not the identity, acts as an involution. -/
theorem reduced_pullback_inversionFour :
    inversionFour.1 (Multiplicative.ofAdd (1 : ZMod 4)) ≠ Multiplicative.ofAdd (1 : ZMod 4) ∧
      ∀ ω : SupercohomologyFourModPoint FiniteSupergroup.cyclicFour,
        SupercohomologyFourModPoint.pullback inversionFour.toHom
          (SupercohomologyFourModPoint.pullback inversionFour.toHom ω) = ω := by
  refine ⟨show (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ ≠ Multiplicative.ofAdd 1 by decide,
    fun ω => ?_⟩
  rw [← reduced_pullback_comp]
  have h : FiniteSupergroup.Hom.comp inversionFour.toHom inversionFour.toHom =
      (⟨MonoidHom.id _, rfl⟩ :
        FiniteSupergroup.Hom FiniteSupergroup.cyclicFour FiniteSupergroup.cyclicFour) :=
    Subtype.ext (MonoidHom.ext fun g => inv_inv g)
  rw [h, reduced_pullback_id]

end HigherFusion
