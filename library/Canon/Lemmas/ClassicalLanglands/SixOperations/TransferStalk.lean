import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkFrame
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferSections
import Mathlib.Algebra.Category.ModuleCat.Stalk

/-!
# The stalks of the transfer bimodule

Let `f : X ⟶ Y`, let `x` be a point of `X` and let `f x` lie in an affine open of `Y` with
coordinates.  The stalk of `D_{X→Y}` at `x` is free over the stalk of `O_X` on the germs of the
sections `θ ∂ᵐ`, so it is the stalk of `O_X` tensored with that of `D_Y` over that of `O_Y`.

## Main results

* `ClassicalLanglands.germ_transferSection`: germs in coordinates.
* `ClassicalLanglands.transferStalkSection_bijective`: the stalk is free on the monomials.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry MvPolynomial

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {x : X.left}

omit [CharZero k] in
/-- A function on the chart acts on the pullback from the right through its pullback. -/
theorem transferPrecompose_mulOn_pullbackOperator {W : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
    (a : Γ(Y.left, V)) :
    transferPrecompose f h (mulOn Y V a) (pullbackOperator f W) =
      transferLeftAction f W (mulOn X W (pullbackSections f h a)) (pullbackOperator f W) := by
  refine OperatorSetting.operators_ext fun p b => ?_
  show pullbackSections f _
      (restrictSections Y inf_le_right a * restrictSections Y inf_le_left b) =
    restrictSections X p.2.1 (pullbackSections f h a) * pullbackSections f p.2.2 b
  rw [restrict_pullbackSections, map_mul]
  exact congrArg₂ (· * ·) (pullbackSections_restrict f _ inf_le_right a).symm
    (pullbackSections_restrict f _ inf_le_left b).symm

/-- The stalk of the transfer bimodule at a point. -/
abbrev TransferStalk (x : X.left) : Type u :=
  ↑(TopCat.Presheaf.stalk (transferBimodule f).carrier.presheaf x)

/-- The germ at a point of a section of the transfer bimodule. -/
def transferGerm {W : X.left.Opens} (hx : x ∈ W) :
    (functionSetting f).operators W →+ TransferStalk f x :=
  (TopCat.Presheaf.germ (transferBimodule f).carrier.presheaf W x hx).hom

omit [CharZero k] in
theorem transferGerm_restrict {W W' : X.left.Opens} (h : W' ≤ W) (hx : x ∈ W')
    (φ : (functionSetting f).operators W) :
    transferGerm f hx ((functionSetting f).restrict h φ) =
      transferGerm f (h hx) φ :=
  TopCat.Presheaf.germ_res_apply (transferBimodule f).carrier.presheaf (homOfLE h) x hx φ

omit [CharZero k] in
theorem exists_transferGerm_eq (t : TransferStalk f x) :
    ∃ (W : X.left.Opens) (hx : x ∈ W) (φ : (functionSetting f).operators W),
      transferGerm f hx φ = t :=
  TopCat.Presheaf.exists_germ_eq (transferBimodule f).carrier.presheaf t

omit [CharZero k] in
/-- A section with zero germ vanishes near the point. -/
theorem exists_transferRestrict_eq_zero {W : X.left.Opens} (hx : x ∈ W)
    {φ : (functionSetting f).operators W}
    (h : transferGerm f hx φ = 0) :
    ∃ (W' : X.left.Opens) (hW : W' ≤ W), x ∈ W' ∧
      (functionSetting f).restrict hW φ = 0 := by
  obtain ⟨W', hx', i, j, e⟩ :=
    TopCat.Presheaf.germ_eq (transferBimodule f).carrier.presheaf x hx hx φ 0
    (h.trans (map_zero _).symm)
  exact ⟨W', i.le, hx', e.trans (map_zero _)⟩

omit [CharZero k] in
/-- Germs are semilinear for the action by composition on the left. -/
theorem transferGerm_smul {W : X.left.Opens} (hx : x ∈ W) (P : differentialOperatorsOn X W)
    (φ : (functionSetting f).operators W) :
    transferGerm f hx (transferLeftAction f W P φ) =
      operatorGerm X x hx P • transferGerm f hx φ :=
  PresheafOfModules.germ_ringCat_smul (transferBimodule f).carrier x W hx P φ

/-- Sections in coordinates restrict coefficientwise. -/
theorem restrict_transferSection {W W' : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) (hW : W' ≤ W)
    (q : MvPolynomial (Fin n) Γ(X.left, W)) :
    (functionSetting f).restrict hW
        (transferSection f hV c W h q) =
      transferSection f hV c W' (hW.trans h) (q.map (restrictSections X hW).toRingHom) := by
  induction q using MvPolynomial.induction_on' with
  | monomial m b =>
    rw [map_monomial, transferSection_monomial, transferSection_monomial]
    refine Subtype.ext (funext fun i => LinearMap.ext fun a => ?_)
    show restrictSections X (i.2.1.trans hW) b * _ =
      restrictSections X i.2.1 (restrictSections X hW b) * _
    rw [restrictSections_restrictSections]
    rfl
  | add p q hp hq => simp only [map_add, hp, hq]

variable (hx : f.left x ∈ V)

/-- The germs at `x` of the sections `θ ∂ᵐ`, weighted by functions near `x`. -/
def transferStalkSection :
    MvPolynomial (Fin n) (X.left.presheaf.stalk x) →+ TransferStalk f x :=
  (Finsupp.liftAddHom fun m => AddMonoidHom.mk'
    (fun b => stalkCoeff X x b •
      transferGerm f (x := x) (W := f.left ⁻¹ᵁ V) hx (transferMonomial f hV c _ le_rfl m))
    fun b b' => by simp only [map_add, add_smul]).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem transferStalkSection_monomial (m : Fin n →₀ ℕ) (b : X.left.presheaf.stalk x) :
    transferStalkSection f hV c hx (monomial m b) = stalkCoeff X x b •
      transferGerm f (x := x) (W := f.left ⁻¹ᵁ V) hx (transferMonomial f hV c _ le_rfl m) :=
  Finsupp.liftAddHom_apply_single _ m b

/-- The germ of a section in coordinates. -/
theorem germ_transferSection {W : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V) (hxW : x ∈ W)
    (q : MvPolynomial (Fin n) Γ(X.left, W)) :
    transferGerm f hxW (transferSection f hV c W h q) =
      transferStalkSection f hV c (show f.left x ∈ V from h hxW)
        (q.map (X.left.presheaf.germ W x hxW).hom) := by
  induction q using MvPolynomial.induction_on' with
  | monomial m b =>
    rw [map_monomial, transferSection_monomial, transferGerm_smul,
      transferStalkSection_monomial, stalkCoeff_germ, ← transferGerm_restrict f h hxW]
    rfl
  | add p q hp hq => simp only [map_add, hp, hq]

omit [CharZero k] in
/-- A polynomial over the stalk comes from an affine neighbourhood inside any given one. -/
theorem exists_map_germ_eq {U : X.left.Opens} (hxU : x ∈ U)
    (q : MvPolynomial (Fin n) (X.left.presheaf.stalk x)) :
    ∃ (W : X.left.Opens) (_ : IsAffineOpen W) (_ : W ≤ U) (hxW : x ∈ W)
      (p : MvPolynomial (Fin n) Γ(X.left, W)), p.map (X.left.presheaf.germ W x hxW).hom = q := by
  induction q using MvPolynomial.induction_on' with
  | monomial m b =>
    obtain ⟨W, hxW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf b
    obtain ⟨T, hT, hxT, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := U ⊓ W) (x := x) ⟨hxU, hxW⟩
    refine ⟨T, hT, hle.trans inf_le_left, hxT,
      monomial m (restrictSections X (hle.trans inf_le_right) s), ?_⟩
    rw [map_monomial]
    exact congrArg (monomial m)
      (TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE (hle.trans inf_le_right)) x hxT s)
  | add p q hp hq =>
    obtain ⟨W, -, hWU, hxW, p', rfl⟩ := hp
    obtain ⟨W', -, -, hxW', q', rfl⟩ := hq
    obtain ⟨T, hT, hxT, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := W ⊓ W') (x := x) ⟨hxW, hxW'⟩
    refine ⟨T, hT, hle.trans (inf_le_left.trans hWU), hxT,
      p'.map (restrictSections X (hle.trans inf_le_left)).toRingHom +
        q'.map (restrictSections X (hle.trans inf_le_right)).toRingHom, ?_⟩
    rw [map_add, MvPolynomial.map_map, MvPolynomial.map_map]
    refine congrArg₂ (· + ·)
      (congrArg (fun e => MvPolynomial.map e p') (RingHom.ext fun a => ?_))
      (congrArg (fun e => MvPolynomial.map e q') (RingHom.ext fun a => ?_))
    · exact TopCat.Presheaf.germ_res_apply X.left.presheaf
        (homOfLE (hle.trans inf_le_left)) x hxT a
    · exact TopCat.Presheaf.germ_res_apply X.left.presheaf
        (homOfLE (hle.trans inf_le_right)) x hxT a

/-- **The stalk of the transfer bimodule is free over the functions near the point on the germs
of the `θ ∂ᵐ`.** -/
theorem transferStalkSection_bijective :
    Function.Bijective (transferStalkSection f hV c hx) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun t => ?_⟩
  · obtain ⟨W, -, hWV, hxW, p, rfl⟩ := exists_map_germ_eq (U := f.left ⁻¹ᵁ V) hx q
    rw [← germ_transferSection f hV c hWV hxW] at hq
    obtain ⟨W', hW', hxW', h0⟩ := exists_transferRestrict_eq_zero f hxW hq
    obtain ⟨T, hT, hxT, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hxW'
    have h1 := congrArg ((functionSetting f).restrict hle) h0
    rw [map_zero] at h1
    have h2 : transferSection f hV c T ((hle.trans hW').trans hWV)
        (p.map (restrictSections X (hle.trans hW')).toRingHom) = 0 :=
      (restrict_transferSection f hV c hWV (hle.trans hW') p).symm.trans h1
    rw [← map_zero (transferSection f hV c T ((hle.trans hW').trans hWV))] at h2
    have h3 := (transferSection_bijective f hV c _ hT.isCompact).1 h2
    rw [show (X.left.presheaf.germ W x hxW).hom =
        (X.left.presheaf.germ T x hxT).hom.comp (restrictSections X (hle.trans hW')).toRingHom from
      RingHom.ext fun a => (TopCat.Presheaf.germ_res_apply X.left.presheaf
        (homOfLE (hle.trans hW')) x hxT a).symm, ← MvPolynomial.map_map, h3, map_zero]
  · obtain ⟨U, hxU, φ, rfl⟩ := exists_transferGerm_eq f t
    obtain ⟨T, hT, hxT, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := U ⊓ f.left ⁻¹ᵁ V) (x := x) ⟨hxU, hx⟩
    obtain ⟨p, hp⟩ := (transferSection_bijective f hV c (hle.trans inf_le_right) hT.isCompact).2
      ((functionSetting f).restrict (hle.trans inf_le_left) φ)
    refine ⟨p.map (X.left.presheaf.germ T x hxT).hom, ?_⟩
    rw [← germ_transferSection f hV c (hle.trans inf_le_right) hxT, hp, transferGerm_restrict]

end ClassicalLanglands
