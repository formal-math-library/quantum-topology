import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.ChernClass.ChartDerivation
import Canon.Lemmas.ClassicalLanglands.ChernClass.CoverConnecting
import Canon.Lemmas.ClassicalLanglands.ChernClass.TwoCharts
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# The second cohomology of two affine lines glued along their punctures

Let a scheme be the union of two affine lines with coordinates `t` and `s` that meet where `t` is
invertible, `s t = 1` there. The Mayer–Vietoris sequences of the cover write each class in the
second de Rham cohomology as the image of a function `f` on the intersection, which stands for
`f dt`. The functions on the first line and `s²` times those on the second one have class zero.
Hence the class of `s` spans, and it is a multiple of the first Chern class of each line bundle with
frames that differ by `tᵐ`, `m ≠ 0`.

## Main results

* `ClassicalLanglands.exists_smul_chernClass_eq`: a criterion for a first Chern class to span the
  second cohomology.
* `ClassicalLanglands.exists_smul_chernClass_eq_of_two_charts`: the two lines.
-/

universe w u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits TopologicalSpace Opposite
  SheafOfModules AlgebraicGeometry DerivedGeometry LanglandsStatement

noncomputable section

namespace ClassicalLanglands

section Extensions

variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]

/-- A sum has no extensions if the summands have none. -/
theorem subsingleton_ext_biprod {A B M : C} {n : ℕ} (hA : Subsingleton (Ext A M n))
    (hB : Subsingleton (Ext B M n)) : Subsingleton (Ext (A ⊞ B) M n) :=
  ⟨fun _ _ => Ext.biprod_ext (hA.elim _ _) (hB.elim _ _)⟩

/-- Let the maps out of the first term of a short exact sequence be the multiples of one map plus
maps that extend to the second term, which has no extensions of degree one. Then the classes of
degree one on an object that is isomorphic to the third term are the multiples of one class. -/
theorem exists_smul_eq_of_shortExact {k : Type*} [CommRing k] [Linear k C] {S : ShortComplex C}
    (hS : S.ShortExact) {N M : C} {i : S.X₃ ⟶ N} (hi : IsIso i) (h₂ : Subsingleton (Ext S.X₂ M 1))
    (φ₀ : S.X₁ ⟶ M) (b : Ext N M 1)
    (hb : (Ext.mk₀ i).comp b (zero_add 1) = hS.extClass.comp (Ext.mk₀ φ₀) (add_zero 1))
    (h : ∀ φ : S.X₁ ⟶ M, ∃ (a : k) (ψ : S.X₂ ⟶ M), φ = a • φ₀ + S.f ≫ ψ) (y : Ext N M 1) :
    ∃ a : k, a • b = y := by
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hS M ((Ext.mk₀ i).comp y (zero_add 1))
    (h₂.elim _ _) (add_zero 1)
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  obtain ⟨a, ψ, rfl⟩ := h φ
  have h0 : hS.extClass.comp (Ext.mk₀ (S.f ≫ ψ)) (add_zero 1) = 0 := by
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.zero_comp]
  rw [Ext.mk₀_add, Ext.comp_add, h0, add_zero, Ext.mk₀_smul, Ext.comp_smul, ← hb,
    ← Ext.comp_smul] at hz
  exact ⟨a, by simpa using congrArg (fun z => (Ext.mk₀ (inv i)).comp z (zero_add 1)) hz⟩

end Extensions

attribute [local instance] sectionsAlgebra sectionOperatorsRing SheafOfModules.hasExt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {U V : X.left.Opens}

/-- The sections supported in the whole space are all sections. -/
theorem isIso_sectionsSupportedInι_of_eq_top (hU : U = ⊤)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : IsIso (sectionsSupportedInι M U) :=
  isIso_of_stalkAb _ fun x =>
    isIso_stalkAb_sectionsSupportedInι M (show x ∈ U by rw [hU]; trivial)

/-- The operators have no extensions of degree two by the functions on a scheme that is the union of
two affine opens with affine intersection. -/
theorem subsingleton_ext_unit_two (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hW : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) : Subsingleton
      (Ext (SheafOfModules.unit (differentialOperatorSheaf X)) (structureModule X) 2) := by
  have := isIso_sectionsSupportedInι_of_eq_top hUV (SheafOfModules.unit _)
  refine subsingleton_ext_of_isIso (sectionsSupportedInι _ (U ⊔ V))
    (subsingleton_of_forall_eq 0 fun x => ?_)
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ (shortExact_mayerVietoris U V _) _ x
    ((subsingleton_ext_biprod (subsingleton_ext_unit hU 1) (subsingleton_ext_unit hV 1)).elim _ _)
    (rfl : 1 + 1 = 2)
  obtain rfl := (subsingleton_ext_unit hW 0).elim y 0
  exact Ext.comp_zero (shortExact_mayerVietoris U V _).extClass _ _ _ _

variable [CharZero k]

/-- On the union of two opens with frames the class of the logarithmic extension is the connecting
class of the cover times the transition. -/
theorem ι_comp_logSequence {L : X.left.Modules} (hL : HasFrames L) {e : Γ(L, U)} {e' : Γ(L, V)}
    (he : IsFrame L e) (he' : IsFrame L e') :
    (Ext.mk₀ (sectionsSupportedInι (augmentationIdeal X) (U ⊔ V))).comp
        (logSequence_shortExact X L hL).extClass (zero_add 1) =
      (shortExact_mayerVietoris U V (augmentationIdeal X)).extClass.comp
        (Ext.mk₀ (frameTransition he hL he')) (add_zero 1) := by
  let f : ShortComplex.mk ((mayerVietorisLeft U V).app (augmentationIdeal X))
      ((mayerVietorisRight U V).app (augmentationIdeal X))
      (mayerVietorisLift_desc U V (augmentationIdeal X)) ⟶ logSequence X L :=
    ShortComplex.homMk (frameTransition he hL he')
      (biprod.desc (frameSplitting he) (frameSplitting he'))
      (sectionsSupportedInι (augmentationIdeal X) (U ⊔ V))
      ((frameTransition_comp he hL he').trans (by
        refine Eq.trans ?_ biprod.lift_desc.symm
        rw [Preadditive.neg_comp, ← sub_eq_add_neg]))
      (by
        apply biprod.hom_ext'
        · refine (biprod.inl_desc_assoc _ _ _).trans ((frameSplitting_comp he).trans ?_)
          exact ((biprod.inl_desc_assoc _ _ _).trans (sectionsSupportedInOfLE_ι _ _)).symm
        · refine (biprod.inr_desc_assoc _ _ _).trans ((frameSplitting_comp he').trans ?_)
          exact ((biprod.inr_desc_assoc _ _ _).trans (sectionsSupportedInOfLE_ι _ _)).symm)
  exact (ShortComplex.ShortExact.extClass_naturality
    (shortExact_mayerVietoris U V (augmentationIdeal X)) (logSequence_shortExact X L hL) f).symm

section Criterion

variable (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) (d : CoordinateSystem k Γ(X.left, V) (Fin 1))
  {r : (differentialOperatorSheaf X).obj.obj (op (U ⊓ V))}
  (hr : restrictSection (augmentationIdeal X) inf_le_left (chartDerivation hU c) =
    r • restrictSection (augmentationIdeal X) inf_le_right (chartDerivation hV d))

include hr

/-- A map out of the operators that kill `1`, supported in the intersection of two charts, is a sum
of maps from the charts if its value at the derivation of the first one is a sum of values of
such. -/
theorem exists_eq_add_of_value {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : sectionsSupportedIn (augmentationIdeal X) (U ⊓ V) ⟶ M) (p : M.val.obj (op U))
    (q : M.val.obj (op V))
    (h : φ.val.app (op (U ⊓ V))
      (asSupported (restrictSection _ inf_le_left (chartDerivation hU c))) =
        restrictSection M inf_le_left p + r • restrictSection M inf_le_right q) :
    ∃ (ψ : sectionsSupportedIn (augmentationIdeal X) U ⟶ M)
      (ψ' : sectionsSupportedIn (augmentationIdeal X) V ⟶ M),
      φ = sectionsSupportedInOfLE _ inf_le_left ≫ ψ +
        sectionsSupportedInOfLE _ inf_le_right ≫ ψ' := by
  obtain ⟨ψ, hψ⟩ := exists_hom_chartDerivation hU c p
  obtain ⟨ψ', hψ'⟩ := exists_hom_chartDerivation hV d q
  refine ⟨ψ, ψ', ?_⟩
  let s := asSupported (restrictSection (augmentationIdeal X) (inf_le_left : U ⊓ V ≤ U)
    (chartDerivation hU c))
  have := isIso_sectionHom_chartDerivation hU c (inf_le_left : U ⊓ V ≤ U)
  refine (cancel_epi (sectionHom (U ⊓ V) s)).1 ?_
  rw [sectionHom_comp, sectionHom_comp]
  refine congrArg (sectionHom (U ⊓ V)) (h.trans ?_)
  have h1 : restrictSection M inf_le_left p = ψ.val.app (op (U ⊓ V))
      ((sectionsSupportedInOfLE (augmentationIdeal X) inf_le_left).val.app (op (U ⊓ V)) s) := by
    rw [← hψ, restrictSection_app]
    rfl
  have h2 : r • restrictSection M inf_le_right q = ψ'.val.app (op (U ⊓ V))
      ((sectionsSupportedInOfLE (augmentationIdeal X) inf_le_right).val.app (op (U ⊓ V)) s) := by
    rw [← hψ', restrictSection_app]
    refine ((ψ'.val.app (op (U ⊓ V))).hom.map_smul r _).symm.trans (congrArg _ (Subtype.ext ?_))
    exact hr.symm
  rw [h1, h2]
  rfl

/-- **The class of a line bundle with frames on two charts spans the second cohomology** if every
function on the intersection is a multiple of the logarithmic derivative of the change of frame up
to functions on the charts. -/
theorem exists_smul_chernClass_eq (hW : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) {L : X.left.Modules}
    (hL : HasFrames L) {e : Γ(L, U)} {e' : Γ(L, V)} (he : IsFrame L e) (he' : IsFrame L e')
    (h : ∀ f : (structureModule X).val.obj (op (U ⊓ V)), ∃ (a : k)
      (p : (structureModule X).val.obj (op U)) (q : (structureModule X).val.obj (op V)),
      f = constantOperator X (op (U ⊓ V)) a • (frameTransition he hL he').val.app (op (U ⊓ V))
        (asSupported (restrictSection _ inf_le_left (chartDerivation hU c))) +
          (restrictSection _ inf_le_left p + r • restrictSection _ inf_le_right q))
    (z : Ext (structureModule X) (structureModule X) 2) : ∃ a : k, a • chernClass X L hL = z := by
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ (augmentationSequence_shortExact X)
    (structureModule X) z ((subsingleton_ext_unit_two hU hV hW hUV).elim _ _) (rfl : 1 + 1 = 2)
  let N := augmentationIdeal X
  have h4 : ∀ φ : sectionsSupportedIn N (U ⊓ V) ⟶ structureModule X, ∃ (a : k)
      (ψ : sectionsSupportedIn N U ⊞ sectionsSupportedIn N V ⟶ structureModule X),
      φ = a • frameTransition he hL he' + mayerVietorisLift U V N ≫ ψ := fun φ => by
    obtain ⟨a, p, q, hf⟩ := h (φ.val.app (op (U ⊓ V))
      (asSupported (restrictSection _ inf_le_left (chartDerivation hU c))))
    obtain ⟨ψ, ψ', hψ⟩ := exists_eq_add_of_value hU hV c d hr
      (φ - a • frameTransition he hL he') p q
      ((congrArg (· - constantOperator X (op (U ⊓ V)) a • _) hf).trans (add_sub_cancel_left _ _))
    refine ⟨a, biprod.desc ψ (-ψ'),
      sub_eq_iff_eq_add'.1 (hψ.trans (Eq.trans ?_ biprod.lift_desc.symm))⟩
    rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
  obtain ⟨a, ha⟩ := exists_smul_eq_of_shortExact (shortExact_mayerVietoris U V N)
    (isIso_sectionsSupportedInι_of_eq_top hUV N) (subsingleton_ext_biprod
      (subsingleton_ext_augmentationIdeal hU c 0) (subsingleton_ext_augmentationIdeal hV d 0))
    (frameTransition he hL he') (logSequence_shortExact X L hL).extClass
    (ι_comp_logSequence hL he he') h4 y
  exact ⟨a, (Ext.comp_smul _ _ _ a).symm.trans (congrArg (fun t =>
    (augmentationSequence_shortExact X).extClass.comp t rfl) ha)⟩

end Criterion

/-- The coordinate derivation on a basic open of a chart is that of the restricted coordinate. -/
theorem exists_deriv_eq (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin 1))
    {W : X.left.Opens} (hWU : W ≤ U) {g : Γ(X.left, U)} (hW : W = X.left.basicOpen g) :
    ∃ c' : CoordinateSystem k Γ(X.left, W) (Fin 1),
      c'.coord 0 = restrictSections X hWU (c.coord 0) ∧
      ∀ f : Γ(X.left, W), (restrictOperators X hWU (chartDerivation hU c).1).1 ⟨W, le_rfl⟩ f =
        c'.deriv 0 f := by
  subst hW
  refine ⟨basicOpenCoordinates X hU g c, rfl, fun f => ?_⟩
  refine Eq.trans ?_ (differentialFrameOn_op_apply X (hU.basicOpen g) _ 0 f)
  exact congrArg (fun P : differentialOperatorsOn X (X.left.basicOpen g) => P.1 ⟨_, le_rfl⟩ f)
    (restrictOperators_op X hU g c 0)

omit [CharZero k] in
/-- On the intersection of two affine lines glued along `s t = 1` the functions are spanned by the
powers of `t` and `s`. -/
theorem induction_two_charts (hU : IsAffineOpen U) (eU : Polynomial k ≃ₐ[k] Γ(X.left, U))
    {W : X.left.Opens} (hWU : W ≤ U) (hW : W = X.left.basicOpen (eU Polynomial.X))
    {s : Γ(X.left, W)} (hst : s * restrictSections X hWU (eU Polynomial.X) = 1)
    {P : Γ(X.left, W) → Prop} (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (a : k) f, P f → P (a • f))
    (ht : ∀ n : ℕ, P (restrictSections X hWU (eU Polynomial.X) ^ n)) (hs : ∀ n : ℕ, P (s ^ n))
    (f : Γ(X.left, W)) : P f := by
  subst hW
  have := hU.isLocalization_basicOpen (eU Polynomial.X)
  obtain ⟨n, a, hn⟩ := IsLocalization.Away.surj (eU Polynomial.X) f
  obtain ⟨p, rfl⟩ := eU.surjective a
  let t := restrictSections X hWU (eU Polynomial.X)
  have hf : f = restrictSections X hWU (eU p) * s ^ n := by
    have h1 : f * t ^ n = restrictSections X hWU (eU p) := hn
    rw [← h1, mul_assoc, ← mul_pow, mul_comm t s, hst, one_pow, mul_one]
  rw [hf]
  clear hf hn
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, add_mul]; exact hadd _ _ hp hq
  | monomial i a =>
    have h1 : restrictSections X hWU (eU (Polynomial.monomial i a)) * s ^ n =
        a • (t ^ i * s ^ n) := by
      rw [← Polynomial.smul_X_eq_monomial, map_smul, map_smul, map_pow, map_pow, smul_mul_assoc]
    rw [h1]
    refine hsmul a _ ?_
    rcases le_total n i with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, mul_right_comm, ← mul_pow, mul_comm t s, hst, one_pow, one_mul]
      exact ht j
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm t s, hst, one_pow, one_mul]
      exact hs j

/-- **On the union of two affine lines glued along `s t = 1` the class of a line bundle with frames
that differ by `tᵐ`, `m ≠ 0`, spans the second cohomology.** -/
theorem exists_smul_chernClass_eq_of_two_charts (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : U ⊔ V = ⊤) (eU : Polynomial k ≃ₐ[k] Γ(X.left, U))
    (eV : Polynomial k ≃ₐ[k] Γ(X.left, V)) (hWU : U ⊓ V = X.left.basicOpen (eU Polynomial.X))
    (hWV : U ⊓ V = X.left.basicOpen (eV Polynomial.X))
    (hst : restrictSections X (inf_le_right : U ⊓ V ≤ V) (eV Polynomial.X) *
      restrictSections X (inf_le_left : U ⊓ V ≤ U) (eU Polynomial.X) = 1)
    {L : X.left.Modules} (hL : HasFrames L) {e : Γ(L, U)} {e' : Γ(L, V)} (he : IsFrame L e)
    (he' : IsFrame L e') {m : ℕ} (hm : m ≠ 0)
    (hg : L.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op e' =
      restrictSections X (inf_le_left : U ⊓ V ≤ U) (eU Polynomial.X) ^ m •
        L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op e)
    (z : Ext (structureModule X) (structureModule X) 2) : ∃ a : k, a • chernClass X L hL = z := by
  let W := U ⊓ V
  let t : Γ(X.left, W) := restrictSections X inf_le_left (eU Polynomial.X)
  let s : Γ(X.left, W) := restrictSections X inf_le_right (eV Polynomial.X)
  change s * t = 1 at hst
  have hW : IsAffineOpen (U ⊓ V) := hWU ▸ hU.basicOpen _
  let c := CoordinateSystem.ofMvPolynomial ((MvPolynomial.uniqueAlgEquiv k (Fin 1)).trans eU)
  let d := CoordinateSystem.ofMvPolynomial ((MvPolynomial.uniqueAlgEquiv k (Fin 1)).trans eV)
  obtain ⟨c', hc, hc1⟩ := exists_deriv_eq hU c (inf_le_left : W ≤ U) hWU
  obtain ⟨d', hd, hd1⟩ := exists_deriv_eq hV d (inf_le_right : W ≤ V) hWV
  replace hc : t = c'.coord 0 := by
    rw [hc, CoordinateSystem.ofMvPolynomial_coord]
    simp [t]
  replace hd : s = d'.coord 0 := by
    rw [hd, CoordinateSystem.ofMvPolynomial_coord]
    simp [s]
  have ht : c'.deriv 0 t = 1 := by rw [hc, CoordinateSystem.deriv_coord, if_pos rfl]
  have hs : d'.deriv 0 s = 1 := by rw [hd, CoordinateSystem.deriv_coord, if_pos rfl]
  have hder : c'.deriv 0 = (-s ^ 2) • d'.deriv 0 := c'.derivation_ext fun i => by
    rw [Subsingleton.elim i 0, ← hc, ht, Derivation.smul_apply, smul_eq_mul]
    have h := congrArg (d'.deriv 0) hst
    rw [Derivation.leibniz, hs, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul, mul_one] at h
    linear_combination s * h - hst
  let r : differentialOperatorsOn X W := mulOn X W (-s ^ 2)
  have hr1 : ∀ f : Γ(X.left, W), r.1 ⟨W, le_rfl⟩ f = -s ^ 2 * f := fun f =>
    congrArg (· * f) (restrictSections_self X _ _)
  have hr : restrictSection (augmentationIdeal X) inf_le_left (chartDerivation hU c) =
      (show (differentialOperatorSheaf X).obj.obj (op W) from r) •
        restrictSection (augmentationIdeal X) inf_le_right (chartDerivation hV d) :=
    Subtype.ext (differentialOperatorsOn_ext hW (LinearMap.ext fun f => (hc1 f).trans (by
      rw [hder]
      exact (congrArg (-s ^ 2 * ·) (hd1 f)).symm.trans (hr1 _).symm)))
  let g : Γ(X.left, W)ˣ := Units.mkOfMulEqOne t s ((mul_comm t s).trans hst) ^ m
  have hgt : (g : Γ(X.left, W)) = t ^ m := Units.val_pow_eq_pow_val _ _
  have hgs : ((g⁻¹ : Γ(X.left, W)ˣ) : Γ(X.left, W)) = s ^ m :=
    (congrArg Units.val (inv_pow _ m).symm).trans (Units.val_pow_eq_pow_val _ _)
  have hθ : (frameTransition he hL he').val.app (op W) (asSupported (restrictSection
      (augmentationIdeal X) inf_le_left (chartDerivation hU c))) = (m • s : Γ(X.left, W)) := by
    refine (frameTransition_app he hL he' ⟨W, hW⟩ le_rfl g (by rw [hgt]; exact hg) _).trans ?_
    refine (logDerivative_of_leibniz g _ fun a b => ?_).trans ?_
    · refine (hc1 _).trans (((c'.deriv 0).leibniz a b).trans ?_)
      exact congrArg₂ (a * · + b * ·) (hc1 b).symm (hc1 a).symm
    · refine (congrArg₂ (· * ·) hgs ((hc1 _).trans (congrArg (c'.deriv 0) hgt))).trans ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [Derivation.leibniz_pow, ht, Nat.succ_sub_one, smul_eq_mul, mul_one, mul_smul_comm,
        pow_succ, mul_right_comm, ← mul_pow, hst, one_pow, one_mul]
  refine exists_smul_chernClass_eq hU hV c d hr hW hUV hL he he' (fun f => ?_) z
  suffices ∃ (a : k) (p : Γ(X.left, U)) (q : Γ(X.left, V)), f = a • (m • s : Γ(X.left, W)) +
      (restrictSections X inf_le_left p + -s ^ 2 * restrictSections X inf_le_right q) by
    obtain ⟨a, p, q, h⟩ := this
    exact ⟨a, p, q, h.trans (congrArg₂ (· + ·) (congrArg (a • ·) hθ.symm)
      (congrArg (restrictSections X inf_le_left p + ·) (hr1 _).symm))⟩
  refine induction_two_charts (P := fun f => ∃ (a : k) (p : Γ(X.left, U)) (q : Γ(X.left, V)),
    f = a • (m • s : Γ(X.left, W)) +
      (restrictSections X inf_le_left p + -s ^ 2 * restrictSections X inf_le_right q))
    hU eU inf_le_left hWU hst (fun f f' hf hf' => ?_) (fun b f hf => ?_)
    (fun n => ⟨0, eU Polynomial.X ^ n, 0, by simp⟩) (fun n => ?_) f
  · obtain ⟨a, p, q, rfl⟩ := hf
    obtain ⟨a', p', q', rfl⟩ := hf'
    exact ⟨a + a', p + p', q + q', by rw [add_smul, map_add, map_add]; ring⟩
  · obtain ⟨a, p, q, rfl⟩ := hf
    exact ⟨b * a, b • p, b • q, by
      rw [smul_add, smul_add, mul_smul, map_smul, map_smul, mul_smul_comm]⟩
  · match n with
    | 0 => exact ⟨0, 1, 0, by simp⟩
    | 1 =>
      refine ⟨(m : k)⁻¹, 0, 0, ?_⟩
      rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm)]
      simp
    | n + 2 =>
      refine ⟨0, 0, -eV Polynomial.X ^ n, ?_⟩
      rw [map_neg, map_pow, zero_smul, map_zero]
      change s ^ (n + 2) = 0 + (0 + -s ^ 2 * -s ^ n)
      ring

end ClassicalLanglands

end
