import Canon.Lemmas.ComplementaryLemmas.FlatCohomology.FirstDerived
import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The Artin–Schreier sequence in the flat topology

On a scheme `X` of characteristic `p` the sequence `0 → ℤ/p → 𝔾_a → 𝔾_a → 0`, with second map
`y ↦ y ^ p - y`, is exact in the flat topology. So a function on `X` that is not of the form
`y ^ p - y` gives a class in `H¹(X, ℤ/p)` that is not zero; the coordinate of the affine line over
a field is an example.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace Polynomial

universe u

noncomputable section

namespace ComplementaryLemmas.ArtinSchreierClass

section Ring

variable (p : ℕ) {R S : Type*} [CommRing R] [CommRing S]

/-- The map from the integers modulo `p` to a ring in which `p` is zero. -/
def constant (h : (p : R) = 0) : ZMod p →+* R :=
  (Ideal.Quotient.lift (Ideal.span {(p : ℤ)}) (Int.castRingHom R) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [h]).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom

variable {p}

/-- Ring homomorphisms keep the integers modulo `p`. -/
theorem map_constant (h : (p : R) = 0) (h' : (p : S) = 0) (f : R →+* S) (i : ZMod p) :
    f (constant p h i) = constant p h' i :=
  RingHom.congr_fun (Subsingleton.elim (f.comp (constant p h)) (constant p h')) i

variable [Fact p.Prime]

/-- If `p` is zero, then the `p`-th power is additive. -/
theorem add_pow_char (h : (p : R) = 0) (x y : R) : (x + y) ^ p = x ^ p + y ^ p := by
  rw [add_pow_prime_eq Fact.out, h, zero_mul, zero_mul, zero_mul, add_zero]

/-- The integers modulo `p` are their own `p`-th powers. -/
theorem constant_pow (h : (p : R) = 0) (i : ZMod p) : constant p h i ^ p = constant p h i := by
  rw [← map_pow, ZMod.pow_card]

/-- The product of all `y - i`, for `i` an integer modulo `p`, is `y ^ p - y`. -/
theorem prod_sub_constant (h : (p : R) = 0) (y : R) :
    ∏ i : ZMod p, (y - constant p h i) = y ^ p - y := by
  have hp : 1 < Fintype.card (ZMod p) := Fintype.one_lt_card
  have h1 : ∏ i : ZMod p, (X - C i) = (X ^ Fintype.card (ZMod p) - X : (ZMod p)[X]) := by
    have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
      (p := (X ^ Fintype.card (ZMod p) - X : (ZMod p)[X]))
      (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)) (by
        rw [FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp]
        rfl)
    rwa [FiniteField.roots_X_pow_card_sub_X] at this
  simpa [ZMod.card, eval₂_finsetProd] using congrArg (eval₂ (constant p h) y) h1

/-- In a local ring in which `p` is zero, the elements with `y ^ p = y` are the integers modulo
`p`. -/
theorem exists_constant_eq [IsLocalRing R] (h : (p : R) = 0) {y : R} (hy : y ^ p = y) :
    ∃ i, constant p h i = y := by
  have h1 : ∏ i : ZMod p, IsLocalRing.residue R (y - constant p h i) = 0 := by
    rw [← map_prod, prod_sub_constant, hy, sub_self, map_zero]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h1
  refine ⟨i, ?_⟩
  set z := y - constant p h i with hz
  have hz1 : z ^ p = z := by
    have := add_pow_char h z (constant p h i)
    rw [hz, sub_add_cancel, hy, constant_pow] at this
    rw [hz]
    linear_combination -this
  have hp : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).one_lt
    lia
  have hu : IsUnit (1 - z ^ (p - 1)) := by
    refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ ?_
    exact Ideal.pow_mem_of_mem _ ((IsLocalRing.residue_eq_zero_iff _).1 hi) _
      (Nat.pos_of_ne_zero hp)
  have h0 : z * (1 - z ^ (p - 1)) = 0 := by
    rw [mul_sub, mul_one, mul_pow_sub_one (Fact.out : p.Prime).ne_zero, hz1, sub_self]
  exact (sub_eq_zero.1 ((hu.mul_left_eq_zero).1 h0)).symm

end Ring

section Glue

variable {p : ℕ} {V W : Scheme.{u}}

/-- The function `y` on `V` has the value `f x`, an integer modulo `p`, near every point `x`. -/
def HasValues (hV : (p : Γ(V, ⊤)) = 0) (y : Γ(V, ⊤)) (f : V → ULift.{u + 1} (ZMod p)) : Prop :=
  ∀ x, V.presheaf.germ ⊤ x trivial y = V.presheaf.germ ⊤ x trivial (constant p hV (f x).down)

variable {hV : (p : Γ(V, ⊤)) = 0} {y y' : Γ(V, ⊤)} {f f' : V → ULift.{u + 1} (ZMod p)}

/-- A function is determined by its values, if these are integers modulo `p`. -/
theorem HasValues.unique (h : HasValues hV y f) (h' : HasValues hV y' f) : y = y' :=
  TopCat.Presheaf.section_ext V.sheaf ⊤ y y' fun x _ => (h x).trans (h' x).symm

/-- The values of a function are determined by it. -/
theorem HasValues.values_unique [Fact p.Prime] (h : HasValues hV y f)
    (h' : HasValues hV y f') : f = f' := by
  funext x
  refine ULift.down_injective
    (((V.presheaf.germ ⊤ x trivial).hom.comp (constant p hV)).injective ?_)
  exact (h x).symm.trans (h' x)

/-- The values of a sum are the sums of the values. -/
theorem HasValues.add (h : HasValues hV y f) (h' : HasValues hV y' f') :
    HasValues hV (y + y') (f + f') := fun x => by
  rw [map_add, h x, h' x, ← map_add, ← map_add]
  rfl

/-- A function whose values are integers modulo `p` is its own `p`-th power. -/
theorem HasValues.pow_eq [Fact p.Prime] (h : HasValues hV y f) : y ^ p = y :=
  TopCat.Presheaf.section_ext V.sheaf ⊤ _ _ fun x _ => by
    have := h x
    change V.presheaf.germ ⊤ x trivial (y ^ p) = V.presheaf.germ ⊤ x trivial y
    rw [map_pow, this, ← map_pow, constant_pow]

/-- The values of the pullback of a function. -/
theorem HasValues.map (h : HasValues hV y f) (g : W ⟶ V) (hW : (p : Γ(W, ⊤)) = 0) :
    HasValues hW (g.appTop y) (f ∘ g) := fun x => by
  have h1 (a : Γ(V, ⊤)) : W.presheaf.germ ⊤ x trivial (g.appTop a) =
      g.stalkMap x (V.presheaf.germ ⊤ (g x) trivial a) :=
    (ConcreteCategory.congr_hom (g.germ_stalkMap ⊤ x trivial) a).symm
  rw [h1, h (g x), ← h1]
  congr 1
  exact map_constant hV hW g.appTop.hom _

/-- Every locally constant function to the integers modulo `p` consists of the values of a
function on the scheme. -/
theorem exists_hasValues (hV : (p : Γ(V, ⊤)) = 0) (f : C(V, ULift.{u + 1} (ZMod p))) :
    ∃ y, HasValues hV y f := by
  let U (i : ULift.{u + 1} (ZMod p)) : Opens V := ⟨f ⁻¹' {i}, (isOpen_discrete {i}).preimage
    f.continuous⟩
  obtain ⟨y, hy, -⟩ := TopCat.Sheaf.existsUnique_gluing' V.sheaf U ⊤ (fun i => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨f x, rfl⟩)
    (fun i => V.presheaf.map (homOfLE le_top).op (constant p hV i.down)) fun i j => by
      refine TopCat.Presheaf.section_ext V.sheaf _ _ _ fun x hx => ?_
      obtain rfl : i = j := hx.1.symm.trans hx.2
      rfl
  refine ⟨y, fun x => ?_⟩
  have h1 := congrArg (V.presheaf.germ (U (f x)) x rfl) (hy (f x))
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm.trans
    (h1.trans (TopCat.Presheaf.germ_res_apply _ _ _ _ _))

/-- A function that is its own `p`-th power has values in the integers modulo `p`, and they are
locally constant. -/
theorem exists_values [Fact p.Prime] (hy : y ^ p = y) :
    ∃ f : C(V, ULift.{u + 1} (ZMod p)), HasValues hV y f := by
  have h (x : V) : ∃ i : ZMod p,
      V.presheaf.germ ⊤ x trivial (constant p hV i) = V.presheaf.germ ⊤ x trivial y := by
    have hx : (p : V.presheaf.stalk x) = 0 := by
      have := congrArg (V.presheaf.germ ⊤ x trivial) hV
      rwa [map_natCast, map_zero] at this
    obtain ⟨i, hi⟩ := exists_constant_eq hx (y := V.presheaf.germ ⊤ x trivial y)
      (by rw [← map_pow, hy])
    exact ⟨i, (map_constant hV hx (V.presheaf.germ ⊤ x trivial).hom i).trans hi⟩
  choose f hf using h
  refine ⟨⟨fun x => ⟨f x⟩, ?_⟩, fun x => (hf x).symm⟩
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun x => ?_)
  obtain ⟨W, hxW, i, j, h⟩ := TopCat.Presheaf.germ_eq V.presheaf x (U := ⊤) (V := ⊤)
    trivial trivial _ _ (hf x)
  refine ⟨W, W.isOpen, hxW, fun x' hx' => congrArg ULift.up ?_⟩
  refine ((V.presheaf.germ ⊤ x' trivial).hom.comp (constant p hV)).injective ?_
  refine (hf x').trans ?_
  have h1 := congrArg (V.presheaf.germ W x' hx') h
  exact ((TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm.trans
    (h1.trans (TopCat.Presheaf.germ_res_apply _ _ _ _ _))).symm

end Glue

section Line

/-- The polynomials with integral coefficients. -/
abbrev lineRing : CommRingCat.{u} := .of (ULift.{u} ℤ)[X]

/-- The function on `V` that belongs to a map to the affine line over the integers. -/
def ofLine {V : Scheme.{u}} (g : V ⟶ Spec lineRing.{u}) : Γ(V, ⊤) :=
  g.appTop ((Scheme.ΓSpecIso lineRing).inv X)

/-- Composition of maps to the affine line is pullback of functions. -/
theorem ofLine_comp {V W : Scheme.{u}} (h : W ⟶ V) (g : V ⟶ Spec lineRing.{u}) :
    ofLine (h ≫ g) = h.appTop (ofLine g) := by
  rw [ofLine, Scheme.Hom.comp_appTop]
  rfl

/-- Every function belongs to exactly one map to the affine line. -/
theorem bijective_ofLine (V : Scheme.{u}) :
    Function.Bijective (ofLine (V := V)) := by
  constructor
  · intro g h hgh
    refine ext_of_isAffine ?_
    rw [← cancel_epi (Scheme.ΓSpecIso lineRing).inv]
    refine CommRingCat.hom_ext (ringHom_ext' ?_ hgh)
    exact (RingHom.cancel_right (f := (ULift.ringEquiv.{0, u} (R := ℤ)).symm.toRingHom)
      ULift.ringEquiv.symm.surjective).1 (Subsingleton.elim _ _)
  · intro y
    let φ : lineRing.{u} ⟶ Γ(V, ⊤) := CommRingCat.ofHom
      (eval₂RingHom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) y)
    refine ⟨V.toSpecΓ ≫ Spec.map φ, ?_⟩
    have h1 : (Scheme.ΓSpecIso lineRing).inv ≫ (V.toSpecΓ ≫ Spec.map φ).appTop = φ := by
      rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
        Iso.inv_hom_id_assoc]
    refine (ConcreteCategory.congr_hom h1 X).trans ?_
    exact eval₂_X _ _

/-- The functions on a scheme, as a presheaf of abelian groups in the next universe. -/
def functions : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj V := AddCommGrpCat.of (ULift.{u + 1} Γ(V.unop, ⊤))
  map g := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun y => ⟨g.unop.appTop y.down⟩) fun a b =>
    ULift.down_injective (map_add _ _ _))
  map_id V := by
    ext y
    exact ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := V.unop)) y.down
  map_comp g h := by
    ext y
    exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop h.unop g.unop) y.down

/-- Functions form a sheaf in the flat topology. -/
theorem isSheaf_functions : Presheaf.IsSheaf Scheme.fppfTopology functions.{u} := by
  refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u + 1}) ?_
  rw [isSheaf_iff_isSheaf_of_type]
  refine (Presieve.isSheaf_iff_of_nat_equiv (P₁ := yoneda.obj (Spec lineRing.{u}))
    (fun V => (Equiv.ofBijective _ (bijective_ofLine V)).trans Equiv.ulift.symm)
    fun V W g x => ?_).1 (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  exact congrArg ULift.up (ofLine_comp g x)

/-- Locally in the flat topology every function `a` is of the form `b ^ p - b`. -/
theorem exists_cover {p : ℕ} (hp : 1 < p) {V : Scheme.{u}} (a : Γ(V, ⊤)) :
    ∃ (W : Scheme.{u}) (q : W ⟶ V) (_ : Flat q) (_ : Surjective q)
      (_ : LocallyOfFinitePresentation q) (b : Γ(W, ⊤)), b ^ p - b = q.appTop a := by
  obtain ⟨g, rfl⟩ := (bijective_ofLine V).2 a
  let P : (lineRing.{u})[X] := X ^ p - (X + C X)
  have hP : P.Monic := monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast hp)
  have : IsDomain (ULift.{u} ℤ) := ULift.ringEquiv.toMulEquiv.isDomain ℤ
  have hdeg : P.degree = p := by
    rw [degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_add_C, degree_X_pow]
    exact_mod_cast hp
  let B : CommRingCat.{u} := .of (AdjoinRoot P)
  let φ : lineRing.{u} ⟶ B := CommRingCat.ofHom (algebraMap lineRing (AdjoinRoot P))
  have hfree : Module.Free lineRing.{u} (AdjoinRoot P) := hP.free_adjoinRoot
  have hne : Nontrivial (AdjoinRoot P) := AdjoinRoot.nontrivial (R := (ULift.{u} ℤ)[X]) P (by
    rw [hdeg]
    exact_mod_cast (zero_lt_one.trans hp).ne')
  have ⟨h1, h2⟩ : Flat (Spec.map φ) ∧ Surjective (Spec.map φ) := by
    rw [flat_and_surjective_SpecMap_iff]
    exact RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  have h3 : LocallyOfFinitePresentation (Spec.map φ) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.2 inferInstance
  refine ⟨pullback g (Spec.map φ), pullback.fst _ _, inferInstance, inferInstance, inferInstance,
    (pullback.snd g (Spec.map φ)).appTop ((Scheme.ΓSpecIso B).inv (AdjoinRoot.root P)), ?_⟩
  have h4 : AdjoinRoot.root P ^ p - AdjoinRoot.root P = φ X := by
    have h : eval₂ (AdjoinRoot.of P) (AdjoinRoot.root P) (X ^ p - (X + C X)) = 0 :=
      AdjoinRoot.eval₂_root P
    rw [eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C, ← sub_sub, sub_eq_zero] at h
    exact h
  rw [← map_pow, ← map_sub, ← map_pow, ← map_sub, h4, ← ofLine_comp, pullback.condition,
    ofLine_comp]
  congr 1
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) X

end Line

section Sequence

variable {p : ℕ} {X : Scheme.{u}} (hX : (p : Γ(X, ⊤)) = 0)

include hX in
/-- If `p` is zero on `X`, then it is zero on every scheme over `X`. -/
theorem natCast_eq_zero (U : Over X) : (p : Γ(U.left, ⊤)) = 0 := by
  have := congrArg U.hom.appTop hX
  rwa [map_natCast, map_zero] at this

variable (X) in
/-- The additive group on the flat site of `X`: the functions on the schemes over `X`. -/
abbrev functionSheaf : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u + 1} :=
  Sheaf.over ⟨functions, isSheaf_functions⟩ X

/-- The map from the locally constant functions with values in the integers modulo `p` to the
functions on the schemes over `X`. -/
def inclusion : (Over.forget X).op ⋙ continuousMapPresheafAb (ULift.{u + 1} (ZMod p)) ⟶
    (functionSheaf X).obj where
  app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun f => ⟨(exists_hasValues (natCast_eq_zero hX U.unop) f).choose⟩) fun f g =>
      congrArg ULift.up (HasValues.unique (exists_hasValues _ _).choose_spec
        ((exists_hasValues _ f).choose_spec.add (exists_hasValues _ g).choose_spec)))
  naturality U V h := by
    ext f
    exact congrArg ULift.up (HasValues.unique
      (exists_hasValues (natCast_eq_zero hX V.unop) (f.comp h.unop.left.base.hom)).choose_spec
      ((exists_hasValues (natCast_eq_zero hX U.unop) f).choose_spec.map h.unop.left _))

variable [Fact p.Prime]

/-- The map `y ↦ y ^ p - y` on the functions on the schemes over `X`. -/
def frobeniusSub : functionSheaf X ⟶ functionSheaf X := ⟨{
  app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun y => ⟨y.down ^ p - y.down⟩) fun a b =>
    congrArg ULift.up (by
      have h := add_pow_char (natCast_eq_zero hX U.unop) a.down b.down
      exact (congrArg (· - (a.down + b.down)) h).trans (add_sub_add_comm _ _ _ _)))
  naturality U V h := by
    ext y
    have h1 (a : Γ(U.unop.left, ⊤)) : h.unop.left.appTop a ^ p - h.unop.left.appTop a =
        h.unop.left.appTop (a ^ p - a) := by
      rw [map_sub, map_pow]
    exact congrArg ULift.up (h1 y.down) }⟩

variable {F : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u + 1}}
  (e : F.obj ≅ (Over.forget X).op ⋙ continuousMapPresheafAb (ULift.{u + 1} (ZMod p)))

/-- The Artin–Schreier sequence of a sheaf `F` that is the constant sheaf `ℤ/p`. -/
def sequence : ShortComplex (Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u + 1}) where
  f := (⟨e.hom ≫ inclusion hX⟩ : F ⟶ functionSheaf X)
  g := frobeniusSub hX
  zero := by
    ext U a
    exact congrArg ULift.up (sub_eq_zero.2
      (exists_hasValues (natCast_eq_zero hX U.unop) (e.hom.app U a)).choose_spec.pow_eq)

/-- The Artin–Schreier sequence is exact in the flat topology. -/
theorem shortExact_sequence : (sequence hX e).ShortExact := by
  have : Sheaf.IsLocallySurjective (sequence hX e).g := by
    refine ⟨fun {U} a => ?_⟩
    obtain ⟨W, q, _, _, _, b, hb⟩ :=
      exists_cover (V := U.left) (Fact.out : p.Prime).one_lt a.down
    rw [GrothendieckTopology.mem_over_iff]
    refine GrothendieckTopology.superset_covering _ ?_
      (Precoverage.generate_mem_toGrothendieck q.singleton_mem_fppfPrecoverage)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    exact (Sieve.overEquiv_iff _ _).2 ⟨⟨b⟩, congrArg ULift.up hb⟩
  refine shortExact_of_sections _ (fun U a a' haa' => ?_) fun U y hy => ?_
  · refine (ConcreteCategory.bijective_of_isIso (e.hom.app U)).1
      (ContinuousMap.coe_injective (X := U.unop.left) (Y := ULift.{u + 1} (ZMod p)) ?_)
    have h := (exists_hasValues (natCast_eq_zero hX U.unop) (e.hom.app U a)).choose_spec
    have h' := (exists_hasValues (natCast_eq_zero hX U.unop) (e.hom.app U a')).choose_spec
    have h1 : (exists_hasValues (natCast_eq_zero hX U.unop) (e.hom.app U a)).choose =
      (exists_hasValues (natCast_eq_zero hX U.unop) (e.hom.app U a')).choose :=
      congrArg ULift.down haa'
    rw [h1] at h
    exact h.values_unique h'
  · obtain ⟨f, hf⟩ := exists_values (hV := natCast_eq_zero hX U.unop)
      (sub_eq_zero.1 (congrArg ULift.down hy))
    refine ⟨e.inv.app U f, ULift.down_injective ?_⟩
    have h := (exists_hasValues (natCast_eq_zero hX U.unop)
      (e.hom.app U (e.inv.app U f))).choose_spec
    refine h.unique ?_
    have h1 : e.hom.app U (e.inv.app U f) = f :=
      ConcreteCategory.congr_hom (e.inv_hom_id_app U) f
    rw [h1]
    exact hf

variable [HasInjectiveResolutions (Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u + 1})]

include hX e in
/-- On a scheme `X` of characteristic `p`, a function `a` on `U` that is not of the form
`b ^ p - b` gives a nonzero class in `H¹(U, ℤ/p)` for the flat topology. -/
theorem not_isZero_rightDerived_one {U : Over X} (a : Γ(U.left, ⊤))
    (ha : ∀ b : Γ(U.left, ⊤), b ^ p - b ≠ a) :
    ¬ IsZero ((((sheafToPresheaf _ _).rightDerived 1).obj F).obj (op U)) := fun h => by
  obtain ⟨b, hb⟩ := surjective_of_isZero_rightDerived_one _ (shortExact_sequence hX e) (op U) h ⟨a⟩
  exact ha b.down (congrArg ULift.down hb)

end Sequence

section AffineLine

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

/-- Over a field, the variable is not of the form `b ^ p - b`, by degrees. -/
theorem pow_sub_ne_X (b : k[X]) : b ^ p - b ≠ X := fun h => by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rcases Nat.eq_zero_or_pos b.natDegree with h0 | h0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 h0
    have := congrArg (fun q => q.coeff 1) h
    rw [← C_pow, ← C_sub, coeff_C_of_ne_zero one_ne_zero, coeff_X_one] at this
    exact zero_ne_one this
  · have h1 : (b ^ p - b).natDegree = p * b.natDegree := by
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_pow]
      rw [natDegree_pow]
      exact lt_mul_of_one_lt_left h0 hp
    rw [h, natDegree_X] at h1
    have := Nat.le_mul_of_pos_right p h0
    lia

/-- The first cohomology group of the affine line over a field of characteristic `p` with values in
`ℤ/p`, in the flat topology, is not zero. -/
theorem not_isZero_affineLine
    [CharP k p] [HasInjectiveResolutions
      (Sheaf (Scheme.fppfTopology.over (Spec (.of k[X]))) AddCommGrpCat.{u + 1})]
    {F : Sheaf (Scheme.fppfTopology.over (Spec (.of k[X]))) AddCommGrpCat.{u + 1}}
    (e : F.obj ≅ (Over.forget _).op ⋙ continuousMapPresheafAb (ULift.{u + 1} (ZMod p))) :
    ¬ IsZero ((((sheafToPresheaf _ _).rightDerived 1).obj F).obj (op (Over.mk (𝟙 _)))) := by
  let φ := (Scheme.ΓSpecIso (.of k[X])).hom
  have hp : (p : Γ(Spec (.of k[X]), ⊤)) = 0 := by
    have h := congrArg (Scheme.ΓSpecIso (.of k[X])).inv (CharP.cast_eq_zero k[X] p)
    rwa [map_natCast, map_zero] at h
  refine not_isZero_rightDerived_one hp e (U := Over.mk (𝟙 _))
    ((Scheme.ΓSpecIso (.of k[X])).inv X) fun b hb => pow_sub_ne_X k p (φ b) ?_
  rw [← map_pow, ← map_sub, hb]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k[X])).inv_hom_id X

end AffineLine

end ComplementaryLemmas.ArtinSchreierClass
