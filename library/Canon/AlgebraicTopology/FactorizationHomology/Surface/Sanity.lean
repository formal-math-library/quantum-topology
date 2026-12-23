import Canon.AlgebraicTopology.FactorizationHomology.Surface
import Canon.Lemmas.InternalEnd.Basic
import Canon.Models.FlatTorusCorners
import Canon.Models.MobiusBandCorners
import Canon.Models.QuadrantScaling
import Canon.Models.SquareCorners
import Canon.Models.TwoChartQuadrant
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic

/-!
# Tests for oriented surfaces with corners and for internal endomorphism algebras

`IsInternalEnd O` is read against the algebra of internal endomorphisms `TensorCat.InternalEnd`
of the library, against the unit object of a monoidal category acting on itself (the moduli
algebra of the disc is the unit algebra), and against the category of types acting on itself,
where the internal endomorphism algebra of a type is the monoid of its self-maps.

`OrientedMfldCorners`, the oriented surfaces with corners and their oriented embeddings, is read
on the quadrant `ℝ²_{≥0}`: the scalings are oriented embeddings joined to the identity by an
isotopy, the identity is not an oriented embedding into the quadrant with the opposite
orientation, and a constant map is not an embedding.  In general the Jacobian sign of an oriented
embedding is the product of the two orientation signs, a connected chart domain carries only two
orientations, and the disjoint union is not a coproduct, as two copies of the quadrant do not fold
onto it.  The empty surface is initial: it has exactly one oriented embedding into each.  The
quadrant with the two charts `id` and `(x, y) ↦ (y, x)`, which overlap everywhere and induce
opposite orientations, is an oriented surface isomorphic to the quadrant; its sign, recorded
against the preferred charts, takes both values, and the constant sign `1` is not an orientation
of it.  Two compact examples are the torus, a closed surface, and the square, whose sign takes
both values and which has four corners.  The open Möbius band, a Hausdorff paracompact smooth
surface, is not one: it carries no orientation sign.
-/

namespace SurfaceSanity

universe v₁ u₁ v₂ u₂ u

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

section General

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction A M] {O : M}

/-- The evaluation of an internal endomorphism algebra: its action on the object. -/
abbrev ev (E : IsInternalEnd (A := A) O) : E.algebra.X ⊙ₗ O ⟶ O :=
  letI := E.modObj
  ModObj.smul

/-- The universal property: every morphism `a ⊙ₗ O ⟶ O` factors through the evaluation by
exactly one morphism from `a` to the algebra. -/
theorem existsUnique_actionHomLeft_comp_ev (E : IsInternalEnd (A := A) O) {a : A}
    (g : a ⊙ₗ O ⟶ O) : ∃! f : a ⟶ E.algebra.X, f ⊵ₗ O ≫ ev E = g :=
  (E.bijective a).existsUnique g

/-! ### Agreement with the algebra of internal endomorphisms `TensorCat.InternalEnd` -/

/-- An internal endomorphism algebra gives an algebra of internal endomorphisms in the sense of
`TensorCat.InternalEnd`, on the same object and with the same structure of monoid object. -/
noncomputable def toInternalEnd (E : IsInternalEnd (A := A) O) : TensorCat.InternalEnd A O where
  obj := E.algebra.X
  homEquiv Z := (Equiv.ofBijective _ (E.bijective Z)).symm
  homEquiv_naturality {Z Z'} f g := by
    rw [Equiv.symm_apply_eq]
    change _ = (f ≫ _) ⊵ₗ O ≫ _
    rw [comp_actionHomLeft, Category.assoc]
    congr 1
    exact ((Equiv.ofBijective _ (E.bijective Z')).apply_symm_apply g).symm
  monObj := E.algebra.mon
  mul_one_eq := by
    have hev : (Equiv.ofBijective _ (E.bijective E.algebra.X)).symm.symm (𝟙 E.algebra.X) =
        ev E := by
      change 𝟙 _ ⊵ₗ O ≫ ev E = ev E
      rw [id_actionHomLeft, Category.id_comp]
    constructor
    · rw [Equiv.eq_symm_apply, hev]
      let _ := E.modObj
      exact ModObj.mul_smul (M := E.algebra.X) O
    · rw [Equiv.eq_symm_apply]
      let _ := E.modObj
      exact ModObj.one_smul (M := E.algebra.X) O

/-- An algebra of internal endomorphisms in the sense of `TensorCat.InternalEnd` gives an
internal endomorphism algebra, on the same object, acting by the evaluation. -/
def ofInternalEnd (E : TensorCat.InternalEnd A O) : IsInternalEnd (A := A) O where
  algebra := { X := E.obj, mon := E.monObj }
  modObj := { smul := E.ev, one_smul := E.one_ev, mul_smul := E.mul_ev }
  bijective a := by
    have h : (fun f : a ⟶ E.obj => f ⊵ₗ O ≫ E.ev) = (E.homEquiv a).symm :=
      funext fun f => (E.toInternalHom.homEquiv_symm_apply f).symm
    exact h ▸ (E.homEquiv a).symm.bijective

/-- The two passages keep the algebra: its object and its structure of monoid object. -/
theorem toInternalEnd_obj_monObj (E : IsInternalEnd (A := A) O) :
    ({ X := (toInternalEnd E).obj, mon := (toInternalEnd E).monObj } : Mon A) = E.algebra :=
  rfl

/-- The evaluation of `TensorCat.InternalEnd` is the action of the algebra on the object. -/
theorem toInternalEnd_ev (E : IsInternalEnd (A := A) O) : (toInternalEnd E).ev = ev E := by
  change 𝟙 _ ⊵ₗ O ≫ ev E = ev E
  rw [id_actionHomLeft, Category.id_comp]

/-- Going to `TensorCat.InternalEnd` and back returns the algebra. -/
theorem ofInternalEnd_toInternalEnd_algebra (E : IsInternalEnd (A := A) O) :
    (ofInternalEnd (toInternalEnd E)).algebra = E.algebra :=
  rfl

/-- Going to `TensorCat.InternalEnd` and back returns the action on the object. -/
theorem ev_ofInternalEnd_toInternalEnd (E : IsInternalEnd (A := A) O) :
    ev (ofInternalEnd (toInternalEnd E)) = ev E :=
  toInternalEnd_ev E

/-- An object has an internal endomorphism algebra exactly when it has an algebra of internal
endomorphisms in the sense of `TensorCat.InternalEnd`. -/
theorem nonempty_isInternalEnd_iff_nonempty_internalEnd :
    Nonempty (IsInternalEnd (A := A) O) ↔ Nonempty (TensorCat.InternalEnd A O) :=
  ⟨fun ⟨E⟩ => ⟨toInternalEnd E⟩, fun ⟨E⟩ => ⟨ofInternalEnd E⟩⟩

/-- The internal endomorphism algebra is unique: two of them for the same object are isomorphic
as monoid objects, by an isomorphism that carries one action on the object to the other. -/
theorem exists_mon_iso (E E' : IsInternalEnd (A := A) O) :
    ∃ i : E.algebra ≅ E'.algebra, i.hom.hom ⊵ₗ O ≫ ev E' = ev E := by
  obtain ⟨i, hi⟩ := TensorCat.InternalEnd.exists_mon_iso (toInternalEnd E) (toInternalEnd E')
  rw [toInternalEnd_ev, toInternalEnd_ev] at hi
  exact ⟨i, hi⟩

end General

/-! ### The unit object: the moduli algebra of the disc -/

section Unit

variable (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]

/-- For a monoidal category acting on itself, the unit algebra is an internal endomorphism
algebra of the unit object, acting by the unit constraint. -/
def unitIsInternalEnd : IsInternalEnd (A := A) (M := A) (𝟙_ A) where
  algebra := Mon.trivial A
  modObj := inferInstanceAs (ModObj (𝟙_ A) (𝟙_ A))
  bijective a := by
    have h : (fun f : a ⟶ 𝟙_ A => f ▷ 𝟙_ A ≫ (λ_ (𝟙_ A)).hom) = (ρ_ a).symm.homFromEquiv :=
      funext fun f => by
        change f ▷ 𝟙_ A ≫ (λ_ (𝟙_ A)).hom = (ρ_ a).hom ≫ f
        rw [unitors_equal, rightUnitor_naturality]
    exact h ▸ (ρ_ a).symm.homFromEquiv.bijective

/-- The degenerate case of the source: every internal endomorphism algebra of the unit object,
for a monoidal category acting on itself, is isomorphic to the unit algebra. -/
theorem nonempty_algebra_iso_trivial (E : IsInternalEnd (A := A) (M := A) (𝟙_ A)) :
    Nonempty (E.algebra ≅ Mon.trivial A) :=
  (exists_mon_iso E (unitIsInternalEnd A)).elim fun i _ => ⟨i⟩

end Unit

/-! ### Types: the monoid of self-maps -/

section Types

/-- For the category of types acting on itself by the product, the monoid of self-maps of a type
`X` under composition, acting on `X` by evaluation, is an internal endomorphism algebra of `X`. -/
noncomputable def typeEnd (X : Type u) : IsInternalEnd (A := Type u) (M := Type u) X where
  algebra := MonTypeEquivalenceMon.inverse.obj (MonCat.of (Function.End X))
  modObj :=
    { smul := ↾fun p : Function.End X × X => p.1 p.2
      one_smul := by
        ext ⟨u, x⟩
        rfl
      mul_smul := by
        ext ⟨⟨f, g⟩, x⟩
        rfl }
  bijective a := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun g => ↾fun z : a => (fun x : X => g (z, x) : Function.End X), fun f => ?_, fun g => ?_⟩
    · ext z
      rfl
    · ext ⟨z, x⟩
      rfl

/-- The bijection under an isomorphism of monoid objects in types. -/
noncomputable def equivOfMonIso {X Y : Mon Type} (i : X ≅ Y) : X.X ≃ Y.X :=
  ((Mon.forget Type).mapIso i).toEquiv

/-- A value: every internal endomorphism algebra of the two-element type has four elements, the
four self-maps of `Bool`. -/
theorem card_algebra_bool (E : IsInternalEnd (A := Type) (M := Type) Bool) :
    Nat.card E.algebra.X = 4 := by
  obtain ⟨i, -⟩ := exists_mon_iso E (typeEnd Bool)
  refine (Nat.card_congr (equivOfMonIso i)).trans ?_
  change Nat.card (Bool → Bool) = 4
  rw [Nat.card_eq_fintype_card]
  rfl

/-- A value: no internal endomorphism algebra of the two-element type is commutative, since the
two constant self-maps of `Bool` do not commute. -/
theorem not_isCommMonObj_algebra_bool (E : IsInternalEnd (A := Type) (M := Type) Bool) :
    ¬ IsCommMonObj E.algebra.X := by
  intro hc
  obtain ⟨i, -⟩ := exists_mon_iso (typeEnd Bool) E
  let t : Function.End Bool := fun _ => true
  let f : Function.End Bool := fun _ => false
  have h1 : μ[E.algebra.X] (i.hom.hom t, i.hom.hom f) = i.hom.hom (t * f) :=
    (ConcreteCategory.congr_hom (CC := fun X ↦ X) (IsMonHom.mul_hom i.hom.hom) (t, f)).symm
  have h2 : μ[E.algebra.X] (i.hom.hom f, i.hom.hom t) = i.hom.hom (f * t) :=
    (ConcreteCategory.congr_hom (CC := fun X ↦ X) (IsMonHom.mul_hom i.hom.hom) (f, t)).symm
  have h3 : μ[E.algebra.X] (i.hom.hom f, i.hom.hom t) =
      μ[E.algebra.X] (i.hom.hom t, i.hom.hom f) :=
    ConcreteCategory.congr_hom (CC := fun X ↦ X) (IsCommMonObj.mul_comm E.algebra.X)
      (i.hom.hom t, i.hom.hom f)
  have h4 : i.hom.hom (t * f) = i.hom.hom (f * t) := h1.symm.trans (h3.symm.trans h2)
  have h5 : t * f = f * t := (equivOfMonIso i).injective h4
  exact absurd (congrFun h5 true) (by decide)

/-- Something that is not an internal endomorphism algebra: the unit algebra, a one-element
monoid, is not an internal endomorphism algebra of the two-element type. -/
theorem not_nonempty_algebra_iso_trivial_bool (E : IsInternalEnd (A := Type) (M := Type) Bool) :
    ¬ Nonempty (E.algebra ≅ Mon.trivial Type) := by
  rintro ⟨i⟩
  have h := (Nat.card_congr (equivOfMonIso i)).symm.trans (card_algebra_bool E)
  change Nat.card PUnit = 4 at h
  rw [Nat.card_unique] at h
  exact absurd h (by decide)

end Types

section Oriented

open QuadrantScaling

/-! ### Orientations -/

/-- An oriented embedding is applied as the map under it. -/
theorem coe_hom {M N : OrientedMfldCorners} (f : M ⟶ N) : ⇑f = f.1 :=
  rfl

/-- The Jacobian sign of an oriented embedding at a point is the product of the orientation signs
at the point and at its image: where the two signs agree the Jacobian is positive, where they
differ it is negative. -/
theorem cornerJacobianSign_hom {M N : OrientedMfldCorners} (f : M ⟶ N) (x : M.carrier) :
    cornerJacobianSign f x = N.sign (f x) * M.sign x := by
  have h : ∀ s : SignType, s ≠ 0 → ∀ t : SignType, t = s * t * s := by decide
  change cornerJacobianSign f.1 x = N.sign (f.1 x) * M.sign x
  rw [f.2.2.2 x]
  exact h _ (M.sign_ne_zero x) _

/-- An oriented embedding with positive Jacobian at a point has the same orientation sign at the
point and at its image. -/
theorem sign_eq_of_cornerJacobianSign_eq_one {M N : OrientedMfldCorners} (f : M ⟶ N)
    (x : M.carrier) (h : cornerJacobianSign f x = 1) : N.sign (f x) = M.sign x := by
  change N.sign (f.1 x) = M.sign x
  rw [f.2.2.2 x]
  exact (congrArg (M.sign x * ·) h).trans (_root_.mul_one _)

/-- The quadrant `ℝ²_{≥0}` with the opposite orientation: the constant sign `-1`. -/
noncomputable def quadrantOp : OrientedMfldCorners where
  carrier := EuclideanQuadrant 2
  sign _ := -1
  sign_ne_zero _ := by decide
  eventually_eq e he x _ := .of_forall fun y => by
    obtain rfl := chartedSpaceSelf_atlas.1 he
    rw [cornerJacobianSign_refl, cornerJacobianSign_refl]

/-- Orientations matter: the identity map of the quadrant is not an oriented embedding of the
quadrant into the quadrant with the opposite orientation. -/
theorem not_hom_id_quadrantOp : ¬ ∃ f : quadrant ⟶ quadrantOp, ⇑f = id := by
  rintro ⟨f, hf⟩
  have h := cornerJacobianSign_hom f pt
  rw [hf] at h
  have h1 : cornerJacobianSign (id : EuclideanQuadrant 2 → EuclideanQuadrant 2) pt = 1 :=
    cornerJacobianSign_refl pt
  erw [h1] at h
  exact absurd h (by decide)

/-- Orientation reversal: every oriented surface has an opposite, the same surface with the negated
sign, and the identity, a diffeomorphism of Jacobian sign `+1`, reverses the orientation signs. -/
theorem exists_opposite (M : OrientedMfldCorners) :
    ∃ (N : OrientedMfldCorners) (e : Diffeomorph (modelWithCornersEuclideanQuadrant 2)
      (modelWithCornersEuclideanQuadrant 2) M.carrier N.carrier ((⊤ : ℕ∞) : WithTop ℕ∞)),
      ∀ x, cornerJacobianSign e x = 1 ∧ N.sign (e x) = -M.sign x := by
  have h₀ : ∀ s : SignType, s ≠ 0 → -s ≠ 0 := by decide
  have h₁ : ∀ a b c d : SignType, a * b = c * d → -a * b = -c * d := by decide
  refine ⟨{ carrier := M.carrier
            sign := fun x => -M.sign x
            sign_ne_zero := fun x => h₀ _ (M.sign_ne_zero x)
            eventually_eq := fun e he x hx => ?_ }, Diffeomorph.refl _ _ _, fun x => ⟨?_, rfl⟩⟩
  · filter_upwards [M.eventually_eq e he x hx] with y hy
    exact h₁ _ _ _ _ hy
  · unfold cornerJacobianSign
    erw [mfderiv_id]
    exact (congrArg _ LinearMap.det_id).trans sign_one

/-- A connected chart domain carries only two orientations: on a connected surface covered by
one chart, the orientation sign relative to that chart is the same at all points. -/
theorem sign_mul_cornerJacobianSign_const (M : OrientedMfldCorners) [PreconnectedSpace M.carrier]
    (e : OpenPartialHomeomorph M.carrier (EuclideanQuadrant 2))
    (he : e ∈ atlas (EuclideanQuadrant 2) M.carrier) (hs : e.source = Set.univ)
    (x y : M.carrier) :
    M.sign x * cornerJacobianSign e x = M.sign y * cornerJacobianSign e y := by
  have h : IsLocallyConstant fun z => M.sign z * cornerJacobianSign e z :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      M.eventually_eq e he z (hs ▸ Set.mem_univ z)
  exact h.apply_eq_of_preconnectedSpace x y

/-! ### A surface with two overlapping charts -/

/-- An oriented surface, isomorphic to the quadrant, with two charts that overlap everywhere and
induce opposite orientations: the quadrant with the identity and the exchange of the two
coordinates for charts. -/
theorem exists_atlas_cornerJacobianSign_neg :
    ∃ (M : OrientedMfldCorners) (_ : quadrant ≅ M)
      (e e' : OpenPartialHomeomorph M.carrier (EuclideanQuadrant 2)),
      e ∈ atlas (EuclideanQuadrant 2) M.carrier ∧ e' ∈ atlas (EuclideanQuadrant 2) M.carrier ∧
        e.source = Set.univ ∧ e'.source = Set.univ ∧
          ∀ x, cornerJacobianSign e' x = -cornerJacobianSign e x :=
  ⟨twoChartQuadrant, TwoChartQuadrant.ofQuadrantIso, TwoChartQuadrant.idChart,
    TwoChartQuadrant.swapChart, TwoChartQuadrant.idChart_mem_atlas,
    TwoChartQuadrant.swapChart_mem_atlas, rfl, rfl,
    TwoChartQuadrant.cornerJacobianSign_swapChart_eq_neg⟩

/-- The orientation sign is recorded against the preferred charts, so it need not be constant on
a connected surface: the quadrant with the two charts is isomorphic to the quadrant by the
identity map, and its sign is `1` at the corner, where the preferred chart is the identity, and
`-1` at the point `(1, 0)`, where the preferred chart exchanges the coordinates. -/
theorem exists_iso_quadrant_sign_ne :
    ∃ (M : OrientedMfldCorners) (f : quadrant ≅ M),
      M.sign (f.hom ⟨0, fun _ => le_rfl⟩) = 1 ∧ M.sign (f.hom pt) = -1 :=
  ⟨twoChartQuadrant, TwoChartQuadrant.ofQuadrantIso,
    if_pos (TwoChartQuadrant.coord_corner.trans_lt one_pos),
    if_neg (TwoChartQuadrant.coord_edgePoint.symm ▸ lt_irrefl (1 : ℝ))⟩

/-- On the two-chart quadrant the constant sign `1` does not satisfy the law of an
orientation sign: against the identity chart the sign would have to change across the line where
the preferred chart changes. -/
theorem not_eventually_eq_one_twoChartQuadrant
    [ch : ChartedSpace (EuclideanQuadrant 2) TwoChartQuadrant]
    (hch : ch = TwoChartQuadrant.chartedSpace) (sign : TwoChartQuadrant → SignType)
    (hsign : ∀ x, sign x = 1)
    (hlaw : ∀ e ∈ atlas (EuclideanQuadrant 2) TwoChartQuadrant, ∀ x ∈ e.source,
      ∀ᶠ y in nhds x, sign y * cornerJacobianSign e y = sign x * cornerJacobianSign e x) :
    False := by
  subst hch
  refine TwoChartQuadrant.not_eventually_cornerJacobianSign_idChart ?_
  filter_upwards [hlaw TwoChartQuadrant.idChart TwoChartQuadrant.idChart_mem_atlas
    TwoChartQuadrant.edgePoint (Set.mem_univ _)] with y hy
  rwa [hsign, hsign, _root_.one_mul, _root_.one_mul] at hy

/-- Something that is not an oriented surface: the quadrant with the two charts and the constant
sign `1`.  No oriented surface has the points, the topology and the charts of the two-chart
quadrant and the sign `1` at every point: against the identity chart the sign would have to
change across the line where the preferred chart changes. -/
theorem not_exists_sign_one_twoChartQuadrant :
    ¬ ∃ M : OrientedMfldCorners, ∃ _ : M.carrier = TwoChartQuadrant,
      HEq M.str (inferInstance : TopologicalSpace TwoChartQuadrant) ∧
        HEq M.charted (inferInstance : ChartedSpace (EuclideanQuadrant 2) TwoChartQuadrant) ∧
          ∀ x, M.sign x = 1 := by
  rintro ⟨⟨carrier, sign, h₀, hlaw⟩, h, h₁, h₂, h₃⟩
  dsimp only at h h₁ h₂ h₃
  subst h
  obtain rfl := eq_of_heq h₁
  exact not_eventually_eq_one_twoChartQuadrant (eq_of_heq h₂) sign h₃ hlaw

/-! ### A closed surface, a surface with four corners, a non-orientable surface -/

/-- The torus is an oriented surface, closed: compact, connected and without boundary, with the
constant sign `1` against its angle charts. -/
theorem torus_closed :
    CompactSpace Canon.Models.FlatTorusCorners.torus.carrier ∧
      ConnectedSpace Canon.Models.FlatTorusCorners.torus.carrier ∧
      (modelWithCornersEuclideanQuadrant 2).boundary
        Canon.Models.FlatTorusCorners.torus.carrier = ∅ ∧
      ∀ x, Canon.Models.FlatTorusCorners.torus.sign x = 1 :=
  ⟨inferInstanceAs (CompactSpace FlatTorus.Tor), inferInstanceAs (ConnectedSpace FlatTorus.Tor),
    FlatTorus.boundary_eq, fun _ => rfl⟩

/-- The square is an oriented surface with four corners: compact, of corner index `2` at its four
vertices, with sign `1` at `(0, 0)` and `-1` at `(1, 0)`, where the preferred chart reverses
one side. -/
theorem square_corners :
    CompactSpace Canon.Models.SquareCorners.square.carrier ∧
      (∀ a b : unitInterval, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        ChartedSpace.cornerIndex (m := 2) (SquareTwoBordism.pt a b) = 2) ∧
      Canon.Models.SquareCorners.square.sign (SquareTwoBordism.pt 0 0) = 1 ∧
      Canon.Models.SquareCorners.square.sign (SquareTwoBordism.pt 1 0) = -1 := by
  refine ⟨inferInstanceAs (CompactSpace SquareTwoBordism.Sq),
    fun a b => SquareTwoBordism.cornerIndex_pt_of_ends, ?_, ?_⟩ <;>
  · change SignType.sign ((if ((_ : unitInterval) : ℝ) < 1 then (1 : ℝ) else -1) *
      if ((_ : unitInterval) : ℝ) < 1 then (1 : ℝ) else -1) = _
    norm_num [SquareTwoBordism.sc, SquareTwoBordism.tc, SquareTwoBordism.pt]

open Canon.Models.MobiusBand in
/-- No sign on the Möbius band satisfies the law of an orientation sign. -/
theorem not_law_mobiusBand [ch : ChartedSpace (EuclideanQuadrant 2) Band]
    (hch : ch = Canon.Models.MobiusBandCorners.chartedSpace)
    (sign : Band → SignType) (h₀ : ∀ x, sign x ≠ 0)
    (hlaw : ∀ e ∈ atlas (EuclideanQuadrant 2) Band, ∀ x ∈ e.source,
      ∀ᶠ y in nhds x, sign y * cornerJacobianSign e y = sign x * cornerJacobianSign e x) :
    False := by
  subst hch
  exact Canon.Models.MobiusBandCorners.not_exists_sign ⟨sign, h₀, hlaw⟩

open Canon.Models.MobiusBand in
/-- Something that is not an oriented surface: the open Möbius band is a Hausdorff paracompact
smooth surface charted on the quadrant, and no oriented surface has its points, its topology and
its charts. -/
theorem mobiusBand_no_orientedMfldCorners :
    (T2Space Band ∧ ParacompactSpace Band ∧
        IsManifold (modelWithCornersEuclideanQuadrant 2) ((⊤ : ℕ∞) : WithTop ℕ∞) Band) ∧
      ¬ ∃ M : OrientedMfldCorners, ∃ _ : M.carrier = Band,
        HEq M.str (inferInstance : TopologicalSpace Band) ∧
          HEq M.charted (inferInstance : ChartedSpace (EuclideanQuadrant 2) Band) := by
  refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, ?_⟩
  rintro ⟨⟨carrier, sign, h₀, hlaw⟩, h, h₁, h₂⟩
  dsimp only at h h₁ h₂
  subst h
  obtain rfl := eq_of_heq h₁
  exact not_law_mobiusBand (eq_of_heq h₂) sign h₀ hlaw

/-! ### The quadrant and its oriented embeddings -/

/-- The scaling by `2` moves the point `(1, 0)` of the quadrant. -/
theorem scale_two_pt_ne : scale 2 zero_le_two pt ≠ pt := fun e => by
  have h := congrArg (fun x : EuclideanQuadrant 2 => x.1 0) e
  simp only [scale, pt, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul,
    _root_.mul_one] at h
  norm_num at h

/-- The quadrant has oriented embeddings into itself other than the identity: the scaling by
`2`. -/
theorem scaleHom_two_ne_id : scaleHom 2 two_pos ≠ 𝟙 quadrant := fun e =>
  scale_two_pt_ne (congrArg (fun f : quadrant ⟶ quadrant => f pt) e)

/-- The oriented embeddings form a space in which isotopies are paths: the identity of the
quadrant and the scaling by `2` are joined by the path of the scalings by `1 + t`. -/
theorem joined_id_scaleHom_two : Joined (𝟙 quadrant) (scaleHom 2 two_pos) :=
  ⟨scalePath⟩

/-- The value of an oriented embedding at a point depends continuously on the embedding. -/
theorem continuous_eval_hom (M N : OrientedMfldCorners) (x : M.carrier) :
    Continuous fun f : M ⟶ N => f x :=
  (continuous_eval_const (F := C(M.carrier, N.carrier)) x).comp (continuous_induced_dom
    (f := fun f : M ⟶ N => (⟨f.1, f.2.1.continuous⟩ : C(M.carrier, N.carrier))))

/-- An oriented embedding is injective. -/
theorem hom_injective {M N : OrientedMfldCorners} (f : M ⟶ N) : Function.Injective f :=
  f.2.1.injective

/-- A constant map of the quadrant is not an oriented embedding. -/
theorem not_hom_const : ¬ ∃ f : quadrant ⟶ quadrant, ∀ x, f x = pt := by
  rintro ⟨f, hf⟩
  exact scale_two_pt_ne (hom_injective f ((hf _).trans (hf _).symm))

/-- Composition of oriented embeddings is composition of maps, and the identity is the identity
map. -/
theorem comp_apply {M N P : OrientedMfldCorners} (f : M ⟶ N) (g : N ⟶ P) (x : M.carrier) :
    (f ≫ g) x = g (f x) ∧ (𝟙 M : M ⟶ M) x = x :=
  ⟨rfl, rfl⟩

/-! ### Disjoint unions -/

/-- The two inclusions into a disjoint union are the inclusions of the summands, and the
orientation sign of the union is that of the summand on each of them. -/
theorem inl_apply (M N : OrientedMfldCorners) (x : M.carrier) (y : N.carrier) :
    (OrientedMfldCorners.inl M N x = Sum.inl x ∧ OrientedMfldCorners.inr M N y = Sum.inr y) ∧
      (OrientedMfldCorners.disjointUnion M N).sign (Sum.inl x) = M.sign x ∧
      (OrientedMfldCorners.disjointUnion M N).sign (Sum.inr y) = N.sign y :=
  ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The disjoint union is not a coproduct of oriented surfaces, since the maps are embeddings:
no oriented embedding folds two copies of the quadrant onto the quadrant. -/
theorem not_exists_fold_quadrant :
    ¬ ∃ f : OrientedMfldCorners.disjointUnion quadrant quadrant ⟶ quadrant,
      OrientedMfldCorners.inl quadrant quadrant ≫ f = 𝟙 quadrant ∧
        OrientedMfldCorners.inr quadrant quadrant ≫ f = 𝟙 quadrant := by
  rintro ⟨f, h₁, h₂⟩
  have e₁ : f (Sum.inl pt) = pt := congrArg (fun g : quadrant ⟶ quadrant => g pt) h₁
  have e₂ : f (Sum.inr pt) = pt := congrArg (fun g : quadrant ⟶ quadrant => g pt) h₂
  exact Sum.inl_ne_inr (hom_injective f (e₁.trans e₂.symm))

/-! ### The empty surface -/

/-- The empty surface is initial: into every surface it has an oriented embedding, the empty
map, and no other. -/
theorem nonempty_unique_hom_empty (M : OrientedMfldCorners) :
    Nonempty (Unique (OrientedMfldCorners.empty ⟶ M)) :=
  ⟨{ default := ⟨fun x => x.elim, .of_isEmpty _, fun x => x.elim, fun x => x.elim⟩
     uniq := fun _ => Subtype.ext (funext fun x => x.elim) }⟩

/-- Any two oriented embeddings of the empty surface into a surface are equal; so the only
endomorphism of the empty surface is its identity. -/
theorem hom_empty_ext {M : OrientedMfldCorners} (f g : OrientedMfldCorners.empty ⟶ M) : f = g :=
  Subtype.ext (funext fun x => x.elim)

/-- Nothing embeds a non-empty surface into the empty one: there is no oriented embedding of the
quadrant into the empty surface. -/
theorem isEmpty_hom_quadrant_empty : IsEmpty (quadrant ⟶ OrientedMfldCorners.empty) :=
  ⟨fun f => (f pt).elim⟩

/-- No oriented embedding of the empty surface into the quadrant is an isomorphism. -/
theorem not_isIso_of_empty_quadrant (f : OrientedMfldCorners.empty ⟶ quadrant) : ¬ IsIso f :=
  fun _ => isEmpty_hom_quadrant_empty.false (inv f)

end Oriented

end SurfaceSanity
