/-
Tests for the category of based bundles.
-/
import Canon.FiniteGauge.BasedBundle
import Canon.FiniteGauge.PrincipalBundle.Sanity

/-!
# Tests for `FiniteGauge.BasedBundle.category`

* A morphism of based bundles is a map of bundles that carries chosen points to chosen points;
  identities and composites are those of maps of bundles, and the chosen points lie over the
  marked points, so chosen points over distinct marked points are distinct.
* Every morphism is an isomorphism.  Over a connected base with a marked point there is at most
  one morphism between two based bundles, and the only automorphism is the identity.
* With one marked point on a connected, locally path-connected base, two based bundles are joined
  by a morphism exactly when their holonomies at the chosen points are equal, and over a
  connected manifold every homomorphism from the fundamental group is such a holonomy.
* The source's examples: the double cover of the circle `ℝ/ℤ` with the points `1/8`, `3/8` over
  the marked points `1/4`, `3/4`; the half turn is a morphism to the same bundle with the points
  `5/8`, `7/8`, and it is not an automorphism of the first based bundle.
* The trivial bundle with chosen points: two choices give isomorphic based bundles exactly when
  they differ by a left translation.
* The source's setting: the marked points of a space whose boundary circles are parametrised.
* Without marked points a based bundle is a bundle, with the same morphisms.
-/

namespace FiniteGauge

namespace BasedBundle

universe u v w

open CategoryTheory MulOpposite _root_.FiniteGauge.PrincipalBundleB

section General

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {ι : Type w} {y : ι → X}
  {Q Q' Q'' : BasedBundle Γ y}

/-- A morphism of based bundles carries the chosen points to the chosen points. -/
theorem hom_toFun_point (f : Q ⟶ Q') (i : ι) :
    PrincipalBundleB.Hom.toFun f.hom (Q.point i) = Q'.point i :=
  f.map_point i

/-- The identity of a based bundle is the identity of its bundle. -/
theorem id_hom (Q : BasedBundle Γ y) : Hom.hom (𝟙 Q) = 𝟙 Q.bundle :=
  rfl

/-- Morphisms of based bundles compose as maps of bundles. -/
theorem comp_hom (f : Q ⟶ Q') (g : Q' ⟶ Q'') : Hom.hom (f ≫ g) = f.hom ≫ g.hom :=
  rfl

/-- A morphism of based bundles is determined by its map of bundles. -/
theorem hom_injective : Function.Injective (fun f : Q ⟶ Q' => f.hom) :=
  fun _ _ h => Hom.ext h

/-- A map of bundles that carries the chosen points to the chosen points is a morphism of based
bundles. -/
theorem exists_hom_eq (φ : Q.bundle ⟶ Q'.bundle)
    (hφ : ∀ i, PrincipalBundleB.Hom.toFun φ (Q.point i) = Q'.point i) :
    ∃ f : Q ⟶ Q', f.hom = φ :=
  ⟨⟨φ, hφ⟩, rfl⟩

/-- The chosen points of a based bundle over distinct marked points are distinct. -/
theorem point_ne_of_ne (Q : BasedBundle Γ y) {i j : ι} (h : y i ≠ y j) :
    Q.point i ≠ Q.point j :=
  fun hij => h ((Q.proj_point i).symm.trans ((congrArg Q.bundle.proj hij).trans (Q.proj_point j)))

/-- The group moves the chosen point over a marked point to the other points of the fibre over
this marked point. -/
theorem proj_smul_point (Q : BasedBundle Γ y) (g : Γ) (i : ι) :
    Q.bundle.proj (op g • Q.point i) = y i :=
  (Q.bundle.isQuotientCoveringMap.map_smul (op g)).trans (Q.proj_point i)

/-- Every morphism of based bundles is an isomorphism: the inverse map of bundles carries the
chosen points back. -/
theorem isIso_hom (f : Q ⟶ Q') : IsIso f := by
  have hf := PrincipalBundleB.isIso_hom f.hom
  have hinv : ∀ i, PrincipalBundleB.Hom.toFun (inv f.hom) (Q'.point i) = Q.point i := fun i => by
    rw [← f.map_point i]
    exact congrFun (congrArg PrincipalBundleB.Hom.toFun (IsIso.hom_inv_id f.hom)) (Q.point i)
  exact ⟨⟨⟨inv f.hom, hinv⟩, Hom.ext (IsIso.hom_inv_id f.hom), Hom.ext (IsIso.inv_hom_id f.hom)⟩⟩

/-- Over a connected base with a marked point, there is at most one morphism between two based
bundles. -/
theorem subsingleton_hom [PreconnectedSpace X] [Nonempty ι] (Q Q' : BasedBundle Γ y) :
    Subsingleton (Q ⟶ Q') := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨fun f g => Hom.ext (hom_eq_of_apply_eq f.hom g.hom (Q.point i)
    ((f.map_point i).trans (g.map_point i).symm))⟩

/-- Over a connected base with a marked point, the only automorphism of a based bundle is the
identity. -/
theorem aut_eq_id [PreconnectedSpace X] [Nonempty ι] (f : Q ⟶ Q) : f = 𝟙 Q :=
  (subsingleton_hom Q Q).elim f (𝟙 Q)

end General

section Holonomy

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {ι : Type w} {y : ι → X}

/-- The holonomy of a based bundle at its chosen point over the marked point `y i`. -/
noncomputable abbrev holonomy (Q : BasedBundle Γ y) (i : ι) : FundamentalGroup X (y i) →* Γ :=
  Q.bundle.holonomy ⟨Q.point i, Q.proj_point i⟩

/-- A morphism of based bundles preserves the holonomy at every chosen point: the holonomies are
equal, not only conjugate. -/
theorem holonomy_eq_of_hom {Q Q' : BasedBundle Γ y} (f : Q ⟶ Q') (i : ι) :
    Q'.holonomy i = Q.holonomy i := by
  have h := PrincipalBundleB.holonomy_eq_of_hom f.hom
    (⟨Q.point i, Q.proj_point i⟩ : Q.bundle.proj ⁻¹' {y i})
  refine Eq.trans ?_ h
  change Q'.bundle.holonomy ⟨Q'.point i, Q'.proj_point i⟩ = _
  congr 1
  exact Subtype.ext (f.map_point i).symm

/-- With one marked point on a connected, locally path-connected base, two based bundles are
joined by a morphism exactly when their holonomies at the chosen points are equal. -/
theorem nonempty_hom_iff_holonomy_eq [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [Unique ι] (Q Q' : BasedBundle Γ y) :
    Nonempty (Q ⟶ Q') ↔ Q.holonomy default = Q'.holonomy default := by
  constructor
  · rintro ⟨f⟩
    exact (holonomy_eq_of_hom f default).symm
  · intro h
    obtain ⟨φ, hφ, -⟩ := (existsUnique_hom_apply_eq_iff Q.bundle Q'.bundle
      (⟨Q.point default, Q.proj_point default⟩ : Q.bundle.proj ⁻¹' {y default})
      (⟨Q'.point default, Q'.proj_point default⟩ : Q'.bundle.proj ⁻¹' {y default})).mpr h
    exact ⟨⟨φ, fun i => by rw [Unique.eq_default i]; exact hφ⟩⟩

/-- Over a connected manifold with one marked point, every homomorphism from the fundamental
group at the marked point to `Γ` is the holonomy of a based bundle. -/
theorem exists_holonomy_eq (n : ℕ) [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [Unique ι] (β : FundamentalGroup X (y default) →* Γ) :
    ∃ Q : BasedBundle Γ y, Q.holonomy default = β := by
  obtain ⟨P, e, he⟩ := exists_holonomy_eq_of_chartedSpace n β
  exact ⟨⟨P, fun _ => e, fun i => by rw [Unique.eq_default i]; exact e.2⟩, he⟩

/-- Over a connected manifold with one marked point, the isomorphism classes of based bundles
correspond to the homomorphisms from the fundamental group at the marked point to `Γ`, by the
holonomy at the chosen point. -/
theorem exists_isoClass_equiv_monoidHom (n : ℕ) [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [Unique ι] :
    ∃ e : Quotient (isIsomorphicSetoid (BasedBundle Γ y)) ≃ (FundamentalGroup X (y default) →* Γ),
      ∀ Q : BasedBundle Γ y, e (Quotient.mk _ Q) = Q.holonomy default := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let F : Quotient (isIsomorphicSetoid (BasedBundle Γ y)) → (FundamentalGroup X (y default) →* Γ) :=
    Quotient.lift (fun Q : BasedBundle Γ y => Q.holonomy default) fun Q Q' h => by
      obtain ⟨e⟩ := h
      exact (nonempty_hom_iff_holonomy_eq Q Q').mp ⟨e.hom⟩
  have hF : Function.Bijective F := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with | _ Q => ?_
      induction b using Quotient.inductionOn with | _ Q' => ?_
      intro h
      obtain ⟨f⟩ := (nonempty_hom_iff_holonomy_eq Q Q').mpr h
      have := isIso_hom f
      exact Quotient.sound ⟨asIso f⟩
    · intro β
      obtain ⟨Q, hQ⟩ := exists_holonomy_eq (y := y) n β
      exact ⟨Quotient.mk _ Q, hQ⟩
  exact ⟨Equiv.ofBijective F hF, fun _ => rfl⟩

end Holonomy

section DoubleCover

/-- For a commutative structure group, the action of a group element is an automorphism of the
bundle, a deck transformation. -/
def deck {Γ : Type v} [CommGroup Γ] {X : Type u} [TopologicalSpace X] (P : PrincipalBundleB Γ X)
    (h : Γ) : P ⟶ P where
  toFun p := op h • p
  continuous_toFun :=
    P.isQuotientCoveringMap.toContinuousConstSMul.continuous_const_smul (op h)
  map_smul' g p := by rw [← mul_smul, ← mul_smul, mul_comm]
  proj_toFun p := P.proj_smul (op h) p

/-- The marked points `1/4` and `3/4` of the circle `ℝ/ℤ`. -/
noncomputable def quarterPoints : Fin 2 → AddCircle (1 : ℝ) :=
  ![((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((3 / 4 : ℝ) : AddCircle (1 : ℝ))]

/-- The source's example: the connected double cover of the circle with the chosen points `1/8`
and `3/8` over the marked points `1/4` and `3/4`. -/
noncomputable def doubleCoverLow : BasedBundle CircleTwoTorsion quarterPoints where
  bundle := circleDoubleCover
  point := ![((1 / 8 : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ))]
  proj_point := by
    rw [Fin.forall_fin_two]
    constructor
    · change (2 : ℕ) • ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
      rw [← AddCircle.coe_nsmul]
      congr 1
      norm_num
    · change (2 : ℕ) • ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((3 / 4 : ℝ) : AddCircle (1 : ℝ))
      rw [← AddCircle.coe_nsmul]
      congr 1
      norm_num

/-- The double cover of the circle with the chosen points `5/8` and `7/8` over the same marked
points `1/4` and `3/4`. -/
noncomputable def doubleCoverHigh : BasedBundle CircleTwoTorsion quarterPoints where
  bundle := circleDoubleCover
  point := ![((5 / 8 : ℝ) : AddCircle (1 : ℝ)), ((7 / 8 : ℝ) : AddCircle (1 : ℝ))]
  proj_point := by
    rw [Fin.forall_fin_two]
    constructor
    · change (2 : ℕ) • ((5 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
      rw [← AddCircle.coe_nsmul, show (2 : ℕ) • (5 / 8 : ℝ) = 1 / 4 + 1 by norm_num,
        AddCircle.coe_add, AddCircle.coe_period, add_zero]
    · change (2 : ℕ) • ((7 / 8 : ℝ) : AddCircle (1 : ℝ)) = ((3 / 4 : ℝ) : AddCircle (1 : ℝ))
      rw [← AddCircle.coe_nsmul, show (2 : ℕ) • (7 / 8 : ℝ) = 3 / 4 + 1 by norm_num,
        AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- The two classes `1/8` and `5/8` of the circle `ℝ/ℤ` are different. -/
theorem coe_five_eighths_ne :
    ((5 / 8 : ℝ) : AddCircle (1 : ℝ)) ≠ ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) := by
  intro h
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (2 * n : ℤ) = 1 := by
    have : (2 * (n : ℝ)) = 1 := by
      rw [zsmul_eq_mul, mul_one] at hn
      linarith
    exact_mod_cast this
  omega

/-- The source's example: the half turn `x ↦ x + 1/2`, a deck transformation of the double
cover, is a morphism from the double cover with the chosen points `1/8`, `3/8` to the double
cover with the chosen points `5/8`, `7/8`. -/
theorem exists_hom_halfTurn :
    ∃ f : doubleCoverLow ⟶ doubleCoverHigh, ∀ x : AddCircle (1 : ℝ),
      (show AddCircle (1 : ℝ) from PrincipalBundleB.Hom.toFun f.hom x) =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + x := by
  refine ⟨⟨deck circleDoubleCover circleHalf, ?_⟩, fun x => circleDoubleCover_smul x⟩
  rw [Fin.forall_fin_two]
  constructor
  · change ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) =
      ((5 / 8 : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_add]
    congr 1
    norm_num
  · change ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((3 / 8 : ℝ) : AddCircle (1 : ℝ)) =
      ((7 / 8 : ℝ) : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_add]
    congr 1
    norm_num

/-- The half turn is the only morphism between these two based double covers. -/
theorem hom_eq_halfTurn (f : doubleCoverLow ⟶ doubleCoverHigh) (x : AddCircle (1 : ℝ)) :
    (show AddCircle (1 : ℝ) from PrincipalBundleB.Hom.toFun f.hom x) =
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + x := by
  obtain ⟨g, hg⟩ := exists_hom_halfTurn
  rw [(subsingleton_hom doubleCoverLow doubleCoverHigh).elim f g]
  exact hg x

/-- Non-example: the half turn is a map of bundles from the double cover to itself, but it moves
the chosen point `1/8` to `5/8`: it is not an automorphism of the based double cover. -/
theorem not_exists_hom_halfTurn_self :
    ¬ ∃ f : doubleCoverLow ⟶ doubleCoverLow, ∀ x : AddCircle (1 : ℝ),
      (show AddCircle (1 : ℝ) from PrincipalBundleB.Hom.toFun f.hom x) =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + x := by
  rintro ⟨f, hf⟩
  have h1 : (show AddCircle (1 : ℝ) from PrincipalBundleB.Hom.toFun f.hom
      ((1 / 8 : ℝ) : AddCircle (1 : ℝ))) = ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) := f.map_point 0
  rw [hf, ← AddCircle.coe_add, show (1 / 2 : ℝ) + 1 / 8 = 5 / 8 by norm_num] at h1
  exact coe_five_eighths_ne h1

/-- Non-example: the identity of the double cover is not a morphism between the two based double
covers, whose chosen points differ. -/
theorem not_exists_hom_eq_id :
    ¬ ∃ f : doubleCoverLow ⟶ doubleCoverHigh, f.hom = 𝟙 circleDoubleCover := by
  rintro ⟨f, hf⟩
  have h1 : PrincipalBundleB.Hom.toFun f.hom ((1 / 8 : ℝ) : AddCircle (1 : ℝ)) =
      ((5 / 8 : ℝ) : AddCircle (1 : ℝ)) := f.map_point 0
  rw [hf] at h1
  exact coe_five_eighths_ne h1.symm

end DoubleCover

section Trivial

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {ι : Type w}

/-- The trivial bundle with the chosen points `(y i, g i)`. -/
def trivial (y : ι → X) (g : ι → Γ) : BasedBundle Γ y where
  bundle := PrincipalBundleB.trivial Γ X
  point i := ((y i, g i) : X × Γ)
  proj_point _ := rfl

/-- Over a connected base, two choices of points in the trivial bundle give based bundles that
are joined by a morphism exactly when the choices differ by a left translation. -/
theorem nonempty_hom_trivial_iff [PreconnectedSpace X] (y : ι → X) (g g' : ι → Γ) :
    Nonempty (trivial y g ⟶ trivial y g') ↔ ∃ γ : Γ, ∀ i, γ * g i = g' i := by
  constructor
  · rintro ⟨f⟩
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact ⟨1, fun i => isEmptyElim i⟩
    · have h0 : PrincipalBundleB.Hom.toFun f.hom ((y i₀, g i₀) : X × Γ) =
          ((y i₀, g' i₀) : X × Γ) := f.map_point i₀
      have hf : f.hom = trivialLeftMul (g' i₀ * (g i₀)⁻¹) := by
        refine hom_eq_of_apply_eq f.hom _ ((y i₀, g i₀) : X × Γ) (h0.trans ?_)
        exact Prod.ext rfl (inv_mul_cancel_right (g' i₀) (g i₀)).symm
      refine ⟨g' i₀ * (g i₀)⁻¹, fun i => ?_⟩
      have hi : PrincipalBundleB.Hom.toFun f.hom ((y i, g i) : X × Γ) =
          ((y i, g' i) : X × Γ) := f.map_point i
      rw [hf] at hi
      exact congrArg Prod.snd hi
  · rintro ⟨γ, hγ⟩
    exact ⟨⟨trivialLeftMul γ, fun i => Prod.ext rfl (hγ i)⟩⟩

/-- Non-example: with two marked points on a connected base, the trivial bundle with the chosen
points `(y 0, 1)`, `(y 1, 1)` and the trivial bundle with the chosen points `(y 0, 1)`,
`(y 1, h)` for `h ≠ 1` are not isomorphic as based bundles, although their bundles are equal. -/
theorem isEmpty_hom_trivial [PreconnectedSpace X] (y : Fin 2 → X) {h : Γ} (hh : h ≠ 1) :
    IsEmpty (trivial y ![1, 1] ⟶ trivial y ![1, h]) := by
  refine ⟨fun f => hh ?_⟩
  obtain ⟨γ, hγ⟩ := (nonempty_hom_trivial_iff y ![1, 1] ![1, h]).mp ⟨f⟩
  have h0 : γ * 1 = 1 := hγ 0
  have h1 : γ * 1 = h := hγ 1
  exact h1.symm.trans h0

end Trivial

section Boundary

variable {Γ : Type v} [Group Γ]

/-- The source's setting: the based bundles over a space `Y` whose boundary circles are
parametrised by the maps `φ i`, each marked at the image of the base point `1` of the circle. -/
abbrev OfBoundary (Γ : Type v) [Group Γ] {Y : Type u} [TopologicalSpace Y] {ι : Type w}
    (φ : ι → C(Circle, Y)) : Type _ :=
  BasedBundle Γ fun i => φ i 1

/-- The chosen points of a based bundle over a space with parametrised boundary circles lie over
the images of the base point of the circle. -/
theorem ofBoundary_proj_point {Y : Type u} [TopologicalSpace Y] {ι : Type w}
    {φ : ι → C(Circle, Y)} (Q : OfBoundary Γ φ) (i : ι) :
    Q.bundle.proj (Q.point i) = φ i 1 :=
  Q.proj_point i

/-- The two boundary circles of the cylinder `[0, 1] × S¹`. -/
def cylinderEnds : Fin 2 → C(Circle, unitInterval × Circle) :=
  ![⟨fun z => (0, z), by fun_prop⟩, ⟨fun z => (1, z), by fun_prop⟩]

/-- Example: over the cylinder, marked at the points `(0, 1)` and `(1, 1)` of its two boundary
circles, the trivial bundle with any two elements of the group is a based bundle. -/
theorem exists_ofBoundary_cylinderEnds (g₀ g₁ : Γ) :
    ∃ Q : OfBoundary Γ cylinderEnds,
      Q.bundle = PrincipalBundleB.trivial Γ (unitInterval × Circle) ∧
        Q.bundle.proj (Q.point 0) = (0, 1) ∧ Q.bundle.proj (Q.point 1) = (1, 1) :=
  ⟨trivial (fun i => cylinderEnds i 1) ![g₀, g₁], rfl, rfl, rfl⟩

end Boundary

section NoMarkedPoints

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {ι : Type w} {y : ι → X}

/-- Without marked points, the morphisms of based bundles are the maps of bundles. -/
theorem hom_bijective_of_isEmpty [IsEmpty ι] (Q Q' : BasedBundle Γ y) :
    Function.Bijective (fun f : Q ⟶ Q' => f.hom) :=
  ⟨hom_injective, fun φ => ⟨⟨φ, fun i => isEmptyElim i⟩, rfl⟩⟩

/-- Without marked points, every principal bundle is a based bundle. -/
theorem exists_bundle_eq_of_isEmpty [IsEmpty ι] (P : PrincipalBundleB Γ X) :
    ∃ Q : BasedBundle Γ y, Q.bundle = P :=
  ⟨⟨P, fun i => isEmptyElim i, fun i => isEmptyElim i⟩, rfl⟩

/-- A map of bundles out of the bundle of a based bundle is a morphism of based bundles, for the
images of the chosen points. -/
theorem exists_hom_of_bundle_hom (Q : BasedBundle Γ y) {P : PrincipalBundleB Γ X}
    (φ : Q.bundle ⟶ P) :
    ∃ (Q' : BasedBundle Γ y) (f : Q ⟶ Q'), Q'.bundle = P ∧ HEq f.hom φ :=
  ⟨⟨P, fun i => PrincipalBundleB.Hom.toFun φ (Q.point i),
    fun i => (PrincipalBundleB.Hom.proj_toFun φ (Q.point i)).trans (Q.proj_point i)⟩,
    ⟨φ, fun _ => rfl⟩, rfl, HEq.rfl⟩

end NoMarkedPoints

end BasedBundle

end FiniteGauge
