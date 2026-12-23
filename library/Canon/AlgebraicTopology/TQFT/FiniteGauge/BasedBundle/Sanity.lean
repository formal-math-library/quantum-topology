/-
Tests for based bundles over a space with marked points.
-/
import Canon.AlgebraicTopology.TQFT.FiniteGauge.BasedBundle
import Canon.FiniteGauge.BasedBundle.Sanity
import Canon.Lemmas.FiniteGauge.CoveringBridge
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Tests for `PrincipalBundle.BasedBundle`

A based bundle is a principal bundle with a chosen point of its total space over each marked
point of the base, and a morphism of based bundles is a map of bundles that carries chosen
points to chosen points.

* Fibres: the chosen points lie over the marked points, so over distinct marked points they are
  distinct, and the group moves them inside their fibres.
* The trivial bundle with chosen points `(b i, g i)`; a morphism has to carry every chosen point
  to the chosen point.
* For a discrete group, based bundles and their morphisms are those of
  `FiniteGauge.BasedBundle`, whose bundles are quotient coverings: the two categories are
  equivalent by functors that change nothing in the total space, the action, the projection and
  the chosen points.  Hence every morphism is an isomorphism, and over a connected base with a
  marked point there is at most one.
* The connected double cover of the circle `ℝ/ℤ` with the chosen points `1/8`, `3/8` over the
  marked points `1/4`, `3/4`: the half turn `x ↦ x + 1/2` is the only morphism to the double
  cover with the chosen points `5/8`, `7/8`, and it is not an automorphism.
* Bundles over a space with parametrised boundary circles, marked at the images of the base
  point `0` of `ℝ/ℤ`: the cylinder, and the trivial bundle over it with its holonomy pair.
-/

namespace PrincipalBundle.BasedBundleSanity

universe u w

open CategoryTheory MulOpposite

section Fibre

/-- Property: the chosen points of a based bundle over distinct marked points are distinct. -/
theorem point_ne_of_ne {Γ : Type} [Group Γ] [TopologicalSpace Γ] {X : Type} [TopologicalSpace X]
    {ι : Type} {b : ι → X} (Q : BasedBundle Γ b) {i j : ι} (h : b i ≠ b j) :
    Q.point i ≠ Q.point j :=
  fun hij => h ((Q.proj_point i).symm.trans ((congrArg Q.bundle.proj hij).trans (Q.proj_point j)))

/-- Property: the group moves the chosen point over a marked point inside the fibre over this
marked point. -/
theorem proj_smul_point {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {X : Type u}
    [TopologicalSpace X] {ι : Type w} {b : ι → X} (Q : BasedBundle Γ b) (g : Γ) (i : ι) :
    Q.bundle.proj (op g • Q.point i) = b i :=
  (Q.bundle.proj_smul (op g) (Q.point i)).trans (Q.proj_point i)

/-- Property: the identity of a based bundle is the identity of its bundle, and morphisms of
based bundles compose as maps of bundles. -/
theorem id_hom_and_comp_hom {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {X : Type u}
    [TopologicalSpace X] {ι : Type w} {b : ι → X} {Q Q' Q'' : BasedBundle Γ b} (f : Q ⟶ Q')
    (g : Q' ⟶ Q'') :
    BasedBundle.Hom.hom (𝟙 Q) = 𝟙 Q.bundle ∧ BasedBundle.Hom.hom (f ≫ g) = f.hom ≫ g.hom :=
  ⟨rfl, rfl⟩

end Fibre

section Trivial

/-- The trivial bundle `X × Γ` with the chosen points `(b i, g i)`. -/
def trivial {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ] {X : Type u}
    [TopologicalSpace X] {ι : Type w} (b : ι → X) (g : ι → Γ) : BasedBundle Γ b where
  bundle := PrincipalBundle.trivial X Γ
  point i := ((b i, g i) : X × Γ)
  proj_point _ := rfl

/-- Example: left multiplication by `γ` on the trivial bundle is a morphism from the chosen
points `(b i, g i)` to the chosen points `(b i, γ * g i)`. -/
theorem exists_hom_trivial_leftMul {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {X : Type u} [TopologicalSpace X] {ι : Type w} (b : ι → X) (g : ι → Γ) (γ : Γ) :
    ∃ f : trivial b g ⟶ trivial b fun i => γ * g i, ∀ p : X × Γ,
      (show X × Γ from PrincipalBundle.Hom.toFun f.hom p) = (p.1, γ * p.2) :=
  ⟨⟨⟨⟨fun p : X × Γ => ((p.1, γ * p.2) : X × Γ),
    continuous_fst.prodMk (continuous_const.mul continuous_snd)⟩, fun _ => rfl,
    fun a p => Prod.ext rfl (mul_assoc γ p.2 a.unop).symm⟩, fun _ => rfl⟩, fun _ => rfl⟩

/-- Example (the direction of a morphism): on the trivial bundle over a point with the group `ℤ`,
the translation by `1` of the fibre is a morphism from the chosen point `0` to the chosen point
`1`. -/
theorem exists_hom_trivial_translation :
    ∃ f : trivial (fun _ : Unit => PUnit.unit) (fun _ => (1 : Multiplicative ℤ)) ⟶
        trivial (fun _ : Unit => PUnit.unit) (fun _ => Multiplicative.ofAdd (1 : ℤ)),
      ∀ p : PUnit × Multiplicative ℤ,
        (show PUnit × Multiplicative ℤ from PrincipalBundle.Hom.toFun f.hom p) =
          (p.1, Multiplicative.ofAdd (1 : ℤ) * p.2) := by
  obtain ⟨f, hf⟩ := exists_hom_trivial_leftMul (fun _ : Unit => PUnit.unit)
    (fun _ => (1 : Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ))
  exact ⟨f, hf⟩

/-- Non-example (the direction of a morphism): the translation by `1` is not a morphism from the
chosen point `1` to the chosen point `0`. -/
theorem not_exists_hom_trivial_translation :
    ¬ ∃ f : trivial (fun _ : Unit => PUnit.unit) (fun _ => Multiplicative.ofAdd (1 : ℤ)) ⟶
        trivial (fun _ : Unit => PUnit.unit) (fun _ => (1 : Multiplicative ℤ)),
      ∀ p : PUnit × Multiplicative ℤ,
        (show PUnit × Multiplicative ℤ from PrincipalBundle.Hom.toFun f.hom p) =
          (p.1, Multiplicative.ofAdd (1 : ℤ) * p.2) := by
  rintro ⟨f, hf⟩
  have h0 : PrincipalBundle.Hom.toFun f.hom
      ((PUnit.unit, Multiplicative.ofAdd (1 : ℤ)) : PUnit × Multiplicative ℤ) =
      ((PUnit.unit, (1 : Multiplicative ℤ)) : PUnit × Multiplicative ℤ) := f.map_point ()
  have h1 := (hf (PUnit.unit, Multiplicative.ofAdd (1 : ℤ))).symm.trans h0
  have h2 : Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (1 : ℤ) = 1 :=
    congrArg Prod.snd h1
  have h3 : ((1 : ℤ) + 1) = 0 := congrArg Multiplicative.toAdd h2
  omega

/-- Non-example: a morphism carries every chosen point to the chosen point.  Over a point marked
twice there is no morphism from the trivial bundle with the chosen points `1`, `1` to the trivial
bundle with the chosen points `1`, `h` for `h ≠ 1`, although the two bundles are equal. -/
theorem isEmpty_hom_trivial_of_ne {Γ : Type} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {h : Γ} (hh : h ≠ 1) :
    IsEmpty (trivial (fun _ : Fin 2 => PUnit.unit) ![1, 1] ⟶
      trivial (fun _ : Fin 2 => PUnit.unit) ![1, h]) := by
  refine ⟨fun f => hh ?_⟩
  have h0 : PrincipalBundle.Hom.toFun f.hom ((PUnit.unit, (1 : Γ)) : PUnit × Γ) =
      ((PUnit.unit, (1 : Γ)) : PUnit × Γ) := f.map_point 0
  have h1 : PrincipalBundle.Hom.toFun f.hom ((PUnit.unit, (1 : Γ)) : PUnit × Γ) =
      ((PUnit.unit, h) : PUnit × Γ) := f.map_point 1
  exact (congrArg Prod.snd (h0.symm.trans h1)).symm

end Trivial

section Covering

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] {X : Type u}
  [TopologicalSpace X] {ι : Type w} {b : ι → X}

/-- A based bundle as a based bundle of `FiniteGauge.BasedBundle`, whose bundle is a quotient
covering: the same total space, action, projection and chosen points. -/
def toCovering (Q : BasedBundle Γ b) : FiniteGauge.BasedBundle Γ b where
  bundle := PrincipalBundle.toCovering Q.bundle
  point := Q.point
  proj_point := Q.proj_point

/-- A based bundle of `FiniteGauge.BasedBundle` as a based bundle: the same total space, action,
projection and chosen points. -/
def ofCovering (Q : FiniteGauge.BasedBundle Γ b) : BasedBundle Γ b where
  bundle := PrincipalBundle.ofCovering Q.bundle
  point := Q.point
  proj_point := Q.proj_point

/-- Link of the two notions of based bundle: the two passages are inverse to each other. -/
theorem toCovering_ofCovering_and_ofCovering_toCovering :
    (∀ Q : FiniteGauge.BasedBundle Γ b, toCovering (ofCovering Q) = Q) ∧
      ∀ Q : BasedBundle Γ b, ofCovering (toCovering Q) = Q :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Link of the two notions of morphism of based bundles: the same maps of total spaces. -/
def homEquivCovering (P Q : BasedBundle Γ b) : (P ⟶ Q) ≃ (toCovering P ⟶ toCovering Q) where
  toFun f := ⟨PrincipalBundle.homEquivCovering _ _ f.hom, f.map_point⟩
  invFun f := ⟨(PrincipalBundle.homEquivCovering _ _).symm f.hom, f.map_point⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Link of the two notions: a morphism and its image have the same map of total spaces. -/
theorem homEquivCovering_toFun {P Q : BasedBundle Γ b} (f : P ⟶ Q) (p : P.bundle.E) :
    FiniteGauge.PrincipalBundleB.Hom.toFun (homEquivCovering P Q f).hom p =
      PrincipalBundle.Hom.toFun f.hom p :=
  rfl

/-- Link of the two notions: the passage is a functor, and an equivalence of categories. -/
def coveringEquivalence : BasedBundle Γ b ≌ FiniteGauge.BasedBundle Γ b where
  functor :=
    { obj := toCovering
      map := fun f => homEquivCovering _ _ f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  inverse :=
    { obj := ofCovering
      map := fun {P Q} f => (homEquivCovering (ofCovering P) (ofCovering Q)).symm f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unitIso := NatIso.ofComponents (fun Q => Iso.refl Q) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun Q => Iso.refl Q) (fun _ => rfl)
  functor_unitIso_comp := fun _ => rfl

/-- Property: every morphism of based bundles is an isomorphism. -/
theorem isIso_hom {Q Q' : BasedBundle Γ b} (f : Q ⟶ Q') : IsIso f := by
  have : IsIso ((coveringEquivalence (b := b)).functor.map f) :=
    FiniteGauge.BasedBundle.isIso_hom _
  exact isIso_of_reflects_iso f (coveringEquivalence (b := b)).functor

/-- Property: over a connected base with a marked point, there is at most one morphism between
two based bundles. -/
theorem subsingleton_hom [PreconnectedSpace X] [Nonempty ι] (Q Q' : BasedBundle Γ b) :
    Subsingleton (Q ⟶ Q') :=
  haveI := FiniteGauge.BasedBundle.subsingleton_hom (toCovering Q) (toCovering Q')
  (homEquivCovering Q Q').subsingleton

/-- Property: over a connected base with a marked point, the only automorphism of a based bundle
is the identity. -/
theorem aut_eq_id [PreconnectedSpace X] [Nonempty ι] {Q : BasedBundle Γ b} (f : Q ⟶ Q) :
    f = 𝟙 Q :=
  (subsingleton_hom Q Q).elim f (𝟙 Q)

omit [DiscreteTopology Γ] in
/-- Degenerate case: without marked points, a morphism of based bundles is a map of bundles. -/
theorem hom_bijective_of_isEmpty [IsEmpty ι] (Q Q' : BasedBundle Γ b) :
    Function.Bijective (fun f : Q ⟶ Q' => f.hom) :=
  ⟨fun _ _ h => BasedBundle.Hom.ext h, fun φ => ⟨⟨φ, fun i => isEmptyElim i⟩, rfl⟩⟩

end Covering

section DoubleCover

open FiniteGauge.PrincipalBundleB FiniteGauge.BasedBundle

/-- The group of the double cover of the circle, a finite subgroup of the circle, is discrete. -/
theorem discreteTopology_circleTwoTorsion : DiscreteTopology CircleTwoTorsion :=
  haveI : Finite CircleTwoTorsion :=
    Nat.finite_of_card_ne_zero (by rw [card_circleTwoTorsion]; norm_num)
  inferInstance

attribute [local instance] discreteTopology_circleTwoTorsion

/-- The source's example: the connected double cover of the circle `ℝ/ℤ` with the chosen points
`1/8` and `3/8` over the marked points `1/4` and `3/4`. -/
noncomputable def doubleCoverLow : BasedBundle CircleTwoTorsion quarterPoints :=
  ofCovering FiniteGauge.BasedBundle.doubleCoverLow

/-- The double cover of the circle with the chosen points `5/8` and `7/8` over the same marked
points. -/
noncomputable def doubleCoverHigh : BasedBundle CircleTwoTorsion quarterPoints :=
  ofCovering FiniteGauge.BasedBundle.doubleCoverHigh

/-- Value: the total space of the double cover is the circle, its projection is `x ↦ 2 x`, the
element `1/2` of the group acts by the half turn, and the chosen points are `1/8`, `3/8`, resp.
`5/8`, `7/8`. -/
theorem doubleCover_values :
    (∀ x : AddCircle (1 : ℝ), doubleCoverLow.bundle.proj x = 2 • x) ∧
    (∀ x : AddCircle (1 : ℝ), (show AddCircle (1 : ℝ) from
      (op circleHalf • (show doubleCoverLow.bundle.E from x) : doubleCoverLow.bundle.E)) =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + x) ∧
    doubleCoverLow.bundle = doubleCoverHigh.bundle ∧
    doubleCoverLow.point =
      ![((1 / 8 : ℝ) : AddCircle (1 : ℝ)), ((3 / 8 : ℝ) : AddCircle (1 : ℝ))] ∧
    doubleCoverHigh.point =
      ![((5 / 8 : ℝ) : AddCircle (1 : ℝ)), ((7 / 8 : ℝ) : AddCircle (1 : ℝ))] :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

/-- The source's example: the half turn `x ↦ x + 1/2`, a deck transformation of the double
cover, is a morphism from the double cover with the chosen points `1/8`, `3/8` to the double
cover with the chosen points `5/8`, `7/8`. -/
theorem exists_hom_halfTurn :
    ∃ f : doubleCoverLow ⟶ doubleCoverHigh, ∀ x : AddCircle (1 : ℝ),
      (show AddCircle (1 : ℝ) from PrincipalBundle.Hom.toFun f.hom x) =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + x := by
  obtain ⟨g, hg⟩ := FiniteGauge.BasedBundle.exists_hom_halfTurn
  exact ⟨(homEquivCovering doubleCoverLow doubleCoverHigh).symm g, hg⟩

/-- Value: the half turn is the only morphism between these two based double covers. -/
theorem hom_eq_halfTurn (f : doubleCoverLow ⟶ doubleCoverHigh) (x : AddCircle (1 : ℝ)) :
    (show AddCircle (1 : ℝ) from PrincipalBundle.Hom.toFun f.hom x) =
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + x :=
  FiniteGauge.BasedBundle.hom_eq_halfTurn (homEquivCovering doubleCoverLow doubleCoverHigh f) x

/-- Non-example: the half turn is a map of bundles from the double cover to itself, and it moves
the chosen point `1/8` to `5/8`: it is not an automorphism of the based double cover. -/
theorem not_exists_hom_halfTurn_self :
    ¬ ∃ f : doubleCoverLow ⟶ doubleCoverLow, ∀ x : AddCircle (1 : ℝ),
      (show AddCircle (1 : ℝ) from PrincipalBundle.Hom.toFun f.hom x) =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + x := fun ⟨f, hf⟩ =>
  FiniteGauge.BasedBundle.not_exists_hom_halfTurn_self
    ⟨homEquivCovering doubleCoverLow doubleCoverLow f, hf⟩

/-- Non-example: the identity of the double cover is not a morphism between the two based double
covers, whose chosen points differ. -/
theorem not_exists_hom_eq_id :
    ¬ ∃ f : doubleCoverLow ⟶ doubleCoverHigh, ∀ x : AddCircle (1 : ℝ),
      (show AddCircle (1 : ℝ) from PrincipalBundle.Hom.toFun f.hom x) = x := fun ⟨f, hf⟩ => by
  have h1 := (hom_eq_halfTurn f 0).symm.trans (hf 0)
  rw [add_zero] at h1
  have h2 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
    have h3 : (2 * n : ℤ) = 1 := by
      have : (2 * (n : ℝ)) = 1 := by
        rw [zsmul_eq_mul, mul_one] at hn
        linarith
      exact_mod_cast this
    omega
  exact h2 h1

end DoubleCover

section Boundary

/-- Value: the chosen points of a based bundle over a space with parametrised boundary circles lie
over the images of the base point `0` of the circle `ℝ/ℤ`. -/
theorem boundaryBasedBundle_proj_point {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {Y : Type u}
    [TopologicalSpace Y] {ι : Type w} {φ : ι → C(AddCircle (1 : ℝ), Y)}
    (T : BoundaryBasedBundle Γ φ) (i : ι) : T.bundle.proj (T.point i) = φ i 0 :=
  T.proj_point i

/-- Example: over the cylinder `[0, 1] × ℝ/ℤ`, marked at the points `(0, 0)` and `(1, 0)` of its
two boundary circles, the trivial bundle with any two elements of the group is a based bundle. -/
theorem exists_boundaryBasedBundle_cylinder {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [ContinuousMul Γ] (g₀ g₁ : Γ) :
    ∃ T : BoundaryBasedBundle Γ cylinderBoundary,
      T.bundle = PrincipalBundle.trivial (unitInterval × AddCircle (1 : ℝ)) Γ ∧
        T.bundle.proj (T.point 0) = (0, 0) ∧ T.bundle.proj (T.point 1) = (1, 0) :=
  ⟨trivial (fun i => cylinderBoundary i 0) ![g₀, g₁], rfl, rfl, rfl⟩

/-- Example: for a discrete group the trivial bundle over the cylinder with the chosen points
`((0, 0), 1)` and `((1, 0), 1)` is based at the boundary and has the trivial holonomy pair: the
constant lift of the boundary circle `{0} × ℝ/ℤ`, run once from its base point `(0, 0)`, closes up
at the first chosen point, and the constant lift of the segment `[0, 1] × {0}` joins the two
chosen points. -/
theorem exists_boundaryBasedBundle_hasHolonomyPair_one (Γ : Type) [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] :
    ∃ T : BoundaryBasedBundle Γ cylinderBoundary, HasHolonomyPair T 1 1 := by
  refine ⟨trivial (fun i => cylinderBoundary i 0) ![1, 1], ⟨⟨fun t =>
    (((0, ((t : ℝ) : AddCircle (1 : ℝ))), 1) : (unitInterval × AddCircle (1 : ℝ)) × Γ),
      by fun_prop⟩, ?_, fun _ => rfl, ?_⟩, ⟨⟨fun t =>
    (((t, 0), 1) : (unitInterval × AddCircle (1 : ℝ)) × Γ), by fun_prop⟩, ?_, fun _ => rfl, ?_⟩⟩
  · show (((0, (((0 : unitInterval) : ℝ) : AddCircle (1 : ℝ))), 1) :
      (unitInterval × AddCircle (1 : ℝ)) × Γ) = ((0, 0), 1)
    simp
  · rw [op_one, one_smul]
    show (((0, (((1 : unitInterval) : ℝ) : AddCircle (1 : ℝ))), 1) :
      (unitInterval × AddCircle (1 : ℝ)) × Γ) = ((0, 0), 1)
    simp
  · rfl
  · rw [op_one, one_smul]
    rfl

/-- Property: in standard pointed bundles the chosen point of the bundle of `g` is joined by a
path of the total space to its translate by `g`, the end of the lift of the circle. -/
theorem standardPointedBundles_joined {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] {B : Type} [TopologicalSpace B] {U : PrincipalBundle.{0} Γ B}
    (S : StandardPointedBundles U) (g : Γ) :
    Joined ((S.bundle g).point ()) (op g • (S.bundle g).point ()) := by
  obtain ⟨γ, h0, -, h1⟩ := S.hasHolonomy g
  exact ⟨⟨γ, h0, h1⟩⟩

end Boundary

end PrincipalBundle.BasedBundleSanity
