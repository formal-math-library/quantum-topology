import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.BasedTensorHom
import Canon.Lemmas.Topology.CWComplex.FiniteSpaces
import Canon.Lemmas.Topology.SmashClass

/-!
# Represented W-spaces and smash products of W-spaces with based spaces

A W-space is a continuous functor from the category `W` of finite based CW-spaces to based spaces.
The represented W-space `W(A, -)` is free on a point of its value at `A`.  The smash product of a
W-space with a based space is a W-space.

## Main definitions

* `ComplementaryLemmas.WSpaceRepresented.representedW`: the W-space `W(A, -)`.
* `ComplementaryLemmas.WSpaceRepresented.representedLift`: the map `W(A, -) → Y` given by a point of
  `Y(A)`.
* `ComplementaryLemmas.WSpaceRepresented.smashBifunctor`: the smash product of a W-space with a compact
  Hausdorff space and a disjoint base point.
-/

open CategoryTheory Limits PointedTop MatrixGroupSpectrum OnePoint Topology

noncomputable section

namespace ComplementaryLemmas.WSpaceRepresented

/-- The category of W-spaces: the continuous functors from `W` to based spaces, with all natural
transformations. -/
abbrev WT := InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
  (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))

/-- The spheres are finite based CW-spaces. -/
theorem sphere_isFiniteCW (n : ℕ) : IsFiniteCW ((sphere ℝ).level n) :=
  ⟨inferInstanceAs (T2Space (OnePoint (Fin n → ℝ))), OnePoint.exists_finite_cwComplex n⟩

/-- The sphere `Sⁿ` as an object of `W`. -/
noncomputable def sphereW (n : ℕ) : FiniteCW.{0} := ⟨(sphere ℝ).level n, sphere_isFiniteCW n⟩

/-- The composition `W(B, B') × W(A, B) → W(A, B')` is jointly continuous. -/
theorem continuous_comp_hom (A B B' : FiniteCW.{0}) :
    Continuous fun p : (B.obj ⟶ B'.obj) × (A.obj ⟶ B.obj) => p.2 ≫ p.1 :=
  (ContinuousMap.continuous_comp'.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst))).subtype_mk _

/-- The represented W-space `W(A, -)`: its value at `B` is the space `W(A, B)` of based maps, with
the compact-open topology, based at the constant map. -/
noncomputable def represented (A : FiniteCW.{0}) : ContinuousFunctorOn.{0, 0} IsFiniteCW where
  obj B := ⟨A.obj ⟶ B.obj, const A.obj B.obj⟩
  map {B B'} g := ⟨⟨fun f => f ≫ g.hom, (continuous_comp_hom A B B').comp
      (continuous_const.prodMk continuous_id)⟩, Subtype.ext (ContinuousMap.ext fun _ => g.hom.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  continuous_map B B' _ _ _ _ f hf := (continuous_comp_hom A B B').comp
    ((ofFamily _ hf fun t => (f t).2).continuous.prodMap continuous_id)
  map_const _ _ := rfl

/-- The represented W-space `W(A, -)`, as an object of the category of W-spaces. -/
noncomputable def representedW (A : FiniteCW.{0}) : WT := represented A

/-- `S⁰` is discrete. -/
theorem sphereZero_discrete : DiscreteTopology ((sphere ℝ).level 0) :=
  inferInstanceAs (DiscreteTopology (OnePoint (Fin 0 → ℝ)))

attribute [local instance] sphereZero_discrete

/-- The point `1` of `S⁰` which is not the base point. -/
noncomputable def one : (sphere ℝ).level 0 := ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))

/-- The unit `S⁰ → W(A, A)`, which sends `1` to the identity. -/
noncomputable def representedUnit (A : FiniteCW.{0}) :
    (sphere ℝ).level 0 ⟶ (representedW A).obj A :=
  ⟨⟨fun s => Option.elim s (const A.obj A.obj) fun _ => 𝟙 A.obj, continuous_of_discreteTopology⟩,
    rfl⟩

/-- For a W-space `Y` and a point `y` of `Y(A)`, the map `W(A, B) → Y(B)`, `f ↦ Y(f)(y)`. -/
noncomputable def representedLiftApp (A : FiniteCW.{0}) (Y : WT) (y : Y.obj A) (B : FiniteCW.{0}) :
    (represented A).obj B ⟶ Y.obj B :=
  ⟨⟨fun f => (Y.map (ObjectProperty.homMk f)).1 y,
    (continuous_eval_const (F := C(Y.obj A, Y.obj B)) y).comp (continuous_subtype_val.comp
      ((ContinuousFunctorOn.toCompactOpenFunctorOn Y).continuous_map A B))⟩, by
      show (Y.map (ObjectProperty.homMk (const A.obj B.obj))).1 _ = _
      rw [Y.map_const]; rfl⟩

/-- The map `W(A, -) → Y`, `f ↦ Y(f)(y)`, given by a point `y = g(1)` of `Y(A)`. -/
noncomputable def representedLift (A : FiniteCW.{0}) {Y : WT}
    (g : (sphere ℝ).level 0 ⟶ Y.obj A) : representedW A ⟶ Y :=
  ⟨(⟨representedLiftApp A Y (g.1 one), fun B B' h => by
      refine Subtype.ext (ContinuousMap.ext fun f => ?_)
      show (Y.map (ObjectProperty.homMk (f ≫ h.hom))).1 _ =
        (Y.map h).1 ((Y.map (ObjectProperty.homMk f)).1 _)
      rw [show (ObjectProperty.homMk (f ≫ h.hom) : A ⟶ B') = ObjectProperty.homMk f ≫ h from
        rfl, Y.map_comp]
      rfl⟩ : (represented A).toFunctor ⟶ Y.toFunctor)⟩

/-- The map given by `g` sends `f : A → B` to `Y(f)(g(1))`. -/
theorem representedLift_app (A : FiniteCW.{0}) {Y : WT} (g : (sphere ℝ).level 0 ⟶ Y.obj A)
    (B : FiniteCW.{0}) (f : A.obj ⟶ B.obj) :
    ((representedLift A g).hom.app B).1 f = (Y.map (ObjectProperty.homMk f)).1 (g.1 one) :=
  rfl

/-- The map given by `g` restricts to `g` along the unit. -/
theorem representedLift_unit (A : FiniteCW.{0}) {Y : WT} (g : (sphere ℝ).level 0 ⟶ Y.obj A) :
    representedUnit A ≫ (representedLift A g).hom.app A = g := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  induction s using OnePoint.rec with
  | infty =>
    refine (representedLift_app A g A (const A.obj A.obj)).trans ?_
    rw [Y.map_const]; exact g.2.symm
  | coe x =>
    refine (representedLift_app A g A (𝟙 A.obj)).trans ?_
    rw [show (ObjectProperty.homMk (𝟙 A.obj) : A ⟶ A) = 𝟙 A from rfl, Y.map_id]
    exact congrArg g.1 (congrArg OnePoint.some (Subsingleton.elim (0 : Fin 0 → ℝ) x))

/-- A map out of `W(A, -)` is determined by its restriction along the unit. -/
theorem representedLift_unique (A : FiniteCW.{0}) {Y : WT} (g : (sphere ℝ).level 0 ⟶ Y.obj A)
    (φ : representedW A ⟶ Y) (h : representedUnit A ≫ φ.hom.app A = g) :
    φ = representedLift A g := by
  refine InducedCategory.hom_ext (NatTrans.ext (funext fun B => ?_))
  refine Subtype.ext (ContinuousMap.ext fun f => ?_)
  have hn := congrArg (fun k => k.1 (𝟙 A.obj))
    (φ.hom.naturality (ObjectProperty.homMk f : A ⟶ B))
  have hu := congrArg (fun k => k.1 one) h
  exact hn.trans (congrArg (Y.map (ObjectProperty.homMk f)).1 hu)

/-- The unit of `W(S¹, -)` does not send `1` to the base point: the identity of `S¹` is not
constant. -/
theorem representedUnit_one_ne_base :
    (representedUnit (sphereW 1)).1 one ≠ ((representedW (sphereW 1)).obj (sphereW 1)).base :=
  fun h => coe_ne_infty (0 : Fin 1 → ℝ)
    (congrArg (fun f : (sphereW 1).obj ⟶ (sphereW 1).obj =>
      f.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)

/-- Two maps of W-spaces which agree on all points are equal. -/
theorem wHom_ext {X Y : WT} {f g : X ⟶ Y}
    (h : ∀ B (x : X.obj B), (f.hom.app B).1 x = (g.hom.app B).1 x) : f = g :=
  InducedCategory.hom_ext (NatTrans.ext (funext fun B => Subtype.ext (ContinuousMap.ext (h B))))

/-- A compact Hausdorff space with a disjoint base point. -/
abbrev plus (K : CompHaus.{0}) : PointedTop.{0} := ⟨K ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩

/-- The based map `K₊ → L₊` of a map `K → L`. -/
noncomputable def plusMap {K L : CompHaus.{0}} (g : K ⟶ L) : plus K ⟶ plus L :=
  ⟨⟨Sum.map (ConcreteCategory.hom g) id, (ConcreteCategory.hom g).continuous.sumMap continuous_id⟩,
    rfl⟩

/-- The smash product `X ∧ K₊` of a W-space with a compact Hausdorff space and a disjoint base
point. -/
noncomputable def smashWObj (X : WT) (K : CompHaus.{0}) : WT := smashBasedW X (plus K)

/-- The bifunctor `(X, K) ↦ X ∧ K₊`. -/
noncomputable def smashBifunctor : WT ⥤ CompHaus.{0} ⥤ WT where
  obj X :=
    { obj K := smashWObj X K
      map g := ⟨(WSpace.smashBasedFunctor X).map (plusMap g)⟩
      map_id _ := wHom_ext fun _ => Quot.ind fun z => by
        show Quot.mk _ (z.1, Sum.map id id z.2) = Quot.mk _ z
        rw [Sum.map_id_id]; rfl
      map_comp _ _ := wHom_ext fun _ => Quot.ind fun z => by
        show Quot.mk _ (z.1, Sum.map _ id z.2) = Quot.mk _ (z.1, Sum.map _ id (Sum.map _ id z.2))
        rw [Sum.map_map]; rfl }
  map {X Y} f :=
    { app K := ⟨{
        app B := PointedTop.smashMap (f.hom.app B) (𝟙 (plus K))
        naturality B B' g := Subtype.ext (ContinuousMap.ext (Quot.ind fun z =>
          congrArg (fun x => Quot.mk _ (x, z.2))
            (congrArg (fun k => k.1 z.1) (f.hom.naturality g)))) }⟩
      naturality _ _ _ := wHom_ext fun _ => Quot.ind fun _ => rfl }
  map_id X := NatTrans.ext (funext fun K => wHom_ext fun B => Quot.ind fun z => rfl)
  map_comp f g := NatTrans.ext (funext fun K => wHom_ext fun B => Quot.ind fun z => rfl)

/-- The map `X ∧ ∗₊ → X` inverse to `x ↦ x ∧ ∗`. -/
noncomputable def unsmash {X : Type} [TopologicalSpace X] (x₀ : X) :
    C(SmashProduct x₀ (Sum.inr PUnit.unit : PUnit.{1} ⊕ PUnit.{1}), X) :=
  ⟨Quot.lift (fun z => Sum.elim (fun _ => z.1) (fun _ => x₀) z.2) (by
      have h : ∀ z : X × (PUnit.{1} ⊕ PUnit.{1}), z.1 = x₀ ∨ z.2 = Sum.inr PUnit.unit →
          Sum.elim (fun _ => z.1) (fun _ => x₀) z.2 = x₀ := by
        rintro ⟨x, l | l⟩ (h | h)
        · exact h
        · exact absurd h Sum.inl_ne_inr
        · rfl
        · rfl
      exact fun a b hab => (h a hab.1).trans (h b hab.2).symm),
    continuous_quot_lift _ (((continuous_sum_dom.2 ⟨continuous_fst, continuous_const⟩ :
      Continuous (Sum.elim (fun p : X × PUnit.{1} => p.1) fun _ : X × PUnit.{1} => x₀)).comp
        (Homeomorph.prodSumDistrib (X := X) (Y := PUnit.{1}) (Z := PUnit.{1})).continuous).congr
          fun z => by rcases z with ⟨x, l | l⟩ <;> rfl)⟩

/-- The homeomorphism `X(B) ≅ X(B) ∧ ∗₊`, `x ↦ x ∧ ∗`. -/
noncomputable def unitLevelIso (X : WT) (B : FiniteCW.{0}) :
    X.obj B ≅ (smashWObj X (CompHaus.of PUnit.{1})).obj B where
  hom := ⟨⟨fun x => Quot.mk _ (x, Sum.inl PUnit.unit),
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩,
    Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩⟩
  inv := ⟨unsmash (X.obj B).base, rfl⟩
  hom_inv_id := rfl
  inv_hom_id := Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    rcases z with ⟨x, l | l⟩
    · rfl
    · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩))

/-- The natural isomorphism `X ≅ X ∧ ∗₊`, `x ↦ x ∧ ∗`. -/
noncomputable def unitIso : 𝟭 WT ≅ smashBifunctor.flip.obj (CompHaus.of PUnit.{1}) :=
  NatIso.ofComponents (fun X => InducedCategory.isoMk
    (NatIso.ofComponents (unitLevelIso X) fun _ => rfl)) fun _ => rfl

/-- For a point `x` which is not the base point, the two ends `x ∧ 0` and `x ∧ 1` of the cylinder
`X ∧ I₊` differ. -/
theorem smash_mk_zero_ne_one {X : Type} {x₀ x : X} (hx : x ≠ x₀) :
    (Quot.mk _ (x, Sum.inl 0) : SmashProduct x₀ (Sum.inr PUnit.unit : unitInterval ⊕ PUnit.{1})) ≠
      Quot.mk _ (x, Sum.inl 1) := fun h =>
  zero_ne_one (Sum.inl_injective ((SmashProduct.mk_eq_mk_iff hx Sum.inl_ne_inr).1 h).2)

end ComplementaryLemmas.WSpaceRepresented
