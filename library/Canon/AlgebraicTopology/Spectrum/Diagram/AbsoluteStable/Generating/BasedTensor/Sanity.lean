import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.BasedTensor
import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented
import Canon.Models.CirclePair

noncomputable section

namespace WSpace.BasedTensorSanity

open CategoryTheory PointedTop OnePoint MatrixGroupSpectrum
open ComplementaryLemmas.WSpaceRepresented Models.CirclePair

/-- The reflection `a ↦ -a` of the circle `S¹ = (ℝ¹)⁺`, fixing `∞`, as a map of `W`.

Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
noncomputable def circleReflect : sphereW 1 ⟶ sphereW 1 :=
  ObjectProperty.homMk ⟨⟨Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ)),
    (Homeomorph.onePointCongr (Homeomorph.neg (Fin 1 → ℝ))).continuous⟩, rfl⟩

/-- The point `(t) ∈ ℝ¹ ⊂ S¹`.

Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
noncomputable def circlePt (t : ℝ) : (sphere ℝ).level 1 :=
  ((fun _ => t : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))

/-- Separation on `X ∧ S¹` (no `K₊` form): at `X = W(S¹, -)`, `σ` along `S¹ ∧ S¹ → S²` tells
`id ∧ a` from `id ∧ a'` for distinct `a, a' ∈ ℝ¹`. Catches a smash that collapses more than the
wedge, and a `σ` that ignores its second variable or reads it at the basepoint.
See more: Mandell–May–Schwede–Shipley, §17 (p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBasedAssembly_separates (a a' : Fin 1 → ℝ) (hne : a ≠ a') :
    (smashBasedAssembly (representedW (sphereW 1)) (M := sphereW (1 + 1)) (circlePair 1)).1
        (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (a : OnePoint (Fin 1 → ℝ))) ≠
      (smashBasedAssembly (representedW (sphereW 1)) (M := sphereW (1 + 1)) (circlePair 1)).1
        (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (a' : OnePoint (Fin 1 → ℝ))) := by
  intro h
  have h0 := congrArg (fun f : (sphereW 1).obj ⟶ (sphereW (1 + 1)).obj =>
    f.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h
  exact hne (circlePair_coe_inj 1 (u := 0) (u' := 0) h0).2

/-- `X(g) ∧ S¹` moves `id ∧ b` for the reflection `g` of `S¹` and `b ∈ ℝ¹`: after `σ` along
`S¹ ∧ S¹ → S²`, `g ∧ b` and `id ∧ b` differ at the point `1 ∈ ℝ¹`. Catches `X ∧ B` acting on
maps of `W` by the identity (or through the `B` factor alone).
See more: Mandell–May–Schwede–Shipley, §1 (p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBased_map_reflect_ne (b : Fin 1 → ℝ) :
    (smashBasedAssembly (representedW (sphereW 1)) (M := sphereW (1 + 1)) (circlePair 1)).1
        (((smashBased (representedW (sphereW 1)) ((sphere ℝ).level 1)).map circleReflect).1
          (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (b : OnePoint (Fin 1 → ℝ)))) ≠
      (smashBasedAssembly (representedW (sphereW 1)) (M := sphereW (1 + 1)) (circlePair 1)).1
        (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) (b : OnePoint (Fin 1 → ℝ))) := by
  intro h
  have h1 := congrArg (fun f : (sphereW 1).obj ⟶ (sphereW (1 + 1)).obj =>
    f.1 (circlePt 1)) h
  have hu := congrFun (circlePair_coe_inj 1 (u := -(fun _ => (1 : ℝ))) (u' := fun _ => 1)
    (a := b) (a' := b) h1).1 0
  norm_num at hu

/-- The wedge is collapsed: `x ∧ ∞` is the basepoint of `X(A) ∧ S¹` (so `σ(x ∧ ∞) = ∗`).
See more: Mandell–May–Schwede–Shipley, §1 (printed p. 7): the level `X(A) ∧ S¹` of the smash
product, in which `x ∧ ∞` is identified with the basepoint.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBased_mk_infty (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))) (A : FiniteCW.{0}) (x : X.obj A) :
    (SmashProduct.mk _ _ x (∞ : OnePoint (Fin 1 → ℝ)) :
        (smashBased X ((sphere ℝ).level 1)).obj A) =
      ((smashBased X ((sphere ℝ).level 1)).obj A).base :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

/-- The unit pairing `A ∧ S⁰ → A`, `a ∧ 1 = a`, `a ∧ ∞ = ∗` (`S⁰` is the unit of the smash).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1 (printed p. 7),
where the smash product with a based space is introduced.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
noncomputable def unitPairing (A : FiniteCW.{0}) : Pairing A.obj ((sphere ℝ).level 0) A.obj where
  toFun a s := Option.elim s A.obj.base fun _ => a
  continuous_toFun := by
    have : DiscreteTopology ((sphere ℝ).level 0) :=
      inferInstanceAs (DiscreteTopology (OnePoint (Fin 0 → ℝ)))
    refine continuous_prod_of_discrete_right.2 fun s => ?_
    cases s
    · exact continuous_const
    · exact continuous_id
  base_left s := by cases s <;> rfl
  base_right _ := rfl

/-- The unit pairings are natural: `g(a ∧ s) = g(a) ∧ s`.

Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem unitPairing_natural {A A' : FiniteCW.{0}} (g : A ⟶ A') (a : A.obj)
    (s : (sphere ℝ).level 0) :
    ((𝟭 FiniteCW.{0}).map g).hom.1 ((unitPairing A).toFun a s) =
      (unitPairing A').toFun (g.hom.1 a) s := by
  cases s
  · exact g.hom.2
  · rfl

/-- At `B = S⁰`, `− ∧ S⁰ = id`: the map `X ∧ S⁰ → X` sends `x ∧ 1` to `x` at every level (the
smash unit). Catches `σ` read at the basepoint of `B` (the zero map) and a `σ` not built by
`X(a ↦ φ(a, b))`.
See more: Mandell–May–Schwede–Shipley, §17 (printed p. 49), where the map
`σ : X(A) ∧ B → X(A ∧ B)` is defined.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBasedToShift_sphereZero (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW))) (A : FiniteCW.{0}) (x : X.obj A) :
    ((smashBasedToShift X ((sphere ℝ).level 0) (𝟭 _) unitPairing
        (fun g a s => unitPairing_natural g a s)).app A).1 (SmashProduct.mk _ _ x one) = x := by
  show (X.map (ObjectProperty.homMk ((unitPairing A).slice one))).1 x = x
  rw [show (ObjectProperty.homMk ((unitPairing A).slice one) : A ⟶ A) = 𝟙 A from
    InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext fun _ => rfl)), X.map_id]
  rfl

/-- At `X = W(S¹, -)` and `B = S⁰`, the map `X ∧ S⁰ → X` is not the zero map: it sends
`id ∧ 1` to `id`, which is not the basepoint.
See more: Mandell–May–Schwede–Shipley, §17 (printed p. 49), where the map
`σ : X(A) ∧ B → X(A ∧ B)` is defined.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBasedToShift_sphereZero_ne_base :
    ((smashBasedToShift (representedW (sphereW 1)) ((sphere ℝ).level 0) (𝟭 _) unitPairing
        (fun g a s => unitPairing_natural g a s)).app (sphereW 1)).1
        (SmashProduct.mk _ _ (𝟙 (sphereW 1).obj) one) ≠
      ((representedW (sphereW 1)).obj (sphereW 1)).base := by
  intro h
  have h2 := (smashBasedToShift_sphereZero (representedW (sphereW 1)) (sphereW 1)
    (𝟙 (sphereW 1).obj)).symm.trans h
  exact coe_ne_infty (0 : Fin 1 → ℝ)
    (congrArg (fun f : (sphereW 1).obj ⟶ (sphereW 1).obj =>
      f.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h2)

/-- The printed naturality of `σ : X(A) ∧ B → X(A ∧ B)` in `B`: for based maps `h : B → B'` and
`k : M → M'` with `k(φ(a, b)) = ψ(a, h(b))`, `σ_ψ ∘ (X(A) ∧ h) = X(k) ∘ σ_φ`.
See more: Mandell–May–Schwede–Shipley, §17 (printed p. 49), where `σ` and its naturality are
stated.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashBasedAssembly_natural_right (X : InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
      (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))
    {A M M' : FiniteCW.{0}} {B B' : PointedTop.{0}} [LocallyCompactSpace B] [T2Space B]
    [LocallyCompactSpace B'] [T2Space B'] (φ : Pairing A.obj B M.obj)
    (ψ : Pairing A.obj B' M'.obj) (h : B ⟶ B') (k : M ⟶ M')
    (hk : ∀ a b, k.hom.1 (φ.toFun a b) = ψ.toFun a (h.1 b)) :
    PointedTop.smashMap (𝟙 (X.obj A)) h ≫ smashBasedAssembly X ψ =
      smashBasedAssembly X φ ≫ X.map k := by
  refine Subtype.ext (ContinuousMap.ext (Quot.ind fun z => ?_))
  show (X.map (ObjectProperty.homMk (ψ.slice (h.1 z.2)))).1 z.1 =
    (X.map k).1 ((X.map (ObjectProperty.homMk (φ.slice z.2))).1 z.1)
  have e : ObjectProperty.homMk (ψ.slice (h.1 z.2)) =
      (ObjectProperty.homMk (φ.slice z.2) : A ⟶ M) ≫ k :=
    InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext fun a => (hk a z.2).symm))
  rw [e, X.map_comp]
  rfl

end WSpace.BasedTensorSanity
