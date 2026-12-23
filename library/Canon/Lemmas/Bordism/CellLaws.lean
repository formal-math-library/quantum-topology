/-
The laws of a strict homomorphism into the oriented bordism bicategory, on the bordisms.
-/
import Canon.Lemmas.Bordism.StrictCells

/-!
# The laws of a strict homomorphism into the oriented bordism bicategory

When the cells of a symmetric monoidal bicategory map to the oriented bordism bicategory by a strict
homomorphism (`BordismB.BicategoryCells`, `BordismB.MonoidalCells`), the bordisms under them obey
the geometric laws of that bicategory: the bordism of a composite is a gluing, identities are
cylinders, and the structure 2-cells are classes of mapping cylinders of canonical diffeomorphisms.

## Main results

* `BordismB.BicategoryCells.isGluing`, `hom_id`, `isVComp`, `isHComp`, `associator`, `leftUnitor`,
  `rightUnitor`: the laws of the compositions.
* `BordismB.MonoidalCells.hom_monoidal`, `hom₂_tensor`, `hom_assoc`, `hom_braiding`, `assocNat`,
  `pentagonator`, `hexagonators`, `syllepsis` and the like: the laws of the disjoint union.
-/

open CategoryTheory Bicategory

open scoped Manifold ContDiff CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace BordismB

variable {m : ℕ}

namespace BicategoryCells

variable {C : Type 1} [Bicategory.{1, 1} C] {obj : C → ClosedOrientedManifold m}
  {hom : ∀ {a b : C}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : BicategoryCells m C obj hom hom₂) {a b c d : C}

/-- The bordism of a composite is a gluing of the two bordisms. -/
theorem isGluing (f : a ⟶ b) (g : b ⟶ c) :
    IsGluing (hom f) (hom g) (hom (f ≫ g)) (K.inl f g) (K.inr f g) := by
  have e : hom (f ≫ g) = glue (hom f) (hom g) := K.hom_comp f g
  have hl := K.inl_heq f g
  have hr := K.inr_heq f g
  generalize K.inl f g = i at *
  generalize K.inr f g = j at *
  generalize hom (f ≫ g) = S at *
  subst e
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  exact isGluing_glueL_glueR _ _

/-- The incoming collar of a composite is that of its first piece. -/
theorem inCollar_comp (f : a ⟶ b) (g : b ⟶ c) (p : EuclideanHalfSpace 1 × (obj a).carrier) :
    (hom (f ≫ g)).inCollar p = K.inl f g ((hom f).inCollar p) := by
  have e : hom (f ≫ g) = glue (hom f) (hom g) := K.hom_comp f g
  have hl := K.inl_heq f g
  generalize K.inl f g = i at *
  generalize hom (f ≫ g) = S at *
  subst e
  obtain rfl := eq_of_heq hl
  rfl

/-- The outgoing collar of a composite is that of its second piece. -/
theorem outCollar_comp (f : a ⟶ b) (g : b ⟶ c) (p : EuclideanHalfSpace 1 × (obj c).carrier) :
    (hom (f ≫ g)).outCollar p = K.inr f g ((hom g).outCollar p) := by
  have e : hom (f ≫ g) = glue (hom f) (hom g) := K.hom_comp f g
  have hr := K.inr_heq f g
  generalize K.inr f g = j at *
  generalize hom (f ≫ g) = S at *
  subst e
  obtain rfl := eq_of_heq hr
  rfl

include K in
/-- The bordism of an identity is a cylinder. -/
theorem hom_id (a : C) :
    ∃ c : (Set.Icc (0 : ℝ) 1 × (obj a).carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), 𝓡∂ (m + 1)⟯
        (hom (𝟙 a)).carrier,
      IsProduct (hom (𝟙 a)) id c := by
  rw [show hom (𝟙 a) = cylinder (obj a) from K.map_id a]
  exact ⟨_, isProduct_cylinderChart (obj a)⟩

include K in
/-- The class of an identity is the class of the cylinder. -/
theorem hom₂_id (f : a ⟶ b) : hom₂ (𝟙 f) = TwoBordism.Class.id (hom f) :=
  K.map₂_id f

include K in
/-- The class of a vertical composite is the class of the vertical gluing. -/
theorem isVComp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    TwoBordism.Class.IsVComp (hom₂ η) (hom₂ θ) (hom₂ (η ≫ θ)) := by
  rw [show hom₂ (η ≫ θ) = TwoBordism.Class.vcomp (hom₂ η) (hom₂ θ) from K.map₂_comp η θ]
  exact TwoBordism.Class.isVComp_vcomp _ _

/-- The class of a horizontal composite is the class of the horizontal gluing. -/
theorem isHComp {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    TwoBordism.Class.IsHComp (K.inl f g) (K.inr f g) (K.inl f' g') (K.inr f' g') (hom₂ η) (hom₂ θ)
      (hom₂ ((η ▷ g) ≫ (f' ◁ θ))) := by
  have e₁ : hom (f ≫ g) = glue (hom f) (hom g) := K.hom_comp f g
  have e₂ : hom (f' ≫ g) = glue (hom f') (hom g) := K.hom_comp f' g
  have e₃ : hom (f' ≫ g') = glue (hom f') (hom g') := K.hom_comp f' g'
  have l₁ := K.inl_heq f g
  have r₁ := K.inr_heq f g
  have l₃ := K.inl_heq f' g'
  have r₃ := K.inr_heq f' g'
  have h₁ := K.map₂_whiskerRight η g
  have h₂ := K.map₂_whiskerLeft f' θ
  rw [show hom₂ ((η ▷ g) ≫ (f' ◁ θ)) = TwoBordism.Class.vcomp (hom₂ (η ▷ g)) (hom₂ (f' ◁ θ)) from
    K.map₂_comp _ _]
  generalize K.inl f g = i₁ at *
  generalize K.inr f g = j₁ at *
  generalize K.inl f' g' = i₃ at *
  generalize K.inr f' g' = j₃ at *
  generalize hom₂ (η ▷ g) = ηg at *
  generalize hom₂ (f' ◁ θ) = fθ at *
  generalize hom (f ≫ g) = S₁ at *
  generalize hom (f' ≫ g) = S₂ at *
  generalize hom (f' ≫ g') = S₃ at *
  subst e₁ e₂ e₃
  obtain rfl := eq_of_heq l₁
  obtain rfl := eq_of_heq r₁
  obtain rfl := eq_of_heq l₃
  obtain rfl := eq_of_heq r₃
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  exact (congrArg _ (Oriented.CobBicat.whiskerRight_comp_whiskerLeft_eq _ _)).mpr
    (TwoBordism.Class.isHComp_hglue (hom₂ η) (hom₂ θ))

/-- The associator is the class of the mapping cylinder of the diffeomorphism which matches the
three pieces. -/
theorem associator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ∃ Θ : (hom ((f ≫ g) ≫ h)).carrier → (hom (f ≫ g ≫ h)).carrier,
      (hom₂ (α_ f g h).hom).IsMappingCylinder Θ ∧
      (∀ p, Θ (K.inl (f ≫ g) h (K.inl f g p)) = K.inl f (g ≫ h) p) ∧
      (∀ q, Θ (K.inl (f ≫ g) h (K.inr f g q)) = K.inr f (g ≫ h) (K.inl g h q)) ∧
      ∀ r, Θ (K.inr (f ≫ g) h r) = K.inr f (g ≫ h) (K.inr g h r) := by
  have e₁ : hom (f ≫ g) = glue (hom f) (hom g) := K.hom_comp f g
  have e₂ : hom ((f ≫ g) ≫ h) = glue (hom (f ≫ g)) (hom h) := K.hom_comp (f ≫ g) h
  have e₃ : hom (g ≫ h) = glue (hom g) (hom h) := K.hom_comp g h
  have e₄ : hom (f ≫ g ≫ h) = glue (hom f) (hom (g ≫ h)) := K.hom_comp f (g ≫ h)
  have l₁ := K.inl_heq f g
  have r₁ := K.inr_heq f g
  have l₂ := K.inl_heq (f ≫ g) h
  have r₂ := K.inr_heq (f ≫ g) h
  have l₃ := K.inl_heq g h
  have r₃ := K.inr_heq g h
  have l₄ := K.inl_heq f (g ≫ h)
  have r₄ := K.inr_heq f (g ≫ h)
  have hα := K.map₂_associator f g h
  generalize K.inl f g = i₁ at *
  generalize K.inr f g = j₁ at *
  generalize K.inl (f ≫ g) h = i₂ at *
  generalize K.inr (f ≫ g) h = j₂ at *
  generalize K.inl g h = i₃ at *
  generalize K.inr g h = j₃ at *
  generalize K.inl f (g ≫ h) = i₄ at *
  generalize K.inr f (g ≫ h) = j₄ at *
  generalize hom₂ (α_ f g h).hom = α at *
  generalize hom ((f ≫ g) ≫ h) = S₂ at *
  generalize hom (f ≫ g ≫ h) = S₄ at *
  generalize hom (f ≫ g) = S₁ at *
  generalize hom (g ≫ h) = S₃ at *
  subst e₂ e₄ e₁ e₃
  obtain rfl := eq_of_heq l₁
  obtain rfl := eq_of_heq r₁
  obtain rfl := eq_of_heq l₂
  obtain rfl := eq_of_heq r₂
  obtain rfl := eq_of_heq l₃
  obtain rfl := eq_of_heq r₃
  obtain rfl := eq_of_heq l₄
  obtain rfl := eq_of_heq r₄
  obtain rfl := eq_of_heq hα
  exact ⟨assocDiffeo (hom f) (hom g) (hom h), Oriented.CobBicat.isMappingCylinder_ofDiffeo _,
    assocDiffeo_left _ _ _, assocDiffeo_middle _ _ _, assocDiffeo_right _ _ _⟩

/-- The left unitor is the class of the mapping cylinder of a diffeomorphism which pushes the
cylinder into the incoming collar, along the collar lines. -/
theorem leftUnitor (f : a ⟶ b) :
    ∃ Θ : (hom (𝟙 a ≫ f)).carrier → (hom f).carrier,
      (hom₂ (λ_ f).hom).IsMappingCylinder Θ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : (hom f).carrier,
        p ∉ (hom f).inCollar '' {q | q.1.1 0 < ε} → Θ (K.inr (𝟙 a) f p) = p) ∧
      ∀ (t : EuclideanHalfSpace 1) (x : (obj a).carrier),
        (∃ t', Θ (K.inl (𝟙 a) f ((hom (𝟙 a)).inCollar (t, x))) = (hom f).inCollar (t', x)) ∧
        (∃ t', Θ (K.inl (𝟙 a) f ((hom (𝟙 a)).outCollar (t, x))) = (hom f).inCollar (t', x)) ∧
        ∃ t', Θ (K.inr (𝟙 a) f ((hom f).inCollar (t, x))) = (hom f).inCollar (t', x) := by
  have e₁ : hom (𝟙 a) = cylinder (obj a) := K.map_id a
  have e₂ : hom (𝟙 a ≫ f) = glue (hom (𝟙 a)) (hom f) := K.hom_comp (𝟙 a) f
  have l := K.inl_heq (𝟙 a) f
  have r := K.inr_heq (𝟙 a) f
  have hα := K.map₂_leftUnitor f
  generalize K.inl (𝟙 a) f = i at *
  generalize K.inr (𝟙 a) f = j at *
  generalize hom₂ (λ_ f).hom = α at *
  generalize hom (𝟙 a ≫ f) = S₂ at *
  generalize hom (𝟙 a) = S₁ at *
  subst e₂ e₁
  obtain rfl := eq_of_heq l
  obtain rfl := eq_of_heq r
  obtain rfl := eq_of_heq hα
  exact Oriented.CobBicat.exists_leftUnitor_lines (X := obj a) (Y := obj b) (hom f)

/-- The right unitor is the class of the mapping cylinder of a diffeomorphism which pushes the
cylinder into the outgoing collar, along the collar lines. -/
theorem rightUnitor (f : a ⟶ b) :
    ∃ Θ : (hom (f ≫ 𝟙 b)).carrier → (hom f).carrier,
      (hom₂ (ρ_ f).hom).IsMappingCylinder Θ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : (hom f).carrier,
        p ∉ (hom f).outCollar '' {q | q.1.1 0 < ε} → Θ (K.inl f (𝟙 b) p) = p) ∧
      ∀ (t : EuclideanHalfSpace 1) (y : (obj b).carrier),
        (∃ t', Θ (K.inl f (𝟙 b) ((hom f).outCollar (t, y))) = (hom f).outCollar (t', y)) ∧
        (∃ t', Θ (K.inr f (𝟙 b) ((hom (𝟙 b)).inCollar (t, y))) = (hom f).outCollar (t', y)) ∧
        ∃ t', Θ (K.inr f (𝟙 b) ((hom (𝟙 b)).outCollar (t, y))) = (hom f).outCollar (t', y) := by
  have e₁ : hom (𝟙 b) = cylinder (obj b) := K.map_id b
  have e₂ : hom (f ≫ 𝟙 b) = glue (hom f) (hom (𝟙 b)) := K.hom_comp f (𝟙 b)
  have l := K.inl_heq f (𝟙 b)
  have r := K.inr_heq f (𝟙 b)
  have hα := K.map₂_rightUnitor f
  generalize K.inl f (𝟙 b) = i at *
  generalize K.inr f (𝟙 b) = j at *
  generalize hom₂ (ρ_ f).hom = α at *
  generalize hom (f ≫ 𝟙 b) = S₂ at *
  generalize hom (𝟙 b) = S₁ at *
  subst e₂ e₁
  obtain rfl := eq_of_heq l
  obtain rfl := eq_of_heq r
  obtain rfl := eq_of_heq hα
  exact Oriented.CobBicat.exists_rightUnitor_lines (X := obj a) (Y := obj b) (hom f)

end BicategoryCells

namespace MonoidalCells

open Oriented Oriented.CobBicat BicategoryCells

variable {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' a'' b b' b'' c c' : M.carrier}

include K in
/-- The manifold of a tensor product is the disjoint union, and that of the unit is empty. -/
theorem obj_monoidal :
    (∀ a b : M.carrier, obj (M.monoidal.tensorObj a b) = (obj a).sum (obj b)) ∧
      obj M.monoidal.tensorUnit.unit = ClosedOrientedManifold.empty m :=
  ⟨K.map_tensorObj, K.map_tensorUnit⟩

/-- The bordism of a tensor product is the disjoint union, with the two summands included. -/
theorem hom_monoidal (f : a ⟶ a') (g : b ⟶ b') :
    cast (congrArg₂ BordismB (K.obj_monoidal.1 a b) (K.obj_monoidal.1 a' b'))
        (hom (M.monoidal.tensorHom f g)) = (hom f).sum (hom g) ∧
    HEq (K.sumInl f g)
      (Sum.inl : (hom f).carrier → (hom f).carrier ⊕ (hom g).carrier) ∧
    HEq (K.sumInr f g)
      (Sum.inr : (hom g).carrier → (hom f).carrier ⊕ (hom g).carrier) :=
  ⟨cast_eq_iff_heq.2 (K.map_tensorHom f g), cast_heq _ _, cast_heq _ _⟩

include K in
/-- The class of a tensor product is the class of the disjoint union. -/
theorem hom₂_tensor {f f' : a ⟶ a'} {g g' : b ⟶ b'} (η : f ⟶ f')
    (θ : g ⟶ g') (W : TwoBordism (hom f) (hom f')) (W' : TwoBordism (hom g) (hom g'))
    (hη : hom₂ η = TwoBordism.Class.mk W) (hθ : hom₂ θ = TwoBordism.Class.mk W') :
    HEq (hom₂ (M.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))))
      (TwoBordism.Class.mk (W.sum W')) := by
  refine (K.map_tensorMap₂ η θ).trans (heq_of_eq ?_)
  change TwoBordism.Class.sum (hom₂ η) (hom₂ θ) = _
  rw [hη, hθ]
  exact TwoBordism.Class.sum_mk W W'

include K in
/-- The associator is a product over the bijection which regroups the three manifolds. -/
theorem hom_assoc (a b c : M.carrier) :
    IsProductOver (hom (M.monoidal.assocApp a b c))
      (Equiv.sumAssoc (obj a).carrier (obj b).carrier (obj c).carrier) ∧
    IsProductOver (hom (M.monoidal.assocInvApp a b c))
      (Equiv.sumAssoc (obj a).carrier (obj b).carrier (obj c).carrier).symm :=
  ⟨(K.liesOver_assoc rfl rfl rfl).1.isProductOver
      (isProductOver_companion (Tight.sumAssoc (obj a) (obj b) (obj c))),
    (K.liesOver_assoc rfl rfl rfl).2.isProductOver
      (isProductOver_companion (Tight.sumAssoc (obj a) (obj b) (obj c)).symm)⟩

include K in
/-- The left unitor is a product over the bijection which drops the empty manifold. -/
theorem hom_leftUnitor (a : M.carrier) :
    IsProductOver (hom (M.monoidal.tensorUnit.lApp a))
      (Equiv.emptySum (ClosedOrientedManifold.empty m).carrier (obj a).carrier) ∧
    IsProductOver (hom (M.monoidal.tensorUnit.leftUnitor.inv.app a))
      (Equiv.emptySum (ClosedOrientedManifold.empty m).carrier (obj a).carrier).symm :=
  ⟨(K.liesOver_leftUnitor rfl).1.isProductOver (isProductOver_companion (Tight.emptySum (obj a))),
    (K.liesOver_leftUnitor rfl).2.isProductOver
      (isProductOver_companion (Tight.emptySum (obj a)).symm)⟩

include K in
/-- The right unitor is a product over the bijection which drops the empty manifold. -/
theorem hom_rightUnitor (a : M.carrier) :
    IsProductOver (hom (M.monoidal.tensorUnit.rApp a))
      (Equiv.sumEmpty (obj a).carrier (ClosedOrientedManifold.empty m).carrier) ∧
    IsProductOver (hom (M.monoidal.tensorUnit.rightUnitor.inv.app a))
      (Equiv.sumEmpty (obj a).carrier (ClosedOrientedManifold.empty m).carrier).symm :=
  ⟨(K.liesOver_rightUnitor rfl).1.isProductOver (isProductOver_companion (Tight.sumEmpty (obj a))),
    (K.liesOver_rightUnitor rfl).2.isProductOver
      (isProductOver_companion (Tight.sumEmpty (obj a)).symm)⟩

include K in
/-- The braiding is a product over the bijection which exchanges the two manifolds. -/
theorem hom_braiding (a b : M.carrier) :
    IsProductOver (hom (M.symmetric.braiding.bApp a b))
      (Equiv.sumComm (obj a).carrier (obj b).carrier) ∧
    IsProductOver (hom (M.symmetric.braiding.bInvApp a b))
      (Equiv.sumComm (obj a).carrier (obj b).carrier).symm :=
  ⟨(K.liesOver_braiding rfl rfl).1.isProductOver
      (isProductOver_companion (Tight.sumComm (obj a) (obj b))),
    (K.liesOver_braiding rfl rfl).2.isProductOver
      (isProductOver_companion (Tight.sumComm (obj a) (obj b)).symm)⟩

/-- The unit and the counit of the associator follow the segments. -/
theorem assocUnit (a b c : M.carrier) :
    (hom₂ (M.monoidal.assocUnitIso a b c).hom).IsLineClass
      productLines K.toBicategoryCells.productLines₂ ∧
    (hom₂ (M.monoidal.assocCounitIso a b c).hom).IsLineClass
      K.toBicategoryCells.productLines₂ productLines :=
  isLineClass_unit K.toBicategoryCells (K.liesOver_assoc rfl rfl rfl)
    (K.map_associator a b c).2.2.1 (K.map_associator a b c).2.2.2

/-- The unit and the counit of the left unitor follow the segments. -/
theorem leftUnitorUnit (a : M.carrier) :
    (hom₂ (M.monoidal.tensorUnit.leftUnitor.unit.hom.as.app a)).IsLineClass
      productLines K.toBicategoryCells.productLines₂ ∧
    (hom₂ (M.monoidal.tensorUnit.leftUnitor.counit.hom.as.app a)).IsLineClass
      K.toBicategoryCells.productLines₂ productLines :=
  isLineClass_unit K.toBicategoryCells (K.liesOver_leftUnitor rfl)
    (K.map_leftUnitor a).2.2.1 (K.map_leftUnitor a).2.2.2

/-- The unit and the counit of the right unitor follow the segments. -/
theorem rightUnitorUnit (a : M.carrier) :
    (hom₂ (M.monoidal.tensorUnit.rightUnitor.unit.hom.as.app a)).IsLineClass
      productLines K.toBicategoryCells.productLines₂ ∧
    (hom₂ (M.monoidal.tensorUnit.rightUnitor.counit.hom.as.app a)).IsLineClass
      K.toBicategoryCells.productLines₂ productLines :=
  isLineClass_unit K.toBicategoryCells (K.liesOver_rightUnitor rfl)
    (K.map_rightUnitor a).2.2.1 (K.map_rightUnitor a).2.2.2

/-- The unit and the counit of the braiding follow the segments. -/
theorem braidingUnit (a b : M.carrier) :
    (hom₂ (M.symmetric.braiding.unit.hom.as.app (a, b))).IsLineClass
      productLines K.toBicategoryCells.productLines₂ ∧
    (hom₂ (M.symmetric.braiding.bCounitIso a b).hom).IsLineClass
      K.toBicategoryCells.productLines₂ productLines :=
  isLineClass_unit K.toBicategoryCells (K.liesOver_braiding rfl rfl)
    (K.map_braiding a b).2.2.1 (K.map_braiding a b).2.2.2

/-- The pentagonator follows the segments. -/
theorem pentagonator (a b c d : M.carrier) :
    (hom₂ (M.monoidal.pentagonator.app a b c d).hom).IsLineClass
      K.toBicategoryCells.productLines₃ K.toBicategoryCells.productLines₂ :=
  have κ := K.toBicategoryCells
  have hab := K.obj_tensor_of_eq (rfl : obj a = obj a) (rfl : obj b = obj b)
  have hbc := K.obj_tensor_of_eq (rfl : obj b = obj b) (rfl : obj c = obj c)
  have hcd := K.obj_tensor_of_eq (rfl : obj c = obj c) (rfl : obj d = obj d)
  isLineClass_of_linesOver
    ((K.liesOver_tensor (K.liesOver_assoc rfl rfl rfl).1 (liesOver_id κ rfl)).productLines.comp κ
      ((K.liesOver_assoc rfl hbc rfl).1.productLines.comp κ
        (K.liesOver_tensor (liesOver_id κ rfl) (K.liesOver_assoc rfl rfl rfl).1).productLines))
    ((K.liesOver_assoc hab rfl rfl).1.productLines.comp κ
      (K.liesOver_assoc rfl rfl hcd).1.productLines)
    (K.map_pentagonator a b c d) (pentagonator_lines _ _ _ _)

/-- The 2-unitors follow the segments. -/
theorem twoUnitors (a b : M.carrier) :
    (hom₂ (M.monoidal.twoUnitors.lambda a b).inv).IsLineClass
      K.toBicategoryCells.productLines₂ productLines ∧
    (hom₂ (M.monoidal.twoUnitors.mu a b).inv).IsLineClass
      K.toBicategoryCells.productLines₂ productLines ∧
    (hom₂ (M.monoidal.twoUnitors.rho a b).inv).IsLineClass
      K.toBicategoryCells.productLines₂ productLines :=
  have κ := K.toBicategoryCells
  have hab := K.obj_tensor_of_eq (rfl : obj a = obj a) (rfl : obj b = obj b)
  have hl := K.liesOver_tensor (K.liesOver_leftUnitor (a := a) rfl).1 (liesOver_id κ (a := b) rfl)
  have hr := K.liesOver_tensor (K.liesOver_rightUnitor (a := a) rfl).1 (liesOver_id κ (a := b) rfl)
  have hl' := K.liesOver_tensor (liesOver_id κ (a := a) rfl) (K.liesOver_leftUnitor (a := b) rfl).1
  have hr' := K.liesOver_tensor (liesOver_id κ (a := a) rfl) (K.liesOver_rightUnitor (a := b) rfl).1
  have h₁ := (K.liesOver_assoc K.map_tensorUnit (rfl : obj a = _) (rfl : obj b = _)).1
  have h₂ := (K.liesOver_assoc (rfl : obj a = _) K.map_tensorUnit (rfl : obj b = _)).1
  have h₃ := (K.liesOver_assoc (rfl : obj a = _) (rfl : obj b = _) K.map_tensorUnit).1
  have h := K.map_twoUnitors a b
  have h' := twoUnitors_lines (obj a) (obj b)
  ⟨isLineClass_of_linesOver (h₁.productLines.comp κ (K.liesOver_leftUnitor hab).1.productLines)
      hl.productLines (κ.inv_heq hl (h₁.comp κ (K.liesOver_leftUnitor hab).1) h.1) h'.1,
    isLineClass_of_linesOver (h₂.productLines.comp κ hl'.productLines) hr.productLines
      (κ.inv_heq hr (h₂.comp κ hl') h.2.1) h'.2.1,
    isLineClass_of_linesOver (h₃.productLines.comp κ hr'.productLines)
      (K.liesOver_rightUnitor hab).1.productLines
      (κ.inv_heq (K.liesOver_rightUnitor hab).1 (h₃.comp κ hr') h.2.2) h'.2.2⟩

/-- The hexagonators follow the segments. -/
theorem hexagonators (a b c : M.carrier) :
    (hom₂ (M.symmetric.hexagonators.hexR a b c).hom).IsLineClass
      K.toBicategoryCells.productLines₃ K.toBicategoryCells.productLines₃ ∧
    (hom₂ (M.symmetric.hexagonators.hexS a b c).hom).IsLineClass
      K.toBicategoryCells.productLines₃ K.toBicategoryCells.productLines₃ :=
  have κ := K.toBicategoryCells
  have hab := K.obj_tensor_of_eq (rfl : obj a = obj a) (rfl : obj b = obj b)
  have hbc := K.obj_tensor_of_eq (rfl : obj b = obj b) (rfl : obj c = obj c)
  have h := K.map_hexagonators a b c
  have h' := hexagonators_lines (obj a) (obj b) (obj c)
  ⟨isLineClass_of_linesOver
      ((K.liesOver_assoc rfl rfl rfl).1.productLines.comp κ
        ((K.liesOver_braiding rfl hbc).1.productLines.comp κ
          (K.liesOver_assoc rfl rfl rfl).1.productLines))
      ((K.liesOver_tensor (K.liesOver_braiding rfl rfl).1 (liesOver_id κ rfl)).productLines.comp κ
        ((K.liesOver_assoc rfl rfl rfl).1.productLines.comp κ
          (K.liesOver_tensor (liesOver_id κ rfl) (K.liesOver_braiding rfl rfl).1).productLines))
      h.1 h'.1,
    isLineClass_of_linesOver
      ((K.liesOver_assoc rfl rfl rfl).2.productLines.comp κ
        ((K.liesOver_braiding hab rfl).1.productLines.comp κ
          (K.liesOver_assoc rfl rfl rfl).2.productLines))
      ((K.liesOver_tensor (liesOver_id κ rfl) (K.liesOver_braiding rfl rfl).1).productLines.comp κ
        ((K.liesOver_assoc rfl rfl rfl).2.productLines.comp κ
          (K.liesOver_tensor (K.liesOver_braiding rfl rfl).1 (liesOver_id κ rfl)).productLines))
      h.2 h'.2⟩

include K in
/-- The comparison of the tensor product of two identities follows the segments. -/
theorem tensorId (a b : M.carrier) :
    (hom₂ (M.monoidal.tensorIdIso a b).hom).IsLineClass productLines productLines :=
  have κ := K.toBicategoryCells
  isLineClass_of_linesOver
    (K.liesOver_tensor (liesOver_id κ rfl) (liesOver_id κ rfl)).productLines
    (liesOver_id κ (K.map_tensorObj a b)).productLines (K.map_tensorIdIso a b)
    (tensorId_lines (obj a) (obj b))

/-- The comparison of the tensor product of two composites matches the four pieces. -/
theorem tensorComp (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') (g' : b' ⟶ b'') :
    ∃ Θ : (hom (M.monoidal.tensorHom (f ≫ f') (g ≫ g'))).carrier →
        (hom (M.monoidal.tensorHom f g ≫ M.monoidal.tensorHom f' g')).carrier,
      (hom₂ (M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom).IsMappingCylinder Θ ∧
      (∀ p, Θ (K.sumInl (f ≫ f') (g ≫ g') (K.inl f f' p)) = K.inl _ _ (K.sumInl f g p)) ∧
      (∀ p, Θ (K.sumInl (f ≫ f') (g ≫ g') (K.inr f f' p)) = K.inr _ _ (K.sumInl f' g' p)) ∧
      (∀ q, Θ (K.sumInr (f ≫ f') (g ≫ g') (K.inl g g' q)) = K.inl _ _ (K.sumInr f g q)) ∧
      ∀ q, Θ (K.sumInr (f ≫ f') (g ≫ g') (K.inr g g' q)) = K.inr _ _ (K.sumInr f' g' q) := by
  have o₀ : obj (M.monoidal.tensorObj a b) = (obj a).sum (obj b) := K.map_tensorObj a b
  have o₁ : obj (M.monoidal.tensorObj a' b') = (obj a').sum (obj b') := K.map_tensorObj a' b'
  have o₂ : obj (M.monoidal.tensorObj a'' b'') = (obj a'').sum (obj b'') := K.map_tensorObj a'' b''
  have e₁ : hom (f ≫ f') = glue (hom f) (hom f') := K.hom_comp f f'
  have e₂ : hom (g ≫ g') = glue (hom g) (hom g') := K.hom_comp g g'
  have e₃ : HEq (hom (M.monoidal.tensorHom f g)) ((hom f).sum (hom g)) := K.map_tensorHom f g
  have e₄ : HEq (hom (M.monoidal.tensorHom f' g')) ((hom f').sum (hom g')) := K.map_tensorHom f' g'
  have e₅ : HEq (hom (M.monoidal.tensorHom (f ≫ f') (g ≫ g')))
    ((hom (f ≫ f')).sum (hom (g ≫ g'))) := K.map_tensorHom (f ≫ f') (g ≫ g')
  have e₆ : hom (M.monoidal.tensorHom f g ≫ M.monoidal.tensorHom f' g') =
    glue (hom (M.monoidal.tensorHom f g)) (hom (M.monoidal.tensorHom f' g')) := K.hom_comp _ _
  have l₁ := K.inl_heq f f'
  have r₁ := K.inr_heq f f'
  have l₂ := K.inl_heq g g'
  have r₂ := K.inr_heq g g'
  have l₆ := K.inl_heq (M.monoidal.tensorHom f g) (M.monoidal.tensorHom f' g')
  have r₆ := K.inr_heq (M.monoidal.tensorHom f g) (M.monoidal.tensorHom f' g')
  have l₃ := (K.hom_monoidal f g).2.1
  have r₃ := (K.hom_monoidal f g).2.2
  have l₄ := (K.hom_monoidal f' g').2.1
  have r₄ := (K.hom_monoidal f' g').2.2
  have l₅ := (K.hom_monoidal (f ≫ f') (g ≫ g')).2.1
  have r₅ := (K.hom_monoidal (f ≫ f') (g ≫ g')).2.2
  have h := K.map_tensorMapComp f f' g g'
  generalize K.inl f f' = i₁ at *
  generalize K.inr f f' = j₁ at *
  generalize K.inl g g' = i₂ at *
  generalize K.inr g g' = j₂ at *
  generalize K.inl (M.monoidal.tensorHom f g) (M.monoidal.tensorHom f' g') = i₆ at *
  generalize K.inr (M.monoidal.tensorHom f g) (M.monoidal.tensorHom f' g') = j₆ at *
  generalize K.sumInl f g = i₃ at *
  generalize K.sumInr f g = j₃ at *
  generalize K.sumInl f' g' = i₄ at *
  generalize K.sumInr f' g' = j₄ at *
  generalize K.sumInl (f ≫ f') (g ≫ g') = i₅ at *
  generalize K.sumInr (f ≫ f') (g ≫ g') = j₅ at *
  generalize hom₂ (M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom = η at *
  generalize hom (M.monoidal.tensorHom (f ≫ f') (g ≫ g')) = S₅ at *
  generalize hom (M.monoidal.tensorHom f g ≫ M.monoidal.tensorHom f' g') = S₆ at *
  generalize hom (M.monoidal.tensorHom f g) = S₃ at *
  generalize hom (M.monoidal.tensorHom f' g') = S₄ at *
  generalize hom (f ≫ f') = S₁ at *
  generalize hom (g ≫ g') = S₂ at *
  generalize obj (M.monoidal.tensorObj a b) = A₀ at *
  generalize obj (M.monoidal.tensorObj a' b') = A₁ at *
  generalize obj (M.monoidal.tensorObj a'' b'') = A₂ at *
  subst o₀ o₁ o₂
  obtain rfl := eq_of_heq e₃
  obtain rfl := eq_of_heq e₄
  subst e₁ e₂ e₆
  obtain rfl := eq_of_heq e₅
  obtain rfl := eq_of_heq l₁
  obtain rfl := eq_of_heq r₁
  obtain rfl := eq_of_heq l₂
  obtain rfl := eq_of_heq r₂
  obtain rfl := eq_of_heq l₃
  obtain rfl := eq_of_heq r₃
  obtain rfl := eq_of_heq l₄
  obtain rfl := eq_of_heq r₄
  obtain rfl := eq_of_heq l₅
  obtain rfl := eq_of_heq r₅
  obtain rfl := eq_of_heq l₆
  obtain rfl := eq_of_heq r₆
  obtain rfl := eq_of_heq h
  exact tensorComp_lines (hom f) (hom f') (hom g) (hom g')

/-- The inclusion of the first summand of a tensor product is that of the disjoint union. -/
theorem sumInl_heq {X X' Y Y' : CobBicat m} {f : a ⟶ a'} {g : b ⟶ b'} {F : X ⟶ X'} {G : Y ⟶ Y'}
    (hf : LiesOver hom f F) (hg : LiesOver hom g G) :
    HEq (K.sumInl f g)
      (Sum.inl : BordismB.carrier F → BordismB.carrier F ⊕ BordismB.carrier G) := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨rfl, rfl, hg⟩ := hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact (K.hom_monoidal f g).2.1

/-- The inclusion of the second summand of a tensor product is that of the disjoint union. -/
theorem sumInr_heq {X X' Y Y' : CobBicat m} {f : a ⟶ a'} {g : b ⟶ b'} {F : X ⟶ X'} {G : Y ⟶ Y'}
    (hf : LiesOver hom f F) (hg : LiesOver hom g G) :
    HEq (K.sumInr f g)
      (Sum.inr : BordismB.carrier G → BordismB.carrier F ⊕ BordismB.carrier G) := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨rfl, rfl, hg⟩ := hg
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact (K.hom_monoidal f g).2.2

/-- The naturality 2-cell of the associator follows the lines and regroups the three bordisms. -/
theorem assocNat (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    ∃ Θ : K.toBicategoryCells.SquareMap (M.monoidal.assocNat f g h).hom,
      Θ.Matches (hom f) (K.sumInl _ h ∘ K.sumInl f g) (K.sumInl f _) ∧
      Θ.Matches (hom g) (K.sumInl _ h ∘ K.sumInr f g) (K.sumInr f _ ∘ K.sumInl g h) ∧
      Θ.Matches (hom h) (K.sumInr _ h) (K.sumInr f _ ∘ K.sumInr g h) := by
  have hf : LiesOver hom f (hom f) := .refl f
  have hg : LiesOver hom g (hom g) := .refl g
  have hh : LiesOver hom h (hom h) := .refl h
  have hfg := K.liesOver_tensor hf hg
  have hgh := K.liesOver_tensor hg hh
  have h₁ := K.liesOver_tensor hfg hh
  have h₂ := K.liesOver_tensor hf hgh
  obtain ⟨Θ', h₃, h₄, h₅, h₆, h₇⟩ := assocNat_lines (hom f) (hom g) (hom h)
  obtain ⟨Θ, hΘ⟩ := exists_squareMap K.toBicategoryCells h₁ (K.liesOver_assoc rfl rfl rfl).1
    (K.liesOver_assoc rfl rfl rfl).1 h₂ (K.map_assocNat f g h) h₃ h₄
  exact ⟨Θ, hΘ _ _ _ _ _ (comp_heq hfg.carrier_eq h₁.carrier_eq (K.sumInl_heq hfg hh)
      (K.sumInl_heq hf hg)) (K.sumInl_heq hf hgh) h₅,
    hΘ _ _ _ _ _ (comp_heq hfg.carrier_eq h₁.carrier_eq (K.sumInl_heq hfg hh)
      (K.sumInr_heq hf hg)) (comp_heq hgh.carrier_eq h₂.carrier_eq (K.sumInr_heq hf hgh)
      (K.sumInl_heq hg hh)) h₆,
    hΘ _ _ _ _ _ (K.sumInr_heq hfg hh) (comp_heq hgh.carrier_eq h₂.carrier_eq
      (K.sumInr_heq hf hgh) (K.sumInr_heq hg hh)) h₇⟩

/-- The naturality 2-cell of the left unitor follows the lines and fixes the bordism. -/
theorem leftUnitorNat (f : a ⟶ a') :
    ∃ Θ : K.toBicategoryCells.SquareMap (M.monoidal.tensorUnit.lNat f).hom,
      Θ.Matches (hom f) (K.sumInr _ f) id := by
  have hf : LiesOver hom f (hom f) := .refl f
  have hi := liesOver_id K.toBicategoryCells K.map_tensorUnit
  obtain ⟨Θ', h₁, h₂, h₃⟩ := leftUnitorNat_lines (hom f)
  obtain ⟨Θ, hΘ⟩ := exists_squareMap K.toBicategoryCells (K.liesOver_tensor hi hf)
    (K.liesOver_leftUnitor rfl).1 (K.liesOver_leftUnitor rfl).1 hf (K.map_leftUnitorNat f) h₁ h₂
  exact ⟨Θ, hΘ _ _ _ _ _ (K.sumInr_heq hi hf) HEq.rfl h₃⟩

/-- The naturality 2-cell of the right unitor follows the lines and fixes the bordism. -/
theorem rightUnitorNat (f : a ⟶ a') :
    ∃ Θ : K.toBicategoryCells.SquareMap (M.monoidal.tensorUnit.rNat f).hom,
      Θ.Matches (hom f) (K.sumInl f _) id := by
  have hf : LiesOver hom f (hom f) := .refl f
  have hi := liesOver_id K.toBicategoryCells K.map_tensorUnit
  obtain ⟨Θ', h₁, h₂, h₃⟩ := rightUnitorNat_lines (hom f)
  obtain ⟨Θ, hΘ⟩ := exists_squareMap K.toBicategoryCells (K.liesOver_tensor hf hi)
    (K.liesOver_rightUnitor rfl).1 (K.liesOver_rightUnitor rfl).1 hf (K.map_rightUnitorNat f) h₁ h₂
  exact ⟨Θ, hΘ _ _ _ _ _ (K.sumInl_heq hf hi) HEq.rfl h₃⟩

/-- The naturality 2-cell of the braiding follows the lines and exchanges the two bordisms. -/
theorem braidingNat (f : a ⟶ a') (g : b ⟶ b') :
    ∃ Θ : K.toBicategoryCells.SquareMap (M.symmetric.braiding.bNat f g).hom,
      Θ.Matches (hom f) (K.sumInl f g) (K.sumInr g f) ∧
      Θ.Matches (hom g) (K.sumInr f g) (K.sumInl g f) := by
  have hf : LiesOver hom f (hom f) := .refl f
  have hg : LiesOver hom g (hom g) := .refl g
  obtain ⟨Θ', h₁, h₂, h₃, h₄⟩ := braidingNat_lines (hom f) (hom g)
  obtain ⟨Θ, hΘ⟩ := exists_squareMap K.toBicategoryCells (K.liesOver_tensor hf hg)
    (K.liesOver_braiding rfl rfl).1 (K.liesOver_braiding rfl rfl).1 (K.liesOver_tensor hg hf)
    (K.map_braidingNat f g) h₁ h₂
  exact ⟨Θ, hΘ _ _ _ _ _ (K.sumInl_heq hf hg) (K.sumInr_heq hg hf) h₃,
    hΘ _ _ _ _ _ (K.sumInr_heq hf hg) (K.sumInl_heq hg hf) h₄⟩

include K in
/-- The syllepsis follows the segments. -/
theorem syllepsis (a b : M.carrier) :
    (hom₂ (M.symmetric.syllepsis.app a b).hom).IsLineClass productLines productLines :=
  isLineClass_of_linesOver (K.liesOver_braiding rfl rfl).1.productLines
    (K.liesOver_braiding rfl rfl).2.productLines (K.map_syllepsis a b) (syllepsis_lines _ _)

end MonoidalCells

end BordismB
