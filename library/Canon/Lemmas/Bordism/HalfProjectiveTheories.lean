import Canon.Bordism.HalfProjective
import Canon.Bordism.TQFT
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.GluingRank
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Constructions of half-projective topological quantum field theories

## Main definitions

* `BordismB.HalfProjectiveTQFT.ofTQFT Z`: a topological quantum field theory with values in the
  modules over `R` is a half-projective theory with respect to `1`.
* `BordismB.HalfProjectiveTQFT.toTQFT Z`: a half-projective theory with respect to `1` is a
  topological quantum field theory.
* `BordismB.HalfProjectiveTQFT.ofWeight x w`: the half-projective theory with respect to `x`
  whose modules are all the ground ring and whose maps are the multiplications by the scalars
  `w f`, for a weight `w` on the classes of bordisms which is multiplicative under disjoint
  unions, multiplicative up to `x ^ μ` under gluings and `1` on the structure isomorphisms.
* `BordismB.HalfProjectiveTQFT.componentTheory m x`: for a unit `x`, the half-projective theory
  with respect to `x` whose map on the class of a bordism `W : M → N` is the multiplication by
  `x ^ (b₀(W) - b₀(M))`.

## Main results

* `BordismB.HalfProjectiveTQFT.map_comp_of_gluingRank_eq_zero`: the value of a gluing with
  `μ = 0` is the composite of the values.
* `BordismB.HalfProjectiveTQFT.map_comp_eq_zero`: with respect to `0`, the value of a gluing with
  `μ ≠ 0` is zero.
* `BordismB.HalfProjectiveTQFT.map_comp_one`: a half-projective theory with respect to `1` is
  functorial.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

namespace HalfProjectiveTQFT

variable {m : ℕ} {R : Type} [CommRing R] {x : R} {M N P : ClosedOrientedManifold m}

/-- The value of a gluing with `μ = 0` is the composite of the values. -/
theorem map_comp_of_gluingRank_eq_zero (Z : HalfProjectiveTQFT m R x) (W₁ : BordismB M N)
    (W₂ : BordismB N P) (h : gluingRank W₁ W₂ = 0) :
    Z.map ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P)) =
      Z.map (Hom.mk W₁ : M ⟶ N) ≫ Z.map (Hom.mk W₂ : N ⟶ P) := by
  rw [Z.map_comp, h, pow_zero, one_smul]

/-- With respect to `0`, the value of a gluing with `μ ≠ 0` is zero. -/
theorem map_comp_eq_zero (Z : HalfProjectiveTQFT m R 0) (W₁ : BordismB M N) (W₂ : BordismB N P)
    (h : gluingRank W₁ W₂ ≠ 0) : Z.map ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P)) = 0 := by
  rw [Z.map_comp, zero_pow h, zero_smul]

/-- A half-projective theory with respect to `1` is functorial. -/
theorem map_comp_one (Z : HalfProjectiveTQFT m R 1) (f : M ⟶ N) (g : N ⟶ P) :
    Z.map (f ≫ g) = Z.map f ≫ Z.map g := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep f
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep g
  rw [Z.map_comp, one_pow, one_smul]

/-- A topological quantum field theory with values in the modules over `R` is a half-projective
theory with respect to `1`. -/
def ofTQFT (Z : TQFT m (ModuleCat.{0} R)) : HalfProjectiveTQFT m R 1 where
  obj := Z.obj
  map := Z.map
  map_id := Z.map_id
  map_comp W₁ W₂ := by rw [one_pow, one_smul, Z.map_comp]
  unitIso := Functor.Monoidal.εIso Z.toFunctor
  tensorIso := Functor.Monoidal.μIso Z.toFunctor
  tensorIso_natural := Functor.LaxMonoidal.μ_natural Z.toFunctor
  associativity := Functor.LaxMonoidal.associativity Z.toFunctor
  left_unitality := Functor.LaxMonoidal.left_unitality Z.toFunctor
  right_unitality := Functor.LaxMonoidal.right_unitality Z.toFunctor
  braided := Functor.LaxBraided.braided (F := Z.toFunctor)

/-- A half-projective theory with respect to `1` is a topological quantum field theory with
values in the modules over `R`, with the same modules, maps, and unit and tensor comparisons. -/
def toTQFT (Z : HalfProjectiveTQFT m R 1) : TQFT m (ModuleCat.{0} R) :=
  .ofBraided
    { obj := Z.obj
      map := Z.map
      map_id := Z.map_id
      map_comp := Z.map_comp_one }
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := Z.unitIso
          μIso := Z.tensorIso
          μIso_hom_natural_left := fun f X' => by
            have h := Z.tensorIso_natural f (𝟙 X')
            rwa [Z.map_id, tensorHom_id, tensorHom_id] at h
          μIso_hom_natural_right := fun X' f => by
            have h := Z.tensorIso_natural (𝟙 X') f
            rwa [Z.map_id, id_tensorHom, id_tensorHom] at h
          associativity := Z.associativity
          left_unitality := Z.left_unitality
          right_unitality := Z.right_unitality }
      braided := Z.braided }

/-- The half-projective theory with respect to `x` whose modules are all the ground ring and
whose map on a class `f` of bordisms is the multiplication by the scalar `w f`.  The weight `w`
is `1` on the classes of the cylinders, multiplicative up to the factor `x ^ μ(W₁, W₂)` under
gluings, multiplicative under disjoint unions, and `1` on the associativity, unit and exchange
isomorphisms of the disjoint union. -/
def ofWeight (x : R) (w : ∀ {M N : ClosedOrientedManifold m}, (M ⟶ N) → R)
    (hid : ∀ M : ClosedOrientedManifold m, w (𝟙 M) = 1)
    (hcomp : ∀ {M N P : ClosedOrientedManifold m} (W₁ : BordismB M N) (W₂ : BordismB N P),
      w ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P)) =
        x ^ gluingRank W₁ W₂ * (w (Hom.mk W₁ : M ⟶ N) * w (Hom.mk W₂ : N ⟶ P)))
    (htensor : ∀ {M N M' N' : ClosedOrientedManifold m} (f : M ⟶ N) (g : M' ⟶ N'),
      w (f ⊗ₘ g) = w f * w g)
    (hassoc : ∀ M N P : ClosedOrientedManifold m, w (α_ M N P).hom = 1)
    (hleft : ∀ M : ClosedOrientedManifold m, w (λ_ M).hom = 1)
    (hright : ∀ M : ClosedOrientedManifold m, w (ρ_ M).hom = 1)
    (hbraid : ∀ M N : ClosedOrientedManifold m, w (β_ M N).hom = 1) :
    HalfProjectiveTQFT m R x where
  obj _ := 𝟙_ (ModuleCat.{0} R)
  map f := w f • 𝟙 (𝟙_ (ModuleCat.{0} R))
  map_id M := by rw [hid, one_smul]
  map_comp W₁ W₂ := by
    rw [hcomp, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, smul_smul,
      mul_assoc]
  unitIso := Iso.refl _
  tensorIso _ _ := λ_ (𝟙_ (ModuleCat.{0} R))
  tensorIso_natural f g := by
    rw [htensor, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp,
      Linear.smul_comp, smul_smul, id_whiskerRight, whiskerLeft_id, Category.id_comp,
      Category.id_comp, Linear.comp_smul, Category.comp_id]
  associativity M N P := by
    rw [hassoc, one_smul, Category.comp_id]
    monoidal
  left_unitality M := by
    rw [hleft, one_smul, Category.comp_id, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  right_unitality M := by
    rw [hright, one_smul, Category.comp_id, Iso.refl_hom, whiskerLeft_id, Category.id_comp,
      unitors_equal]
  braided M N := by
    rw [hbraid, one_smul, Category.comp_id, braiding_leftUnitor, unitors_equal]

end HalfProjectiveTQFT

variable {m : ℕ} {R : Type} [CommRing R] {M N P M' N' : ClosedOrientedManifold m}

/-- The weight `x ^ (b₀(W) - b₀(M))` of a bordism `W : M → N`, for a unit `x`: here `b₀` is the
number of components. -/
def componentWeight (x : Rˣ) (W : BordismB M N) : R :=
  ((x ^ ((Fintype.card (ConnectedComponents W.carrier) : ℤ) -
    Fintype.card (ConnectedComponents M.carrier)) : Rˣ) : R)

/-- The weight `x ^ (b₀(W) - b₀(M))` of the bordisms `W` of a class. -/
def componentScalar (x : Rˣ) (f : M ⟶ N) : R :=
  Quotient.lift (componentWeight x)
    (fun _ _ h => by simp only [componentWeight, h.card_connectedComponents_eq]) f

/-- The scalar of the class of a bordism is its weight. -/
theorem componentScalar_mk (x : Rˣ) (W : BordismB M N) :
    componentScalar x (Hom.mk W : M ⟶ N) = componentWeight x W :=
  rfl

open scoped Manifold ContDiff in
/-- The weight of a mapping cylinder is `1`. -/
theorem componentWeight_ofDiffeo (x : Rˣ) (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) : componentWeight x (ofDiffeo f hf) = 1 := by
  rw [componentWeight, card_connectedComponents_ofDiffeo, sub_self, zpow_zero, Units.val_one]

/-- The weight of a gluing `X` of `W₁` and `W₂` is `x ^ μ(W₁, W₂)` times the product of the
weights. -/
theorem IsGluing.componentWeight_eq (x : Rˣ) {W₁ : BordismB M N} {W₂ : BordismB N P}
    {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : IsGluing W₁ W₂ X j₁ j₂) :
    componentWeight x X =
      (x : R) ^ gluingRank W₁ W₂ * (componentWeight x W₁ * componentWeight x W₂) := by
  have hc := h.gluingRank_add_card
  simp only [componentWeight, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_add]
  congr 2
  omega

/-- The weight of the cylinder over a connected closed manifold `M` with both ends outgoing, a
connected bordism from the empty manifold, is `x`. -/
theorem componentWeight_bendIn_cylinder (x : Rˣ) (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] : componentWeight x (cylinder M).bendIn = x := by
  rw [componentWeight, card_connectedComponents_bendIn, card_connectedComponents_cylinder,
    M.card_connectedComponents_eq_one, ClosedOrientedManifold.card_connectedComponents_empty]
  simp

/-- The weight of the reverse of the cylinder over a connected closed manifold `M` with both
ends outgoing, a connected bordism from `M ⊔ M̄`, is `x⁻¹`. -/
theorem componentWeight_bendIn_cylinder_reverse (x : Rˣ) (M : ClosedOrientedManifold m)
    [ConnectedSpace M.carrier] :
    componentWeight x (cylinder M).bendIn.reverse = ((x⁻¹ : Rˣ) : R) := by
  have : ConnectedSpace M.reverse.carrier := ‹ConnectedSpace M.carrier›
  rw [componentWeight, card_connectedComponents_reverse, card_connectedComponents_bendIn,
    card_connectedComponents_cylinder, ClosedOrientedManifold.card_connectedComponents_sum,
    M.card_connectedComponents_eq_one, M.reverse.card_connectedComponents_eq_one]
  norm_num

/-- The weight of a disjoint union is the product of the weights. -/
theorem componentWeight_sum (x : Rˣ) (W : BordismB M N) (W' : BordismB M' N') :
    componentWeight x (W.sum W') = componentWeight x W * componentWeight x W' := by
  simp only [componentWeight, ← Units.val_mul, ← zpow_add, card_connectedComponents_carrier_sum,
    ClosedOrientedManifold.card_connectedComponents_sum]
  congr 2
  push_cast
  ring

open scoped Manifold ContDiff in
/-- The scalar of the class of a mapping cylinder is `1`. -/
theorem componentScalar_ofDiffeo (x : Rˣ) (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    componentScalar x (Hom.ofDiffeo f hf : M ⟶ N) = 1 :=
  componentWeight_ofDiffeo x f hf

/-- The scalar of the composite of the classes of `W₁` and `W₂` is `x ^ μ(W₁, W₂)` times the
product of the weights. -/
theorem componentScalar_mk_comp_mk (x : Rˣ) (W₁ : BordismB M N) (W₂ : BordismB N P) :
    componentScalar x ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P)) =
      (x : R) ^ gluingRank W₁ W₂ * (componentWeight x W₁ * componentWeight x W₂) := by
  have hX : ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P) : M ⟶ P) =
      (Hom.mk (glue W₁ W₂) : M ⟶ P) := Hom.mk_comp_mk W₁ W₂
  rw [hX]
  exact (isGluing_glue W₁ W₂).componentWeight_eq x

namespace HalfProjectiveTQFT

/-- The **component theory** with respect to a unit `x` of `R`: the half-projective theory with
respect to `x` whose modules are all the ground ring and whose map on the class of a bordism
`W : M → N` is the multiplication by `x ^ (b₀(W) - b₀(M))`, with `b₀` the number of
components. -/
def componentTheory (m : ℕ) (x : Rˣ) : HalfProjectiveTQFT m R (x : R) :=
  ofWeight (x : R) (fun f => componentScalar x f)
    (fun M => componentWeight_ofDiffeo x _ (preserves_refl M))
    (fun W₁ W₂ => componentScalar_mk_comp_mk x W₁ W₂)
    (fun f g => by
      obtain ⟨W, rfl⟩ := Hom.exists_rep f
      obtain ⟨W', rfl⟩ := Hom.exists_rep g
      exact componentWeight_sum x W W')
    (fun X Y Z => componentScalar_ofDiffeo x (ClosedOrientedManifold.sumAssoc X Y Z)
      (ClosedOrientedManifold.preserves_sumAssoc X Y Z))
    (fun X => componentScalar_ofDiffeo x (ClosedOrientedManifold.emptySum X)
      (ClosedOrientedManifold.preserves_emptySum X))
    (fun X => componentScalar_ofDiffeo x (ClosedOrientedManifold.sumEmpty X)
      (ClosedOrientedManifold.preserves_sumEmpty X))
    (fun X Y => componentScalar_ofDiffeo x (ClosedOrientedManifold.sumComm X Y)
      (ClosedOrientedManifold.preserves_sumComm X Y))

/-- The map of the component theory on the class of a bordism `W : M → N` is the multiplication
by `x ^ (b₀(W) - b₀(M))`. -/
theorem componentTheory_map_mk (x : Rˣ) (W : BordismB M N) :
    (componentTheory m x).map (Hom.mk W : M ⟶ N) =
      componentWeight x W • 𝟙 (𝟙_ (ModuleCat.{0} R)) :=
  rfl

/-- The map of the component theory on a class `f` is the multiplication by the scalar of
`f`. -/
theorem componentTheory_map_apply (x : Rˣ) (f : M ⟶ N) (r : R) :
    ((componentTheory m x).map f).hom r = componentScalar x f * r :=
  rfl

end HalfProjectiveTQFT

end BordismB
