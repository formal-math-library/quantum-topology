import Canon.AlgebraicTopology.StableHomotopy.Additive
import Canon.Lemmas.StableHomotopy.AdditiveSphere
import Canon.Lemmas.StableHomotopy.HomotopyGroupAdditive
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp
import Canon.Lemmas.StableHomotopy.LoopShift
import Canon.Lemmas.StableHomotopy.SphereShiftClasses

/-!
# Tests for the abelian groups of homotopy classes of maps of spectra

Composition is additive in both variables and distributes over finite sums, and this determines
the groups: they are the groups of morphisms of every structure of preadditive category on
`ho S`.  The zero is the class of the constant map.  On maps into a loop spectrum the sum is the
class of the concatenation of loops and the opposite is the class of the reversal of loops; the
loop spectrum shifts the homotopy groups, and the comparison map of a spectrum with the loops of
its suspension is a weak equivalence.  The functors `π_n` take sums to products, and the
bijection `[S, X] ≃ π_0 X` is an isomorphism of groups.  The group of morphisms into the point
spectrum is trivial; on the sphere spectrum the identity is not zero and its sum with itself is
not the identity.  For every `k ≥ 0` the group of homotopy classes of maps from the `k`-fold
suspension of the sphere spectrum into `X` is isomorphic to `π_k X`, and that of maps from its
`k`-fold loop spectrum to `π_{-k} X`.
-/

namespace SequentialSpectrum

universe u

open CategoryTheory Limits

variable {A A' B B' : HomotopyCategory.{u}}

/-- Composition on the source side distributes over the sum. -/
theorem homotopyClasses_comp_add (v : A' ⟶ A) (f g : A ⟶ B) :
    v ≫ (f + g) = v ≫ f + v ≫ g :=
  comp_hoAdd (ofHo B) v f g

/-- Composition on the target side distributes over the sum. -/
theorem homotopyClasses_add_comp (φ : B ⟶ B') (f g : A ⟶ B) :
    (f + g) ≫ φ = f ≫ φ + g ≫ φ :=
  hoAdd_comp φ f g

/-- The zero morphism followed by a morphism is zero. -/
theorem homotopyClasses_zero_comp (φ : B ⟶ B') : (0 : A ⟶ B) ≫ φ = 0 := by
  have h := homotopyClasses_add_comp φ (0 : A ⟶ B) 0
  rw [add_zero] at h
  exact add_eq_left.1 h.symm

/-- A morphism followed by the zero morphism is zero. -/
theorem homotopyClasses_comp_zero (v : A' ⟶ A) : v ≫ (0 : A ⟶ B) = 0 := by
  have h := homotopyClasses_comp_add v (0 : A ⟶ B) 0
  rw [add_zero] at h
  exact add_eq_left.1 h.symm

/-- Composition on the source side distributes over finite sums of morphisms. -/
theorem homotopyClasses_comp_sum {ι : Type*} (s : Finset ι) (v : A' ⟶ A) (f : ι → (A ⟶ B)) :
    v ≫ ∑ i ∈ s, f i = ∑ i ∈ s, v ≫ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using homotopyClasses_comp_zero v
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, homotopyClasses_comp_add, ih]

/-- Every morphism into the image of the point spectrum is zero. -/
theorem homotopyClasses_eq_zero_of_point (f : A ⟶ toHomotopyCategory.obj point.{u}) : f = 0 :=
  pointIsTerminalHo.hom_ext _ _

/-- The zero morphism between the images of two spectra is the class of the constant map, which
factors through the point spectrum. -/
theorem homotopyClasses_zero_eq_map (X Y : SequentialSpectrum.{u}) :
    (0 : toHomotopyCategory.obj X ⟶ toHomotopyCategory.obj Y) =
      toHomotopyCategory.map (toPoint X ≫ fromPoint Y) := by
  rw [Functor.map_comp, homotopyClasses_eq_zero_of_point (toHomotopyCategory.map (toPoint X)),
    homotopyClasses_zero_comp]

/-- The sum of the classes of two maps into a loop spectrum `ΩZ` is the class of the map that
concatenates the two loops. -/
theorem homotopyClasses_map_add_map {X Z : SequentialSpectrum.{u}} (a b : X ⟶ Z.loop) :
    toHomotopyCategory.map a + toHomotopyCategory.map b =
      toHomotopyCategory.map (prodLift a b ≫ loopMul Z) := by
  have h := loopAdd_comp_map Z (𝟙 (toHomotopyCategory.obj X)) a b
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at h
  exact (hoAdd_eq_loopAdd Z _ _).trans h

/-- The opposite of the class of a map into a loop spectrum `ΩZ` is the class of the map that
reverses the loops. -/
theorem homotopyClasses_neg_map {X Z : SequentialSpectrum.{u}} (a : X ⟶ Z.loop) :
    -toHomotopyCategory.map a = toHomotopyCategory.map (a ≫ loopInv Z) := by
  rw [neg_eq_iff_add_eq_zero, homotopyClasses_map_add_map]
  have h : prodLift a (a ≫ loopInv Z) ≫ loopMul Z =
      a ≫ prodLift (𝟙 Z.loop) (loopInv Z) ≫ loopMul Z := rfl
  rw [h, Functor.map_comp, ← (loopMulInvHomotopy Z).eq_in_ho, ← Functor.map_comp,
    ← Category.assoc]
  exact (homotopyClasses_zero_eq_map X Z.loop).symm

/-- The groups of morphisms of every structure of preadditive category on `ho S` are the abelian
groups of homotopy classes of maps: composition being additive in both variables determines
them. -/
theorem homGroup_eq_homotopyClassesAddCommGroup [P : Preadditive HomotopyCategory.{u}]
    (A B : HomotopyCategory.{u}) : P.homGroup A B = homotopyClassesAddCommGroup A B := by
  obtain rfl := preadditive_eq_hoPreadditive P
  rfl

/-- The loop spectrum `ΩZ` whose concatenation of loops gives the sum shifts the homotopy
groups: `π_n(ΩZ) ≅ π_{n+1}(Z)`. -/
theorem nonempty_mulEquiv_homotopyGroup_loop (Z : SequentialSpectrum.{u}) (n : ℤ) :
    Nonempty (Z.loop.homotopyGroup n ≃* Z.homotopyGroup (n + 1)) :=
  ⟨Z.loopHomotopyGroupEquiv n⟩

/-- The comparison map `η : Y → Ω(Y ∧ S¹)` along which the sum is transported is a weak
equivalence: it induces bijections of all homotopy groups. -/
theorem bijective_homotopyGroupMap_loopUnit (Y : SequentialSpectrum.{u}) (n : ℤ) :
    Function.Bijective (Y.loopUnit.homotopyGroupMap n) :=
  Y.weakEquivalences_loopUnit n

/-- The sum of the abelian group of homotopy classes is the sum by concatenation of loops. -/
theorem homotopyClasses_add_eq (f g : A ⟶ B) : f + g = homotopyClassesAddCommGroup.add f g :=
  rfl

/-- The functors `π_n` take the sum by concatenation of loops of two morphisms of `ho S` to the
product of the induced homomorphisms of homotopy groups. -/
theorem hoHomotopyGroupCommGrp_map_homotopyClassesAddCommGroup_add (n : ℤ) (f g : A ⟶ B)
    (x : (hoHomotopyGroupCommGrp n).obj A) :
    ((hoHomotopyGroupCommGrp n).map (homotopyClassesAddCommGroup.add f g)).hom x =
      ((hoHomotopyGroupCommGrp n).map f).hom x * ((hoHomotopyGroupCommGrp n).map g).hom x :=
  map_hoAdd_hom_apply (F := hoHomotopyGroupCommGrp n)
    (inferInstanceAs (Subsingleton (point.{u}.homotopyGroup n)))
    (fun _ _ _ _ h₁ h₂ => homotopyGroupMap_prod_injective n h₁ h₂) (ofHo B) f g x

/-- The bijection `[S, X] ≃ π_0 X` for the sphere spectrum `S` takes the sum by concatenation of
loops of two homotopy classes of maps to the product of their images in `π_0 X`. -/
theorem sphereHomotopyClassesEquiv_homotopyClassesAddCommGroup_add (X : SequentialSpectrum.{u})
    (φ ψ : HomotopyClasses sphereSpectrum.{u} X) :
    sphereHomotopyClassesEquiv X (homotopyClassesAddCommGroup.add φ ψ) =
      sphereHomotopyClassesEquiv X φ * sphereHomotopyClassesEquiv X ψ := by
  have h (χ : HomotopyClasses sphereSpectrum.{u} X) : sphereHomotopyClassesEquiv X χ =
      ((hoHomotopyGroupCommGrp 0).map χ).hom sphereUnit :=
    (sphereHomotopyClassesEquiv_apply χ).trans (hoHomotopyGroup_map_apply 0 χ sphereUnit)
  rw [h, h, h]
  exact hoHomotopyGroupCommGrp_map_homotopyClassesAddCommGroup_add 0 φ ψ sphereUnit

/-- The functors `π_n` take the sum of two morphisms of `ho S` to the product of the induced
homomorphisms of homotopy groups. -/
theorem hoHomotopyGroupCommGrp_map_homotopyClasses_add (n : ℤ) (f g : A ⟶ B)
    (x : (hoHomotopyGroupCommGrp n).obj A) :
    ((hoHomotopyGroupCommGrp n).map (f + g)).hom x =
      ((hoHomotopyGroupCommGrp n).map f).hom x * ((hoHomotopyGroupCommGrp n).map g).hom x :=
  hoHomotopyGroupCommGrp_map_homotopyClassesAddCommGroup_add n f g x

/-- The bijection `[S, X] ≃ π_0 X` for the sphere spectrum `S` is an isomorphism of groups: it
takes the sum of two homotopy classes of maps to the product of their images in `π_0 X`. -/
theorem sphereHomotopyClassesEquiv_homotopyClasses_add (X : SequentialSpectrum.{u})
    (φ ψ : HomotopyClasses sphereSpectrum.{u} X) :
    sphereHomotopyClassesEquiv X (φ + ψ) =
      sphereHomotopyClassesEquiv X φ * sphereHomotopyClassesEquiv X ψ :=
  sphereHomotopyClassesEquiv_homotopyClassesAddCommGroup_add X φ ψ

/-- On the sphere spectrum the identity is not the zero morphism: the group of morphisms is not
trivial. -/
theorem id_sphereSpectrum_ne_zero : 𝟙 (toHomotopyCategory.obj sphereSpectrum.{u}) ≠ 0 :=
  id_sphereSpectrum_ne_hoZero

/-- On the sphere spectrum the sum of the identity with itself is not the identity: the sum is
not a projection. -/
theorem id_add_id_sphereSpectrum_ne :
    𝟙 (toHomotopyCategory.obj sphereSpectrum.{u}) + 𝟙 _ ≠ 𝟙 _ :=
  hoAdd_id_sphereSpectrum_ne

/-- `[S^k, X] ≅ π_k X` for `k ≥ 0`: the group of homotopy classes of maps from the `k`-fold
suspension of the sphere spectrum into a spectrum `X` is isomorphic to the homotopy group
`π_k X`. For `k = 0` this is the isomorphism `[S, X] ≃ π_0 X`; a map out of a
suspension is a map into the loop spectrum, and `π_k (ΩX) ≅ π_{k+1} X`. -/
theorem nonempty_addEquiv_homotopyClasses_iterate_suspension_sphereSpectrum (k : ℕ)
    (X : SequentialSpectrum.{u}) :
    Nonempty (HomotopyClasses (suspension^[k] sphereSpectrum.{u}) X ≃+
      Additive (X.homotopyGroup k)) := by
  obtain ⟨e, he⟩ := exists_equiv_homotopyClasses_iterate_suspension_sphereSpectrum k X
  exact ⟨{ e.trans Additive.ofMul with
    map_add' := fun f g => congrArg Additive.ofMul (he f g) }⟩

/-- `[S^{-k}, X] ≅ π_{-k} X` for `k ≥ 0`: the group of homotopy classes of maps from the
`k`-fold loop spectrum of the sphere spectrum into a spectrum `X` is isomorphic to the homotopy
group `π_{-k} X`. Sketch (not proved here): a map out of a loop spectrum is a map into the suspension, and
`π_n X ≅ π_{n+1} (X ∧ S¹)`. -/
theorem nonempty_addEquiv_homotopyClasses_iterate_loop_sphereSpectrum (k : ℕ)
    (X : SequentialSpectrum.{u}) :
    Nonempty (HomotopyClasses (loop^[k] sphereSpectrum.{u}) X ≃+
      Additive (X.homotopyGroup (-(k : ℤ)))) := by
  obtain ⟨e, he⟩ := exists_equiv_homotopyClasses_iterate_loop_sphereSpectrum k X
  exact ⟨{ e.trans Additive.ofMul with
    map_add' := fun f g => congrArg Additive.ofMul (he f g) }⟩

end SequentialSpectrum
