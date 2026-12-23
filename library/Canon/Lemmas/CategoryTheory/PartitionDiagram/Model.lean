import Canon.Lemmas.CategoryTheory.PartitionDiagram.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The generating object of the partition category

The object `[1]` of the partition category with parameter `t` is its own dual, its `n`-th tensor
power is `[n]`, and the diagrams are a basis of the morphisms between its tensor powers on which
composition, the tensor product with a strand, the symmetry, the cup and the cap are the
operations on diagrams of the same names: the partition category has all the structure that
`CategoryTheory.DeligneCategory` asks of the tensor powers of its generating object.

## Main definitions and results

* `CategoryTheory.DeligneCategory.Pre.V`: the generating object `[1]`.
* `CategoryTheory.DeligneCategory.Pre.exactPairing`: the generating object is its own dual.
* `CategoryTheory.DeligneCategory.Pre.tensorPow_V`, `exists_iso_tensorPow`: the tensor powers of
  the generating object are all the objects.
* `CategoryTheory.DeligneCategory.Pre.basis`: the basis of diagrams, with `basis_comp`,
  `whiskerLeft_basis`, `whiskerRight_basis`, `braiding_basis`, `coevaluation_basis` and
  `evaluation_basis`.
-/

universe u

namespace CategoryTheory

open MonoidalCategory

/-- A transported diagram is the diagram, up to the identification of the numbers of
points. -/
theorem PartitionDiagram.cast_heq {n n' m m' : ℕ} (hn : n = n') (hm : m = m')
    (p : PartitionDiagram n m) : HEq (p.cast hn hm) p := by
  subst hn hm
  rfl

namespace DeligneCategory.Pre

variable (k : Type u) [CommRing k] (t : k)

open PartitionDiagram

/-- The generating object `[1]` of the partition category. -/
abbrev V : DeligneCategory.Pre k t :=
  ⟨1⟩

/-- The generating object of the partition category is its own dual: the cup and the cap are
the diagrams with a single block on two points. -/
noncomputable instance exactPairing : ExactPairing (V k t) (V k t) where
  coevaluation' := Finsupp.single (⊤ : PartitionDiagram 0 (1 + 1)) 1
  evaluation' := Finsupp.single (⊤ : PartitionDiagram (1 + 1) 0) 1
  coevaluation_evaluation' := by
    have h₁ : V k t ◁ (Finsupp.single (⊤ : PartitionDiagram 0 (1 + 1)) 1 :
          𝟙_ (DeligneCategory.Pre k t) ⟶ V k t ⊗ V k t) ≫ (α_ (V k t) (V k t) (V k t)).inv =
        Finsupp.single (((identity 1).tensor (⊤ : PartitionDiagram 0 (1 + 1))).cast rfl
          (Nat.add_assoc 1 1 1).symm) 1 :=
      (congrArg (· ≫ (α_ (V k t) (V k t) (V k t)).inv)
        (whiskerLeft_single (V k t) (Y := 𝟙_ _) (Z := V k t ⊗ V k t) _ 1)).trans
        (single_comp_eqToHom_right (X := V k t ⊗ 𝟙_ _) (Y := V k t ⊗ (V k t ⊗ V k t))
          (congrArg WeightedPartitionCategory.mk (Nat.add_assoc 1 1 1)).symm _ 1)
    have h₂ : (Finsupp.single (⊤ : PartitionDiagram (1 + 1) 0) 1 :
          V k t ⊗ V k t ⟶ 𝟙_ (DeligneCategory.Pre k t)) ▷ V k t =
        Finsupp.single ((⊤ : PartitionDiagram (1 + 1) 0).tensor (identity 1)) 1 :=
      single_whiskerRight (X := V k t ⊗ V k t) (Y := 𝟙_ _) _ 1 (V k t)
    rw [← Category.assoc, h₁, h₂]
    refine (single_comp_single (X := V k t ⊗ 𝟙_ _) (Y := (V k t ⊗ V k t) ⊗ V k t)
      (Z := 𝟙_ _ ⊗ V k t) _ _ 1 1).trans ?_
    rw [tensor_top_comp_top_tensor, tensor_top_loops_top_tensor, pow_zero, one_mul, one_mul]
    exact (single_comp_eqToHom_right (X := V k t ⊗ 𝟙_ _) (Y := V k t)
      (congrArg WeightedPartitionCategory.mk (Nat.zero_add 1)).symm (identity 1) 1).symm
  evaluation_coevaluation' := by
    have h₁ : (Finsupp.single (⊤ : PartitionDiagram 0 (1 + 1)) 1 :
          𝟙_ (DeligneCategory.Pre k t) ⟶ V k t ⊗ V k t) ▷ V k t ≫
          (α_ (V k t) (V k t) (V k t)).hom =
        Finsupp.single (((⊤ : PartitionDiagram 0 (1 + 1)).tensor (identity 1)).cast rfl
          (Nat.add_assoc 1 1 1)) 1 :=
      (congrArg (· ≫ (α_ (V k t) (V k t) (V k t)).hom)
        (single_whiskerRight (X := 𝟙_ _) (Y := V k t ⊗ V k t) _ 1 (V k t))).trans
        (single_comp_eqToHom_right (X := 𝟙_ _ ⊗ V k t) (Y := (V k t ⊗ V k t) ⊗ V k t)
          (congrArg WeightedPartitionCategory.mk (Nat.add_assoc 1 1 1)) _ 1)
    have h₂ : V k t ◁ (Finsupp.single (⊤ : PartitionDiagram (1 + 1) 0) 1 :
          V k t ⊗ V k t ⟶ 𝟙_ (DeligneCategory.Pre k t)) =
        Finsupp.single ((identity 1).tensor (⊤ : PartitionDiagram (1 + 1) 0)) 1 :=
      whiskerLeft_single (V k t) (Y := V k t ⊗ V k t) (Z := 𝟙_ _) _ 1
    rw [← Category.assoc, h₁, h₂]
    refine (single_comp_single (X := 𝟙_ _ ⊗ V k t) (Y := V k t ⊗ (V k t ⊗ V k t))
      (Z := V k t ⊗ 𝟙_ _) _ _ 1 1).trans ?_
    rw [top_tensor_comp_tensor_top, top_tensor_loops_tensor_top, pow_zero, one_mul, one_mul]
    exact (eqToHom_comp_single (X := V k t) (Y := V k t ⊗ 𝟙_ _)
      (congrArg WeightedPartitionCategory.mk (Nat.zero_add 1)) (identity 1) 1).symm

variable {k t}

/-- Two diagrams that agree up to identifications of their sources and of their targets give
the same morphism between the identified objects. -/
theorem eqToHom_comp_single_comp_eqToHom_congr {X Y X₁ Y₁ X₂ Y₂ : DeligneCategory.Pre k t}
    (h₁ : X = X₁) (h₁' : Y₁ = Y) (h₂ : X = X₂) (h₂' : Y₂ = Y) (p₁ : PartitionDiagram X₁.n Y₁.n)
    (p₂ : PartitionDiagram X₂.n Y₂.n) (h : HEq p₁ p₂) (a : k) :
    eqToHom h₁ ≫ (Finsupp.single p₁ a : X₁ ⟶ Y₁) ≫ eqToHom h₁' =
      eqToHom h₂ ≫ (Finsupp.single p₂ a : X₂ ⟶ Y₂) ≫ eqToHom h₂' := by
  subst h₁ h₁' h₂
  subst h₂'
  obtain rfl := eq_of_heq h
  rfl

/-- Conjugates by identifications of objects compose. -/
theorem eqToHom_conj_comp_eqToHom_conj {X Y Z X' Y' Z' : DeligneCategory.Pre k t} (hX : X' = X)
    (hY : Y' = Y) (hZ : Z' = Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (eqToHom hX ≫ f ≫ eqToHom hY.symm) ≫ eqToHom hY ≫ g ≫ eqToHom hZ.symm =
      eqToHom hX ≫ (f ≫ g) ≫ eqToHom hZ.symm := by
  subst hX hY hZ
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

variable (k t)

/-- The `n`-th tensor power of the generating object has `n` points. -/
theorem tensorPow_V_n (n : ℕ) : (tensorPow (V k t) n).n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (1 + ·) ih).trans (Nat.add_comm 1 n)

/-- The `n`-th tensor power of the generating object is `[n]`. -/
theorem tensorPow_V (n : ℕ) : tensorPow (V k t) n = ⟨n⟩ :=
  congrArg WeightedPartitionCategory.mk (tensorPow_V_n k t n)

/-- Every object of the partition category is a tensor power of the generating object. -/
theorem exists_iso_tensorPow (X : DeligneCategory.Pre k t) :
    Nonempty (X ≅ tensorPow (V k t) X.n) :=
  ⟨eqToIso (tensorPow_V k t X.n).symm⟩

/-- The diagrams `[n] → [m]` as a basis of the morphisms between the tensor powers of the
generating object. -/
noncomputable def basis (n m : ℕ) :
    Module.Basis (PartitionDiagram n m) k (tensorPow (V k t) n ⟶ tensorPow (V k t) m) :=
  (Finsupp.basisSingleOne (R := k) (ι := PartitionDiagram n m)).map
    (Linear.homCongr k (C := DeligneCategory.Pre k t) (X := ⟨n⟩) (W := ⟨m⟩)
      (eqToIso (tensorPow_V k t n).symm) (eqToIso (tensorPow_V k t m).symm))

/-- The basis vector of a diagram is the diagram, between the identified objects. -/
theorem basis_apply {n m : ℕ} (p : PartitionDiagram n m) :
    basis k t n m p = eqToHom (tensorPow_V k t n) ≫
      (Finsupp.single p 1 : (⟨n⟩ : DeligneCategory.Pre k t) ⟶ ⟨m⟩) ≫
        eqToHom (tensorPow_V k t m).symm := by
  rw [basis, Module.Basis.map_apply, Finsupp.coe_basisSingleOne, Linear.homCongr_apply,
    Category.assoc]
  rfl

/-- Composition of the basis vectors is composition of diagrams, each closed component of the
stack counting as the scalar `t`. -/
theorem basis_comp {n m l : ℕ} (p : PartitionDiagram n m) (q : PartitionDiagram m l) :
    basis k t n m p ≫ basis k t m l q = t ^ p.loops q • basis k t n l (p.comp q) := by
  have h : Finsupp.single (p.comp q) (t ^ p.loops q) =
      t ^ p.loops q • Finsupp.single (p.comp q) (1 : k) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [basis_apply, basis_apply, basis_apply,
    eqToHom_conj_comp_eqToHom_conj (tensorPow_V k t n) (tensorPow_V k t m) (tensorPow_V k t l),
    single_comp_single, mul_one, mul_one, h]
  exact (congrArg (eqToHom (tensorPow_V k t n) ≫ ·) (Linear.smul_comp _ _ _ _ _ _)).trans
    (Linear.comp_smul _ _ _ _ _ _)

/-- Tensoring a basis vector with the generating object on the left adds a strand on the
left of the diagram. -/
theorem whiskerLeft_basis {n m : ℕ} (p : PartitionDiagram n m) :
    (V k t ◁ basis k t n m p : tensorPow (V k t) (n + 1) ⟶ tensorPow (V k t) (m + 1)) =
      basis k t (n + 1) (m + 1) p.whiskerLeft := by
  rw [basis_apply, basis_apply, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom, whiskerLeft_eqToHom,
    whiskerLeft_single]
  exact eqToHom_comp_single_comp_eqToHom_congr _ _ _ _ _ _
    ((cast_heq _ _ _).symm.trans (heq_of_eq (identity_one_tensor p))) 1

/-- Moving the generating object from the right of its `n`-th tensor power to the left is an
identification of objects. -/
theorem tensorPowSuccIso_V (n : ℕ) :
    tensorPowSuccIso (V k t) n =
      eqToIso (congrArg WeightedPartitionCategory.mk (Nat.add_comm (tensorPow (V k t) n).n 1)) := by
  induction n with
  | zero =>
    refine Iso.ext ?_
    have h : (tensorPowSuccIso (V k t) 0).hom = (λ_ (V k t)).hom ≫ (ρ_ (V k t)).inv := rfl
    rw [h]
    exact eqToHom_trans (C := DeligneCategory.Pre k t)
      (congrArg WeightedPartitionCategory.mk (Nat.zero_add 1))
      (congrArg WeightedPartitionCategory.mk (Nat.add_zero 1)).symm
  | succ n ih =>
    refine Iso.ext ?_
    have h : (tensorPowSuccIso (V k t) (n + 1)).hom =
        (α_ (V k t) (tensorPow (V k t) n) (V k t)).hom ≫
          V k t ◁ (tensorPowSuccIso (V k t) n).hom := rfl
    rw [h, ih]
    exact (congrArg
      (eqToHom (congrArg WeightedPartitionCategory.mk
        (Nat.add_assoc 1 (tensorPow (V k t) n).n 1)) ≫ ·)
      (whiskerLeft_eqToHom (V k t) (congrArg WeightedPartitionCategory.mk
        (Nat.add_comm (tensorPow (V k t) n).n 1)))).trans (eqToHom_trans _ _)

variable {k t} in
/-- Whiskering a diagram between identified objects on the right, between identified
objects. -/
theorem eqToHom_comp_conj_whiskerRight_comp_eqToHom {X X' Y Y' W W' : DeligneCategory.Pre k t}
    (Z : DeligneCategory.Pre k t) (hX : X' = X) (hY : Y = Y') (hW : W = X' ⊗ Z)
    (hW' : Y' ⊗ Z = W') (p : PartitionDiagram X.n Y.n) (a : k) :
    eqToHom hW ≫ (eqToHom hX ≫ (Finsupp.single p a : X ⟶ Y) ≫ eqToHom hY) ▷ Z ≫ eqToHom hW' =
      eqToHom (hW.trans (congrArg (· ⊗ Z) hX)) ≫
        (Finsupp.single (p.tensor (identity Z.n)) a : X ⊗ Z ⟶ Y ⊗ Z) ≫
          eqToHom ((congrArg (· ⊗ Z) hY).trans hW') := by
  subst hX hY hW hW'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact single_whiskerRight p a Z

/-- Tensoring a basis vector with the generating object on the right adds a strand on the
right of the diagram. -/
theorem whiskerRight_basis {n m : ℕ} (p : PartitionDiagram n m) :
    (tensorPowSuccIso (V k t) n).inv ≫ basis k t n m p ▷ V k t ≫
        (tensorPowSuccIso (V k t) m).hom =
      basis k t (n + 1) (m + 1) p.whiskerRight := by
  rw [tensorPowSuccIso_V, tensorPowSuccIso_V, basis_apply, basis_apply]
  exact (eqToHom_comp_conj_whiskerRight_comp_eqToHom (V k t) (tensorPow_V k t n)
    (tensorPow_V k t m).symm
    (congrArg WeightedPartitionCategory.mk (Nat.add_comm (tensorPow (V k t) n).n 1)).symm
    (congrArg WeightedPartitionCategory.mk (Nat.add_comm (tensorPow (V k t) m).n 1)) p 1).trans
    (eqToHom_comp_single_comp_eqToHom_congr (k := k) (t := t)
      (X₁ := (⟨n⟩ : DeligneCategory.Pre k t) ⊗ V k t)
      (Y₁ := (⟨m⟩ : DeligneCategory.Pre k t) ⊗ V k t)
      _ _ _ _ (p.tensor (identity 1)) p.whiskerRight (heq_of_eq (tensor_identity_one p)) 1)

/-- The symmetry on two copies of the generating object is the crossing of two strands. -/
theorem braiding_basis :
    (V k t ◁ (ρ_ (V k t)).hom ≫ (β_ (V k t) (V k t)).hom ≫ V k t ◁ (ρ_ (V k t)).inv :
      tensorPow (V k t) 2 ⟶ tensorPow (V k t) 2) = basis k t 2 2 PartitionDiagram.swap := by
  have h₁ : V k t ◁ (ρ_ (V k t)).hom = eqToHom rfl :=
    whiskerLeft_eqToHom (V k t) (congrArg WeightedPartitionCategory.mk (Nat.add_zero 1))
  have h₂ : V k t ◁ (ρ_ (V k t)).inv = eqToHom rfl :=
    whiskerLeft_eqToHom (V k t) (congrArg WeightedPartitionCategory.mk (Nat.add_zero 1)).symm
  change (V k t ◁ (ρ_ (V k t)).hom ≫ (β_ (V k t) (V k t)).hom ≫ V k t ◁ (ρ_ (V k t)).inv :
    V k t ⊗ (V k t ⊗ 𝟙_ _) ⟶ V k t ⊗ (V k t ⊗ 𝟙_ _)) = _
  rw [h₁, h₂, basis_apply, braiding_hom]
  exact eqToHom_comp_single_comp_eqToHom_congr (k := k) (t := t) (X₁ := V k t ⊗ V k t)
    (Y₁ := V k t ⊗ V k t) rfl rfl _ _ (braid 1 1) swap (heq_of_eq braid_one_one) 1

/-- The coevaluation of the generating object is the cup: one block on two points. -/
theorem coevaluation_basis :
    (η_ (V k t) (V k t) ≫ V k t ◁ (ρ_ (V k t)).inv :
      tensorPow (V k t) 0 ⟶ tensorPow (V k t) 2) = basis k t 0 2 ⊤ := by
  have h₂ : V k t ◁ (ρ_ (V k t)).inv = eqToHom rfl :=
    whiskerLeft_eqToHom (V k t) (congrArg WeightedPartitionCategory.mk (Nat.add_zero 1)).symm
  change (η_ (V k t) (V k t) ≫ V k t ◁ (ρ_ (V k t)).inv :
    𝟙_ _ ⟶ V k t ⊗ (V k t ⊗ 𝟙_ _)) = _
  rw [h₂, basis_apply]
  exact (Category.id_comp _).symm.trans
    (eqToHom_comp_single_comp_eqToHom_congr (k := k) (t := t) (X₁ := 𝟙_ _)
      (Y₁ := V k t ⊗ V k t) rfl rfl _ _ (⊤ : PartitionDiagram 0 (1 + 1))
      (⊤ : PartitionDiagram 0 2) HEq.rfl 1)

/-- The evaluation of the generating object is the cap: one block on two points. -/
theorem evaluation_basis :
    (V k t ◁ (ρ_ (V k t)).hom ≫ ε_ (V k t) (V k t) :
      tensorPow (V k t) 2 ⟶ tensorPow (V k t) 0) = basis k t 2 0 ⊤ := by
  have h₁ : V k t ◁ (ρ_ (V k t)).hom = eqToHom rfl :=
    whiskerLeft_eqToHom (V k t) (congrArg WeightedPartitionCategory.mk (Nat.add_zero 1))
  change (V k t ◁ (ρ_ (V k t)).hom ≫ ε_ (V k t) (V k t) :
    V k t ⊗ (V k t ⊗ 𝟙_ _) ⟶ 𝟙_ _) = _
  rw [h₁, basis_apply]
  exact (congrArg (eqToHom rfl ≫ ·) (Category.comp_id _).symm).trans
    (eqToHom_comp_single_comp_eqToHom_congr (k := k) (t := t) (X₁ := V k t ⊗ V k t)
      (Y₁ := 𝟙_ _) rfl rfl _ _ (⊤ : PartitionDiagram (1 + 1) 0)
      (⊤ : PartitionDiagram 2 0) HEq.rfl 1)

end DeligneCategory.Pre

end CategoryTheory
