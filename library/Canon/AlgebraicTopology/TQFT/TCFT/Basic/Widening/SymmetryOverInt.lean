import Canon.AlgebraicTopology.TQFT.TCFT.Basic


namespace SymmetryIsosOverInt

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

def deg0 (n : ℤ) : Submodule ℤ ℤ where
  carrier := {x | n = 0 ∨ x = 0}
  add_mem' := by
    rintro a b (h | rfl) hb
    · exact Or.inl h
    · simpa using hb
  zero_mem' := Or.inr rfl
  smul_mem' := by
    rintro r x (h | rfl)
    · exact Or.inl h
    · exact Or.inr (smul_zero r)

@[instance_reducible]
def deg0Decomposition : DirectSum.Decomposition deg0 :=
  DirectSum.Decomposition.ofLinearMap _
    (DirectSum.lof ℤ ℤ (fun n => deg0 n) 0 ∘ₗ
      LinearMap.id.codRestrict (deg0 0) (fun _ => Or.inl rfl))
    (by ext; simp; rfl)
    (by
      refine DirectSum.linearMap_ext ℤ fun i => ?_
      apply LinearMap.ext
      rintro ⟨x, hx | hx⟩
      · subst hx; simp; rfl
      · subst hx
        have h0 : (⟨0, Or.inr rfl⟩ : deg0 i) = 0 := rfl
        rw [h0, map_zero, map_zero])

theorem deg0_mul {p q : ℤ} {f g : ℤ} (hf : p = 0 ∨ f = 0) (hg : q = 0 ∨ g = 0) :
    p + q = 0 ∨ f * g = 0 := by
  rcases hf with rfl | rfl
  · rcases hg with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (mul_zero f)
  · exact Or.inr (zero_mul g)

theorem deg0_interchange {p q : ℤ} {f g f' g' : ℤ} (hf : p = 0 ∨ f = 0) :
    f * g * (f' * g') = (p * q).negOnePow • (f * f' * (g * g')) := by
  rcases hf with rfl | rfl
  · simp only [zero_mul, Int.negOnePow_zero, one_smul]; ring
  · simp

theorem deg0_braid {p q : ℤ} {f g : ℤ} (hf : p = 0 ∨ f = 0) :
    f * g * 1 = (p * q).negOnePow • (1 * (g * f)) := by
  rcases hf with rfl | rfl
  · simp only [zero_mul, Int.negOnePow_zero, one_smul]; ring
  · simp

theorem deg0_leibniz (p : ℤ) (f g : ℤ) : (0 : ℤ) = 0 * g + p.negOnePow • (f * 0) := by simp

theorem z_add_mul (a b c : ℤ) : (a + b) * c = a * c + b * c := add_mul a b c

theorem z_mul_add (a b c : ℤ) : a * (b + c) = a * b + a * c := mul_add a b c

theorem z_smul_mul (r a b : ℤ) : (r • a) * b = r • (a * b) := smul_mul_assoc r a b

theorem z_mul_smul (r a b : ℤ) : a * (r • b) = r • (a * b) := mul_smul_comm r a b

theorem z_assoc (f g h : ℤ) : f * g * h * 1 = 1 * (f * (g * h)) := by ring

def ZPt : Type := PUnit.{1}

def ZPt.pt : ZPt := PUnit.unit

instance : Category.{0} ZPt where
  Hom _ _ := ℤ
  id _ := (1 : ℤ)
  comp f g := (f * g : ℤ)
  id_comp f := one_mul (f : ℤ)
  comp_id f := mul_one (f : ℤ)
  assoc f g h := mul_assoc (f : ℤ) g h

instance : Preadditive ZPt where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℤ)
  add_comp _ _ _ f f' g := z_add_mul f f' g
  comp_add _ _ _ f g g' := z_mul_add f g g'

instance : Linear ℤ ZPt where
  homModule _ _ := inferInstanceAs (Module ℤ ℤ)
  smul_comp _ _ _ r f g := z_smul_mul r f g
  comp_smul _ _ _ f r g := z_mul_smul r f g

instance : ChainDGCategory ℤ ZPt where
  homDeg _ _ := deg0
  decomposition _ _ := deg0Decomposition
  d _ _ := 0
  d_mem _ := Or.inr rfl
  d_d _ := rfl
  id_mem _ := Or.inl rfl
  comp_mem hf hg := deg0_mul hf hg
  d_comp f g hg := by simp

def zTensor : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun a b => a * b) add_mul smul_mul_assoc mul_add mul_smul_comm

instance : DGSymmetricMonoidalCategory ℤ ZPt where
  tensorObj X _ := X
  tensorHom := zTensor
  tensorHom_mem := by
    intro _ _ _ _ _ _ _ _ hf hg
    exact deg0_mul hf hg
  d_tensorHom := by
    intro _ _ _ _ p f g _
    exact deg0_leibniz p f g
  tensorHom_id _ _ := mul_one (1 : ℤ)
  tensorHom_comp := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hf _
    exact deg0_interchange hf
  associator _ _ _ := Iso.refl _
  associator_mem _ _ _ := ⟨Or.inl rfl, rfl⟩
  associator_naturality := by
    intro _ _ _ _ _ _ f g h
    exact z_assoc f g h
  braiding _ _ := Iso.refl _
  braiding_mem _ _ := ⟨Or.inl rfl, rfl⟩
  braiding_naturality := by
    intro _ _ _ _ _ _ _ _ hf _
    exact deg0_braid hf
  pentagon _ _ _ _ := rfl
  hexagon _ _ _ := rfl
  symmetry _ _ := mul_one (1 : ℤ)

def val {X Y : ZPt} (f : X ⟶ Y) : ℤ := f

def negOneHom : ZPt.pt ⟶ ZPt.pt := (-1 : ℤ)

theorem isSymmetryIso_iff {X Y : ZPt} (f : X ⟶ Y) : IsSymmetryIso f ↔ val f = 1 := by
  constructor
  · intro h
    induction h with
    | id => rfl
    | braiding_hom => rfl
    | associator_hom => rfl
    | associator_inv => rfl
    | tensor _ _ ih₁ ih₂ =>
      show val _ * val _ = 1
      rw [ih₁, ih₂]
      rfl
    | comp _ _ ih₁ ih₂ =>
      show val _ * val _ = 1
      rw [ih₁, ih₂]
      rfl
  · intro h
    have e : f = 𝟙 X := h
    rw [e]
    exact IsSymmetryIso.id X

theorem symmetry_over_int :
    IsSymmetryIso (braiding ZPt.pt ZPt.pt).hom ∧
      symmetrySpan ℤ ZPt negOneHom ∧ ¬ symmetryIsos ℤ ZPt negOneHom := by
  refine ⟨IsSymmetryIso.braiding_hom _ _, ?_, fun h => ?_⟩
  · have e : negOneHom = (-1 : ℤ) • 𝟙 ZPt.pt := rfl
    show negOneHom ∈ Submodule.span ℤ _
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (IsSymmetryIso.id _))
  · have h' := (isSymmetryIso_iff negOneHom).1 h
    revert h'
    decide

theorem int_not_isField : ¬ IsField ℤ := by
  intro h
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (two_ne_zero : (2 : ℤ) ≠ 0)
  omega


namespace NonStrict

def ZCodisc (X : Type) (_t : X → X → X) : Type := X

variable {X : Type} {t : X → X → X}

instance : Category.{0} (ZCodisc X t) where
  Hom _ _ := ℤ
  id _ := (1 : ℤ)
  comp f g := (f * g : ℤ)
  id_comp f := one_mul (f : ℤ)
  comp_id f := mul_one (f : ℤ)
  assoc f g h := mul_assoc (f : ℤ) g h

instance : Preadditive (ZCodisc X t) where
  homGroup _ _ := inferInstanceAs (AddCommGroup ℤ)
  add_comp _ _ _ f f' g := z_add_mul f f' g
  comp_add _ _ _ f g g' := z_mul_add f g g'

instance : Linear ℤ (ZCodisc X t) where
  homModule _ _ := inferInstanceAs (Module ℤ ℤ)
  smul_comp _ _ _ r f g := z_smul_mul r f g
  comp_smul _ _ _ f r g := z_mul_smul r f g

instance : ChainDGCategory ℤ (ZCodisc X t) where
  homDeg _ _ := deg0
  decomposition _ _ := deg0Decomposition
  d _ _ := 0
  d_mem _ := Or.inr rfl
  d_d _ := rfl
  id_mem _ := Or.inl rfl
  comp_mem hf hg := deg0_mul hf hg
  d_comp f g hg := by simp

def isoOne (P Q : ZCodisc X t) : P ≅ Q where
  hom := (1 : ℤ)
  inv := (1 : ℤ)
  hom_inv_id := mul_one (1 : ℤ)
  inv_hom_id := mul_one (1 : ℤ)

instance : DGSymmetricMonoidalCategory ℤ (ZCodisc X t) where
  tensorObj P Q := t P Q
  tensorHom := zTensor
  tensorHom_mem := by
    intro _ _ _ _ _ _ _ _ hf hg
    exact deg0_mul hf hg
  d_tensorHom := by
    intro _ _ _ _ p f g _
    exact deg0_leibniz p f g
  tensorHom_id _ _ := mul_one (1 : ℤ)
  tensorHom_comp := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ hf _
    exact deg0_interchange hf
  associator _ _ _ := isoOne _ _
  associator_mem _ _ _ := ⟨Or.inl rfl, rfl⟩
  associator_naturality := by
    intro _ _ _ _ _ _ f g h
    exact z_assoc f g h
  braiding _ _ := isoOne _ _
  braiding_mem _ _ := ⟨Or.inl rfl, rfl⟩
  braiding_naturality := by
    intro _ _ _ _ _ _ _ _ hf _
    exact deg0_braid hf
  pentagon _ _ _ _ := rfl
  hexagon _ _ _ := rfl
  symmetry _ _ := mul_one (1 : ℤ)

def tN (a b : ℕ) : ℕ := a + 2 * b

def o (n : ℕ) : ZCodisc ℕ tN := n

theorem nonStrict_associator_symmetryIso :
    symmetryIsos ℤ (ZCodisc ℕ tN) (associator (o 0) (o 0) (o 1)).hom :=
  IsSymmetryIso.associator_hom _ _ _

end NonStrict

end SymmetryIsosOverInt
