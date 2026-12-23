import Canon.AlgebraicTopology.TQFT.TCFT.Basic


namespace InclusionsBoundaryNotOnto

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

theorem mul_neg_one_comm (a : ℤ) : a * -1 = -1 * a := by ring

theorem mul_mul_neg_one_comm (a b : ℤ) : a * b * -1 = -1 * (a * b) := by ring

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

def negOne (X Y : ZeroCycleCategory ZPt) : X ⟶ Y := ⟨(-1 : ℤ), Or.inl rfl, rfl⟩

instance isIso_negOne (X Y : ZeroCycleCategory ZPt) : IsIso (negOne X Y) :=
  ⟨⟨negOne Y X, WideSubcategory.hom_ext _ rfl, WideSubcategory.hom_ext _ rfl⟩⟩

def negFunctor : DGSymmetricMonoidalFunctor ℤ ZPt ZPt where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := (-1 : ℤ)
  μ_mem _ _ := ⟨Or.inl rfl, rfl⟩
  μ_natural f g := mul_mul_neg_one_comm f g
  associativity _ _ _ := rfl
  symmetry _ _ := rfl

theorem negFunctor_isHSplit : negFunctor.IsHSplit := fun X Y => by
  show IsIso ((Quotient.functor (zeroBoundaryRel ZPt)).map (negOne _ _))
  infer_instance

theorem id_isHSplit : (DGSymmetricMonoidalFunctor.id ℤ ZPt).IsHSplit := fun X Y => by
  show IsIso ((Quotient.functor _).map (𝟙 (⟨tensorObj X Y⟩ : ZeroCycleCategory ZPt)))
  rw [CategoryTheory.Functor.map_id]
  infer_instance

def emptyB : OpenClosedBoundary Bool := ⟨0, 0, Fin.elim0, Fin.elim0⟩

def circleB : OpenClosedBoundary Bool := ⟨1, 0, Fin.elim0, Fin.elim0⟩

theorem union_emptyB : emptyB.union emptyB = emptyB := by
  show (⟨0, 0, Fin.append (m := 0) (n := 0) Fin.elim0 Fin.elim0,
    Fin.append (m := 0) (n := 0) Fin.elim0 Fin.elim0⟩ : OpenClosedBoundary Bool) = ⟨0, 0, _, _⟩
  congr 1 <;> funext i <;> exact i.elim0

def inclusions : OpenClosedInclusions ℤ Bool ZPt ZPt ZPt where
  boundary _ := emptyB
  boundary_tensorObj _ _ := union_emptyB.symm
  i := .id ℤ _
  j := .id ℤ _
  i_μ _ _ := ⟨rfl, (eqToHom_refl _ _).symm⟩
  j_μ _ _ := ⟨rfl, (eqToHom_refl _ _).symm⟩
  i_injective _ _ h := h
  j_injective _ _ h := h
  range_i := Set.ext fun x => ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩
  range_j := Set.ext fun x => ⟨fun _ => rfl, fun _ => ⟨x, rfl⟩⟩
  i_map_bijective _ _ := ⟨fun _ _ h => h, fun f => ⟨f, rfl⟩⟩
  j_map_injective _ _ _ _ h := h

theorem inclusions_over_int :
    Nonempty (OpenClosedInclusions ℤ Bool ZPt ZPt ZPt) ∧ inclusions.boundary ZPt.pt = emptyB :=
  ⟨⟨inclusions⟩, rfl⟩

theorem boundary_not_surjective : ¬ Function.Surjective inclusions.boundary := by
  intro h
  obtain ⟨x, hx⟩ := h circleB
  have e : (0 : ℕ) = 1 := congrArg OpenClosedBoundary.numClosed hx
  omega


namespace Codisc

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

theorem one_nat (f g : ℤ) : f * g * 1 = 1 * (f * g) := by ring

def along {Y : Type} {t' : Y → Y → Y} (φ : X → Y) :
    DGSymmetricMonoidalFunctor ℤ (ZCodisc X t) (ZCodisc Y t') where
  obj := φ
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem h := h
  map_d _ := rfl
  μ _ _ := (1 : ℤ)
  μ_mem _ _ := ⟨Or.inl rfl, rfl⟩
  μ_natural f g := one_nat f g
  associativity _ _ _ := rfl
  symmetry _ _ := rfl

abbrev TOC : Type := OpenClosedBoundary Bool × Bool

def tOC (p q : TOC) : TOC := (p.1.union q.1, p.2 && q.2)

abbrev TO : Type := {p : TOC // p.1.numClosed = 0}

def tO (x y : TO) : TO :=
  ⟨tOC x.1 y.1, by
    show x.1.1.numClosed + y.1.1.numClosed = 0
    rw [x.2, y.2]⟩

abbrev TC : Type := {p : TOC // p.1.numOpen = 0}

def tC (x y : TC) : TC :=
  ⟨tOC x.1 y.1, by
    show x.1.1.numOpen + y.1.1.numOpen = 0
    rw [x.2, y.2]⟩

def twice :
    OpenClosedInclusions ℤ Bool (ZCodisc TO tO) (ZCodisc TC tC) (ZCodisc TOC tOC) where
  boundary p := (show TOC from p).1
  boundary_tensorObj _ _ := rfl
  i := along Subtype.val
  j := along Subtype.val
  i_μ _ _ := ⟨rfl, rfl⟩
  j_μ _ _ := ⟨rfl, rfl⟩
  i_injective _ _ h := Subtype.val_injective h
  j_injective _ _ h := Subtype.val_injective h
  range_i := Set.ext fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  range_j := Set.ext fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
  i_map_bijective _ _ := ⟨fun _ _ h => h, fun f => ⟨f, rfl⟩⟩
  j_map_injective _ _ _ _ h := h

theorem twice_onto :
    Nonempty (OpenClosedInclusions ℤ Bool (ZCodisc TO tO) (ZCodisc TC tC) (ZCodisc TOC tOC)) ∧
      Function.Surjective twice.boundary :=
  ⟨⟨twice⟩, fun α => ⟨((α, true) : TOC), rfl⟩⟩

theorem twice_boundary_not_injective : ¬ Function.Injective twice.boundary := by
  intro h
  have e := @h ((emptyB, true) : TOC) ((emptyB, false) : TOC) rfl
  exact absurd (congrArg (fun p : TOC => p.2) e) (by decide)

end Codisc

end InclusionsBoundaryNotOnto
