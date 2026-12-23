import Canon.AlgebraicTopology.Quasicategory.CommMon.Grouplike
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Hopf algebras from functors on finite pointed sets

A contravariant functor `N` from finite pointed sets to commutative algebras with
`N⟨2⟩ ≅ N⟨1⟩ ⊗ N⟨1⟩`, such as the functions on the powers of a commutative monoid, makes `N⟨1⟩` a
bialgebra. It is a Hopf algebra if the monoid has inverses.

## Main definitions

* `ComplementaryLemmas.Spectral.CogroupHopf.hopfObj`: the Hopf algebra.
-/

universe v u

open CategoryTheory Opposite MonoidalCategory MonObj

noncomputable section

namespace ComplementaryLemmas.Spectral.CogroupHopf

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]

/-- The map out of a tensor product given by two maps to an algebra. -/
def pair {A B P : 𝒞} [MonObj P] (f : A ⟶ P) (g : B ⟶ P) : A ⊗ B ⟶ P :=
  (f ⊗ₘ g) ≫ μ

variable {A B A' B' D P R : 𝒞} [MonObj P] [MonObj R]

/-- An algebra map, after a map out of a tensor product. -/
theorem pair_comp (f : A ⟶ P) (g : B ⟶ P) (h : P ⟶ R) [IsMonHom h] :
    pair f g ≫ h = pair (f ≫ h) (g ≫ h) := by
  rw [pair, pair, Category.assoc, IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]

/-- A tensor product of maps, followed by a map out of the tensor product. -/
theorem tensorHom_pair (a : A' ⟶ A) (b : B' ⟶ B) (f : A ⟶ P) (g : B ⟶ P) :
    (a ⊗ₘ b) ≫ pair f g = pair (a ≫ f) (b ≫ g) :=
  tensorHom_comp_tensorHom_assoc _ _ _ _ _

/-- A map on the first factor, followed by a map out of the tensor product. -/
theorem whiskerRight_pair (a : A' ⟶ A) (f : A ⟶ P) (g : B ⟶ P) :
    a ▷ B ≫ pair f g = pair (a ≫ f) g := by
  rw [← tensorHom_id, tensorHom_pair, Category.id_comp]

/-- A map on the second factor, followed by a map out of the tensor product. -/
theorem whiskerLeft_pair (b : B' ⟶ B) (f : A ⟶ P) (g : B ⟶ P) :
    A ◁ b ≫ pair f g = pair f (b ≫ g) := by
  rw [← id_tensorHom, tensorHom_pair, Category.id_comp]

/-- Three maps to an algebra give one map out of the tensor product of their sources. -/
theorem associator_pair (f : A ⟶ P) (g : B ⟶ P) (h : D ⟶ P) :
    (α_ A B D).hom ≫ pair f (pair g h) = pair (pair f g) h := by
  have e₁ : pair f (pair g h) = (f ⊗ₘ (g ⊗ₘ h)) ≫ pair (𝟙 P) μ := by
    rw [tensorHom_pair, Category.comp_id]
    rfl
  have e₂ : pair (pair f g) h = ((f ⊗ₘ g) ⊗ₘ h) ≫ pair μ (𝟙 P) := by
    rw [tensorHom_pair, Category.comp_id]
    rfl
  rw [e₁, e₂, ← associator_naturality_assoc, pair, pair, id_tensorHom, tensorHom_id, mul_assoc]

/-- The unit as second map. -/
theorem pair_one (f : A ⟶ P) : pair f η = (ρ_ A).hom ≫ f := by
  rw [pair, tensorHom_def, Category.assoc, mul_one, rightUnitor_naturality]

/-- The unit as first map. -/
theorem one_pair (f : A ⟶ P) : pair η f = (λ_ A).hom ≫ f := by
  rw [pair, tensorHom_def', Category.assoc, one_mul, leftUnitor_naturality]

section Braided

variable [BraidedCategory 𝒞]

/-- Two maps to a commutative algebra, exchanged. -/
theorem braiding_pair [IsCommMonObj P] (f : A ⟶ P) (g : B ⟶ P) :
    (β_ B A).hom ≫ pair f g = pair g f := by
  rw [pair, ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]
  rfl

instance [MonObj A] [MonObj B] [IsCommMonObj P] (f : A ⟶ P) (g : B ⟶ P) [IsMonHom f] [IsMonHom g] :
    IsMonHom (pair f g) := by
  have : IsMonHom μ[P] :=
    { one_hom := by
        rw [tensorObj.one_def, Category.assoc]
        exact (congrArg (_ ≫ ·) (one_pair η)).trans (Iso.inv_hom_id_assoc _ _)
      mul_hom := by
        rw [tensorObj.mul_def, Category.assoc, MonObj.mul_mul_mul_comm] }
  unfold pair
  infer_instance

end Braided

/-- The map of finite pointed sets given by the images of the elements. -/
def pointedMap {m n : ℕ} (f : Fin m → Option (Fin n)) :
    (show FinBasedSet.Skel from m) ⟶ (show FinBasedSet.Skel from n) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.bind f, rfl⟩)

/-- The composite of maps of finite pointed sets, on elements. -/
theorem pointedMap_comp {m n k : ℕ} {f : Fin m → Option (Fin n)} {g : Fin n → Option (Fin k)}
    {h : Fin m → Option (Fin k)} (e : ∀ i, (f i).bind g = h i) :
    pointedMap f ≫ pointedMap g = pointedMap h := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  cases x with
  | none => rfl
  | some i => exact e i

/-- The map to `⟨1⟩` that keeps the element `i` alone. -/
abbrev proj {n : ℕ} (i j : Fin n) : Option (Fin 1) := if j = i then some 0 else none

section Functor

variable (N : FinBasedSet.Skelᵒᵖ ⥤ 𝒞)

/-- The value of `N` at a finite pointed set. -/
abbrev power (n : ℕ) : 𝒞 := N.obj (op (show FinBasedSet.Skel from n))

/-- The value of `N` at a map of finite pointed sets. -/
abbrev value {m n : ℕ} (f : Fin m → Option (Fin n)) : power N n ⟶ power N m :=
  N.map (pointedMap f).op

omit [MonoidalCategory 𝒞] in
/-- The value of `N` at a composite. -/
theorem value_comp {m n k : ℕ} {f : Fin m → Option (Fin n)} {g : Fin n → Option (Fin k)}
    {h : Fin m → Option (Fin k)} (e : ∀ i, (f i).bind g = h i) :
    value N g ≫ value N f = value N h := by
  rw [← N.map_comp, ← op_comp, pointedMap_comp e]

omit [MonoidalCategory 𝒞] in
/-- The value of `N` at an identity. -/
theorem value_id (n : ℕ) : value N (fun i : Fin n => some i) = 𝟙 (power N n) := by
  have h : pointedMap (fun i : Fin n => some i) = 𝟙 _ :=
    InducedCategory.hom_ext (ObjectProperty.hom_ext _
      (Pointed.Hom.ext (funext Option.bind_fun_some)))
  rw [value, h, op_id, N.map_id]

variable [∀ n, MonObj (power N n)]

/-- The map `N⟨1⟩ ⊗ N⟨1⟩ ⟶ N⟨2⟩` given by the two projections. -/
abbrev pairs : power N 1 ⊗ power N 1 ⟶ power N 2 :=
  pair (value N (proj 0)) (value N (proj 1))

/-- The map `N⟨1⟩ ⊗ N⟨1⟩ ⊗ N⟨1⟩ ⟶ N⟨3⟩` given by the three projections. -/
abbrev triples : power N 1 ⊗ power N 1 ⊗ power N 1 ⟶ power N 3 :=
  pair (value N (proj 0)) (pair (value N (proj 1)) (value N (proj 2)))

/-- The comultiplication. -/
def comul [IsIso (pairs N)] : power N 1 ⟶ power N 1 ⊗ power N 1 :=
  value N (fun _ : Fin 2 => some (0 : Fin 1)) ≫ inv (pairs N)

/-- The comultiplication is the value of `N` at the addition. -/
theorem comul_pairs [IsIso (pairs N)] : comul N ≫ pairs N = value N fun _ => some 0 := by
  rw [comul, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The comultiplication, followed by an algebra map out of `N⟨2⟩`. -/
theorem comul_pair_comp [IsIso (pairs N)] {P : 𝒞} [MonObj P] (h : power N 2 ⟶ P) [IsMonHom h] :
    comul N ≫ pair (value N (proj 0) ≫ h) (value N (proj 1) ≫ h) =
      value N (fun _ => some 0) ≫ h := by
  rw [← pair_comp, ← comul_pairs, Category.assoc]

/-- The counit. -/
def counit [IsIso η[power N 0]] : power N 1 ⟶ 𝟙_ 𝒞 :=
  value N (fun i : Fin 0 => i.elim0) ≫ inv η

/-- The counit is the value of `N` at the zero. -/
theorem counit_zero [IsIso η[power N 0]] :
    counit N ≫ η[power N 0] = value N fun i : Fin 0 => i.elim0 := by
  rw [counit, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable [∀ {m n : ℕ} (f : Fin m → Option (Fin n)), IsMonHom (value N f)]

/-- The counit, followed by the unit. -/
theorem counit_one [IsIso η[power N 0]] : counit N ≫ η[power N 1] = value N (fun _ => none) := by
  rw [← IsMonHom.one_hom (value N fun _ : Fin 1 => (none : Option (Fin 0))), ← Category.assoc,
    counit_zero]
  exact value_comp N fun _ => rfl

variable [IsIso (pairs N)]

/-- The comultiplication, followed by two values of `N`. -/
theorem comul_pair {n : ℕ} (f : Fin n → Option (Fin 2)) {a b c : Fin n → Option (Fin 1)}
    (ha : ∀ i, (f i).bind (proj 0) = a i) (hb : ∀ i, (f i).bind (proj 1) = b i)
    (hc : ∀ i, ((f i).bind fun _ => some 0) = c i) :
    comul N ≫ pair (value N a) (value N b) = value N c := by
  rw [← value_comp N ha, ← value_comp N hb, ← value_comp N hc, comul_pair_comp]

/-- The comultiplication is coassociative. -/
theorem comul_assoc [Mono (triples N)] :
    comul N ≫ _ ◁ comul N = comul N ≫ comul N ▷ _ ≫ (α_ _ _ _).hom := by
  rw [← cancel_mono (triples N)]
  simp only [Category.assoc]
  rw [associator_pair, whiskerLeft_pair, whiskerRight_pair,
    comul_pair N ![none, some 0, some 1] (c := ![none, some 0, some 0]) (by decide) (by decide)
      (by decide), comul_pair N ![some 0, some 1, some 1] (c := fun _ => some 0) (by decide)
      (by decide) (by decide),
    comul_pair N ![some 0, some 1, none] (c := ![some 0, some 0, none]) (by decide) (by decide)
      (by decide), comul_pair N ![some 0, some 0, some 1] (c := fun _ => some 0) (by decide)
      (by decide) (by decide)]

variable [IsIso η[power N 0]]

/-- The counit is a left counit. -/
theorem counit_comul : comul N ≫ counit N ▷ _ = (λ_ _).inv := by
  rw [← cancel_mono (λ_ _).hom, Iso.inv_hom_id, Category.assoc, ← Category.comp_id (λ_ _).hom,
    ← one_pair, whiskerRight_pair, counit_one, ← value_id]
  exact comul_pair N (fun _ => some 1) (by decide) (by decide) (by decide)

/-- The counit is a right counit. -/
theorem comul_counit : comul N ≫ _ ◁ counit N = (ρ_ _).inv := by
  rw [← cancel_mono (ρ_ _).hom, Iso.inv_hom_id, Category.assoc, ← Category.comp_id (ρ_ _).hom,
    ← pair_one, whiskerLeft_pair, counit_one, ← value_id]
  exact comul_pair N (fun _ => some 0) (by decide) (by decide) (by decide)

variable [BraidedCategory 𝒞] [∀ n, IsCommMonObj (power N n)]

instance : IsMonHom (comul N) := by
  have : IsMonHom (inv (pairs N)) := inferInstanceAs (IsMonHom (asIso (pairs N)).inv)
  unfold comul
  infer_instance

omit [IsIso (pairs N)] in
instance : IsMonHom (counit N) := by
  have h : IsMonHom η[power N 0] := { mul_hom := (one_pair η).symm }
  have : IsMonHom (inv η[power N 0]) := inferInstanceAs (IsMonHom (asIso η[power N 0]).inv)
  unfold counit
  infer_instance

/-- The bialgebra. -/
abbrev bimonObj [Mono (triples N)] : BimonObj (power N 1) where
  counit := counit N
  comul := comul N
  counit_comul := counit_comul N
  comul_counit := comul_counit N
  comul_assoc := comul_assoc N
  mul_comul := IsMonHom.mul_hom (comul N)
  one_comul := IsMonHom.one_hom (comul N)
  mul_counit := IsMonHom.mul_hom (counit N)
  one_counit := IsMonHom.one_hom (counit N)

/-- **The Hopf algebra.** The map `j` is the value of `N` at the pairs `(x, x⁻¹)`. -/
abbrev hopfObj [Mono (triples N)] (j : power N 2 ⟶ power N 1) [IsMonHom j]
    (h₀ : value N (proj (0 : Fin 2)) ≫ j = 𝟙 _)
    (h : value N (fun _ : Fin 2 => some (0 : Fin 1)) ≫ j = value N fun _ => none) :
    HopfObj (power N 1) where
  toBimonObj := bimonObj N
  antipode := value N (proj (1 : Fin 2)) ≫ j
  antipode_left := by
    change comul N ≫ _ ▷ _ ≫ μ = counit N ≫ η
    have e : (value N (proj (1 : Fin 2)) ≫ j) ▷ power N 1 ≫ μ =
        pair (value N (proj (0 : Fin 2)) ≫ value N ![some 1, some 0] ≫ j)
          (value N (proj (1 : Fin 2)) ≫ value N ![some 1, some 0] ≫ j) := by
      rw [← Category.assoc, value_comp N (h := proj 1) (by decide), ← Category.assoc (value N _),
        value_comp N (h := proj 0) (by decide), h₀, pair, tensorHom_id]
    rw [e, comul_pair_comp, ← Category.assoc, value_comp N (h := fun _ => some 0) (by decide), h,
      counit_one]
  antipode_right := by
    change comul N ≫ _ ◁ _ ≫ μ = counit N ≫ η
    have e : power N 1 ◁ (value N (proj (1 : Fin 2)) ≫ j) ≫ μ =
        pair (value N (proj (0 : Fin 2)) ≫ j) (value N (proj (1 : Fin 2)) ≫ j) := by
      rw [h₀, pair, id_tensorHom]
    rw [e, comul_pair_comp, h, counit_one]

end Functor

end ComplementaryLemmas.Spectral.CogroupHopf
