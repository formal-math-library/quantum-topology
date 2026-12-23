import Canon.Lemmas.Bicategory.GradedWords.Matrix
import Canon.Lemmas.CategoryTheory.InvolutionPair
import Mathlib.Data.ZMod.Basic

/-!
# The 2-category of words with two Pauli involutions

The objects are the pairs `x = (m, c)` of a class `m` modulo `8` and a component `c` modulo `2`.
A 1-morphism from `(m, c)` to `(n, d)` is a word of graded finite sets with two involutions that
commute when `n - m` is even, anticommute when it is odd, and, for `c ≠ d`, commute up to `0`, so
that the word is a zero word.  Thus the category of 1-morphisms between objects of one component
is the category of representations of `V₄ = ℤ/2 × ℤ/2` (linear ones for objects of the same
parity, projective ones for the non-trivial cocycle for objects of different parity) in graded
vector spaces.  These are the module categories `Rep V₄` and `Rep^ψ V₄` of `Rep V₄`: for the
trivial group of degrees the two parities are two inequivalent invertible objects of one
component of the 2-category of module categories over `Rep V₄`, and the second component is a
second copy.

## Main definitions

* `GradedWords.Pauli G k`: the objects, with the structure of a strict 2-category whose
  categories of 1-morphisms are linear over `k`.
* `GradedWords.Pauli.data`: the letters and the two matrices of a 1-morphism.
-/

universe u v

open CategoryTheory Limits MonoidalCategory

namespace GradedWords

/-- An object of the 2-category of words with two Pauli involutions: a class modulo `8` and a
component modulo `2`. -/
@[ext]
structure Pauli (G : Type u) (k : Type v) : Type where
  /-- The class and the component. -/
  as : ZMod 8 × ZMod 2

namespace Pauli

/-- The scalar up to which the involutions of a 1-morphism commute, as an integer, for the
difference of its two objects: `0` between two components, `1` for an even and `-1` for an odd
difference. -/
def signInt (d : ZMod 8 × ZMod 2) : ℤ :=
  if d.2 = 0 then (if d.1.val % 2 = 0 then 1 else -1) else 0

/-- Within a component the sign of a sum is the product of the signs. -/
theorem signInt_add : ∀ d e : ZMod 8 × ZMod 2,
    d.2 = 0 → e.2 = 0 → signInt (d + e) = signInt d * signInt e := by
  decide

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

variable (k) in
/-- The scalar up to which the two involutions of a 1-morphism commute. -/
def sign (d : ZMod 8 × ZMod 2) : k :=
  (signInt d : k)

/-- Between two components the scalar is zero. -/
theorem sign_eq_zero {d : ZMod 8 × ZMod 2} (h : d.2 ≠ 0) : sign k d = 0 := by
  rw [sign, signInt, if_neg h, Int.cast_zero]

/-- The scalar of an object with itself is `1`. -/
theorem sign_sub_self (x : ZMod 8 × ZMod 2) : sign k (x - x) = 1 := by
  rw [sub_self, sign, show signInt 0 = 1 from rfl, Int.cast_one]

/-- A 1-morphism from `x` to `y`: a word with two involutions that commute up to the scalar of
`y - x`. -/
abbrev Hom₁ (x y : Pauli G k) : Type (max u v) :=
  InvolutionPair (Word G k) (sign k (y.as - x.as))

/-- The identity 1-morphism: the empty word with identities. -/
abbrev id₁ (x : Pauli G k) : Hom₁ x x where
  X := Word.nil
  fst := 𝟙 _
  snd := 𝟙 _
  fst_sq := Category.comp_id _
  snd_sq := Category.comp_id _
  comm := by rw [sign_sub_self, one_smul]

/-- The word of a composite of 1-morphisms between different components is zero, and otherwise
the scalars multiply. -/
theorem comp_comm {x y z : Pauli G k} (V : Hom₁ x y) (W : Hom₁ y z) :
    tensorHom V.fst W.fst ≫ tensorHom V.snd W.snd =
      sign k (z.as - x.as) • (tensorHom V.snd W.snd ≫ tensorHom V.fst W.fst) := by
  rw [tensorHom_comp, tensorHom_comp]
  by_cases h₁ : (y.as - x.as).2 = 0
  · by_cases h₂ : (z.as - y.as).2 = 0
    · rw [V.comm, W.comm]
      apply GradedWords.hom_ext
      funext u v
      simp only [tensorHom_toFun, smul_toFun]
      rw [← sub_add_sub_cancel z.as y.as x.as]
      simp only [sign, signInt_add _ _ h₂ h₁, Int.cast_mul]
      ring
    · refine (IsZero.eq_of_src ?_ _ _)
      rw [Limits.IsZero.iff_id_eq_zero, ← tensorHom_id_id]
      apply GradedWords.hom_ext
      funext u v
      rw [tensorHom_toFun, InvolutionPair.id_eq_zero_of_eq_zero (sign_eq_zero h₂) W, zero_toFun,
        mul_zero, zero_toFun]
  · refine (IsZero.eq_of_src ?_ _ _)
    rw [Limits.IsZero.iff_id_eq_zero, ← tensorHom_id_id]
    apply GradedWords.hom_ext
    funext u v
    rw [tensorHom_toFun, InvolutionPair.id_eq_zero_of_eq_zero (sign_eq_zero h₁) V, zero_toFun,
      zero_mul, zero_toFun]

/-- The composite of two 1-morphisms: the concatenation of the words, with the Kronecker products
of the involutions. -/
abbrev comp₁ {x y z : Pauli G k} (V : Hom₁ x y) (W : Hom₁ y z) : Hom₁ x z where
  X := V.X.append W.X
  fst := tensorHom V.fst W.fst
  snd := tensorHom V.snd W.snd
  fst_sq := by rw [tensorHom_comp, V.fst_sq, W.fst_sq, tensorHom_id_id]
  snd_sq := by rw [tensorHom_comp, V.snd_sq, W.snd_sq, tensorHom_id_id]
  comm := comp_comm V W

/-- Whiskering on the left: the Kronecker product with the identity matrix of a word. -/
abbrev whiskerLeft₁ {x y z : Pauli G k} (V : Hom₁ x y) {W W' : Hom₁ y z} (f : W ⟶ W') :
    comp₁ V W ⟶ comp₁ V W' :=
  ⟨tensorHom (𝟙 V.X) f.hom,
    by rw [tensorHom_comp, tensorHom_comp, Category.comp_id, Category.id_comp, f.fst_comm],
    by rw [tensorHom_comp, tensorHom_comp, Category.comp_id, Category.id_comp, f.snd_comm]⟩

/-- Whiskering on the right: the Kronecker product with the identity matrix of a word. -/
abbrev whiskerRight₁ {x y z : Pauli G k} {V V' : Hom₁ x y} (f : V ⟶ V') (W : Hom₁ y z) :
    comp₁ V W ⟶ comp₁ V' W :=
  ⟨tensorHom f.hom (𝟙 W.X),
    by rw [tensorHom_comp, tensorHom_comp, Category.comp_id, Category.id_comp, f.fst_comm],
    by rw [tensorHom_comp, tensorHom_comp, Category.comp_id, Category.id_comp, f.snd_comm]⟩

/-- The associator: the isomorphism of the associativity of concatenation. -/
abbrev associator₁ {x y z t : Pauli G k} (V : Hom₁ x y) (W : Hom₁ y z) (U : Hom₁ z t) :
    comp₁ (comp₁ V W) U ≅ comp₁ V (comp₁ W U) :=
  InvolutionPair.isoMk (α_ V.X W.X U.X) (MonoidalCategory.associator_naturality V.fst W.fst U.fst)
    (MonoidalCategory.associator_naturality V.snd W.snd U.snd)

/-- The left unitor. -/
abbrev leftUnitor₁ {x y : Pauli G k} (V : Hom₁ x y) : comp₁ (id₁ x) V ≅ V :=
  InvolutionPair.isoMk (λ_ V.X)
    (by
      change (𝟙 (𝟙_ (Word G k)) ⊗ₘ V.fst) ≫ (λ_ V.X).hom = _
      rw [MonoidalCategory.id_tensorHom]
      exact MonoidalCategory.leftUnitor_naturality V.fst)
    (by
      change (𝟙 (𝟙_ (Word G k)) ⊗ₘ V.snd) ≫ (λ_ V.X).hom = _
      rw [MonoidalCategory.id_tensorHom]
      exact MonoidalCategory.leftUnitor_naturality V.snd)

/-- The right unitor. -/
abbrev rightUnitor₁ {x y : Pauli G k} (V : Hom₁ x y) : comp₁ V (id₁ y) ≅ V :=
  InvolutionPair.isoMk (ρ_ V.X)
    (by
      change (V.fst ⊗ₘ 𝟙 (𝟙_ (Word G k))) ≫ (ρ_ V.X).hom = _
      rw [MonoidalCategory.tensorHom_id]
      exact MonoidalCategory.rightUnitor_naturality V.fst)
    (by
      change (V.snd ⊗ₘ 𝟙 (𝟙_ (Word G k))) ≫ (ρ_ V.X).hom = _
      rw [MonoidalCategory.tensorHom_id]
      exact MonoidalCategory.rightUnitor_naturality V.snd)

/-- The strict 2-category of words with two Pauli involutions. -/
instance instBicategory : Bicategory (Pauli G k) where
  Hom x y := Hom₁ x y
  id x := id₁ x
  comp V W := comp₁ V W
  whiskerLeft V _ _ f := whiskerLeft₁ V f
  whiskerRight f W := whiskerRight₁ f W
  associator V W U := associator₁ V W U
  leftUnitor V := leftUnitor₁ V
  rightUnitor V := rightUnitor₁ V
  whiskerLeft_id f g :=
    InvolutionPair.hom_ext (MonoidalCategory.whiskerLeft_id (C := Word G k) f.X g.X)
  whiskerLeft_comp f _ _ _ η θ :=
    InvolutionPair.hom_ext (MonoidalCategory.whiskerLeft_comp (C := Word G k) f.X (InvolutionPair.Hom.hom η) (InvolutionPair.Hom.hom θ))
  id_whiskerLeft η :=
    InvolutionPair.hom_ext (MonoidalCategory.id_whiskerLeft (C := Word G k) (InvolutionPair.Hom.hom η))
  comp_whiskerLeft f g _ _ η :=
    InvolutionPair.hom_ext
      (MonoidalCategory.tensor_whiskerLeft (C := Word G k) f.X g.X (InvolutionPair.Hom.hom η))
  id_whiskerRight f g :=
    InvolutionPair.hom_ext (MonoidalCategory.id_whiskerRight (C := Word G k) f.X g.X)
  comp_whiskerRight η θ i :=
    InvolutionPair.hom_ext (MonoidalCategory.comp_whiskerRight (C := Word G k) (InvolutionPair.Hom.hom η) (InvolutionPair.Hom.hom θ) i.X)
  whiskerRight_id η :=
    InvolutionPair.hom_ext (MonoidalCategory.whiskerRight_id (C := Word G k) (InvolutionPair.Hom.hom η))
  whiskerRight_comp η g h :=
    InvolutionPair.hom_ext
      (MonoidalCategory.whiskerRight_tensor (C := Word G k) (InvolutionPair.Hom.hom η) g.X h.X)
  whisker_assoc f _ _ η h :=
    InvolutionPair.hom_ext (MonoidalCategory.whisker_assoc (C := Word G k) f.X (InvolutionPair.Hom.hom η) h.X)
  whisker_exchange η θ :=
    InvolutionPair.hom_ext (MonoidalCategory.whisker_exchange (C := Word G k) (InvolutionPair.Hom.hom η) (InvolutionPair.Hom.hom θ))
  pentagon f g h i :=
    InvolutionPair.hom_ext (MonoidalCategory.pentagon (C := Word G k) f.X g.X h.X i.X)
  triangle f g := InvolutionPair.hom_ext (MonoidalCategory.triangle (C := Word G k) f.X g.X)

/-- The categories of 1-morphisms are preadditive. -/
instance instPreadditive (x y : Pauli G k) : Preadditive (x ⟶ y) :=
  inferInstanceAs (Preadditive (Hom₁ x y))

/-- The categories of 1-morphisms are linear over `k`. -/
instance instLinear (x y : Pauli G k) : Linear k (x ⟶ y) :=
  inferInstanceAs (Linear k (Hom₁ x y))

variable {x y z : Pauli G k}

/-- The letters of a 1-morphism. -/
def letters (V : x ⟶ y) : List (Finset (G × ℕ)) :=
  Word.letters V.X

/-- The matrix of a 2-morphism. -/
def mat {V W : x ⟶ y} (α : V ⟶ W) : List (G × ℕ) → List (G × ℕ) → k :=
  α.hom.toFun

/-- Two parallel 2-morphisms with the same matrix are equal. -/
theorem hom₂_ext {V W : x ⟶ y} {α β : V ⟶ W} (h : mat α = mat β) : α = β :=
  InvolutionPair.hom_ext (GradedWords.hom_ext h)

/-- Two parallel 2-morphisms with the same rows at the multi-indices are equal. -/
theorem hom₂_ext_row {V W : x ⟶ y} {α β : V ⟶ W}
    (h : ∀ u ∈ Ix (letters V), mat α u = mat β u) : α = β :=
  InvolutionPair.hom_ext (GradedWords.hom_ext_row h)

variable (G k) in
/-- The type of the letters and the two matrices of a 1-morphism. -/
abbrev Data : Type (max u v) :=
  List (Finset (G × ℕ)) × (List (G × ℕ) → List (G × ℕ) → k) ×
    (List (G × ℕ) → List (G × ℕ) → k)

/-- The letters and the two matrices of a 1-morphism. -/
def data (V : x ⟶ y) : Data G k :=
  (Word.letters V.X, V.fst.toFun, V.snd.toFun)

/-- The data of the empty word with identities. -/
def one : Data G k :=
  ([], idMat (Ix []), idMat (Ix []))

/-- The data of a composite. -/
def dmul (a b : Data G k) : Data G k :=
  (a.1 ++ b.1, kronMat a.1.length a.1.length a.2.1 b.2.1,
    kronMat a.1.length a.1.length a.2.2 b.2.2)

/-- A 1-morphism is determined by its data. -/
theorem hom₁_ext {V W : x ⟶ y} (h : data V = data W) : V = W := by
  obtain ⟨X, a, b, _, _, _⟩ := V
  obtain ⟨X', a', b', _, _, _⟩ := W
  obtain rfl : X = X' := congrArg Prod.fst h
  obtain rfl : a = a' := GradedWords.hom_ext (congrArg (fun d => d.2.1) h)
  obtain rfl : b = b' := GradedWords.hom_ext (congrArg (fun d => d.2.2) h)
  rfl

/-- The data of a composite of 1-morphisms. -/
theorem data_comp (V : x ⟶ y) (W : y ⟶ z) : data (V ≫ W) = dmul (data V) (data W) :=
  rfl

/-- The data of an identity. -/
theorem data_id (x : Pauli G k) : data (𝟙 x : x ⟶ x) = one :=
  rfl

/-- The data of the 1-morphism of an equality of objects. -/
theorem data_eqToHom (h : x = y) : data (eqToHom h : x ⟶ y) = one := by
  subst h
  rfl

omit [AddCommGroup G] in
/-- The data of the empty word is neutral on the left. -/
theorem one_dmul (a : Data G k) : dmul one a = a := by
  obtain ⟨L, a, b⟩ := a
  simp only [dmul, one, List.nil_append, List.length_nil, kronMat_idMat_nil]

/-- The data of the empty word is neutral on the right. -/
theorem dmul_one (V : x ⟶ y) : dmul (data V) one = data V :=
  Prod.ext (List.append_nil _) (Prod.ext
    (toFun_tensorHom_id_of_letters_eq_nil (m := (Word.nil : Word G k)) V.fst rfl)
    (toFun_tensorHom_id_of_letters_eq_nil (m := (Word.nil : Word G k)) V.snd rfl))

/-- The composition of data is associative. -/
theorem dmul_assoc {x' y' x'' y'' : Pauli G k} (V : x ⟶ y) (W : x' ⟶ y') (U : x'' ⟶ y'') :
    dmul (dmul (data V) (data W)) (data U) = dmul (data V) (dmul (data W) (data U)) :=
  Prod.ext (List.append_assoc _ _ _) (Prod.ext (tensorHom_assoc_toFun V.fst W.fst U.fst)
    (tensorHom_assoc_toFun V.snd W.snd U.snd))

/-- The data of the empty word is neutral on the right of a product. -/
theorem dmul_dmul_one {x' y' : Pauli G k} (V : x ⟶ y) (W : x' ⟶ y') :
    dmul (dmul (data V) (data W)) one = dmul (data V) (data W) := by
  rw [← data_id x', dmul_assoc V W (𝟙 x'), data_id, dmul_one]

instance : Bicategory.Strict (Pauli G k) where
  id_comp f := hom₁_ext (by rw [data_comp, data_id, one_dmul])
  comp_id f := hom₁_ext (by rw [data_comp, data_id, dmul_one])
  assoc f g h := hom₁_ext (dmul_assoc f g h)
  leftUnitor_eqToIso f := by
    apply Iso.ext
    apply InvolutionPair.hom_ext
    rw [eqToIso.hom, InvolutionPair.eqToHom_hom]
    rfl
  rightUnitor_eqToIso f := by
    apply Iso.ext
    apply InvolutionPair.hom_ext
    rw [eqToIso.hom, InvolutionPair.eqToHom_hom]
    rfl
  associator_eqToIso f g h := by
    apply Iso.ext
    apply InvolutionPair.hom_ext
    rw [eqToIso.hom, InvolutionPair.eqToHom_hom]
    rfl

/-- The matrix of a composite of 2-morphisms is the product of the matrices. -/
theorem mat_comp {f g h : x ⟶ y} (α : f ⟶ g) (β : g ⟶ h) :
    mat (α ≫ β) = mulMat (Ix (letters g)) (mat α) (mat β) :=
  rfl

/-- The matrix of an identity 2-morphism. -/
theorem mat_id (f : x ⟶ y) : mat (𝟙 f) = idMat (Ix (letters f)) :=
  rfl

/-- The matrix of the 2-morphism of an equality of 1-morphisms. -/
theorem mat_eqToHom {f g : x ⟶ y} (h : f = g) :
    mat (eqToHom h) = idMat (Ix (letters f)) := by
  subst h
  rfl

/-- Composing with the 2-morphism of an equality on the left keeps the matrix. -/
theorem mat_eqToHom_comp {f g h : x ⟶ y} (e : f = g) (β : g ⟶ h) :
    mat (eqToHom e ≫ β) = mat β := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- Composing with the 2-morphism of an equality on the right keeps the matrix. -/
theorem mat_comp_eqToHom {f g h : x ⟶ y} (α : f ⟶ g) (e : g = h) :
    mat (α ≫ eqToHom e) = mat α := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

/-- The matrix of a 2-morphism whiskered with a 1-morphism on the left. -/
theorem mat_whiskerLeft (f : x ⟶ y) {g h : y ⟶ z} (β : g ⟶ h) :
    mat (Bicategory.whiskerLeft f β) = kronMat (letters f).length (letters f).length
      (idMat (Ix (letters f))) (mat β) :=
  rfl

/-- The matrix of a 2-morphism whiskered with a 1-morphism on the right. -/
theorem mat_whiskerRight {f g : x ⟶ y} (α : f ⟶ g) (h : y ⟶ z) :
    mat (Bicategory.whiskerRight α h) = kronMat (letters f).length (letters g).length
      (mat α) (idMat (Ix (letters h))) :=
  rfl

/-- Whiskering with a 1-morphism without letters on the right does not change the matrix. -/
theorem mat_whiskerRight_of_letters_eq_nil {f g : x ⟶ y} (α : f ⟶ g) (h : y ⟶ z)
    (hh : letters h = []) : mat (Bicategory.whiskerRight α h) = mat α :=
  toFun_tensorHom_id_of_letters_eq_nil α.hom hh

/-- The letters of a composite. -/
theorem letters_comp (V : x ⟶ y) (W : y ⟶ z) : letters (V ≫ W) = letters V ++ letters W :=
  rfl

/-- The letters of an identity. -/
theorem letters_id (x : Pauli G k) : letters (𝟙 x : x ⟶ x) = [] :=
  rfl

/-- The letters of the 1-morphism of an equality of objects. -/
theorem letters_eqToHom (h : x = y) : letters (eqToHom h : x ⟶ y) = [] :=
  congrArg Prod.fst (data_eqToHom h)

/-- Composition with a 1-morphism is linear on 2-morphisms on the left. -/
theorem whiskerLeft_smul (f : x ⟶ y) {g h : y ⟶ z} (r : k) (η : g ⟶ h) :
    Bicategory.whiskerLeft f (r • η) = r • Bicategory.whiskerLeft f η :=
  InvolutionPair.hom_ext (MonoidalLinear.whiskerLeft_smul (C := Word G k) f.X r η.hom)

/-- Composition with a 1-morphism is linear on 2-morphisms on the right. -/
theorem smul_whiskerRight {f g : x ⟶ y} (r : k) (η : f ⟶ g) (h : y ⟶ z) :
    Bicategory.whiskerRight (r • η) h = r • Bicategory.whiskerRight η h :=
  InvolutionPair.hom_ext (MonoidalLinear.smul_whiskerRight (C := Word G k) r η.hom h.X)

/-- Composition with a 1-morphism is additive on 2-morphisms on the left. -/
theorem whiskerLeft_add (f : x ⟶ y) {g h : y ⟶ z} (η θ : g ⟶ h) :
    Bicategory.whiskerLeft f (η + θ) = Bicategory.whiskerLeft f η + Bicategory.whiskerLeft f θ :=
  InvolutionPair.hom_ext
    (MonoidalPreadditive.whiskerLeft_add (C := Word G k) (X := f.X) η.hom θ.hom)

/-- Composition with a 1-morphism is additive on 2-morphisms on the right. -/
theorem add_whiskerRight {f g : x ⟶ y} (η θ : f ⟶ g) (h : y ⟶ z) :
    Bicategory.whiskerRight (η + θ) h =
      Bicategory.whiskerRight η h + Bicategory.whiskerRight θ h :=
  InvolutionPair.hom_ext
    (MonoidalPreadditive.add_whiskerRight (C := Word G k) (X := h.X) η.hom θ.hom)

end Pauli

end GradedWords
