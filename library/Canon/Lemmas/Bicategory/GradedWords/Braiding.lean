import Canon.Lemmas.Bicategory.GradedWords.Rows

/-!
# The braiding of words of graded finite sets by a bicharacter

A bicharacter `c` of the group `G` with values in the field `k` gives the category of words a
braiding: the morphism from the concatenation of `l` and `l'` to that of `l'` and `l` which
sends the basis vector of `x ++ y` to `c (deg x) (deg y)` times the basis vector of `y ++ x`.

## Main definitions

* `GradedWords.Bichar G k`: the bicharacters.
* `GradedWords.swap c l l'`: the braiding, with inverse `GradedWords.swapInv c l l'`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace GradedWords

/-- A bicharacter of an additive commutative group `G` with values in a field `k`: a function
of two elements of `G` with non-zero values in `k` that turns sums in each argument into
products. -/
structure Bichar (G : Type u) [AddCommGroup G] (k : Type v) [Field k] where
  /-- The values of the bicharacter. -/
  toFun : G → G → k
  map_add_left : ∀ g g' h, toFun (g + g') h = toFun g h * toFun g' h
  map_add_right : ∀ g h h', toFun g (h + h') = toFun g h * toFun g h'
  ne_zero : ∀ g h, toFun g h ≠ 0

namespace Bichar

variable {G : Type u} [AddCommGroup G] {k : Type v} [Field k] (c : Bichar G k)

instance : CoeFun (Bichar G k) fun _ => G → G → k :=
  ⟨Bichar.toFun⟩

/-- A bicharacter is `1` at zero in its first argument. -/
theorem map_zero_left (h : G) : c 0 h = 1 := by
  have h1 := c.map_add_left 0 0 h
  rw [add_zero] at h1
  exact (mul_eq_left₀ (c.ne_zero 0 h)).1 h1.symm

/-- A bicharacter is `1` at zero in its second argument. -/
theorem map_zero_right (g : G) : c g 0 = 1 := by
  have h1 := c.map_add_right g 0 0
  rw [add_zero] at h1
  exact (mul_eq_left₀ (c.ne_zero g 0)).1 h1.symm

/-- A bicharacter takes the negative of its first argument to the inverse. -/
theorem map_neg_left (g h : G) : c (-g) h = (c g h)⁻¹ := by
  have h1 := c.map_add_left (-g) g h
  rw [neg_add_cancel, map_zero_left] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- A bicharacter takes the negative of its second argument to the inverse. -/
theorem map_neg_right (g h : G) : c g (-h) = (c g h)⁻¹ := by
  have h1 := c.map_add_right g (-h) h
  rw [neg_add_cancel, map_zero_right] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- A bicharacter does not change when both arguments are replaced by their negatives. -/
theorem map_neg_neg (g h : G) : c (-g) (-h) = c g h := by
  rw [map_neg_left, map_neg_right, inv_inv]

/-- The trivial bicharacter, with the value `1`. -/
def trivial (G : Type u) [AddCommGroup G] (k : Type v) [Field k] : Bichar G k where
  toFun _ _ := 1
  map_add_left _ _ _ := (one_mul 1).symm
  map_add_right _ _ _ := (one_mul 1).symm
  ne_zero _ _ := one_ne_zero

end Bichar

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] (c : Bichar G k)

/-- The braiding of two words by the bicharacter `c`: the basis vector of `x ++ y` goes to
`c (deg x) (deg y)` times the basis vector of `y ++ x`. -/
def swap (l l' : Word G k) : l.append l' ⟶ l'.append l where
  toFun u v :=
    if u ∈ Ix (l.letters ++ l'.letters) ∧
        v = u.drop l.letters.length ++ u.take l.letters.length then
      c (deg (u.take l.letters.length)) (deg (u.drop l.letters.length))
    else 0
  supp u v h := by
    have h' : u ∈ Ix (l.letters ++ l'.letters) ∧
        v = u.drop l.letters.length ++ u.take l.letters.length := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨hu, rfl⟩ := h'
    refine ⟨hu, append_mem_Ix_append (drop_mem_Ix hu) (take_mem_Ix hu), ?_⟩
    rw [deg_append, add_comm, ← deg_append, List.take_append_drop]

/-- The inverse of the braiding of two words: the basis vector of `y ++ x` goes to the inverse
of `c (deg x) (deg y)` times the basis vector of `x ++ y`. -/
def swapInv (l l' : Word G k) : l'.append l ⟶ l.append l' where
  toFun u v :=
    if u ∈ Ix (l'.letters ++ l.letters) ∧
        v = u.drop l'.letters.length ++ u.take l'.letters.length then
      (c (deg (u.drop l'.letters.length)) (deg (u.take l'.letters.length)))⁻¹
    else 0
  supp u v h := by
    have h' : u ∈ Ix (l'.letters ++ l.letters) ∧
        v = u.drop l'.letters.length ++ u.take l'.letters.length := by
      by_contra hn
      exact h (if_neg hn)
    obtain ⟨hu, rfl⟩ := h'
    refine ⟨hu, append_mem_Ix_append (drop_mem_Ix hu) (take_mem_Ix hu), ?_⟩
    rw [deg_append, add_comm, ← deg_append, List.take_append_drop]

variable {l l' : Word G k}

/-- The rows of the braiding. -/
theorem swap_toFun_append {x y : List (G × ℕ)} (hx : x ∈ Ix l.letters) (hy : y ∈ Ix l'.letters) :
    (swap c l l').toFun (x ++ y) = c (deg x) (deg y) • (Pi.single (y ++ x) 1 : _ → k) := by
  funext v
  have hlen := length_eq_of_mem_Ix hx
  simp only [swap, List.take_left' hlen, List.drop_left' hlen, append_mem_Ix_append hx hy,
    true_and, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The rows of the inverse of the braiding. -/
theorem swapInv_toFun_append {x y : List (G × ℕ)} (hx : x ∈ Ix l.letters)
    (hy : y ∈ Ix l'.letters) :
    (swapInv c l l').toFun (y ++ x) = (c (deg x) (deg y))⁻¹ • (Pi.single (x ++ y) 1 : _ → k) := by
  funext v
  have hlen := length_eq_of_mem_Ix hy
  simp only [swapInv, List.take_left' hlen, List.drop_left' hlen, append_mem_Ix_append hy hx,
    true_and, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- The braiding of two words followed by its inverse is the identity. -/
theorem swap_comp_swapInv (l l' : Word G k) : swap c l l' ≫ swapInv c l l' = 𝟙 _ := by
  apply hom_ext_row
  intro u hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hu
  rw [comp_toFun_eq_app, swap_toFun_append c hx hy, map_smul, app_single,
    swapInv_toFun_append c hx hy, smul_smul, mul_inv_cancel₀ (c.ne_zero _ _), one_smul,
    id_toFun_eq_single hu]

/-- The inverse of the braiding of two words followed by the braiding is the identity. -/
theorem swapInv_comp_swap (l l' : Word G k) : swapInv c l l' ≫ swap c l l' = 𝟙 _ := by
  apply hom_ext_row
  intro u hu
  obtain ⟨y, hy, x, hx, rfl⟩ := mem_Ix_append.1 hu
  rw [comp_toFun_eq_app, swapInv_toFun_append c hx hy, map_smul, app_single,
    swap_toFun_append c hx hy, smul_smul, inv_mul_cancel₀ (c.ne_zero _ _), one_smul,
    id_toFun_eq_single hu]

/-- The braiding of two words, as an isomorphism. -/
def swapIso (l l' : Word G k) : l.append l' ≅ l'.append l where
  hom := swap c l l'
  inv := swapInv c l l'
  hom_inv_id := swap_comp_swapInv c l l'
  inv_hom_id := swapInv_comp_swap c l l'

/-- The rows of a Kronecker product with an identity on the right. -/
theorem tensorHom_id_toFun_append {l₁ l₁' : Word G k} (S : l₁ ⟶ l₁') (m : Word G k)
    {x y : List (G × ℕ)} (hx : x ∈ Ix l₁.letters) (hy : y ∈ Ix m.letters) :
    (tensorHom S (𝟙 m)).toFun (x ++ y) =
      conc l₁'.letters.length (S.toFun x) (Pi.single y 1) := by
  rw [tensorHom_toFun_append_eq_conc _ _ (length_eq_of_mem_Ix hx), id_toFun_eq_single hy]

/-- The rows of a Kronecker product with an identity on the left. -/
theorem tensorHom_id_left_toFun_append (m : Word G k) {l₂ l₂' : Word G k} (T : l₂ ⟶ l₂')
    {x : List (G × ℕ)} (hx : x ∈ Ix m.letters) (y : List (G × ℕ)) :
    (tensorHom (𝟙 m) T).toFun (x ++ y) = conc m.letters.length (Pi.single x 1) (T.toFun y) := by
  rw [tensorHom_toFun_append_eq_conc _ _ (length_eq_of_mem_Ix hx), id_toFun_eq_single hx]

omit [AddCommGroup G] in
/-- The concatenation product of a multiple of a basis vector with a basis vector. -/
theorem conc_smul_single_single {n : ℕ} (r : k) {x : List (G × ℕ)} (hx : x.length = n)
    (y : List (G × ℕ)) :
    conc n (r • (Pi.single x 1 : _ → k)) (Pi.single y 1) = r • (Pi.single (x ++ y) 1 : _ → k) := by
  rw [map_smul, LinearMap.smul_apply, conc_single_single hx]

omit [AddCommGroup G] in
/-- The concatenation product of a basis vector with a multiple of a basis vector. -/
theorem conc_single_smul_single {n : ℕ} (r : k) {x : List (G × ℕ)} (hx : x.length = n)
    (y : List (G × ℕ)) :
    conc n (Pi.single x 1 : _ → k) (r • (Pi.single y 1 : _ → k)) =
      r • (Pi.single (x ++ y) 1 : _ → k) := by
  rw [map_smul, conc_single_single hx]

/-- The braiding with the empty word on the right is an identity. -/
theorem swap_nil_right_toFun (l : Word G k) :
    (swap c l Word.nil).toFun = (𝟙 (l.append Word.nil) : _ ⟶ _).toFun := by
  refine toFun_eq_of_row _ _ rfl (Word.append_nil l).symm ?_
  intro u hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hu
  rw [Word.letters_nil, mem_Ix_nil] at hy
  subst hy
  rw [swap_toFun_append c (l' := Word.nil) hx (mem_Ix_nil.2 rfl), deg_nil, c.map_zero_right,
    one_smul, List.nil_append, id_toFun_eq_single hu, List.append_nil]

/-- The braiding with the empty word on the left is an identity. -/
theorem swap_nil_left_toFun (l : Word G k) :
    (swap c Word.nil l).toFun = (𝟙 (Word.nil.append l) : _ ⟶ _).toFun := by
  refine toFun_eq_of_row _ _ rfl (Word.append_nil l) ?_
  intro u hu
  have h := swap_toFun_append c (l := Word.nil) (l' := l) (mem_Ix_nil.2 rfl) hu
  rw [List.nil_append, List.append_nil, deg_nil, c.map_zero_left, one_smul] at h
  rw [h, id_toFun_eq_single hu]

/-- The braiding is natural in its second argument. -/
theorem swap_naturality_right (m : Word G k) {l₁ l₂ : Word G k} (T : l₁ ⟶ l₂) :
    tensorHom (𝟙 m) T ≫ swap c m l₂ = swap c m l₁ ≫ tensorHom T (𝟙 m) := by
  apply hom_ext_row
  intro u hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hu
  rw [comp_toFun_eq_app, comp_toFun_eq_app, tensorHom_id_left_toFun_append m T hx,
    swap_toFun_append c hx hy, map_smul, app_single, tensorHom_id_toFun_append T m hy hx,
    toFun_eq_sum T y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y' hy' => ?_
  rw [conc_single_single (length_eq_of_mem_Ix hx), conc_single_single (length_eq_of_mem_Ix hy'),
    app_single, swap_toFun_append c hx hy', smul_smul, smul_smul]
  by_cases hd : deg y = deg y'
  · rw [hd, mul_comm]
  · rw [T.eq_zero_of_deg_ne hd, zero_mul, mul_zero]

/-- The braiding is natural in its first argument. -/
theorem swap_naturality_left {l₁ l₂ : Word G k} (S : l₁ ⟶ l₂) (m : Word G k) :
    tensorHom S (𝟙 m) ≫ swap c l₂ m = swap c l₁ m ≫ tensorHom (𝟙 m) S := by
  apply hom_ext_row
  intro u hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hu
  rw [comp_toFun_eq_app, comp_toFun_eq_app, tensorHom_id_toFun_append S m hx hy,
    swap_toFun_append c hx hy, map_smul, app_single, tensorHom_id_left_toFun_append m S hy,
    toFun_eq_sum S x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  rw [conc_single_single (length_eq_of_mem_Ix hx'), conc_single_single (length_eq_of_mem_Ix hy),
    app_single, swap_toFun_append c hx' hy, smul_smul, smul_smul]
  by_cases hd : deg x = deg x'
  · rw [hd, mul_comm]
  · rw [S.eq_zero_of_deg_ne hd, zero_mul, mul_zero]

/-- The braiding of a word with a concatenation. -/
theorem swap_append_right_toFun (m l₁ l₂ : Word G k) :
    (swap c m (l₁.append l₂)).toFun =
      (tensorHom (swap c m l₁) (𝟙 l₂) ≫ eqToHom (Word.append_assoc _ _ _) ≫
        tensorHom (𝟙 l₁) (swap c m l₂)).toFun := by
  refine toFun_eq_of_row _ _ (Word.append_assoc _ _ _).symm (Word.append_assoc _ _ _) ?_
  intro u hu
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_Ix_append.1 hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hw
  rw [swap_toFun_append c hz hw, comp_toFun_eq_app, ← List.append_assoc z x y,
    tensorHom_id_toFun_append (swap c m l₁) l₂ (append_mem_Ix_append hz hx) hy,
    swap_toFun_append c hz hx,
    conc_smul_single_single _
      (length_eq_of_mem_Ix (l := (l₁.append m).letters) (append_mem_Ix_append hx hz)), map_smul,
    app_single, eqToHom_comp_toFun, List.append_assoc x z y,
    tensorHom_id_left_toFun_append _ _ hx, swap_toFun_append c hz hy,
    conc_single_smul_single _ (length_eq_of_mem_Ix hx), smul_smul, deg_append,
    c.map_add_right, List.append_assoc]

/-- The braiding of a concatenation with a word. -/
theorem swap_append_left_toFun (l₁ l₂ m : Word G k) :
    (swap c (l₁.append l₂) m).toFun =
      (tensorHom (𝟙 l₁) (swap c l₂ m) ≫ eqToHom (Word.append_assoc _ _ _).symm ≫
        tensorHom (swap c l₁ m) (𝟙 l₂)).toFun := by
  refine toFun_eq_of_row _ _ (Word.append_assoc _ _ _) (Word.append_assoc _ _ _).symm ?_
  intro u hu
  obtain ⟨w, hw, z, hz, rfl⟩ := mem_Ix_append.1 hu
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_Ix_append.1 hw
  rw [swap_toFun_append c hw hz, comp_toFun_eq_app, List.append_assoc x y z,
    tensorHom_id_left_toFun_append _ _ hx, swap_toFun_append c hy hz,
    conc_single_smul_single _ (length_eq_of_mem_Ix hx), map_smul, app_single,
    eqToHom_comp_toFun, ← List.append_assoc x z y,
    tensorHom_id_toFun_append (swap c l₁ m) l₂ (append_mem_Ix_append hx hz) hy,
    swap_toFun_append c hx hz,
    conc_smul_single_single _
      (length_eq_of_mem_Ix (l := (m.append l₁).letters) (append_mem_Ix_append hz hx)), smul_smul,
    deg_append, c.map_add_left, List.append_assoc, mul_comm]

/-- The braiding of a word with a concatenation, with the morphisms of the equalities of words
in the places of the associators of a strict 2-category. -/
theorem swap_append_right (m l₁ l₂ : Word G k) {X₀ X₄ : Word G k}
    (h₀ : m.append (l₁.append l₂) = X₀) (h₁ : X₀ = (m.append l₁).append l₂)
    (h₂ : (l₁.append m).append l₂ = l₁.append (m.append l₂))
    (h₃ : l₁.append (l₂.append m) = X₄) (h₄ : X₄ = (l₁.append l₂).append m) :
    swap c m (l₁.append l₂) =
      eqToHom h₀ ≫ eqToHom h₁ ≫ tensorHom (swap c m l₁) (𝟙 l₂) ≫ eqToHom h₂ ≫
        tensorHom (𝟙 l₁) (swap c m l₂) ≫ eqToHom h₃ ≫ eqToHom h₄ := by
  subst h₀ h₄
  apply hom_ext
  have key : (tensorHom (swap c m l₁) (𝟙 l₂) ≫ eqToHom h₂ ≫ tensorHom (𝟙 l₁) (swap c m l₂) ≫
      eqToHom h₃ ≫ eqToHom (rfl : _ = (l₁.append l₂).append m)).toFun =
      (tensorHom (swap c m l₁) (𝟙 l₂) ≫ eqToHom h₂ ≫ tensorHom (𝟙 l₁) (swap c m l₂)).toFun := by
    rw [eqToHom_refl, Category.comp_id, ← Category.assoc, ← Category.assoc, comp_eqToHom_toFun,
      Category.assoc]
  rw [eqToHom_comp_toFun, eqToHom_comp_toFun, key]
  exact swap_append_right_toFun c m l₁ l₂

/-- The braiding of a concatenation with a word, with the morphisms of the equalities of words
in the places of the associators of a strict 2-category. -/
theorem swap_append_left (l₁ l₂ m : Word G k) {X₀ X₄ : Word G k}
    (h₀ : (l₁.append l₂).append m = X₀) (h₁ : X₀ = l₁.append (l₂.append m))
    (h₂ : l₁.append (m.append l₂) = (l₁.append m).append l₂)
    (h₃ : (m.append l₁).append l₂ = X₄) (h₄ : X₄ = m.append (l₁.append l₂)) :
    swap c (l₁.append l₂) m =
      eqToHom h₀ ≫ eqToHom h₁ ≫ tensorHom (𝟙 l₁) (swap c l₂ m) ≫ eqToHom h₂ ≫
        tensorHom (swap c l₁ m) (𝟙 l₂) ≫ eqToHom h₃ ≫ eqToHom h₄ := by
  subst h₀ h₄
  apply hom_ext
  have key : (tensorHom (𝟙 l₁) (swap c l₂ m) ≫ eqToHom h₂ ≫ tensorHom (swap c l₁ m) (𝟙 l₂) ≫
      eqToHom h₃ ≫ eqToHom (rfl : _ = m.append (l₁.append l₂))).toFun =
      (tensorHom (𝟙 l₁) (swap c l₂ m) ≫ eqToHom h₂ ≫ tensorHom (swap c l₁ m) (𝟙 l₂)).toFun := by
    rw [eqToHom_refl, Category.comp_id, ← Category.assoc, ← Category.assoc, comp_eqToHom_toFun,
      Category.assoc]
  rw [eqToHom_comp_toFun, eqToHom_comp_toFun, key]
  exact swap_append_left_toFun c l₁ l₂ m

end GradedWords
