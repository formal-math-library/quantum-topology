import Canon.CategoryTheory.Bicategory.Semistrict.PlanarPivotal
import Canon.Lemmas.Bicategory.GradedWords.Pauli.Semistrict
import Canon.Lemmas.Bicategory.GradedWords.Pivotal
import Mathlib.Algebra.Group.AddChar

/-!
# The planar pivotal structures of the words with two Pauli involutions

The dual of a 1-morphism is the dual word with the transposed involutions.  The coevaluation and
the evaluation of a word commute with an involution and its transpose, so, multiplied by
`χ (y - x)` and by its inverse for a character `χ` of the group of objects, they are the unit and
the counit of an adjunction of a 1-morphism from `x` to `y` and its dual.  These adjunctions form
a monoidal planar pivotal structure, whose right planar trace of a 2-endomorphism of a 1-morphism
from `x` to `y` is the trace of its matrix times `χ (x - y)` twice.

## Main definitions and results

* `GradedWords.transpose S`: the transpose of a morphism of words.
* `GradedWords.Pauli.adjunction χ V`: the adjunction of a 1-morphism and its dual.
* `GradedWords.Pauli.planarMonoidal b χ`: the monoidal planar pivotal structure.
* `GradedWords.Pauli.mat_rightTrace`: the right planar trace.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords

section Transpose

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  {l l' l'' m m' : Word G k}

/-- The transpose of a morphism of words, between the dual words in the other direction. -/
def transpose (S : l ⟶ l') : l'.dual ⟶ l.dual where
  toFun y z := S.toFun (dualIx z) (dualIx y)
  supp y z h := by
    obtain ⟨h₁, h₂, h₃⟩ := S.supp _ _ h
    refine ⟨?_, ?_, ?_⟩
    · have := dualIx_mem_Ix_dual h₂
      rwa [dualIx_dualIx] at this
    · have := dualIx_mem_Ix_dual h₁
      rwa [dualIx_dualIx] at this
    · rw [deg_dualIx, deg_dualIx, neg_inj] at h₃
      exact h₃.symm

/-- The entries of a transpose. -/
theorem transpose_toFun (S : l ⟶ l') (y z : List (G × ℕ)) :
    (transpose S).toFun y z = S.toFun (dualIx z) (dualIx y) :=
  rfl

/-- The transpose of an identity is an identity. -/
theorem transpose_id (l : Word G k) : transpose (𝟙 l) = 𝟙 l.dual := by
  apply hom_ext
  funext y z
  rw [transpose_toFun, id_toFun, id_toFun]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h, hz⟩
    obtain rfl := dualIx_injective h
    exact ⟨rfl, by simpa using dualIx_mem_Ix_dual hz⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨rfl, dualIx_mem_Ix_of_mem_dual hy⟩

/-- The transpose of a composite is the composite of the transposes in the other order. -/
theorem transpose_comp (S : l ⟶ l') (T : l' ⟶ l'') :
    transpose (S ≫ T) = transpose T ≫ transpose S := by
  apply hom_ext
  funext y z
  rw [transpose_toFun, comp_toFun, comp_toFun, sum_Ix_dual]
  exact Finset.sum_congr rfl fun x _ => by
    rw [transpose_toFun, transpose_toFun, dualIx_dualIx, mul_comm]

/-- The transpose commutes with multiplication by scalars. -/
theorem transpose_smul (r : k) (S : l ⟶ l') : transpose (r • S) = r • transpose S :=
  rfl

/-- The transpose of a Kronecker product is that of the transposes in the other order. -/
theorem transpose_tensorHom_toFun (S : l ⟶ l') (T : m ⟶ m') :
    (transpose (tensorHom S T)).toFun = (tensorHom (transpose T) (transpose S)).toFun := by
  refine toFun_eq_of_valid _ _ (Word.dual_append _ _) (Word.dual_append _ _) ?_
  intro y hy z hz
  rw [Word.dual_append, Word.letters_append] at hy hz
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := mem_Ix_append.1 hy
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := mem_Ix_append.1 hz
  rw [transpose_toFun, dualIx_append, dualIx_append,
    tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix (dualIx_mem_Ix_of_mem_dual hz₂))
      (length_eq_of_mem_Ix (dualIx_mem_Ix_of_mem_dual hy₂)),
    tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hy₁) (length_eq_of_mem_Ix hz₁),
    transpose_toFun, transpose_toFun, mul_comm]

/-- A morphism slides along the coevaluation to its transpose. -/
theorem cup_comp_tensorHom (S : l ⟶ l) :
    cup l ≫ tensorHom S (𝟙 l.dual) = cup l ≫ tensorHom (𝟙 l) (transpose S) := by
  apply hom_ext_valid
  intro u hu v hv
  obtain rfl : u = [] := mem_Ix_nil.1 hu
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_Ix_append.1 hv
  have hq' := dualIx_mem_Ix_of_mem_dual hq
  rw [comp_toFun_eq_app, comp_toFun_eq_app, cup_toFun_nil, map_sum, map_sum, Finset.sum_apply,
    Finset.sum_apply]
  have e₁ : ∀ x ∈ Ix l.letters,
      app (tensorHom S (𝟙 l.dual)) (Pi.single (x ++ dualIx x) 1) (p ++ q) =
        if x = dualIx q then S.toFun (dualIx q) p else 0 := fun x hx => by
    rw [app_single, tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx)
      (length_eq_of_mem_Ix hp), id_toFun]
    by_cases h : x = dualIx q
    · subst h
      rw [if_pos rfl, dualIx_dualIx, if_pos ⟨rfl, hq⟩, mul_one]
    · rw [if_neg h, if_neg fun h' => h (by rw [← h'.1, dualIx_dualIx]), mul_zero]
  have e₂ : ∀ x ∈ Ix l.letters,
      app (tensorHom (𝟙 l) (transpose S)) (Pi.single (x ++ dualIx x) 1) (p ++ q) =
        if x = p then S.toFun (dualIx q) p else 0 := fun x hx => by
    rw [app_single, tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hx)
      (length_eq_of_mem_Ix hp), id_toFun, transpose_toFun, dualIx_dualIx]
    by_cases h : x = p
    · subst h
      rw [if_pos rfl, if_pos ⟨rfl, hx⟩, one_mul]
    · rw [if_neg h, if_neg fun h' => h h'.1, zero_mul]
  rw [Finset.sum_congr rfl e₁, Finset.sum_congr rfl e₂, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos hq', if_pos hp]

/-- A morphism slides along the evaluation to its transpose. -/
theorem tensorHom_comp_cap (S : l ⟶ l) :
    tensorHom (transpose S) (𝟙 l) ≫ cap l = tensorHom (𝟙 l.dual) S ≫ cap l := by
  apply hom_ext_valid
  intro u hu v hv
  obtain rfl : v = [] := mem_Ix_nil.1 hv
  obtain ⟨q, hq, x, hx, rfl⟩ := mem_Ix_append.1 hu
  rw [comp_toFun, comp_toFun, Word.letters_append, sum_Ix_append, sum_Ix_append]
  have e₁ : ∀ q' ∈ Ix l.dual.letters, ∀ x' ∈ Ix l.letters,
      (cap l).toFun (q' ++ x') [] = if q' = dualIx x' then 1 else 0 := fun q' hq' x' hx' => by
    rw [cap_toFun_append hq' hx']
    split_ifs <;> simp
  have hL : ∀ q' ∈ Ix l.dual.letters, (∑ x' ∈ Ix l.letters,
      (tensorHom (transpose S) (𝟙 l)).toFun (q ++ x) (q' ++ x') * (cap l).toFun (q' ++ x') []) =
      if q' = dualIx x then S.toFun x (dualIx q) else 0 := fun q' hq' => by
    rw [Finset.sum_eq_single x]
    · rw [e₁ q' hq' x hx, tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hq)
        (length_eq_of_mem_Ix hq'), transpose_toFun, id_toFun, if_pos ⟨rfl, hx⟩, mul_one]
      by_cases h : q' = dualIx x
      · subst h
        rw [if_pos rfl, if_pos rfl, mul_one, dualIx_dualIx]
      · rw [if_neg h, if_neg h, mul_zero]
    · intro x' _ hne
      rw [tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hq) (length_eq_of_mem_Ix hq'),
        id_toFun, if_neg fun h => hne h.1.symm, mul_zero, zero_mul]
    · exact fun h => absurd hx h
  have hR : ∀ q' ∈ Ix l.dual.letters, (∑ x' ∈ Ix l.letters,
      (tensorHom (𝟙 l.dual) S).toFun (q ++ x) (q' ++ x') * (cap l).toFun (q' ++ x') []) =
      if q' = q then S.toFun x (dualIx q) else 0 := fun q' hq' => by
    by_cases h : q' = q
    · subst h
      rw [if_pos rfl, Finset.sum_eq_single (dualIx q')]
      · rw [e₁ q' hq' _ (dualIx_mem_Ix_of_mem_dual hq'), if_pos (dualIx_dualIx q').symm,
          tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hq) (length_eq_of_mem_Ix hq'),
          id_toFun, if_pos ⟨rfl, hq⟩, one_mul, mul_one]
      · intro x' hx' hne
        rw [e₁ q' hq' x' hx', if_neg fun h => hne (by rw [h, dualIx_dualIx]), mul_zero]
      · exact fun h => absurd (dualIx_mem_Ix_of_mem_dual hq') h
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun x' _ => by
        rw [tensorHom_toFun_append _ _ _ _ (length_eq_of_mem_Ix hq) (length_eq_of_mem_Ix hq'),
          id_toFun, if_neg fun h' => h h'.1.symm, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (dualIx_mem_Ix_dual hx), if_pos hq]

/-- The coevaluation is invariant under an involution and its transpose. -/
theorem cup_comp_tensorHom_transpose {S : l ⟶ l} (hS : S ≫ S = 𝟙 l) :
    cup l ≫ tensorHom S (transpose S) = cup l := by
  have h : tensorHom S (transpose S) = tensorHom (𝟙 l) (transpose S) ≫ tensorHom S (𝟙 l.dual) := by
    rw [tensorHom_comp, Category.id_comp, Category.comp_id]
  rw [h, ← Category.assoc, ← cup_comp_tensorHom, Category.assoc, tensorHom_comp, hS,
    Category.comp_id, tensorHom_id_id]
  exact Category.comp_id _

/-- The evaluation is invariant under an involution and its transpose. -/
theorem tensorHom_transpose_comp_cap {S : l ⟶ l} (hS : S ≫ S = 𝟙 l) :
    tensorHom (transpose S) S ≫ cap l = cap l := by
  have h : tensorHom (transpose S) S = tensorHom (𝟙 l.dual) S ≫ tensorHom (transpose S) (𝟙 l) := by
    rw [tensorHom_comp, Category.id_comp, Category.comp_id]
  rw [h, Category.assoc, tensorHom_comp_cap, ← Category.assoc, tensorHom_comp, hS,
    Category.comp_id, tensorHom_id_id]
  exact Category.id_comp _

end Transpose

namespace Pauli

/-- The sign of the opposite difference is the same. -/
theorem signInt_neg : ∀ d : ZMod 8 × ZMod 2, signInt (-d) = signInt d := by
  decide

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The scalars of opposite differences are equal. -/
theorem sign_neg (d : ZMod 8 × ZMod 2) : sign k (-d) = sign k d :=
  congrArg (fun n : ℤ => (n : k)) (signInt_neg d)

/-- The dual 1-morphism: the dual word with the transposed involutions. -/
abbrev dual {x y : Pauli G k} (V : x ⟶ y) : y ⟶ x where
  X := V.X.dual
  fst := transpose V.fst
  snd := transpose V.snd
  fst_sq := by rw [← transpose_comp, V.fst_sq, transpose_id]
  snd_sq := by rw [← transpose_comp, V.snd_sq, transpose_id]
  comm := by
    rw [← transpose_comp, ← transpose_comp, InvolutionPair.comm_symm, transpose_smul,
      ← neg_sub y.as x.as, sign_neg]

/-- The data of the dual. -/
def ddual (a : Data G k) : Data G k :=
  (dualLetters a.1, fun y z => a.2.1 (dualIx z) (dualIx y),
    fun y z => a.2.2 (dualIx z) (dualIx y))

variable {x y z : Pauli G k}

/-- The data of a dual 1-morphism. -/
theorem data_dual (V : x ⟶ y) : data (dual V) = ddual (data V) :=
  rfl

/-- The dual of a composite. -/
theorem dual_comp (V : x ⟶ y) (W : y ⟶ z) : dual (V ≫ W) = dual W ≫ dual V :=
  hom₁_ext (Prod.ext (Word.dual_append V.X W.X)
    (Prod.ext (transpose_tensorHom_toFun V.fst W.fst) (transpose_tensorHom_toFun V.snd W.snd)))

/-- Taking the dual twice gives the 1-morphism back. -/
theorem dual_dual (V : x ⟶ y) : dual (dual V) = V := by
  refine hom₁_ext (Prod.ext (Word.dual_dual V.X) (Prod.ext ?_ ?_)) <;>
  · funext p q
    simp [data, transpose_toFun]

/-- The data of the double dual. -/
theorem ddual_ddual (V : x ⟶ y) : ddual (ddual (data V)) = data V :=
  congrArg data (dual_dual V)

/-- The dual of an identity. -/
theorem dual_id (x : Pauli G k) : dual (𝟙 x) = 𝟙 x :=
  hom₁_ext (Prod.ext rfl (Prod.ext (congrArg GradedWords.Hom.toFun (transpose_id _))
    (congrArg GradedWords.Hom.toFun (transpose_id _))))

/-- Being `1` is preserved by the dual of data. -/
theorem ddual_one (x : Pauli G k) : ddual (one : Data G k) = one :=
  congrArg data (dual_id x)

variable (χ : AddChar (ZMod 8 × ZMod 2) k)

/-- A value of the character times its value at the negative is one. -/
theorem char_mul_char_neg (d : ZMod 8 × ZMod 2) : χ d * χ (-d) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- The adjunction of a 1-morphism from `x` to `y` and its dual: the coevaluation times
`χ (y - x)` and the evaluation times the inverse. -/
def adjunction (V : x ⟶ y) : Bicategory.Adjunction V (dual V) where
  unit := ⟨χ (y.as - x.as) • cup V.X,
    by
      change 𝟙 (Word.nil : Word G k) ≫ _ = (χ (y.as - x.as) • cup V.X) ≫
        tensorHom V.fst (transpose V.fst)
      rw [Linear.smul_comp, cup_comp_tensorHom_transpose V.fst_sq, Category.id_comp],
    by
      change 𝟙 (Word.nil : Word G k) ≫ _ = (χ (y.as - x.as) • cup V.X) ≫
        tensorHom V.snd (transpose V.snd)
      rw [Linear.smul_comp, cup_comp_tensorHom_transpose V.snd_sq, Category.id_comp]⟩
  counit := ⟨χ (-(y.as - x.as)) • cap V.X,
    by
      change tensorHom (transpose V.fst) V.fst ≫ (χ (-(y.as - x.as)) • cap V.X) =
        _ ≫ 𝟙 (Word.nil : Word G k)
      rw [Linear.comp_smul, tensorHom_transpose_comp_cap V.fst_sq, Category.comp_id],
    by
      change tensorHom (transpose V.snd) V.snd ≫ (χ (-(y.as - x.as)) • cap V.X) =
        _ ≫ 𝟙 (Word.nil : Word G k)
      rw [Linear.comp_smul, tensorHom_transpose_comp_cap V.snd_sq, Category.comp_id]⟩
  left_triangle := by
    apply hom₂_ext
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.assoc_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id, Category.comp_id]
    refine congrArg GradedWords.Hom.toFun (Eq.trans ?_ (cup_whiskerRight_comp_whiskerLeft_cap V.X))
    change MonoidalCategory.whiskerRight (χ (y.as - x.as) • cup V.X) V.X ≫
      (MonoidalCategory.associator V.X V.X.dual V.X).hom ≫
        MonoidalCategory.whiskerLeft V.X (χ (-(y.as - x.as)) • cap V.X) = _
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, smul_smul, char_mul_char_neg, one_smul]
  right_triangle := by
    apply hom₂_ext
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.assoc'_iso,
      BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.refl_iso, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, whiskerRight_comp, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id, Iso.symm_hom]
    refine congrArg GradedWords.Hom.toFun (Eq.trans ?_ (whiskerLeft_cup_comp_cap_whiskerRight V.X))
    change MonoidalCategory.whiskerLeft V.X.dual (χ (y.as - x.as) • cup V.X) ≫
      (MonoidalCategory.associator V.X.dual V.X V.X.dual).inv ≫
        MonoidalCategory.whiskerRight (χ (-(y.as - x.as)) • cap V.X) V.X.dual = _
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, smul_smul, char_mul_char_neg, one_smul]

/-- The matrix of the unit. -/
theorem mat_adjunction_unit (V : x ⟶ y) :
    mat (adjunction χ V).unit = χ (y.as - x.as) • cupMat (letters V) :=
  rfl

/-- The matrix of the counit. -/
theorem mat_adjunction_counit (V : x ⟶ y) :
    mat (adjunction χ V).counit = χ (-(y.as - x.as)) • capMat (letters V) :=
  rfl

/-- The letters of a dual. -/
theorem letters_dual (V : x ⟶ y) : letters (dual V) = dualLetters (letters V) :=
  rfl

omit [DecidableEq G] [AddCommGroup G] in
/-- The product with a multiple of a matrix on the left. -/
theorem mulMat_smul_left (s : Finset (List (G × ℕ))) (r : k)
    (F H : List (G × ℕ) → List (G × ℕ) → k) : mulMat s (r • F) H = r • mulMat s F H :=
  funext fun u => (rowMap s H).map_smul r (F u)

omit [DecidableEq G] [AddCommGroup G] in
/-- The product with a multiple of a matrix on the right. -/
theorem mulMat_smul_right (s : Finset (List (G × ℕ))) (r : k)
    (F H : List (G × ℕ) → List (G × ℕ) → k) : mulMat s F (r • H) = r • mulMat s F H := by
  funext u w
  simp only [mulMat, rowMap_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq G] [AddCommGroup G] in
/-- The Kronecker product with a multiple of a matrix on the left. -/
theorem kronMat_smul_left (n n' : ℕ) (r : k) (F H : List (G × ℕ) → List (G × ℕ) → k) :
    kronMat n n' (r • F) H = r • kronMat n n' F H := by
  funext u
  simp only [kronMat, Pi.smul_apply, map_smul, LinearMap.smul_apply]

omit [DecidableEq G] [AddCommGroup G] in
/-- The Kronecker product with a multiple of a matrix on the right. -/
theorem kronMat_smul_right (n n' : ℕ) (r : k) (F H : List (G × ℕ) → List (G × ℕ) → k) :
    kronMat n n' F (r • H) = r • kronMat n n' F H := by
  funext u
  simp only [kronMat, Pi.smul_apply, map_smul]

/-- The mate of a 2-morphism has the transposed matrix. -/
theorem mat_conjugateEquiv {f g : x ⟶ y} (α : f ⟶ g) (u w : List (G × ℕ)) :
    mat (conjugateEquiv (adjunction χ g) (adjunction χ f) α) u w =
      mat α (dualIx w) (dualIx u) := by
  have h := toFun_conjugateEquiv_apply (a := MonoidalSingleObj.star (Word G k))
    (b := MonoidalSingleObj.star (Word G k)) (f := (f.X : Word G k)) (g := (g.X : Word G k))
    (InvolutionPair.Hom.hom (C := Word G k) α) u w
  refine Eq.trans (congrFun (congrFun ?_ u) w) h
  rw [conjugateEquiv_apply', conjugateEquiv_apply']
  simp only [Strict.rightUnitor_eqToIso, eqToIso.inv, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, eqToIso.hom]
  simp only [mat_comp, mat_whiskerLeft, mat_whiskerRight, mat_eqToHom, mat_adjunction_unit,
    mat_adjunction_counit, kronMat_smul_left, kronMat_smul_right, mulMat_smul_left,
    mulMat_smul_right, smul_smul, char_mul_char_neg, mul_comm (χ (-(y.as - x.as))), one_smul,
    letters_comp, letters_dual, letters_id]
  simp only [toFun_vcomp, toFun_whiskerLeft, GradedWords.toFun_whiskerRight, toFun_eqToHom₂,
    toFun_adjunction_unit, toFun_adjunction_counit, GradedWords.letters_comp,
    GradedWords.letters_id, GradedWords.letters_dual]
  rfl

/-- The planar pivotal structure of a character `χ`. -/
def planar : Bicategory.PlanarPivotal (Pauli G k) where
  dual V := dual V
  adj V := adjunction χ V
  dual_id x := dual_id x
  dual_comp f g := dual_comp f g
  unit_id a := by
    apply hom₂_ext_row
    simp only [Bicategory.Adjunction.id]
    simp only [Strict.rightUnitor_eqToIso, eqToIso.inv]
    simp only [letters_id, mat_comp_eqToHom, mat_adjunction_unit, mat_eqToHom]
    simp only [forall_mem_Ix_nil]
    simp only [sub_self, AddChar.map_zero_eq_one, one_smul, cupMat_nil_row, mem_Ix_nil, idMat_row]
  counit_id a := by
    apply hom₂_ext_row
    simp only [Bicategory.Adjunction.id]
    simp only [Category.comp_id, Strict.rightUnitor_eqToIso, eqToIso.hom]
    simp only [letters_id, mat_eqToHom_comp, mat_adjunction_counit, mat_eqToHom,
      letters_comp, List.append_nil]
    simp only [forall_mem_Ix_nil]
    simp only [sub_self, neg_zero, AddChar.map_zero_eq_one, one_smul, capMat_nil_row, mem_Ix_nil,
      idMat_row]
  unit_comp {a b c} f g := by
    apply hom₂_ext_row
    simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit]
    simp only [bicategoricalComp, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.left'_iso, BicategoricalCoherence.refl_iso, Strict.leftUnitor_eqToIso,
      whiskerLeftIso_hom, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, eqToIso.inv, Category.id_comp,
      whiskerLeft_eqToHom, BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.assoc_iso,
      Strict.associator_eqToIso, BicategoricalCoherence.whiskerRight_iso, eqToIso.hom,
      whiskerRightIso_hom, id_whiskerRight, Category.comp_id, eqToHom_trans]
    simp only [letters_id, ↓mat_comp_eqToHom, mat_adjunction_unit, letters_comp, mat_comp,
      letters_dual, ↓mat_eqToHom_comp, mat_whiskerLeft, mat_whiskerRight, List.length_nil,
      List.length_append, length_dualLetters, mulMat_row, kronMat_smul_left, kronMat_smul_right,
      Pi.smul_apply]
    simp only [forall_mem_Ix_nil]
    rw [show letters f = Word.letters f.X from rfl, show letters g = Word.letters g.X from rfl,
      cupMat_append_row]
    simp only [cupMat_row, map_smul, map_sum, coe_append_mem_Ix_append, Pi.smul_apply,
      Finset.smul_sum, smul_smul, ← AddChar.map_add_eq_mul,
      dualIx_coe_mem_Ix_dualLetters, rowMap_single, kronMat_apply, take_coe_append,
      Finset.coe_mem, idMat_row, drop_coe_append, List.take_zero, List.drop_zero,
      LinearMap.sum_apply, List.length_append, length_coe_Ix,
      length_dualIx_coe, conc_single_single, List.append_assoc, sub_add_sub_cancel']
  counit_comp {a b c} f g := by
    apply hom₂_ext_row
    simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
    simp only [Category.assoc, bicategoricalComp, BicategoricalCoherence.assoc_iso,
      Strict.associator_eqToIso, BicategoricalCoherence.whiskerLeft_iso,
      BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.whiskerRight_iso,
      BicategoricalCoherence.refl_iso, Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Iso.symm_hom, eqToIso.inv,
      Category.id_comp, whiskerLeft_eqToHom, eqToHom_trans, BicategoricalCoherence.left_iso,
      Strict.leftUnitor_eqToIso, Category.comp_id]
    simp only [letters_comp, letters_dual, ↓mat_eqToHom_comp, mat_adjunction_counit,
      mat_comp, letters_id, List.nil_append, mat_whiskerLeft, length_dualLetters,
      mat_whiskerRight, List.length_append, List.length_nil, mulMat_row, kronMat_smul_left,
      kronMat_smul_right, Pi.smul_apply]
    simp only [show letters f = Word.letters f.X from rfl,
      show letters g = Word.letters g.X from rfl]
    simp only [forall_mem_Ix_append]
    simp only [forall_mem_Ix]
    refine Ix_dualLetters_rec fun b => Ix_dualLetters_rec fun a => ?_
    intro a' b'
    simp only [capMat_append_row, ite_and, kronMat_apply, take_dualIx_coe_append,
      dualIx_coe_mem_Ix_dualLetters, idMat_row, drop_dualIx_coe_append, take_dualIx_coe_append_add,
      take_coe_append, capMat_row, drop_dualIx_coe_append_add, drop_coe_append, Finset.coe_mem,
      conc_ite_left, List.length_nil, conc_single_single, List.nil_append, conc_ite_right,
      length_dualIx_coe, rowMap_ite, dualIx_coe_append_mem_Ix_append, rowMap_single, map_smul,
      smul_ite, smul_zero, Pi.smul_apply, smul_smul,
      ← AddChar.map_add_eq_mul, ← neg_add, sub_add_sub_cancel']
  dual_dual f := dual_dual f
  mate_eq {a b f g} α := by
    rw [Equiv.eq_symm_apply]
    apply hom₂_ext
    funext u w
    rw [mat_eqToHom_comp, mat_comp_eqToHom, mat_conjugateEquiv, mat_conjugateEquiv,
      dualIx_dualIx, dualIx_dualIx]

variable (b : Bichar G k)

/-- The monoidal planar pivotal structure of a character `χ`. -/
def planarMonoidal : (semistrict b).PlanarPivotal where
  toPlanarPivotal := planar χ
  dual_tensorLeft _ _ _ _ := hom₁_ext rfl
  dual_tensorRight _ _ _ _ := hom₁_ext rfl
  unit_tensorLeft := by
    intro A X Y f
    apply hom₂_ext
    rw [mat_comp_eqToHom, mat_eqToHom_comp, mat_comp_eqToHom]
    change (χ (A.as + Y.as - (A.as + X.as)) • cupMat (letters f) : List (G × ℕ) → List (G × ℕ) → k) =
      χ (Y.as - X.as) • cupMat (letters f)
    rw [add_sub_add_left_eq_sub]
  counit_tensorLeft := by
    intro A X Y f
    apply hom₂_ext
    rw [mat_eqToHom_comp, mat_eqToHom_comp, mat_comp_eqToHom]
    change (χ (-(A.as + Y.as - (A.as + X.as))) • capMat (letters f) : List (G × ℕ) → List (G × ℕ) → k) =
      χ (-(Y.as - X.as)) • capMat (letters f)
    rw [add_sub_add_left_eq_sub]
  unit_tensorRight := by
    intro A X Y f
    apply hom₂_ext
    rw [mat_comp_eqToHom, mat_eqToHom_comp, mat_comp_eqToHom]
    change (χ (Y.as + A.as - (X.as + A.as)) • cupMat (letters f) : List (G × ℕ) → List (G × ℕ) → k) =
      χ (Y.as - X.as) • cupMat (letters f)
    rw [add_sub_add_right_eq_sub]
  counit_tensorRight := by
    intro A X Y f
    apply hom₂_ext
    rw [mat_eqToHom_comp, mat_eqToHom_comp, mat_comp_eqToHom]
    change (χ (-(Y.as + A.as - (X.as + A.as))) • capMat (letters f) : List (G × ℕ) → List (G × ℕ) → k) =
      χ (-(Y.as - X.as)) • capMat (letters f)
    rw [add_sub_add_right_eq_sub]

/-- The right planar trace of a 2-endomorphism of a 1-morphism from `x` to `y`: the trace of
its matrix, times `χ (x - y)` twice. -/
theorem mat_rightTrace {f : x ⟶ y} (α : f ⟶ f) :
    mat ((planar χ).rightTrace α) [] =
      (χ (x.as - y.as) * χ (x.as - y.as) * ∑ p ∈ Ix (letters f), mat α p p) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  rw [PlanarPivotal.rightTrace, mat_comp, mat_eqToHom_comp, mat_comp, mat_whiskerLeft]
  simp only [letters_comp, planar, letters_dual, dualLetters_dualLetters, mat_adjunction_unit,
    length_dualLetters, mat_adjunction_counit, mulMat_row, Pi.smul_apply, map_smul,
    mulMat_smul_right, neg_sub]
  simp only [show letters f = Word.letters f.X from rfl]
  simp only [cupMat_dual_row, map_sum, dualIx_coe_append_mem_Ix_append, Finset.coe_mem,
    rowMap_single, mulMat_row, kronMat_apply, take_dualIx_coe_append, dualIx_coe_mem_Ix_dualLetters, idMat_row,
    drop_dualIx_coe_append, mat, toFun_coe_eq_sum (InvolutionPair.Hom.hom α), map_smul,
    length_dualIx_coe, conc_single_single, capMat_row, Pi.smul_apply, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.smul_sum, smul_smul]
  rw [← Finset.sum_smul, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
  exact congrArg (fun r => (χ (x.as - y.as) * χ (x.as - y.as) * r) •
      (Pi.single [] 1 : List (G × ℕ) → k))
    (Finset.sum_coe_sort (Ix f.X.letters) fun p => (InvolutionPair.Hom.hom α).toFun p p)

end Pauli

end GradedWords
