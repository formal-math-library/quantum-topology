import Canon.CategoryTheory.Bicategory.Semistrict.Spherical
import Canon.Lemmas.Bicategory.GradedWords.Pauli.Planar

/-!
# The pivotal structures of the words with two Pauli involutions

Every object is its own dual, the folds are empty words with identities and the cusps are
identities.  For a character `χ` of the group of objects this is a pivotal structure on the
monoidal planar pivotal 2-category.  Its 2-spherical traces of a 2-endomorphism of a 1-morphism
into `y` from `x` are both the trace of the matrix times `χ (x + y)` twice, so it is spherical,
and the object `x` has dimension `χ (x + x)` twice, which is `-1` for the odd classes when the
value of `χ` at the class `1` is a primitive eighth root of unity.

## Main definitions and results

* `GradedWords.Pauli.pivotal b χ`: the pivotal structure.
* `GradedWords.Pauli.mat_backTrace`, `GradedWords.Pauli.mat_frontTrace`: the 2-spherical traces.
* `GradedWords.Pauli.isSpherical`: it is spherical.
-/

universe u v

open CategoryTheory Bicategory

namespace GradedWords.Pauli

open SemistrictMonoidal

/-- A class plus itself is even and lies in the component `0`. -/
theorem signInt_add_self : ∀ d : ZMod 8 × ZMod 2, signInt (d + d) = 1 := by
  decide

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The empty word with identities, between two objects of the same parity and component. -/
abbrev plain {A X : Pauli G k} (h : sign k (X.as - A.as) = 1) : A ⟶ X where
  X := Word.nil
  fst := 𝟙 _
  snd := 𝟙 _
  fst_sq := Category.comp_id _
  snd_sq := Category.comp_id _
  comm := by rw [h, one_smul]

/-- The data of the empty word with identities. -/
theorem data_plain {A X : Pauli G k} (h : sign k (X.as - A.as) = 1) : data (plain h) = one :=
  rfl

variable (b : Bichar G k)

/-- The fold from the unit object to an object plus itself: the empty word. -/
def coev (A : Pauli G k) : (semistrict b).tensorUnit ⟶ (semistrict b).tensorObj A A :=
  plain (by
    change sign k (A.as + A.as - 0) = 1
    rw [sub_zero, sign, signInt_add_self, Int.cast_one])

/-- The fold from an object plus itself to the unit object: the empty word. -/
def ev (A : Pauli G k) : (semistrict b).tensorObj A A ⟶ (semistrict b).tensorUnit :=
  plain (by
    change sign k (0 - (A.as + A.as)) = 1
    rw [zero_sub, sign_neg, sign, signInt_add_self, Int.cast_one])

/-- The data of the fold from the unit object. -/
theorem data_coev (A : Pauli G k) : data (coev b A) = one :=
  rfl

/-- The data of the fold to the unit object. -/
theorem data_ev (A : Pauli G k) : data (ev b A) = one :=
  rfl

/-- The data of the snake. -/
theorem data_snake (A : Pauli G k) :
    data (snake (semistrict b) (fun A => A) (coev b) (ev b) A) = one := by
  simp only [snake, data_comp, data_eqToHom, data_tensorLeft, data_tensorRight, data_coev,
    data_ev, one_dmul]

/-- The data of the dual snake. -/
theorem data_dualSnake (A : Pauli G k) :
    data (dualSnake (semistrict b) (fun A => A) (coev b) (ev b) A) = one := by
  simp only [dualSnake, data_comp, data_eqToHom, data_tensorLeft, data_tensorRight, data_coev,
    data_ev, one_dmul]

/-- The right mate of a 1-morphism has its data. -/
theorem data_rightMate {A X : Pauli G k} (f : A ⟶ X) :
    data (rightMate (semistrict b) (fun A => A) (coev b) (ev b) f) = data f := by
  simp only [rightMate, data_comp, data_eqToHom, data_tensorLeft, data_tensorRight, data_coev,
    data_ev, one_dmul, dmul_one]

/-- The left mate of a 1-morphism has its data. -/
theorem data_leftMate {A X : Pauli G k} (f : A ⟶ X) :
    data (leftMate (semistrict b) (fun A => A) (coev b) (ev b) (fun _ => rfl) f) = data f := by
  simp only [leftMate, data_comp, data_eqToHom, data_tensorLeft, data_tensorRight, data_coev,
    data_ev, one_dmul, dmul_one]

/-- The letters of the fold from the unit object. -/
theorem letters_coev (A : Pauli G k) : letters (coev b A) = [] :=
  rfl

/-- The letters of the fold to the unit object. -/
theorem letters_ev (A : Pauli G k) : letters (ev b A) = [] :=
  rfl

/-- The letters of the snake. -/
theorem letters_snake (A : Pauli G k) :
    letters (snake (semistrict b) (fun A => A) (coev b) (ev b) A) = [] :=
  congrArg Prod.fst (data_snake b A)

/-- The letters of the dual snake. -/
theorem letters_dualSnake (A : Pauli G k) :
    letters (dualSnake (semistrict b) (fun A => A) (coev b) (ev b) A) = [] :=
  congrArg Prod.fst (data_dualSnake b A)

/-- The letters of the right mate of a 1-morphism. -/
theorem letters_rightMate {A X : Pauli G k} (f : A ⟶ X) :
    letters (rightMate (semistrict b) (fun A => A) (coev b) (ev b) f) = letters f :=
  congrArg Prod.fst (data_rightMate b f)

/-- The letters of the left mate of a 1-morphism. -/
theorem letters_leftMate {A X : Pauli G k} (f : A ⟶ X) :
    letters (leftMate (semistrict b) (fun A => A) (coev b) (ev b) (fun _ => rfl) f) = letters f :=
  congrArg Prod.fst (data_leftMate b f)

/-- The right mate of a 2-morphism has the matrix of the 2-morphism. -/
theorem mat_rightMateMap {A X : Pauli G k} {g h : A ⟶ X} (α : g ⟶ h) :
    mat (rightMateMap (semistrict b) (fun A => A) (coev b) (ev b) α) = mat α := by
  unfold rightMateMap rightMate
  simp only [mat_whiskerLeft, letters_eqToHom, List.length_nil, letters_tensorRight, letters_coev,
    letters_comp, letters_tensorLeft, letters_ev, List.append_nil,
    ↓mat_whiskerRight_of_letters_eq_nil, mat_tensorLeft, mat_tensorRight, kronMat_idMat_nil]

/-- The cusp `C`: an identity. -/
def cuspC (A : Pauli G k) : snake (semistrict b) (fun A => A) (coev b) (ev b) A ≅ 𝟙 A :=
  eqToIso (hom₁_ext ((data_snake b A).trans (data_id A).symm))

/-- The cusp `D`: an identity. -/
def cuspD (A : Pauli G k) : 𝟙 A ≅ dualSnake (semistrict b) (fun A => A) (coev b) (ev b) A :=
  eqToIso (hom₁_ext ((data_id A).trans (data_dualSnake b A).symm))

/-- The matrix of the cusp `C` is the identity matrix of the empty word. -/
theorem mat_cuspC_hom (A : Pauli G k) : mat (cuspC b A).hom = idMat (Ix []) := by
  rw [cuspC, eqToIso.hom, mat_eqToHom, letters_snake]

/-- The matrix of the inverse of the cusp `C` is the identity matrix of the empty word. -/
theorem mat_cuspC_inv (A : Pauli G k) : mat (cuspC b A).inv = idMat (Ix []) := by
  rw [cuspC, eqToIso.inv, mat_eqToHom, letters_id]

/-- The matrix of the cusp `D` is the identity matrix of the empty word. -/
theorem mat_cuspD_hom (A : Pauli G k) : mat (cuspD b A).hom = idMat (Ix []) := by
  rw [cuspD, eqToIso.hom, mat_eqToHom, letters_id]

variable (χ : AddChar (ZMod 8 × ZMod 2) k)

/-- The letters of the chosen adjoint. -/
theorem letters_planarMonoidal_dual {A X : Pauli G k} (f : A ⟶ X) :
    letters ((planarMonoidal χ b).dual f) = dualLetters (letters f) :=
  rfl

/-- The data of the chosen adjoint. -/
theorem data_planarMonoidal_dual {A X : Pauli G k} (f : A ⟶ X) :
    data ((planarMonoidal χ b).dual f) = ddual (data f) :=
  rfl

/-- The matrix of the chosen unit. -/
theorem mat_planarMonoidal_adj_unit {A X : Pauli G k} (f : A ⟶ X) :
    mat ((planarMonoidal χ b).adj f).unit = χ (X.as - A.as) • cupMat (letters f) :=
  rfl

/-- The matrix of the chosen counit. -/
theorem mat_planarMonoidal_adj_counit {A X : Pauli G k} (f : A ⟶ X) :
    mat ((planarMonoidal χ b).adj f).counit = χ (-(X.as - A.as)) • capMat (letters f) :=
  rfl

/-- The matrix of the mate of a 2-morphism under the chosen adjunctions is the transpose. -/
theorem mat_planarMonoidal_conjugateEquiv {A X : Pauli G k} {f g : A ⟶ X} (α : f ⟶ g)
    (u w : List (G × ℕ)) :
    mat (conjugateEquiv ((planarMonoidal χ b).adj g) ((planarMonoidal χ b).adj f) α) u w =
      mat α (dualIx w) (dualIx u) :=
  mat_conjugateEquiv χ α u w

/-- Taking the chosen adjoint twice keeps the data. -/
theorem data_planarMonoidal_dual_dual {A X : Pauli G k} (f : A ⟶ X) :
    data ((planarMonoidal χ b).dual ((planarMonoidal χ b).dual f)) = data f :=
  ddual_ddual f

/-- The data of the chosen adjoint of the left mate are those of the chosen adjoint. -/
theorem data_dual_leftMate {A X : Pauli G k} (f : A ⟶ X) :
    data ((planarMonoidal χ b).dual
      (leftMate (semistrict b) (fun A => A) (coev b) (ev b) (fun _ => rfl) f)) =
      data ((planarMonoidal χ b).dual f) :=
  congrArg ddual (data_leftMate b f)

/-- Every 1-morphism has a right-over twist. -/
theorem exists_isRightOverTwist {A X : Pauli G k} (f : A ⟶ X) :
    ∃ θ, IsRightOverTwist (semistrict b) (fun A => A) (coev b) (ev b) (fun _ => rfl)
      (planarMonoidal χ b) (cuspC b) (cuspD b) f θ := by
  refine ⟨_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals
    apply hom₁_ext
    simp only [data_comp, data_id, data_eqToHom, data_tensorLeft, data_tensorRight,
      data_planarMonoidal_dual_dual, data_dual_leftMate, data_snake, data_dualSnake,
      data_rightMate, data_leftMate, data_coev, data_ev, one_dmul, dmul_one, dmul_dmul_one,
      dmul_assoc]

/-- The rows of the right-over twist: the basis vector of a multi-index is multiplied by the
value of the bicharacter at its degree, twice. -/
theorem mat_of_isRightOverTwist {A X : Pauli G k} (f : A ⟶ X)
    {θ : leftMate (semistrict b) (fun A => A) (coev b) (ev b) (fun _ => rfl) f ⟶
      rightMate (semistrict b) (fun A => A) (coev b) (ev b) f}
    (h : IsRightOverTwist (semistrict b) (fun A => A) (coev b) (ev b) (fun _ => rfl)
      (planarMonoidal χ b) (cuspC b) (cuspD b) f θ) (p : ↥(Ix (Word.letters f.X))) :
    mat θ ↑p = b (deg (p : List (G × ℕ))) (deg (p : List (G × ℕ))) •
      (Pi.single (p : List (G × ℕ)) 1 : List (G × ℕ) → k) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, rfl⟩ := h
  simp only [↓mat_eqToHom_comp, mat_comp, letters_comp, letters_dualSnake, letters_leftMate,
    List.nil_append, mat_whiskerRight, letters_id, List.length_nil, mat_cuspD_hom,
    kronMat_idMat_nil, letters_rightMate, letters_planarMonoidal_dual, dualLetters_dualLetters,
    List.append_assoc, List.length_append, length_dualLetters, mat_rightMateMap,
    mat_planarMonoidal_adj_unit, letters_snake, mat_whiskerLeft, mat_cuspC_inv, letters_eqToHom,
    letters_tensorRight, letters_tensorLeft, letters_coev, letters_ev, List.append_nil,
    mat_tensorRight, mat_interchange_inv, swapInvMat_nil_left,
    ↓mat_whiskerRight_of_letters_eq_nil, mat_interchange_hom, ↓mat_comp_eqToHom,
    mat_planarMonoidal_adj_counit, mulMat_row, rowMap_mulMat, kronMat_smul_left]
  simp only [letters, Finset.coe_mem, idMat_row, rowMap_single, kronMat_apply, List.take_zero,
    cupMat_dual_row, map_sum, List.drop_zero, LinearMap.sum_apply, List.length_append,
    length_dualIx_coe, length_coe_Ix, conc_single_single, List.append_assoc,
    dualIx_coe_append_mem_Ix_append, coe_append_mem_Ix_append, take_dualIx_coe_append_add,
    take_coe_append, take_dualIx_coe_append, dualIx_coe_mem_Ix_dualLetters, drop_dualIx_coe_append,
    drop_dualIx_coe_append_add, drop_coe_append, swapMat_row, map_smul, capMat_row, conc_ite_left,
    List.length_nil, List.nil_append, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Pi.smul_apply, smul_smul]
  rw [mul_left_comm, char_mul_char_neg, mul_one]

/-- The matrix of the right-over twist: the diagonal matrix of the values of the bicharacter. -/
theorem mat_of_isRightOverTwist_apply {A X : Pauli G k} (f : A ⟶ X)
    {θ : leftMate (semistrict b) (fun A => A) (coev b) (ev b) (fun _ => rfl) f ⟶
      rightMate (semistrict b) (fun A => A) (coev b) (ev b) f}
    (h : IsRightOverTwist (semistrict b) (fun A => A) (coev b) (ev b) (fun _ => rfl)
      (planarMonoidal χ b) (cuspC b) (cuspD b) f θ) (p q : List (G × ℕ)) :
    mat θ p q = if p ∈ Ix (letters f) ∧ q = p then b (deg p) (deg p) else 0 := by
  by_cases hp : p ∈ Ix (letters f)
  · have h' := congrFun (mat_of_isRightOverTwist b χ f h ⟨p, hp⟩) q
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h'
    rw [h']
    simp only [hp, true_and]
  · rw [mat, GradedWords.Hom.eq_zero_of_not_mem_left _ (show p ∉ Ix (letters _) by
      rwa [letters_leftMate]), if_neg]
    exact fun h' => hp h'.1

/-- The pivotal structure: the dual of an object is the object, the folds are empty words with
identities and the cusps are identities. -/
def pivotal : Pivotal (planarMonoidal χ b) where
  dualObj A := A
  coev := coev b
  ev := ev b
  cuspC := cuspC b
  cuspD := cuspD b
  swallowtail_ev A := by
    refine ⟨hom₁_ext ?_, hom₁_ext ?_, hom₁_ext ?_, hom₁_ext ?_, ?_⟩
    iterate 4
      simp only [data_comp, data_id, data_eqToHom, data_tensorLeft, data_tensorRight, data_snake,
        data_dualSnake, data_coev, data_ev, one_dmul]
    apply hom₂_ext_row
    simp only [letters_coev, letters_ev, ↓mat_eqToHom_comp, mat_comp, letters_comp,
      letters_tensorLeft, letters_dualSnake, List.append_nil, mat_whiskerRight,
      letters_id, List.length_nil, mat_tensorLeft, mat_cuspD_hom, kronMat_idMat_nil,
      letters_eqToHom, letters_tensorRight, mat_whiskerLeft,
      ↓mat_whiskerRight_of_letters_eq_nil, mat_interchange_hom, swapMat_nil_right,
      ↓mat_comp_eqToHom, letters_snake, mat_tensorRight, mat_cuspC_hom, mulMat_row,
      rowMap_mulMat, mat_id]
    simp only [forall_mem_Ix_nil]
    simp only [mem_Ix_nil, idMat_row, rowMap_single]
  swallowtail_coev A := by
    refine ⟨hom₁_ext ?_, hom₁_ext ?_, hom₁_ext ?_, hom₁_ext ?_, ?_⟩
    iterate 4
      simp only [data_comp, data_id, data_eqToHom, data_tensorLeft, data_tensorRight, data_snake,
        data_dualSnake, data_coev, data_ev, one_dmul]
    apply hom₂_ext_row
    simp only [letters_coev, letters_ev, ↓mat_eqToHom_comp, mat_comp, letters_comp,
      letters_tensorRight, letters_dualSnake, List.append_nil, mat_whiskerLeft,
      List.length_nil, mat_tensorRight, mat_cuspD_hom, kronMat_idMat_nil, letters_eqToHom,
      letters_tensorLeft, ↓mat_whiskerRight_of_letters_eq_nil, mat_interchange_hom,
      swapMat_nil_right, ↓mat_comp_eqToHom, mat_tensorLeft, mat_cuspC_hom, mulMat_row,
      rowMap_mulMat, mat_id]
    simp only [forall_mem_Ix_nil]
    simp only [mem_Ix_nil, idMat_row, rowMap_single]
  dualObj_unit := rfl
  dualObj_tensorObj A X := Pauli.ext (add_comm A.as X.as)
  coev_unit := hom₁_ext (by rw [data_coev, data_eqToHom])
  ev_unit := hom₁_ext (by rw [data_ev, data_eqToHom])
  coev_tensorObj A X := hom₁_ext (by
    simp only [data_comp, data_eqToHom, data_tensorLeft, data_tensorRight, data_coev, one_dmul])
  ev_tensorObj A X := hom₁_ext (by
    simp only [data_comp, data_eqToHom, data_tensorLeft, data_tensorRight, data_ev, one_dmul])
  cuspC_unit := ⟨hom₁_ext ((data_snake b _).trans (data_id _).symm), rfl⟩
  cuspD_unit := ⟨hom₁_ext ((data_id _).trans (data_dualSnake b _).symm), rfl⟩
  cuspC_tensorObj A X := by
    refine ⟨hom₁_ext ?_, hom₁_ext ?_, hom₁_ext ?_, ?_⟩
    iterate 3
      simp only [data_comp, data_id, data_eqToHom, data_tensorLeft, data_tensorRight, data_snake,
        data_coev, data_ev, one_dmul]
    apply hom₂_ext_row
    simp only [letters_snake, mat_cuspC_hom, ↓mat_eqToHom_comp, mat_comp, letters_comp,
      letters_eqToHom, letters_tensorLeft, letters_coev, letters_ev, List.append_nil,
      letters_tensorRight, mat_whiskerLeft, List.length_nil,
      ↓mat_whiskerRight_of_letters_eq_nil, mat_tensorLeft, mat_tensorRight,
      mat_interchange_hom, swapMat_nil_right, kronMat_idMat_nil, letters_id,
      ↓mat_comp_eqToHom, mulMat_row, rowMap_mulMat]
    simp only [forall_mem_Ix_nil]
    simp only [mem_Ix_nil, idMat_row, rowMap_single]
  cuspD_tensorObj A X := by
    refine ⟨hom₁_ext ?_, hom₁_ext ?_, hom₁_ext ?_, ?_⟩
    iterate 3
      simp only [data_comp, data_id, data_eqToHom, data_tensorLeft, data_tensorRight, data_dualSnake,
        data_coev, data_ev, one_dmul]
    apply hom₂_ext_row
    simp only [letters_comp, letters_eqToHom, letters_id, List.append_nil, mat_whiskerLeft,
      List.length_nil, ↓mat_whiskerRight_of_letters_eq_nil, mat_cuspD_hom, kronMat_idMat_nil,
      ↓mat_eqToHom_comp, mat_comp, letters_tensorRight, letters_dualSnake,
      letters_tensorLeft, mat_whiskerRight, mat_tensorRight, mat_tensorLeft,
      ↓mat_comp_eqToHom, letters_coev, letters_ev, mat_interchange_hom, swapMat_nil_right,
      mulMat_row, rowMap_mulMat]
    simp only [forall_mem_Ix_nil]
    simp only [mem_Ix_nil, idMat_row, rowMap_single]
  dualObj_dualObj _ := rfl
  dual_ev A := hom₁_ext (by
    rw [data_planarMonoidal_dual, data_comp, data_eqToHom, data_ev, data_coev, one_dmul,
      ddual_one A])
  mate_cuspD A := by
    refine ⟨hom₁_ext ?_, hom₁_ext ?_, ?_⟩
    iterate 2
      simp only [data_planarMonoidal_dual, data_id, data_snake, data_dualSnake, ddual_one A]
    apply hom₂_ext
    funext u v
    rw [mat_planarMonoidal_conjugateEquiv, mat_eqToHom_comp, mat_comp_eqToHom,
      mat_cuspC_hom, mat_cuspD_hom, idMat_nil_dualIx]
  twist_eq {A X} f := by
    obtain ⟨θ, hθ⟩ := exists_isRightOverTwist b χ f
    obtain ⟨θ', hθ'⟩ := exists_isRightOverTwist b χ ((planarMonoidal χ b).dual f)
    refine ⟨θ, θ', hom₁_ext ?_, hom₁_ext ?_, hθ, hθ', ?_⟩
    · simp only [data_planarMonoidal_dual, data_leftMate, data_rightMate, ddual_ddual]
    · simp only [data_planarMonoidal_dual, data_leftMate, data_rightMate, ddual_ddual]
    · apply hom₂_ext
      funext u v
      rw [mat_eqToHom_comp, mat_comp_eqToHom, mat_planarMonoidal_conjugateEquiv,
        mat_of_isRightOverTwist_apply b χ f hθ, mat_of_isRightOverTwist_apply b χ _ hθ',
        letters_planarMonoidal_dual]
      by_cases huv : v = u
      · subst huv
        rw [deg_dualIx, Bichar.map_neg_neg]
        exact if_congr (and_congr (dualIx_mem_Ix_dual_iff (l := f.X)).symm (iff_of_true rfl rfl))
          rfl rfl
      · rw [if_neg fun h => huv h.2, if_neg fun h => huv (dualIx_injective h.2).symm]

/-- The back 2-spherical trace: the trace of the matrix times `χ (A + X)` twice. -/
theorem mat_backTrace {A X : Pauli G k} {f : A ⟶ X} (α : f ⟶ f) :
    mat ((pivotal b χ).backTrace α) [] =
      (χ (A.as + X.as) * χ (A.as + X.as) * ∑ p ∈ Ix (letters f), mat α p p) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  have h := mat_rightTrace χ (((semistrict b).tensorRight X).map α ▷ ev b X)
  rw [mat_whiskerRight_of_letters_eq_nil _ _ (letters_ev b X), mat_tensorRight, letters_comp,
    letters_tensorRight, letters_ev, List.append_nil] at h
  refine h.trans ?_
  change (χ (A.as + X.as - 0) * χ (A.as + X.as - 0) * _) • _ = _
  rw [sub_zero]

/-- The front 2-spherical trace: the trace of the matrix times `χ (A + X)` twice. -/
theorem mat_frontTrace {A X : Pauli G k} {f : A ⟶ X} (α : f ⟶ f) :
    mat ((pivotal b χ).frontTrace α) [] =
      (χ (A.as + X.as) * χ (A.as + X.as) * ∑ p ∈ Ix (letters f), mat α p p) •
        (Pi.single [] 1 : List (G × ℕ) → k) := by
  have he : letters ((pivotal b χ).evDual X) = [] := by
    rw [Pivotal.evDual, letters_comp]
    exact (congrArg₂ (· ++ ·) (letters_eqToHom _) (letters_ev b X))
  have h := mat_rightTrace χ
    (((semistrict b).tensorLeft ((pivotal b χ).dualObj X)).map α ▷ (pivotal b χ).evDual X)
  rw [mat_whiskerRight_of_letters_eq_nil _ ((pivotal b χ).evDual X) he, mat_tensorLeft,
    letters_comp, letters_tensorLeft, he, List.append_nil] at h
  refine h.trans ?_
  change (χ (X.as + A.as - 0) * χ (X.as + A.as - 0) * _) • _ = _
  rw [sub_zero, add_comm X.as A.as]

/-- The pivotal structures are spherical. -/
theorem isSpherical : (pivotal b χ).IsSpherical := fun A α => by
  apply hom₂_ext_row
  intro p hp
  obtain rfl : p = [] := mem_Ix_nil.1 hp
  rw [mat_frontTrace, mat_backTrace]

end GradedWords.Pauli
