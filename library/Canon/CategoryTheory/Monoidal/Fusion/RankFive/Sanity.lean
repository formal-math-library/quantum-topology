import Canon.CategoryTheory.Monoidal.Fusion.RankFive

noncomputable section

namespace CategoryTheory.FusionRankFiveSanity

open MonoidalCategory FusionTable

universe w v u

variable (k : Type w) [Field k]

/-- A line of degree `as`. -/
structure Ln (G : Type) where
  /-- The degree. -/
  as : G

variable {G : Type}

/-- The scalars allowed from `X` to `Y`, zero unless the degrees agree. -/
def homSub (X Y : Ln G) : Submodule ℂ ℂ where
  carrier := {z | X.as ≠ Y.as → z = 0}
  add_mem' {a b} ha hb := by
    change X.as ≠ Y.as → a = 0 at ha
    change X.as ≠ Y.as → b = 0 at hb
    change X.as ≠ Y.as → a + b = 0
    intro h; rw [ha h, hb h, add_zero]
  zero_mem' := by change X.as ≠ Y.as → (0 : ℂ) = 0; exact fun _ => rfl
  smul_mem' c z hz := by
    change X.as ≠ Y.as → z = 0 at hz
    change X.as ≠ Y.as → c • z = 0
    intro h; rw [hz h, smul_zero]

/-- Composition multiplies scalars. -/
def lcomp {X Y Z : Ln G} (f : homSub X Y) (g : homSub Y Z) : homSub X Z :=
  ⟨f.1 * g.1, show X.as ≠ Z.as → f.1 * g.1 = 0 from fun h => by
    by_cases hXY : X.as = Y.as
    · rw [(g.2 : Y.as ≠ Z.as → g.1 = 0) (fun e => h (hXY.trans e)), mul_zero]
    · rw [(f.2 : X.as ≠ Y.as → f.1 = 0) hXY, zero_mul]⟩

/-- Graded lines form a category. -/
instance category : Category (Ln G) where
  Hom X Y := homSub X Y
  id X := ⟨1, show X.as ≠ X.as → (1 : ℂ) = 0 from fun h => (h rfl).elim⟩
  comp := lcomp
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism. -/
def v {X Y : Ln G} (f : X ⟶ Y) : ℂ := Subtype.val (f : homSub X Y)

theorem hom_ext {X Y : Ln G} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

theorem v_eq_zero {X Y : Ln G} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  ((f : homSub X Y).2 : X.as ≠ Y.as → v f = 0) h

/-- The morphism with scalar `z` between lines of equal degree. -/
def ofEq {X Y : Ln G} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y :=
  ⟨z, show X.as ≠ Y.as → z = 0 from fun h' => (h' h).elim⟩

/-- The morphism with scalar `z`, given that `z = 0` across degrees. -/
def mk {X Y : Ln G} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : X ⟶ Y := ⟨z, hz⟩

@[simp] theorem v_mk {X Y : Ln G} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : v (mk z hz) = z := rfl
@[simp] theorem v_id (X : Ln G) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : Ln G} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

theorem deg_cases {X Y : Ln G} (f : X ⟶ Y) : X = Y ∨ v f = 0 := by
  by_cases h : X.as = Y.as
  · exact Or.inl (congrArg Ln.mk h)
  · exact Or.inr (v_eq_zero f h)

theorem as_eq_of_iso {X Y : Ln G} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have h1 : v e.hom * v e.inv = 1 := congrArg v e.hom_inv_id
  rw [v_eq_zero e.hom h, zero_mul] at h1
  exact zero_ne_one h1

/-- Graded lines are preadditive. -/
instance preadditive : Preadditive (Ln G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := hom_ext (add_mul (v f) (v f') (v g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (v f) (v g) (v g'))

/-- Graded lines are `ℂ`-linear. -/
instance linear : Linear ℂ (Ln G) where
  homModule X Y := inferInstanceAs (Module ℂ (homSub X Y))
  smul_comp _ _ _ c f g := hom_ext (mul_assoc c (v f) (v g))
  comp_smul _ _ _ f c g := hom_ext (mul_left_comm (v f) c (v g))

/-- The isomorphism with scalar `1` between lines of equal degree. -/
def isoOfEq {X Y : Ln G} (h : X.as = Y.as) : X ≅ Y :=
  ⟨ofEq h 1, ofEq h.symm 1, hom_ext (mul_one 1), hom_ext (mul_one 1)⟩

/-- Every line is simple. -/
instance simple (X : Ln G) : Simple X where
  mono_isIso_iff_nonzero f _ := by
    constructor
    · intro _ h0
      have h1 : v f * v (inv f) = 1 := congrArg v (IsIso.hom_inv_id f)
      have h2 : v f = 0 := by rw [h0]; rfl
      rw [h2, zero_mul] at h1
      exact zero_ne_one h1
    · intro h0
      have hv : v f ≠ 0 := fun h => h0 (hom_ext h)
      have hd := not_not.1 (fun hd => hv (v_eq_zero f hd))
      exact ⟨⟨ofEq hd.symm (v f)⁻¹, hom_ext (mul_inv_cancel₀ hv), hom_ext (inv_mul_cancel₀ hv)⟩⟩

theorem out_as (g : G) :
    (_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (⟨g⟩ : Ln G)).out.as = g := by
  have h : Nonempty ((_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (⟨g⟩ : Ln G)).out ≅ ⟨g⟩) :=
    _root_.Quotient.mk_out (s := isIsomorphicSetoid (Ln G)) _
  exact as_eq_of_iso h.some

/-- Simple classes of graded lines are the degrees. -/
def simpleClassEquiv : G ≃ SimpleClass (Ln G) where
  toFun g := ⟨_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) ⟨g⟩, simple _⟩
  invFun i := i.1.out.as
  left_inv g := out_as g
  right_inv i := Subtype.ext (_root_.Quotient.out_eq (s := isIsomorphicSetoid (Ln G)) i.1)

theorem cls_out_as (g : G) : (simpleClassEquiv g).1.out.as = g := out_as g

theorem finrank_hom_ln [DecidableEq G] (X Y : Ln G) :
    Module.finrank ℂ (X ⟶ Y) = if X.as = Y.as then 1 else 0 := by
  by_cases h : X.as = Y.as
  · rw [if_pos h]
    let e : (X ⟶ Y) ≃ₗ[ℂ] ℂ :=
      { toFun := v
        invFun := fun z => ofEq h z
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, Module.finrank_self]
  · rw [if_neg h]
    have : Subsingleton (X ⟶ Y) :=
      ⟨fun f g => hom_ext ((v_eq_zero f h).trans (v_eq_zero g h).symm)⟩
    exact Module.finrank_zero_of_subsingleton

variable [AddCommGroup G]

/-- The tensor product adds degrees and multiplies scalars. -/
instance monoidalStruct : MonoidalCategoryStruct (Ln G) where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (X.as + ·) e)))
  whiskerRight f Y := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (· + Y.as) e)))
  tensorHom f g := mk (v f * v g) (fun h => by
    rcases deg_cases f with rfl | hf
    · rw [v_eq_zero g (fun e => h (congrArg (_ + ·) e)), mul_zero]
    · rw [hf, zero_mul])
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

@[simp] theorem tensorObj_as (X Y : Ln G) : (X ⊗ Y).as = X.as + Y.as := rfl
@[simp] theorem v_whiskerLeft (X : Ln G) {Y Z : Ln G} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : Ln G} (f : X ⟶ Y) (Z : Ln G) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : Ln G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : Ln G) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : Ln G) : v (α_ X Y Z).inv = 1 := rfl
@[simp] theorem v_leftUnitor_hom (X : Ln G) : v (λ_ X).hom = 1 := rfl
@[simp] theorem v_leftUnitor_inv (X : Ln G) : v (λ_ X).inv = 1 := rfl
@[simp] theorem v_rightUnitor_hom (X : Ln G) : v (ρ_ X).hom = 1 := rfl
@[simp] theorem v_rightUnitor_inv (X : Ln G) : v (ρ_ X).inv = 1 := rfl

/-- Graded lines form a monoidal category. -/
instance monoidal : MonoidalCategory (Ln G) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- The fusion matrix of `a` in graded lines, `(N_a)_{c,b} = δ_{c, a+b}`. -/
theorem fusionMatrix_ln [DecidableEq G] (a b c : G) :
    fusionMatrix ℂ (simpleClassEquiv a) (simpleClassEquiv c) (simpleClassEquiv b) =
      if c = a + b then 1 else 0 := by
  show fusionCoeff ℂ _ _ _ = _
  simp only [fusionCoeff, finrank_hom_ln, tensorObj_as, cls_out_as]

open scoped Classical in
/-- The fusion matrix of the unit label of graded lines is the identity matrix. -/
theorem fusionMatrix_zero_ln : fusionMatrix ℂ (simpleClassEquiv (0 : G)) = 1 := by
  ext l j
  obtain ⟨c, rfl⟩ := simpleClassEquiv.surjective l
  obtain ⟨b, rfl⟩ := simpleClassEquiv.surjective j
  rw [fusionMatrix_ln]
  by_cases h : c = b
  · subst h
    rw [if_pos (zero_add c).symm, Matrix.one_apply_eq]
  · rw [if_neg fun h' => h (h'.trans (zero_add b)),
      Matrix.one_apply_ne (simpleClassEquiv.injective.ne h)]

/-- Reindexing both sides by an equivalence is injective. -/
theorem submatrix_equiv_inj {α β : Type*} (e : α ≃ β) {X Y : Matrix β β ℕ} :
    X.submatrix e e = Y.submatrix e e ↔ X = Y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := congrArg (fun M => M.submatrix e.symm e.symm) h
  simpa [Matrix.submatrix_submatrix] using h'

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Characterisation: a category with a fusion table of rank `r` has rank `r`. -/
theorem rank_eq_of_hasFusionTable {r : ℕ} {N : Fin r → Matrix (Fin r) (Fin r) ℕ}
    (h : HasFusionTable k C N) : SimpleClass.rank C = r := by
  obtain ⟨e, -⟩ := h
  rw [SimpleClass.rank, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Characterisation: two fusion tables of one category are relabellings of each other. -/
theorem relabel_of_hasFusionTable {r : ℕ} {A B : Fin r → Matrix (Fin r) (Fin r) ℕ}
    (hA : HasFusionTable k C A) (hB : HasFusionTable k C B) :
    ∃ σ : Fin r ≃ Fin r, ∀ a, A a = (B (σ a)).submatrix σ σ := by
  obtain ⟨e₁, h₁⟩ := hA
  obtain ⟨e₂, h₂⟩ := hB
  refine ⟨e₁.symm.trans e₂, fun a => ?_⟩
  have h := (h₁ (e₁.symm a)).symm.trans (h₂ (e₁.symm a))
  ext x y
  have hxy := congr_fun (congr_fun h (e₁.symm x)) (e₁.symm y)
  simpa [Matrix.submatrix_apply] using hxy

end General

/-- Test (inhabitant): `Vec_{ℤ/5}` (graded lines over `Fin 5`) has the table of `SU(5)₁`. -/
theorem hasFusionTable_ln_cyclicFive : HasFusionTable ℂ (Ln (Fin 5)) cyclicFive := by
  refine ⟨simpleClassEquiv.symm, fun i => ?_⟩
  obtain ⟨a, rfl⟩ := simpleClassEquiv.surjective i
  ext l j
  obtain ⟨c, rfl⟩ := simpleClassEquiv.surjective l
  obtain ⟨b, rfl⟩ := simpleClassEquiv.surjective j
  rw [fusionMatrix_ln]
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

open scoped Classical in
/-- `Vec` (its one-line model `Ln Unit`) has the `1 × 1` table `N₀ = 1` and no other. -/
theorem hasFusionTable_vec_iff {r : ℕ} (N : Fin r → Matrix (Fin r) (Fin r) ℕ) :
    HasFusionTable ℂ (Ln Unit) N ↔ r = 1 ∧ ∀ a, N a = 1 := by
  have hunit : ∀ i : SimpleClass (Ln Unit), fusionMatrix ℂ i = 1 := fun i => by
    obtain ⟨g, rfl⟩ := simpleClassEquiv.surjective i
    obtain rfl : g = 0 := Subsingleton.elim _ _
    exact fusionMatrix_zero_ln
  constructor
  · intro h
    refine ⟨?_, fun a => ?_⟩
    · rw [← rank_eq_of_hasFusionTable ℂ h, SimpleClass.rank,
        ← Nat.card_congr (simpleClassEquiv (G := Unit)), Nat.card_unique]
    · obtain ⟨e, he⟩ := h
      have h1 := he (e.symm a)
      rw [hunit, Equiv.apply_symm_apply, ← Matrix.submatrix_one_equiv e] at h1
      exact ((submatrix_equiv_inj e).1 h1).symm
  · rintro ⟨rfl, hN⟩
    refine ⟨simpleClassEquiv.symm.trans (Equiv.ofUnique Unit (Fin 1)), fun i => ?_⟩
    rw [hunit, hN, Matrix.submatrix_one_equiv]

/-- The truncated Clebsch–Gordan rule at four entries: `V₁ ⊗ V₁ ∋ V₂` at level 4;
`V₆ ∉ V₃ ⊗ V₃` at level 4 (truncation `i + j + l ≤ 2k`); `V₁ ∉ V₁ ⊗ V₁` (parity); `V₁ ∉ V₃ ⊗ V₁`
(triangle). -/
theorem su2_values :
    su2 4 1 1 2 = 1 ∧ su2 4 3 3 6 = 0 ∧ su2 4 1 1 1 = 0 ∧ su2 4 3 1 1 = 0 ∧ su2 9 4 4 8 = 1 := by
  decide

/-- The fusion matrix of `V₁` in `SU(2)₄` (a tridiagonal path matrix). -/
theorem su2Four_one :
    su2Four 1 = !![0, 1, 0, 0, 0; 1, 0, 1, 0, 0; 0, 1, 0, 1, 0; 0, 0, 1, 0, 1; 0, 0, 0, 1, 0] := by
  decide +kernel

/-- The fusion matrices of the labels `2` and `8` of `SU(2)₉` (here `1` and `4`). -/
theorem su2NineEven_one_four :
    su2NineEven 1 = !![0, 1, 0, 0, 0; 1, 1, 1, 0, 0; 0, 1, 1, 1, 0; 0, 0, 1, 1, 1; 0, 0, 0, 1, 1] ∧
      su2NineEven 4 =
        !![0, 0, 0, 0, 1; 0, 0, 0, 1, 1; 0, 0, 1, 1, 0; 0, 1, 1, 0, 0; 1, 1, 0, 0, 0] := by
  decide +kernel

/-- The fusion matrix of `1 ∈ ℤ/5`, `(N₁)_{l,j} = δ_{l, 1 + j}` (a cyclic shift down). -/
theorem cyclicFive_one :
    cyclicFive 1 =
      !![0, 0, 0, 0, 1; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0] := by
  decide +kernel

/-- In `SU(3)₄/ℤ₃`, `N^1_{1,1} = 2` and `N₃ N₄ = N₃ N₃ᵀ` is the printed product. -/
theorem su3FourAdjoint_three_mul_four :
    su3FourAdjoint 1 1 1 = 2 ∧ su3FourAdjoint 3 * su3FourAdjoint 4 =
      !![1, 1, 0, 0, 0; 1, 3, 1, 1, 1; 0, 1, 2, 1, 1; 0, 1, 1, 2, 0; 0, 1, 1, 0, 2] := by
  decide +kernel

/-- `SU(2)₄` is a fusion rule: `N₀ = 1`, `N^l_{i,j} = N^l_{j,i}` for every `l`, and
`N_i N_j = Σ_l N^l_{i,j} N_l` (associativity). -/
theorem su2Four_fusionRule :
    su2Four 0 = 1 ∧ (∀ i j : Fin 5, (fun l => su2Four i l j) = fun l => su2Four j l i) ∧
      ∀ i j : Fin 5, su2Four i * su2Four j = ∑ l, su2Four i l j • su2Four l := by
  decide +kernel

/-- `SU(2)₉/ℤ₂` is a fusion rule (unit, commutativity, associativity). -/
theorem su2NineEven_fusionRule :
    su2NineEven 0 = 1 ∧ (∀ i j : Fin 5, (fun l => su2NineEven i l j) = fun l => su2NineEven j l i) ∧
      ∀ i j : Fin 5, su2NineEven i * su2NineEven j = ∑ l, su2NineEven i l j • su2NineEven l := by
  decide +kernel

/-- `SU(5)₁` is a fusion rule (unit, commutativity, associativity). -/
theorem cyclicFive_fusionRule :
    cyclicFive 0 = 1 ∧ (∀ i j : Fin 5, (fun l => cyclicFive i l j) = fun l => cyclicFive j l i) ∧
      ∀ i j : Fin 5, cyclicFive i * cyclicFive j = ∑ l, cyclicFive i l j • cyclicFive l := by
  decide +kernel

/-- `SU(3)₄/ℤ₃` is a fusion rule (unit, commutativity, associativity). -/
theorem su3FourAdjoint_fusionRule :
    su3FourAdjoint 0 = 1 ∧
      (∀ i j : Fin 5, (fun l => su3FourAdjoint i l j) = fun l => su3FourAdjoint j l i) ∧
      ∀ i j : Fin 5,
        su3FourAdjoint i * su3FourAdjoint j = ∑ l, su3FourAdjoint i l j • su3FourAdjoint l := by
  decide +kernel

/-- The numbers of invertible labels (`N_i N_iᵀ = 1`) are `2, 1, 5, 1`; every matrix of
`SU(2)₉/ℤ₂` is symmetric, and `N₃` of `SU(3)₄/ℤ₃` is not. -/
theorem invertible_counts :
    (Finset.univ.filter fun i => su2Four i * (su2Four i).transpose = 1).card = 2 ∧
      (Finset.univ.filter fun i => su2NineEven i * (su2NineEven i).transpose = 1).card = 1 ∧
      (Finset.univ.filter fun i => cyclicFive i * (cyclicFive i).transpose = 1).card = 5 ∧
      (Finset.univ.filter fun i => su3FourAdjoint i * (su3FourAdjoint i).transpose = 1).card =
        1 ∧
      (∀ i, (su2NineEven i).transpose = su2NineEven i) ∧
      (su3FourAdjoint 3).transpose ≠ su3FourAdjoint 3 := by
  decide +kernel

/-- Characterisation: a relabelling preserves the number of invertible labels. -/
theorem card_invertible_eq {r : ℕ} {A B : Fin r → Matrix (Fin r) (Fin r) ℕ} (σ : Fin r ≃ Fin r)
    (h : ∀ a, A a = (B (σ a)).submatrix σ σ) :
    (Finset.univ.filter fun a => A a * (A a).transpose = 1).card =
      (Finset.univ.filter fun b => B b * (B b).transpose = 1).card := by
  refine Finset.card_equiv σ fun a => ?_
  rw [Finset.mem_filter, Finset.mem_filter, h a, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv]
  have h1 := submatrix_equiv_inj σ (X := B (σ a) * (B (σ a)).transpose) (Y := 1)
  rw [Matrix.submatrix_one_equiv] at h1
  simp only [Finset.mem_univ, true_and, h1]

/-- Non-instance: no category has two of the four rank-5 tables (they are pairwise not
relabellings of each other). -/
theorem not_two_tables {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] :
    ¬ (HasFusionTable k C su2Four ∧ HasFusionTable k C su2NineEven) ∧
      ¬ (HasFusionTable k C su2Four ∧ HasFusionTable k C cyclicFive) ∧
      ¬ (HasFusionTable k C su2Four ∧ HasFusionTable k C su3FourAdjoint) ∧
      ¬ (HasFusionTable k C su2NineEven ∧ HasFusionTable k C cyclicFive) ∧
      ¬ (HasFusionTable k C su2NineEven ∧ HasFusionTable k C su3FourAdjoint) ∧
      ¬ (HasFusionTable k C cyclicFive ∧ HasFusionTable k C su3FourAdjoint) := by
  obtain ⟨c₁, c₂, c₃, c₄, hs, hn⟩ := invertible_counts
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_,
    fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨σ, hσ⟩ := relabel_of_hasFusionTable k h h'
    exact absurd (c₁.symm.trans ((card_invertible_eq σ hσ).trans c₂)) (by decide)
  · obtain ⟨σ, hσ⟩ := relabel_of_hasFusionTable k h h'
    exact absurd (c₁.symm.trans ((card_invertible_eq σ hσ).trans c₃)) (by decide)
  · obtain ⟨σ, hσ⟩ := relabel_of_hasFusionTable k h h'
    exact absurd (c₁.symm.trans ((card_invertible_eq σ hσ).trans c₄)) (by decide)
  · obtain ⟨σ, hσ⟩ := relabel_of_hasFusionTable k h h'
    exact absurd (c₂.symm.trans ((card_invertible_eq σ hσ).trans c₃)) (by decide)
  · obtain ⟨σ, hσ⟩ := relabel_of_hasFusionTable k h' h
    apply hn
    rw [hσ 3, Matrix.transpose_submatrix, hs (σ 3)]
  · obtain ⟨σ, hσ⟩ := relabel_of_hasFusionTable k h h'
    exact absurd (c₃.symm.trans ((card_invertible_eq σ hσ).trans c₄)) (by decide)

end CategoryTheory.FusionRankFiveSanity
