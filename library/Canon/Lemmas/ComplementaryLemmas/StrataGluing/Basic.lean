import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.Data.Finset.Max

/-!
# Gluing t-structures along strata

Let `D` be a triangulated category stratified by categories `S w`, `w` in a partial order `Λ` whose
lower sets are finite: every object lives on finitely many strata, and `i_v^* j_{w*} = 0` unless
`v ≤ w`. If every `S w` has a t-structure, then the objects `F` with `i_w^* F ≤ 0` for all `w` and
those with `i_w^! F ≥ 0` for all `w` are the two halves of a t-structure on `D`.

The proof is that of Beilinson, Bernstein and Deligne (Théorème 1.4.10), one stratum at a time.
-/

open CategoryTheory Limits Pretriangulated Triangulated ZeroObject

namespace ComplementaryLemmas

/-- Functors between a triangulated category `D` and the categories `S w` of its strata: `i_w^*` and
`i_w^!` from `D`, `j_{w!}` and `j_{w*}` to `D`. -/
structure StrataGluing {Λ : Type*} [PartialOrder Λ] (D : Type*) [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (S : Λ → Type*) [∀ w, Category* (S w)] [∀ w, Preadditive (S w)] [∀ w, HasZeroObject (S w)]
    [∀ w, HasShift (S w) ℤ] [∀ w (n : ℤ), (shiftFunctor (S w) n).Additive]
    [∀ w, Pretriangulated (S w)] where
  /-- `i_w^*`. -/
  iStar (w : Λ) : D ⥤ S w
  /-- `i_w^!`. -/
  iShriek (w : Λ) : D ⥤ S w
  /-- `j_{w!}`. -/
  jShriek (w : Λ) : S w ⥤ D
  /-- `j_{w*}`. -/
  jStar (w : Λ) : S w ⥤ D
  /-- `i_w^*` commutes with the shifts. -/
  [iStar_commShift (w : Λ) : (iStar w).CommShift ℤ]
  /-- `i_w^!` commutes with the shifts. -/
  [iShriek_commShift (w : Λ) : (iShriek w).CommShift ℤ]
  /-- `i_w^*` is triangulated. -/
  [iStar_isTriangulated (w : Λ) : (iStar w).IsTriangulated]
  /-- `i_w^!` is triangulated. -/
  [iShriek_isTriangulated (w : Λ) : (iShriek w).IsTriangulated]
  /-- `i_w^* ⊣ j_{w*}`. -/
  adjStar (w : Λ) : iStar w ⊣ jStar w
  /-- `j_{w!} ⊣ i_w^!`. -/
  adjShriek (w : Λ) : jShriek w ⊣ iShriek w
  /-- `j_{w*}` is fully faithful. -/
  isIso_counit (w : Λ) : IsIso (adjStar w).counit
  /-- `j_{w!}` is fully faithful. -/
  isIso_unit (w : Λ) : IsIso (adjShriek w).unit
  /-- `i_w^* j_{w!} X ≅ X`. -/
  nonempty_iso_iStar (w : Λ) (X : S w) : Nonempty ((iStar w).obj ((jShriek w).obj X) ≅ X)
  /-- `i_w^! j_{w*} X ≅ X`. -/
  nonempty_iso_iShriek (w : Λ) (X : S w) : Nonempty ((iShriek w).obj ((jStar w).obj X) ≅ X)
  /-- `i_v^* j_{w!} = 0` for `v ≠ w`. -/
  isZero_iStar_jShriek {v w : Λ} (h : v ≠ w) (X : S w) :
    IsZero ((iStar v).obj ((jShriek w).obj X))
  /-- `i_v^* j_{w*} = 0` unless `v ≤ w`. -/
  isZero_iStar_jStar {v w : Λ} (h : ¬ v ≤ w) (X : S w) : IsZero ((iStar v).obj ((jStar w).obj X))
  /-- An object with `i_w^* F = 0` for every `w` is zero. -/
  isZero_of_forall (F : D) (h : ∀ w, IsZero ((iStar w).obj F)) : IsZero F
  /-- Every object lives on finitely many strata. -/
  finite_support (F : D) : {w | ¬ IsZero ((iStar w).obj F)}.Finite
  /-- Below every stratum there are finitely many strata. -/
  finite_Iic (w : Λ) : (Set.Iic w).Finite

namespace StrataGluing

attribute [local instance] iStar_commShift iShriek_commShift iStar_isTriangulated
  iShriek_isTriangulated isIso_counit isIso_unit

variable {Λ : Type*} [PartialOrder Λ] {D : Type*} [Category* D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {S : Λ → Type*} [∀ w, Category* (S w)] [∀ w, Preadditive (S w)] [∀ w, HasZeroObject (S w)]
  [∀ w, HasShift (S w) ℤ] [∀ w (n : ℤ), (shiftFunctor (S w) n).Additive]
  [∀ w, Pretriangulated (S w)] (M : StrataGluing D S)

/-- `i_v^! j_{w*} = 0` for `v ≠ w`. -/
theorem isZero_iShriek_jStar {v w : Λ} (h : v ≠ w) (X : S w) :
    IsZero ((M.iShriek v).obj ((M.jStar w).obj X)) := by
  rw [IsZero.iff_id_eq_zero]
  refine ((M.adjShriek v).homEquiv _ _).symm.injective ?_
  refine ((M.adjStar w).homEquiv _ _).symm.injective ?_
  exact (M.isZero_iStar_jShriek h.symm _).eq_of_src _ _

/-- `F` lives on the strata in `Z`. -/
def SupportedOn (F : D) (Z : Finset Λ) : Prop :=
  ∀ v, v ∉ Z → IsZero ((M.iStar v).obj F)

variable {M}

/-- An object that lives on no stratum is zero. -/
theorem SupportedOn.isZero {F : D} (hF : M.SupportedOn F ∅) : IsZero F :=
  M.isZero_of_forall F fun v ↦ hF v (Finset.notMem_empty v)

/-- The cocone `F'` of `F ⟶ j_{w*} i_w^* F` has `i_w^* F' = 0`. -/
theorem isZero_iStar_cocone {w : Λ} {F F' : D} {f : F' ⟶ F}
    {h : (M.jStar w).obj ((M.iStar w).obj F) ⟶ F'⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f ((M.adjStar w).unit.app F) h ∈ distTriang D) :
    IsZero ((M.iStar w).obj F') := by
  have h₁ : IsIso ((M.iStar w).map ((M.adjStar w).unit.app F) ≫
      (M.adjStar w).counit.app ((M.iStar w).obj F)) := by
    rw [(M.adjStar w).left_triangle_components F]
    exact IsIso.id _
  have : IsIso ((M.iStar w).map ((M.adjStar w).unit.app F)) :=
    IsIso.of_isIso_comp_right _ ((M.adjStar w).counit.app ((M.iStar w).obj F))
  exact Triangle.isZero₁_of_isIso₂ _ ((M.iStar w).map_distinguished _ hT) this

variable (M)

/-- A finite lower set without one of its maximal elements is a lower set. -/
theorem isLowerSet_erase [DecidableEq Λ] {Z : Finset Λ} (hZ : IsLowerSet (Z : Set Λ)) {w : Λ}
    (hw : Maximal (· ∈ Z) w) : IsLowerSet (Z.erase w : Set Λ) := by
  intro a b hba ha
  simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at ha ⊢
  refine ⟨hZ hba ha.1, ?_⟩
  rintro rfl
  exact ha.2 (hw.eq_of_le ha.1 hba).symm

/-- The cocone of `F ⟶ j_{w*} i_w^* F` lives on the strata of `F` below or without `w`. -/
theorem supportedOn_cocone [DecidableEq Λ] {Z : Finset Λ} (hZ : IsLowerSet (Z : Set Λ)) {w : Λ}
    (hw : w ∈ Z) {F F' : D} (hF : M.SupportedOn F Z) {f : F' ⟶ F}
    {h : (M.jStar w).obj ((M.iStar w).obj F) ⟶ F'⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f ((M.adjStar w).unit.app F) h ∈ distTriang D) :
    M.SupportedOn F' (Z.erase w) := by
  intro v hv
  by_cases hvw : v = w
  · subst hvw
    exact isZero_iStar_cocone hT
  · have hvZ : v ∉ Z := fun hvZ ↦ hv (Finset.mem_erase.2 ⟨hvw, hvZ⟩)
    exact Triangle.isZero₁_of_isZero₂₃ _ ((M.iStar v).map_distinguished _ hT) (hF v hvZ)
      (M.isZero_iStar_jStar (fun hle ↦ hvZ (hZ hle hw)) _)

/-- If `F` lives on a closed union of strata without `w`, then `i_w^! F = 0`. -/
theorem isZero_iShriek (n : ℕ) : ∀ (Z : Finset Λ) (_ : Z.card = n) (_ : IsLowerSet (Z : Set Λ))
    (F : D) (_ : M.SupportedOn F Z) (w : Λ) (_ : w ∉ Z), IsZero ((M.iShriek w).obj F) := by
  classical
  induction n with
  | zero =>
    intro Z hn hZ F hF w hw
    rw [Finset.card_eq_zero] at hn
    subst hn
    exact (M.iShriek w).map_isZero hF.isZero
  | succ n ih =>
    intro Z hn hZ F hF w hw
    obtain ⟨v, hv⟩ := Z.exists_maximal (Finset.card_pos.1 (by omega))
    obtain ⟨F', f, h, hT⟩ := distinguished_cocone_triangle₁ ((M.adjStar v).unit.app F)
    have h₁ : IsZero ((M.iShriek w).obj F') :=
      ih (Z.erase v) (by rw [Finset.card_erase_of_mem hv.prop]; omega) (isLowerSet_erase hZ hv) F'
        (M.supportedOn_cocone hZ hv.prop hF hT) w fun hw' ↦ hw (Finset.mem_of_mem_erase hw')
    exact Triangle.isZero₂_of_isZero₁₃ _ ((M.iShriek w).map_distinguished _ hT) h₁
      (M.isZero_iShriek_jStar (by rintro rfl; exact hw hv.prop) _)

/-- For a maximal stratum `w` of the support of `F` the cone `C` of `j_{w!} i_w^! F ⟶ F` lives on the
other strata. -/
theorem supportedOn_cone [DecidableEq Λ] {Z : Finset Λ} (hZ : IsLowerSet (Z : Set Λ)) {w : Λ}
    (hw : Maximal (· ∈ Z) w) {F C : D} (hF : M.SupportedOn F Z) {g : F ⟶ C}
    {h : C ⟶ ((M.jShriek w).obj ((M.iShriek w).obj F))⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((M.adjShriek w).counit.app F) g h ∈ distTriang D) :
    M.SupportedOn C (Z.erase w) := by
  have hC : M.SupportedOn C Z := fun v hv ↦
    Triangle.isZero₃_of_isZero₁₂ _ ((M.iStar v).map_distinguished _ hT)
      (M.isZero_iStar_jShriek (by rintro rfl; exact hv hw.prop) _) (hF v hv)
  have h₀ : IsZero ((M.iShriek w).obj C) := by
    have h₁ : IsIso ((M.adjShriek w).unit.app ((M.iShriek w).obj F) ≫
        (M.iShriek w).map ((M.adjShriek w).counit.app F)) := by
      rw [(M.adjShriek w).right_triangle_components F]
      exact IsIso.id _
    have : IsIso ((M.iShriek w).map ((M.adjShriek w).counit.app F)) :=
      IsIso.of_isIso_comp_left ((M.adjShriek w).unit.app ((M.iShriek w).obj F)) _
    exact Triangle.isZero₃_of_isIso₁ _ ((M.iShriek w).map_distinguished _ hT) this
  intro v hv
  by_cases hvw : v = w
  · subst hvw
    obtain ⟨C', f, k, hT'⟩ := distinguished_cocone_triangle₁ ((M.adjStar v).unit.app C)
    have h₁ : IsZero ((M.iShriek v).obj C') :=
      M.isZero_iShriek _ _ rfl (isLowerSet_erase hZ hw) C'
        (M.supportedOn_cocone hZ hw.prop hC hT') v (Finset.notMem_erase v Z)
    have h₂ : IsZero ((M.iShriek v).obj ((M.jStar v).obj ((M.iStar v).obj C))) :=
      Triangle.isZero₃_of_isZero₁₂ _ ((M.iShriek v).map_distinguished _ hT') h₁ h₀
    exact h₂.of_iso (M.nonempty_iso_iShriek v _).some.symm
  · exact hC v fun hvZ ↦ hv (Finset.mem_erase.2 ⟨hvw, hvZ⟩)

/-- For a maximal stratum `w` of the support of `F`, `i_w^! F ≅ i_w^* F`. -/
theorem nonempty_iShriek_iso [DecidableEq Λ] {Z : Finset Λ} (hZ : IsLowerSet (Z : Set Λ)) {w : Λ}
    (hw : Maximal (· ∈ Z) w) {F : D} (hF : M.SupportedOn F Z) :
    Nonempty ((M.iShriek w).obj F ≅ (M.iStar w).obj F) := by
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle ((M.adjShriek w).counit.app F)
  have : IsIso ((M.iStar w).map ((M.adjShriek w).counit.app F)) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((M.iStar w).map_distinguished _ hT)).1
      (M.supportedOn_cone hZ hw hF hT w (Finset.notMem_erase w Z))
  exact ⟨(M.nonempty_iso_iStar w _).some.symm ≪≫
    asIso ((M.iStar w).map ((M.adjShriek w).counit.app F))⟩

variable (t : ∀ w, TStructure (S w))

/-- The objects with `i_w^* F ≤ n` for every stratum. -/
def perverseLE (n : ℤ) : ObjectProperty D := fun F ↦ ∀ w, (t w).le n ((M.iStar w).obj F)

/-- The objects with `i_w^! F ≥ n` for every stratum. -/
def perverseGE (n : ℤ) : ObjectProperty D := fun F ↦ ∀ w, (t w).ge n ((M.iShriek w).obj F)

/-- A zero object lies in both halves of every t-structure. -/
theorem _root_.ComplementaryLemmas.le_of_isZero {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (t : TStructure C) (n : ℤ) {X : C} (hX : IsZero X) : t.le n X := by
  have := (t.isLE_iff_orthogonal n (n + 1) rfl X).2 fun Y f _ ↦ hX.eq_of_src f 0
  exact t.le_of_isLE X n

/-- A zero object lies in both halves of every t-structure. -/
theorem _root_.ComplementaryLemmas.ge_of_isZero {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (t : TStructure C) (n : ℤ) {X : C} (hX : IsZero X) : t.ge n X := by
  have := (t.isGE_iff_orthogonal (n - 1) n (by omega) X).2 fun Y f _ ↦ hX.eq_of_tgt f 0
  exact t.ge_of_isGE X n

/-- There are no maps from the objects `≤ 0` to those `≥ 1`. -/
theorem hom_eq_zero (n : ℕ) : ∀ (Z : Finset Λ) (_ : Z.card = n) (_ : IsLowerSet (Z : Set Λ))
    (F G : D) (_ : M.SupportedOn F Z) (_ : M.perverseLE t 0 F) (_ : M.perverseGE t 1 G)
    (f : F ⟶ G), f = 0 := by
  classical
  induction n with
  | zero =>
    intro Z hn hZ F G hF hF₀ hG f
    rw [Finset.card_eq_zero] at hn
    subst hn
    exact hF.isZero.eq_of_src _ _
  | succ n ih =>
    intro Z hn hZ F G hF hF₀ hG f
    obtain ⟨w, hw⟩ := Z.exists_maximal (Finset.card_pos.1 (by omega))
    obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle ((M.adjShriek w).counit.app F)
    have hC := M.supportedOn_cone hZ hw hF hT
    have hC₀ : M.perverseLE t 0 C := fun v ↦ by
      by_cases hv : v ∈ Z.erase w
      · have : IsIso ((M.iStar v).map g) :=
          (Triangle.isZero₁_iff_isIso₂ _ ((M.iStar v).map_distinguished _ hT)).1
            (M.isZero_iStar_jShriek (Finset.ne_of_mem_erase hv) _)
        exact ((t v).le 0).prop_of_iso (asIso ((M.iStar v).map g)) (hF₀ v)
      · exact le_of_isZero (t v) 0 (hC v hv)
    have h₁ : (M.adjShriek w).counit.app F ≫ f = 0 := by
      refine ((M.adjShriek w).homEquiv _ _).injective ?_
      refine ((t w).zero' _ ?_ (hG w)).trans ((t w).zero' _ ?_ (hG w)).symm
      all_goals
        exact ((t w).le 0).prop_of_iso (M.nonempty_iShriek_iso hZ hw hF).some.symm (hF₀ w)
    obtain ⟨f', rfl⟩ := Triangle.yoneda_exact₂ _ hT f h₁
    exact (congrArg (g ≫ ·) (ih (Z.erase w) (by rw [Finset.card_erase_of_mem hw.prop]; omega)
      (isLowerSet_erase hZ hw) C G hC hC₀ hG f')).trans comp_zero

/-- The cocone of the map `F ⟶ j_{w*} Q` attached to the truncation `i_w^* F ⟶ Q`, `Q ≥ 1`, has
`i_w^* Y ≤ 0`. -/
theorem le_iStar_cocone {w : Λ} {F Y : D} {P Q : S w} (hP : (t w).le 0 P)
    {p : P ⟶ (M.iStar w).obj F} {q : (M.iStar w).obj F ⟶ Q} {r : Q ⟶ P⟦(1 : ℤ)⟧}
    (hpq : Triangle.mk p q r ∈ distTriang (S w)) {a : Y ⟶ F}
    {b : (M.jStar w).obj Q ⟶ Y⟦(1 : ℤ)⟧}
    (hY : Triangle.mk a ((M.adjStar w).homEquiv _ _ q) b ∈ distTriang D) :
    (t w).le 0 ((M.iStar w).obj Y) := by
  have hY' := (M.iStar w).map_distinguished _ hY
  have hq : (M.iStar w).map ((M.adjStar w).homEquiv _ _ q) ≫ (M.adjStar w).counit.app Q = q :=
    ((M.adjStar w).homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism₁ _ _ hY' hpq (𝟙 _)
    ((M.adjStar w).counit.app Q) (hq.trans (Category.id_comp q).symm)
  let φ : (M.iStar w).mapTriangle.obj (Triangle.mk a ((M.adjStar w).homEquiv _ _ q) b) ⟶
      Triangle.mk p q r :=
    { hom₁ := c
      hom₂ := 𝟙 _
      hom₃ := (M.adjStar w).counit.app Q
      comm₁ := hc₁
      comm₂ := hq.trans (Category.id_comp q).symm
      comm₃ := hc₂ }
  have : IsIso φ.hom₁ := isIso₁_of_isIso₂₃ φ hY' hpq (IsIso.id _)
    (inferInstanceAs (IsIso ((M.adjStar w).counit.app Q)))
  exact ((t w).le 0).prop_of_iso (asIso φ.hom₁).symm hP

/-- Every object that lives on finitely many strata is an extension of an object `≥ 1` by an object
`≤ 0`, and both live on the same strata. -/
theorem exists_triangle [IsTriangulated D] (n : ℕ) : ∀ (Z : Finset Λ) (_ : Z.card = n)
    (_ : IsLowerSet (Z : Set Λ)) (F : D) (_ : M.SupportedOn F Z),
    ∃ (A B : D) (_ : M.perverseLE t 0 A) (_ : M.perverseGE t 1 B) (_ : M.SupportedOn A Z)
      (_ : M.SupportedOn B Z) (f : A ⟶ F) (g : F ⟶ B) (h : B ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang D := by
  classical
  induction n with
  | zero =>
    intro Z hn hZ F hF
    rw [Finset.card_eq_zero] at hn
    subst hn
    exact ⟨F, 0, fun w ↦ le_of_isZero _ _ (hF w (Finset.notMem_empty w)),
      fun w ↦ ge_of_isZero _ _ ((M.iShriek w).map_isZero (isZero_zero D)), hF,
      fun w _ ↦ (M.iStar w).map_isZero (isZero_zero D), 𝟙 F, 0, 0, contractible_distinguished F⟩
  | succ n ih =>
    intro Z hn hZ F hF
    obtain ⟨w, hw⟩ := Z.exists_maximal (Finset.card_pos.1 (by omega))
    have hwv {v : Λ} (hv : v ∉ Z) : ¬ v ≤ w := fun hle ↦ hv (hZ hle hw.prop)
    obtain ⟨P, Q, hP, hQ, p, q, r, hpq⟩ := (t w).exists_triangle_zero_one ((M.iStar w).obj F)
    -- the cocone `Y` of `F ⟶ j_{w*} Q`
    obtain ⟨Y, a, b, hY⟩ := distinguished_cocone_triangle₁ ((M.adjStar w).homEquiv _ _ q)
    have hYw : (t w).le 0 ((M.iStar w).obj Y) := M.le_iStar_cocone t hP hpq hY
    have hYZ : M.SupportedOn Y Z := fun v hv ↦
      Triangle.isZero₁_of_isZero₂₃ _ ((M.iStar v).map_distinguished _ hY) (hF v hv)
        (M.isZero_iStar_jStar (hwv hv) Q)
    -- the part `C` of `Y` on the other strata, and its truncation
    obtain ⟨C, c, d, hC⟩ := distinguished_cocone_triangle ((M.adjShriek w).counit.app Y)
    obtain ⟨C', C'', hC', hC'', hC'Z, hC''Z, f', g', h', hT'⟩ :=
      ih (Z.erase w) (by rw [Finset.card_erase_of_mem hw.prop]; omega) (isLowerSet_erase hZ hw) C
        (M.supportedOn_cone hZ hw hYZ hC)
    obtain ⟨A, e, k, hA⟩ := distinguished_cocone_triangle₁ (c ≫ g')
    obtain ⟨B, l, m, hB⟩ := distinguished_cocone_triangle (e ≫ a)
    have hA' := (someOctahedron' rfl hC hT' hA).mem
    have hB' := (someOctahedron rfl hA hY hB).mem
    refine ⟨A, B, fun v ↦ ?_, fun v ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, e ≫ a, l, m, hB⟩
    · by_cases hvw : v = w
      · subst hvw
        have : IsIso ((M.iStar v).map e) :=
          (Triangle.isZero₃_iff_isIso₁ _ ((M.iStar v).map_distinguished _ hA)).1
            (hC''Z v (Finset.notMem_erase v Z))
        exact ((t v).le 0).prop_of_iso (asIso ((M.iStar v).map e)).symm hYw
      · have h₁ := (M.iStar v).map_distinguished _ hA'
        have h₂ := (Triangle.isZero₁_iff_isIso₂ _ h₁).1 (M.isZero_iStar_jShriek hvw _)
        exact ((t v).le 0).prop_of_iso (@asIso _ _ _ _ _ h₂).symm (hC' v)
    · have h₁ := (M.iShriek v).map_distinguished _ hB'
      by_cases hvw : v = w
      · subst hvw
        have h₂ := (Triangle.isZero₁_iff_isIso₂ _ h₁).1
          (M.isZero_iShriek _ _ rfl (isLowerSet_erase hZ hw) C'' hC''Z v (Finset.notMem_erase v Z))
        exact ((t v).ge 1).prop_of_iso ((M.nonempty_iso_iShriek v Q).some.symm ≪≫
          (@asIso _ _ _ _ _ h₂).symm) hQ
      · have h₂ := (Triangle.isZero₃_iff_isIso₁ _ h₁).1 (M.isZero_iShriek_jStar hvw Q)
        exact ((t v).ge 1).prop_of_iso (@asIso _ _ _ _ _ h₂) (hC'' v)
    · exact Triangle.isZero₁_of_isZero₂₃ _ ((M.iStar v).map_distinguished _ hA) (hYZ v hv)
        (hC''Z v fun hv' ↦ hv (Finset.mem_of_mem_erase hv'))
    · exact Triangle.isZero₂_of_isZero₁₃ _ ((M.iStar v).map_distinguished _ hB')
        (hC''Z v fun hv' ↦ hv (Finset.mem_of_mem_erase hv')) (M.isZero_iStar_jStar (hwv hv) Q)

/-- Every object lives on a finite lower set of strata. -/
theorem exists_supportedOn (F : D) :
    ∃ Z : Finset Λ, IsLowerSet (Z : Set Λ) ∧ M.SupportedOn F Z := by
  have hfin : (⋃ w ∈ {w | ¬ IsZero ((M.iStar w).obj F)}, Set.Iic w).Finite :=
    (M.finite_support F).biUnion fun w _ ↦ M.finite_Iic w
  refine ⟨hfin.toFinset, ?_, fun v hv ↦ ?_⟩
  · rw [Set.Finite.coe_toFinset]
    exact isLowerSet_iUnion₂ fun w _ ↦ isLowerSet_Iic w
  · by_contra h
    exact hv (hfin.mem_toFinset.2 (Set.mem_biUnion (Set.mem_ofPred_eq ▸ h) (le_refl v)))

/-- **Gluing of t-structures.** The objects with `i_w^* F ≤ 0` and those with `i_w^! F ≥ 0` for every
stratum are the halves of a t-structure on `D`. -/
def tStructure [IsTriangulated D] : TStructure D where
  le := M.perverseLE t
  ge := M.perverseGE t
  le_isClosedUnderIsomorphisms n :=
    ⟨fun e h w ↦ ((t w).le n).prop_of_iso ((M.iStar w).mapIso e) (h w)⟩
  ge_isClosedUnderIsomorphisms n :=
    ⟨fun e h w ↦ ((t w).ge n).prop_of_iso ((M.iShriek w).mapIso e) (h w)⟩
  le_shift n a n' h X hX w := ((t w).le n').prop_of_iso
    (((M.iStar w).commShiftIso a).symm.app X) ((t w).le_shift n a n' h _ (hX w))
  ge_shift n a n' h X hX w := ((t w).ge n').prop_of_iso
    (((M.iShriek w).commShiftIso a).symm.app X) ((t w).ge_shift n a n' h _ (hX w))
  zero' F _ f hF hG :=
    have ⟨_, hZ, hFZ⟩ := M.exists_supportedOn F
    M.hom_eq_zero t _ _ rfl hZ _ _ hFZ hF hG f
  le_zero_le _ hF w := (t w).le_zero_le _ (hF w)
  ge_one_le _ hF w := (t w).ge_one_le _ (hF w)
  exists_triangle_zero_one F := by
    obtain ⟨Z, hZ, hFZ⟩ := M.exists_supportedOn F
    obtain ⟨A, B, hA, hB, -, -, f, g, h, hT⟩ := M.exists_triangle t _ Z rfl hZ F hFZ
    exact ⟨A, B, hA, hB, f, g, h, hT⟩

end StrataGluing

end ComplementaryLemmas
