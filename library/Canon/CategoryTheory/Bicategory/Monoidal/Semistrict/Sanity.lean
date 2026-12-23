import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Canon.Lemmas.Bicategory.ArrowGrayUniversal
import Canon.Lemmas.Bicategory.DeloopUnbiased
import Canon.Lemmas.Bicategory.GrayMonoidAxioms
import Canon.Lemmas.Bicategory.PointProjection
import Canon.Lemmas.Bicategory.SkeletalZTwo
import Canon.Lemmas.Bicategory.SkeletalZTwoNatural

/-!
# Tests for Gray monoids, Crans semistrict symmetric monoidal 2-categories and the Gray tensor
product

The tests are read in the 2-category of Example 2.30 of Schommer-Pries' thesis: one object,
the 1-cells `id` and `f` with `f ∘ f = id`, and 2-cells labelled by `ℤ/2`
(`Canon.Lemmas.Bicategory.SkeletalZTwo`).

* The structure of Example 2.30 is a Gray monoid (`isGrayMonoid_zTwo`), and its interchanger at
  `(f, f)` is not an identity (`mapComp_ne_of_isGrayMonoid`): a Gray monoid is not a strict
  monoidal 2-category.
* The tensor of the other hand, with composition cells labelled `f₁ g₂`, satisfies every clause
  except cubicality (`not_isGrayMonoid_tensorOp`, `not_isCubical_tensorOp`).
* With the 2-unitors labelled `l`, `m`, `r` or the pentagonator labelled `p`, the structure is
  a Gray monoid exactly when the labels vanish (`isGrayMonoid_twoUnitorsLbl_iff`,
  `isGrayMonoid_pentagonatorLbl_iff`).
* In every Gray monoid `(f ⊗ 1) ≫ (1 ⊗ g) = f ⊗ g` (`map_comp_map_of_isGrayMonoid`), tensoring
  by an object preserves composites (`map_id_comp_of_isGrayMonoid`), the tensor of 1-cells is
  strictly associative and unital (`tensorHom_assoc_of_isGrayMonoid`,
  `tensorHom_unit_of_isGrayMonoid`), and so `L_A ∘ L_B = L_{A⊗B}` on 1-cells
  (`leftTensor_leftTensor_of_isGrayMonoid`).
* With identity components and non-identity naturality cells of the associator and the unitors
  the structure is not a Gray monoid (`not_isGrayMonoid_naturality`).
* Every Gray monoid gives the data and axioms (D1)–(C6) of a semistrict monoidal 2-category
  (`exists_semistrictMonoidal_of_isGrayMonoid`), and the laws (C2) hold on 2-cells too
  (`map₂_assoc_unit_of_isGrayMonoid`), so in particular `φ_{A⊗g,h} = A ⊗ φ_{g,h}`,
  `φ_{f⊗B,h} = φ_{f,B⊗h}` and `φ_{f,g⊗C} = φ_{f,g} ⊗ C`.
* Example 2.30 is Crans semistrict (`isCransSemistrict_zTwo`), although the braiding cell at
  `(f, f)` is not an identity (`bNat_ne_of_isCransSemistrict`); with the hexagonators labelled
  `1` it is not (`not_isCransSemistrict_one`); over the 2-unitors labelled `l`, `m`, `r` it is
  exactly when the labels vanish (`isCransSemistrict_nu_iff`).
* The one-point 2-category is a unit for the Gray tensor product: `1 ⊗_G B` is `B` with the
  projection `1 × B → B` (`unitGray`, `unitGray_univ`, `unitGray_lift_map`).
* For a Gray tensor product, composing with the universal cubical homomorphism is a bijection
  from strict 2-functors to cubical homomorphisms (`univ_comp_bijective`), two Gray tensor
  products of the same pair are isomorphic by the strict 2-functors they induce
  (`lift_comp_lift`), and `(f ⊗ 1) ≫ (1 ⊗ g) = f ⊗ g` strictly (`univ_map_comp_map`).
* The universal cubical homomorphism into a Gray tensor product sends identity 1-cells to
  identity 1-cells (`univ_map_id`).
* The universal cubical homomorphism into a Gray tensor product of Example 2.30 with itself is
  never strict, so the Cartesian product with its identity is not one (`univ_mapComp_ne`).
* The Gray tensor product of the arrow `0 → 1` with itself is built (`arrowGray`): it is the
  square of `Canon.Lemmas.Bicategory.ArrowGray`, whose two paths from `(0, 0)` to `(1, 1)` are
  the only 1-cells between these corners, are different, and are joined by one invertible 2-cell
  (`arrowGray_hom_eq_or`, `arrowGray_univ_map_comp_ne`, `arrowGray_unique_hom₂`). The
  strict 2-functor induced by a cubical `F` sends the path that goes up first to
  `F (𝟙, e) ≫ F (e, 𝟙)` and the 2-cell to the composition cell of `F`
  (`arrowGray_lift_map_comp`, `arrowGray_lift_map₂_mapComp`). In every Gray tensor product of
  the arrow with itself the square does not commute and the universal homomorphism is not
  strict (`univ_map_comp_ne_arrow`, `univ_mapComp_ne_arrow`).
* The bijection of the universal property is natural in the target (`lift_comp_strict`).
* On the double delooping of `ℤ/4` there are no unbiased semistrict operations with `X^e = 1` and
  `X^{τ,τ} = -1` (`not_exists_unbiased_nonidentity`), and none with both cells `1`
  (`not_exists_unbiased_broken`).
-/

namespace CategoryTheory.Bicategory.SemistrictSanity

open CategoryTheory Bicategory SkeletalZTwo
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-! ### Cubical homomorphisms -/

/-- The tensor of Example 2.30, whose composition cell at `(f₁, g₁)` then `(f₂, g₂)` is labelled
`g₁ f₂`, is cubical. -/
theorem isCubical_tensor : SkeletalZTwo.tensor.IsCubical :=
  ⟨fun _ => iso_eq_eqToIso _ rfl,
    fun _ g₁ _ => iso_eq_eqToIso _ (mul_zero (val g₁)),
    fun _ f₂ _ => iso_eq_eqToIso _ (zero_mul (val f₂))⟩

/-- The tensor of the other hand, whose composition cell at `(f₁, g₁)` then `(f₂, g₂)` is
labelled `f₁ g₂`, is not cubical: the cell at `(f, id)` then `(id, f)` is labelled `1`. -/
theorem not_isCubical_tensorOp : ¬ SkeletalZTwo.tensorOp.IsCubical := fun h => by
  have := lbl_eq_zero_of_eq_eqToIso (h.2.1 oneCell (𝟙 Pt.pt) oneCell)
  exact absurd this (by decide)

/-- A cubical homomorphism need not be strict: the composition cell of the tensor of
Example 2.30 at `(id, f)` then `(f, id)` is not an identity. -/
theorem exists_isCubical_mapComp_ne :
    SkeletalZTwo.tensor.IsCubical ∧
      ¬ ∃ e, SkeletalZTwo.tensor.mapComp (𝟙 Pt.pt ×ₘ oneCell) (oneCell ×ₘ 𝟙 Pt.pt) = eqToIso e :=
  ⟨isCubical_tensor, mapComp_oneCell_ne⟩

/-! ### Gray monoids -/

/-- On the tensor of Example 2.30 with its identity associator and unitors, a pentagonator and
2-unitors with components labelled `0` give a Gray monoid. -/
theorem isGrayMonoid_of_lbl (π : Pentagonator tensorAssociator) (ν : TwoUnitors tensorUnit)
    (hπ : ∀ A B C D, (π.app A B C D).hom.lbl = 0) (hl : ∀ A B, (ν.leftApp A B).hom.lbl = 0)
    (hm : ∀ A B, (ν.middleApp A B).hom.lbl = 0) (hr : ∀ A B, (ν.rightApp A B).hom.lbl = 0) :
    IsGrayMonoid tensorAssociator π ν where
  tensorObj_assoc A B C := by cases A; cases B; cases C; rfl
  tensorObj_unit_left A := by cases A; rfl
  tensorObj_unit_right A := by cases A; rfl
  assocApp A B C := by cases A; cases B; cases C; rfl
  assocInvApp A B C := by cases A; cases B; cases C; rfl
  assocNat f g h := iso_eq_eqToIso _ rfl
  assocInvNat f g h := iso_eq_eqToIso _ rfl
  assocUnit A B C := hom_eq_eqToHom _ rfl
  assocCounit A B C := hom_eq_eqToHom _ (by cases A; cases B; cases C; decide)
  lApp A := by cases A; rfl
  rApp A := by cases A; rfl
  lInvApp A := by cases A; rfl
  rInvApp A := by cases A; rfl
  lNat f := iso_eq_eqToIso _ rfl
  rNat f := iso_eq_eqToIso _ rfl
  lUnit A := hom_eq_eqToHom _ rfl
  lCounit A := hom_eq_eqToHom _ (by cases A; decide)
  rUnit A := hom_eq_eqToHom _ rfl
  rCounit A := hom_eq_eqToHom _ (by cases A; decide)
  pentagonator A B C D := iso_eq_eqToIso _ (hπ A B C D)
  leftApp A B := iso_eq_eqToIso _ (hl A B)
  middleApp A B := iso_eq_eqToIso _ (hm A B)
  rightApp A B := iso_eq_eqToIso _ (hr A B)
  isCubical := isCubical_tensor

/-- Example 2.30 is a Gray monoid. -/
theorem isGrayMonoid_zTwo : IsGrayMonoid tensorAssociator pentagonator twoUnitors :=
  isGrayMonoid_of_lbl _ _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-- The tensor of the other hand, with identity associator, unitors, pentagonator and
2-unitors, is not a Gray monoid. -/
theorem not_isGrayMonoid_tensorOp :
    ¬ IsGrayMonoid tensorAssociatorOp pentagonatorOp twoUnitorsOp :=
  fun h => not_isCubical_tensorOp h.isCubical

/-- Over Example 2.30 with the 2-unitors `λ`, `μ`, `ρ` labelled `l`, `m`, `r`, the structure is
a Gray monoid exactly when the three labels vanish. -/
theorem isGrayMonoid_twoUnitorsLbl_iff (l m r : ZMod 2) :
    IsGrayMonoid tensorAssociator pentagonator (twoUnitorsLbl l m r) ↔ l = 0 ∧ m = 0 ∧ r = 0 :=
  ⟨fun h => ⟨lbl_eq_zero_of_eq_eqToIso (h.leftApp Pt.pt Pt.pt),
      lbl_eq_zero_of_eq_eqToIso (h.middleApp Pt.pt Pt.pt),
      lbl_eq_zero_of_eq_eqToIso (h.rightApp Pt.pt Pt.pt)⟩,
    fun ⟨hl, hm, hr⟩ => isGrayMonoid_of_lbl _ _ (fun _ _ _ _ => rfl) (fun _ _ => hl)
      (fun _ _ => hm) fun _ _ => hr⟩

/-- Over Example 2.30 with the pentagonator labelled `p`, the structure is a Gray monoid
exactly when `p = 0`. -/
theorem isGrayMonoid_pentagonatorLbl_iff (p : ZMod 2) :
    IsGrayMonoid tensorAssociator (pentagonatorLbl p) twoUnitors ↔ p = 0 :=
  ⟨fun h => lbl_eq_zero_of_eq_eqToIso (h.pentagonator Pt.pt Pt.pt Pt.pt Pt.pt),
    fun hp => isGrayMonoid_of_lbl _ _ (fun _ _ _ _ => hp) (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl⟩

/-- A Gray monoid is not a strict monoidal 2-category: in Example 2.30 the cell comparing
`(1 ⊗ f) ≫ (f ⊗ 1)` with `f ⊗ f` is not an identity. -/
theorem mapComp_ne_of_isGrayMonoid :
    ∃ (S : TensorAssociator Pt) (π : Pentagonator S) (U : TensorUnit S) (ν : TwoUnitors U),
      IsGrayMonoid S π ν ∧
        ¬ ∃ e, S.tensor.mapComp (𝟙 Pt.pt ×ₘ oneCell) (oneCell ×ₘ 𝟙 Pt.pt) = eqToIso e :=
  ⟨tensorAssociator, pentagonator, tensorUnit, twoUnitors, isGrayMonoid_zTwo, mapComp_oneCell_ne⟩

section General

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {S : TensorAssociator M}
  {π : Pentagonator S} {U : TensorUnit S} {ν : TwoUnitors U}

/-- In a Gray monoid the tensor of two 1-cells is the composite of the one-sided tensors, the
left one first: `(f ⊗ 1) ≫ (1 ⊗ g) = f ⊗ g`. -/
theorem map_comp_map_of_isGrayMonoid (h : IsGrayMonoid S π ν) {a a' b b' : M} (f : a ⟶ a')
    (g : b ⟶ b') :
    S.tensor.map (f ×ₘ 𝟙 b) ≫ S.tensor.map (𝟙 a' ×ₘ g) = S.tensor.map (f ×ₘ g) := by
  obtain ⟨e, -⟩ := h.isCubical.2.2 f (𝟙 a') g
  rw [← e]
  congr 1
  exact Prod.ext (Bicategory.Strict.comp_id f) (Bicategory.Strict.id_comp g)

/-- In a Gray monoid the tensor of identity 1-cells is an identity 1-cell. -/
theorem map_id_of_isGrayMonoid (h : IsGrayMonoid S π ν) (a b : M) :
    S.tensor.map (𝟙 (a, b)) = 𝟙 (S.tensorObj a b) := by
  obtain ⟨e, -⟩ := h.isCubical.1 (a, b)
  exact e

/-- In a Gray monoid tensoring by an object on the left preserves composites strictly. -/
theorem map_id_comp_of_isGrayMonoid (h : IsGrayMonoid S π ν) {a b b' b'' : M} (f : b ⟶ b')
    (g : b' ⟶ b'') :
    S.tensorHom (𝟙 a) (f ≫ g) = S.tensorHom (𝟙 a) f ≫ S.tensorHom (𝟙 a) g := by
  obtain ⟨e, -⟩ := h.isCubical.2.1 (𝟙 a) f g
  rw [← e]
  congr 1
  exact (Bicategory.Strict.id_comp (𝟙 a)).symm

/-- A square of 1-cells with identities of objects as sides is a conjugation. -/
theorem eq_conj_of_comp_eqToHom {a b c d : M} (p : a = b) (q : c = d)
    {x : a ⟶ c} {y : b ⟶ d} (e : x ≫ eqToHom q = eqToHom p ≫ y) :
    x = eqToHom p ≫ y ≫ eqToHom q.symm := by
  subst p q
  simpa [Bicategory.Strict.comp_id, Bicategory.Strict.id_comp] using e

/-- In a Gray monoid the tensor of 1-cells is strictly associative. -/
theorem tensorHom_assoc_of_isGrayMonoid (h : IsGrayMonoid S π ν) {A B C A' B' C' : M}
    (f : A ⟶ A') (g : B ⟶ B') (k : C ⟶ C') :
    S.tensorHom (S.tensorHom f g) k = eqToHom (h.tensorObj_assoc A B C) ≫
      S.tensorHom f (S.tensorHom g k) ≫ eqToHom (h.tensorObj_assoc A' B' C').symm := by
  obtain ⟨e, -⟩ := h.assocNat f g k
  rw [h.assocApp, h.assocApp] at e
  exact eq_conj_of_comp_eqToHom _ _ e

/-- In a Gray monoid `L_A ∘ L_B = L_{A⊗B}` on 1-cells. -/
theorem leftTensor_leftTensor_of_isGrayMonoid (h : IsGrayMonoid S π ν) (A B : M) {C C' : M}
    (k : C ⟶ C') :
    S.tensorHom (𝟙 (S.tensorObj A B)) k = eqToHom (h.tensorObj_assoc A B C) ≫
      S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) k) ≫ eqToHom (h.tensorObj_assoc A B C').symm := by
  rw [← tensorHom_assoc_of_isGrayMonoid h]
  congr 2
  exact (map_id_of_isGrayMonoid h A B).symm

/-- In a Gray monoid `L_I` and `R_I` are the identity on 1-cells. -/
theorem tensorHom_unit_of_isGrayMonoid (h : IsGrayMonoid S π ν) {A A' : M} (f : A ⟶ A') :
    S.tensorHom (𝟙 U.unit) f = eqToHom (h.tensorObj_unit_left A) ≫ f ≫
        eqToHom (h.tensorObj_unit_left A').symm ∧
      S.tensorHom f (𝟙 U.unit) = eqToHom (h.tensorObj_unit_right A) ≫ f ≫
        eqToHom (h.tensorObj_unit_right A').symm := by
  obtain ⟨e, -⟩ := h.lNat f
  obtain ⟨e', -⟩ := h.rNat f
  rw [h.lApp, h.lApp] at e
  rw [h.rApp, h.rApp] at e'
  exact ⟨eq_conj_of_comp_eqToHom _ _ e, eq_conj_of_comp_eqToHom _ _ e'⟩

/-- A Gray monoid has the laws from which (C2)–(C6) are derived. -/
theorem grayTensorLaws_of_isGrayMonoid (h : IsGrayMonoid S π ν) : GrayTensorLaws S U :=
  { h with isCubical := h.isCubical }

/-- (C2) on 2-cells: `(A ⊗ B) ⊗ α = A ⊗ (B ⊗ α)` and `I ⊗ α = α = α ⊗ I`. -/
theorem map₂_assoc_unit_of_isGrayMonoid (h : IsGrayMonoid S π ν) (A B : M) {X Y : M}
    {f f' : X ⟶ Y} (α : f ⟶ f') :
    HEq (S.cell (𝟙 (𝟙 A)) (S.cell (𝟙 (𝟙 B)) α)) (S.cell (𝟙 (𝟙 (S.tensorObj A B))) α) ∧
      HEq (S.cell (𝟙 (𝟙 U.unit)) α) α ∧ HEq (S.cell α (𝟙 (𝟙 U.unit))) α :=
  have h := grayTensorLaws_of_isGrayMonoid h
  ⟨(h.map₂_assoc (𝟙 (𝟙 A)) (𝟙 (𝟙 B)) α).symm.trans
      (GrayTensorLaws.sameCell_cell ((SameCell.of_eq (S.tensor.map₂_id _)).trans
        (SameCell.id_congr (h.tensorHom_id A B))) (.refl α)).heq,
    h.map₂_unit_left α, h.map₂_unit_right α⟩

/-- (D1)–(C6): a Gray monoid is a semistrict monoidal 2-category with the tensor of objects, the
unit, the one-sided tensors of 1- and 2-cells, and as interchanger the inverse of the composition
cell of the tensor. -/
theorem exists_semistrictMonoidal_of_isGrayMonoid (h : IsGrayMonoid S π ν) :
    ∃ G : SemistrictMonoidal M, G.tensorUnit = U.unit ∧
      (∀ A X, G.tensorObj A X = S.tensorObj A X) ∧
      (∀ (A : M) {X Y : M} (f : X ⟶ Y), HEq ((G.tensorLeft A).obj f) (S.tensorHom (𝟙 A) f) ∧
        HEq ((G.tensorRight A).obj f) (S.tensorHom f (𝟙 A))) ∧
      (∀ (A : M) {X Y : M} {f f' : X ⟶ Y} (α : f ⟶ f'),
        HEq ((G.tensorLeft A).map α) (S.cell (𝟙 (𝟙 A)) α) ∧
          HEq ((G.tensorRight A).map α) (S.cell α (𝟙 (𝟙 A)))) ∧
      ∀ {A A' X X' : M} (f : A ⟶ A') (g : X ⟶ X'),
        HEq (G.interchange f g).hom (S.tensor.mapComp (𝟙 A ×ₘ g) (f ×ₘ 𝟙 X')).inv :=
  have h := grayTensorLaws_of_isGrayMonoid h
  ⟨h.toSemistrictMonoidal, rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨HEq.rfl, HEq.rfl⟩,
    fun _ _ _ _ _ _ => ⟨HEq.rfl, HEq.rfl⟩, fun f g => (h.interchanger_sameCell f g).heq⟩

end General

/-- Identity components of the associator and the unitors do not make a Gray monoid: with their
naturality cells labelled `f + h` and `f`, the functors `L_A ∘ L_B` and `L_{A⊗B}` differ by a
non-identity cell. -/
theorem not_isGrayMonoid_naturality :
    ¬ IsGrayMonoid tensorAssociatorNat pentagonatorNat twoUnitorsNat :=
  fun h => assocNat_oneCell_ne (h.assocNat oneCell (𝟙 Pt.pt) (𝟙 Pt.pt))

/-! ### Crans semistrict symmetric monoidal 2-categories -/

/-- Example 2.30 is a Crans semistrict symmetric monoidal 2-category. -/
theorem isCransSemistrict_zTwo : IsCransSemistrict symmetricMonoidal where
  isGrayMonoid := isGrayMonoid_zTwo
  bApp_unit_left x := by cases x; exact ⟨rfl, rfl⟩
  bApp_unit_right x := by cases x; exact ⟨rfl, rfl⟩
  hexR_unit₁ x y := iso_eq_eqToIso _ rfl
  hexR_unit₂ x y := iso_eq_eqToIso _ rfl
  hexR_unit₃ x y := iso_eq_eqToIso _ rfl
  hexS_unit₁ x y := iso_eq_eqToIso _ rfl
  hexS_unit₂ x y := iso_eq_eqToIso _ rfl
  hexS_unit₃ x y := iso_eq_eqToIso _ rfl

/-- The structure on Example 2.30 whose hexagonators `R` and `S` are labelled `1` is a symmetric
monoidal structure over the same Gray monoid, and it is not Crans semistrict. -/
theorem not_isCransSemistrict_one : ¬ IsCransSemistrict symmetricMonoidalOne := fun h =>
  hexROne_ne (h.hexR_unit₁ Pt.pt Pt.pt)

/-- Over the 2-unitors labelled `l`, `m`, `r`, where the braiding and the hexagonators are those
of Example 2.30, the structure is Crans semistrict exactly when the three labels vanish. -/
theorem isCransSemistrict_nu_iff (l m r : ZMod 2) :
    IsCransSemistrict (symmetricMonoidalNu l m r) ↔ l = 0 ∧ m = 0 ∧ r = 0 :=
  ⟨fun h => (isGrayMonoid_twoUnitorsLbl_iff l m r).1 h.isGrayMonoid, fun hlmr =>
    { isGrayMonoid := (isGrayMonoid_twoUnitorsLbl_iff l m r).2 hlmr
      bApp_unit_left := fun x => by cases x; exact ⟨rfl, rfl⟩
      bApp_unit_right := fun x => by cases x; exact ⟨rfl, rfl⟩
      hexR_unit₁ := fun x y => iso_eq_eqToIso _ rfl
      hexR_unit₂ := fun x y => iso_eq_eqToIso _ rfl
      hexR_unit₃ := fun x y => iso_eq_eqToIso _ rfl
      hexS_unit₁ := fun x y => iso_eq_eqToIso _ rfl
      hexS_unit₂ := fun x y => iso_eq_eqToIso _ rfl
      hexS_unit₃ := fun x y => iso_eq_eqToIso _ rfl }⟩

/-- Crans semistrictness normalises the braiding at the unit only: Example 2.30 is Crans
semistrict and its braiding cell at `(f, f)` is not an identity. -/
theorem bNat_ne_of_isCransSemistrict :
    IsCransSemistrict symmetricMonoidal ∧
      ¬ ∃ e, symmetricMonoidal.braiding.bNat oneCell oneCell = eqToIso e :=
  ⟨isCransSemistrict_zTwo, bNat_oneCell_ne⟩

section General

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {S : TensorAssociator M}
  {π : Pentagonator S} {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}

/-- In a Crans semistrict symmetric monoidal 2-category the braiding of the unit with itself is
an identity 1-cell and the tensor is strictly unital on the unit. -/
theorem bApp_unit_unit_of_isCransSemistrict (h : IsCransSemistrict Sm) :
    S.tensorObj U.unit U.unit = U.unit ∧ ∃ e, Sm.braiding.bApp U.unit U.unit = eqToHom e :=
  ⟨h.isGrayMonoid.tensorObj_unit_left U.unit, h.bApp_unit_left U.unit⟩

end General

/-! ### The Gray tensor product -/

section GrayTensor

universe w v u w' v' u'

section Cubical

variable {A : Type u} [Bicategory.{w, v} A] {B : Type u} [Bicategory.{w, v} B]
  {C : Type u} [Bicategory.{w, v} C] {D : Type u'} [Bicategory.{w', v'} D]

/-- A strict 2-functor out of a product of 2-categories is cubical. -/
theorem isCubical_of_strict (F : StrictPseudofunctor (A × B) D) :
    F.toPseudofunctor.IsCubical :=
  ⟨fun _ => ⟨_, StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso _ _⟩,
    fun _ _ _ => ⟨_, StrictPseudofunctor.mapComp_eq_eqToIso _ _ _⟩,
    fun _ _ _ => ⟨_, StrictPseudofunctor.mapComp_eq_eqToIso _ _ _⟩⟩

/-- A cubical homomorphism followed by a strict 2-functor is cubical. -/
theorem isCubical_comp_strict {F : A × B ⥤ᵖ C} (hF : F.IsCubical) (L : StrictPseudofunctor C D) :
    (F.comp L.toPseudofunctor).IsCubical :=
  ⟨fun x => Pseudofunctor.comp_strict_mapId F L (hF.1 x),
    fun f g₁ g₂ => Pseudofunctor.comp_strict_mapComp F L (hF.2.1 f g₁ g₂),
    fun f₁ f₂ g => Pseudofunctor.comp_strict_mapComp F L (hF.2.2 f₁ f₂ g)⟩

end Cubical

/-- The one-point 2-category is a unit for the Gray tensor product: `1 ⊗_G B` is `B`, with the
projection `1 × B → B` as universal cubical homomorphism; the strict 2-functor induced by a
cubical `F` is its restriction along `b ↦ (∗, b)`. -/
def unitGray (B : Type u) [Bicategory.{u, u} B] [Bicategory.Strict B] :
    GrayTensorProduct PointTwoCat.{u} B where
  carrier := B
  univ := (Prod.snd PointTwoCat.{u} B).toPseudofunctor
  univ_isCubical := isCubical_of_strict _
  lift F hF := PointTwoCat.restrict F hF.1 fun g₁ g₂ => hF.2.1 (𝟙 PointTwoCat.pt) g₁ g₂
  univ_comp_lift F _ := PointTwoCat.snd_comp_restrict F _ _
  lift_unique _ _ h := PointTwoCat.snd_comp_injective h

/-- The Gray tensor product `1 ⊗_G B` built on `B` has the projection `1 × B → B` as its
universal cubical homomorphism. -/
theorem unitGray_univ (B : Type u) [Bicategory.{u, u} B] [Bicategory.Strict B] :
    (unitGray B).univ = (Prod.snd PointTwoCat.{u} B).toPseudofunctor :=
  rfl

/-- In `1 ⊗_G B = B`, the strict 2-functor induced by a cubical homomorphism `F` sends a 1-cell
`g` of `B` to `F (𝟙, g)`. -/
theorem unitGray_lift_map (B : Type u) [Bicategory.{u, u} B] [Bicategory.Strict B] {D : Type u}
    [Bicategory.{u, u} D] [Bicategory.Strict D] (F : PointTwoCat.{u} × B ⥤ᵖ D) (hF : F.IsCubical)
    {b b' : B} (g : b ⟶ b') :
    ((unitGray B).lift F hF).map g = F.map (𝟙 PointTwoCat.pt ×ₘ g) :=
  rfl

section Universal

variable {A : Type u} [Bicategory.{w, v} A] [Bicategory.Strict A] {B : Type u}
  [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The universal property as printed: for a Gray tensor product `A ⊗_G B` and a strict
2-category `D`, composing with the universal cubical homomorphism is a bijection from the strict
2-functors `A ⊗_G B → D` to the cubical homomorphisms `A × B → D`. -/
theorem univ_comp_bijective (G : GrayTensorProduct A B) (D : Type u) [Bicategory.{w, v} D]
    [Bicategory.Strict D] :
    Function.Bijective fun L : StrictPseudofunctor G.carrier D =>
      (⟨G.univ.comp L.toPseudofunctor, isCubical_comp_strict G.univ_isCubical L⟩ :
        {F : A × B ⥤ᵖ D // F.IsCubical}) :=
  ⟨fun L L' h => G.lift_unique L L' (congrArg Subtype.val h),
    fun F => ⟨G.lift F.1 F.2, Subtype.ext (G.univ_comp_lift F.1 F.2)⟩⟩

/-- A Gray tensor product is unique up to a unique isomorphism of 2-categories: the strict
2-functors that two Gray tensor products of `A` and `B` induce on each other compose to the
identity. -/
theorem lift_comp_lift (G G' : GrayTensorProduct A B) :
    (G.lift G'.univ G'.univ_isCubical).comp (G'.lift G.univ G.univ_isCubical) =
      StrictPseudofunctor.id G.carrier := by
  refine G.lift_unique _ _ ?_
  calc G.univ.comp ((G.lift G'.univ G'.univ_isCubical).toPseudofunctor.comp
        (G'.lift G.univ G.univ_isCubical).toPseudofunctor)
      = (G.univ.comp (G.lift G'.univ G'.univ_isCubical).toPseudofunctor).comp
          (G'.lift G.univ G.univ_isCubical).toPseudofunctor :=
        (Pseudofunctor.comp_assoc _ _ _).symm
    _ = G'.univ.comp (G'.lift G.univ G.univ_isCubical).toPseudofunctor := by
        rw [G.univ_comp_lift]
    _ = G.univ := G'.univ_comp_lift _ _
    _ = G.univ.comp (Pseudofunctor.id G.carrier) := (Pseudofunctor.comp_id _).symm

/-- In a Gray tensor product `(f ⊗ 1) ≫ (1 ⊗ g) = f ⊗ g` holds strictly for the universal
cubical homomorphism. -/
theorem univ_map_comp_map (G : GrayTensorProduct A B) {a a' : A} {b b' : B} (f : a ⟶ a')
    (g : b ⟶ b') :
    G.univ.map (f ×ₘ 𝟙 b) ≫ G.univ.map (𝟙 a' ×ₘ g) = G.univ.map (f ×ₘ g) := by
  obtain ⟨e, -⟩ := G.univ_isCubical.2.2 f (𝟙 a') g
  rw [← e]
  congr 1
  exact Prod.ext (Bicategory.Strict.comp_id f) (Bicategory.Strict.id_comp g)

/-- The universal cubical homomorphism into a Gray tensor product is strictly unital on 1-cells:
it sends the identity of a pair of objects to the identity. -/
theorem univ_map_id (G : GrayTensorProduct A B) (x : A × B) :
    G.univ.map (𝟙 x) = 𝟙 (G.univ.obj x) :=
  (G.univ_isCubical.1 x).choose

end Universal

/-- The Gray tensor product is not the Cartesian product: for every Gray tensor product of the
2-category of Example 2.30 with itself, the universal cubical homomorphism is not a strict
2-functor, since the tensor of Example 2.30 factors through it by a strict 2-functor and is not
strict. In particular the identity of `Pt × Pt` is not universal. -/
theorem univ_mapComp_ne (G : GrayTensorProduct Pt Pt) :
    ¬ ∀ {x y z : Pt × Pt} (f : x ⟶ y) (g : y ⟶ z), ∃ e, G.univ.mapComp f g = eqToIso e := by
  intro h
  have key : ∀ F : Pt × Pt ⥤ᵖ Pt, F = SkeletalZTwo.tensor →
      ¬ ∃ e, F.mapComp (𝟙 Pt.pt ×ₘ oneCell) (oneCell ×ₘ 𝟙 Pt.pt) = eqToIso e := by
    rintro _ rfl
    exact mapComp_oneCell_ne
  exact key _ (G.univ_comp_lift SkeletalZTwo.tensor isCubical_tensor)
    (Pseudofunctor.comp_strict_mapComp G.univ _ (h _ _))

/-! ### The Gray tensor product of the arrow with itself -/

/-- The Gray tensor product `[1] ⊗_G [1]` of the arrow `0 → 1` with itself is the Gray square:
the square whose two paths from `(0, 0)` to `(1, 1)` are different 1-cells joined by one
invertible 2-cell. The universal cubical homomorphism sends a pair of 1-cells to the path that
goes right first; the strict 2-functor induced by a cubical `F` sends a path that goes right
first to `F` of the pair of 1-cells under it, the path that goes up first to the composite of
`F` of its two edges, and the 2-cell between them to the composition cell of `F`. -/
def arrowGray : GrayTensorProduct ArrowTwoCat ArrowTwoCat where
  carrier := ArrowGray
  univ := ArrowGray.univ
  univ_isCubical := ⟨ArrowGray.univ_mapId, ArrowGray.univ_mapComp_snd, ArrowGray.univ_mapComp_fst⟩
  lift F hF := ArrowGray.lift F hF.1 hF.2.1 hF.2.2
  univ_comp_lift F hF := ArrowGray.univ_comp_lift F hF.1 hF.2.1 hF.2.2
  lift_unique _ _ h := ArrowGray.lift_unique h

/-- The vertical edge `(𝟙, e)` of the square `[1] × [1]`, from `(0, 0)` to `(0, 1)`. -/
def arrowUp : ((⟨0⟩, ⟨0⟩) : ArrowTwoCat × ArrowTwoCat) ⟶ (⟨0⟩, ⟨1⟩) :=
  𝟙 _ ×ₘ ArrowTwoCat.edge

/-- The horizontal edge `(e, 𝟙)` of the square `[1] × [1]`, from `(0, 1)` to `(1, 1)`. -/
def arrowRight : ((⟨0⟩, ⟨1⟩) : ArrowTwoCat × ArrowTwoCat) ⟶ (⟨1⟩, ⟨1⟩) :=
  ArrowTwoCat.edge ×ₘ 𝟙 _

/-- The diagonal `(e, e)` of the square `[1] × [1]`, from `(0, 0)` to `(1, 1)`. -/
def arrowDiag : ((⟨0⟩, ⟨0⟩) : ArrowTwoCat × ArrowTwoCat) ⟶ (⟨1⟩, ⟨1⟩) :=
  ArrowTwoCat.edge ×ₘ ArrowTwoCat.edge

/-- In the Cartesian product `[1] × [1]` the square commutes: the vertical edge `(𝟙, e)`
followed by the horizontal edge `(e, 𝟙)` is the diagonal `(e, e)`. -/
theorem arrowUp_comp_arrowRight : arrowUp ≫ arrowRight = arrowDiag :=
  Subsingleton.elim _ _

/-- In `[1] ⊗_G [1]` the square does not commute: the path that goes up and then right is not
the image of the diagonal `(e, e)`, which is the path that goes right and then up. -/
theorem arrowGray_univ_map_comp_ne :
    arrowGray.univ.map arrowUp ≫ arrowGray.univ.map arrowRight ≠ arrowGray.univ.map arrowDiag :=
  fun h => absurd (congrArg ArrowGray.Hom.up h) (by decide)

/-- The 1-cells of `[1] ⊗_G [1]` from `(0, 0)` to `(1, 1)` are the two paths along the boundary
of the square and nothing else. -/
theorem arrowGray_hom_eq_or
    (p : arrowGray.univ.obj (⟨0⟩, ⟨0⟩) ⟶ arrowGray.univ.obj (⟨1⟩, ⟨1⟩)) :
    p = arrowGray.univ.map arrowDiag ∨
      p = arrowGray.univ.map arrowUp ≫ arrowGray.univ.map arrowRight := by
  cases h : ArrowGray.Hom.up p
  · exact Or.inl (ArrowGray.Hom.ext h)
  · exact Or.inr (ArrowGray.Hom.ext h)

/-- Between two parallel 1-cells of `[1] ⊗_G [1]` there is exactly one 2-cell: the square is
filled by one invertible 2-cell and has no other 2-cells besides identities. -/
theorem arrowGray_unique_hom₂ {x y : arrowGray.carrier} (p q : x ⟶ y) :
    Nonempty (Unique (p ⟶ q)) :=
  ⟨⟨⟨PUnit.unit⟩, fun _ => rfl⟩⟩

section Lift

variable {D : Type} [Bicategory.{0, 0} D] [Bicategory.Strict D]
  (F : ArrowTwoCat × ArrowTwoCat ⥤ᵖ D) (hF : F.IsCubical)

/-- The strict 2-functor induced on `[1] ⊗_G [1]` by a cubical homomorphism `F` sends the path
that goes up and then right to `F (𝟙, e) ≫ F (e, 𝟙)`. -/
theorem arrowGray_lift_map_comp :
    (arrowGray.lift F hF).map (arrowGray.univ.map arrowUp ≫ arrowGray.univ.map arrowRight) =
      F.map arrowUp ≫ F.map arrowRight :=
  rfl

/-- The strict 2-functor induced on `[1] ⊗_G [1]` by a cubical homomorphism `F` sends the
2-cell that fills the square, the composition cell of the universal homomorphism at `(𝟙, e)`
then `(e, 𝟙)`, to the composition cell of `F` there. -/
theorem arrowGray_lift_map₂_mapComp :
    (arrowGray.lift F hF).map₂ (arrowGray.univ.mapComp arrowUp arrowRight).hom =
      (F.mapComp arrowUp arrowRight).hom :=
  Category.id_comp _

end Lift

/-- In every Gray tensor product of the arrow with itself the square does not commute: the
composite of the images of `(𝟙, e)` and `(e, 𝟙)` is not the image of `(e, e)`, their composite
in the Cartesian product. -/
theorem univ_map_comp_ne_arrow (G : GrayTensorProduct ArrowTwoCat ArrowTwoCat) :
    G.univ.map arrowUp ≫ G.univ.map arrowRight ≠ G.univ.map arrowDiag := by
  intro h
  have key : ∀ F : ArrowTwoCat × ArrowTwoCat ⥤ᵖ ArrowGray, F = ArrowGray.univ →
      F.map arrowUp ≫ F.map arrowRight ≠ F.map arrowDiag := by
    rintro _ rfl
    exact arrowGray_univ_map_comp_ne
  exact key _ (G.univ_comp_lift arrowGray.univ arrowGray.univ_isCubical)
    (((G.lift arrowGray.univ arrowGray.univ_isCubical).map_comp _ _).symm.trans
      (congrArg (G.lift arrowGray.univ arrowGray.univ_isCubical).map h))

/-- The Gray tensor product of the arrow with itself is not the Cartesian product: in every
Gray tensor product of the arrow with itself, of which `arrowGray` is one, the composition cell
of the universal cubical homomorphism at `(𝟙, e)` then `(e, 𝟙)` is not an identity. So the
universal homomorphism is not a strict 2-functor, while the identity of the Cartesian product
is one. -/
theorem univ_mapComp_ne_arrow (G : GrayTensorProduct ArrowTwoCat ArrowTwoCat) :
    ¬ ∃ e, G.univ.mapComp arrowUp arrowRight = eqToIso e := by
  rintro ⟨e, -⟩
  exact univ_map_comp_ne_arrow G (e.symm.trans (congrArg G.univ.map arrowUp_comp_arrowRight))

/-- The bijection of the universal property is natural in the target: the strict 2-functor
induced by a cubical homomorphism `F` followed by a strict 2-functor `L` is the one induced by
`F`, followed by `L`. -/
theorem lift_comp_strict {A : Type u} [Bicategory.{w, v} A] [Bicategory.Strict A] {B : Type u}
    [Bicategory.{w, v} B] [Bicategory.Strict B] (G : GrayTensorProduct A B) {D D' : Type u}
    [Bicategory.{w, v} D] [Bicategory.Strict D] [Bicategory.{w, v} D'] [Bicategory.Strict D']
    (F : A × B ⥤ᵖ D) (hF : F.IsCubical) (L : StrictPseudofunctor D D') :
    G.lift (F.comp L.toPseudofunctor) (isCubical_comp_strict hF L) = (G.lift F hF).comp L := by
  refine G.lift_unique _ _ ?_
  calc G.univ.comp (G.lift (F.comp L.toPseudofunctor) (isCubical_comp_strict hF L)).toPseudofunctor
      = F.comp L.toPseudofunctor := G.univ_comp_lift _ _
    _ = (G.univ.comp (G.lift F hF).toPseudofunctor).comp L.toPseudofunctor := by
        rw [G.univ_comp_lift]
    _ = G.univ.comp ((G.lift F hF).toPseudofunctor.comp L.toPseudofunctor) :=
        Pseudofunctor.comp_assoc _ _ _

end GrayTensor

/-! ### Unbiased semistrict operations on the double delooping of `ℤ/4` -/

section Unbiased

open DeloopFour

attribute [local instance] DeloopFour.strict

/-- The delooping of `ℤ/4` has unbiased semistrict operations whose cells at two letters are
`X^e = 0` and `X^{τ,τ} = 0`. -/
theorem exists_unbiased_identity :
    ∃ W : UnbiasedSemistrictSymmetricMonoidal DeloopFour.tensorAssociator
        (DeloopFour.pentagonator 0) (DeloopFour.twoUnitors 0 0 0),
      val (W.Xe fun _ : Fin 2 => pt).hom = 0 ∧
        val (W.X (Equiv.swap 0 1) (Equiv.swap 0 1) fun _ : Fin 2 => pt).hom = 0 :=
  ⟨DeloopFour.unbiased, rfl, rfl⟩

/-- No unbiased semistrict operations on the delooping of `ℤ/4` have the cells `X^e = 1` and
`X^{τ,τ} = -1` at two letters: `X^e` is an identity on the empty word, hence on every word. -/
theorem not_exists_unbiased_nonidentity :
    ¬∃ W : UnbiasedSemistrictSymmetricMonoidal DeloopFour.tensorAssociator
        (DeloopFour.pentagonator 0) (DeloopFour.twoUnitors 0 0 0),
      val (W.Xe fun _ : Fin 2 => pt).hom = 1 ∧
        val (W.X (Equiv.swap 0 1) (Equiv.swap 0 1) fun _ : Fin 2 => pt).hom = -1 := by
  rintro ⟨W, h₁, -⟩
  rw [val_Xe] at h₁
  exact absurd h₁ (by decide)

/-- The laws force both cells to be `0`: no operations have both equal to `1`. -/
theorem not_exists_unbiased_broken :
    ¬∃ W : UnbiasedSemistrictSymmetricMonoidal DeloopFour.tensorAssociator
        (DeloopFour.pentagonator 0) (DeloopFour.twoUnitors 0 0 0),
      val (W.Xe fun _ : Fin 2 => pt).hom = 1 ∧
        val (W.X (Equiv.swap 0 1) (Equiv.swap 0 1) fun _ : Fin 2 => pt).hom = 1 := by
  rintro ⟨W, -, h₂⟩
  rw [val_X_swap] at h₂
  exact absurd h₂ (by decide)

end Unbiased

/-! ### The operations on permutations -/

/-- Erasing a letter of the word `201` of a cycle closes up: `d₀` gives `10` and `d₂` the word
`01`. -/
theorem deleteLetter_values :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
    (σ 0, σ 1, σ 2) = (2, 0, 1) ∧ Equiv.Perm.deleteLetter 0 σ = Equiv.swap 0 1 ∧
      Equiv.Perm.deleteLetter 2 σ = 1 := by
  decide

/-- Substituting the word `10` for a letter of the word `10` gives `210` when the letter is `0`
and the permutation is the transposition, and `102` for the identity. -/
theorem partialComp_values :
    Equiv.Perm.partialComp (0 : Fin 2) (Equiv.swap 0 1) (Equiv.swap (0 : Fin 2) 1) =
        Equiv.swap (0 : Fin 3) 2 ∧
      Equiv.Perm.partialComp (0 : Fin 2) 1 (Equiv.swap (0 : Fin 2) 1) =
        Equiv.swap (0 : Fin 3) 1 := by
  decide

end CategoryTheory.Bicategory.SemistrictSanity
