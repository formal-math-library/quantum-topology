import Canon.AlgebraicGeometry.Shtuka.Lafforgue.EichlerShimura

universe w u

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry.Chtouca

namespace ChtoucaEichlerShimuraSanity

/-- Helper (pure Mathlib): in a braided closed category, the evaluation `β ≫ ev` after
`a ⊗ b` is natural in `K` as soon as `a` is. Cited by `evDiagonal_naturality`. -/
theorem ev_key {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [MonoidalClosed C] (A : C) {K K' P P' M M' Q : C} (g : K ⟶ K') (a₁ : P ⟶ M)
    (a₂ : M ⟶ (ihom A).obj K) (a₁' : P' ⟶ M') (a₂' : M' ⟶ (ihom A).obj K') (m : P ⟶ P')
    (n : M ⟶ M') (b : Q ⟶ A) (ha : m ≫ a₁' = a₁ ≫ n) (hb : n ≫ a₂' = a₂ ≫ (ihom A).map g) :
    ((a₁ ≫ a₂) ⊗ₘ b) ≫ (β_ _ _).hom ≫ (ihom.ev A).app K ≫ g =
      (m ▷ Q) ≫ ((a₁' ≫ a₂') ⊗ₘ b) ≫ (β_ _ _).hom ≫ (ihom.ev A).app K' := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Category.id_comp, reassoc_of% ha, hb]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.comp_whiskerRight, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whisker_exchange_assoc,
    ihom.ev_naturality]

section Diagonal

variable (F : ShriekSheafFormalism.{w} (Type u)) [∀ X, MonoidalClosed (F.D X)]
  [∀ X, BraidedCategory (F.D X)] {Y : Type u} (A K : F.D Y)

omit [∀ X, BraidedCategory (F.D X)] in
/-- `C♯_Δ` corresponds to `id_F`: through `π^*E ≅ E_Y` and `kun`, uncurrying it gives `𝟙 F`.
Catalogue: nt-con-three-cohomological-correspondences-underlying-the-local-gro. -/
theorem uncurry'_coevDiagonal [∀ X, Preadditive (F.D X)] (T : F.D Y)
    (kun : (ihom A).obj A ≅ T) :
    uncurry' ((Functor.Monoidal.εIso (F.pull (TypeCat.ofHom fun _ : Y => PUnit.unit.{u + 1}))).hom ≫
      F.coevDiagonal A T kun ≫ kun.inv) = 𝟙 A := by
  simp only [ShriekSheafFormalism.coevDiagonal, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id, Category.comp_id, uncurry'_curry']

omit [∀ X, BraidedCategory (F.D X)] in
/-- `C♯_Δ` is the only morphism `π^*E ⟶ Δ^!(DF ⊠ F)` corresponding to `id_F`.
Catalogue: nt-con-three-cohomological-correspondences-underlying-the-local-gro. -/
theorem eq_coevDiagonal [∀ X, Preadditive (F.D X)] (T : F.D Y) (kun : (ihom A).obj A ≅ T)
    (g : (F.pull (TypeCat.ofHom fun _ : Y => PUnit.unit.{u + 1})).obj (𝟙_ (F.D PUnit.{u + 1})) ⟶ T)
    (h : uncurry' ((Functor.Monoidal.εIso _).hom ≫ g ≫ kun.inv) = 𝟙 A) :
    g = F.coevDiagonal A T kun := by
  have h' := congrArg curry' h
  rw [curry'_uncurry'] at h'
  unfold ShriekSheafFormalism.coevDiagonal
  rw [← h']
  simp

omit [∀ X, BraidedCategory (F.D X)] in
/-- `C_{Id×Frob}` is an isomorphism (it is given by the isomorphism `Id_{DF} ⊠ F_F`).
Catalogue: nt-con-three-cohomological-correspondences-underlying-the-local-gro. -/
theorem isIso_frobeniusCorrespondence [∀ X, Preadditive (F.D X)] (frob : Y → Y)
    (φ : (F.pull (TypeCat.ofHom frob)).obj A ≅ A) :
    IsIso (F.frobeniusCorrespondence A K frob φ) :=
  ((F.pushShriekId _).app _ ≪≫ (Functor.Monoidal.μIso
      (F.pull (TypeCat.ofHom fun y : Y × Y => (y.1, frob y.2))) _ _).symm ≪≫
    (((F.pullComp (TypeCat.ofHom fun y : Y × Y => (y.1, frob y.2))
        (TypeCat.ofHom (_root_.Prod.fst : Y × Y → Y))).app ((ihom A).obj K)).symm ⊗ᵢ
      (((F.pullComp (TypeCat.ofHom fun y : Y × Y => (y.1, frob y.2))
        (TypeCat.ofHom (_root_.Prod.snd : Y × Y → Y))).app A).symm ≪≫
        (F.pullComp (TypeCat.ofHom (_root_.Prod.snd : Y × Y → Y)) (TypeCat.ofHom frob)).app A ≪≫
        (F.pull (TypeCat.ofHom (_root_.Prod.snd : Y × Y → Y))).mapIso φ))).isIso_hom

omit [∀ X, BraidedCategory (F.D X)] in
/-- The Frobenius structure `F_F` enters `C_{Id×Frob}` on the `F` factor only: replacing it by
`F_F ≫ u` composes `C_{Id×Frob}` with `Id_{DF} ⊠ u`.
Catalogue: nt-con-three-cohomological-correspondences-underlying-the-local-gro. -/
theorem frobeniusCorrespondence_trans [∀ X, Preadditive (F.D X)] (frob : Y → Y)
    (φ : (F.pull (TypeCat.ofHom frob)).obj A ≅ A) (u : A ≅ A) :
    F.frobeniusCorrespondence A K frob (φ ≪≫ u) = F.frobeniusCorrespondence A K frob φ ≫
      (_ ◁ (F.pull (TypeCat.ofHom (_root_.Prod.snd : Y × Y → Y))).map u.hom) := by
  have key : ∀ {V₀ V₁ X₁ Y₁ X₂ Y₂ Y₃ Y₄ Z₂ : F.D (Y × Y)} (P : V₀ ⟶ V₁) (Q : V₁ ⟶ X₁ ⊗ X₂)
      (c : X₁ ⟶ Y₁) (d : X₂ ⟶ Y₂) (e : Y₂ ⟶ Y₃) (g : Y₃ ⟶ Y₄) (h : Y₄ ⟶ Z₂),
      P ≫ Q ≫ (c ⊗ₘ (d ≫ e ≫ g ≫ h)) = (P ≫ Q ≫ (c ⊗ₘ (d ≫ e ≫ g))) ≫ (Y₁ ◁ h) := by
    intros
    simp [MonoidalCategory.tensorHom_def]
  simp only [ShriekSheafFormalism.frobeniusCorrespondence, Iso.trans_hom, Functor.map_comp]
  exact key _ _ _ _ _ _ _

/-- `C♭_Δ` is, through `Δ^*(DF ⊠ F) ≅ DF ⊗ F` and the braiding, the adjunct `uncurry (𝟙 DF)` of the
identity of `DF = RHom(F, K_Y)`, not another pairing.
Catalogue: nt-con-three-cohomological-correspondences-underlying-the-local-gro. -/
theorem evDiagonal_eq_uncurry [∀ X, Preadditive (F.D X)] :
    (Functor.Monoidal.μIso (F.pull (TypeCat.ofHom fun y : Y => (y, y))) _ _).hom ≫
        F.evDiagonal A K =
      (((F.pullComp (TypeCat.ofHom fun y : Y => (y, y))
          (TypeCat.ofHom (_root_.Prod.fst : Y × Y → Y))).inv.app ((ihom A).obj K) ≫
          (F.pullId Y).hom.app _) ⊗ₘ
        ((F.pullComp (TypeCat.ofHom fun y : Y => (y, y))
          (TypeCat.ofHom (_root_.Prod.snd : Y × Y → Y))).inv.app A ≫ (F.pullId Y).hom.app A)) ≫
      (β_ _ _).hom ≫ uncurry (𝟙 ((ihom A).obj K)) := by
  have h := uncurry_id_eq_ev A K
  simp only [h]
  unfold ShriekSheafFormalism.evDiagonal
  exact Iso.hom_inv_id_assoc _ _

/-- `C♭_Δ` is natural in `K_Y`: for `g : K ⟶ K'`, `C♭_Δ ≫ g` is `C♭_Δ` for `K'` after
`Δ^*(pr₁^*(RHom(F, g)) ⊠ F)`.
Catalogue: nt-con-three-cohomological-correspondences-underlying-the-local-gro. -/
theorem evDiagonal_naturality [∀ X, Preadditive (F.D X)] {K' : F.D Y} (g : K ⟶ K') :
    F.evDiagonal A K ≫ g =
      (F.pull (TypeCat.ofHom fun y : Y => (y, y))).map
        ((F.pull (TypeCat.ofHom (_root_.Prod.fst : Y × Y → Y))).map ((ihom A).map g) ▷
          (F.pull (TypeCat.ofHom (_root_.Prod.snd : Y × Y → Y))).obj A) ≫
        F.evDiagonal A K' := by
  unfold ShriekSheafFormalism.evDiagonal
  simp only [Category.assoc, Functor.Monoidal.μIso_inv]
  rw [← Functor.OplaxMonoidal.δ_natural_left_assoc]
  congr 1
  have ha := (F.pullComp (TypeCat.ofHom fun y : Y => (y, y))
    (TypeCat.ofHom (_root_.Prod.fst : Y × Y → Y))).inv.naturality ((ihom A).map g)
  have hb := (F.pullId Y).hom.naturality ((ihom A).map g)
  simp only [Functor.comp_map] at ha
  exact ev_key A g _ _ _ _ _ _ _ ha hb

end Diagonal

/-- Test (`G = 𝔾_m`): with relative positions `(a, b) ∈ ℤ²` of `φ₁, φ₂` and convolution
`a + b`, the point `(1, -1)` lies in `Y♭`: `φ₂φ₁` is an isomorphism though `φ₁, φ₂` are not.
Catalogue: nt-con-cohomological-correspondence-c-realizing-the-restriction-of. -/
theorem mem_convolutionFiberLocus_gm :
    ((1, -1) : ℤ × ℤ) ∈ convolutionFiberLocus id (fun p : ℤ × ℤ => p.1 + p.2) (0 : ℤ) := by
  simp [convolutionFiberLocus]

/-- Non-instance (`G = 𝔾_m`): `(1, 0)` is not in `Y♭` (`φ₂φ₁` has relative position `1`).
Catalogue: nt-con-cohomological-correspondence-c-realizing-the-restriction-of. -/
theorem not_mem_convolutionFiberLocus_gm :
    ((1, 0) : ℤ × ℤ) ∉ convolutionFiberLocus id (fun p : ℤ × ℤ => p.1 + p.2) (0 : ℤ) := by
  simp [convolutionFiberLocus]

/-- Degenerate: when the convolution is constant at the origin, `Y♭` is the whole stack.
Catalogue: nt-con-cohomological-correspondence-c-realizing-the-restriction-of. -/
theorem convolutionFiberLocus_const {Z Gr₁₂ Gr : Type*} (ε : Z → Gr₁₂) (o : Gr) :
    convolutionFiberLocus ε (fun _ => o) o = Set.univ := by
  ext
  simp [convolutionFiberLocus]

section Global

variable (F : ShriekSheafFormalism.{w} (Type u))

set_option quotPrecheck false in set_option hygiene false in
/-- Helper notation: `f^*`, as in the module. -/
local notation "pull[" f "]" => F.pull (TypeCat.ofHom f)

set_option quotPrecheck false in set_option hygiene false in
/-- Helper notation: `f_!`, as in the module. -/
local notation "push![" f "]" => F.pushShriek (TypeCat.ofHom f)

/-- `C♭` is an isomorphism when `C^{Gr}♭` is.
Catalogue: nt-con-cohomological-correspondence-c-realizing-restriction-of-the. -/
theorem isIso_flatCorrespondence [∀ X, Preadditive (F.D X)] {Z Z₀ Xv Gr₁₂ Gr Kc : Type u}
    (q : Z → Gr₁₂ × Kc) (π : Gr₁₂ → Gr) (o : Gr)
    (pFlat : convolutionFiberLocus (fun z => (q z).1) π o → Z₀ × Xv)
    (q₀ : Z₀ × Xv → PUnit.{u + 1} × Kc)
    (Fz : F.D Z) (F₀ : F.D Z₀) (IC : F.D Gr₁₂) (S : F.D Kc) (Ev : F.D PUnit.{u + 1})
    (cGr : push![fun _ : ↥(π ⁻¹' {o}) => PUnit.unit.{u + 1}].obj
      (pull[(Subtype.val : ↥(π ⁻¹' {o}) → Gr₁₂)].obj IC) ≅ Ev) (φ : _) (bc : _) (ψ : _) :
    IsIso (flatCorrespondence F q π o pFlat q₀ Fz F₀ IC S Ev cGr.hom φ bc ψ) := by
  unfold flatCorrespondence
  infer_instance

/-- `C♭` factors through `C^{Gr}♭`: it vanishes when `C^{Gr}♭` does.
Catalogue: nt-con-cohomological-correspondence-c-realizing-restriction-of-the. -/
theorem flatCorrespondence_eq_zero [∀ X, Preadditive (F.D X)] [∀ X, MonoidalPreadditive (F.D X)]
    [∀ (X Y : Type u) (f : X ⟶ Y), (F.pull f).PreservesZeroMorphisms]
    {Z Z₀ Xv Gr₁₂ Gr Kc : Type u} (q : Z → Gr₁₂ × Kc) (π : Gr₁₂ → Gr) (o : Gr)
    (pFlat : convolutionFiberLocus (fun z => (q z).1) π o → Z₀ × Xv)
    (q₀ : Z₀ × Xv → PUnit.{u + 1} × Kc)
    (Fz : F.D Z) (F₀ : F.D Z₀) (IC : F.D Gr₁₂) (S : F.D Kc) (Ev : F.D PUnit.{u + 1})
    (cGr : push![fun _ : ↥(π ⁻¹' {o}) => PUnit.unit.{u + 1}].obj
      (pull[(Subtype.val : ↥(π ⁻¹' {o}) → Gr₁₂)].obj IC) ⟶ Ev) (φ : _) (bc : _) (ψ : _)
    (h : cGr = 0) : flatCorrespondence F q π o pFlat q₀ Fz F₀ IC S Ev cGr φ bc ψ = 0 := by
  unfold flatCorrespondence
  rw [h]
  simp

/-- `C_F` is `F₁^{deg v}` under `𝟙_! ≅ 𝟭`.
Catalogue: nt-con-construction-of-the-cohomological-correspondence-c-f-realizi. -/
theorem pushShriekId_inv_comp_frobeniusPowerCorrespondence [∀ X, Preadditive (F.D X)]
    {Z Z' : Type u} (fr : Z → Z') (K' : F.D Z') (K : F.D Z) (φ : pull[fr].obj K' ≅ K) :
    (F.pushShriekId Z).inv.app _ ≫ frobeniusPowerCorrespondence F fr K' K φ = φ.hom := by
  simp [frobeniusPowerCorrespondence]

/-- `C_F` is an isomorphism.
Catalogue: nt-con-construction-of-the-cohomological-correspondence-c-f-realizi. -/
theorem isIso_frobeniusPowerCorrespondence [∀ X, Preadditive (F.D X)] {Z Z' : Type u}
    (fr : Z → Z') (K' : F.D Z') (K : F.D Z) (φ : pull[fr].obj K' ≅ K) :
    IsIso (frobeniusPowerCorrespondence F fr K' K φ) := by
  unfold frobeniusPowerCorrespondence
  infer_instance

/-- Twisting `F₁^{deg v}` by an automorphism `u` of `F` composes `C_F` with `u`.
Catalogue: nt-con-construction-of-the-cohomological-correspondence-c-f-realizi. -/
theorem frobeniusPowerCorrespondence_trans [∀ X, Preadditive (F.D X)] {Z Z' : Type u}
    (fr : Z → Z') (K' : F.D Z') (K : F.D Z) (φ : (F.pull (TypeCat.ofHom fr)).obj K' ≅ K)
    (u : K ≅ K) :
    frobeniusPowerCorrespondence F fr K' K (φ ≪≫ u) =
      frobeniusPowerCorrespondence F fr K' K φ ≫ u.hom := by
  simp [frobeniusPowerCorrespondence]

/-- `C♯` is an isomorphism when `C^{Gr}♯` is.
Catalogue: nt-con-construction-of-the-cohomological-correspondence-c-realizing. -/
theorem isIso_sharpCorrespondence [∀ X, Preadditive (F.D X)] {Z Z₀ Xv Gr₂₁ Gr Kc : Type u}
    (q : Z → Gr₂₁ × Kc) (π : Gr₂₁ → Gr) (o : Gr)
    (pSharp : convolutionFiberLocus (fun z => (q z).1) π o → Z₀ × Xv)
    (q₀ : Z₀ × Xv → PUnit.{u + 1} × Kc)
    (Fz : F.D Z) (F₀ : F.D Z₀) (IC : F.D Gr₂₁) (S : F.D Kc) (Ev : F.D PUnit.{u + 1})
    (cGr : push![(Subtype.val : ↥(π ⁻¹' {o}) → Gr₂₁)].obj
      (pull[fun _ : ↥(π ⁻¹' {o}) => PUnit.unit.{u + 1}].obj Ev) ≅ IC) (ψ : _) (bc : _) (φ : _) :
    IsIso (sharpCorrespondence F q π o pSharp q₀ Fz F₀ IC S Ev cGr.hom ψ bc φ) := by
  unfold sharpCorrespondence
  infer_instance

/-- `C♯` factors through `C^{Gr}♯`: it vanishes when `C^{Gr}♯` does.
Catalogue: nt-con-construction-of-the-cohomological-correspondence-c-realizing. -/
theorem sharpCorrespondence_eq_zero [∀ X, Preadditive (F.D X)] [∀ X, MonoidalPreadditive (F.D X)]
    [∀ (X Y : Type u) (f : X ⟶ Y), (F.pull f).PreservesZeroMorphisms]
    {Z Z₀ Xv Gr₂₁ Gr Kc : Type u} (q : Z → Gr₂₁ × Kc) (π : Gr₂₁ → Gr) (o : Gr)
    (pSharp : convolutionFiberLocus (fun z => (q z).1) π o → Z₀ × Xv)
    (q₀ : Z₀ × Xv → PUnit.{u + 1} × Kc)
    (Fz : F.D Z) (F₀ : F.D Z₀) (IC : F.D Gr₂₁) (S : F.D Kc) (Ev : F.D PUnit.{u + 1})
    (cGr : push![(Subtype.val : ↥(π ⁻¹' {o}) → Gr₂₁)].obj
      (pull[fun _ : ↥(π ⁻¹' {o}) => PUnit.unit.{u + 1}].obj Ev) ⟶ IC) (ψ : _) (bc : _) (φ : _)
    (h : cGr = 0) : sharpCorrespondence F q π o pSharp q₀ Fz F₀ IC S Ev cGr ψ bc φ = 0 := by
  unfold sharpCorrespondence
  rw [h]
  simp

variable {E LG : Type u} [Field E] [Group LG]

/-- Degenerate `V = 𝟙` (`δ_𝟙` invertible), with `π` of invertible counit: `C^{Gr}♯` is an
isomorphism.
Catalogue: nt-con-cohomological-correspondence-c-gr-associated-to-the-coevalua. -/
theorem localModelCoevCorrespondence_unit_isIso {Gr₂₁ Gr : Type u} (S : FDRep E LG ⥤ F.D Gr)
    (π : Gr₂₁ → Gr) (o : Gr) (IC : F.D Gr₂₁) (Ev : F.D PUnit.{u + 1}) (fusion : _) (unit : _)
    (bc : _) (counit : pull[π].obj (push![π].obj IC) ⟶ IC) [IsIso counit] :
    IsIso (localModelCoevCorrespondence F S π o IC (𝟙_ _) (𝟙_ _) Ev fusion unit bc counit) := by
  have : IsIso (η_ (𝟙_ (FDRep E LG)) (𝟙_ (FDRep E LG))) := by
    change IsIso (ρ_ _).inv
    infer_instance
  unfold localModelCoevCorrespondence
  infer_instance

/-- `C^{Gr}♯` factors through `S(δ_V)`: it vanishes when `S(δ_V) = 0`.
Catalogue: nt-con-cohomological-correspondence-c-gr-associated-to-the-coevalua. -/
theorem localModelCoevCorrespondence_eq_zero [∀ X, Preadditive (F.D X)]
    [∀ (X Y : Type u) (f : X ⟶ Y), (F.pull f).PreservesZeroMorphisms] {Gr₂₁ Gr : Type u}
    (S : FDRep E LG ⥤ F.D Gr) (π : Gr₂₁ → Gr) (o : Gr) (IC : F.D Gr₂₁) (V Vd : FDRep E LG)
    [ExactPairing V Vd] (Ev : F.D PUnit.{u + 1}) (fusion : _) (unit : _) (bc : _)
    (counit : pull[π].obj (push![π].obj IC) ⟶ IC) (h : S.map (η_ V Vd) = 0) :
    localModelCoevCorrespondence F S π o IC V Vd Ev fusion unit bc counit = 0 := by
  unfold localModelCoevCorrespondence
  rw [h]
  simp

/-- `C_n(𝟙)` is creation, then `Π_j F_j^{deg v}`, then annihilation.
Catalogue: nt-con-the-morphism-c-n-u-on-cohomology-sheaves-of-chtoucas-via-cre. -/
theorem creationFrobeniusAnnihilation_id {B Γ₀ Γ Γ' : Type u} [Group Γ₀] [Group Γ] [Group Γ']
    (H H' : FDRep E (Γ₀ × (Γ × Γ')) ⥤ F.D B) {A A' : F.D B} (W : FDRep E Γ₀) (Vn : FDRep E Γ)
    (Vd : FDRep E Γ') (c : _) (fr : _) (a : _) :
    creationFrobeniusAnnihilation F H H' (A := A) (A' := A') W Vn Vd (𝟙 Vn) c fr a =
      c ≫ fr ≫ a := by
  simp [creationFrobeniusAnnihilation]

/-- `C_n(0) = 0`: `C_n(U)` reads `U` through `H(Id_W ⊠ U ⊠ Id)`.
Catalogue: nt-con-the-morphism-c-n-u-on-cohomology-sheaves-of-chtoucas-via-cre. -/
theorem creationFrobeniusAnnihilation_zero [∀ X, Preadditive (F.D X)] {B Γ₀ Γ Γ' : Type u}
    [Group Γ₀] [Group Γ] [Group Γ'] (H H' : FDRep E (Γ₀ × (Γ × Γ')) ⥤ F.D B)
    [H.PreservesZeroMorphisms] {A A' : F.D B} (W : FDRep E Γ₀) (Vn : FDRep E Γ) (Vd : FDRep E Γ')
    (c : _) (fr : _) (a : _) :
    creationFrobeniusAnnihilation F H H' (A := A) (A' := A') W Vn Vd 0 c fr a = 0 := by
  simp [creationFrobeniusAnnihilation]

/-- Non-scalar `U`, diagonal encoding (`n = 1`, `Γ = Ĝ`, `Vn = V ⊗ V`): the swap `β_ V V` of the
legs `0, 1` fills the `U` slot, and `C_1(𝟙 - β_ V V) = C_1(𝟙) - C_1(β_ V V)`.
Catalogue: nt-con-the-morphism-c-n-u-on-cohomology-sheaves-of-chtoucas-via-cre. -/
theorem creationFrobeniusAnnihilation_one_sub_braiding [∀ X, Preadditive (F.D X)]
    {B Γ₀ Γ' : Type u} [Group Γ₀] [Group Γ'] (H H' : FDRep E (Γ₀ × (LG × Γ')) ⥤ F.D B)
    [H.Additive] {A A' : F.D B} (W : FDRep E Γ₀) (V : FDRep E LG) (Vd : FDRep E Γ')
    (c : _) (fr : _) (a : _) :
    creationFrobeniusAnnihilation F H H' (A := A) (A' := A') W (V ⊗ V) Vd
        (𝟙 _ - (β_ V V).hom) c fr a =
      creationFrobeniusAnnihilation F H H' W (V ⊗ V) Vd (𝟙 _) c fr a -
        creationFrobeniusAnnihilation F H H' W (V ⊗ V) Vd (β_ V V).hom c fr a := by
  have hr : ∀ {X Y Z : FDRep E (LG × Γ')} (f g : Y ⟶ Z), (f - g) ▷ X = f ▷ X - g ▷ X :=
    fun f g => (tensorRight _).map_sub (f := f) (g := g)
  have hl : ∀ {X Y Z : FDRep E (Γ₀ × (LG × Γ'))} (f g : Y ⟶ Z), X ◁ (f - g) = X ◁ f - X ◁ g :=
    fun f g => (tensorLeft _).map_sub (f := f) (g := g)
  simp only [creationFrobeniusAnnihilation, Functor.map_sub, hr, hl, Preadditive.sub_comp,
    Preadditive.comp_sub]

set_option quotPrecheck false in
/-- Helper notation: `W ⊠ (Vn ⊠ V*ₙ)`, a representation of `Γ₀ × (Γ × Γ')`, with the groups
written out. -/
local notation "WVV[" Γ₀ ", " Γ ", " Γ' "; " W ", " Vn ", " Vd "]" =>
  (Action.res (FGModuleCat _) (MonoidHom.fst Γ₀ (Γ × Γ'))).obj W ⊗
    (Action.res (FGModuleCat _) (MonoidHom.snd Γ₀ (Γ × Γ'))).obj
      ((Action.res (FGModuleCat _) (MonoidHom.fst Γ Γ')).obj Vn ⊗
        (Action.res (FGModuleCat _) (MonoidHom.snd Γ Γ')).obj Vd)

/-- `n = 1`: the creation and annihilation slots of `C_1(U)` take the source's data,
`creationMorphism` at `δ_V = η_ V V*` and `annihilationMorphism` at `ev_V` (through
`ζ : (V ⊠ V*)^{ζ_J} ≅ V ⊗ V*` and the leg re-indexings `e`, `e'`); `δ_V` then enters first and
`ev_V` last, with `U` and `Π_j F_j^{deg v}` between them.
Catalogue: nt-con-the-morphism-c-n-u-on-cohomology-sheaves-of-chtoucas-via-cre. -/
theorem creationFrobeniusAnnihilation_one {X I J Γ₀ Γ Γ' : Type u} [Group Γ₀] [Group Γ] [Group Γ']
    (H₀ H₀' : FDRep E (I → LG) ⥤ F.D (I → X))
    (H₁ H₁' : FDRep E ((I → LG) × LG) ⥤ F.D ((I → X) × X))
    (H₂ H₂' : FDRep E ((I → LG) × (J → LG)) ⥤ F.D ((I → X) × (J → X)))
    (W₀ : FDRep E (I → LG)) (U₂ : FDRep E (J → LG)) (V Vd : FDRep E LG) [ExactPairing V Vd]
    (ζ : (Action.res (FGModuleCat E) (Pi.constMonoidHom J LG)).obj U₂ ≅ V ⊗ Vd)
    (coal₀ : _) (coal : _) (coal₀' : _) (coal' : _)
    (H H' : FDRep E (Γ₀ × (Γ × Γ')) ⥤ F.D ((I → X) × X)) (W : FDRep E Γ₀) (Vn : FDRep E Γ)
    (Vdn : FDRep E Γ') (U : Vn ⟶ Vn) (e : _ ≅ H.obj WVV[Γ₀, Γ, Γ'; W, Vn, Vdn])
    (e' : H'.obj WVV[Γ₀, Γ, Γ'; W, Vn, Vdn] ≅ _)
    (frob : H.obj WVV[Γ₀, Γ, Γ'; W, Vn, Vdn] ⟶ H'.obj WVV[Γ₀, Γ, Γ'; W, Vn, Vdn]) :
    creationFrobeniusAnnihilation F H H' W Vn Vdn U
        (creationMorphism F H₀ H₁ H₂ W₀ U₂ (η_ V Vd ≫ ζ.inv) coal₀ coal ≫ e.hom) frob
        (e'.hom ≫ annihilationMorphism F H₀' H₁' H₂' W₀ U₂
          (ζ.hom ≫ (β_ V Vd).hom ≫ ε_ V Vd) coal₀' coal') =
      coal₀.hom ≫ H₁.map ((Action.res (FGModuleCat E) (MonoidHom.fst (I → LG) LG)).obj W₀ ◁
          (Action.res (FGModuleCat E) (MonoidHom.snd (I → LG) LG)).map (η_ V Vd ≫ ζ.inv)) ≫
        (coal.inv ≫ e.hom ≫
          H.map ((Action.res (FGModuleCat E) (MonoidHom.fst Γ₀ (Γ × Γ'))).obj W ◁
            (Action.res (FGModuleCat E) (MonoidHom.snd Γ₀ (Γ × Γ'))).map
              ((Action.res (FGModuleCat E) (MonoidHom.fst Γ Γ')).map U ▷ _)) ≫
          frob ≫ e'.hom ≫ coal'.hom) ≫
        H₁'.map ((Action.res (FGModuleCat E) (MonoidHom.fst (I → LG) LG)).obj W₀ ◁
          (Action.res (FGModuleCat E) (MonoidHom.snd (I → LG) LG)).map
            (ζ.hom ≫ (β_ V Vd).hom ≫ ε_ V Vd)) ≫ coal₀'.inv := by
  simp only [creationFrobeniusAnnihilation, creationMorphism, annihilationMorphism,
    Category.assoc]

end Global

end ChtoucaEichlerShimuraSanity
