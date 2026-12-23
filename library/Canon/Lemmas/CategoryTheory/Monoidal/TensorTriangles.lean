import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Triangle identities for tensoring with a dual pair, seen through monoidal functors

Let `B` be left dual to `A` in a monoidal category and let monoidal functors `P` and `Q` fix the
two objects and their evaluation and coevaluation.  If `P J ≅ A ⊗ J` and `Q J ≅ B ⊗ J`, the unit and
the counit of tensoring at `J` give maps `J ⟶ P (Q J)` and `Q (P J) ⟶ J` that satisfy the triangle
identities after moving them along `P` and `Q`.  For functors out of a category into a monoidal
category, with `J` the identity and `P`, `Q` restrictions, this is the adjunction of `A ⊗ -` and
`B ⊗ -`.

## Main results

* `CategoryTheory.TensorTriangles.left_triangle`, `CategoryTheory.TensorTriangles.right_triangle`.
* `CategoryTheory.TensorTriangles.fixed_evaluation`,
  `CategoryTheory.TensorTriangles.fixed_coevaluation`: the hypotheses hold for a monoidal functor
  fixing a monoidal functor that the pairing comes from.
* `CategoryTheory.TensorTriangles.app_act`: the component of a monoidal transformation at a
  product with a fixed object.
-/

universe v u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

namespace TensorTriangles

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : C}

section Act

variable (P : C ⥤ C) [P.Monoidal] (eA : P.obj A ≅ A)

/-- A monoidal functor fixing `A` commutes with tensoring with `A`. -/
def act (X : C) : P.obj (A ⊗ X) ≅ A ⊗ P.obj X :=
  (Functor.Monoidal.μIso P A X).symm ≪≫ whiskerRightIso eA _

@[reassoc]
theorem act_naturality {X Y : C} (f : X ⟶ Y) :
    P.map (A ◁ f) ≫ (act P eA Y).hom = (act P eA X).hom ≫ A ◁ P.map f := by
  simp only [act, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, whiskerRightIso_hom,
    ← δ_natural_right_assoc, Category.assoc, whisker_exchange]

@[reassoc]
theorem act_inv_naturality {X Y : C} (f : X ⟶ Y) :
    A ◁ P.map f ≫ (act P eA Y).inv = (act P eA X).inv ≫ P.map (A ◁ f) := by
  rw [Iso.eq_inv_comp, ← act_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

end Act

variable [ExactPairing B A]

variable (A B) in
/-- The unit of tensoring. -/
def unitAt (X : C) : X ⟶ B ⊗ A ⊗ X :=
  (λ_ X).inv ≫ η_ B A ▷ X ≫ (α_ B A X).hom

variable (A B) in
/-- The counit of tensoring. -/
def counitAt (X : C) : A ⊗ B ⊗ X ⟶ X :=
  (α_ A B X).inv ≫ ε_ B A ▷ X ≫ (λ_ X).hom

@[reassoc]
theorem unitAt_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ unitAt A B Y = unitAt A B X ≫ B ◁ A ◁ f := by
  simp only [unitAt, Category.assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right]

@[reassoc]
theorem counitAt_naturality {X Y : C} (f : X ⟶ Y) :
    A ◁ B ◁ f ≫ counitAt A B Y = counitAt A B X ≫ f := by
  simp only [counitAt, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

theorem whiskerLeft_unitAt_counitAt (X : C) :
    A ◁ unitAt A B X ≫ counitAt A B (A ⊗ X) = 𝟙 _ := by
  have h := (tensorLeftAdjunction B A).left_triangle_components X
  simpa [tensorLeftAdjunction, tensorLeftHomEquiv, unitAt, counitAt] using h

theorem unitAt_whiskerLeft_counitAt (X : C) :
    unitAt A B (B ⊗ X) ≫ B ◁ counitAt A B X = 𝟙 _ := by
  have h := (tensorLeftAdjunction B A).right_triangle_components X
  simpa [tensorLeftAdjunction, tensorLeftHomEquiv, unitAt, counitAt] using h

variable {P Q : C ⥤ C} [P.Monoidal] [Q.Monoidal] {eA : P.obj A ≅ A} {eB : P.obj B ≅ B}

/-- A monoidal functor fixing the evaluation carries the counit to the counit. -/
theorem map_counitAt
    (hε : μ P A B ≫ P.map (ε_ B A) ≫ η P = (eA.hom ⊗ₘ eB.hom) ≫ ε_ B A) (X : C) :
    P.map (counitAt A B X) =
      (act P eA (B ⊗ X)).hom ≫ A ◁ (act P eB X).hom ≫ counitAt A B (P.obj X) := by
  have key : μ P A B ▷ P.obj X ≫ P.map (ε_ B A) ▷ P.obj X ≫ η P ▷ P.obj X =
      (eA.hom ⊗ₘ eB.hom) ▷ P.obj X ≫ ε_ B A ▷ P.obj X := by
    simp only [← comp_whiskerRight, hε]
  simp only [counitAt, act, Functor.map_comp, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    whiskerRightIso_hom, reassoc_of% key, tensorHom_def, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  rw [← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle_assoc,
    whisker_exchange_assoc]

/-- A monoidal functor fixing the coevaluation carries the unit to the unit. -/
theorem map_unitAt
    (hη : ε P ≫ P.map (η_ B A) ≫ δ P B A ≫ (eB.hom ⊗ₘ eA.hom) = η_ B A) (X : C) :
    P.map (unitAt A B X) ≫ (act P eB (A ⊗ X)).hom ≫ B ◁ (act P eA X).hom =
      unitAt A B (P.obj X) := by
  have key : ε P ▷ P.obj X ≫ P.map (η_ B A) ▷ P.obj X ≫ δ P B A ▷ P.obj X ≫
      (eB.hom ⊗ₘ eA.hom) ▷ P.obj X = η_ B A ▷ P.obj X := by
    simp only [← comp_whiskerRight, hη]
  simp only [unitAt, act, Functor.map_comp, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor_inv, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    whiskerRightIso_hom, ← key, tensorHom_def, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← associator_naturality_left_assoc,
    ← associator_naturality_middle]

variable {fA : Q.obj A ≅ A} {fB : Q.obj B ≅ B} {J F G : C} (φ : F ≅ A ⊗ J) (ψ : G ≅ B ⊗ J)
  (j : P.obj J ≅ F) (k : Q.obj J ≅ G)

variable (eB) in
/-- The unit at `J`. -/
def unitMap : J ⟶ P.obj G :=
  unitAt A B J ≫ B ◁ (φ.inv ≫ j.inv) ≫ (act P eB J).inv ≫ P.map ψ.inv

variable (fA) in
/-- The counit at `J`. -/
def counitMap : Q.obj F ⟶ J :=
  Q.map φ.hom ≫ (act Q fA J).hom ≫ A ◁ (k.hom ≫ ψ.hom) ≫ counitAt A B J

/-- The left triangle identity. -/
theorem left_triangle
    (hε : μ P A B ≫ P.map (ε_ B A) ≫ η P = (eA.hom ⊗ₘ eB.hom) ≫ ε_ B A) :
    φ.hom ≫ A ◁ (unitMap eB φ ψ j ≫ P.map k.inv) ≫ (act P eA (Q.obj J)).inv ≫
      P.map ((act Q fA J).inv ≫ Q.map φ.inv) ≫ P.map (counitMap fA φ ψ k) ≫ j.hom = 𝟙 F := by
  have hcancel : P.map ((act Q fA J).inv ≫ Q.map φ.inv) ≫ P.map (counitMap fA φ ψ k) =
      P.map (A ◁ (k.hom ≫ ψ.hom)) ≫ P.map (counitAt A B J) := by
    rw [← P.map_comp, ← P.map_comp]
    refine congrArg P.map ?_
    rw [counitMap, Category.assoc, ← Q.map_comp_assoc, Iso.inv_hom_id, Q.map_id, Category.id_comp,
      Iso.inv_hom_id_assoc]
  rw [reassoc_of% hcancel]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, act_inv_naturality_assoc,
    ← P.map_comp_assoc]
  simp only [MonoidalCategory.whiskerLeft_inv_hom_assoc]
  simp only [P.map_comp, Category.assoc, ← act_inv_naturality_assoc]
  rw [map_counitAt hε]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, unitMap, MonoidalCategory.whiskerLeft_comp]
  have h₁ : A ◁ P.map ψ.inv ≫ A ◁ P.map ψ.hom = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← P.map_comp, Iso.inv_hom_id, P.map_id,
      MonoidalCategory.whiskerLeft_id]
  simp only [reassoc_of% h₁, MonoidalCategory.whiskerLeft_inv_hom_assoc, counitAt_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [counitAt_naturality, reassoc_of% whiskerLeft_unitAt_counitAt (A := A) (B := B) J]
  simp

/-- The right triangle identity. -/
theorem right_triangle
    (hη : ε Q ≫ Q.map (η_ B A) ≫ δ Q B A ≫ (fB.hom ⊗ₘ fA.hom) = η_ B A) :
    k.inv ≫ Q.map (unitMap eB φ ψ j) ≫ Q.map (P.map ψ.hom ≫ (act P eB J).hom) ≫
      (act Q fB (P.obj J)).hom ≫ B ◁ (Q.map j.hom ≫ counitMap fA φ ψ k) ≫ ψ.inv = 𝟙 G := by
  have hcancel : Q.map (unitMap eB φ ψ j) ≫ Q.map (P.map ψ.hom ≫ (act P eB J).hom) =
      Q.map (unitAt A B J) ≫ Q.map (B ◁ (φ.inv ≫ j.inv)) := by
    rw [← Q.map_comp, ← Q.map_comp]
    refine congrArg Q.map ?_
    simp only [unitMap, Category.assoc, ← P.map_comp_assoc, Iso.inv_hom_id, P.map_id,
      Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hcancel, act_naturality_assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, ← Q.map_comp_assoc, counitMap,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Q.map_id, Category.id_comp]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% map_unitAt hη]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← unitAt_naturality_assoc,
    reassoc_of% unitAt_whiskerLeft_counitAt (A := A) (B := B) J]
  simp

omit [ExactPairing B A] in
/-- The component of a monoidal transformation at a product with an object at which it is the
given identification. -/
theorem app_act {τ : 𝟭 C ⟶ Q ⋙ P} [NatTrans.IsMonoidal τ]
    (hτ : τ.app A ≫ P.map fA.hom ≫ eA.hom = 𝟙 A) (X : C) :
    τ.app (A ⊗ X) = A ◁ τ.app X ≫ (act P eA (Q.obj X)).inv ≫ P.map (act Q fA X).inv := by
  have h : τ.app (A ⊗ X) = (τ.app A ⊗ₘ τ.app X) ≫ μ (Q ⋙ P) A X := by
    have := NatTrans.IsMonoidal.tensor (τ := τ) A X
    simpa using this
  have hA : τ.app A = eA.inv ≫ P.map fA.inv := by
    rw [← cancel_mono (P.map fA.hom ≫ eA.hom), hτ]; simp [← P.map_comp_assoc]
  simp [h, hA, act, tensorHom_def', ← μ_natural_left_assoc, P.map_comp]

omit [ExactPairing B A] in
/-- The component of a monoidal transformation to the identity at a product with an object at
which it is the given identification. -/
theorem app_act' {σ : P ⋙ Q ⟶ 𝟭 C} [NatTrans.IsMonoidal σ]
    (hσ : σ.app B = Q.map eB.hom ≫ fB.hom) (X : C) :
    σ.app (B ⊗ X) =
      Q.map (act P eB X).hom ≫ (act Q fB (P.obj X)).hom ≫ B ◁ σ.app X := by
  have h : μ (P ⋙ Q) B X ≫ σ.app (B ⊗ X) = σ.app B ⊗ₘ σ.app X := by
    have := NatTrans.IsMonoidal.tensor (τ := σ) B X
    simpa using this
  rw [← cancel_epi (μ (P ⋙ Q) B X), h, hσ]
  simp only [Functor.id_obj, act, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv,
    whiskerRightIso_hom, Functor.LaxMonoidal.comp_μ, Category.assoc, ← Q.map_comp_assoc,
    Functor.Monoidal.μ_δ_assoc, tensorHom_def, comp_whiskerRight]
  rw [← μ_natural_left_assoc, Functor.Monoidal.μ_δ_assoc]
  rfl

/-- The two triangle composites of monoidal transformations that are the unit and the counit at
`J`, once their values at `F` and `G` are known. -/
theorem triangles {τ : 𝟭 C ⟶ Q ⋙ P} [NatTrans.IsMonoidal τ] {σ : P ⋙ Q ⟶ 𝟭 C}
    [NatTrans.IsMonoidal σ]
    (hε : μ P A B ≫ P.map (ε_ B A) ≫ η P = (eA.hom ⊗ₘ eB.hom) ≫ ε_ B A)
    (hη : ε Q ≫ Q.map (η_ B A) ≫ δ Q B A ≫ (fB.hom ⊗ₘ fA.hom) = η_ B A)
    (τA : τ.app A ≫ P.map fA.hom ≫ eA.hom = 𝟙 A) (σB : σ.app B = Q.map eB.hom ≫ fB.hom)
    (τJ : τ.app J = unitMap eB φ ψ j ≫ P.map k.inv)
    (σJ : σ.app J = Q.map j.hom ≫ counitMap fA φ ψ k)
    {M N : C} (hM : M = P.obj (Q.obj F)) (hN : Q.obj (P.obj G) = N)
    (d₁ : F ⟶ M) (d₂ : M ⟶ F) (d₃ : G ⟶ N) (d₄ : N ⟶ G)
    (h₁ : τ.app F = d₁ ≫ eqToHom hM)
    (h₂ : P.map (counitMap fA φ ψ k) ≫ j.hom = eqToHom hM.symm ≫ d₂)
    (h₃ : k.inv ≫ Q.map (unitMap eB φ ψ j) = d₃ ≫ eqToHom hN.symm)
    (h₄ : σ.app G = eqToHom hN ≫ d₄) : d₁ ≫ d₂ = 𝟙 F ∧ d₃ ≫ d₄ = 𝟙 G := by
  subst hM hN
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h₁ h₂ h₃ h₄
  constructor
  · have h := left_triangle (fA := fA) φ ψ j k hε
    have hF : τ.app F = φ.hom ≫ τ.app (A ⊗ J) ≫ P.map (Q.map φ.inv) := by
      rw [← Functor.comp_map Q P, ← τ.naturality, Functor.id_map, Iso.hom_inv_id_assoc]
    rw [← h₁, ← h₂, hF, app_act τA J, τJ]
    simp only [Category.assoc, P.map_comp] at h ⊢
    exact h
  · have h := right_triangle (eB := eB) (fA := fA) φ ψ j k hη
    have e := σ.naturality ψ.hom
    simp only [Functor.comp_map, Functor.id_map] at e
    have hG : σ.app G = Q.map (P.map ψ.hom) ≫ σ.app (B ⊗ J) ≫ ψ.inv := by
      rw [reassoc_of% e, Iso.hom_inv_id, Category.comp_id]
    rw [← h₄, ← h₃, hG, app_act' σB J, σJ]
    simp only [Category.assoc, Q.map_comp] at h ⊢
    exact h

section Fixed

variable {W : Type*} [Category W] [MonoidalCategory W] {c : W ⥤ C} [c.Monoidal] (b a : W)
  [ExactPairing b a] {P : C ⥤ C} [P.Monoidal] (e : c ⋙ P ≅ c) [NatTrans.IsMonoidal e.hom]

/-- A monoidal functor fixing a monoidal functor `c` fixes the evaluation of the image of a
pairing under `c`. -/
theorem fixed_evaluation :
    letI := Functor.Monoidal.mapExactPairing c b a
    μ P (c.obj a) (c.obj b) ≫ P.map (ε_ (c.obj b) (c.obj a)) ≫ η P =
      (e.hom.app a ⊗ₘ e.hom.app b) ≫ ε_ (c.obj b) (c.obj a) := by
  let := Functor.Monoidal.mapExactPairing c b a
  have ht := NatTrans.IsMonoidal.tensor (τ := e.hom) a b
  have hu : η (c ⋙ P) = e.hom.app (𝟙_ W) ≫ η c := by
    rw [← cancel_epi (ε (c ⋙ P)), Functor.Monoidal.ε_η, ← Category.assoc,
      NatTrans.IsMonoidal.unit, Functor.Monoidal.ε_η]
  have hu' : P.map (η c) ≫ η P = η (c ⋙ P) := rfl
  have ht' : μ P (c.obj a) (c.obj b) ≫ P.map (μ c a b) = μ (c ⋙ P) a b := rfl
  change μ P (c.obj a) (c.obj b) ≫ P.map (μ c a b ≫ c.map (ε_ b a) ≫ η c) ≫ η P =
    (e.hom.app a ⊗ₘ e.hom.app b) ≫ μ c a b ≫ c.map (ε_ b a) ≫ η c
  rw [← reassoc_of% ht, ← e.hom.naturality_assoc, ← hu, ← hu', ← ht']
  simp

/-- A monoidal functor fixing a monoidal functor `c` fixes the coevaluation of the image of a
pairing under `c`. -/
theorem fixed_coevaluation :
    letI := Functor.Monoidal.mapExactPairing c b a
    ε P ≫ P.map (η_ (c.obj b) (c.obj a)) ≫ δ P (c.obj b) (c.obj a) ≫
        (e.hom.app b ⊗ₘ e.hom.app a) = η_ (c.obj b) (c.obj a) := by
  let := Functor.Monoidal.mapExactPairing c b a
  have ht := NatTrans.IsMonoidal.tensor (τ := e.hom) b a
  have hd : δ (c ⋙ P) b a ≫ (e.hom.app b ⊗ₘ e.hom.app a) = e.hom.app (b ⊗ a) ≫ δ c b a := by
    rw [← cancel_epi (μ (c ⋙ P) b a), Functor.Monoidal.μ_δ_assoc, ← Category.assoc, ht,
      Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hu : ε (c ⋙ P) ≫ e.hom.app (𝟙_ W) = ε c := NatTrans.IsMonoidal.unit
  have hd' : P.map (δ c b a) ≫ δ P (c.obj b) (c.obj a) = δ (c ⋙ P) b a := rfl
  have hu' : ε P ≫ P.map (ε c) = ε (c ⋙ P) := rfl
  change ε P ≫ P.map (ε c ≫ c.map (η_ b a) ≫ δ c b a) ≫ δ P (c.obj b) (c.obj a) ≫
    (e.hom.app b ⊗ₘ e.hom.app a) = ε c ≫ c.map (η_ b a) ≫ δ c b a
  simp only [P.map_comp, Category.assoc]
  rw [reassoc_of% hd', reassoc_of% hu', hd, ← hu]
  exact (congrArg (ε (c ⋙ P) ≫ ·) (e.hom.naturality_assoc (η_ b a) _)).trans
    (Category.assoc _ _ _).symm

/-- The triangle composites when the pairing comes from a monoidal functor that `P` and `Q`
fix. -/
theorem triangles_fixed {Q : C ⥤ C} [Q.Monoidal] (e' : c ⋙ Q ≅ c) [NatTrans.IsMonoidal e'.hom]
    {J F G : C} (φ : F ≅ c.obj a ⊗ J) (ψ : G ≅ c.obj b ⊗ J) (j : P.obj J ≅ F) (k : Q.obj J ≅ G)
    {τ : 𝟭 C ⟶ Q ⋙ P} [NatTrans.IsMonoidal τ] {σ : P ⋙ Q ⟶ 𝟭 C} [NatTrans.IsMonoidal σ]
    (τA : τ.app (c.obj a) ≫ P.map (e'.hom.app a) ≫ e.hom.app a = 𝟙 (c.obj a))
    (σB : σ.app (c.obj b) = Q.map (e.hom.app b) ≫ e'.hom.app b) :
    letI := Functor.Monoidal.mapExactPairing c b a
    τ.app J = unitMap (P := P) (eB := e.app b) φ ψ j ≫ P.map k.inv →
    σ.app J = Q.map j.hom ≫ counitMap (Q := Q) (fA := e'.app a) φ ψ k →
    ∀ {M N : C} (hM : M = P.obj (Q.obj F)) (hN : Q.obj (P.obj G) = N)
      (d₁ : F ⟶ M) (d₂ : M ⟶ F) (d₃ : G ⟶ N) (d₄ : N ⟶ G),
      τ.app F = d₁ ≫ eqToHom hM →
      P.map (counitMap (Q := Q) (fA := e'.app a) φ ψ k) ≫ j.hom = eqToHom hM.symm ≫ d₂ →
      k.inv ≫ Q.map (unitMap (P := P) (eB := e.app b) φ ψ j) = d₃ ≫ eqToHom hN.symm →
      σ.app G = eqToHom hN ≫ d₄ → d₁ ≫ d₂ = 𝟙 F ∧ d₃ ≫ d₄ = 𝟙 G :=
  letI := Functor.Monoidal.mapExactPairing c b a
  fun τJ σJ {_ _} hM hN d₁ d₂ d₃ d₄ => triangles (eA := e.app a) (eB := e.app b) (fA := e'.app a)
    (fB := e'.app b) φ ψ j k (fixed_evaluation b a e) (fixed_coevaluation b a e') τA σB τJ σJ hM hN
    d₁ d₂ d₃ d₄

end Fixed

end TensorTriangles

end CategoryTheory
