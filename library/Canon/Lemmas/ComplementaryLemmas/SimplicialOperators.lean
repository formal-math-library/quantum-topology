import Canon.Lemmas.ComplementaryLemmas.SimplicialLevel

/-!
# Operators on the simplices of a simplicial symmetric monoidal category

Let `C` be a simplicial category with a weakly compatible symmetric monoidal structure. For a map
`f` of finite pointed sets, the `n`-simplices of the mapping spaces from the tensor products over
the fibres of `f` to the objects of a second family compose: the factors are regrouped by the
braiding, associators and unitors, and the simplices are multiplied and composed
(`LevelCat.compOperator`). This composition has identities and is associative.
-/

universe v u

open CategoryTheory MonoidalCategory SimplicialCategory Opposite

noncomputable section

namespace ComplementaryLemmas

open SymmetricCoherence

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [MonoidalCategory C]
  [SymmetricCategory C] {h : WeaklyCompatibleSymmetric C} {n : SimplexCategoryᵒᵖ}

namespace LevelCat

/-- The braiding is natural for simplices. -/
theorem tensorHom_braiding {X X' Y Y' : C}
    (f : (of X : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of X')
    (g : (of Y : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of Y') :
    (f ⊗ₘ g) ≫ (ofCategory _ n).map (β_ X' Y').hom =
      (ofCategory _ n).map (β_ X Y).hom ≫ (g ⊗ₘ f) := by
  exact app_eq (h.braiding_naturality X X' Y Y') (f, g)

/-- The interchange of the first two factors is natural for simplices. -/
theorem tensorHom_swapHead {A A' B B' D D' : C}
    (f : (of A : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of A')
    (g : (of B : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of B')
    (k : (of D : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of D') :
    (f ⊗ₘ (g ⊗ₘ k)) ≫ (ofCategory _ n).map (swapHead A' B' D') =
      (ofCategory _ n).map (swapHead A B D) ≫ (g ⊗ₘ (f ⊗ₘ k)) := by
  have h' {A A' B B' D D' : LevelCat h.toWeaklyCompatibleMonoidal n} {f : A ⟶ A'} {g : B ⟶ B'}
      {k : D ⟶ D'} {b : A ⊗ B ⟶ B ⊗ A} {b' : A' ⊗ B' ⟶ B' ⊗ A'}
      (e : (f ⊗ₘ g) ≫ b' = b ≫ (g ⊗ₘ f)) :
      (f ⊗ₘ (g ⊗ₘ k)) ≫ (α_ A' B' D').inv ≫ b' ▷ D' ≫ (α_ B' A' D').hom =
        ((α_ A B D).inv ≫ b ▷ D ≫ (α_ B A D).hom) ≫ (g ⊗ₘ (f ⊗ₘ k)) := by
    have e' : b ▷ D ≫ ((g ⊗ₘ f) ⊗ₘ k) = ((f ⊗ₘ g) ⊗ₘ k) ≫ b' ▷ D' := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e,
        Category.id_comp, Category.comp_id]
    simp only [Category.assoc]
    rw [← associator_naturality, reassoc_of% e', ← associator_inv_naturality_assoc]
  have e (A B D : C) : (ofCategory h.toWeaklyCompatibleMonoidal n).map (swapHead A B D) =
      (α_ (of A) (of B) (of D)).inv ≫ (ofCategory _ n).map (β_ A B).hom ▷ of D ≫
        (α_ (of B) (of A) (of D)).hom :=
    ((ofCategory _ n).map_comp _ _).trans (congrArg (_ ≫ ·) (((ofCategory _ n).map_comp _ _).trans
      (congrArg (· ≫ _) (ofCategory_map_whiskerRight _ _))))
  exact (congrArg (_ ≫ ·) (e A' B' D')).trans
    ((h' (tensorHom_braiding f g)).trans (congrArg (· ≫ _) (e A B D).symm))

section Lists

variable {ι : Type*} {X Y : ι → C}
  (φ : ∀ i, (of (X i) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Y i))

/-- Interchanges of neighbouring factors are natural for simplices. -/
theorem listMap_pathHom {l l' : List ι} (p : Path l l') :
    listMap φ l ≫ (ofCategory _ n).map (p.hom Y) =
      (ofCategory _ n).map (p.hom X) ≫ listMap φ l' := by
  induction p with
  | refl l =>
    exact ((congrArg (_ ≫ ·) ((ofCategory _ n).map_id _)).trans (Category.comp_id _)).trans
      ((congrArg (· ≫ _) ((ofCategory _ n).map_id _)).trans (Category.id_comp _)).symm
  | cons a p ih =>
    have h' {A A' L L' M M' : LevelCat h.toWeaklyCompatibleMonoidal n} (f : A ⟶ A') {p : L ⟶ L'}
        {q : M ⟶ M'} {g : L ⟶ M} {g' : L' ⟶ M'} (h : g ≫ q = p ≫ g') :
        (f ⊗ₘ g) ≫ A' ◁ q = A ◁ p ≫ (f ⊗ₘ g') := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
        Category.id_comp, Category.comp_id]
    exact (congrArg (_ ≫ ·) (ofCategory_map_whiskerLeft _ _)).trans
      ((h' _ ih).trans (congrArg (· ≫ _) (ofCategory_map_whiskerLeft _ _).symm))
  | swap a b l => exact tensorHom_swapHead _ _ _
  | trans p q ih ih' =>
    have h' {A B D A' B' D' : LevelCat h.toWeaklyCompatibleMonoidal n} {f : A ⟶ A'} {g : B ⟶ B'}
        {k : D ⟶ D'} {p : A ⟶ B} {q : B ⟶ D} {p' : A' ⟶ B'} {q' : B' ⟶ D'} (e : f ≫ p' = p ≫ g)
        (e' : g ≫ q' = q ≫ k) : f ≫ p' ≫ q' = (p ≫ q) ≫ k := by
      rw [reassoc_of% e, e', Category.assoc]
    exact (congrArg (_ ≫ ·) ((ofCategory _ n).map_comp _ _)).trans
      ((h' ih ih').trans (congrArg (· ≫ _) ((ofCategory _ n).map_comp _ _).symm))

end Lists

variable {p q r s : ℕ}

/-- The regrouping isomorphism is natural for simplices. -/
theorem listMap_regroupFibres (f : FinPointed.of p ⟶ FinPointed.of q)
    (g : FinPointed.of q ⟶ FinPointed.of r) {X Y : Fin p → C}
    (φ : ∀ i, (of (X i) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Y i)) (k : Fin r) :
    listMap φ (FinPointed.fibreList (f ≫ g) k) ≫ (ofCategory _ n).map (regroup f g Y k).hom =
      (ofCategory _ n).map (regroup f g X k).hom ≫
        listMap (fun j => listMap φ (FinPointed.fibreList f j)) (FinPointed.fibreList g k) := by
  have h' {A B D A' B' D' : LevelCat h.toWeaklyCompatibleMonoidal n} {f : A ⟶ A'} {g : B ⟶ B'}
      {k : D ⟶ D'} {p : A ⟶ B} {q : B ⟶ D} {p' : A' ⟶ B'} {q' : B' ⟶ D'} (e : f ≫ p' = p ≫ g)
      (e' : g ≫ q' = q ≫ k) : f ≫ p' ≫ q' = (p ≫ q) ≫ k := by
    rw [reassoc_of% e, e', Category.assoc]
  obtain ⟨w, hw⟩ := exists_regroup_eq C f g k
  rw [hw X, hw Y]
  exact (congrArg (_ ≫ ·) ((ofCategory _ n).map_comp _ _)).trans
    ((h' (listMap_pathHom φ w) (listMap_regroup φ _ _)).trans
      (congrArg (· ≫ _) ((ofCategory _ n).map_comp _ _).symm))

/-- The composite of simplices over maps `f` and `g` of finite pointed sets: the factors are
regrouped, and the simplices multiplied and composed. -/
def compOperator {f : FinPointed.of p ⟶ FinPointed.of q} {g : FinPointed.of q ⟶ FinPointed.of r}
    {X : Fin p → C} {Y : Fin q → C} {Z : Fin r → C}
    (φ : ∀ j, (of (fibreTensor f X j) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Y j))
    (ψ : ∀ k, (of (fibreTensor g Y k) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Z k))
    (k : Fin r) :
    (of (fibreTensor (f ≫ g) X k) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Z k) :=
  (ofCategory _ n).map (regroup f g X k).hom ≫ listMap φ (FinPointed.fibreList g k) ≫ ψ k

variable (h n) in
/-- The simplices over the identity that are the identities of this composition. -/
def idOperator (X : Fin p → C) (j : Fin p) :
    (of (fibreTensor (𝟙 (FinPointed.of p)) X j) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶
      of (X j) :=
  (ofCategory _ n).map (fibreTensorIdHom X j)

theorem id_compOperator {g : FinPointed.of p ⟶ FinPointed.of r} {X : Fin p → C} {Z : Fin r → C}
    (ψ : ∀ k, (of (fibreTensor g X k) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Z k)) :
    compOperator (idOperator h n X) ψ = ψ := by
  funext k
  have h' {A B D : LevelCat h.toWeaklyCompatibleMonoidal n} {p : A ⟶ B} {q : B ⟶ A}
      (e : p ≫ q = 𝟙 A) (f : A ⟶ D) : p ≫ q ≫ f = f := by
    rw [reassoc_of% e]
  refine (congrArg (fun t => _ ≫ t ≫ ψ k) (ofCategory_map_listTensorMap _ _).symm).trans
    (h' (((ofCategory _ n).map_comp _ _).symm.trans ((congrArg (ofCategory _ n).map
      (regroup_id_left g X k)).trans ((ofCategory _ n).map_id _))) (ψ k))

/-- Dropping the unit behind a single factor is natural for simplices. -/
theorem listMap_singletonHom {ι : Type*} {X Y : ι → C}
    (φ : ∀ i, (of (X i) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Y i)) {l : List ι} {j : ι}
    (hl : l = [j]) : listMap φ l ≫ (ofCategory _ n).map (listTensorSingletonHom Y hl) =
      (ofCategory _ n).map (listTensorSingletonHom X hl) ≫ φ j := by
  subst hl
  have h' {A B : LevelCat h.toWeaklyCompatibleMonoidal n} (f : A ⟶ B) :
      (f ⊗ₘ 𝟙 (𝟙_ _)) ≫ (ρ_ B).hom = (ρ_ A).hom ≫ f := by simp
  have e (X : ι → C) : (ofCategory h.toWeaklyCompatibleMonoidal n).map
      (listTensorSingletonHom X (rfl : [j] = [j])) = (ρ_ (of (X j))).hom :=
    congrArg (ofCategory _ n).map (Category.id_comp _)
  exact (congrArg (_ ≫ ·) (e Y)).trans ((h' (φ j)).trans (congrArg (· ≫ _) (e X).symm))

theorem compOperator_id {f : FinPointed.of p ⟶ FinPointed.of q} {X : Fin p → C} {Y : Fin q → C}
    (φ : ∀ j, (of (fibreTensor f X j) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Y j)) :
    compOperator φ (idOperator h n Y) = φ := by
  funext j
  have h' {A B D : LevelCat h.toWeaklyCompatibleMonoidal n} {p : A ⟶ B} {q : B ⟶ A}
      (e : p ≫ q = 𝟙 A) (f : A ⟶ D) : p ≫ q ≫ f = f := by
    rw [reassoc_of% e]
  exact (congrArg (_ ≫ ·) (listMap_singletonHom φ _)).trans
    (h' (((ofCategory _ n).map_comp _ _).symm.trans ((congrArg (ofCategory _ n).map
      (regroup_id_right f X j)).trans ((ofCategory _ n).map_id _))) (φ j))

theorem compOperator_assoc {f : FinPointed.of p ⟶ FinPointed.of q}
    {g : FinPointed.of q ⟶ FinPointed.of r} {k : FinPointed.of r ⟶ FinPointed.of s}
    {W : Fin p → C} {X : Fin q → C} {Y : Fin r → C} {Z : Fin s → C}
    (φ : ∀ j, (of (fibreTensor f W j) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (X j))
    (χ : ∀ j, (of (fibreTensor g X j) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Y j))
    (ψ : ∀ j, (of (fibreTensor k Y j) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Z j)) :
    compOperator (compOperator φ χ) ψ = compOperator φ (compOperator χ ψ) := by
  funext t
  have h' {A B D E F G D' E' : LevelCat h.toWeaklyCompatibleMonoidal n} {p : A ⟶ B} {r : B ⟶ D}
      {f : D ⟶ E} {g : E ⟶ F} {k : F ⟶ G} {s : A ⟶ D'} {t : D' ⟶ D} {f' : D' ⟶ E'}
      {t' : E' ⟶ E} (h₁ : f' ≫ t' = t ≫ f) (h₂ : p ≫ r = s ≫ t) :
      p ≫ (r ≫ f ≫ g) ≫ k = s ≫ f' ≫ t' ≫ g ≫ k := by
    simp only [Category.assoc]
    rw [reassoc_of% h₂, reassoc_of% h₁]
  refine (congrArg (fun f => _ ≫ f ≫ ψ t) ((listMap_comp _ _ _).trans (congrArg₂ (· ≫ ·)
    (ofCategory_map_listTensorMap _ _).symm (listMap_comp _ _ _)))).trans
      (h' (listMap_regroupFibres g k φ t) ?_)
  exact ((ofCategory _ n).map_comp _ _).symm.trans ((congrArg (ofCategory _ n).map
    (regroup_assoc f g k W t)).trans ((ofCategory _ n).map_comp _ _))

section Operators

variable {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)

/-- The operators of the simplicial structure keep identities. -/
theorem restrict_idOperator (X : Fin p → C) (j : Fin p) :
    restrict θ (idOperator h n X j) = idOperator h m X j :=
  restrict_ofCategory_map θ _

/-- The operators of the simplicial structure keep composites. -/
theorem restrict_compOperator {f : FinPointed.of p ⟶ FinPointed.of q}
    {g : FinPointed.of q ⟶ FinPointed.of r} {X : Fin p → C} {Y : Fin q → C} {Z : Fin r → C}
    (φ : ∀ j, (of (fibreTensor f X j) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Y j))
    (ψ : ∀ k, (of (fibreTensor g Y k) : LevelCat h.toWeaklyCompatibleMonoidal n) ⟶ of (Z k))
    (k : Fin r) : restrict θ (compOperator φ ψ k) =
      compOperator (fun j => restrict θ (φ j)) (fun k => restrict θ (ψ k)) k :=
  (restrict_comp θ _ _).trans (congrArg₂ (· ≫ ·) (restrict_ofCategory_map θ _)
    ((restrict_comp θ _ _).trans (congrArg (· ≫ _) (restrict_listMap θ _ _))))

end Operators

/-- The composite of morphisms is the composite of the degenerate simplices. -/
theorem compOperator_ofCategory {f : FinPointed.of p ⟶ FinPointed.of q}
    {g : FinPointed.of q ⟶ FinPointed.of r} {X : Fin p → C} {Y : Fin q → C} {Z : Fin r → C}
    (φ : ∀ j, fibreTensor f X j ⟶ Y j) (ψ : ∀ k, fibreTensor g Y k ⟶ Z k) (k : Fin r) :
    compOperator (fun j => (ofCategory h.toWeaklyCompatibleMonoidal n).map (φ j))
        (fun k => (ofCategory _ n).map (ψ k)) k =
      (ofCategory _ n).map ((regroup f g X k).hom ≫
        listTensorMap φ (FinPointed.fibreList g k) ≫ ψ k) :=
  (congrArg (fun t => _ ≫ t ≫ _) (ofCategory_map_listTensorMap φ _).symm).trans
    (((ofCategory _ n).map_comp _ _).trans (congrArg (_ ≫ ·) ((ofCategory _ n).map_comp _ _))).symm

end LevelCat

end ComplementaryLemmas
