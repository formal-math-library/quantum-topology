import Canon.Lemmas.ComplementaryLemmas.SymmetricCoherence.Basic

/-!
# The standard regrouping of tensor products in a symmetric monoidal category

For maps `f`, `g` of finite pointed sets, the factors `X i` with `g (f i) = k` can first be
multiplied over the fibres of `f` and then over the fibre of `g`. In a symmetric monoidal category
the two tensor products are isomorphic by interchanges of neighbours, associators and unitors
(`regroup`), and by coherence there is only one such isomorphism (`eq_regroup`). These standard
isomorphisms are natural, respect composition, and are the braiding for a transposition.
-/

universe v w

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.SymmetricCoherence

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

variable {n m l r : ℕ}

/-- The presentation of the factors `⊗_{f i = j} X i` of a regrouped tensor product. -/
abbrev fibrePres (f : FinPointed.of n ⟶ FinPointed.of m) (X : Fin n → C) (j : Fin m) :
    fibreTensor f X j ≅ listTensor X (FinPointed.fibreList f j) :=
  Iso.refl _

section Rearrangement

variable (C) {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- The identification of two equal words is a chain of interchanges. -/
theorem exists_path_cast {l m : List ι} (h : l = m) :
    ∃ p : Path l m, ∀ X : ι → C, (SymmetricWord.cast X h).hom = p.hom X := by
  subst h
  exact ⟨.refl _, fun _ => rfl⟩

/-- Moving the first occurrence of a letter to the front is a chain of interchanges. -/
theorem exists_path_takeOut (a : ι) : ∀ (l : List ι) (h : a ∈ l), ∃ p : Path l (a :: l.erase a),
    ∀ X : ι → C, (SymmetricWord.takeOut X a l h).hom = p.hom X
  | [], h => absurd h List.not_mem_nil
  | b :: l, h => by
    by_cases hb : b = a
    · subst hb
      obtain ⟨p, hp⟩ := exists_path_cast C (show l = (b :: l).erase b by simp)
      exact ⟨.cons b p, fun X => (SymmetricWord.takeOut_cons_self X b l h).trans
        (congrArg (X b ◁ ·) (hp X))⟩
    · obtain ⟨p, hp⟩ := exists_path_takeOut a l (List.mem_of_ne_of_mem (Ne.symm hb) h)
      obtain ⟨q, hq⟩ := exists_path_cast C (show b :: l.erase a = (b :: l).erase a by simp [hb])
      exact ⟨.trans (.cons b p) (.trans (.swap b a _) (.cons a q)), fun X =>
        (SymmetricWord.takeOut_cons_ne X hb l h).trans (congrArg₂ (· ≫ ·)
          (congrArg (X b ◁ ·) (hp X)) (congrArg (_ ≫ X a ◁ ·) (hq X)))⟩

/-- The isomorphism of a rearrangement is a chain of interchanges. -/
theorem exists_path_perm : ∀ {m l : List ι} (h : l.Perm m), ∃ p : Path l m,
    ∀ X : ι → C, (SymmetricWord.perm X h).hom = p.hom X
  | [], l, h => by
    obtain rfl := h.eq_nil
    exact ⟨.refl _, fun _ => rfl⟩
  | a :: m, l, h => by
    obtain ⟨p, hp⟩ := exists_path_takeOut C a l (h.mem_iff.2 List.mem_cons_self)
    obtain ⟨q, hq⟩ := exists_path_perm (by simpa using h.erase a : (l.erase a).Perm m)
    exact ⟨.trans p (.cons a q), fun X => congrArg₂ (· ≫ X a ◁ ·) (hp X) (hq X)⟩

end Rearrangement

omit [SymmetricCategory C] in
/-- Bracketing list by list is inverse to the presentation of a tensor product of tensor
products. -/
theorem listPres_eq_collect {ι κ : Type*} (X : ι → C) (F : κ → List ι) (L : List κ) :
    listPres (fun j => Iso.refl (listTensor X (F j))) L = (collect X F L).symm := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    have h {A B D E : C} (f : B ≅ D) (g : E ≅ A ⊗ D) :
        (Iso.refl A ⊗ᵢ f) ≪≫ g.symm = (g ≪≫ whiskerLeftIso A f.symm).symm := by
      ext
      simp
    exact (congrArg (fun f => (Iso.refl _ ⊗ᵢ f) ≪≫ appendIso X (F j) (L.flatMap F)) ih).trans
      (h (collect X F L).symm (SymmetricWord.append X (F j) (L.flatMap F)))

/-- The regrouping isomorphism is given by interchanges, the same ones for all objects. -/
theorem exists_regroup_eq (C : Type w) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (f : FinPointed.of n ⟶ FinPointed.of m) (g : FinPointed.of m ⟶ FinPointed.of l) (k : Fin l) :
    ∃ p : Path (FinPointed.fibreList (f ≫ g) k)
      ((FinPointed.fibreList g k).flatMap (FinPointed.fibreList f)),
      ∀ X : Fin n → C, regroup f g X k =
        p.iso ≪≫ (listPres (fibrePres f X) (FinPointed.fibreList g k)).symm := by
  obtain ⟨p, hp⟩ := exists_path_perm C (fibreList_comp_perm f g k)
  refine ⟨p, fun X => Iso.ext ?_⟩
  rw [show listPres (fibrePres f X) (FinPointed.fibreList g k) = _ from
    listPres_eq_collect X (FinPointed.fibreList f) (FinPointed.fibreList g k)]
  simp [regroup, hp]

/-- The regrouping isomorphism is canonical. -/
theorem isCan_regroup (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of l) (X : Fin n → C) (k : Fin l) :
    IsCan (fibrePres (f ≫ g) X k) (listPres (fibrePres f X) (FinPointed.fibreList g k))
      (regroup f g X k).hom := by
  obtain ⟨p, hp⟩ := exists_regroup_eq C f g k
  exact ⟨p, by simp [hp]⟩

/-- The regrouping isomorphism is the only canonical one. -/
theorem eq_regroup {f : FinPointed.of n ⟶ FinPointed.of m} {g : FinPointed.of m ⟶ FinPointed.of l}
    {X : Fin n → C} {k : Fin l} {φ : fibreTensor (f ≫ g) X k ⟶ fibreTensor g (fibreTensor f X) k}
    (h : IsCan (fibrePres (f ≫ g) X k) (listPres (fibrePres f X) (FinPointed.fibreList g k)) φ) :
    φ = (regroup f g X k).hom :=
  h.ext (nodup_fibreList _ _) (isCan_regroup f g X k)

/-- Regrouping twice does not depend on the order of the two steps. -/
theorem regroup_assoc (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of l) (h : FinPointed.of l ⟶ FinPointed.of r)
    (X : Fin n → C) (s : Fin r) :
    (regroup (f ≫ g) h X s).hom ≫ listTensorMap (fun k => (regroup f g X k).hom) _ =
      (regroup f (g ≫ h) X s).hom ≫ (regroup g h (fibreTensor f X) s).hom := by
  have h₁ := (isCan_regroup (f ≫ g) h X s).comp
    (isCan_listTensorMap (fibrePres (f ≫ g) X) (isCan_regroup f g X) (FinPointed.fibreList h s))
  refine h₁.ext (nodup_fibreList _ _) ((isCan_regroup f (g ≫ h) X s).comp ?_)
  obtain ⟨p, hp⟩ := exists_regroup_eq C g h s
  rw [hp]
  refine (isCan_pathHom (fibrePres f X) p).comp (IsCan.inv ?_)
  exact isCan_listPres (fibrePres f X) (z := fibrePres g (fibreTensor f X))
    (fun k => IsCan.id) (FinPointed.fibreList h s)

section Units

variable {ι : Type*} {X : ι → C}

/-- Dropping the unit behind one factor is canonical. -/
theorem isCan_rightUnitor_single (a : ι) :
    IsCan (Iso.refl (listTensor X [a])) (singlePres X a) (ρ_ (X a)).hom :=
  ⟨.refl _, by
    have h (A : C) : (ρ_ A).hom ≫ (ρ_ A).inv = 𝟙 _ ≫ 𝟙 _ := by simp
    exact h _⟩

/-- An ordered tensor product with one factor is canonically that factor. -/
theorem isCan_singletonHom {l : List ι} {a : ι} (hl : l = [a]) :
    IsCan (Iso.refl (listTensor X l)) (singlePres X a) (listTensorSingletonHom X hl) := by
  subst hl
  have h : listTensorSingletonHom X (rfl : [a] = [a]) = (ρ_ (X a)).hom := Category.id_comp _
  rw [h]
  exact isCan_rightUnitor_single a

/-- An ordered tensor product can be presented factor by factor. -/
theorem isCan_listPres_singlePres (l : List ι) :
    IsCan (Iso.refl (listTensor X l)) (listPres (singlePres X) l) (𝟙 _) := by
  induction l with
  | nil => exact IsCan.id
  | cons a l ih =>
    rw [← tensorPres_singlePres]
    have h (A B : C) : 𝟙 (A ⊗ B) = 𝟙 A ⊗ₘ 𝟙 B := by simp
    exact (h _ _).symm ▸ IsCan.tensor IsCan.id ih

/-- An ordered tensor product with one presented factor is canonically that factor. -/
theorem isCan_singletonHom_listPres {κ : Type*} {Y : κ → C} {L : κ → List ι}
    (y : ∀ j, Y j ≅ listTensor X (L j)) {M : List κ} {j : κ} (hM : M = [j]) :
    IsCan (listPres y M) (y j) (listTensorSingletonHom Y hM) := by
  subst hM
  have h : listTensorSingletonHom Y (rfl : [j] = [j]) = (ρ_ (Y j)).hom := Category.id_comp _
  rw [h]
  exact IsCan.rightUnitor

end Units

/-- Regrouping along the identity first is trivial. -/
theorem regroup_id_left (g : FinPointed.of m ⟶ FinPointed.of l) (X : Fin m → C) (k : Fin l) :
    (regroup (𝟙 _) g X k).hom ≫ listTensorMap (fibreTensorIdHom X) _ = 𝟙 _ := by
  refine IsCan.ext (nodup_fibreList _ _) ((isCan_regroup (𝟙 _) g X k).comp
    (isCan_listTensorMap (y' := singlePres X) (fibrePres (𝟙 _) X)
      (fun j => isCan_singletonHom _) (FinPointed.fibreList g k))) ?_
  exact isCan_listPres_singlePres (FinPointed.fibreList g k)

/-- Regrouping along the identity last is trivial. -/
theorem regroup_id_right (f : FinPointed.of n ⟶ FinPointed.of m) (X : Fin n → C) (j : Fin m) :
    (regroup f (𝟙 _) X j).hom ≫ fibreTensorIdHom (fibreTensor f X) j = 𝟙 _ :=
  IsCan.ext (nodup_fibreList _ _) ((isCan_regroup f (𝟙 _) X j).comp
    (isCan_singletonHom_listPres (fibrePres f X) _)) IsCan.id

section Naturality

variable {ι : Type*} {X Y : ι → C} (φ : ∀ i, X i ⟶ Y i)

/-- The interchange of the first two factors is natural in all factors. -/
theorem swapHead_tensorHom {A A' B B' D D' : C} (f : A ⟶ A') (g : B ⟶ B') (h : D ⟶ D') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ swapHead A' B' D' = swapHead A B D ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  have e : (β_ A B).hom ▷ D ≫ ((g ⊗ₘ f) ⊗ₘ h) = ((f ⊗ₘ g) ⊗ₘ h) ≫ (β_ A' B').hom ▷ D' := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      BraidedCategory.braiding_naturality, Category.id_comp, Category.comp_id]
  simp only [swapHead_eq, Category.assoc]
  rw [← associator_naturality, reassoc_of% e, associator_inv_naturality_assoc]

/-- Interchanges of neighbours are natural in the factors. -/
theorem listTensorMap_pathHom {l l' : List ι} (p : Path l l') :
    listTensorMap φ l ≫ p.hom Y = p.hom X ≫ listTensorMap φ l' := by
  induction p with
  | refl l => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | cons a p ih =>
    have h {A A' L L' M M' : C} (f : A ⟶ A') {p : L ⟶ L'} {q : M ⟶ M'} {g : L ⟶ M}
        {g' : L' ⟶ M'} (h : g ≫ q = p ≫ g') : (f ⊗ₘ g) ≫ A' ◁ q = A ◁ p ≫ (f ⊗ₘ g') := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
        Category.id_comp, Category.comp_id]
    exact h _ ih
  | swap a b l => exact swapHead_tensorHom _ _ _
  | trans p q ih ih' =>
    change listTensorMap φ _ ≫ p.hom Y ≫ q.hom Y = (p.hom X ≫ q.hom X) ≫ listTensorMap φ _
    rw [reassoc_of% ih, ih', Category.assoc]

omit [SymmetricCategory C] in
/-- The comparison with a concatenation is natural in the factors. -/
theorem listTensorMap_appendIso (l m : List ι) :
    (listTensorMap φ l ⊗ₘ listTensorMap φ m) ≫ (appendIso Y l m).hom =
      (appendIso X l m).hom ≫ listTensorMap φ (l ++ m) := by
  induction l with
  | nil =>
    have h {A B : C} (f : A ⟶ B) : (𝟙 (𝟙_ C) ⊗ₘ f) ≫ (λ_ B).hom = (λ_ A).hom ≫ f := by simp
    exact h _
  | cons a l ih =>
    have h {A A' L L' M M' N N' : C} (f : A ⟶ A') {g : L ⟶ L'} {k : M ⟶ M'} {q : L' ⊗ M' ⟶ N'}
        {p : L ⊗ M ⟶ N} {r : N ⟶ N'} (h : (g ⊗ₘ k) ≫ q = p ≫ r) :
        ((f ⊗ₘ g) ⊗ₘ k) ≫ (α_ A' L' M').hom ≫ A' ◁ q =
          ((α_ A L M).hom ≫ A ◁ p) ≫ (f ⊗ₘ r) := by
      rw [associator_naturality_assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, h,
        Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    exact h _ ih

omit [SymmetricCategory C] in
/-- The comparison with a concatenation of many lists is natural in the factors. -/
theorem listTensorMap_listPres {κ : Type*} (L : κ → List ι) (M : List κ) :
    listTensorMap (fun j => listTensorMap φ (L j)) M ≫
        (listPres (fun j => Iso.refl (listTensor Y (L j))) M).hom =
      (listPres (fun j => Iso.refl (listTensor X (L j))) M).hom ≫
        listTensorMap φ (M.flatMap L) := by
  induction M with
  | nil => rfl
  | cons j M ih =>
    have h {A A' B B' D D' N N' : C} {f : A ⟶ A'} {g : B ⟶ B'} {p : B ⟶ D} {p' : B' ⟶ D'}
        {k : D ⟶ D'} {q : A ⊗ D ⟶ N} {q' : A' ⊗ D' ⟶ N'} {r : N ⟶ N'} (h : g ≫ p' = p ≫ k)
        (h' : (f ⊗ₘ k) ≫ q' = q ≫ r) :
        (f ⊗ₘ g) ≫ (𝟙 A' ⊗ₘ p') ≫ q' = ((𝟙 A ⊗ₘ p) ≫ q) ≫ r := by
      rw [tensorHom_comp_tensorHom_assoc, h, Category.assoc, ← h', tensorHom_comp_tensorHom_assoc,
        Category.id_comp, Category.comp_id]
    exact h ih (listTensorMap_appendIso φ _ _)

end Naturality

/-- The regrouping isomorphism is natural in the factors. -/
theorem regroup_natural (f : FinPointed.of n ⟶ FinPointed.of m)
    (g : FinPointed.of m ⟶ FinPointed.of l) {X Y : Fin n → C} (φ : ∀ i, X i ⟶ Y i) (k : Fin l) :
    listTensorMap φ _ ≫ (regroup f g Y k).hom =
      (regroup f g X k).hom ≫
        listTensorMap (fun j => listTensorMap φ (FinPointed.fibreList f j)) _ := by
  have h := listTensorMap_listPres φ (FinPointed.fibreList f) (FinPointed.fibreList g k)
  obtain ⟨p, hp⟩ := exists_regroup_eq C f g k
  rw [hp, hp, ← cancel_mono (listPres (fibrePres f Y) (FinPointed.fibreList g k)).hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Path.iso_hom]
  rw [h, Iso.inv_hom_id_assoc, listTensorMap_pathHom]

/-- Regrouping along the transposition of two factors is the braiding. -/
theorem regroup_swap (X : Fin 2 → C) : (regroup FinPointed.swap (FinPointed.fold 2) X 0).hom =
    (X 0 ◁ (ρ_ (X 1)).hom) ≫ (β_ (X 0) (X 1)).hom ≫
      ((ρ_ (X 1)).inv ⊗ₘ ((ρ_ (X 0)).inv ≫ (ρ_ (X 0 ⊗ 𝟙_ C)).inv)) := by
  refine IsCan.ext (nodup_fibreList _ _) (isCan_regroup FinPointed.swap (FinPointed.fold 2) X 0) ?_
  have h₀ : IsCan (Iso.refl (listTensor X [0, 1]))
      (tensorPres (singlePres X 0) (singlePres X 1)) (X 0 ◁ (ρ_ (X 1)).hom) := by
    rw [← tensorPres_singlePres]
    exact (isCan_rightUnitor_single 1).whiskerLeft
  have h₁ : IsCan (singlePres X 0)
      (tensorPres (Iso.refl (listTensor X [0])) (Iso.refl (listTensor X [])))
      ((ρ_ (X 0)).inv ≫ (ρ_ (X 0 ⊗ 𝟙_ C)).inv) :=
    (isCan_rightUnitor_single (X := X) 0).inv.comp IsCan.rightUnitor.inv
  exact h₀.comp (IsCan.braiding.comp ((isCan_rightUnitor_single (X := X) 1).inv.tensor h₁))

end ComplementaryLemmas.SymmetricCoherence
