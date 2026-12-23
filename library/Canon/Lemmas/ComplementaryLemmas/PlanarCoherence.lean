import Canon.Lemmas.ComplementaryLemmas.SymmetricCoherence.Reassociation

/-!
# Coherence for ordered tensor products

In a monoidal category an object with an isomorphism to the ordered tensor product of a list of
objects is called *presented*. A morphism between two objects that are presented by the same list
is *planar* (`IsPlanar`) if it is the one given by the two presentations. Associators and unitors
are planar, and planar morphisms are closed under composition, inverses and tensor products, so by
`IsPlanar.ext` any two morphisms between the same presented objects that are built from associators
and unitors agree. No factors are interchanged, so no braiding is needed.
-/

universe v w

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.PlanarCoherence

open SymmetricCoherence

variable {C : Type w} [Category.{v} C] [MonoidalCategory C]

/-- The ordered tensor product of a list of objects. -/
abbrev word (L : List C) : C := listTensor (fun X : C => X) L

variable {A B D A' B' : C} {L M N L' M' : List C}

/-- A morphism between presented objects is *planar* if the two lists agree and it is the morphism
given by the two presentations. -/
def IsPlanar (a : A ≅ word L) (b : B ≅ word M) (f : A ⟶ B) : Prop :=
  ∃ h : L = M, f ≫ b.hom = a.hom ≫ eqToHom (congrArg word h)

namespace IsPlanar

variable {a : A ≅ word L} {b : B ≅ word M} {d : D ≅ word N} {a' : A' ≅ word L'} {b' : B' ≅ word M'}

/-- Two planar morphisms between the same presented objects agree. -/
theorem ext {f g : A ⟶ B} (hf : IsPlanar a b f) (hg : IsPlanar a b g) : f = g := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  rw [← cancel_mono b.hom, hf, hg]

/-- The identity is planar. -/
theorem id : IsPlanar a a (𝟙 A) := ⟨rfl, by simp⟩

/-- Composites of planar morphisms are planar. -/
theorem comp {f : A ⟶ B} {g : B ⟶ D} (hf : IsPlanar a b f) (hg : IsPlanar b d g) :
    IsPlanar a d (f ≫ g) := by
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨rfl, hg⟩ := hg
  exact ⟨rfl, by rw [Category.assoc, hg, reassoc_of% hf]; simp⟩

/-- The inverse of a planar isomorphism is planar. -/
theorem inv {f : A ≅ B} (h : IsPlanar a b f.hom) : IsPlanar b a f.inv := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨rfl, ?_⟩
  rw [Iso.inv_comp_eq, ← Category.assoc, h]
  simp

/-- Tensor products of planar morphisms are planar. -/
theorem tensor {f : A ⟶ B} {g : A' ⟶ B'} (hf : IsPlanar a b f) (hg : IsPlanar a' b' g) :
    IsPlanar (tensorPres a a') (tensorPres b b') (f ⊗ₘ g) := by
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨rfl, hg⟩ := hg
  rw [eqToHom_refl, Category.comp_id] at hf hg
  refine ⟨rfl, ?_⟩
  change (f ⊗ₘ g) ≫ (b.hom ⊗ₘ b'.hom) ≫ _ = ((a.hom ⊗ₘ a'.hom) ≫ _) ≫ 𝟙 _
  rw [tensorHom_comp_tensorHom_assoc, hf, hg, Category.comp_id]

/-- Planar morphisms stay planar beside an unmoved first factor. -/
theorem whiskerLeft {f : A' ⟶ B'} (h : IsPlanar a' b' f) :
    IsPlanar (tensorPres a a') (tensorPres a b') (A ◁ f) := by
  rw [← id_tensorHom]; exact IsPlanar.tensor IsPlanar.id h

/-- Planar morphisms stay planar beside an unmoved second factor. -/
theorem whiskerRight {f : A ⟶ B} (h : IsPlanar a b f) :
    IsPlanar (tensorPres a a') (tensorPres b a') (f ▷ A') := by
  rw [← tensorHom_id]; exact h.tensor IsPlanar.id

end IsPlanar

/-- An unmoved first factor beside an identification of two equal lists. -/
theorem whiskerLeft_eqToHom_word (X : C) (h : L = M) :
    X ◁ eqToHom (congrArg word h) = eqToHom (congrArg (fun L => word (X :: L)) h) := by
  subst h
  exact whiskerLeft_id _ _

/-- Concatenation of lists is associative. -/
theorem appendIso_assoc (L M N : List C) :
    (α_ (word L) (word M) (word N)).hom ≫ word L ◁ (appendIso _ M N).hom ≫
        (appendIso _ L (M ++ N)).hom =
      (appendIso _ L M).hom ▷ word N ≫ (appendIso _ (L ++ M) N).hom ≫
        eqToHom (congrArg word (List.append_assoc L M N)) := by
  induction L with
  | nil =>
    have h {M N MN : C} (g : M ⊗ N ⟶ MN) : (α_ (𝟙_ C) M N).hom ≫ 𝟙_ C ◁ g ≫ (λ_ MN).hom =
        (λ_ M).hom ▷ N ≫ g ≫ 𝟙 _ := by simp
    exact h _
  | cons X L ih =>
    refine (append_assoc_cons ih).trans ?_
    rw [whiskerLeft_eqToHom_word X (List.append_assoc L M N)]
    rfl

/-- The empty list is a right unit for concatenation. -/
theorem appendIso_nil (L : List C) : (ρ_ (word L)).hom =
    (appendIso _ L []).hom ≫ eqToHom (congrArg word (List.append_nil L)) := by
  induction L with
  | nil =>
    have h : (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 _ := by monoidal
    exact h
  | cons X L ih =>
    have key {A L L' : C} {f : L ⊗ 𝟙_ C ⟶ L'} {q : L' ⟶ L} (h : (ρ_ L).hom = f ≫ q) :
        (ρ_ (A ⊗ L)).hom = ((α_ A L (𝟙_ C)).hom ≫ A ◁ f) ≫ A ◁ q := by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← h]; simp
    refine (key ih).trans ?_
    rw [whiskerLeft_eqToHom_word X (List.append_nil L)]
    rfl

namespace IsPlanar

variable {a : A ≅ word L} {b : B ≅ word M} {d : D ≅ word N}

/-- The associator is planar. -/
theorem associator :
    IsPlanar (tensorPres (tensorPres a b) d) (tensorPres a (tensorPres b d)) (α_ A B D).hom := by
  refine ⟨List.append_assoc L M N, ?_⟩
  have h := appendIso_assoc L M N
  change (α_ A B D).hom ≫ (a.hom ⊗ₘ ((b.hom ⊗ₘ d.hom) ≫ (appendIso _ M N).hom)) ≫
    (appendIso _ L (M ++ N)).hom = ((((a.hom ⊗ₘ b.hom) ≫ (appendIso _ L M).hom) ⊗ₘ d.hom) ≫
      (appendIso _ (L ++ M) N).hom) ≫ _
  have e1 : (a.hom ⊗ₘ ((b.hom ⊗ₘ d.hom) ≫ (appendIso _ M N).hom)) =
      (a.hom ⊗ₘ (b.hom ⊗ₘ d.hom)) ≫ word L ◁ (appendIso _ M N).hom := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : (((a.hom ⊗ₘ b.hom) ≫ (appendIso _ L M).hom) ⊗ₘ d.hom) =
      ((a.hom ⊗ₘ b.hom) ⊗ₘ d.hom) ≫ (appendIso _ L M).hom ▷ word N := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e1, e2, Category.assoc, Category.assoc, Category.assoc, ← h, associator_naturality_assoc]

/-- The left unitor is planar. -/
theorem leftUnitor : IsPlanar (tensorPres (Iso.refl (word [])) a) a (λ_ A).hom := by
  refine ⟨rfl, ?_⟩
  change (λ_ A).hom ≫ a.hom = ((𝟙 (𝟙_ C) ⊗ₘ a.hom) ≫ (λ_ _).hom) ≫ 𝟙 _
  simp

/-- The right unitor is planar. -/
theorem rightUnitor : IsPlanar (tensorPres a (Iso.refl (word []))) a (ρ_ A).hom := by
  refine ⟨List.append_nil L, ?_⟩
  have key {A L L' : C} (a : A ⟶ L) {f : L ⊗ 𝟙_ C ⟶ L'} {q : L' ⟶ L} (h : (ρ_ L).hom = f ≫ q) :
      (ρ_ A).hom ≫ a = ((a ⊗ₘ 𝟙 (𝟙_ C)) ≫ f) ≫ q := by
    rw [Category.assoc, ← h]; simp
  exact key _ (appendIso_nil L)

end IsPlanar

/-- The presentation of one object. -/
abbrev objPres (X : C) : X ≅ word [X] := (ρ_ X).symm

section Families

variable {ι κ μ : Type*} {X : ι → C} {L : ι → List C} (x : ∀ i, X i ≅ word (L i))

/-- An ordered tensor product of planar morphisms is planar. -/
theorem isPlanar_listTensorMap {Y : ι → C} {M : ι → List C} {y : ∀ i, Y i ≅ word (M i)}
    {φ : ∀ i, X i ⟶ Y i} (h : ∀ i, IsPlanar (x i) (y i) (φ i)) (l : List ι) :
    IsPlanar (listPres x l) (listPres y l) (listTensorMap φ l) := by
  induction l with
  | nil => exact IsPlanar.id
  | cons i l ih => exact (h i).tensor ih

/-- The comparison with a concatenation is planar. -/
theorem isPlanar_appendIso (l m : List ι) :
    IsPlanar (tensorPres (listPres x l) (listPres x m)) (listPres x (l ++ m))
      (appendIso X l m).hom := by
  induction l with
  | nil => exact IsPlanar.leftUnitor
  | cons i l ih => exact IsPlanar.associator.comp ih.whiskerLeft

/-- The presentation of an ordered tensor product of ordered tensor products is planar. -/
theorem isPlanar_listPres {Y : κ → C} {G : κ → List ι} {y : ∀ j, Y j ≅ listTensor X (G j)}
    {M : κ → List C} {y' : ∀ j, Y j ≅ word (M j)}
    (h : ∀ j, IsPlanar (y' j) (listPres x (G j)) (y j).hom) (m : List κ) :
    IsPlanar (listPres y' m) (listPres x (m.flatMap G)) (listPres y m).hom := by
  induction m with
  | nil => exact IsPlanar.id
  | cons j m ih => exact ((h j).tensor ih).comp (isPlanar_appendIso x _ _)

/-- An identification of two equal lists of factors is planar. -/
theorem isPlanar_eqToHom {l m : List ι} (h : l = m) :
    IsPlanar (listPres x l) (listPres x m) (eqToHom (congrArg (listTensor X) h)) := by
  subst h
  exact IsPlanar.id

/-- Dropping the unit behind a single factor is planar. -/
theorem isPlanar_rightUnitor (i : ι) : IsPlanar (listPres x [i]) (x i) (ρ_ (X i)).hom :=
  IsPlanar.rightUnitor

/-- The factors of an ordered tensor product may be named in another way. -/
def mapIso (X : ι → C) (g : κ → ι) :
    ∀ l : List κ, listTensor X (l.map g) ≅ listTensor (fun j => X (g j)) l
  | [] => Iso.refl _
  | j :: l => whiskerLeftIso (X (g j)) (mapIso X g l)

/-- Naming the factors in another way is planar. -/
theorem isPlanar_mapIso (g : κ → ι) (l : List κ) :
    IsPlanar (listPres x (l.map g)) (listPres (fun j => x (g j)) l) (mapIso X g l).hom := by
  induction l with
  | nil => exact IsPlanar.id
  | cons j l ih => exact ih.whiskerLeft

/-- An ordered tensor product of composites is the composite of the ordered tensor products. -/
theorem listTensorMap_comp {Y Z : ι → C} (φ : ∀ i, X i ⟶ Y i) (ψ : ∀ i, Y i ⟶ Z i) (l : List ι) :
    listTensorMap (fun i => φ i ≫ ψ i) l = listTensorMap φ l ≫ listTensorMap ψ l := by
  induction l with
  | nil => exact (Category.comp_id _).symm
  | cons i l ih => exact (congrArg (_ ⊗ₘ ·) ih).trans (tensorHom_comp_tensorHom _ _ _ _).symm

/-- The factors of a concatenation of lists can first be multiplied list by list. -/
def regroup (X : ι → C) (L : κ → List ι) (m : List κ) :
    listTensor X (m.flatMap L) ≅ listTensor (fun j => listTensor X (L j)) m :=
  (listPres (fun j => Iso.refl (listTensor X (L j))) m).symm

/-- Regrouping is planar. -/
theorem isPlanar_regroup (L : κ → List ι) (m : List κ) :
    IsPlanar (listPres x (m.flatMap L)) (listPres (fun j => listPres x (L j)) m)
      (regroup X L m).hom :=
  (isPlanar_listPres x (y := fun j => Iso.refl (listTensor X (L j))) (fun _ => IsPlanar.id) m).inv

/-- Regrouping is natural in the factors. -/
theorem regroup_natural {Y : ι → C} (φ : ∀ i, X i ⟶ Y i) (L : κ → List ι) (m : List κ) :
    listTensorMap φ (m.flatMap L) ≫ (regroup Y L m).hom =
      (regroup X L m).hom ≫ listTensorMap (fun j => listTensorMap φ (L j)) m := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  exact (listTensorMap_listPres φ L m).symm

variable (X)

/-- Regrouping into single factors changes nothing. -/
theorem regroup_singleton_left (l : List ι) :
    (regroup X (fun i => [i]) l).hom ≫ listTensorMap (fun i => (ρ_ (X i)).hom) l =
      eqToHom (congrArg (listTensor X) (List.flatMap_singleton' l)) :=
  let x := fun i => objPres (X i)
  ((isPlanar_regroup x (fun i => [i]) l).comp (isPlanar_listTensorMap (fun i => listPres x [i])
    (isPlanar_rightUnitor x) l)).ext (isPlanar_eqToHom x (List.flatMap_singleton' l))

/-- Regrouping into one group changes nothing. -/
theorem regroup_singleton_right (L : κ → List ι) (j : κ) :
    (regroup X L [j]).hom ≫ (ρ_ (listTensor X (L j))).hom =
      eqToHom (congrArg (listTensor X) (List.append_nil (L j))) :=
  let x := fun i => objPres (X i)
  ((isPlanar_regroup x L [j]).comp (isPlanar_rightUnitor (fun j => listPres x (L j)) j)).ext
    (isPlanar_eqToHom x (List.append_nil (L j)))

/-- Regrouping twice does not depend on the order of the two steps. -/
theorem regroup_regroup (L : κ → List ι) (G : μ → List κ) (m : List μ) :
    (regroup X (fun k => (G k).flatMap L) m).hom ≫
        listTensorMap (fun k => (regroup X L (G k)).hom) m =
      eqToHom (congrArg (listTensor X) List.flatMap_assoc.symm) ≫
        (regroup X L (m.flatMap G)).hom ≫ (regroup (fun j => listTensor X (L j)) G m).hom :=
  let x := fun i => objPres (X i)
  ((isPlanar_regroup x _ m).comp (isPlanar_listTensorMap _ (fun k => isPlanar_regroup x L (G k))
    m)).ext ((isPlanar_eqToHom x List.flatMap_assoc.symm).comp ((isPlanar_regroup x L _).comp
      (isPlanar_regroup (fun j => listPres x (L j)) G m)))

end Families

end ComplementaryLemmas.PlanarCoherence
