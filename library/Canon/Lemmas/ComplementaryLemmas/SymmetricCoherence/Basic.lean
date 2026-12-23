import Canon.AlgebraicTopology.Quasicategory.Operad.OrderedTensor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Coherence for symmetric monoidal categories

In a symmetric monoidal category the factors of an ordered tensor product `⊗_{i ∈ l} X i` over a
list `l` can be permuted by interchanges of neighbours. The coherence theorem `Path.hom_eq` says
that the morphism obtained depends on the two lists alone, as long as no letter is repeated.

An object with an isomorphism to such an ordered tensor product is called *presented*. A morphism
of presented objects is *canonical* (`IsCan`) if it is given by interchanges of neighbours. The
associators, the unitors and the braiding are canonical, and canonical morphisms are closed under
composition, inverses and tensor products, so by `IsCan.ext` any two morphisms between the same
presented objects that are built from the structure isomorphisms agree.
-/

universe v w

open CategoryTheory MonoidalCategory

namespace ComplementaryLemmas.SymmetricCoherence

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The interchange `A ⊗ (B ⊗ Z) ⟶ B ⊗ (A ⊗ Z)` of the first two factors. -/
def swapHead (A B Z : C) : A ⊗ (B ⊗ Z) ⟶ B ⊗ (A ⊗ Z) :=
  (SymmetricWord.leftComm A B Z).hom

/-- The interchange of the first two factors is given by the braiding. -/
theorem swapHead_eq (A B Z : C) :
    swapHead A B Z = (α_ A B Z).inv ≫ (β_ A B).hom ▷ Z ≫ (α_ B A Z).hom :=
  rfl

/-- Interchanging the first two factors twice is the identity. -/
@[reassoc (attr := simp)]
theorem swapHead_swapHead (A B Z : C) : swapHead A B Z ≫ swapHead B A Z = 𝟙 _ := by
  simp only [swapHead_eq, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry]
  simp

/-- The interchange of the first two factors is natural in the remaining ones. -/
@[reassoc]
theorem swapHead_naturality (A B : C) {Z W : C} (f : Z ⟶ W) :
    A ◁ B ◁ f ≫ swapHead A B W = swapHead A B Z ≫ B ◁ A ◁ f := by
  simp only [swapHead_eq, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- The two ways to reverse the first three factors by interchanges agree. -/
@[reassoc]
theorem swapHead_yangBaxter (A B D Z : C) :
    swapHead A B (D ⊗ Z) ≫ B ◁ swapHead A D Z ≫ swapHead B D (A ⊗ Z) =
      A ◁ swapHead B D Z ≫ swapHead A D (B ⊗ Z) ≫ D ◁ swapHead A B Z := by
  simp only [swapHead_eq]
  calc
    _ = 𝟙 _ ⊗≫ ((β_ A B).hom ▷ D ⊗≫ B ◁ (β_ A D).hom ⊗≫ (β_ B D).hom ▷ A) ▷ Z ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [BraidedCategory.yang_baxter']
      monoidal

/-- The step of `Path.exists_occ` for an interchange behind an unmoved first factor. -/
theorem exists_occ_cons {A B L L' M M' : C} {p : L ⟶ L'} {j : L' ⟶ A ⊗ M'} {i : L ⟶ A ⊗ M}
    {q : M ⟶ M'} (h : p ≫ j = i ≫ A ◁ q) :
    B ◁ p ≫ B ◁ j ≫ swapHead B A M' = (B ◁ i ≫ swapHead B A M) ≫ A ◁ B ◁ q := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, swapHead_naturality]

/-- The step of `Path.exists_occ` for an interchange in front of the factor carried. -/
theorem exists_occ_swap {A B D L M : C} (i : L ⟶ A ⊗ M) :
    swapHead B D L ≫ D ◁ (B ◁ i ≫ swapHead B A M) ≫ swapHead D A (B ⊗ M) =
      (B ◁ (D ◁ i ≫ swapHead D A M) ≫ swapHead B A (D ⊗ M)) ≫ A ◁ swapHead B D M := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← swapHead_yangBaxter, swapHead_naturality_assoc]

omit [SymmetricCategory C] in
/-- The step of `Path.exists_occ` for a composite chain of interchanges. -/
theorem exists_occ_trans {A L L' L'' M M' M'' : C} {p : L ⟶ L'} {p' : L' ⟶ L''}
    {i : L ⟶ A ⊗ M} {j : L' ⟶ A ⊗ M'} {k : L'' ⟶ A ⊗ M''} {q : M ⟶ M'} {q' : M' ⟶ M''}
    (h : p ≫ j = i ≫ A ◁ q) (h' : p' ≫ k = j ≫ A ◁ q') :
    (p ≫ p') ≫ k = i ≫ A ◁ (q ≫ q') := by
  rw [Category.assoc, h', reassoc_of% h, MonoidalCategory.whiskerLeft_comp]

variable {ι : Type*} (X : ι → C)

/-- A chain of interchanges of neighbours leading from one list to another. -/
inductive Path : List ι → List ι → Type _
  | refl (l : List ι) : Path l l
  | cons (a : ι) {l l' : List ι} (p : Path l l') : Path (a :: l) (a :: l')
  | swap (a b : ι) (l : List ι) : Path (a :: b :: l) (b :: a :: l)
  | trans {l l' l'' : List ι} (p : Path l l') (q : Path l' l'') : Path l l''

/-- The morphism of ordered tensor products that a chain of interchanges gives. -/
def Path.hom {l l' : List ι} : Path l l' → (listTensor X l ⟶ listTensor X l')
  | .refl _ => 𝟙 _
  | .cons a p => X a ◁ p.hom
  | .swap a b l => swapHead (X a) (X b) (listTensor X l)
  | .trans p q => p.hom ≫ q.hom

/-- A chain of interchanges joins two permuted lists. -/
theorem Path.perm {l l' : List ι} (p : Path l l') : l.Perm l' := by
  induction p with
  | refl l => exact .refl l
  | cons a _ ih => exact .cons a ih
  | swap a b l => exact .swap b a l
  | trans _ _ ih ih' => exact ih.trans ih'

/-- An occurrence of a letter in a list: `l'` is `l` with `a` inserted. -/
inductive Occ (a : ι) : List ι → List ι → Type _
  | head (l : List ι) : Occ a l (a :: l)
  | tail (b : ι) {l l' : List ι} (i : Occ a l l') : Occ a (b :: l) (b :: l')

/-- The morphism that carries one factor to the front. -/
def Occ.hom {a : ι} {l l' : List ι} : Occ a l l' → (listTensor X l' ⟶ X a ⊗ listTensor X l)
  | .head _ => 𝟙 _
  | .tail b i => X b ◁ i.hom ≫ swapHead (X b) (X a) _

/-- Removing an occurrence of a letter and putting the letter in front permutes the list. -/
theorem Occ.perm {a : ι} {l l' : List ι} (i : Occ a l l') : l'.Perm (a :: l) := by
  induction i with
  | head l => exact .refl _
  | tail b _ ih => exact (ih.cons b).trans (.swap a b _)

/-- Every letter of a list occurs at some place. -/
theorem Occ.nonempty_of_mem {a : ι} {l : List ι} (h : a ∈ l) : ∃ m, Nonempty (Occ a m l) := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨l, ⟨.head l⟩⟩
    · obtain ⟨m, ⟨i⟩⟩ := ih h
      exact ⟨b :: m, ⟨.tail b i⟩⟩

/-- A chain of interchanges commutes with carrying a factor to the front. -/
theorem Path.exists_occ {a : ι} {l l' : List ι} (p : Path l l') : ∀ {m : List ι} (i : Occ a m l),
    ∃ (m' : List ι) (j : Occ a m' l') (q : Path m m'),
      p.hom X ≫ j.hom X = i.hom X ≫ X a ◁ q.hom X := by
  induction p with
  | refl l =>
    exact fun {m} i => ⟨m, i, .refl m, (Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg (i.hom X ≫ ·) (whiskerLeft_id _ _).symm))⟩
  | cons b p ih =>
    intro m i
    cases i with
    | head => exact ⟨_, .head _, p, (Category.comp_id _).trans (Category.id_comp _).symm⟩
    | tail _ i =>
      obtain ⟨m', j, q, h⟩ := ih i
      exact ⟨_, .tail b j, .cons b q, exists_occ_cons h⟩
  | swap b c l =>
    intro m i
    cases i with
    | head =>
      refine ⟨_, .tail c (.head _), .refl _, ?_⟩
      have h (A B L : C) : swapHead A B L ≫ B ◁ 𝟙 (A ⊗ L) ≫ swapHead B A L =
          𝟙 _ ≫ A ◁ 𝟙 (B ⊗ L) := by simp
      exact h _ _ _
    | tail _ i =>
      cases i with
      | head =>
        refine ⟨_, .head _, .refl _, ?_⟩
        have h (A B L : C) : swapHead B A L ≫ 𝟙 _ =
          (B ◁ 𝟙 (A ⊗ L) ≫ swapHead B A L) ≫ A ◁ 𝟙 (B ⊗ L) := by simp
        exact h _ _ _
      | tail _ i => exact ⟨_, .tail c (.tail b i), .swap b c _, exists_occ_swap _⟩
  | trans p q ih ih' =>
    intro m i
    obtain ⟨m', j, r, h⟩ := ih i
    obtain ⟨m'', j', r', h'⟩ := ih' j
    exact ⟨m'', j', .trans r r', exists_occ_trans h h'⟩

/-- A chain of interchanges of the empty list gives the identity. -/
theorem Path.hom_nil {l l' : List ι} (p : Path l l') (h : l = []) (h' : l' = []) :
    p.hom X = eqToHom (by rw [h, h']) := by
  induction p with
  | refl l => rfl
  | cons => simp at h
  | swap => simp at h
  | trans p q ih ih' =>
    have h'' := (h ▸ p.perm).symm.eq_nil
    simp [Path.hom, ih h h'', ih' h'' h']

/-- Coherence for symmetric monoidal categories: for a list without repetitions, the morphism
given by a chain of interchanges depends on the two lists alone. -/
theorem Path.hom_eq {l l' : List ι} (hl : l.Nodup) (p q : Path l l') : p.hom X = q.hom X := by
  induction l' generalizing l with
  | nil =>
    have h := p.perm.eq_nil
    rw [p.hom_nil X h rfl, q.hom_nil X h rfl]
  | cons a t ih =>
    obtain ⟨m, ⟨i⟩⟩ := Occ.nonempty_of_mem (p.perm.symm.subset List.mem_cons_self)
    have ht : a ∉ t := (List.nodup_cons.1 (p.perm.nodup_iff.1 hl)).1
    have hm : m.Nodup := (List.nodup_cons.1 (i.perm.nodup_iff.1 hl)).2
    have key : ∀ r : Path l (a :: t), ∃ s : Path m t, r.hom X = i.hom X ≫ X a ◁ s.hom X := by
      intro r
      obtain ⟨m', j, s, h⟩ := r.exists_occ X i
      cases j with
      | head => exact ⟨s, (Category.comp_id _).symm.trans h⟩
      | tail _ j => exact absurd (j.perm.symm.subset List.mem_cons_self) ht
    obtain ⟨s, hs⟩ := key p
    obtain ⟨s', hs'⟩ := key q
    rw [hs, hs', ih hm s s']

/-- The comparison of the ordered tensor product of two lists with that of their concatenation. -/
def appendIso (l m : List ι) : listTensor X l ⊗ listTensor X m ≅ listTensor X (l ++ m) :=
  (SymmetricWord.append X l m).symm

variable {X}

/-- A morphism between two objects presented as ordered tensor products is *canonical* if it is
given by a chain of interchanges of neighbours. -/
def IsCan {A B : C} {l m : List ι} (a : A ≅ listTensor X l) (b : B ≅ listTensor X m) (f : A ⟶ B) :
    Prop :=
  ∃ p : Path l m, f ≫ b.hom = a.hom ≫ p.hom X

/-- The presentation of a tensor product of two presented objects. -/
def tensorPres {A B : C} {l m : List ι} (a : A ≅ listTensor X l) (b : B ≅ listTensor X m) :
    A ⊗ B ≅ listTensor X (l ++ m) :=
  (a ⊗ᵢ b) ≪≫ appendIso X l m

namespace IsCan

variable {A B D A' B' : C} {l m n l' m' : List ι} {a : A ≅ listTensor X l} {b : B ≅ listTensor X m}
  {d : D ≅ listTensor X n} {a' : A' ≅ listTensor X l'} {b' : B' ≅ listTensor X m'}

/-- Two canonical morphisms between the same presented objects agree if no letter is repeated. -/
theorem ext (hl : l.Nodup) {f g : A ⟶ B} (hf : IsCan a b f) (hg : IsCan a b g) : f = g := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  rw [← cancel_mono b.hom, hp, hq, p.hom_eq X hl q]

/-- The identity is canonical. -/
theorem id : IsCan a a (𝟙 A) := ⟨.refl _, (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- Composites of canonical morphisms are canonical. -/
theorem comp {f : A ⟶ B} {g : B ⟶ D} (hf : IsCan a b f) (hg : IsCan b d g) : IsCan a d (f ≫ g) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨.trans p q, by rw [Category.assoc, hq, reassoc_of% hp]; rfl⟩

end IsCan

/-- The chain of interchanges read backwards. -/
def Path.symm {l l' : List ι} : Path l l' → Path l' l
  | .refl l => .refl l
  | .cons a p => .cons a p.symm
  | .swap a b l => .swap b a l
  | .trans p q => .trans q.symm p.symm

/-- A chain followed by the same chain read backwards gives the identity. -/
theorem Path.hom_symm {l l' : List ι} (p : Path l l') : p.hom X ≫ p.symm.hom X = 𝟙 _ := by
  induction p with
  | refl l => exact Category.id_comp _
  | cons a p ih =>
    exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (X a ◁ ·) ih).trans (whiskerLeft_id _ _))
  | swap a b l => exact swapHead_swapHead _ _ _
  | trans p q ih ih' =>
    change (p.hom X ≫ q.hom X) ≫ q.symm.hom X ≫ p.symm.hom X = _
    rw [Category.assoc, reassoc_of% ih', ih]

/-- Reading a chain backwards twice gives the chain. -/
theorem Path.symm_symm {l l' : List ι} (p : Path l l') : p.symm.symm = p := by
  induction p with
  | refl l => rfl
  | cons a p ih => exact congrArg _ ih
  | swap a b l => rfl
  | trans p q ih ih' => exact congrArg₂ _ ih ih'

/-- A chain read backwards followed by the chain gives the identity. -/
theorem Path.symm_hom {l l' : List ι} (p : Path l l') : p.symm.hom X ≫ p.hom X = 𝟙 _ := by
  have h := p.symm.hom_symm (X := X)
  rwa [p.symm_symm] at h

/-- The isomorphism given by a chain of interchanges. -/
@[simps] def Path.iso {l l' : List ι} (p : Path l l') : listTensor X l ≅ listTensor X l' where
  hom := p.hom X
  inv := p.symm.hom X
  hom_inv_id := p.hom_symm
  inv_hom_id := p.symm_hom

omit [SymmetricCategory C] in
/-- The step of `Path.exists_append_right` behind an unmoved first factor. -/
theorem append_cons_right {A L L' M M' N : C} {p : L ⟶ L'} {f : L ⊗ M ⟶ N} {f' : L' ⊗ M ⟶ M'}
    {q : N ⟶ M'} (h : p ▷ M ≫ f' = f ≫ q) :
    (A ◁ p) ▷ M ≫ (α_ A L' M).hom ≫ A ◁ f' = ((α_ A L M).hom ≫ A ◁ f) ≫ A ◁ q := by
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← h, MonoidalCategory.whiskerLeft_comp,
    associator_naturality_middle_assoc]

/-- The step of `Path.exists_append_right` for an interchange of the first factors. -/
theorem append_swap_right {A B L M N : C} (f : L ⊗ M ⟶ N) :
    swapHead A B L ▷ M ≫ (α_ B (A ⊗ L) M).hom ≫ B ◁ ((α_ A L M).hom ≫ A ◁ f) =
      ((α_ A (B ⊗ L) M).hom ≫ A ◁ ((α_ B L M).hom ≫ B ◁ f)) ≫ swapHead A B N := by
  have h : swapHead A B L ▷ M ≫ (α_ B (A ⊗ L) M).hom ≫ B ◁ (α_ A L M).hom =
      (α_ A (B ⊗ L) M).hom ≫ A ◁ (α_ B L M).hom ≫ swapHead A B (L ⊗ M) := by
    simp only [swapHead_eq]
    monoidal
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [swapHead_naturality, reassoc_of% h]

/-- Interchanges in the first list, compared with interchanges in the concatenation. -/
theorem Path.exists_append_right {l l' : List ι} (p : Path l l') (m : List ι) :
    ∃ q : Path (l ++ m) (l' ++ m),
      p.hom X ▷ listTensor X m ≫ (appendIso X l' m).hom = (appendIso X l m).hom ≫ q.hom X := by
  induction p with
  | refl l =>
    refine ⟨.refl _, ?_⟩
    have h (A M N : C) (f : A ⊗ M ⟶ N) : (𝟙 A) ▷ M ≫ f = f ≫ 𝟙 _ := by simp
    exact h _ _ _ _
  | cons a p ih =>
    obtain ⟨q, h⟩ := ih
    exact ⟨.cons a q, append_cons_right h⟩
  | swap a b l => exact ⟨.swap a b _, append_swap_right _⟩
  | trans p q ih ih' =>
    obtain ⟨r, h⟩ := ih
    obtain ⟨r', h'⟩ := ih'
    refine ⟨.trans r r', ?_⟩
    have key {A B D M N N' N'' : C} {p : A ⟶ B} {q : B ⟶ D} {f : A ⊗ M ⟶ N} {f' : B ⊗ M ⟶ N'}
        {f'' : D ⊗ M ⟶ N''} {r : N ⟶ N'} {r' : N' ⟶ N''} (h : p ▷ M ≫ f' = f ≫ r)
        (h' : q ▷ M ≫ f'' = f' ≫ r') : (p ≫ q) ▷ M ≫ f'' = f ≫ r ≫ r' := by
      rw [comp_whiskerRight, Category.assoc, h', reassoc_of% h]
    exact key h h'

omit [SymmetricCategory C] in
/-- The step of `Path.exists_append_left` for one more factor in front. -/
theorem append_cons_left {A L M M' N N' : C} {p : M ⟶ M'} {f : L ⊗ M ⟶ N} {f' : L ⊗ M' ⟶ N'}
    {q : N ⟶ N'} (h : L ◁ p ≫ f' = f ≫ q) :
    (A ⊗ L) ◁ p ≫ (α_ A L M').hom ≫ A ◁ f' = ((α_ A L M).hom ≫ A ◁ f) ≫ A ◁ q := by
  rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← h, MonoidalCategory.whiskerLeft_comp,
    associator_naturality_right_assoc]

/-- Interchanges in the second list, compared with interchanges in the concatenation. -/
theorem Path.exists_append_left (l : List ι) {m m' : List ι} (p : Path m m') :
    ∃ q : Path (l ++ m) (l ++ m'),
      listTensor X l ◁ p.hom X ≫ (appendIso X l m').hom = (appendIso X l m).hom ≫ q.hom X := by
  induction l with
  | nil => exact ⟨p, leftUnitor_naturality _⟩
  | cons a l ih =>
    obtain ⟨q, h⟩ := ih
    exact ⟨.cons a q, append_cons_left h⟩

omit [SymmetricCategory C] in
/-- The step of `exists_append_assoc` for one more factor in front. -/
theorem append_assoc_cons {A L M N LM MN Q Q' : C} {f : L ⊗ M ⟶ LM} {g : M ⊗ N ⟶ MN}
    {h : LM ⊗ N ⟶ Q} {h' : L ⊗ MN ⟶ Q'} {q : Q ⟶ Q'}
    (w : (α_ L M N).hom ≫ L ◁ g ≫ h' = f ▷ N ≫ h ≫ q) :
    (α_ (A ⊗ L) M N).hom ≫ (A ⊗ L) ◁ g ≫ (α_ A L MN).hom ≫ A ◁ h' =
      ((α_ A L M).hom ≫ A ◁ f) ▷ N ≫ ((α_ A LM N).hom ≫ A ◁ h) ≫ A ◁ q := by
  have w' := congrArg (A ◁ ·) w
  simp only [MonoidalCategory.whiskerLeft_comp] at w'
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← w', associator_naturality_right_assoc]
  simp

/-- Concatenation is associative up to interchanges. -/
theorem exists_append_assoc (l m n : List ι) : ∃ q : Path ((l ++ m) ++ n) (l ++ (m ++ n)),
    (α_ _ _ _).hom ≫ listTensor X l ◁ (appendIso X m n).hom ≫ (appendIso X l (m ++ n)).hom =
      (appendIso X l m).hom ▷ listTensor X n ≫ (appendIso X (l ++ m) n).hom ≫ q.hom X := by
  induction l with
  | nil =>
    refine ⟨.refl _, ?_⟩
    have h {M N MN : C} (g : M ⊗ N ⟶ MN) : (α_ (𝟙_ C) M N).hom ≫ 𝟙_ C ◁ g ≫ (λ_ MN).hom =
        (λ_ M).hom ▷ N ≫ g ≫ 𝟙 _ := by simp
    exact h _
  | cons a l ih =>
    obtain ⟨q, h⟩ := ih
    exact ⟨.cons a q, append_assoc_cons h⟩

/-- The empty list is a right unit for concatenation up to interchanges. -/
theorem exists_append_nil (l : List ι) : ∃ q : Path (l ++ []) l,
    (ρ_ (listTensor X l)).hom = (appendIso X l []).hom ≫ q.hom X := by
  induction l with
  | nil =>
    have h : (ρ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 _ := by monoidal
    exact ⟨.refl _, h⟩
  | cons a l ih =>
    obtain ⟨q, h⟩ := ih
    refine ⟨.cons a q, ?_⟩
    have key {A L L' : C} {f : L ⊗ 𝟙_ C ⟶ L'} {q : L' ⟶ L} (h : (ρ_ L).hom = f ≫ q) :
        (ρ_ (A ⊗ L)).hom = ((α_ A L (𝟙_ C)).hom ≫ A ◁ f) ≫ A ◁ q := by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← h]; simp
    exact key h

variable (X) in
/-- The presentation of one factor. -/
def singlePres (a : ι) : X a ≅ listTensor X [a] := (ρ_ (X a)).symm

omit [SymmetricCategory C] in
/-- Presenting the first factor and the others separately gives the list itself. -/
theorem tensorPres_singlePres (a : ι) (l : List ι) :
    tensorPres (singlePres X a) (Iso.refl (listTensor X l)) = Iso.refl (listTensor X (a :: l)) := by
  ext
  have h (A L : C) : ((ρ_ A).inv ⊗ₘ 𝟙 L) ≫ (α_ A (𝟙_ C) L).hom ≫ A ◁ (λ_ L).hom = 𝟙 _ := by simp
  exact h _ _

namespace IsCan

variable {A B D A' B' : C} {l m n l' m' : List ι} {a : A ≅ listTensor X l} {b : B ≅ listTensor X m}
  {d : D ≅ listTensor X n} {a' : A' ≅ listTensor X l'} {b' : B' ≅ listTensor X m'}

/-- The inverse of a canonical isomorphism is canonical. -/
theorem inv {f : A ≅ B} (h : IsCan a b f.hom) : IsCan b a f.inv := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.symm, ?_⟩
  rw [Iso.inv_comp_eq, ← Category.assoc, hp, Category.assoc, Path.hom_symm, Category.comp_id]

/-- Tensor products of canonical morphisms are canonical. -/
theorem tensor {f : A ⟶ B} {g : A' ⟶ B'} (hf : IsCan a b f) (hg : IsCan a' b' g) :
    IsCan (tensorPres a a') (tensorPres b b') (f ⊗ₘ g) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  obtain ⟨r, hr⟩ := p.exists_append_right (X := X) l'
  obtain ⟨s, hs⟩ := q.exists_append_left (X := X) m
  refine ⟨.trans r s, ?_⟩
  change (f ⊗ₘ g) ≫ (b.hom ⊗ₘ b'.hom) ≫ (appendIso X m m').hom =
    ((a.hom ⊗ₘ a'.hom) ≫ (appendIso X l l').hom) ≫ r.hom X ≫ s.hom X
  rw [tensorHom_comp_tensorHom_assoc, hp, hq, Category.assoc, ← reassoc_of% hr, ← hs,
    ← tensorHom_comp_tensorHom_assoc, tensorHom_def (p.hom X), Category.assoc]

/-- Canonical morphisms stay canonical beside an unmoved first factor. -/
theorem whiskerLeft {f : A' ⟶ B'} (h : IsCan a' b' f) :
    IsCan (tensorPres a a') (tensorPres a b') (A ◁ f) := by
  rw [← id_tensorHom]; exact IsCan.tensor IsCan.id h

/-- Canonical morphisms stay canonical beside an unmoved second factor. -/
theorem whiskerRight {f : A ⟶ B} (h : IsCan a b f) :
    IsCan (tensorPres a a') (tensorPres b a') (f ▷ A') := by
  rw [← tensorHom_id]; exact h.tensor IsCan.id

/-- The associator is canonical. -/
theorem associator :
    IsCan (tensorPres (tensorPres a b) d) (tensorPres a (tensorPres b d)) (α_ A B D).hom := by
  obtain ⟨q, h⟩ := exists_append_assoc (X := X) l m n
  refine ⟨q, ?_⟩
  change (α_ A B D).hom ≫ (a.hom ⊗ₘ ((b.hom ⊗ₘ d.hom) ≫ (appendIso X m n).hom)) ≫
    (appendIso X l (m ++ n)).hom = ((((a.hom ⊗ₘ b.hom) ≫ (appendIso X l m).hom) ⊗ₘ d.hom) ≫
      (appendIso X (l ++ m) n).hom) ≫ q.hom X
  have e1 : (a.hom ⊗ₘ ((b.hom ⊗ₘ d.hom) ≫ (appendIso X m n).hom)) =
      (a.hom ⊗ₘ (b.hom ⊗ₘ d.hom)) ≫ listTensor X l ◁ (appendIso X m n).hom := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : (((a.hom ⊗ₘ b.hom) ≫ (appendIso X l m).hom) ⊗ₘ d.hom) =
      ((a.hom ⊗ₘ b.hom) ⊗ₘ d.hom) ≫ (appendIso X l m).hom ▷ listTensor X n := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e1, e2, Category.assoc, Category.assoc, Category.assoc, ← h, associator_naturality_assoc]

/-- The left unitor is canonical. -/
theorem leftUnitor : IsCan (tensorPres (Iso.refl (listTensor X [])) a) a (λ_ A).hom := by
  refine ⟨.refl _, ?_⟩
  change (λ_ A).hom ≫ a.hom = ((𝟙 (𝟙_ C) ⊗ₘ a.hom) ≫ (λ_ _).hom) ≫ 𝟙 _
  simp

/-- The right unitor is canonical. -/
theorem rightUnitor : IsCan (tensorPres a (Iso.refl (listTensor X []))) a (ρ_ A).hom := by
  obtain ⟨q, h⟩ := exists_append_nil (X := X) l
  refine ⟨q, ?_⟩
  have key {A L L' : C} (a : A ⟶ L) {f : L ⊗ 𝟙_ C ⟶ L'} {q : L' ⟶ L} (h : (ρ_ L).hom = f ≫ q) :
      (ρ_ A).hom ≫ a = ((a ⊗ₘ 𝟙 (𝟙_ C)) ≫ f) ≫ q := by
    rw [Category.assoc, ← h]; simp
  exact key _ h

/-- The braiding of two single factors is canonical. -/
theorem braiding_single (i j : ι) :
    IsCan (tensorPres (singlePres X i) (singlePres X j))
      (tensorPres (singlePres X j) (singlePres X i)) (β_ (X i) (X j)).hom := by
  refine ⟨.swap i j [], ?_⟩
  have h (A B : C) : (β_ A B).hom ≫ ((ρ_ B).inv ⊗ₘ (ρ_ A).inv) ≫ (α_ B (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫
      B ◁ (λ_ (A ⊗ 𝟙_ C)).hom = (((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫ (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫
        A ◁ (λ_ (B ⊗ 𝟙_ C)).hom) ≫ swapHead A B (𝟙_ C) := by
    have e (A B : C) : ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫ (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫
        A ◁ (λ_ (B ⊗ 𝟙_ C)).hom = (ρ_ (A ⊗ B)).inv ≫ (α_ A B (𝟙_ C)).hom := by monoidal
    rw [e, e, swapHead_eq]
    simp
  exact h _ _

/-- The braiding of a single factor with an ordered tensor product is canonical. -/
theorem braiding_single_list (i : ι) (m : List ι) :
    IsCan (tensorPres (singlePres X i) (Iso.refl (listTensor X m)))
      (tensorPres (Iso.refl (listTensor X m)) (singlePres X i))
      (β_ (X i) (listTensor X m)).hom := by
  induction m with
  | nil =>
    have h : (β_ (X i) (𝟙_ C)).hom = (ρ_ (X i)).hom ≫ (λ_ (X i)).inv := by simp
    change IsCan _ _ (β_ (X i) (𝟙_ C)).hom
    rw [h]
    exact rightUnitor.comp leftUnitor.inv
  | cons j m ih =>
    change IsCan _ _ (β_ (X i) (X j ⊗ listTensor X m)).hom
    rw [← tensorPres_singlePres, BraidedCategory.braiding_tensor_right_hom]
    exact associator.inv.comp ((braiding_single i j).whiskerRight.comp
      (associator.comp (ih.whiskerLeft.comp associator.inv)))

/-- The braiding of two ordered tensor products is canonical. -/
theorem braiding_list (l m : List ι) :
    IsCan (tensorPres (Iso.refl (listTensor X l)) (Iso.refl (listTensor X m)))
      (tensorPres (Iso.refl (listTensor X m)) (Iso.refl (listTensor X l)))
      (β_ (listTensor X l) (listTensor X m)).hom := by
  induction l with
  | nil =>
    have h : (β_ (𝟙_ C) (listTensor X m)).hom = (λ_ _).hom ≫ (ρ_ _).inv := by simp
    change IsCan _ _ (β_ (𝟙_ C) (listTensor X m)).hom
    rw [h]
    exact leftUnitor.comp rightUnitor.inv
  | cons i l ih =>
    change IsCan _ _ (β_ (X i ⊗ listTensor X l) (listTensor X m)).hom
    rw [← tensorPres_singlePres, BraidedCategory.braiding_tensor_left_hom]
    exact associator.comp (ih.whiskerLeft.comp (associator.inv.comp
      ((braiding_single_list i m).whiskerRight.comp associator)))

/-- A presentation is canonical. -/
theorem pres : IsCan a (Iso.refl (listTensor X l)) a.hom := ⟨.refl _, rfl⟩

/-- The braiding is canonical. -/
theorem braiding : IsCan (tensorPres a b) (tensorPres b a) (β_ A B).hom := by
  have h : (β_ A B).hom = (a.hom ⊗ₘ b.hom) ≫ (β_ _ _).hom ≫ (b.inv ⊗ₘ a.inv) := by
    rw [BraidedCategory.braiding_naturality_assoc]; simp
  rw [h]
  exact (pres.tensor pres).comp ((braiding_list l m).comp (pres.inv.tensor pres.inv))

/-- The interchange of the first two factors is canonical. -/
theorem swapHead :
    IsCan (tensorPres a (tensorPres b d)) (tensorPres b (tensorPres a d)) (swapHead A B D) :=
  associator.inv.comp (braiding.whiskerRight.comp associator)

end IsCan

section Nested

variable {κ : Type*} {Y : κ → C} {L : κ → List ι} (y : ∀ j, Y j ≅ listTensor X (L j))

/-- The presentation of an ordered tensor product of presented objects. -/
def listPres : ∀ M : List κ, listTensor Y M ≅ listTensor X (M.flatMap L)
  | [] => Iso.refl _
  | j :: M => tensorPres (y j) (listPres M)

/-- An ordered tensor product of canonical morphisms is canonical. -/
theorem isCan_listTensorMap {Y' : κ → C} {L' : κ → List ι} {y' : ∀ j, Y' j ≅ listTensor X (L' j)}
    {φ : ∀ j, Y j ⟶ Y' j} (h : ∀ j, IsCan (y j) (y' j) (φ j)) (M : List κ) :
    IsCan (listPres y M) (listPres y' M) (listTensorMap φ M) := by
  induction M with
  | nil => exact IsCan.id
  | cons j M ih => exact (h j).tensor ih

/-- Interchanges of neighbouring presented factors are canonical. -/
theorem isCan_pathHom {M M' : List κ} (p : Path M M') :
    IsCan (listPres y M) (listPres y M') (p.hom Y) := by
  induction p with
  | refl M => exact IsCan.id
  | cons j p ih => exact ih.whiskerLeft
  | swap j k M => exact IsCan.swapHead
  | trans p q ih ih' => exact ih.comp ih'

/-- The comparison with a concatenation is canonical for presented factors. -/
theorem isCan_appendIso (M M' : List κ) :
    IsCan (tensorPres (listPres y M) (listPres y M')) (listPres y (M ++ M'))
      (appendIso Y M M').hom := by
  induction M with
  | nil => exact IsCan.leftUnitor
  | cons j M ih => exact IsCan.associator.comp ih.whiskerLeft

/-- The presentation of an ordered tensor product of ordered tensor products is canonical. -/
theorem isCan_listPres {μ : Type*} {Z : μ → C} {G : μ → List κ}
    {z : ∀ k, Z k ≅ listTensor Y (G k)} {L' : μ → List ι} {z' : ∀ k, Z k ≅ listTensor X (L' k)}
    (h : ∀ k, IsCan (z' k) (listPres y (G k)) (z k).hom) (N : List μ) :
    IsCan (listPres z' N) (listPres y (N.flatMap G)) (listPres z N).hom := by
  induction N with
  | nil => exact IsCan.id
  | cons k N ih => exact ((h k).tensor ih).comp (isCan_appendIso y _ _)

end Nested

end ComplementaryLemmas.SymmetricCoherence
