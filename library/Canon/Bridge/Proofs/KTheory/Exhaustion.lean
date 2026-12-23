/-
Split Grothendieck groups of categories exhausted by a directed family.
-/
import Canon.Lemmas.KTheory.SplitK0
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Mat
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Finite

/-!
# Split Grothendieck groups of categories exhausted by a directed family

Let additive functors `F j : c j ⥤ C` be compatible with transition functors `T` along a
directed order. Suppose every morphism between images is the image of one at every large
enough stage, and a morphism that is killed is killed at every large enough stage. The same then
holds for formal sums and for their idempotent completions. If moreover every object comes from
some stage, the classes of objects do, and a class that is killed in `C` is killed at a stage.

## Main definitions

* `KTheory.HomExhausted`: morphisms and their vanishing come from large stages.

## Main statements

* `KTheory.HomExhausted.mapMat`, `KTheory.HomExhausted.karoubi`: stability under formal sums and
  idempotent completion.
* `KTheory.exists_map_eq_of_exhausted`, `KTheory.exists_map_eq_zero_of_exhausted`: the statements
  on the split Grothendieck groups.
-/

universe v u u'

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents Filter

namespace KTheory

variable {J : Type*} [Preorder J] {c : J → Type u} [∀ j, Category.{v} (c j)]
  [∀ j, Preadditive (c j)] {C : Type u'} [Category.{v} C] [Preadditive C]
  {F : ∀ j, c j ⥤ C} [∀ j, (F j).Additive]
  {T : ∀ {i j}, i ≤ j → c i ⥤ c j} [∀ {i j} (h : i ≤ j), (T h).Additive]

/-- A morphism between images comes from every large enough stage, and a morphism that goes to
zero vanishes at every large enough stage. -/
structure HomExhausted (e : ∀ {i j} (h : i ≤ j), T h ⋙ F j ≅ F i) : Prop where
  /-- Morphisms between images come from large stages. -/
  hom : ∀ (i) (X Y : c i) (u : (F i).obj X ⟶ (F i).obj Y), ∀ᶠ j in atTop, ∀ h : i ≤ j,
    ∃ u' : (T h).obj X ⟶ (T h).obj Y,
      (F j).map u' = (e h).hom.app X ≫ u ≫ (e h).inv.app Y
  /-- Killed morphisms vanish at large stages. -/
  zero : ∀ (i) (X Y : c i) (u : X ⟶ Y), (F i).map u = 0 →
    ∀ᶠ j in atTop, ∀ h : i ≤ j, (T h).map u = 0

section Mat

variable (e : ∀ {i j} (h : i ≤ j), T h ⋙ F j ≅ F i)

/-- The compatibility on formal sums, summand by summand. -/
def matIso {i j} (h : i ≤ j) :
    (T h).mapMat_ ⋙ (F j).mapMat_ ≅ (F i).mapMat_ :=
  NatIso.ofComponents (fun M => Mat_.diagonalIso fun a => (e h).app (M.X a)) fun {M N} f => by
    ext a b
    exact (Mat_.comp_diagonal (fun a => (e h).hom.app (N.X a)) _ a b).trans
      (((e h).hom.naturality (f a b)).trans
        (Mat_.diagonal_comp (fun a => (e h).hom.app (M.X a)) ((F i).mapMat_.map f) a b).symm)

variable {e}

/-- Formal sums inherit exhaustion of morphisms. -/
theorem HomExhausted.mapMat (he : HomExhausted e) :
    HomExhausted (F := fun j => (F j).mapMat_) (T := fun h => (T h).mapMat_) (matIso e) where
  hom i M N f := by
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b =>
      he.hom i (M.X a) (N.X b) (f a b)] with j hj h
    refine ⟨fun a b => (hj a b h).choose, ?_⟩
    ext a b
    refine (hj a b h).choose_spec.trans ?_
    refine Eq.symm ((Mat_.diagonal_comp (fun a => (e h).hom.app (M.X a)) _ a b).trans ?_)
    exact congrArg _ (Mat_.comp_diagonal (fun b => (e h).inv.app (N.X b)) f a b)
  zero i M N f hf := by
    filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b =>
      he.zero i (M.X a) (N.X b) (f a b) (congrFun (congrFun hf a) b)] with j hj h
    ext a b
    exact hj a b h

/-- Formal sums inherit exhaustion of objects. -/
theorem eventually_exists_mat (hobj : ∀ X : C, ∀ᶠ j in atTop, ∃ Y, Nonempty ((F j).obj Y ≅ X))
    (M : Mat_ C) : ∀ᶠ j in atTop, ∃ N, Nonempty ((F j).mapMat_.obj N ≅ M) := by
  filter_upwards [eventually_all.2 fun a => hobj (M.X a)] with j hj
  exact ⟨⟨M.ι, fun a => (hj a).choose⟩,
    ⟨Mat_.diagonalIso fun a => (hj a).choose_spec.some⟩⟩

end Mat

section Karoubi

variable (e : ∀ {i j} (h : i ≤ j), T h ⋙ F j ≅ F i)

/-- The compatibility on idempotent completions. -/
def karoubiIso {i j} (h : i ≤ j) :
    (functorExtension₂ _ _).obj (T h) ⋙ (functorExtension₂ _ _).obj (F j) ≅
      (functorExtension₂ _ _).obj (F i) :=
  (functorExtension₂ _ _).mapIso (e h)

variable {e}

/-- An additive functor extends additively to idempotent completions. -/
instance {D E : Type*} [Category D] [Category E] [Preadditive D] [Preadditive E] (G : D ⥤ E)
    [G.Additive] : ((functorExtension₂ D E).obj G).Additive where
  map_add {_ _ f g} := Karoubi.hom_ext _ _ (G.map_add (f := f.f) (g := g.f))

omit [∀ j, (F j).Additive] [∀ {i j} (h : i ≤ j), (T h).Additive] in
/-- Idempotent completions inherit exhaustion of morphisms. -/
theorem HomExhausted.karoubi (he : HomExhausted e) :
    HomExhausted (F := fun j => (functorExtension₂ _ _).obj (F j))
      (T := fun h => (functorExtension₂ _ _).obj (T h)) (karoubiIso e) where
  hom i P Q f := by
    filter_upwards [he.hom i P.X Q.X f.f] with j hj h
    obtain ⟨u, hu⟩ := hj h
    refine ⟨⟨(T h).map P.p ≫ u ≫ (T h).map Q.p, ?_⟩, Karoubi.hom_ext _ _ ?_⟩
    · show (T h).map P.p ≫ ((T h).map P.p ≫ u ≫ (T h).map Q.p) ≫ (T h).map Q.p = _
      simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp, P.idem, Q.idem]
      rfl
    · have n1 := (e h).hom.naturality P.p
      have n2 := (e h).inv.naturality Q.p
      simp only [Functor.comp_map] at n1 n2
      have hP : ((karoubiIso e h).hom.app P).f =
          (F j).map ((T h).map P.p) ≫ (e h).hom.app P.X := by
        simp only [karoubiIso]
        rfl
      have hQ : ((karoubiIso e h).inv.app Q).f = (F i).map Q.p ≫ (e h).inv.app Q.X := by
        simp only [karoubiIso]
        rfl
      show (F j).map ((T h).map P.p ≫ u ≫ (T h).map Q.p) =
        ((karoubiIso e h).hom.app P).f ≫ f.f ≫ ((karoubiIso e h).inv.app Q).f
      rw [hP, hQ, Functor.map_comp, Functor.map_comp, hu, n2]
      simp only [Category.assoc]
      erw [Category.assoc, Category.assoc]
      rfl
  zero i P Q f hf := by
    filter_upwards [he.zero i P.X Q.X f.f (congrArg Karoubi.Hom.f hf)] with j hj h
    exact Karoubi.hom_ext _ _ (hj h)

variable [IsDirected J (· ≤ ·)] [Nonempty J]

/-- Every summand comes from a stage when every object comes from the large ones. -/
theorem exists_karoubi (he : HomExhausted e)
    (hobj : ∀ X : C, ∀ᶠ j in atTop, ∃ Y, Nonempty ((F j).obj Y ≅ X)) (P : Karoubi C) :
    ∃ j Q, Nonempty (((functorExtension₂ _ _).obj (F j)).obj Q ≅ P) := by
  obtain ⟨i, M, ⟨g⟩⟩ := (hobj P.X).exists
  let w : (F i).obj M ⟶ (F i).obj M := g.hom ≫ P.p ≫ g.inv
  obtain ⟨j, hj, h⟩ := ((he.hom i M M w).and (eventually_ge_atTop i)).exists
  obtain ⟨u, hu⟩ := hj h
  have huu : (F j).map (u ≫ u - u) = 0 := by
    simp [Functor.map_sub, hu, w]
  obtain ⟨l, hl, h'⟩ := ((he.zero j _ _ (u ≫ u - u) huu).and (eventually_ge_atTop j)).exists
  have hq : (T h').map u ≫ (T h').map u = (T h').map u := by
    rw [← Functor.map_comp, ← sub_eq_zero, ← Functor.map_sub]
    exact hl h'
  refine ⟨l, ⟨_, (T h').map u, hq⟩, ⟨?_⟩⟩
  let a : (F l).obj ((T h').obj ((T h).obj M)) ≅ P.X :=
    (e h').app _ ≪≫ (e h).app M ≪≫ g
  have ha : (F l).map ((T h').map u) ≫ a.hom = a.hom ≫ P.p := by
    have n1 := (e h').hom.naturality u
    simp only [Functor.comp_map] at n1
    simp [a, reassoc_of% n1, hu, w]
  have ha' : a.inv ≫ (F l).map ((T h').map u) = P.p ≫ a.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, ha]
  exact
    { hom := ⟨a.hom ≫ P.p, by
        show (F l).map ((T h').map u) ≫ (a.hom ≫ P.p) ≫ P.p = a.hom ≫ P.p
        rw [Category.assoc, P.idem, reassoc_of% ha, P.idem]⟩
      inv := ⟨P.p ≫ a.inv, by
        show P.p ≫ (P.p ≫ a.inv) ≫ (F l).map ((T h').map u) = P.p ≫ a.inv
        rw [Category.assoc, ha', P.idem_assoc, P.idem_assoc]⟩
      hom_inv_id := Karoubi.hom_ext _ _ (by
        show (a.hom ≫ P.p) ≫ P.p ≫ a.inv = (F l).map ((T h').map u)
        rw [Category.assoc, P.idem_assoc, ← reassoc_of% ha, Iso.hom_inv_id, Category.comp_id])
      inv_hom_id := Karoubi.hom_ext _ _ (by
        show (P.p ≫ a.inv) ≫ a.hom ≫ P.p = P.p
        rw [Category.assoc, Iso.inv_hom_id_assoc, P.idem]) }

end Karoubi

section SplitK0

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [IsDirected J (· ≤ ·)] [Nonempty J] [∀ j, HasFiniteBiproducts (c j)]
  [HasFiniteBiproducts C] {e : ∀ {i j} (h : i ≤ j), T h ⋙ F j ≅ F i}

omit [Nonempty J] [∀ {i j} (h : i ≤ j), (T h).Additive] in
include e in
/-- Every class comes from a stage. -/
theorem exists_map_eq_of_exhausted (hobj : ∀ X : C, ∃ j Y, Nonempty ((F j).obj Y ≅ X))
    (x : SplitK0 C) : ∃ j y, SplitK0.map (F j) y = x := by
  obtain ⟨X, Y, rfl⟩ := SplitK0.exists_of_sub_of x
  obtain ⟨i, X', ⟨a⟩⟩ := hobj X
  obtain ⟨l, Y', ⟨b⟩⟩ := hobj Y
  obtain ⟨j, hi, hl⟩ := exists_ge_ge i l
  refine ⟨j, SplitK0.of ((T hi).obj X') - SplitK0.of ((T hl).obj Y'), ?_⟩
  rw [map_sub, SplitK0.map_of, SplitK0.map_of]
  exact congrArg₂ (· - ·) (SplitK0.of_iso ((e hi).app X' ≪≫ a))
    (SplitK0.of_iso ((e hl).app Y' ≪≫ b))

/-- A class that goes to zero is killed at a stage. -/
theorem exists_map_eq_zero_of_exhausted (he : HomExhausted e)
    (hobj : ∀ X : C, ∃ j Y, Nonempty ((F j).obj Y ≅ X))
    (hT : ∀ {i j l} (h : i ≤ j) (h' : j ≤ l), Nonempty (T h ⋙ T h' ≅ T (h.trans h')))
    {i : J} {y : SplitK0 (c i)} (hy : SplitK0.map (F i) y = 0) :
    ∃ j, ∃ h : i ≤ j, SplitK0.map (T h) y = 0 := by
  obtain ⟨P, Q, rfl⟩ := SplitK0.exists_of_sub_of y
  rw [map_sub, SplitK0.map_of, SplitK0.map_of, sub_eq_zero] at hy
  obtain ⟨Z, ⟨φ⟩⟩ := SplitK0.of_eq_of_iff.1 hy
  obtain ⟨l, Z', ⟨z⟩⟩ := hobj Z
  obtain ⟨j, hi, hl⟩ := exists_ge_ge i l
  have := preservesBinaryBiproducts_of_preservesBiproducts (F j)
  let Z₁ := (T hl).obj Z'
  let ψ : (F j).obj ((T hi).obj P ⊞ Z₁) ≅ (F j).obj ((T hi).obj Q ⊞ Z₁) :=
    (F j).mapBiprod _ _ ≪≫ biprod.mapIso ((e hi).app P) ((e hl).app Z' ≪≫ z) ≪≫ φ ≪≫
      (biprod.mapIso ((e hi).app Q) ((e hl).app Z' ≪≫ z)).symm ≪≫ ((F j).mapBiprod _ _).symm
  obtain ⟨m, ⟨hu, hv⟩, h⟩ := (((he.hom j _ _ ψ.hom).and (he.hom j _ _ ψ.inv)).and
    (eventually_ge_atTop j)).exists
  obtain ⟨u, hu⟩ := hu h
  obtain ⟨v, hv⟩ := hv h
  have h₁ : (F m).map (u ≫ v - 𝟙 _) = 0 := by simp [Functor.map_sub, hu, hv]
  have h₂ : (F m).map (v ≫ u - 𝟙 _) = 0 := by simp [Functor.map_sub, hu, hv]
  obtain ⟨n, ⟨hn₁, hn₂⟩, h'⟩ := (((he.zero m _ _ _ h₁).and (he.zero m _ _ _ h₂)).and
    (eventually_ge_atTop m)).exists
  replace hn₁ := hn₁ h'
  replace hn₂ := hn₂ h'
  rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, CategoryTheory.Functor.map_id] at hn₁ hn₂
  have := (SplitK0.of_iso (⟨(T h').map u, (T h').map v, hn₁, hn₂⟩ :
    (T h').obj ((T h).obj ((T hi).obj P ⊞ Z₁)) ≅ (T h').obj ((T h).obj ((T hi).obj Q ⊞ Z₁))))
  simp only [← SplitK0.map_of, SplitK0.of_biprod, map_add, add_left_inj] at this
  refine ⟨n, hi.trans (h.trans h'), ?_⟩
  obtain ⟨a⟩ := hT hi h
  obtain ⟨b⟩ := hT (hi.trans h) h'
  simp only [SplitK0.map_of] at this
  rw [map_sub, SplitK0.map_of, SplitK0.map_of, sub_eq_zero, ← SplitK0.of_iso (b.app P),
    ← SplitK0.of_iso (b.app Q)]
  exact (SplitK0.of_iso ((T h').mapIso (a.app P))).symm.trans
    (this.trans (SplitK0.of_iso ((T h').mapIso (a.app Q))))

end SplitK0

end KTheory
