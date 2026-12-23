import Canon.HigherFusion.FusionTwo.Classification.BZTwo
import Canon.Lemmas.ComplementaryLemmas.SuperVectorAutomorphism
import Canon.Lemmas.HigherCat.Equivariant
import Mathlib.CategoryTheory.Center.Basic

/-!
# Tests for superspaces

* **`Bℤ/2`.** One vertex, exactly two edges, and the non-trivial edge squares to the trivial one.
  It is the 2-group of braided automorphisms of the category of super vector spaces.
* **Involutions.** Those of the identity functor are the actions of the category with one object and
  morphisms `ℤ/2` that fix the objects. Those of the identity functor of a group, as a category with
  one object, are the central elements whose square is one; a transposition is none.
* **Superspaces.** The classifying space of a group becomes a superspace by exactly one such
  element: these are the supergroups.  `Bℤ/2` acts trivially on vertices.  The regular superspace
  has one vertex but no point: nothing maps to it from a superspace whose space is a point.
-/

namespace HigherFusion.BZTwoSanity

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

/-- The non-trivial element of `ℤ/2`. -/
abbrev gen : Parity.{u} := ULift.up (Multiplicative.ofAdd 1)

theorem gen_ne_one : gen.{u} ≠ 1 := fun h => absurd (congrArg ULift.down h) (by decide)

theorem eq_one_or_eq_gen (z : Parity.{u}) : z = 1 ∨ z = gen := by
  obtain ⟨z⟩ := z
  have : ∀ z : Multiplicative (ZMod 2), z = 1 ∨ z = Multiplicative.ofAdd 1 := by
    unfold Multiplicative; decide
  rcases this z with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The edge of `Bℤ/2` given by an element of `ℤ/2`. -/
def edge (z : Parity.{u}) : BZTwo.{u}.X _⦋1⦌ :=
  ComposableArrows.mk₁ (show SingleObj.star Parity.{u} ⟶ SingleObj.star Parity.{u} from z)

/-- The element of an edge of `Bℤ/2`. -/
def label (e : BZTwo.{u}.X _⦋1⦌) : Parity.{u} := ComposableArrows.hom e

theorem label_edge (z : Parity.{u}) : label (edge z) = z := rfl

theorem edge_injective : Function.Injective edge.{u} := fun _ _ h => congrArg label h

theorem edge_label (e : BZTwo.{u}.X _⦋1⦌) : edge (label e) = e :=
  ComposableArrows.ext₁ (F := edge (label e)) (G := e) rfl rfl (by simp [label, edge])

theorem BZTwo_vertex_subsingleton (x y : BZTwo.{u}.X _⦋0⦌) : x = y :=
  ComposableArrows.ext₀ (Subsingleton.elim (α := PUnit) _ _)

theorem BZTwo_edge (e : BZTwo.{u}.X _⦋1⦌) : e = edge 1 ∨ e = edge gen :=
  (eq_one_or_eq_gen (label e)).imp (fun h => (edge_label e).symm.trans (congrArg edge h))
    fun h => (edge_label e).symm.trans (congrArg edge h)

theorem BZTwo_edge_ne : edge.{u} gen ≠ edge 1 := fun h => gen_ne_one (edge_injective h)

theorem BZTwo_gen_mul_gen :
    HigherCat.mulApp BZTwo.{u}.X (edge gen) (edge gen) = edge 1 :=
  (edge_label _).symm.trans (congrArg edge (ULift.ext _ _ (by decide)))

theorem label_mul (x y : BZTwo.{u}.X _⦋1⦌) :
    label (HigherCat.mulApp BZTwo.X x y) = label x * label y := rfl

/-- **`Bℤ/2` is the 2-group `Aut^br(sVect)`.** Over an algebraically closed field with `2 ≠ 0` every
braided linear functor from super vector spaces to themselves is isomorphic to the identity by a
monoidal isomorphism, and the monoidal automorphisms of the identity are the edges of `Bℤ/2`, with
their product. -/
theorem exists_equiv_braidedAut (k : Type u) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0) :
    (∀ (F : (TensorCat.SuperVec k).1 ⥤ (TensorCat.SuperVec k).1) [F.Braided] [F.Additive]
      [F.Linear k], ∃ τ : F ≅ 𝟭 _, NatTrans.IsMonoidal τ.hom) ∧
    ∃ e : BZTwo.{u}.X _⦋1⦌ ≃
        {τ : 𝟭 (TensorCat.SuperVec k).1 ≅ 𝟭 _ // NatTrans.IsMonoidal τ.hom},
      ∀ x y, (e (HigherCat.mulApp BZTwo.X x y)).1 = (e x).1 ≪≫ (e y).1 := by
  classical
  refine ⟨fun F => ComplementaryLemmas.SuperVectorAutomorphism.exists_iso_id k h2 F, ?_⟩
  obtain ⟨σ, hσ, hσσ, h⟩ := ComplementaryLemmas.SuperVectorAutomorphism.exists_parity k h2
  let f : Parity.{u} → {τ : 𝟭 (TensorCat.SuperVec k).1 ≅ 𝟭 _ // NatTrans.IsMonoidal τ.hom} :=
    fun z => if z = 1 then ⟨Iso.refl _, (h _).2 (.inl rfl)⟩ else ⟨σ, (h _).2 (.inr rfl)⟩
  have f1 : (f 1).1 = Iso.refl _ := congrArg Subtype.val (if_pos rfl)
  have fg : (f gen).1 = σ := congrArg Subtype.val (if_neg gen_ne_one)
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun τ => ?_⟩
    · rcases eq_one_or_eq_gen a with rfl | rfl <;> rcases eq_one_or_eq_gen b with rfl | rfl
      · rfl
      · exact absurd (fg.symm.trans ((congrArg Subtype.val hab).symm.trans f1)) hσ
      · exact absurd (fg.symm.trans ((congrArg Subtype.val hab).trans f1)) hσ
      · rfl
    · rcases (h τ.1).1 τ.2 with e | e
      · exact ⟨1, Subtype.ext (f1.trans e.symm)⟩
      · exact ⟨gen, Subtype.ext (fg.trans e.symm)⟩
  refine ⟨(⟨label, edge, edge_label, label_edge⟩ : BZTwo.{u}.X _⦋1⦌ ≃ Parity.{u}).trans
    (Equiv.ofBijective f hf), fun x y => ?_⟩
  show (f (label x * label y)).1 = (f (label x)).1 ≪≫ (f (label y)).1
  rcases eq_one_or_eq_gen (label x) with hx | hx <;>
    rcases eq_one_or_eq_gen (label y) with hy | hy <;> rw [hx, hy]
  · rw [one_mul, f1, Iso.refl_trans]
  · rw [one_mul, f1, Iso.refl_trans]
  · rw [mul_one, f1, Iso.trans_refl]
  · rw [show gen.{u} * gen = 1 from ULift.ext _ _ (by decide), f1, fg, hσσ]

/-- The involution given by identities. -/
def trivialInvolution (C : Type u) [Category.{u} C] : IdInvolution C where
  app X := 𝟙 X
  naturality _ := by simp
  square _ := by simp

/-- The translation of `Bℤ/2` by its non-trivial element. -/
def translation : IdInvolution ParityCat.{u} where
  app _ := gen
  naturality f := mul_comm (G := Parity.{u}) gen f
  square _ := (ULift.ext _ _ (by decide) : gen * gen = (1 : Parity.{u}))

theorem translation_pow_gen :
    (translation.pow gen (SingleObj.star Parity.{u}) : Parity.{u}) = gen := by
  unfold IdInvolution.pow
  rw [if_neg gen_ne_one]
  rfl

/-- The involutions are the elements of square one in Mathlib's centre of the category, the
endomorphisms of its identity functor. -/
theorem exists_equiv_catCenter (C : Type u) [Category.{v} C] :
    ∃ e : IdInvolution C ≃ {z : CatCenter C // z * z = 1},
      ∀ (θ : IdInvolution C) (X : C), (e θ).1.app X = θ.app X :=
  ⟨{ toFun := fun θ => ⟨{ app := θ.app, naturality := fun _ _ f => θ.naturality f },
      CatCenter.ext _ _ θ.square⟩
     invFun := fun z => ⟨z.1.app, z.1.naturality, fun X => congrArg (CatCenter.app · X) z.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ => rfl⟩

/-- An action of the category with one object and morphisms `ℤ/2` on a category that fixes the
objects is the action by one involution, and by only one. -/
theorem existsUnique_involution_of_action {C : Type u} [Category.{v} C]
    (act : Parity.{max u v} → ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y))
    (act_one : ∀ {X Y : C} (f : X ⟶ Y), act 1 f = f)
    (act_comp : ∀ a b {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      act (a * b) (f ≫ g) = act a f ≫ act b g) :
    ∃! θ : IdInvolution C, ∀ z {X Y : C} (f : X ⟶ Y), act z f = f ≫ θ.pow z Y := by
  have hr : ∀ z {X Y : C} (f : X ⟶ Y), act z f = f ≫ act z (𝟙 Y) := fun z X Y f => by
    have h := act_comp 1 z f (𝟙 Y)
    rwa [one_mul, Category.comp_id, act_one] at h
  have hl : ∀ z {X Y : C} (f : X ⟶ Y), act z f = act z (𝟙 X) ≫ f := fun z X Y f => by
    have h := act_comp z 1 (𝟙 X) f
    rwa [mul_one, Category.id_comp, act_one] at h
  have pow_gen : ∀ (θ : IdInvolution C) (X : C), θ.pow gen X = θ.app X := fun _ _ =>
    if_neg gen_ne_one
  refine ⟨⟨fun X => act gen (𝟙 X), fun f => (hr gen f).symm.trans (hl gen f), fun X => ?_⟩,
    fun z X Y f => ?_, fun θ hθ => ?_⟩
  · rw [← act_comp, Category.comp_id, show gen * gen = (1 : Parity.{max u v}) from
      ULift.ext _ _ (by decide), act_one]
  · rcases eq_one_or_eq_gen z with rfl | rfl
    · rw [act_one, IdInvolution.pow_one, Category.comp_id]
    · rw [pow_gen, hr]
  · have h : θ.app = fun X => act gen (𝟙 X) := funext fun X => by
      rw [hθ, Category.id_comp, pow_gen]
    obtain ⟨a, _, _⟩ := θ
    obtain rfl : a = _ := h
    rfl

/-- An involution on `B G` is a central element whose square is one. -/
theorem involution_central {G : Type u} [Group G] (θ : IdInvolution (SingleObj G)) (g : G) :
    (θ.app (SingleObj.star G) : G) * g = g * θ.app (SingleObj.star G) ∧
      (θ.app (SingleObj.star G) : G) * θ.app (SingleObj.star G) = 1 :=
  ⟨θ.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g, θ.square _⟩

/-- A central element whose square is one gives an involution on `B G`. -/
theorem exists_involution_of_central {G : Type u} [Group G] (c : G) (hc : ∀ g, c * g = g * c)
    (h2 : c * c = 1) : ∃ θ : IdInvolution (SingleObj G), (θ.app (SingleObj.star G) : G) = c :=
  ⟨{ app := fun _ => c, naturality := fun f => hc f, square := fun _ => h2 }, rfl⟩

/-- A transposition is no involution on `B S₃`. -/
theorem involution_ne_swap (θ : IdInvolution (SingleObj (Equiv.Perm (Fin 3)))) :
    (θ.app (SingleObj.star _) : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by
  intro h
  have e : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 * Equiv.swap 0 1 := by
    have := (involution_central θ (Equiv.swap 1 2)).1
    rwa [h] at this
  exact absurd (congrArg (fun f : Equiv.Perm (Fin 3) => f 0) e) (by decide)

/-- The inverse of `Bℤ/2`, each element being its own. -/
noncomputable instance grpObjBZTwo : GrpObj BZTwo.{u}.X where
  inv := 𝟙 _
  left_inv := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => by
      rcases eq_one_or_eq_gen (x.map f : Parity.{u}) with e | e <;>
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm <;>
        change @id Parity.{u} (x.map f) * @id Parity.{u} (x.map f) = (1 : Parity.{u}) <;>
        erw [e] <;> exact ULift.ext _ _ (by decide)
  right_inv := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _) fun i j f => by
      rcases eq_one_or_eq_gen (x.map f : Parity.{u}) with e | e <;>
        refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm <;>
        change @id Parity.{u} (x.map f) * @id Parity.{u} (x.map f) = (1 : Parity.{u}) <;>
        erw [e] <;> exact ULift.ext _ _ (by decide)

section Supergroup

/-- The label of the result of `z` acting on the edge `g` of the classifying space of a group. -/
def actLabel {G : Type u} [Group G] [ModObj BZTwo.{u}.X (nerve (SingleObj G))] (z : Parity.{u})
    (g : G) : G :=
  ComposableArrows.hom (HigherCat.smulApp BZTwo.X (nerve (SingleObj G)) (edge z)
    (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from g)))

/-- The label of an edge acted on is a function of the two labels. -/
theorem hom_smulApp_edge {G : Type u} [Group G] [ModObj BZTwo.{u}.X (nerve (SingleObj G))]
    (z : BZTwo.{u}.X _⦋1⦌) (x : (nerve (SingleObj G)) _⦋1⦌) :
    ComposableArrows.hom (HigherCat.smulApp BZTwo.X (nerve (SingleObj G)) z x) =
      actLabel (label z) (ComposableArrows.hom x) := by
  unfold actLabel
  rw [edge_label]
  congr
  exact ComposableArrows.ext₁ (F := x) rfl rfl (by simp)

theorem actLabel_mul {G : Type u} [Group G] [ModObj BZTwo.{u}.X (nerve (SingleObj G))]
    (a b : Parity.{u}) (g h : G) :
    actLabel (a * b) (g * h) = actLabel a g * actLabel b h := by
  let z : BZTwo.{u}.X _⦋2⦌ := ComposableArrows.mk₂
    (show SingleObj.star Parity.{u} ⟶ SingleObj.star Parity.{u} from b)
    (show SingleObj.star Parity.{u} ⟶ SingleObj.star Parity.{u} from a)
  let x : (nerve (SingleObj G)) _⦋2⦌ := ComposableArrows.mk₂
    (show SingleObj.star G ⟶ SingleObj.star G from h)
    (show SingleObj.star G ⟶ SingleObj.star G from g)
  let y := HigherCat.smulApp BZTwo.X (nerve (SingleObj G)) z x
  have face (δ : ⦋1⦌ ⟶ ⦋2⦌) :
      ComposableArrows.hom ((nerve (SingleObj G)).map δ.op y) =
        actLabel (label (BZTwo.{u}.X.map δ.op z))
          (ComposableArrows.hom ((nerve (SingleObj G)).map δ.op x)) :=
    (congrArg ComposableArrows.hom
      (HigherCat.map_smulApp BZTwo.X (nerve (SingleObj G)) δ.op z x)).trans
      (hom_smulApp_edge _ _)
  refine ((face (SimplexCategory.δ 1)).symm.trans ?_).trans
    (congrArg₂ (fun p q : G => p * q) (face (SimplexCategory.δ 0)) (face (SimplexCategory.δ 2)))
  exact Functor.map_comp y (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
    (homOfLE (show (1 : Fin 3) ≤ 2 by decide))

theorem actLabel_one {G : Type u} [Group G] [ModObj BZTwo.{u}.X (nerve (SingleObj G))] (g : G) :
    actLabel (1 : Parity.{u}) g = g := by
  have h : edge.{u} 1 = HigherCat.oneApp BZTwo.{u}.X _ := edge_label (HigherCat.oneApp BZTwo.X _)
  unfold actLabel
  rw [h]
  exact (congrArg ComposableArrows.hom (HigherCat.oneApp_smulApp BZTwo.{u}.X
    (nerve (SingleObj G)) (n := op ⦋1⦌) _)).trans rfl

/-- Every action of `Bℤ/2` on the classifying space of a group is the action by an involution of
the identity functor, that is by a central element whose square is one, and by only one. -/
theorem action_on_classifyingSpace {G : Type u} [Group G]
    [ModObj BZTwo.{u}.X (nerve (SingleObj G))] :
    ∃! θ : IdInvolution (SingleObj G), ∀ (n : SimplexCategoryᵒᵖ) (z : BZTwo.{u}.X.obj n)
      (x : (nerve (SingleObj G)).obj n),
      HigherCat.smulApp BZTwo.X (nerve (SingleObj G)) z x =
        HigherCat.smulApp BZTwo.X θ.superspace.X z x := by
  let c : G := actLabel (gen : Parity.{u}) 1
  have hl (a : Parity.{u}) (g : G) : actLabel a g = g * actLabel a 1 := by
    simpa [actLabel_one] using actLabel_mul (1 : Parity.{u}) a g 1
  have hr (a : Parity.{u}) (g : G) : actLabel a g = actLabel a 1 * g := by
    simpa [actLabel_one] using actLabel_mul a (1 : Parity.{u}) 1 g
  have h2 : c * c = 1 := by
    have h := (actLabel_mul (gen : Parity.{u}) gen (1 : G) 1).symm
    rwa [mul_one (1 : G), (ULift.ext _ _ (by decide) : gen.{u} * gen = (1 : Parity.{u})),
      actLabel_one] at h
  obtain ⟨θ, hθ⟩ := exists_involution_of_central c
    (fun g => (hr gen g).symm.trans (hl gen g)) h2
  refine ⟨θ, fun n z x => ?_, fun η hη => ?_⟩
  · refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := PUnit) _ _)
      fun i j f => ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change _ = x.map f ≫ θ.pow (z.map f) _
    have h := congrArg ComposableArrows.hom (HigherCat.map_smulApp BZTwo.X (nerve (SingleObj G))
      (SimplexCategory.mkOfLe i j (leOfHom f)).op z x)
    refine (h.trans (hom_smulApp_edge _ _)).trans ?_
    change actLabel (z.map f : Parity.{u}) (x.map f : G) = _
    rcases eq_one_or_eq_gen (z.map f : Parity.{u}) with e | e <;> rw [e]
    · rw [actLabel_one]
      exact ((congrArg (x.map f ≫ ·) (θ.pow_one _)).trans (Category.comp_id _)).symm
    · rw [hr gen]
      unfold IdInvolution.pow
      rw [if_neg gen_ne_one]
      exact congrArg (· * (x.map f : G)) hθ.symm
  · have app_eq : ∀ X, η.app X = θ.app X := by
      intro X
      obtain rfl : X = SingleObj.star G := Subsingleton.elim (α := PUnit) _ _
      refine Eq.trans ?_ hθ.symm
      have h := congrArg ComposableArrows.hom (hη _ (edge gen)
        (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from (1 : G))))
      refine (Eq.trans h ?_).symm
      change (η.pow gen (SingleObj.star G) : G) * 1 = η.app (SingleObj.star G)
      rw [mul_one]
      unfold IdInvolution.pow
      rw [if_neg gen_ne_one]
    obtain ⟨a, _, _⟩ := η
    obtain ⟨b, _, _⟩ := θ
    obtain rfl : a = b := funext app_eq
    rfl

/-- A superspace whose space is the classifying space of a group is that of an involution, that is
of a central element whose square is one, and of only one. -/
theorem superspace_classifyingSpace {G : Type u} [Group G]
    (m : ModObj BZTwo.{u}.X (nerve (SingleObj G))) :
    ∃! θ : IdInvolution (SingleObj G),
      ({ X := nerve (SingleObj G), mod := m } : Superspace.{u}) = θ.superspace := by
  obtain ⟨θ, h, hu⟩ := action_on_classifyingSpace (G := G)
  refine ⟨θ, ?_, fun η hη => hu η fun n z x => ?_⟩
  · have e : m.smul = θ.modObj.smul := by
      ext n p
      exact h n p.1 p.2
    obtain ⟨s, _, _⟩ := m
    obtain rfl := e
    rfl
  · have e := eq_of_heq (CategoryTheory.Mod.mk.inj hη).2
    subst e
    rfl

end Supergroup

/-- The superspace of a category with an involution determines the involution: the non-trivial edge
of `Bℤ/2` sends the identity of an object to the involution at this object. -/
theorem superspace_injective (C : Type u) [Category.{v} C] :
    Function.Injective (IdInvolution.superspace (C := C)) := by
  intro θ η h
  have e := eq_of_heq (CategoryTheory.Mod.mk.inj h).2
  have pow_gen (ζ : IdInvolution C) (X : C) : 𝟙 X ≫ ζ.pow gen X = ζ.app X := by
    rw [Category.id_comp, IdInvolution.pow, if_neg gen_ne_one]
  have key : θ.app = η.app := funext fun X => by
    have h' := congr_arg_heq (fun m : ModObj BZTwo.{max u v}.X (nerve C) => ComposableArrows.hom
      (m.smul.app (op ⦋1⦌) (edge gen, ComposableArrows.mk₁ (𝟙 X)))) e
    exact (pow_gen θ X).symm.trans ((eq_of_heq h').trans (pow_gen η X))
  obtain ⟨a, _, _⟩ := θ
  obtain ⟨b, _, _⟩ := η
  obtain rfl : a = b := key
  rfl

/-- The action of `Bℤ/2` fixes the vertices of a superspace. -/
theorem smul_vertex (X : Superspace.{u}) (z : BZTwo.{u}.X _⦋0⦌) (x : X.X _⦋0⦌) :
    HigherCat.smulApp BZTwo.X X.X z x = x := by
  rw [BZTwo_vertex_subsingleton z (HigherCat.oneApp BZTwo.X _), HigherCat.oneApp_smulApp]

/-- The regular superspace has one vertex but no point: nothing maps to it from a superspace whose
space is a point. -/
theorem exists_vertex_without_point : ∃ X : Superspace.{u}, Nonempty (Unique (X.X _⦋0⦌)) ∧
    ∀ P : Superspace.{u}, (∀ n, Nonempty (Unique (P.X.obj n))) → IsEmpty (P ⟶ X) := by
  refine ⟨.regular BZTwo.{u}.X, ⟨⟨⟨HigherCat.oneApp BZTwo.X _⟩, fun _ =>
    BZTwo_vertex_subsingleton _ _⟩⟩, fun P hP => ⟨fun f => ?_⟩⟩
  obtain ⟨u⟩ := hP (op ⦋1⦌)
  have h := (HigherCat.isModHom_iff_smulApp BZTwo.{u}.X P.X _ f.hom).1 inferInstance (op ⦋1⦌)
    (edge gen) u.default
  rw [u.uniq (HigherCat.smulApp BZTwo.X P.X (edge gen) u.default)] at h
  have h' : label (f.hom.app (op ⦋1⦌) u.default) = gen * label (f.hom.app (op ⦋1⦌) u.default) :=
    congrArg label h
  exact gen_ne_one (mul_eq_right.1 h'.symm)

end HigherFusion.BZTwoSanity
