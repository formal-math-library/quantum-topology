import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The classifying space of an abelian group

The classifying space of an abelian group is a simplicial abelian group. Its simplices of dimension
`d` are the sequences of `d + 1` elements that begin with zero.

## Main definitions

* `ComplementaryLemmas.classifyingSpace`: the classifying space.
-/

universe w

open CategoryTheory Opposite

noncomputable section

namespace ComplementaryLemmas

/-- The simplices of the classifying space of an abelian group. -/
abbrev ClassifyingSimplex (A : Type w) [AddCommGroup A] (d : SimplexCategory) : AddSubgroup
    (Fin (d.len + 1) → A) :=
  (Pi.evalAddMonoidHom (fun _ : Fin (d.len + 1) => A) 0).ker

/-- The simplicial structure of the classifying space. -/
def classifyingMap (A : Type w) [AddCommGroup A] {d e : SimplexCategory} (θ : e ⟶ d) :
    ClassifyingSimplex A d →+ ClassifyingSimplex A e where
  toFun c := ⟨fun i => c.1 (θ i) - c.1 (θ 0), sub_self _⟩
  map_zero' := Subtype.ext (funext fun _ => sub_self _)
  map_add' _ _ := Subtype.ext (funext fun _ => add_sub_add_comm _ _ _ _)

/-- The classifying space of an abelian group. -/
def classifyingSpace : AddCommGrpCat.{w} ⥤ SimplicialObject AddCommGrpCat.{w} where
  obj A :=
    { obj d := AddCommGrpCat.of (ClassifyingSimplex A d.unop)
      map θ := AddCommGrpCat.ofHom (classifyingMap A θ.unop)
      map_id d := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c => Subtype.ext (funext fun i =>
        (congrArg (c.1 i - ·) c.2).trans (sub_zero _)))
      map_comp θ η := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c => Subtype.ext (funext fun i =>
        (sub_sub_sub_cancel_right _ _ _).symm)) }
  map φ :=
    { app d := AddCommGrpCat.ofHom
        { toFun c := ⟨fun i => φ.hom (c.1 i), (congrArg φ.hom c.2).trans φ.hom.map_zero⟩
          map_zero' := Subtype.ext (funext fun _ => φ.hom.map_zero)
          map_add' _ _ := Subtype.ext (funext fun _ => φ.hom.map_add _ _) }
      naturality d e θ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c => Subtype.ext
        (funext fun i => φ.hom.map_sub _ _)) }

section Chain

variable {V : Type w} [Category.{w} V] {u : V} {A : Type w} [AddCommGroup A]
  (α : Multiplicative A →* End u)

/-- The elements of a group act by automorphisms. -/
theorem isIso_action (a : Multiplicative A) : IsIso (α a) :=
  ⟨α a⁻¹, (α.map_mul _ _).symm.trans ((congrArg α (inv_mul_cancel a)).trans α.map_one),
    (α.map_mul _ _).symm.trans ((congrArg α (mul_inv_cancel a)).trans α.map_one)⟩

/-- The chain of endomorphisms of an object given by the differences of a sequence of elements of a
group that acts on it. -/
def actionChain {d : ℕ} (c : Fin (d + 1) → A) : ComposableArrows V d where
  obj _ := u
  map {i j} _ := α (.ofAdd (c j - c i))
  map_id i := by
    rw [sub_self]
    exact α.map_one
  map_comp {i j l} f g := by
    rw [← sub_add_sub_cancel (c l) (c j) (c i)]
    exact α.map_mul _ _

/-- The faces and degeneracies of chains of endomorphisms. -/
theorem actionChain_classifyingMap {d e : SimplexCategory} (θ : e ⟶ d)
    (c : ClassifyingSimplex A d) : actionChain α (classifyingMap A θ c).1 =
      (actionChain α c.1).whiskerLeft (SimplexCategory.toCat.map θ).toFunctor :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    (congrArg (fun a => α (.ofAdd a)) (sub_sub_sub_cancel_right _ _ _))

/-- The chains of endomorphisms given by the simplices of the classifying space. -/
def actionMap : (classifyingSpace.obj (AddCommGrpCat.of A) ⋙ forget AddCommGrpCat : SSet.{w}) ⟶
    nerve V where
  app d := ↾fun (c : ClassifyingSimplex A d.unop) => actionChain α c.1
  naturality d _ θ := ConcreteCategory.hom_ext _ _ fun (c : ClassifyingSimplex A d.unop) =>
    actionChain_classifyingMap α θ.unop c

variable {α}

/-- If the group acts faithfully, then a chain of endomorphisms determines its simplex. -/
theorem eq_of_actionChain_eq (hα : Function.Injective α) {d : SimplexCategory}
    {c c' : ClassifyingSimplex A d} (h : actionChain α c.1 = actionChain α c'.1) : c = c' := by
  refine Subtype.ext (funext fun i => ?_)
  have h' := Multiplicative.ofAdd.injective (hα (Arrow.mk_injective _ _ (congrArg
    (fun F : ComposableArrows V d.len => Arrow.mk (F.map (homOfLE (Fin.zero_le i)))) h)))
  have h₀ : c.1 0 = 0 := c.2
  have h₀' : c'.1 0 = 0 := c'.2
  rwa [h₀, h₀', sub_zero, sub_zero] at h'

/-- If all automorphisms of an object are in the group, then every chain of automorphisms comes from
a simplex of the classifying space. -/
theorem exists_actionChain_eq (hα : ∀ φ : End u, IsIso φ → ∃ a, α a = φ) {d : SimplexCategory}
    {F : ComposableArrows V d.len} (hobj : ∀ i, F.obj i = u)
    (hF : ∀ i, IsIso (F.map (homOfLE (Fin.zero_le i)))) :
    ∃ c : ClassifyingSimplex A d, actionChain α c.1 = F := by
  obtain ⟨o, m, h₁, h₂⟩ := F
  obtain rfl : o = fun _ => u := funext hobj
  have hm (i) : ∃ a, α a = m (homOfLE (Fin.zero_le i)) := hα _ (hF i)
  choose c hc using hm
  refine ⟨⟨fun i => (c i).toAdd - (c 0).toAdd, sub_self _⟩,
    CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq ?_⟩
  have := hF i
  refine (cancel_epi (m (homOfLE (Fin.zero_le i)))).1 (Eq.trans ?_ (h₂ (homOfLE _) f))
  change m (homOfLE _) ≫ α (.ofAdd ((c j).toAdd - (c 0).toAdd - ((c i).toAdd - (c 0).toAdd))) =
    m (homOfLE (Fin.zero_le j))
  rw [← hc i, ← hc j, sub_sub_sub_cancel_right]
  exact (α.map_mul _ _).symm.trans (congrArg α (sub_add_cancel (c j).toAdd (c i).toAdd))

/-- A simplicial subset of a nerve that consists of the chains of automorphisms of one object is the
classifying space of the group of its automorphisms. -/
theorem isIso_lift_actionMap (hα : Function.Injective α) {K : (nerve V).Subcomplex}
    (h : SSet.Subcomplex.range (actionMap α) ≤ K)
    (h' : ∀ {d} {x : (nerve V).obj d}, x ∈ K.obj d →
      ∃ c : ClassifyingSimplex A d.unop, actionChain α c.1 = x) :
    IsIso (SSet.Subcomplex.lift (actionMap α) h) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  refine ⟨fun c c' hc => eq_of_actionChain_eq hα (congrArg Subtype.val hc), fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨c, rfl⟩ := h' hx
  exact ⟨c, rfl⟩

end Chain

end ComplementaryLemmas

end
