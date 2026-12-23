/-
Products of pointed categories over finite families of finite sets of points.
-/
import Canon.RepresentationTheory.GeometricLanglands.BoundaryTheory.FactorizationAlgebra
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Products of pointed categories over finite sets of points

Let every point `x` of a set `P` carry a category `A_x` with an object `a_x`.  A finite family
`F = (F_k)` of finite subsets of `P` has the product `Z_F` of the categories `A_x` over all `k` and
all `x ∈ F_k`, and a disjoint inclusion `F ⟶ G` gives the functor `Z_F ⥤ Z_G` that puts the object
`a_x` at the new points `x`.  These are the values of a braided functor to the category of
categories, for the juxtaposition of families and the product of categories.

* `ComplementaryLemmas.FactorizationCategories.Value A F`: the product `Z_F`.
* `ComplementaryLemmas.FactorizationCategories.extend A a f`: the functor `Z_F ⥤ Z_G`.
* `ComplementaryLemmas.FactorizationCategories.functor A a`: the braided functor `F ↦ Z_F`.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.FactorizationCategories

variable {P : Type w} (A : P → Type u) [∀ x, Category.{v} (A x)] (a : ∀ x, A x)

/-- The points of a finite family `(F_k)` of finite subsets of `P`: an index `k` with a point of
`F_k`. -/
abbrev Pt (F : FinsetFamily P) : Type w := Σ k : F.index, {x // x ∈ F.set k}

/-- The product `Z_F` of the categories `A_x` over the points `x` of the family `F`. -/
abbrev Value (F : FinsetFamily P) : Type (max w u) := ∀ p : Pt F, A p.2.1

/-- The evaluation `Z_F ⥤ A_x` at a point `x` of the family `F`. -/
abbrev eval (F : FinsetFamily P) (p : Pt F) : Value A F ⥤ A p.2.1 :=
  Pi.eval (fun p : Pt F => A p.2.1) p

variable {F G H : FinsetFamily P}

/-! ### The functor of a disjoint inclusion -/

/-- A disjoint inclusion `F ⟶ G` sends at most one point of `F` to a given point of `G`. -/
instance (f : F ⟶ G) (q : Pt G) :
    Subsingleton {k : F.index // f.toFun k = q.1 ∧ q.2.1 ∈ F.set k} where
  allEq k l := Subtype.ext <| by
    by_contra h
    exact Finset.disjoint_left.1 (f.disjoint (k.2.1.trans l.2.1.symm) h) k.2.2 l.2.2

open Classical in
/-- The index of the point of `F` that a disjoint inclusion `F ⟶ G` sends to a given point of `G`,
if the point of `G` is not new. -/
def preimage (f : F ⟶ G) (q : Pt G) :
    Option {k : F.index // f.toFun k = q.1 ∧ q.2.1 ∈ F.set k} :=
  if h : Nonempty {k : F.index // f.toFun k = q.1 ∧ q.2.1 ∈ F.set k} then some h.some else none

/-- If `k` is the index of a point of `F` that goes to `q`, it is the preimage of `q`. -/
theorem preimage_eq_some (f : F ⟶ G) {q : Pt G}
    (k : {k : F.index // f.toFun k = q.1 ∧ q.2.1 ∈ F.set k}) : preimage f q = some k := by
  have h : Nonempty {k : F.index // f.toFun k = q.1 ∧ q.2.1 ∈ F.set k} := ⟨k⟩
  rw [preimage, dif_pos h, Subsingleton.elim h.some k]

/-- A new point of `G` has no preimage. -/
theorem preimage_eq_none (f : F ⟶ G) {q : Pt G}
    (h : ∀ k, f.toFun k = q.1 → q.2.1 ∉ F.set k) : preimage f q = none :=
  dif_neg fun ⟨k⟩ => h k.1 k.2.1 k.2.2

variable {A} in
/-- The component at a point `q` of `G` of the functor of a disjoint inclusion `F ⟶ G`: the
evaluation at the preimage of `q`, or the constant functor at `a_x` if `q` is the new point `x`. -/
def component (f : F ⟶ G) (q : Pt G) :
    Option {k : F.index // f.toFun k = q.1 ∧ q.2.1 ∈ F.set k} → (Value A F ⥤ A q.2.1)
  | some k => eval A F ⟨k.1, q.2.1, k.2.2⟩
  | none => (Functor.const _).obj (a q.2.1)

/-- The functor `Z_F ⥤ Z_G` of a disjoint inclusion `F ⟶ G`: it keeps the objects at the points
of `F` and puts the object `a_x` at every new point `x`. -/
def extend (f : F ⟶ G) : Value A F ⥤ Value A G :=
  Functor.pi' fun q => component a f q (preimage f q)

/-- At the image of a point of `F`, the functor `Z_F ⥤ Z_G` keeps the object. -/
theorem extend_comp_eval (f : F ⟶ G) (k : F.index) (x : P) (hx : x ∈ F.set k)
    (hx' : x ∈ G.set (f.toFun k)) :
    extend A a f ⋙ eval A G ⟨f.toFun k, x, hx'⟩ = eval A F ⟨k, x, hx⟩ := by
  rw [extend, Functor.pi'_eval, preimage_eq_some f ⟨k, rfl, hx⟩]
  rfl

/-- At a new point `x`, the functor `Z_F ⥤ Z_G` has the object `a_x`. -/
theorem extend_comp_eval_of_notMem (f : F ⟶ G) (q : Pt G)
    (h : ∀ k, f.toFun k = q.1 → q.2.1 ∉ F.set k) :
    extend A a f ⋙ eval A G q = (Functor.const _).obj (a q.2.1) := by
  rw [extend, Functor.pi'_eval, preimage_eq_none f h]
  rfl

/-- The functor of an identity is the identity. -/
theorem extend_id : extend A a (𝟙 F) = 𝟭 _ :=
  Functor.pi_ext _ _ fun ⟨k, x, hx⟩ => extend_comp_eval A a (𝟙 F) k x hx hx

/-- The functor of a composite is the composite of the functors. -/
theorem extend_comp (f : F ⟶ G) (g : G ⟶ H) :
    extend A a (f ≫ g) = extend A a f ⋙ extend A a g := by
  refine Functor.pi_ext _ _ fun ⟨m, x, hx⟩ => ?_
  rw [Functor.assoc]
  by_cases h : ∃ l, g.toFun l = m ∧ x ∈ G.set l
  · obtain ⟨l, rfl, hl⟩ := h
    rw [extend_comp_eval A a g l x hl]
    by_cases h' : ∃ k, f.toFun k = l ∧ x ∈ F.set k
    · obtain ⟨k, rfl, hk⟩ := h'
      rw [extend_comp_eval A a f k x hk]
      exact extend_comp_eval A a (f ≫ g) k x hk hx
    · rw [extend_comp_eval_of_notMem A a f _ fun k h₁ h₂ => h' ⟨k, h₁, h₂⟩,
        extend_comp_eval_of_notMem]
      intro k h₁ h₂
      refine h' ⟨k, ?_, h₂⟩
      by_contra h₃
      exact Finset.disjoint_left.1 (g.disjoint h₁ h₃) (f.subset k h₂) hl
  · rw [extend_comp_eval_of_notMem A a g _ fun k h₁ h₂ => h ⟨k, h₁, h₂⟩,
      extend_comp_eval_of_notMem]
    · rfl
    · exact fun k h₁ h₂ => h ⟨f.toFun k, h₁, f.subset k h₂⟩

variable {A} in
/-- The functor `Z_G ⥤ Z_F` that forgets the objects at the new points of a disjoint inclusion
`F ⟶ G`. -/
def restrict (f : F ⟶ G) : Value A G ⥤ Value A F :=
  Functor.pi' fun p => eval A G ⟨f.toFun p.1, p.2.1, f.subset p.1 p.2.2⟩

/-- Putting the objects `a_x` at the new points and forgetting them is the identity. -/
theorem extend_comp_restrict (f : F ⟶ G) : extend A a f ⋙ restrict f = 𝟭 _ :=
  Functor.pi_ext _ _ fun p => extend_comp_eval A a f p.1 p.2.1 p.2.2 _

/-- If no point is new, the functor of a disjoint inclusion is an isomorphism of categories. -/
theorem restrict_comp_extend (f : F ⟶ G) (hf : FinsetFamily.exact P f) :
    restrict f ⋙ extend A a f = 𝟭 _ := by
  refine Functor.pi_ext _ _ ?_
  rintro ⟨l, x, hx⟩
  obtain ⟨k, rfl, hk⟩ := hf l x hx
  exact congrArg (restrict f ⋙ ·) (extend_comp_eval A a f k x hk hx)

/-! ### Juxtaposition of families -/

/-- The functor `Z_F × Z_G ⥤ Z_(F, G)` for the juxtaposition `(F, G)` of two families. -/
def juxtapose (F G : FinsetFamily P) : Value A F × Value A G ⥤ Value A (F.sum G) :=
  Functor.pi' fun
    | ⟨Sum.inl k, x⟩ => CategoryTheory.Prod.fst _ _ ⋙ eval A F ⟨k, x⟩
    | ⟨Sum.inr k, x⟩ => CategoryTheory.Prod.snd _ _ ⋙ eval A G ⟨k, x⟩

/-- The functor `Z_(F, G) ⥤ Z_F × Z_G` for the juxtaposition `(F, G)` of two families. -/
def split (F G : FinsetFamily P) : Value A (F.sum G) ⥤ Value A F × Value A G :=
  Functor.prod' (Functor.pi' fun p => eval A (F.sum G) ⟨Sum.inl p.1, p.2⟩)
    (Functor.pi' fun p => eval A (F.sum G) ⟨Sum.inr p.1, p.2⟩)

/-- The functor `Z_F × Z_G ⥤ Z_(F, G)` has the inverse `split`. -/
theorem split_comp_juxtapose (F G : FinsetFamily P) : split A F G ⋙ juxtapose A F G = 𝟭 _ := by
  refine Functor.pi_ext _ _ ?_
  rintro ⟨k | k, x⟩ <;> rfl

/-- The functors `Z_F × Z_G ⥤ Z_(F, G)` commute with the functors of disjoint inclusions. -/
theorem juxtapose_natural {F F' G G' : FinsetFamily P} (f : F ⟶ F') (g : G ⟶ G') :
    (extend A a f).prod (extend A a g) ⋙ juxtapose A F' G' =
      juxtapose A F G ⋙ extend A a (FinsetFamily.sumHom f g) := by
  refine Functor.pi_ext _ _ ?_
  rintro ⟨l | l, x, hx⟩
  · by_cases h : ∃ k, f.toFun k = l ∧ x ∈ F.set k
    · obtain ⟨k, rfl, hk⟩ := h
      exact (congrArg (CategoryTheory.Prod.fst _ _ ⋙ ·) (extend_comp_eval A a f k x hk hx)).trans
        (congrArg (juxtapose A F G ⋙ ·)
          (extend_comp_eval A a (FinsetFamily.sumHom f g) (Sum.inl k) x hk hx)).symm
    · refine (congrArg (CategoryTheory.Prod.fst _ _ ⋙ ·) (extend_comp_eval_of_notMem A a f
        ⟨l, x, hx⟩ fun k h₁ h₂ => h ⟨k, h₁, h₂⟩)).trans (congrArg (juxtapose A F G ⋙ ·)
          (extend_comp_eval_of_notMem A a (FinsetFamily.sumHom f g) ⟨Sum.inl l, x, hx⟩ ?_)).symm
      rintro (k | k) h₁ h₂
      · exact h ⟨k, Sum.inl_injective h₁, h₂⟩
      · exact Sum.inr_ne_inl h₁
  · by_cases h : ∃ k, g.toFun k = l ∧ x ∈ G.set k
    · obtain ⟨k, rfl, hk⟩ := h
      exact (congrArg (CategoryTheory.Prod.snd _ _ ⋙ ·) (extend_comp_eval A a g k x hk hx)).trans
        (congrArg (juxtapose A F G ⋙ ·)
          (extend_comp_eval A a (FinsetFamily.sumHom f g) (Sum.inr k) x hk hx)).symm
    · refine (congrArg (CategoryTheory.Prod.snd _ _ ⋙ ·) (extend_comp_eval_of_notMem A a g
        ⟨l, x, hx⟩ fun k h₁ h₂ => h ⟨k, h₁, h₂⟩)).trans (congrArg (juxtapose A F G ⋙ ·)
          (extend_comp_eval_of_notMem A a (FinsetFamily.sumHom f g) ⟨Sum.inr l, x, hx⟩ ?_)).symm
      rintro (k | k) h₁ h₂
      · exact Sum.inl_ne_inr h₁
      · exact h ⟨k, Sum.inr_injective h₁, h₂⟩

/-! ### The braided functor -/

/-- The functor `F ↦ Z_F` from finite families of finite subsets of `P` and disjoint inclusions to
categories. -/
@[simps obj]
def functor : FinsetFamily P ⥤ Cat.{max w v, max w u} where
  obj F := Cat.of (Value A F)
  map f := (extend A a f).toCatHom
  map_id _ := congrArg Functor.toCatHom (extend_id A a)
  map_comp f g := congrArg Functor.toCatHom (extend_comp A a f g)

/-- The isomorphism of categories `Z_F × Z_G ≅ Z_(F, G)`. -/
def juxtaposeIso (F G : FinsetFamily P) :
    (functor A a).obj F ⊗ (functor A a).obj G ≅ (functor A a).obj (F ⊗ G) where
  hom := (juxtapose A F G).toCatHom
  inv := (split A F G).toCatHom
  hom_inv_id := rfl
  inv_hom_id := congrArg Functor.toCatHom (split_comp_juxtapose A F G)

/-- The isomorphism of the terminal category with the product over the empty family. -/
def emptyIso : 𝟙_ Cat.{max w v, max w u} ≅ (functor A a).obj (𝟙_ (FinsetFamily P)) where
  hom := ((Functor.const Cat.chosenTerminal.{max w v, max w u}).obj
    (fun p => p.1.elim : Value A (FinsetFamily.empty P))).toCatHom
  inv := Cat.chosenTerminalIsTerminal.from _
  hom_inv_id := Cat.chosenTerminalIsTerminal.hom_ext _ _
  inv_hom_id := congrArg Functor.toCatHom (Functor.pi_ext _ _ fun p => p.1.elim)

/-- The isomorphisms `Z_F × Z_G ≅ Z_(F, G)` are natural, associative and unital. -/
def coreMonoidal : (functor A a).CoreMonoidal where
  εIso := emptyIso A a
  μIso := juxtaposeIso A a
  μIso_hom_natural_left f G := by
    have h := juxtapose_natural A a f (𝟙 G)
    rw [extend_id] at h
    exact congrArg Functor.toCatHom h
  μIso_hom_natural_right G f := by
    have h := juxtapose_natural A a (𝟙 G) f
    rw [extend_id] at h
    exact congrArg Functor.toCatHom h
  associativity F G H := by
    refine congrArg Functor.toCatHom (Functor.pi_ext _ _ ?_)
    have h (k) (x) := extend_comp_eval A a (α_ F G H).hom k x
    rintro ⟨k | k | k, x, hx⟩
    · exact congrArg (((juxtapose A F G).prod (𝟭 _) ⋙ juxtapose A (F ⊗ G) H) ⋙ ·)
        (h (Sum.inl (Sum.inl k)) x hx hx)
    · exact congrArg (((juxtapose A F G).prod (𝟭 _) ⋙ juxtapose A (F ⊗ G) H) ⋙ ·)
        (h (Sum.inl (Sum.inr k)) x hx hx)
    · exact congrArg (((juxtapose A F G).prod (𝟭 _) ⋙ juxtapose A (F ⊗ G) H) ⋙ ·)
        (h (Sum.inr k) x hx hx)
  left_unitality F := by
    refine congrArg Functor.toCatHom (Functor.pi_ext _ _ ?_)
    rintro ⟨k, x, hx⟩
    exact (congrArg (((emptyIso A a).hom.toFunctor.prod (𝟭 _) ⋙ juxtapose A _ F) ⋙ ·)
      (extend_comp_eval A a (λ_ F).hom (Sum.inr k) x hx hx)).symm
  right_unitality F := by
    refine congrArg Functor.toCatHom (Functor.pi_ext _ _ ?_)
    rintro ⟨k, x, hx⟩
    exact (congrArg (((𝟭 _).prod (emptyIso A a).hom.toFunctor ⋙ juxtapose A F _) ⋙ ·)
      (extend_comp_eval A a (ρ_ F).hom (Sum.inl k) x hx hx)).symm

/-- The functor `F ↦ Z_F` is braided, for the juxtaposition of families and the product of
categories. -/
instance : (functor A a).Braided where
  toMonoidal := (coreMonoidal A a).toMonoidal
  braided F G := by
    refine congrArg Functor.toCatHom (Functor.pi_ext _ _ ?_)
    rintro ⟨k | k, x, hx⟩
    · exact congrArg (juxtapose A F G ⋙ ·)
        (extend_comp_eval A a (β_ F G).hom (Sum.inr k) x hx hx)
    · exact congrArg (juxtapose A F G ⋙ ·)
        (extend_comp_eval A a (β_ F G).hom (Sum.inl k) x hx hx)

end ComplementaryLemmas.FactorizationCategories

end
