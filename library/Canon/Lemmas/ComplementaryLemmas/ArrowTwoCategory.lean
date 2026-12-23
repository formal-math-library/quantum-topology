/-
The walking arrow as an (∞,2)-category.
-/
import Canon.CategoryTheory.InfinityTwo.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# The walking arrow as an (∞,2)-category

The (∞,2)-category `[1]` is recorded by the simplicial object `SSet.toInfinityTwo Δ[1]`, whose value
at `[n]` is the simplicial set of the strings of `n` morphisms of `[1]` and their isomorphisms. The
only isomorphisms are identities. So a string is given by its `n + 1` objects, and the values are
quasicategories.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace ComplementaryLemmas

noncomputable section

/-- A simplicial set all of whose simplices are degenerate on each of their vertices is a
quasicategory. -/
theorem quasicategory_of_constant (X : SSet.{u})
    (h : ∀ (k : SimplexCategory) (x : X.obj (op k)) (i : Fin (k.len + 1)),
      X.map (SimplexCategory.const k ⦋0⦌ 0).op (X.map (SimplexCategory.const ⦋0⦌ k i).op x) = x) :
    SSet.Quasicategory X := by
  refine quasicategory_of_filler X fun n i σ₀ _ _ => ?_
  let x₀ : X _⦋0⦌ := σ₀.app _ (horn.const n i i (op ⦋0⦌))
  refine ⟨X.map (SimplexCategory.const ⦋n + 2⦌ ⦋0⦌ 0).op x₀, fun j hj => ?_⟩
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hj.symm
  have h₁ : (Λ[n + 2, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ z).op
      (horn.face i j hj) = horn.const n i i (op ⦋0⦌) := by
    refine Subtype.ext (stdSimplex.obj₀Equiv.injective ?_)
    exact hz
  have h₂ : X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ z).op (σ₀.app _ (horn.face i j hj)) = x₀ :=
    (NatTrans.naturality_apply σ₀ _ _).symm.trans (congrArg (σ₀.app _) h₁)
  refine Eq.trans ?_ (h ⦋n + 1⦌ (σ₀.app _ (horn.face i j hj)) z)
  rw [h₂]
  exact (Functor.map_comp_apply X _ _ x₀).symm

/-- The values of a map to `Δ[1]` at the ends of an edge are in order. -/
theorem le_of_edge_arrow (e : Δ[1] _⦋1⦌) :
    stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 1 e) ≤
      stdSimplex.obj₀Equiv ((Δ[1] : SSet.{u}).δ 0 e) :=
  (stdSimplex.objEquiv e).toOrderHom.monotone (Fin.zero_le 1)

/-- A map from the product with the nerve of a codiscrete category to `Δ[1]` depends on the first
component only. -/
theorem app_codiscrete_eq {K : SSet.{u}} {B : Type u} (q : K ⊗ nerve (Codiscrete B) ⟶ Δ[1])
    (x : K _⦋0⦌) (b b' : (nerve (Codiscrete B)) _⦋0⦌) :
    q.app (op ⦋0⦌) (x, b) = q.app (op ⦋0⦌) (x, b') := by
  have key : ∀ b b' : (nerve (Codiscrete B)) _⦋0⦌,
      stdSimplex.obj₀Equiv (q.app (op ⦋0⦌) (x, b)) ≤
        stdSimplex.obj₀Equiv (q.app (op ⦋0⦌) (x, b')) := by
    intro b b'
    let e : (K ⊗ nerve (Codiscrete B)) _⦋1⦌ :=
      (K.σ 0 x, ComposableArrows.mk₁ (X₀ := b.obj 0) (X₁ := b'.obj 0) ())
    have h₁ : (K ⊗ nerve (Codiscrete B)).δ 1 e = (x, b) :=
      Prod.ext (SSet.δ_comp_σ_succ_apply (0 : Fin 1) x) (ComposableArrows.ext₀ rfl)
    have h₀ : (K ⊗ nerve (Codiscrete B)).δ 0 e = (x, b') :=
      Prod.ext (SSet.δ_comp_σ_self_apply (0 : Fin 1) x) (ComposableArrows.ext₀ rfl)
    have e₁ := NatTrans.naturality_apply q (SimplexCategory.δ 1).op e
    have e₀ := NatTrans.naturality_apply q (SimplexCategory.δ 0).op e
    exact (congrArg stdSimplex.obj₀Equiv ((congrArg (q.app _) h₁).symm.trans e₁)).trans_le
      ((le_of_edge_arrow (q.app (op ⦋1⦌) e)).trans_eq
        (congrArg stdSimplex.obj₀Equiv (e₀.symm.trans (congrArg (q.app _) h₀))))
  exact stdSimplex.obj₀Equiv.injective ((key b b').antisymm (key b' b))

/-- Maps to `Δ[1]` that agree on vertices are equal. -/
theorem hom_ext_arrow {K : SSet.{u}} {f g : K ⟶ Δ[1]}
    (h : ∀ x : K _⦋0⦌, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  ext ⟨m⟩ x
  apply stdSimplex.objEquiv.injective
  ext i : 3
  have key : ∀ φ : K ⟶ Δ[1], (stdSimplex.objEquiv (φ.app (op m) x)).toOrderHom i =
      stdSimplex.obj₀Equiv (φ.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ m i).op x)) := fun φ =>
    congrArg stdSimplex.obj₀Equiv
      (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ m i).op x).symm
  exact (key f).trans ((congrArg stdSimplex.obj₀Equiv (h _)).trans (key g).symm)

/-- Restriction in the values of the simplicial object of an ∞-category. -/
theorem toInfinityTwo_obj_map (C : SSet.{u}) (n : SimplexCategory) {k l : SimplexCategory}
    (f : l ⟶ k) (q : stdSimplex.obj n ⊗ codiscreteSimplex.obj k ⟶ C) :
    (((toInfinityTwo C).obj (op n)).map f.op q :
      stdSimplex.obj n ⊗ codiscreteSimplex.obj l ⟶ C) =
        stdSimplex.obj n ◁ codiscreteSimplex.map f ≫ q := by
  refine (congrArg (fun g => (g ⊗ₘ codiscreteSimplex.map f) ≫ q) (stdSimplex.map_id n)).trans ?_
  exact congrArg (· ≫ q) (id_tensorHom _ _)

/-- The values of the simplicial object of the walking arrow are quasicategories. -/
theorem quasicategory_toInfinityTwo_arrow (n : SimplexCategoryᵒᵖ) :
    SSet.Quasicategory ((toInfinityTwo (Δ[1] : SSet.{u})).obj n) := by
  refine quasicategory_of_constant _ fun k q i => hom_ext_arrow fun x => ?_
  have h₁ := toInfinityTwo_obj_map (Δ[1] : SSet.{u}) n.unop (SimplexCategory.const ⦋0⦌ k i) q
  have h₂ := toInfinityTwo_obj_map (Δ[1] : SSet.{u}) n.unop (SimplexCategory.const k ⦋0⦌ 0)
    (((toInfinityTwo (Δ[1] : SSet.{u})).obj (op n.unop)).map (SimplexCategory.const ⦋0⦌ k i).op q)
  rw [h₁] at h₂
  refine (congrArg (fun f => f.app (op ⦋0⦌) x) h₂).trans ?_
  exact app_codiscrete_eq (show stdSimplex.obj n.unop ⊗ codiscreteSimplex.obj k ⟶ Δ[1] from q)
    x.1 _ x.2

/-- The object number `i` of a string of morphisms of the walking arrow. -/
def arrowObj {n : SimplexCategory} (p : ((toInfinityTwo (Δ[1] : SSet.{u})).obj (op n)) _⦋0⦌)
    (i : Fin (n.len + 1)) : Fin 2 :=
  stdSimplex.obj₀Equiv ((show stdSimplex.obj n ⊗ codiscreteSimplex.obj ⦋0⦌ ⟶ Δ[1] from p).app
    (op ⦋0⦌) (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n i),
      ComposableArrows.mk₀ (Codiscrete.mk (ULift.up 0))))

/-- The objects of a string are in order. -/
theorem arrowObj_mono {n : SimplexCategory}
    (p : ((toInfinityTwo (Δ[1] : SSet.{u})).obj (op n)) _⦋0⦌) : Monotone (arrowObj p) := by
  intro i j h
  let q : stdSimplex.obj n ⊗ codiscreteSimplex.obj ⦋0⦌ ⟶ Δ[1] := p
  let b : (nerve (Codiscrete (ULift.{u} (Fin 1)))) _⦋0⦌ :=
    ComposableArrows.mk₀ (Codiscrete.mk (ULift.up 0))
  let e : (stdSimplex.obj n ⊗ codiscreteSimplex.obj ⦋0⦌ : SSet.{u}) _⦋1⦌ :=
    (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j h),
      (nerve (Codiscrete (ULift.{u} (Fin 1)))).σ 0 b)
  have h₁ : (stdSimplex.obj n ⊗ codiscreteSimplex.obj ⦋0⦌ : SSet.{u}).δ 1 e =
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n i), b) := by
    refine Prod.ext (stdSimplex.objEquiv.injective ?_) (ComposableArrows.ext₀ rfl)
    ext k
    fin_cases k
    rfl
  have h₀ : (stdSimplex.obj n ⊗ codiscreteSimplex.obj ⦋0⦌ : SSet.{u}).δ 0 e =
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n j), b) := by
    refine Prod.ext (stdSimplex.objEquiv.injective ?_) (ComposableArrows.ext₀ rfl)
    ext k
    fin_cases k
    rfl
  have e₁ := NatTrans.naturality_apply q (SimplexCategory.δ 1).op e
  have e₀ := NatTrans.naturality_apply q (SimplexCategory.δ 0).op e
  exact (congrArg stdSimplex.obj₀Equiv ((congrArg (q.app _) h₁).symm.trans e₁)).trans_le
    ((le_of_edge_arrow (q.app (op ⦋1⦌) e)).trans_eq
      (congrArg stdSimplex.obj₀Equiv (e₀.symm.trans (congrArg (q.app _) h₀))))

/-- The strings at the ends of an isomorphism have the same objects. -/
theorem arrowObj_edge {n : SimplexCategory}
    (e : ((toInfinityTwo (Δ[1] : SSet.{u})).obj (op n)) _⦋1⦌) (i : Fin (n.len + 1)) :
    arrowObj (((toInfinityTwo (Δ[1] : SSet.{u})).obj (op n)).δ 1 e) i =
      arrowObj (((toInfinityTwo (Δ[1] : SSet.{u})).obj (op n)).δ 0 e) i := by
  have h₁ := toInfinityTwo_obj_map (Δ[1] : SSet.{u}) n (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌) e
  have h₀ := toInfinityTwo_obj_map (Δ[1] : SSet.{u}) n (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) e
  let g : (stdSimplex.obj n ⊗ codiscreteSimplex.obj ⦋0⦌ ⟶ (Δ[1] : SSet.{u})) → Fin 2 :=
    fun p => arrowObj p i
  refine (congrArg g h₁).trans (Eq.trans ?_ (congrArg g h₀).symm)
  exact congrArg stdSimplex.obj₀Equiv (app_codiscrete_eq
    (show stdSimplex.obj n ⊗ codiscreteSimplex.obj ⦋1⦌ ⟶ Δ[1] from e) _ _ _)

/-- A string of morphisms of the walking arrow is given by its objects. -/
theorem arrowObj_injective {n : SimplexCategory}
    {p q : ((toInfinityTwo (Δ[1] : SSet.{u})).obj (op n)) _⦋0⦌}
    (h : ∀ i, arrowObj p i = arrowObj q i) : p = q := by
  refine hom_ext_arrow (K := stdSimplex.obj n ⊗ codiscreteSimplex.obj ⦋0⦌) fun x => ?_
  have hx : x = (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n
      ((stdSimplex.objEquiv x.1).toOrderHom 0)),
        ComposableArrows.mk₀ (Codiscrete.mk (ULift.up 0))) := by
    refine Prod.ext (stdSimplex.objEquiv.injective ?_) (ComposableArrows.ext₀ ?_)
    · ext k
      obtain rfl : k = 0 := Fin.fin_one_eq_zero k
      rfl
    · exact congrArg Codiscrete.mk (ULift.ext _ _ (Fin.fin_one_eq_zero _))
  rw [hx]
  exact stdSimplex.obj₀Equiv.injective (h _)

end

end ComplementaryLemmas
