/-
Lax functors to the 2-category of a preordered monoid.
-/
import Canon.Lemmas.ComplementaryLemmas.LaxWeight
import Canon.Lemmas.InfinityTwo.LaxCells

/-!
# Lax functors to the 2-category of a preordered monoid

A function on the 1-morphisms of `S` with values in a preordered monoid `N` that grows along
2-morphisms and does not fall along composition gives a lax functor from `S` to the 2-category of
`N`. We prove that all lax functors between preordered monoids are of this form.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet HigherCat
open FurtherTheory.InertLifts

namespace ComplementaryLemmas

noncomputable section

variable {N : Type u} [Monoid N] [Preorder N]

namespace LaxWeight

variable {S : SimplicialObject SSet.{u}} (w : LaxWeight N S) [MulLeftMono N] [MulRightMono N]

/-- The lax functor of a function on the 1-morphisms. -/
def laxMap (hS : ∀ n, SSet.Quasicategory (S.obj n))
    (W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop)
    (hW : ∀ ⦃m n : SimplexCategory⦄ (θ : m ⟶ n), W θ → ∀ x : (S.obj (op n)) _⦋0⦌,
      w.chain ((S.map θ.op).app _ x) ≤ MonoidChain.reindex θ.toOrderHom (w.chain x)) :
    SimplicialObject.DeltaMap W S (monoidChainNerve N) :=
  ⟨w.toLax.toHom, rfl, fun e hW' he => (isCocartesianEdge_iff _ _).2
    (w.toLax.isCoCartesianEdge_toHom (fun _ => hS _) e ((isCocartesianEdge_iff _ _).1 he)
      fun x => hW _ hW' x)⟩

/-- Its functors send a string to the chain of values. -/
theorem laxMap_app (hS : ∀ n, SSet.Quasicategory (S.obj n))
    (W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop)
    (hW : ∀ ⦃m n : SimplexCategory⦄ (θ : m ⟶ n), W θ → ∀ x : (S.obj (op n)) _⦋0⦌,
      w.chain ((S.map θ.op).app _ x) ≤ MonoidChain.reindex θ.toOrderHom (w.chain x))
    (n : ℕ) (x : (S _⦋n⦌) _⦋0⦌) :
    ((w.laxMap hS W hW).app (op ⦋n⦌)).app _ x = monoidChainNerve.vertex (w.chain x) := by
  apply nerveEquiv.injective
  refine (nerveEquiv_atVertex (C := MonoidChain N n) _ x 0).trans ?_
  refine (w.toLax.chainCell_toHom (ComposableArrows.mk₀ (AsSmall.up.{0, 0, u}.obj (op ⦋n⦌))) x
    0).trans ?_
  exact congrArg w.chain (congrArg (fun f => f.app (op ⦋0⦌) x) (S.map_id (op ⦋n⦌)))

end LaxWeight

section Converse

variable {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {S : SimplicialObject SSet.{u}}
  (F : SimplicialObject.DeltaMap W S (monoidChainNerve N))

/-- The chain to which a lax functor sends a string. -/
def chainOf {n : SimplexCategory} (x : (S.obj (op n)) _⦋0⦌) : MonoidChain N n.len :=
  nerveEquiv (C := MonoidChain N n.len) ((F.app (op n)).app (op ⦋0⦌) x)

/-- The ends of the 2-cell of a lax functor at a string. -/
theorem cell_obj {m n : SimplexCategory} (θ : m ⟶ n) (x : (S.obj (op n)) _⦋0⦌) :
    nerveEquiv ((nerve (MonoidChain N m.len)).δ 1
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ.op))) =
        MonoidChain.reindex θ.toOrderHom (chainOf F x) ∧
    nerveEquiv ((nerve (MonoidChain N m.len)).δ 0
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ.op))) =
        chainOf F ((S.map θ.op).app _ x) := by
  constructor
  · exact (nerveEquiv_atVertex (C := MonoidChain N m.len) (F.cell θ.op) x 0).symm.trans
      (congrArg (fun f => nerveEquiv (C := MonoidChain N m.len) (f.app (op ⦋0⦌) x))
        (F.cell_zero θ.op))
  · exact (nerveEquiv_atVertex (C := MonoidChain N m.len) (F.cell θ.op) x 1).symm.trans
      (congrArg (fun f => nerveEquiv (C := MonoidChain N m.len) (f.app (op ⦋0⦌) x))
        (F.cell_one θ.op))

/-- The chain of a restricted string is at least the restricted chain. -/
theorem reindex_chainOf_le {m n : SimplexCategory} (θ : m ⟶ n) (x : (S.obj (op n)) _⦋0⦌) :
    MonoidChain.reindex θ.toOrderHom (chainOf F x) ≤ chainOf F ((S.map θ.op).app _ x) := by
  have h := InfinityCat.ProductWithOrder.le_of_edge (P := MonoidChain N m.len)
    (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ.op))
  rwa [(cell_obj F θ x).1, (cell_obj F θ x).2] at h

/-- The chain of a restricted string is the restricted chain, if the 2-cell of the restriction is
invertible. -/
theorem chainOf_le_of_isInvertibleEdge {m n : SimplexCategory} (θ : m ⟶ n)
    (x : (S.obj (op n)) _⦋0⦌) (h : ((monoidChainNerve N).obj (op m)).IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ F.cell θ.op))) :
    chainOf F ((S.map θ.op).app _ x) ≤ MonoidChain.reindex θ.toOrderHom (chainOf F x) := by
  obtain ⟨I⟩ := h
  have h := InfinityCat.ProductWithOrder.le_of_edge (P := MonoidChain N m.len) I.inv.edge
  exact ((congrArg (nerveEquiv (C := MonoidChain N m.len)) I.inv.src_eq).trans
    (cell_obj F θ x).2).symm.trans_le (h.trans_eq ((congrArg (nerveEquiv (C := MonoidChain N m.len))
      I.inv.tgt_eq).trans (cell_obj F θ x).1))

/-- The chain of a restricted string is the restricted chain, for a restriction in the class of the
lax functor. -/
theorem chainOf_le_reindex (hS : ∀ n, SSet.Quasicategory (S.obj n)) {m n : SimplexCategory}
    (θ : m ⟶ n) (hθ : W θ) (x : (S.obj (op n)) _⦋0⦌) :
    chainOf F ((S.map θ.op).app _ x) ≤ MonoidChain.reindex θ.toOrderHom (chainOf F x) :=
  chainOf_le_of_isInvertibleEdge F θ x
    (F.isInvertibleEdge_cell θ.op hS (monoidChainNerve_quasicategory N) hθ x)

/-- The chains to which a lax functor sends strings grow along 2-morphisms. -/
theorem chainOf_mono {n : SimplexCategory} (e : (S.obj (op n)) _⦋1⦌) :
    chainOf F ((S.obj (op n)).δ 1 e) ≤ chainOf F ((S.obj (op n)).δ 0 e) :=
  nerveEquiv_mono (P := MonoidChain N n.len) (F.app (op n)) e

end Converse

/-- The chains of the lax functor of a function on the 1-morphisms. -/
theorem chainOf_laxMap [MulLeftMono N] [MulRightMono N] {S : SimplicialObject SSet.{u}}
    (w : LaxWeight N S) (hS : ∀ n, SSet.Quasicategory (S.obj n))
    (W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop)
    (hW : ∀ ⦃m n : SimplexCategory⦄ (θ : m ⟶ n), W θ → ∀ x : (S.obj (op n)) _⦋0⦌,
      w.chain ((S.map θ.op).app _ x) ≤ MonoidChain.reindex θ.toOrderHom (w.chain x))
    (n : ℕ) (x : (S _⦋n⦌) _⦋0⦌) : chainOf (w.laxMap hS W hW) (n := ⦋n⦌) x = w.chain x :=
  congrArg (nerveEquiv (C := MonoidChain N n)) (w.laxMap_app hS W hW n x)

section Monoids

variable {W : ∀ ⦃m n : SimplexCategory⦄, (m ⟶ n) → Prop} {M : Type u} [Monoid M] [Preorder M]
  {F : SimplicialObject.DeltaMap W (monoidChainNerve M) (monoidChainNerve N)} {h : M → N}
  (hF : ∀ a, (F.app (op ⦋1⦌)).app (op ⦋0⦌) (monoidChainNerve.vertex (MonoidChain.ofList [a] 1)) =
    monoidChainNerve.vertex (MonoidChain.ofList [h a] 1))

include hF

/-- The value of a lax functor between preordered monoids at a 1-morphism. -/
theorem chainOf_one (v : ((monoidChainNerve M) _⦋1⦌) _⦋0⦌) :
    (chainOf F (n := ⦋1⦌) v).1 0 1 = h ((nerveEquiv (C := MonoidChain M 1) v).1 0 1) := by
  obtain ⟨c, rfl⟩ := monoidChainNerve.exists_vertex_eq v
  have e : chainOf F (n := ⦋1⦌) (monoidChainNerve.vertex c) =
      MonoidChain.ofList [h (c.1 0 1)] 1 := by
    conv_lhs => rw [MonoidChain.eq_ofList_one c]
    exact congrArg (nerveEquiv (C := MonoidChain N 1)) (hF _)
  rw [e]
  exact MonoidChain.ofList_one_entry _

/-- A lax functor between preordered monoids is monotone on 1-morphisms. -/
theorem monotone_of_laxMap : Monotone h := by
  intro a b hab
  have hc : MonoidChain.ofList [a] 1 ≤ MonoidChain.ofList [b] 1 := by
    rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
    exact hab
  have key := chainOf_mono F (n := ⦋1⦌) (ComposableArrows.mk₁ (homOfLE hc)) 0 1
  rw [chainOf_one hF, chainOf_one hF] at key
  exact (congrArg h (MonoidChain.ofList_one_entry a)).symm.trans_le
    (key.trans_eq (congrArg h (MonoidChain.ofList_one_entry b)))

/-- The value of a lax functor between preordered monoids at the identity. -/
theorem chainOf_σ (c₀ : MonoidChain M 0) :
    (chainOf F (((monoidChainNerve M).map (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op).app
      (op ⦋0⦌) (monoidChainNerve.vertex c₀))).1 0 1 = h 1 := by
  have e : (nerveEquiv (C := MonoidChain M 1) (((monoidChainNerve M).map
      (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌).op).app (op ⦋0⦌) (monoidChainNerve.vertex c₀))).1 0 1 = 1 :=
    MonoidChain.apply_self c₀ 0
  exact (chainOf_one hF _).trans (congrArg h e)

/-- A lax functor between preordered monoids respects the unit up to a 2-morphism. -/
theorem one_le_of_laxMap : 1 ≤ h 1 := by
  have c₀ : MonoidChain M 0 := MonoidChain.ofList [] 0
  have key := reindex_chainOf_le F (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌)
    (monoidChainNerve.vertex c₀) 0 1
  refine le_trans ?_ (key.trans_eq (chainOf_σ hF c₀))
  exact (MonoidChain.apply_self (chainOf F (n := ⦋0⦌) (monoidChainNerve.vertex c₀)) 0).symm.le

/-- A lax functor between preordered monoids that preserves coCartesian edges over the degeneracy
respects the unit. -/
theorem le_one_of_laxMap (hW : W (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌)) : h 1 ≤ 1 := by
  have c₀ : MonoidChain M 0 := MonoidChain.ofList [] 0
  have key := chainOf_le_reindex F (monoidChainNerve_quasicategory M)
    (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌) hW (monoidChainNerve.vertex c₀) 0 1
  refine ((chainOf_σ hF c₀).symm.trans_le key).trans ?_
  exact (MonoidChain.apply_self (chainOf F (n := ⦋0⦌) (monoidChainNerve.vertex c₀)) 0).le

variable [MulLeftMono N] [MulRightMono N]

/-- A lax functor between preordered monoids that preserves coCartesian edges over the outer faces
respects products up to a 2-morphism. -/
theorem mul_le_of_laxMap (h₂ : W (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌))
    (h₀ : W (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌)) (a b : M) : h a * h b ≤ h (a * b) := by
  let x : ((monoidChainNerve M) _⦋2⦌) _⦋0⦌ := monoidChainNerve.vertex (MonoidChain.ofList [a, b] 2)
  have k₂ := chainOf_le_reindex F (monoidChainNerve_quasicategory M) (SimplexCategory.δ 2) h₂ x 0 1
  have k₀ := chainOf_le_reindex F (monoidChainNerve_quasicategory M) (SimplexCategory.δ 0) h₀ x 0 1
  have k₁ := reindex_chainOf_le F (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌) x 0 1
  rw [chainOf_one hF] at k₀ k₁ k₂
  obtain ⟨e₂, e₀, e₁⟩ := MonoidChain.ofList_two_entries a b
  refine (mul_le_mul' ((congrArg h e₂).symm.trans_le k₂)
    ((congrArg h e₀).symm.trans_le k₀)).trans ?_
  refine Eq.trans_le ?_ (k₁.trans_eq (congrArg h e₁))
  exact (chainOf F (n := ⦋2⦌) x).2.2 0 1 2 (by decide) (by decide)

/-- A strict functor between preordered monoids respects products. -/
theorem le_mul_of_laxMap (h₁ : W (SimplexCategory.δ 1 : ⦋1⦌ ⟶ ⦋2⦌)) (a b : M) :
    h (a * b) ≤ h a * h b := by
  let x : ((monoidChainNerve M) _⦋2⦌) _⦋0⦌ := monoidChainNerve.vertex (MonoidChain.ofList [a, b] 2)
  have k₂ := reindex_chainOf_le F (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌) x 0 1
  have k₀ := reindex_chainOf_le F (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌) x 0 1
  have k₁ := chainOf_le_reindex F (monoidChainNerve_quasicategory M) (SimplexCategory.δ 1) h₁ x 0 1
  rw [chainOf_one hF] at k₀ k₁ k₂
  obtain ⟨e₂, e₀, e₁⟩ := MonoidChain.ofList_two_entries a b
  refine ((congrArg h e₁).symm.trans_le k₁).trans (Eq.trans_le ?_
    (mul_le_mul' (k₂.trans_eq (congrArg h e₂)) (k₀.trans_eq (congrArg h e₀))))
  exact ((chainOf F (n := ⦋2⦌) x).2.2 0 1 2 (by decide) (by decide)).symm

end Monoids

end

end ComplementaryLemmas
