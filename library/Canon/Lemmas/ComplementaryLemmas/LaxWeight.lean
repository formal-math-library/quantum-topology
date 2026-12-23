/-
Functions on the 1-morphisms of an (∞,2)-category with values in a preordered monoid.
-/
import Canon.CategoryTheory.InfinityTwo.Functor
import Canon.Lemmas.ComplementaryLemmas.RelativeNervePreorder
import Canon.Lemmas.InfinityTwo.MonoidChainNerve

/-!
# Functions on 1-morphisms with values in a preordered monoid

A preordered monoid `N` is a 2-category with one object: its 1-morphisms are the elements of `N`,
and there is one 2-morphism from `a` to `b` if `a ≤ b`. A non-unital right-lax functor from `S` to
it is a function `w` on the 1-morphisms of `S` that grows along 2-morphisms, with `1 ≤ w(id)` and
`w(f) * w(g) ≤ w(h)` for a composite `h` of `f` and `g`. We study these functions and the functors
of relative nerves that they give.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet HigherCat

namespace ComplementaryLemmas

noncomputable section

/-- The first of two steps is an inert map. -/
theorem isInert_δ_two : SimplexCategory.IsInert (SimplexCategory.δ 2 : ⦋1⦌ ⟶ ⦋2⦌) :=
  ⟨0, by decide, by ext i; fin_cases i <;> rfl⟩

/-- The second of two steps is an inert map. -/
theorem isInert_δ_zero : SimplexCategory.IsInert (SimplexCategory.δ 0 : ⦋1⦌ ⟶ ⦋2⦌) :=
  ⟨1, by decide, by ext i; fin_cases i <;> rfl⟩

/-- Inert maps are idle. -/
theorem isIdle_of_isInert {m n : SimplexCategory} {f : m ⟶ n} (h : SimplexCategory.IsInert f) :
    SimplexCategory.IsIdle f := by
  obtain ⟨j, hj, rfl⟩ := h
  exact fun i => (show (i : ℕ) + 1 + j ≤ i + j + 1 by omega)

/-- The degeneracy of an object is an idle map. -/
theorem isIdle_σ_zero : SimplexCategory.IsIdle (SimplexCategory.σ 0 : ⦋1⦌ ⟶ ⦋0⦌) :=
  fun _ => (Nat.le_of_lt_succ (Fin.is_lt _)).trans (Nat.zero_le _)

variable (N : Type u) [Monoid N] [Preorder N]

/-- The preorders of chains of elements of a preordered monoid. -/
def chainPreord : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ Preord.{u} :=
  AsSmall.down ⋙
    { obj n := Preord.of (MonoidChain N n.unop.len)
      map θ := Preord.ofHom (MonoidChain.reindex θ.unop.toOrderHom) }

variable {N}

/-- Chains are compared through their steps. -/
theorem monoidChain_le_of_steps [MulLeftMono N] [MulRightMono N] {n : ℕ} {c c' : MonoidChain N n}
    (h : ∀ k : Fin n, c.1 k.castSucc k.succ ≤ c'.1 k.castSucc k.succ) : c ≤ c' := by
  have key : ∀ j i, i ≤ j → c.1 i j ≤ c'.1 i j := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro i hi
      exact ((c.2.1 i 0 (Fin.zero_le i)).trans (c'.2.1 i 0 (Fin.zero_le i)).symm).le
    | succ j hj =>
      intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · exact ((c.2.1 _ _ le_rfl).trans (c'.2.1 _ _ le_rfl).symm).le
      · have hi' : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hi
        rw [← c.2.2 i _ _ hi' (Fin.castSucc_lt_succ).le,
          ← c'.2.2 i _ _ hi' (Fin.castSucc_lt_succ).le]
        exact mul_le_mul' (hj i hi') (h j)
  intro i j
  rcases le_total i j with hij | hij
  · exact key j i hij
  · exact ((c.2.1 i j hij).trans (c'.2.1 i j hij).symm).le

omit [Preorder N] in
/-- Chains with the same steps are equal. -/
theorem monoidChain_eq_of_steps {n : ℕ} {c c' : MonoidChain N n}
    (h : ∀ k : Fin n, c.1 k.castSucc k.succ = c'.1 k.castSucc k.succ) : c = c' := by
  suffices key : ∀ i j, i ≤ j → c.1 i j = c'.1 i j from Subtype.ext (funext fun i => funext fun j =>
    (le_total i j).elim (key i j) fun hij => (c.2.1 i j hij).trans (c'.2.1 i j hij).symm)
  intro i j hij
  induction j using Fin.induction with
  | zero => exact (c.2.1 i 0 (Fin.zero_le i)).trans (c'.2.1 i 0 (Fin.zero_le i)).symm
  | succ j hj =>
    rcases hij.eq_or_lt with rfl | hi
    · exact (c.2.1 _ _ le_rfl).trans (c'.2.1 _ _ le_rfl).symm
    · have hi' : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hi
      rw [← c.2.2 i _ _ hi' (Fin.castSucc_lt_succ).le,
        ← c'.2.2 i _ _ hi' (Fin.castSucc_lt_succ).le, hj hi', h j]

/-- The vertices of the simplex that a map from a product with a standard simplex to a nerve gives
at a vertex. -/
theorem nerveEquiv_atVertex {C : Type u} [SmallCategory C] {X : SSet.{u}} {k : ℕ}
    (φ : X ⊗ Δ[k] ⟶ nerve C) (x : X _⦋0⦌) (i : Fin (k + 1)) :
    nerveEquiv ((atVertex X i ≫ φ).app (op ⦋0⦌) x) =
      (show ComposableArrows C k from
        SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[k]) ≫ φ)).obj i := by
  let a : (X ⊗ Δ[k]).obj (op ⦋k⦌) :=
    (lift (SSet.const x) (𝟙 Δ[k])).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k⦌))
  have h : (atVertex X i).app (op ⦋0⦌) x =
      (X ⊗ Δ[k]).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op a := by
    have h₁ : X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op a.1 = x := by
      refine (Functor.map_comp_apply X _ _ x).symm.trans ?_
      refine (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => X.map f.op x)
        (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans ?_
      exact X.map_id_apply (op ⦋0⦌) x
    exact Prod.ext h₁.symm (SSet.stdSimplex.obj₀Equiv.injective rfl)
  exact congrArg nerveEquiv ((congrArg (φ.app (op ⦋0⦌)) h).trans
    (NatTrans.naturality_apply φ (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op a))

/-- A map to the nerve of a preorder is monotone. -/
theorem nerveEquiv_mono {P : Type u} [Preorder P] {X : SSet.{u}} (g : X ⟶ nerve P) (e : X _⦋1⦌) :
    nerveEquiv (g.app (op ⦋0⦌) (X.δ 1 e)) ≤ nerveEquiv (g.app (op ⦋0⦌) (X.δ 0 e)) := by
  have h₁ : g.app (op ⦋0⦌) (X.δ 1 e) = (nerve P).δ 1 (g.app (op ⦋1⦌) e) :=
    NatTrans.naturality_apply g (SimplexCategory.δ 1).op e
  have h₀ : g.app (op ⦋0⦌) (X.δ 0 e) = (nerve P).δ 0 (g.app (op ⦋1⦌) e) :=
    NatTrans.naturality_apply g (SimplexCategory.δ 0).op e
  rw [h₁, h₀]
  exact InfinityCat.ProductWithOrder.le_of_edge _

/-- The chain with given steps. -/
def stepChain {n : ℕ} (s : Fin n → N) : MonoidChain N n := MonoidChain.ofList (List.ofFn s) n

omit [Preorder N] in
/-- The steps of the chain with given steps. -/
theorem stepChain_apply {n : ℕ} (s : Fin n → N) (k : Fin n) :
    (stepChain s).1 k.castSucc k.succ = s k := by
  have h : (k : ℕ) + 1 - k = 1 := by omega
  have h' : (k : ℕ) < (List.ofFn s).length := by simp
  rw [stepChain, MonoidChain.ofList_apply, Fin.val_succ, Fin.val_castSucc, h,
    List.drop_eq_getElem_cons h']
  simp

variable (N) in
/-- A function on the 1-morphisms of `S` that grows along 2-morphisms and does not fall along
composition. -/
structure LaxWeight (S : SimplicialObject SSet.{u}) where
  /-- The function. -/
  val : (S _⦋1⦌) _⦋0⦌ → N
  mono (e : (S _⦋1⦌) _⦋1⦌) : val ((S _⦋1⦌).δ 1 e) ≤ val ((S _⦋1⦌).δ 0 e)
  one_le (x : (S _⦋0⦌) _⦋0⦌) : 1 ≤ val ((S.σ 0).app _ x)
  mul_le (y : (S _⦋2⦌) _⦋0⦌) :
    val ((S.δ 2).app _ y) * val ((S.δ 0).app _ y) ≤ val ((S.δ 1).app _ y)

namespace LaxWeight

variable {S : SimplicialObject SSet.{u}} (w : LaxWeight N S)

/-- The 1-morphism from `a` to `b` in a string of 1-morphisms. -/
abbrev edge {n : SimplexCategory} (x : (S.obj (op n)) _⦋0⦌) (a b : Fin (n.len + 1)) (h : a ≤ b) :
    (S _⦋1⦌) _⦋0⦌ :=
  (S.map (SimplexCategory.mkOfLe a b h : ⦋1⦌ ⟶ n).op).app _ x

/-- The chain of the values at the 1-morphisms of a string. -/
def chain {n : SimplexCategory} (x : (S.obj (op n)) _⦋0⦌) : MonoidChain N n.len :=
  stepChain fun k => w.val (edge x k.castSucc k.succ Fin.castSucc_lt_succ.le)

/-- Two restrictions of a string compose. -/
theorem map_map_apply {n m k : SimplexCategory} {f : m ⟶ n} {g : k ⟶ m} {h : k ⟶ n}
    (e : g ≫ f = h) (x : (S.obj (op n)) _⦋0⦌) :
    (S.map g.op).app _ ((S.map f.op).app _ x) = (S.map h.op).app (op ⦋0⦌) x := by
  subst e
  rw [op_comp, S.map_comp]
  rfl

/-- The value at the identity of an object of a string is at least `1`. -/
theorem one_le_edge {n : SimplexCategory} (x : (S.obj (op n)) _⦋0⦌) (a : Fin (n.len + 1)) :
    1 ≤ w.val (edge x a a le_rfl) := by
  refine (w.one_le ((S.map (SimplexCategory.const ⦋0⦌ n a).op).app _ x)).trans_eq ?_
  refine congrArg w.val (map_map_apply ?_ x)
  ext i
  fin_cases i <;> rfl

/-- The step number `k` of the restriction of a string. -/
theorem chain_map_step {n m : SimplexCategory} (θ : m ⟶ n) (x : (S.obj (op n)) _⦋0⦌)
    (k : Fin m.len) :
    (w.chain ((S.map θ.op).app _ x)).1 k.castSucc k.succ =
      w.val (edge x (θ.toOrderHom k.castSucc) (θ.toOrderHom k.succ)
        (θ.toOrderHom.monotone Fin.castSucc_lt_succ.le)) := by
  rw [chain, stepChain_apply]
  refine congrArg w.val (map_map_apply ?_ x)
  ext i
  fin_cases i <;> rfl

/-- The steps of the chain of a string, in terms of two successive objects. -/
theorem le_chain_of_succ {n : SimplexCategory} (x : (S.obj (op n)) _⦋0⦌) (a b : Fin (n.len + 1))
    (h : a ≤ b) (h' : (b : ℕ) = a + 1) : w.val (edge x a b h) ≤ (w.chain x).1 a b := by
  obtain ⟨k, rfl, rfl⟩ : ∃ k : Fin n.len, a = k.castSucc ∧ b = k.succ :=
    ⟨⟨a, by omega⟩, rfl, Fin.ext h'⟩
  exact (stepChain_apply
    (fun k => w.val (edge x k.castSucc k.succ Fin.castSucc_lt_succ.le)) k).symm.le

/-- The value at the identity of an object of a string is at most `1` if identities have such
values. -/
theorem edge_le_chain_of_eq (hw : ∀ x, w.val ((S.σ 0).app _ x) ≤ 1) {n : SimplexCategory}
    (x : (S.obj (op n)) _⦋0⦌) (a b : Fin (n.len + 1)) (h : a ≤ b) (h' : a = b) :
    w.val (edge x a b h) ≤ (w.chain x).1 a b := by
  subst h'
  refine le_trans ?_ ((hw ((S.map (SimplexCategory.const ⦋0⦌ n a).op).app _ x)).trans_eq
    ((w.chain x).2.1 a a le_rfl).symm)
  refine (congrArg w.val (map_map_apply ?_ x)).symm.le
  ext i
  fin_cases i <;> rfl

variable [MulLeftMono N] [MulRightMono N]

/-- The products in the chain of a string are at most the values at the composites. -/
theorem chain_le {n : SimplexCategory} (x : (S.obj (op n)) _⦋0⦌) (a b : Fin (n.len + 1))
    (h : a ≤ b) : (w.chain x).1 a b ≤ w.val (edge x a b h) := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 h
    exact ((w.chain x).2.1 _ _ le_rfl).trans_le (w.one_le_edge x _)
  | succ b hb =>
    rcases h.eq_or_lt with rfl | hi
    · exact ((w.chain x).2.1 _ _ le_rfl).trans_le (w.one_le_edge x _)
    · have h' : a ≤ b.castSucc := Fin.le_castSucc_iff.2 hi
      rw [← (w.chain x).2.2 a _ _ h' (Fin.castSucc_lt_succ).le]
      refine (mul_le_mul' (hb h') (stepChain_apply _ b).le).trans ?_
      refine le_trans (le_of_eq ?_) ((w.mul_le ((S.map (SimplexCategory.mkOfLeComp a b.castSucc
        b.succ h' (Fin.castSucc_lt_succ).le : ⦋2⦌ ⟶ n).op).app _ x)).trans_eq ?_)
      · refine (congrArg₂ (fun y z => w.val y * w.val z) (map_map_apply ?_ x)
          (map_map_apply ?_ x)).symm <;> ext i <;> fin_cases i <;> rfl
      · refine congrArg w.val (map_map_apply ?_ x)
        ext i
        fin_cases i <;> rfl

/-- The chains grow along 2-morphisms. -/
theorem chain_mono {n : SimplexCategory} (e : (S.obj (op n)) _⦋1⦌) :
    w.chain ((S.obj (op n)).δ 1 e) ≤ w.chain ((S.obj (op n)).δ 0 e) :=
  monoidChain_le_of_steps fun k => by
    rw [chain, stepChain_apply, chain, stepChain_apply]
    refine (congrArg w.val ?_).trans_le ((w.mono ((S.map (SimplexCategory.mkOfLe k.castSucc k.succ
      Fin.castSucc_lt_succ.le : ⦋1⦌ ⟶ n).op).app _ e)).trans_eq (congrArg w.val ?_))
    · exact NatTrans.naturality_apply (S.map _) (SimplexCategory.δ 1).op e
    · exact (NatTrans.naturality_apply (S.map _) (SimplexCategory.δ 0).op e).symm

/-- The chain of a restricted string is at least the restricted chain. -/
theorem reindex_chain_le {n m : SimplexCategory} (θ : m ⟶ n) (x : (S.obj (op n)) _⦋0⦌) :
    MonoidChain.reindex θ.toOrderHom (w.chain x) ≤ w.chain ((S.map θ.op).app _ x) :=
  monoidChain_le_of_steps fun k => (w.chain_le x _ _ _).trans_eq (w.chain_map_step θ x k).symm

/-- The monotone functions on the strings that a function on the 1-morphisms gives. -/
def toLax : LaxToPreord (AsSmall.down.{0, 0, u} ⋙ S) (chainPreord N) where
  val _ x := w.chain x
  mono _ e := w.chain_mono e
  lax _ x := w.reindex_chain_le _ x

/-- The values at inert restrictions of a string are the restrictions of its chain. -/
theorem chain_le_of_isInert {n m : SimplexCategory} (θ : m ⟶ n) (h : SimplexCategory.IsInert θ)
    (x : (S.obj (op n)) _⦋0⦌) :
    w.chain ((S.map θ.op).app _ x) ≤ MonoidChain.reindex θ.toOrderHom (w.chain x) := by
  obtain ⟨j, hj, rfl⟩ := h
  refine monoidChain_le_of_steps fun k => (w.chain_map_step _ x k).trans_le ?_
  exact w.le_chain_of_succ x _ _ _ (show (k : ℕ) + 1 + j = k + j + 1 by omega)

/-- The values at idle restrictions of a string are the restrictions of its chain if identities have
the value `1`. -/
theorem chain_le_of_isIdle (hw : ∀ x, w.val ((S.σ 0).app _ x) ≤ 1) {n m : SimplexCategory}
    (θ : m ⟶ n) (h : SimplexCategory.IsIdle θ) (x : (S.obj (op n)) _⦋0⦌) :
    w.chain ((S.map θ.op).app _ x) ≤ MonoidChain.reindex θ.toOrderHom (w.chain x) := by
  refine monoidChain_le_of_steps fun k => (w.chain_map_step _ x k).trans_le ?_
  have h' : θ.toOrderHom k.castSucc ≤ θ.toOrderHom k.succ :=
    θ.toOrderHom.monotone Fin.castSucc_lt_succ.le
  rcases h'.eq_or_lt with he | hl
  · exact w.edge_le_chain_of_eq hw x _ _ _ he
  · exact w.le_chain_of_succ x _ _ _ (le_antisymm (h k) (Nat.succ_le_of_lt hl))

/-- The values at composites are the products in the chain of a string if the function is
multiplicative. -/
theorem edge_le_chain (hw : ∀ x, w.val ((S.σ 0).app _ x) ≤ 1)
    (hw' : ∀ y, w.val ((S.δ 1).app _ y) ≤ w.val ((S.δ 2).app _ y) * w.val ((S.δ 0).app _ y))
    {n : SimplexCategory} (x : (S.obj (op n)) _⦋0⦌) (a b : Fin (n.len + 1)) (h : a ≤ b) :
    w.val (edge x a b h) ≤ (w.chain x).1 a b := by
  induction b using Fin.induction with
  | zero => exact w.edge_le_chain_of_eq hw x _ _ _ (Fin.le_zero_iff.1 h)
  | succ b hb =>
    rcases h.eq_or_lt with he | hi
    · exact w.edge_le_chain_of_eq hw x _ _ _ he
    · have h' : a ≤ b.castSucc := Fin.le_castSucc_iff.2 hi
      rw [← (w.chain x).2.2 a _ _ h' (Fin.castSucc_lt_succ).le]
      refine le_trans ?_ (mul_le_mul' (hb h') (stepChain_apply
        (fun k => w.val (edge x k.castSucc k.succ Fin.castSucc_lt_succ.le)) b).symm.le)
      refine le_trans (le_of_eq ?_) ((hw' ((S.map (SimplexCategory.mkOfLeComp a b.castSucc b.succ
        h' (Fin.castSucc_lt_succ).le : ⦋2⦌ ⟶ n).op).app _ x)).trans_eq ?_)
      · refine (congrArg w.val (map_map_apply ?_ x)).symm
        ext i
        fin_cases i <;> rfl
      · refine congrArg₂ (fun y z => w.val y * w.val z) (map_map_apply ?_ x)
          (map_map_apply ?_ x) <;> ext i <;> fin_cases i <;> rfl

/-- The values at restrictions of a string are the restrictions of its chain if the function is
multiplicative. -/
theorem chain_le_of_strict (hw : ∀ x, w.val ((S.σ 0).app _ x) ≤ 1)
    (hw' : ∀ y, w.val ((S.δ 1).app _ y) ≤ w.val ((S.δ 2).app _ y) * w.val ((S.δ 0).app _ y))
    {n m : SimplexCategory} (θ : m ⟶ n) (x : (S.obj (op n)) _⦋0⦌) :
    w.chain ((S.map θ.op).app _ x) ≤ MonoidChain.reindex θ.toOrderHom (w.chain x) :=
  monoidChain_le_of_steps fun k =>
    (w.chain_map_step _ x k).trans_le (w.edge_le_chain hw hw' x _ _ _)

/-- A map of simplicial objects respects the restriction of strings. -/
theorem app_map {S' : SimplicialObject SSet.{u}} (α : S' ⟶ S) {n m : SimplexCategory} (θ : m ⟶ n)
    {k : SimplexCategoryᵒᵖ} (x : (S'.obj (op n)).obj k) :
    (α.app (op m)).app k ((S'.map θ.op).app k x) =
      (S.map θ.op).app k ((α.app (op n)).app k x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality θ.op) k) x

/-- The composite of a function on the 1-morphisms with a map of simplicial objects. -/
@[simps]
def comap {S' : SimplicialObject SSet.{u}} (α : S' ⟶ S) : LaxWeight N S' where
  val x := w.val ((α.app (op ⦋1⦌)).app _ x)
  mono e := by
    refine (congrArg w.val ?_).trans_le ((w.mono ((α.app (op ⦋1⦌)).app _ e)).trans_eq
      (congrArg w.val ?_))
    · exact NatTrans.naturality_apply (α.app _) (SimplexCategory.δ 1).op e
    · exact (NatTrans.naturality_apply (α.app _) (SimplexCategory.δ 0).op e).symm
  one_le x := (w.one_le ((α.app (op ⦋0⦌)).app _ x)).trans_eq
    (congrArg w.val (app_map α (SimplexCategory.σ 0) x).symm)
  mul_le y := (congrArg₂ (fun a b => w.val a * w.val b) (app_map α (SimplexCategory.δ 2) y)
    (app_map α (SimplexCategory.δ 0) y)).trans_le ((w.mul_le ((α.app (op ⦋2⦌)).app _ y)).trans_eq
      (congrArg w.val (app_map α (SimplexCategory.δ 1) y).symm))

omit [MulLeftMono N] [MulRightMono N] in
/-- The chains of values of the composite. -/
theorem chain_comap {S' : SimplicialObject SSet.{u}} (α : S' ⟶ S) {n : SimplexCategory}
    (x : (S'.obj (op n)) _⦋0⦌) : (w.comap α).chain x = w.chain ((α.app (op n)).app _ x) :=
  congrArg stepChain (funext fun _ => congrArg w.val (app_map α _ x))

/-- The functor that the composite gives. -/
theorem map_toHom {S' : SimplicialObject SSet.{u}} (α : S' ⟶ S) :
    InfinityCat.Monadicity.nerveMapNat (Functor.whiskerLeft AsSmall.down.{0, 0, u} α) ≫
      w.toLax.toHom = (w.comap α).toLax.toHom := by
  refine (w.toLax.nerveMapNat_toHom (Functor.whiskerLeft AsSmall.down.{0, 0, u} α)).trans ?_
  exact congrArg LaxToPreord.toHom
    (LaxToPreord.ext (funext fun _ => funext fun x => (w.chain_comap α x).symm))

/-- The function on the 1-morphisms of the 2-category of a preordered monoid `M` that a function on
`M` gives. -/
def ofFun {M : Type u} [Monoid M] [Preorder M] (h : M → N) (hm : Monotone h) (h₁ : 1 ≤ h 1)
    (h₂ : ∀ a b, h a * h b ≤ h (a * b)) : LaxWeight N (monoidChainNerve M) where
  val v := h ((nerveEquiv (C := MonoidChain M 1) v).1 0 1)
  mono e := hm (InfinityCat.ProductWithOrder.le_of_edge (P := MonoidChain M 1) e 0 1)
  one_le x := h₁.trans_eq (congrArg h ((nerveEquiv (C := MonoidChain M 0) x).2.1 0 0 le_rfl).symm)
  mul_le y := (h₂ _ _).trans_eq (congrArg h
    ((nerveEquiv (C := MonoidChain M 2) y).2.2 0 1 2 (by decide) (by decide)))

omit [MulLeftMono N] [MulRightMono N] in
/-- The chain of values at a string of one element. -/
theorem chain_ofFun {M : Type u} [Monoid M] [Preorder M] (h : M → N) (hm : Monotone h)
    (h₁ : 1 ≤ h 1) (h₂ : ∀ a b, h a * h b ≤ h (a * b)) (a : M) :
    (ofFun h hm h₁ h₂).chain (n := ⦋1⦌) (monoidChainNerve.vertex (MonoidChain.ofList [a] 1)) =
      MonoidChain.ofList [h a] 1 := by
  refine MonoidChain.ext_one ((stepChain_apply _ 0).trans ?_)
  exact (congrArg h (MonoidChain.ofList_one_entry a)).trans (MonoidChain.ofList_one_entry _).symm

end LaxWeight

end

end ComplementaryLemmas
