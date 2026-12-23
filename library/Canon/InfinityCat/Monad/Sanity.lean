/-
Tests of monads on infinity-categories and of their modules.
-/
import Canon.InfinityCat.EndomorphismMonoidal.Sanity
import Canon.InfinityCat.Monad
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Orders
import Mathlib.CategoryTheory.Monad.Types

/-!
# Tests of monads and their modules

On the nerve of a category an endofunctor underlies a monad exactly when it underlies an ordinary
monad; the algebras of an ordinary monad are modules, and the modules over a monad are algebras.  So
monads on a partial order are its closure operators, with the closed elements as modules, and the
monad on types that adjoins a point, which is not idempotent, has the types with a point as modules.

On any infinity-category an adjunction has a monad, whose endofunctor is the composite, and the
forgetful functor of the modules over a monad is conservative and has a left adjoint, the free
modules, whose objects are the values of the monad.  The identity is a monad, and every object
carries a module over it.

On the nerve of an order with a greatest element the constant endofunctor at that element is a
monad, to which the identity maps, and whose only modules sit at that element; a constant
endofunctor at a smaller element is no monad.
-/

namespace InfinityCat

namespace MonadSanity

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open Monadicity EndomorphismMonoidalSanity
open SmallDeltaOp (fromNDelta)

noncomputable section

variable {C : SSet.{u}}

/-! ### Sections given by families -/

/-- A section over `N(Δᵒᵖ)` of the composition structure as a monad. -/
def monadOf (s : NDelta.{u} 1 ⟶ compositionTotal C)
    (h : IsDeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal C) s) : (monads C) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ s, (vertex_mem_fibre_iff _ _ _).2
      ((homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1)).symm.injective (by
        rw [homVertexEquiv_symm_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact h.1)),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      exact h)⟩

/-- A component of the map of a family is its value. -/
theorem family_toHom {K : SSet.{u}} {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}
    {b : K ⟶ nerve I} (φ : Family b F) {k : SimplexCategory} (a : K.obj (op k)) :
    (φ.simplex a).family k (𝟙 k) = φ.val k a := by
  refine (φ.component_eq a (𝟙 k) (a' := a) ?_ rfl).symm.trans (map_eqToHom_heq F rfl _).eq
  rw [op_id, K.map_id]
  rfl

/-- An edge whose value is degenerate is sent to a coCartesian edge. -/
theorem isCoCartesianEdge_toHom {K : SSet.{u}} {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}
    {b : K ⟶ nerve I} (φ : Family b F) (hF : ∀ i, Quasicategory (F.obj i)) (a : K _⦋1⦌)
    (w : (F.obj (lastObj b a)) _⦋0⦌) (h : φ.val ⦋1⦌ a = (F.obj (lastObj b a)).σ 0 w) :
    IsCoCartesianEdge (Export.relativeNerve.proj F) (φ.toHom.app _ a) := by
  refine isCoCartesianEdge_proj hF _ (SSet.JoyalHorn.nonempty_invStruct_of_edge_eq
    (e := Edge.id w) ?_ ⟨.invStructId _⟩)
  exact ((h.symm.trans (family_toHom φ a).symm).trans (map_eqToHom_heq F rfl _).eq.symm)

/-- The endofunctor of the monad of a family is the value at `[1]`. -/
theorem monadEndofunctor_monadOf (φ : Family fromNDelta.{u} (compositionDiagram C))
    (h : IsDeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal C) φ.toHom) :
    monadEndofunctor C (monadOf φ.toHom h) =
      (homVertexEquiv C C).symm (φ.val ⦋0⦌ (NDelta.corolla 1) ⟨0, Nat.one_pos⟩) := by
  let val : ∀ t : Export.RelativeNerveSimplex (compositionDiagram C) ⦋0⦌,
      (t.chain.obj (Fin.last 0)).len = 1 → (C ⟶ C) := fun t ht =>
    (homVertexEquiv C C).symm
      (t.family ⦋0⦌ (𝟙 _) (Fin.mk 0 (Nat.lt_of_lt_of_eq Nat.zero_lt_one ht.symm)))
  have key : ∀ t t', t = t' → ∀ ht ht', val t ht = val t' ht' := by
    rintro t t' rfl _ _
    rfl
  let v := (algebraForget (compositionMonoidal C)).app _ (monadOf φ.toHom h)
  refine (key v.1 (φ.simplex (NDelta.corolla 1)) ?_ (len_eq_one_of_mem v _) rfl).trans ?_
  · exact evalVertex_homVertexEquiv φ.toHom (NDelta.corolla 1)
  · exact congrArg (fun U => (homVertexEquiv C C).symm (U ⟨0, Nat.one_pos⟩))
      (family_toHom φ (NDelta.corolla 1))

/-! ### The identity monad and its modules -/

/-- A product of units is the unit. -/
theorem segProd_one {M : Type u} [Monoid M] {n : ℕ} (a b : ℕ) :
    MonoidNerve.segProd (fun _ : Fin n => (1 : M)) a b = 1 := by
  unfold MonoidNerve.segProd
  exact List.prod_eq_one fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    split <;> rfl

variable (C)

/-- The family of identities. -/
def idFamily : Family fromNDelta.{u} (compositionDiagram C) where
  val k _ := fun _ => (1 : EndofunctorSimplex C (op k))
  compat ψ _ := funext fun _ =>
    (segProd_one _ _).trans (map_one (EndofunctorSimplex.restrict ψ.op)).symm

/-- The family of identities with a constant marked object. -/
def idModuleFamily (x : C _⦋0⦌) : Family fromNDelta.{u} (evaluationDiagram C) where
  val k _ := (fun _ => (1 : EndofunctorSimplex C (op k)), C.map (k.const ⦋0⦌ 0).op x)
  compat {_ l} ψ _ := by
    refine Prod.ext (funext fun _ =>
      (segProd_one _ _).trans (map_one (EndofunctorSimplex.restrict ψ.op)).symm) ?_
    refine (congrArg (fun W => EndofunctorSimplex.eval W _) (segProd_one _ _)).trans ?_
    refine Eq.trans ?_ (C.map_comp_apply _ _ x)
    exact congrArg (fun q : l ⟶ ⦋0⦌ => C.map q.op x)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))

variable [Quasicategory C]

/-- The identities are an algebra. -/
theorem isDeltaAlg_idFamily :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal C) (idFamily C).toHom := by
  refine ⟨rfl, fun a _ _ => isCoCartesianEdge_comp_iso _ ?_⟩
  refine isCoCartesianEdge_toHom (idFamily C) (quasicategory_compositionDiagram C) a
    (fun _ => (1 : EndofunctorSimplex C (op ⦋0⦌))) ?_
  exact funext fun _ => (map_one (EndofunctorSimplex.restrict (SimplexCategory.σ 0).op)).symm

/-- The identity monad. -/
def idMonad : (monads C) _⦋0⦌ :=
  monadOf (idFamily C).toHom (isDeltaAlg_idFamily C)

/-- The endofunctor of the identity monad is the identity. -/
theorem monadEndofunctor_idMonad : monadEndofunctor C (idMonad C) = 𝟙 C := by
  refine (monadEndofunctor_monadOf (idFamily C) (isDeltaAlg_idFamily C)).trans ?_
  ext k x
  rfl

/-- **Every object is a module over the identity monad.** -/
theorem exists_idModule (x : C _⦋0⦌) :
    ∃ M : (monadModules C (idMonad C)) _⦋0⦌,
      (monadModulesForget C (idMonad C)).app _ M = x := by
  let F : NDelta.{u} 1 ⟶ evaluationTotal C := (idModuleFamily C x).toHom
  have hr : F ≫ evaluationAction C = (idFamily C).toHom := by
    refine Monadicity.hom_ext (b := fromNDelta) rfl rfl fun k a => ?_
    refine (Family.ofHom_nerveMapNat (forgetMarked C) F rfl k a).trans ?_
    exact (congrArg (fun ψ : Family fromNDelta _ => ((forgetMarked C).app _).app (op k) (ψ.val k a))
      (idModuleFamily C x).ofHom_toHom).trans
        (congrArg (fun ψ : Family fromNDelta _ => ψ.val k a) (idFamily C).ofHom_toHom).symm
  have hM : IsLeftModule (compositionMonoidal C) (evaluationAction C) F := by
    refine ⟨hr ▸ isDeltaAlg_idFamily C, fun a _ => ?_⟩
    rw [evaluationAction_comp]
    refine isCoCartesianEdge_comp_iso _ ?_
    refine isCoCartesianEdge_toHom (idModuleFamily C x) (quasicategory_evaluationDiagram C) a
      (fun _ => (1 : EndofunctorSimplex C (op ⦋0⦌)), x) ?_
    refine Prod.ext
      (funext fun _ => (map_one (EndofunctorSimplex.restrict (SimplexCategory.σ 0).op)).symm) ?_
    exact congrArg (fun q : ⦋1⦌ ⟶ ⦋0⦌ => C.map q.op x)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
  have hmem : homVertexEquiv (NDelta.{u} 1) (evaluationTotal C) F ∈
      (leftModules (compositionMonoidal C) (evaluationAction C)).obj (op ⦋0⦌) := by
    refine ⟨(vertex_mem_fibre_iff _ _ _).2 ((homVertexEquiv _ _).symm.injective ?_),
      (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [homVertexEquiv_symm_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    · rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
      exact hM
  refine ⟨⟨⟨_, hmem⟩, (vertex_mem_fibre_iff _ _ _).2 (Subtype.ext ?_)⟩, ?_⟩
  · refine (homVertexEquiv _ _).symm.injective ?_
    change (homVertexEquiv _ _).symm (((ihom (NDelta.{u} 1)).map (evaluationAction C)).app _
      (homVertexEquiv _ _ F)) = (homVertexEquiv _ _).symm (homVertexEquiv _ _ (idFamily C).toHom)
    rw [homVertexEquiv_symm_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hr]
  · refine (congrArg markedEntry
      (evalVertex_homVertexEquiv F (NDelta.pt fun _ => ⦋0⦌))).trans ?_
    refine (congrArg Prod.snd (family_toHom (idModuleFamily C x) (NDelta.pt fun _ => ⦋0⦌))).trans ?_
    change C.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op x = x
    rw [SimplexCategory.hom_zero_zero ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0), op_id, C.map_id_apply]

/-! ### Monads on the nerve of an order -/

/-- Between two consecutive steps a monotone sequence grows exactly if it grows in between. -/
theorem exists_lt_succ_iff {n m : ℕ} (φ : Fin (n + 1) →o Fin (m + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) :
    (∃ i : Fin n, (a : ℕ) ≤ i ∧ (i : ℕ) < b ∧ φ i.castSucc < φ i.succ) ↔ φ a < φ b := by
  refine ⟨fun ⟨i, h₁, h₂, h₃⟩ => lt_of_le_of_lt (φ.monotone (show a ≤ i.castSucc from h₁))
    (lt_of_lt_of_le h₃ (φ.monotone (show i.succ ≤ b from Fin.mk_le_mk.2 h₂))), fun h => ?_⟩
  obtain ⟨b, hb⟩ := b
  induction b with
  | zero => exact absurd (φ.monotone (Fin.zero_le a)) (not_le.2 h)
  | succ b ih =>
    by_cases hab' : (a : ℕ) ≤ b
    · by_cases hlt : φ a < φ ⟨b, by omega⟩
      · obtain ⟨i, h₁, h₂, h₃⟩ := ih (by omega) hab' hlt
        exact ⟨i, h₁, Nat.lt_succ_of_lt h₂, h₃⟩
      · exact ⟨⟨b, by omega⟩, hab', Nat.lt_succ_self b, lt_of_le_of_lt (not_lt.1 hlt) h⟩
    · exact absurd h (by
        rw [show a = ⟨b + 1, hb⟩ from Fin.ext (show (a : ℕ) = b + 1 by
          have : (a : ℕ) ≤ b + 1 := hab
          omega)]
        exact lt_irrefl _)

section Order

variable (P : Type u) [PartialOrder P] [OrderTop P]

/-- The entry of a simplex of the nerve at a vertex. -/
def entryAt {P : Type u} [PartialOrder P] {l : SimplexCategoryᵒᵖ} (x : (nerve P).obj l)
    (i : Fin (l.unop.len + 1)) : P :=
  (show ComposableArrows P l.unop.len from x).obj i

open Classical in
/-- The simplex of endofunctors of the nerve of `P` that is constant at the greatest element at
the places in `N` and the identity at the others. -/
def topOn {k : SimplexCategory} (N : Fin (k.len + 1) → Prop) (hN : Monotone N) :
    EndofunctorSimplex (nerve P) (op k) where
  app l θ := ↾fun x =>
    (show Monotone fun i : Fin (l.unop.len + 1) =>
        if N (θ.unop.toOrderHom i) then (⊤ : P)
          else (show ComposableArrows P l.unop.len from x).obj i
      from fun i j hij => by
        by_cases hi : N (θ.unop.toOrderHom i)
        · simp only [hi, hN (θ.unop.toOrderHom.monotone hij) hi, if_true]
          exact le_rfl
        · simp only [hi, if_false]
          split
          · exact le_top
          · exact ((show ComposableArrows P l.unop.len from x).map (homOfLE hij)).le).functor
  naturality _ _ := ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

variable {P}

open Classical in
/-- The values of the constant part. -/
theorem topOn_app_obj {k : SimplexCategory} {N : Fin (k.len + 1) → Prop} (hN : Monotone N)
    {l : SimplexCategoryᵒᵖ} (θ : op k ⟶ l) (x : (nerve P).obj l) (i : Fin (l.unop.len + 1)) :
    entryAt ((topOn P N hN).app θ x) i =
      if N (θ.unop.toOrderHom i) then ⊤ else entryAt x i :=
  rfl

omit [OrderTop P] in
/-- Simplices of endofunctors of a nerve of an order with the same values are equal. -/
theorem endofunctorSimplex_ext {k : SimplexCategoryᵒᵖ} {f g : EndofunctorSimplex (nerve P) k}
    (h : ∀ (l : SimplexCategoryᵒᵖ) (θ : k ⟶ l) (x : (nerve P).obj l) (i : Fin (l.unop.len + 1)),
      entryAt (f.app θ x) i = entryAt (g.app θ x) i) : f = g :=
  EndofunctorSimplex.ext fun l θ x =>
    CategoryTheory.Functor.ext (h l θ x) fun _ _ _ => Subsingleton.elim _ _

omit [OrderTop P] in
/-- Simplices of the nerve of an order with the same entries are equal. -/
theorem entryAt_injective {l : SimplexCategoryᵒᵖ} {x y : (nerve P).obj l}
    (h : ∀ i, entryAt x i = entryAt y i) : x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The constant parts only depend on their places. -/
theorem topOn_congr {k : SimplexCategory} {N N' : Fin (k.len + 1) → Prop} {hN : Monotone N}
    {hN' : Monotone N'} (h : ∀ i, N i ↔ N' i) : topOn P N hN = topOn P N' hN' := by
  obtain rfl : N = N' := funext fun i => propext (h i)
  rfl

/-- A product of constant parts is constant at the union of the places. -/
theorem segProd_topOn {k : SimplexCategory} {n : ℕ} (N : Fin n → Fin (k.len + 1) → Prop)
    (hN : ∀ i, Monotone (N i)) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    MonoidNerve.segProd (fun i => topOn P (N i) (hN i)) a b =
      topOn P (fun t => ∃ i : Fin n, a ≤ i ∧ (i : ℕ) < b ∧ N i t)
        (fun _ _ hst ⟨i, h₁, h₂, h₃⟩ => ⟨i, h₁, h₂, hN i hst h₃⟩) := by
  classical
  induction b, hab using Nat.le_induction with
  | base =>
    rw [MonoidNerve.segProd_self]
    refine endofunctorSimplex_ext fun l θ x i => ?_
    refine Eq.trans ?_ (topOn_app_obj _ θ x i).symm
    exact (if_neg fun ⟨_, h₁, h₂, _⟩ => absurd h₂ (not_lt.2 h₁)).symm
  | succ b hab ih =>
    rw [← MonoidNerve.segProd_mul _ hab (Nat.le_succ b), ih (by omega),
      MonoidNerve.segProd_succ _ b (by omega)]
    refine endofunctorSimplex_ext fun l θ x i => ?_
    rw [EndofunctorSimplex.mul_app]
    refine ((topOn_app_obj _ θ _ i).trans
      (congrArg _ (topOn_app_obj _ θ x i))).trans (Eq.trans ?_ (topOn_app_obj _ θ x i).symm)
    by_cases h₁ : ∃ j : Fin n, a ≤ j ∧ (j : ℕ) < b ∧ N j (θ.unop.toOrderHom i)
    · obtain ⟨j, ha, hj, hj'⟩ := h₁
      rw [if_pos ⟨j, ha, hj, hj'⟩, if_pos ⟨j, ha, Nat.lt_succ_of_lt hj, hj'⟩]
    · rw [if_neg h₁]
      by_cases h₂ : N ⟨b, by omega⟩ (θ.unop.toOrderHom i)
      · rw [if_pos h₂, if_pos ⟨⟨b, by omega⟩, hab, Nat.lt_succ_self b, h₂⟩]
      · rw [if_neg h₂, if_neg]
        rintro ⟨j, ha, hj, hj'⟩
        rcases Nat.lt_or_ge (j : ℕ) b with h | h
        · exact h₁ ⟨j, ha, h, hj'⟩
        · exact h₂ ((Fin.ext (show (j : ℕ) = b by omega) : j = ⟨b, by omega⟩) ▸ hj')

/-- The places where an entry of the family of a chain is not a unit. -/
def nontrivialAt {k : SimplexCategory} (c : ComposableArrows SmallDeltaOp.{u} k.len)
    (j : Fin (c.obj (Fin.last k.len)).len) (i : Fin (k.len + 1)) : Prop :=
  SmallDeltaOp.vertexMap (c.map (homOfLE (Fin.le_last i))) j.castSucc <
    SmallDeltaOp.vertexMap (c.map (homOfLE (Fin.le_last i))) j.succ

/-- A nontrivial entry stays nontrivial along the chain. -/
theorem monotone_nontrivialAt {k : SimplexCategory} (c : ComposableArrows SmallDeltaOp.{u} k.len)
    (j : Fin (c.obj (Fin.last k.len)).len) : Monotone (nontrivialAt c j) := by
  intro i i' hi h
  refine lt_of_not_ge fun hge => absurd h (not_lt.2 ?_)
  rw [show c.map (homOfLE (Fin.le_last i)) = c.map (homOfLE hi) ≫ c.map (homOfLE (Fin.le_last i'))
    from c.map_comp (homOfLE hi) (homOfLE (Fin.le_last i'))]
  exact (SmallDeltaOp.vertexMap (c.map (homOfLE hi))).monotone hge

variable (P) in
/-- The family of the constant monad at the greatest element. -/
def topFamily : Family fromNDelta.{u} (compositionDiagram (nerve P)) where
  val _ a j := topOn P (nontrivialAt (chainAt fromNDelta a) j) (monotone_nontrivialAt _ j)
  compat {k l} ψ a := funext fun j => by
    set g := lastTransition fromNDelta ψ a
    refine (segProd_topOn _ _ _ _ (Fin.le_def.1 ((SmallDeltaOp.vertexMap g).monotone
      (Fin.castSucc_lt_succ).le)) (Nat.le_of_lt_succ (Fin.isLt _))).trans ?_
    refine Eq.trans (topOn_congr fun i => ?_)
      (endofunctorSimplex_ext (f := topOn P (fun i => nontrivialAt (chainAt fromNDelta a) j
        (ψ.toOrderHom i)) fun _ _ h => monotone_nontrivialAt _ j (ψ.toOrderHom.monotone h))
        fun _ _ _ _ => rfl)
    refine (exists_lt_succ_iff (SmallDeltaOp.vertexMap ((chainAt fromNDelta
      ((NDelta.{u} 1).map ψ.op a)).map (homOfLE (Fin.le_last i))))
      ((SmallDeltaOp.vertexMap g).monotone (Fin.castSucc_lt_succ).le)).trans (Iff.of_eq ?_)
    have hc : (chainAt fromNDelta ((NDelta.{u} 1).map ψ.op a)).map (homOfLE (Fin.le_last i)) ≫ g =
        (chainAt fromNDelta a).map (homOfLE (Fin.le_last (ψ.toOrderHom i))) :=
      ((congrArg _ (Category.id_comp _)).trans
        ((chainAt fromNDelta a).map_comp _ _).symm).trans rfl
    rw [nontrivialAt, ← hc]
    rfl

variable (P)

/-- The constants at the greatest element are an algebra. -/
theorem isDeltaAlg_topFamily :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal (nerve P)) (topFamily P).toHom := by
  refine ⟨rfl, fun a _ ha => isCoCartesianEdge_comp_iso _ ?_⟩
  refine isCoCartesianEdge_toHom (topFamily P) (quasicategory_compositionDiagram (nerve P)) a
    (fun _ => topOn P (k := ⦋0⦌) (fun _ => True) fun _ _ _ => id) ?_
  funext j
  refine endofunctorSimplex_ext fun l θ x i => ?_
  have hs : ∀ t : Fin 2, nontrivialAt (chainAt fromNDelta.{u} a) j t := fun t => by
    refine monotone_nontrivialAt _ j (Fin.zero_le t) (Fin.lt_def.2 ?_)
    have h₁ := ha 0 j.castSucc
    have h₂ := ha 0 j.succ
    exact lt_of_eq_of_lt h₁ (lt_of_lt_of_eq (Nat.add_lt_add_left (Nat.lt_succ_self _) _) h₂.symm)
  exact (if_pos (hs _)).trans (if_pos trivial).symm

/-- The monad constant at the greatest element. -/
def topMonad : (monads (nerve P)) _⦋0⦌ :=
  monadOf (topFamily P).toHom (isDeltaAlg_topFamily P)

/-- An element as a vertex. -/
abbrev point (x : P) : (nerve P) _⦋0⦌ :=
  ComposableArrows.mk₀ x

/-- The greatest element as a vertex. -/
abbrev topPoint : (nerve P) _⦋0⦌ :=
  point P ⊤

/-- The endofunctor of this monad is constant at the greatest element. -/
theorem monadEndofunctor_topMonad :
    monadEndofunctor (nerve P) (topMonad P) = SSet.const (topPoint P) := by
  refine (monadEndofunctor_monadOf (topFamily P) (isDeltaAlg_topFamily P)).trans ?_
  ext k x
  refine Eq.trans (topOn_app_obj (monotone_nontrivialAt _ _) _ _ _) ?_
  exact if_pos Fin.castSucc_lt_succ

omit [OrderTop P] in
/-- The inequality given by an edge of the nerve. -/
theorem le_of_edge (s : (nerve P) _⦋1⦌) :
    (show ComposableArrows P 0 from (nerve P).δ 1 s).obj 0 ≤
      (show ComposableArrows P 0 from (nerve P).δ 0 s).obj 0 :=
  ((show ComposableArrows P 1 from s).map (homOfLE (Fin.zero_le (1 : Fin 2)))).le

omit [OrderTop P] in
/-- The ends of the values of a family at an edge. -/
theorem compat_edge {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}} {K : SSet.{u}}
    {b : K ⟶ nerve I} (φ : Family b F) (a : K _⦋1⦌) (i : Fin 2) :
    (F.map (lastTransition b (SimplexCategory.δ i) a)).app _ (φ.val ⦋0⦌ (K.δ i a)) =
      (F.obj (lastObj b a)).δ i (φ.val ⦋1⦌ a) :=
  φ.compat (SimplexCategory.δ i) a

omit [OrderTop P] in
/-- The value at `[1]` of a compatible family of endofunctors lies above the identity. -/
theorem le_of_family (φ : Family fromNDelta.{u} (compositionDiagram (nerve P))) (x : P) :
    x ≤ (show ComposableArrows P 0 from ((homVertexEquiv (nerve P) (nerve P)).symm
      (φ.val ⦋0⦌ (NDelta.corolla 1) ⟨0, Nat.one_pos⟩)).app _ (point P x)).obj 0 := by
  let a : (NDelta.{u} 1) _⦋1⦌ := (NDelta.edgeOf (SimplexCategory.σ (0 : Fin 1))).edge
  have h₁ := congrFun (compat_edge φ a 1) ⟨0, Nat.one_pos⟩
  have h₀ := congrFun (compat_edge φ a 0) ⟨0, Nat.one_pos⟩
  have e₀ : φ.val ⦋0⦌ ((NDelta.{u} 1).δ 0 a) ≍ φ.val ⦋0⦌ (NDelta.corolla 1) := by
    rw [show (NDelta.{u} 1).δ 0 a = NDelta.corolla 1 from ComposableArrows.ext₀ rfl]
  have h := le_of_edge P (((φ.val ⦋1⦌ a) ⟨0, Nat.one_pos⟩).app (𝟙 (op ⦋1⦌))
    ((nerve P).σ 0 (point P x)))
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · have k₁ := EndofunctorSimplex.map_eval (SimplexCategory.δ (1 : Fin 2)).op
      (φ.val ⦋1⦌ a ⟨0, Nat.one_pos⟩) ((nerve P).σ 0 (point P x))
    refine Eq.trans ?_ (congrArg (fun z : ComposableArrows P 0 => z.obj 0) k₁).symm
    have hU : EndofunctorSimplex.restrict (SimplexCategory.δ (1 : Fin 2)).op
        (φ.val ⦋1⦌ a ⟨0, Nat.one_pos⟩) = 1 :=
      h₁.symm.trans (MonoidNerve.segProd_self _ _)
    rw [hU]
    rfl
  · have k₀ := EndofunctorSimplex.map_eval (SimplexCategory.δ (0 : Fin 2)).op
      (φ.val ⦋1⦌ a ⟨0, Nat.one_pos⟩) ((nerve P).σ 0 (point P x))
    refine (congrArg (fun z : ComposableArrows P 0 => z.obj 0) k₀).trans ?_
    have hU : EndofunctorSimplex.restrict (SimplexCategory.δ (0 : Fin 2)).op
        (φ.val ⦋1⦌ a ⟨0, Nat.one_pos⟩) = φ.val ⦋0⦌ (NDelta.corolla 1) ⟨0, Nat.one_pos⟩ :=
      h₀.symm.trans (congrFun ((map_eqToHom_heq (compositionDiagram (nerve P)) rfl _).eq.trans
        (eq_of_heq e₀)) _)
    rw [hU, homVertexEquiv_symm_app_zero]
    rfl

omit [OrderTop P] in
/-- **Every monad on the nerve of an order lies above the identity.** -/
theorem le_monadEndofunctor (T : (monads (nerve P)) _⦋0⦌) (x : P) :
    x ≤ (show ComposableArrows P 0 from
      (monadEndofunctor (nerve P) T).app _ (point P x)).obj 0 := by
  let s := (homVertexEquiv _ _).symm T.1
  have hs : IsDeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal (nerve P)) s :=
    (vertex_mem_fullSubcomplex_iff _).1 T.2.2
  have hb : s ≫ Export.relativeNerve.proj (compositionDiagram (nerve P)) =
      fromNDelta := by
    rw [← cancel_mono SmallDeltaOp.toNDelta.{u}, Category.assoc]
    exact hs.1
  let φ := Family.ofHom s hb
  have hφ : φ.toHom = s := Family.toHom_ofHom s hb
  have hT : T = monadOf φ.toHom (hφ ▸ hs) :=
    Subtype.ext (by
      change T.1 = homVertexEquiv _ _ φ.toHom
      rw [hφ, Equiv.apply_symm_apply])
  rw [hT, monadEndofunctor_monadOf φ]
  exact le_of_family P φ x

omit [OrderTop P] in
/-- **Not every endofunctor underlies a monad:** a constant below some element does not. -/
theorem monadEndofunctor_ne_const (p x : P) (hx : ¬ x ≤ p) (T : (monads (nerve P)) _⦋0⦌) :
    monadEndofunctor (nerve P) T ≠ SSet.const (point P p) := fun h =>
  hx (h ▸ le_monadEndofunctor P T x :)

/-- A family with marked entries over the constant monad has its object at the greatest
element. -/
theorem eq_topPoint_of_family
    (φ : Family fromNDelta.{u} (evaluationDiagram (nerve P)))
    (hU : ∀ k a, (φ.val k a).1 = (topFamily P).val k a) :
    (φ.val ⦋0⦌ (NDelta.pt fun _ => ⦋0⦌)).2 = topPoint P := by
  let a : (NDelta.{u} 1) _⦋1⦌ := (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge
  have h₁ := congrArg Prod.snd (compat_edge φ a 1)
  have h₀ := congrArg Prod.snd (compat_edge φ a 0)
  have e₀ : φ.val ⦋0⦌ ((NDelta.{u} 1).δ 0 a) ≍ φ.val ⦋0⦌ (NDelta.pt fun _ => ⦋0⦌) := by
    rw [show (NDelta.{u} 1).δ 0 a = NDelta.pt fun _ => ⦋0⦌ from ComposableArrows.ext₀ rfl]
  refine ComposableArrows.ext₀ (le_antisymm le_top ?_)
  refine le_trans (le_of_eq ?_) (le_trans (le_of_edge P (φ.val ⦋1⦌ a).2) (le_of_eq ?_))
  · refine Eq.trans ?_ (congrArg (fun z : ComposableArrows P 0 => z.obj 0) h₁)
    have hs : MonoidNerve.segProd ((φ.val ⦋0⦌ ((NDelta.{u} 1).δ 1 a)).1) 0 1 =
        (φ.val ⦋0⦌ ((NDelta.{u} 1).δ 1 a)).1 ⟨0, Nat.one_pos⟩ :=
      MonoidNerve.segProd_succ _ 0 Nat.one_pos
    refine Eq.trans ?_ (congrArg (fun W => (show ComposableArrows P 0 from
      EndofunctorSimplex.eval W (φ.val ⦋0⦌ ((NDelta.{u} 1).δ 1 a)).2).obj 0) hs).symm
    rw [hU]
    exact (if_pos (Fin.castSucc_lt_succ (i := (0 : Fin 1)))).symm
  · refine (congrArg (fun z : ComposableArrows P 0 => z.obj 0) h₀).symm.trans ?_
    exact congrArg (fun z : ComposableArrows P 0 => z.obj 0) (congrArg Prod.snd
      ((map_eqToHom_heq (evaluationDiagram (nerve P)) rfl _).eq.trans (eq_of_heq e₀)))

omit [OrderTop P] in
/-- The marked entry of the map of a family at `[0]` is the value there. -/
theorem markedEntry_toHom (φ : Family fromNDelta.{u} (evaluationDiagram (nerve P))) :
    markedEntry (φ.toHom.app _ (NDelta.pt fun _ => ⦋0⦌)) =
      (φ.val ⦋0⦌ (NDelta.pt fun _ => ⦋0⦌)).2 :=
  congrArg Prod.snd (family_toHom φ (NDelta.pt fun _ => ⦋0⦌))

/-- **Modules over the constant monad sit at the greatest element.** -/
theorem monadModulesForget_topMonad (M : (monadModules (nerve P) (topMonad P)) _⦋0⦌) :
    (monadModulesForget (nerve P) (topMonad P)).app _ M = topPoint P := by
  let F := (homVertexEquiv _ _).symm M.1.1
  have hF : IsLeftModule (compositionMonoidal (nerve P)) (evaluationAction (nerve P)) F :=
    (vertex_mem_fullSubcomplex_iff _).1 M.1.2.2
  have hb : F ≫ Export.relativeNerve.proj (evaluationDiagram (nerve P)) = fromNDelta := by
    rw [← cancel_mono SmallDeltaOp.toNDelta.{u}, Category.assoc, ← evaluationAction_comp,
      ← Category.assoc]
    exact hF.isAlgebra.1
  have hr : F ≫ evaluationAction (nerve P) = (topFamily P).toHom := by
    have h := congrArg (fun z => (homVertexEquiv _ _).symm (Subtype.val z))
      ((vertex_mem_fibre_iff _ _ _).1 M.2)
    refine (homVertexEquiv_symm_map (evaluationAction (nerve P)) M.1.1).symm.trans (h.trans ?_)
    exact Equiv.symm_apply_apply _ _
  let φ := Family.ofHom F hb
  have hU : ∀ k a, (φ.val k a).1 = (topFamily P).val k a := fun k a => by
    refine (Family.ofHom_nerveMapNat (forgetMarked (nerve P)) F hb k a).symm.trans ?_
    refine Eq.trans ?_
      (congrArg (fun ψ : Family fromNDelta _ => ψ.val k a) (topFamily P).ofHom_toHom)
    simp only [← hr]
    rfl
  have hpt : markedEntry (F.app _ (NDelta.pt fun _ => ⦋0⦌)) =
      (φ.val ⦋0⦌ (NDelta.pt fun _ => ⦋0⦌)).2 :=
    (congrArg (fun G : NDelta.{u} 1 ⟶ evaluationTotal (nerve P) =>
      markedEntry (G.app _ (NDelta.pt fun _ => ⦋0⦌))) (Family.toHom_ofHom F hb).symm).trans
      (markedEntry_toHom P φ)
  have hval : (monadModulesForget (nerve P) (topMonad P)).app _ M =
      (φ.val ⦋0⦌ (NDelta.pt fun _ => ⦋0⦌)).2 := by
    refine Eq.trans ?_ hpt
    refine congrArg markedEntry ?_
    exact (congrArg _ ((homVertexEquiv _ _).apply_symm_apply M.1.1).symm).trans
      (evalVertex_homVertexEquiv F (NDelta.pt fun _ => ⦋0⦌))
  rw [hval]
  exact eq_topPoint_of_family P φ hU

/-- The place in `Δ[1]` of a vertex of one of its simplices. -/
def levelAt {k : SimplexCategory} (t : (Δ[1] : SSet.{u}).obj (op k)) (i : Fin (k.len + 1)) :
    Fin 2 :=
  (stdSimplex.objEquiv t).toOrderHom i

/-- The places where the entry of a family between the identities and the constants at the
greatest element is constant. -/
def constantAt {k : SimplexCategory} (a : (NDelta.{u} 1).obj (op k))
    (t : (Δ[1] : SSet.{u}).obj (op k)) (j : Fin (lastObj fromNDelta a).len)
    (i : Fin (k.len + 1)) : Prop :=
  nontrivialAt (chainAt fromNDelta a) j i ∧ levelAt t i = 1

/-- The constant places form a final segment. -/
theorem monotone_constantAt {k : SimplexCategory} (a : (NDelta.{u} 1).obj (op k))
    (t : (Δ[1] : SSet.{u}).obj (op k)) (j : Fin (lastObj fromNDelta a).len) :
    Monotone (constantAt a t j) := fun _ _ hi h =>
  ⟨monotone_nontrivialAt _ j hi h.1, le_antisymm (Fin.le_last _)
    (h.2 ▸ (stdSimplex.objEquiv t).toOrderHom.monotone hi)⟩

/-- The family from the identities to the constants at the greatest element. -/
def unitFamily : Family (fst (NDelta.{u} 1) Δ[1] ≫ fromNDelta)
    (compositionDiagram (nerve P)) where
  val _ a j := topOn P (constantAt a.1 a.2 j) (monotone_constantAt _ _ j)
  compat {k l} ψ a := funext fun j => by
    set g := lastTransition fromNDelta ψ a.1
    refine (segProd_topOn _ _ _ _ (Fin.le_def.1 ((SmallDeltaOp.vertexMap g).monotone
      (Fin.castSucc_lt_succ).le)) (Nat.le_of_lt_succ (Fin.isLt _))).trans ?_
    refine Eq.trans (topOn_congr fun i => ?_)
      (endofunctorSimplex_ext (f := topOn P (fun i => constantAt a.1 a.2 j
        (ψ.toOrderHom i)) fun _ _ h => monotone_constantAt _ _ j (ψ.toOrderHom.monotone h))
        fun _ _ _ _ => rfl)
    have hiff := (exists_lt_succ_iff (SmallDeltaOp.vertexMap ((chainAt fromNDelta
      ((NDelta.{u} 1).map ψ.op a.1)).map (homOfLE (Fin.le_last i))))
      ((SmallDeltaOp.vertexMap g).monotone (Fin.castSucc_lt_succ (i := j)).le))
    have hc : (chainAt fromNDelta ((NDelta.{u} 1).map ψ.op a.1)).map (homOfLE (Fin.le_last i)) ≫ g =
        (chainAt fromNDelta a.1).map (homOfLE (Fin.le_last (ψ.toOrderHom i))) :=
      ((congrArg _ (Category.id_comp _)).trans
        ((chainAt fromNDelta a.1).map_comp _ _).symm).trans rfl
    have key := hiff.trans (Iff.of_eq (show _ =
        nontrivialAt (chainAt fromNDelta a.1) j (ψ.toOrderHom i) by
      unfold nontrivialAt; rw [← hc]; rfl))
    exact ⟨fun ⟨m, h₁, h₂, h₃, h₄⟩ => ⟨key.1 ⟨m, h₁, h₂, h₃⟩, h₄⟩,
      fun ⟨h, h'⟩ => let ⟨m, h₁, h₂, h₃⟩ := key.2 h; ⟨m, h₁, h₂, h₃, h'⟩⟩

/-- The section at a vertex of `Δ[1]`. -/
def unitSection (y : (Δ[1] : SSet.{u}) _⦋0⦌) : NDelta.{u} 1 ⟶ compositionTotal (nerve P) :=
  lift (𝟙 _) (SSet.const y) ≫ (unitFamily P).toHom

/-- A vertex of the transformation is the section there. -/
theorem curry_unitFamily_app (y : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (MonoidalClosed.curry (unitFamily P).toHom).app _ y =
      homVertexEquiv _ _ (unitSection P y) := by
  have h : fst (NDelta.{u} 1) Δ[0] ≫ unitSection P y =
      (NDelta.{u} 1 ◁ yonedaEquiv.symm y) ≫ (unitFamily P).toHom :=
    NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun z => congrArg
      (fun q => (unitFamily P).toHom.app n (z.1, q)) (congrArg (fun r : n.unop ⟶ ⦋0⦌ =>
        (Δ[1] : SSet.{u}).map r.op y) (Subsingleton.elim _ _)))
  rw [homVertexEquiv_eq_yonedaEquiv, h, MonoidalClosed.curry_natural_left, yonedaEquiv_comp,
    Equiv.apply_symm_apply]

/-- At `0` the transformation is the identity. -/
theorem unitSection_zero :
    unitSection P (stdSimplex.obj₀Equiv.symm 0) = (idFamily (nerve P)).toHom := by
  ext n a
  refine simplex_ext rfl fun k θ => ?_
  refine (map_eqToHom_heq _ rfl _).eq.trans (congrArg (fun z =>
    ((compositionDiagram (nerve P)).map (eqToHom (lastObj_map fromNDelta θ a))).app (op k) z)
    (funext fun j => ?_))
  refine endofunctorSimplex_ext fun l ρ x i => ?_
  exact (topOn_app_obj (monotone_constantAt _ _ j) ρ x i).trans (if_neg fun h => absurd (show (0 : Fin 2) = 1 from h.2)
    (by decide))

/-- At `1` the transformation is the constant monad. -/
theorem unitSection_one :
    unitSection P (stdSimplex.obj₀Equiv.symm 1) = (topFamily P).toHom := by
  ext n a
  refine simplex_ext rfl fun k θ => ?_
  refine (map_eqToHom_heq _ rfl _).eq.trans (congrArg (fun z =>
    ((compositionDiagram (nerve P)).map (eqToHom (lastObj_map fromNDelta θ a))).app (op k) z)
    (funext fun j => ?_))
  exact topOn_congr (hN := monotone_constantAt _ _ j) (hN' := monotone_nontrivialAt _ j)
    fun i => ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-- The family as a transformation of monads. -/
def unitTransformation : Δ[1] ⟶ (monads (nerve P)) :=
  Subcomplex.lift (MonoidalClosed.curry (unitFamily P).toHom) (le_inf (range_le_fibre _ _ _ (by
    rw [← MonoidalClosed.curry_natural_right]
    have h : (unitFamily P).toHom ≫ compositionMonoidal (nerve P) =
        fst (NDelta.{u} 1) Δ[1] := rfl
    rw [h]
    ext n : 2
    rfl)) (range_le_fullSubcomplex _ fun y => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    rw [Set.mem_ofPred_eq, curry_unitFamily_app, Equiv.symm_apply_apply]
    rcases (by decide : ∀ m : Fin 2, m = 0 ∨ m = 1) i with rfl | rfl
    · rw [unitSection_zero]; exact isDeltaAlg_idFamily _
    · rw [unitSection_one]; exact isDeltaAlg_topFamily P))

/-- The ends of the transformation. -/
theorem unitTransformation_app_zero :
    (unitTransformation P).app _ (stdSimplex.obj₀Equiv.symm 0) = idMonad (nerve P) := by
  refine Subtype.ext ((curry_unitFamily_app P _).trans ?_)
  rw [unitSection_zero]
  rfl

/-- The ends of the transformation. -/
theorem unitTransformation_app_one :
    (unitTransformation P).app _ (stdSimplex.obj₀Equiv.symm 1) = topMonad P := by
  refine Subtype.ext ((curry_unitFamily_app P _).trans ?_)
  rw [unitSection_one]
  rfl

/-- The unit is a morphism from the identity monad to the constant one. -/
theorem nonempty_edge_idMonad_topMonad :
    Nonempty (Edge (idMonad (nerve P)) (topMonad P)) := by
  have hd : ∀ i : Fin 2, (monads (nerve P)).δ i ((unitTransformation P).app _
      (stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory)))) =
      (unitTransformation P).app _ ((Δ[1] : SSet.{u}).δ i
        (stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory)))) := fun i =>
    (NatTrans.naturality_apply (unitTransformation P) _ _).symm
  refine ⟨Edge.mk _ ((hd 1).trans ?_) ((hd 0).trans ?_)⟩
  · rw [← unitTransformation_app_zero P]
    exact congrArg _ (stdSimplex.obj₀Equiv.injective rfl)
  · rw [← unitTransformation_app_one P]
    exact congrArg _ (stdSimplex.obj₀Equiv.injective rfl)

end Order

/-- On the nerve of the two-element order there are a monad other than the identity, an
endofunctor underlying none, and, over that monad, an object carrying no module. -/
theorem two_element_examples :
    (∃ T : (monads (nerve (ULift.{u} (Fin 2)))) _⦋0⦌,
      monadEndofunctor (nerve (ULift.{u} (Fin 2))) T ≠ 𝟙 _ ∧
        ∀ M : (monadModules (nerve (ULift.{u} (Fin 2))) T) _⦋0⦌,
          (monadModulesForget (nerve (ULift.{u} (Fin 2))) T).app _ M ≠
            ComposableArrows.mk₀ ⟨0⟩) ∧
      ∃ f : nerve (ULift.{u} (Fin 2)) ⟶ nerve (ULift.{u} (Fin 2)),
        ∀ T, monadEndofunctor (nerve (ULift.{u} (Fin 2))) T ≠ f := by
  let L := ULift.{u} (Fin 2)
  let _ : OrderTop L := { top := ⟨1⟩, le_top := fun a => Fin.le_last a.down }
  have hne : ∀ {x y : Fin 2}, point L ⟨x⟩ = point L ⟨y⟩ → x = y := fun h =>
    congrArg (fun s : ComposableArrows L 0 => (s.obj 0).down) h
  refine ⟨⟨topMonad L, fun h => ?_, fun M hM => ?_⟩, SSet.const (point L ⟨0⟩),
    monadEndofunctor_ne_const L ⟨0⟩ ⟨1⟩ fun h => absurd (show (1 : Fin 2) ≤ 0 from h) (by decide)⟩
  · rw [monadEndofunctor_topMonad] at h
    exact absurd (hne (congr($(NatTrans.congr_app h (op ⦋0⦌)) (point L ⟨0⟩)))).symm (by decide)
  · exact absurd (hne ((monadModulesForget_topMonad L M).symm.trans hM)) (by decide)

/-- The unit is a morphism of monads from the identity: on the nerve of the two-element order it ends
at a monad that moves the lesser element to the greater one. -/
theorem exists_edge_from_identity :
    ∃ T T' : (monads (nerve (ULift.{u} (Fin 2)))) _⦋0⦌,
      (monadEndofunctor _ T).app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up.{u} (0 : Fin 2))) =
        ComposableArrows.mk₀ (ULift.up.{u} (0 : Fin 2)) ∧
      (monadEndofunctor _ T').app (op ⦋0⦌) (ComposableArrows.mk₀ (ULift.up.{u} (0 : Fin 2))) =
        ComposableArrows.mk₀ (ULift.up.{u} (1 : Fin 2)) ∧
      Nonempty (Edge T T') := by
  let L := ULift.{u} (Fin 2)
  let _ : OrderTop L := { top := ⟨1⟩, le_top := fun a => Fin.le_last a.down }
  refine ⟨idMonad (nerve L), topMonad L, ?_, ?_, nonempty_edge_idMonad_topMonad L⟩
  · rw [monadEndofunctor_idMonad]
    rfl
  · rw [monadEndofunctor_topMonad]
    exact const_app_zero _ _

/-! ### Monads and adjunctions -/

/-- An adjunction `F ⊣ G` gives a monad whose endofunctor is `F` followed by `G`, and the source of
`G` maps to its modules over `G`. -/
theorem exists_monad_of_adjunction {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (a : InfinityCat.Adjunction F G) :
    ∃ (T : (monads C.obj) _⦋0⦌) (K : D.obj ⟶ monadModules C.obj T),
      monadEndofunctor C.obj T = F.hom ≫ G.hom ∧ K ≫ monadModulesForget C.obj T = G.hom :=
  ⟨a.monad, a.comparison, a.monadEndofunctor_monad, a.comparison_forget⟩

/-- Over every monad there are free modules: the forgetful functor has a left adjoint, followed by
which it is the endofunctor of the monad. -/
theorem exists_free {C : SSet.QCat.{u}} (T : (monads C.obj) _⦋0⦌) :
    ∃ (hM : Quasicategory (monadModules C.obj T)) (free : C ⟶ ⟨monadModules C.obj T, hM⟩),
      Nonempty (InfinityCat.Adjunction free
        (ObjectProperty.homMk (monadModulesForget C.obj T) : _ ⟶ C)) ∧
      AreNaturallyEquivalent (free.hom ≫ monadModulesForget C.obj T)
        (monadEndofunctor C.obj T) :=
  have := C.property
  ⟨OrdinaryMonads.quasicategory_monadModules T, Monadicity.exists_freeAdjunction _
    (Monadicity.exists_freeModule T)⟩

/-- A morphism of modules is invertible as soon as the morphism of objects is. -/
theorem isConservative_forget (C : SSet.{u}) [Quasicategory C] (T : (monads C) _⦋0⦌) :
    IsConservative (monadModulesForget C T) :=
  Monadicity.isConservative_monadModulesForget C T

/-! ### Monads on the nerve of a category -/

/-- The endofunctors of a category that underlie monads on its nerve are those that underlie
ordinary monads. -/
theorem exists_monad_iff {C : Type u} [SmallCategory C] (F : C ⥤ C) :
    (∃ T : (monads (nerve C)) _⦋0⦌, monadEndofunctor (nerve C) T = nerveMap F) ↔
      ∃ T : CategoryTheory.Monad C, T.toFunctor = F :=
  OrdinaryMonads.exists_monadEndofunctor_iff F

/-- The algebras of an ordinary monad are modules over a monad on the nerve, on the same objects,
and every module over it is an algebra. -/
theorem exists_algebras {C : Type u} [SmallCategory C] (T : CategoryTheory.Monad C) :
    ∃ (T' : (monads (nerve C)) _⦋0⦌) (K : nerve T.Algebra ⟶ monadModules (nerve C) T')
      (L : monadModules (nerve C) T' ⟶ nerve T.Algebra),
      monadEndofunctor (nerve C) T' = nerveMap T.toFunctor ∧
        K ≫ monadModulesForget (nerve C) T' = nerveMap T.forget ∧
        L ≫ nerveMap T.forget = monadModulesForget (nerve C) T' ∧ K ≫ L = 𝟙 _ := by
  obtain ⟨L, hL, hKL⟩ := OrdinaryMonads.exists_toAlgebras T
  exact ⟨_, OrdinaryMonads.nerveAlgebras T, L, OrdinaryMonads.monadEndofunctor_nerveMonad T,
    OrdinaryMonads.nerveAlgebras_forget T, hL, hKL⟩

/-- A type with a point, as an algebra of the monad that adjoins a point. -/
def pointedAlgebra (X : Type) (x : X) : (ofTypeMonad Option).Algebra where
  A := X
  a := ↾fun o : Option X => o.getD x
  unit := rfl
  assoc := by
    ext o
    rcases o with _ | _ | _ <;> rfl

/-- **The monad that adjoins a point** to a type is not idempotent; a type underlies a module over
it exactly when it has a point. -/
theorem exists_maybeMonad :
    ∃ T : (monads (nerve Type)) _⦋0⦌,
      (∀ X : Type, (monadEndofunctor (nerve Type) T).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
        ComposableArrows.mk₀ (Option X)) ∧
      ∀ X : Type, (∃ m : (monadModules (nerve Type) T) _⦋0⦌,
        (monadModulesForget (nerve Type) T).app _ m = ComposableArrows.mk₀ X) ↔ Nonempty X := by
  let T := OrdinaryMonads.nerveMonad.{0, 1} (ofTypeMonad Option)
  obtain ⟨L, hL, -⟩ := OrdinaryMonads.exists_toAlgebras.{0, 1} (ofTypeMonad Option)
  refine ⟨T, fun X => ?_, fun X => ⟨?_, fun ⟨x⟩ => ?_⟩⟩
  · rw [OrdinaryMonads.monadEndofunctor_nerveMonad]
    exact nerveEquiv.injective rfl
  · rintro ⟨m, hm⟩
    have h : (nerveEquiv (L.app _ m)).A = X := congrArg nerveEquiv
      ((congrArg (fun φ : monadModules (nerve Type) T ⟶ nerve Type => φ.app _ m) hL).trans hm)
    exact ⟨cast h ((nerveEquiv (L.app _ m)).a (none : Option _))⟩
  · refine ⟨(OrdinaryMonads.nerveAlgebras _).app (op ⦋0⦌) (nerveEquiv.symm (pointedAlgebra X x)), ?_⟩
    refine (congrArg (fun φ : nerve (ofTypeMonad Option).Algebra ⟶ nerve Type =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm (pointedAlgebra X x)))
        (OrdinaryMonads.nerveAlgebras_forget _)).trans ?_
    exact nerveEquiv.injective rfl

/-- A monotone map of a partial order underlies a monad exactly when it is a closure operator. -/
theorem exists_monad_order_iff {P : Type u} [PartialOrder P] (f : P →o P) :
    (∃ T : (monads (nerve P)) _⦋0⦌, monadEndofunctor (nerve P) T = nerveMap f.monotone.functor) ↔
      (∀ x, x ≤ f x) ∧ ∀ x, f (f x) = f x :=
  OrdinaryMonads.exists_monad_order_iff f

/-- Over a monad on the nerve of a partial order exactly the closed elements carry modules. -/
theorem exists_module_iff {P : Type u} [PartialOrder P] (T : (monads (nerve P)) _⦋0⦌)
    (x : (nerve P) _⦋0⦌) :
    (∃ M : (monadModules (nerve P) T) _⦋0⦌, (monadModulesForget (nerve P) T).app _ M = x) ↔
      (monadEndofunctor (nerve P) T).app _ x = x :=
  OrdinaryMonads.exists_module_iff T x

/-- On the natural numbers the successor lies above the identity but underlies no monad. -/
theorem successor_no_monad (T : (monads (nerve ℕ)) _⦋0⦌) :
    monadEndofunctor (nerve ℕ) T ≠
      nerveMap (Monotone.functor (f := Nat.succ) fun _ _ => Nat.succ_le_succ) := fun h =>
  absurd (((exists_monad_order_iff ⟨Nat.succ, fun _ _ => Nat.succ_le_succ⟩).1 ⟨T, h⟩).2 0)
    (by decide)

end

end MonadSanity

end InfinityCat
