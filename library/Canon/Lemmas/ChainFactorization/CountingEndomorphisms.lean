import Canon.Lemmas.ChainFactorization.CountingCentre
import Canon.Lemmas.ChainFactorization.SelfEndomorphisms
import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Centralizers in an ordered commutative monoid

In an ordered commutative monoid with addition as tensor product an object that acts on an algebra
`A` is added to the values of `A`.  In the natural numbers `z + a ≤ a` forces `z = 0`, so that only
the unit acts.  Where only the unit acts, it is the endomorphism object of `A` as a module over
itself.

## Main results

* `ChainFactorization.onlyUnitActs_of_edge`, `ChainFactorization.onlyUnitActs_nat`: cases in which
  only the unit acts.
* `ChainFactorization.sumValue_selfActions`: the values of an action on `A`.
* `ChainFactorization.isModuleCentralizer_sumFam_iff`: the centralizer of the identity of `A`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

namespace ChainFactorization

variable {L : Type} [AddCommMonoid L]

/-- A push-forward at a point with one preimage. -/
theorem push_eq_of_forall {m k : ℕ} (α : Fin m → Option (Fin k)) (x : Fin m → L) {b : Fin k}
    {c : Fin m} (hc : ∀ c', α c' = some b ↔ c' = c) : SumFam.push α x b = x c :=
  (Finset.sum_eq_single c (fun c' _ h => if_neg fun e => h ((hc c').1 e))
    fun h => absurd (Finset.mem_univ _) h).trans (if_pos ((hc c).2 rfl))

/-- The push-forward along a smash product with an identity is a push-forward in one variable. -/
theorem push_smash_id {B B' D : FinPtd.{0}} (φ : B ⟶ B') (F : ℕ → L) (b : Fin B'.card)
    (a : Fin D.card) :
    SumFam.push (FinPtd.smash.{0}.map ((φ, 𝟙 D) : (B, D) ⟶ (B', D)) : Fin _ → Option (Fin _))
        (fun z => F z) (finProdFinEquiv (b, a)) =
      SumFam.push φ (fun c => F (finProdFinEquiv (c, a))) b := by
  unfold SumFam.push
  change ∑ z : Fin (B.card * D.card), _ = _
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => (Finset.sum_eq_single a (fun a' _ h => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  · exact if_neg fun e => h (Option.some_injective _
      ((smash_map_eq_some_iff φ (𝟙 D) c a' b a).1 e).2)
  · exact if_congr ((smash_map_eq_some_iff φ (𝟙 D) c a b a).trans (and_iff_left rfl)) rfl rfl

variable [PartialOrder L] [IsOrderedAddMonoid L]

/-- Two families with the same number of members and the same members are equal. -/
theorem ext_sumValue {x y : (nerve (SumFam L)) _⦋0⦌} {n : ℕ}
    (hx : (nerveEquiv x).card = n) (hy : (nerveEquiv y).card = n)
    (h : ∀ j : Fin n, sumValue x j = sumValue y j) : x = y := by
  refine nerveEquiv.injective ?_
  have gen : ∀ (P Q : SumFam L) (_ : P.card = n) (_ : Q.card = n),
      (∀ j : Fin n, sumValue (ComposableArrows.mk₀ P) j = sumValue (ComposableArrows.mk₀ Q) j) →
        P = Q := by
    rintro ⟨k, x⟩ ⟨_, y⟩ rfl rfl h
    exact congrArg (SumFam.mk _) (funext fun j =>
      (dif_pos j.2).symm.trans ((h j).trans (dif_pos j.2)))
  exact gen _ _ hx hy h

/-- The weighted values of a family. -/
theorem sumValue_countTensorMap (P : (nerve ModuleFamily.{0}) _⦋0⦌) (y : (nerve (SumFam L)) _⦋0⦌)
    {n : ℕ} (hn : (nerveEquiv y).card = n) (c : Fin (nerveEquiv P).card) (a : Fin n) :
    sumValue (countTensorMap.app _ (P, y)) (finProdFinEquiv (c, a)) =
      ModuleFamily.markedCount (nerveEquiv P) c • sumValue y a := by
  subst hn
  refine (dif_pos (finProdFinEquiv (c, a)).2).trans ?_
  rw [show sumValue y a = _ from dif_pos a.2]
  change ModuleFamily.markedCount _ (finProdFinEquiv.symm (finProdFinEquiv (c, a))).1 •
    (nerveEquiv y).mem (finProdFinEquiv.symm (finProdFinEquiv (c, a))).2 = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- An edge from a family of zeros to a family of zeros is coCartesian. -/
theorem isCoCartesianEdge_of_forall_eq_zero (e : (nerve (SumFam L)) _⦋1⦌) {m n : ℕ}
    (hm : (nerveEquiv ((nerve (SumFam L)).δ 1 e)).card = m)
    (h₁ : ∀ x : Fin m, sumValue ((nerve (SumFam L)).δ 1 e) x = 0)
    (hn : (nerveEquiv ((nerve (SumFam L)).δ 0 e)).card = n)
    (h₀ : ∀ y : Fin n, sumValue ((nerve (SumFam L)).δ 0 e) y = 0) :
    IsCoCartesianEdge (SumFam.proj L) e := by
  subst hm hn
  obtain ⟨P, Q, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (SumFam.isCoCartesianEdge_iff g).2 fun y =>
    le_of_eq (((dif_pos y.2).symm.trans (h₀ y)).trans (Finset.sum_eq_zero fun x _ => ?_).symm)
  exact ite_eq_right_iff.2 fun _ => (dif_pos x.2).symm.trans (h₁ x)

/-- The weighted values of families that are carried along an edge are carried along. -/
theorem isCoCartesianEdge_countTensorMap (e : (nerve ModuleFamily.{0}) _⦋1⦌)
    (e' : (nerve (SumFam L)) _⦋1⦌) (he' : IsCoCartesianEdge (SumFam.proj L) e') :
    IsCoCartesianEdge (SumFam.proj L) (countTensorMap.app _ (e, e')) := by
  let B : (FunTensor (SumFam.proj L) (SumFam.proj L) : SSet.{0}) _⦋0⦌ :=
    ⟨homVertexEquiv _ _ (𝟙 _), (vertex_mem_fibre_iff _ _ _).2 rfl,
      (vertex_mem_fullSubcomplex_iff _).2 ⟨rfl, fun _ h => h⟩⟩
  exact isCoCartesianEdge_countMap B e e' he'

/-- Along a morphism of families the values of an action add up to at most those at the target,
and exactly to them where the morphism goes to a coCartesian edge. -/
theorem sumValue_along {E : SSet.{0}} {p' : E ⟶ NFin.{0}}
    {F : (pointedModules.{0} : SSet.{0}) ⊗ E ⟶ nerve (SumFam L)}
    (hF : F ≫ SumFam.proj L = smashProj pointedModules.proj p')
    {w w' : (pointedModules.{0} : SSet.{0}) _⦋0⦌} (f : nerveEquiv w.1.1 ⟶ nerveEquiv w'.1.1)
    (l : E _⦋0⦌) (b : Fin (nerveEquiv w'.1.1).card) (a : Fin (baseSet p' l).card) :
    SumFam.push f.1.2 (fun c => sumValue (F.app (op ⦋0⦌) (w, l)) (finProdFinEquiv (c, a))) b ≤
        sumValue (F.app (op ⦋0⦌) (w', l)) (finProdFinEquiv (b, a)) ∧
      ((∀ e : (pointedModules.{0} : SSet.{0}) _⦋1⦌, e.1.1 = ComposableArrows.mk₁ f →
        IsCoCartesianEdge (SumFam.proj L) (F.app (op ⦋1⦌) (e, E.σ 0 l))) →
        sumValue (F.app (op ⦋0⦌) (w', l)) (finProdFinEquiv (b, a)) =
          SumFam.push f.1.2
            (fun c => sumValue (F.app (op ⦋0⦌) (w, l)) (finProdFinEquiv (c, a))) b) := by
  obtain ⟨e, he₁, he₀, he⟩ := pointedModules.exists_edge w w' f
  have hφ : pointedModules.proj.app _ e =
      ComposableArrows.mk₁ (ModuleFamily.indexFunctor.map f) :=
    (congrArg (moduleEnvelope.app _) he).trans (nerveMap_app_mk₁ ModuleFamily.indexFunctor f)
  have hidx : (smashProj pointedModules.proj p').app (op ⦋1⦌) (e, E.σ 0 l) =
      ComposableArrows.mk₁ (FinPtd.smash.{0}.map ((f.1.2, 𝟙 (baseSet p' l)) :
        (FinPtd.of (nerveEquiv w.1.1).card, baseSet p' l) ⟶
          (FinPtd.of (nerveEquiv w'.1.1).card, baseSet p' l))) := by
    change Functor.prod' (pointedModules.proj.app _ e) (p'.app _ (E.σ 0 l)) ⋙ FinPtd.smash = _
    rw [hφ, app_σ_zero]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨h₁, h₂⟩ := sumValue_edge F hF (e, E.σ 0 l) _ hidx (finProdFinEquiv (b, a))
  have e₁ : ((pointedModules.{0} : SSet.{0}) ⊗ E).δ 1 (e, E.σ 0 l) = (w, l) :=
    Prod.ext he₁ (δ_comp_σ_succ_apply (i := 0) l)
  have e₀ : ((pointedModules.{0} : SSet.{0}) ⊗ E).δ 0 (e, E.σ 0 l) = (w', l) :=
    Prod.ext he₀ (δ_comp_σ_self_apply (i := 0) l)
  rw [e₁, e₀] at h₁ h₂
  have hs := push_smash_id (B := FinPtd.of (nerveEquiv w.1.1).card)
    (B' := FinPtd.of (nerveEquiv w'.1.1).card) (D := baseSet p' l) f.1.2
    (sumValue (F.app (op ⦋0⦌) (w, l))) b a
  exact ⟨hs.symm.trans_le h₁, fun h => (h₂ (h e he)).trans hs⟩

/-- A member of an object of `pointedModules` projects to its colour by an inert morphism. -/
theorem pointedModules.exists_keep (w : (pointedModules.{0} : SSet.{0}) _⦋0⦌)
    (c : Fin (nerveEquiv w.1.1).card) :
    ∃ w' : (pointedModules.{0} : SSet.{0}) _⦋0⦌,
      (w' = pointedModules.module ∨ w' = pointedModules.algebra) ∧
      ∃ (f : nerveEquiv w.1.1 ⟶ nerveEquiv w'.1.1) (b : Fin (nerveEquiv w'.1.1).card),
        IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f) ∧
          ∀ c', f.1.2 c' = some b ↔ c' = c := by
  classical
  let Y : ModuleFamily.{0} := nerveEquiv w.1.1
  have hY : Function.Bijective Y.index := (vertex_mem_fullSubcomplex_iff _).1 w.1.2
  obtain ⟨i, rfl⟩ := hY.2 c
  let f : Y ⟶ ModuleFamily.colour Y i :=
    ⟨((ModuleFamily.keep Y i).1.1, fun c => if c = Y.index i then some (0 : Fin 1) else none),
      fun k => by
        change (if Y.index k = Y.index i then some (0 : Fin 1) else none) =
          (if k = i then some (0 : Fin 1) else none).map _
        simp only [hY.1.eq_iff]
        split_ifs <;> rfl⟩
  have key : ∃ (g : Y ⟶ ModuleFamily.colour Y i) (b : Fin (ModuleFamily.colour Y i).card),
      IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ g) ∧
        ∀ c', g.1.2 c' = some b ↔ c' = Y.index i := by
    refine ⟨f, (0 : Fin 1), ModuleFamily.isCoCartesianEdge_of_fibre_singleton f (fun _ => i)
      fun _ => rfl, fun c' => ?_⟩
    change (if c' = Y.index i then some (0 : Fin 1) else none) = some (0 : Fin 1) ↔ _
    split_ifs with h <;> simp [h]
  rcases ModuleFamily.colour_eq_or Y i with e | e <;> rw [e] at key
  · exact ⟨pointedModules.module, Or.inl rfl, key⟩
  · exact ⟨pointedModules.algebra, Or.inr rfl, key⟩

section Endomorphisms

variable {O : SSet.{0}} {p : O ⟶ NFin.{0}} {A : O ⟶ nerve (SumFam L)} {X : O _⦋0⦌}

/-- An action lies over the smash product. -/
theorem selfActions_comp_proj (v : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌) :
    (homVertexEquiv _ _).symm v.1 ≫ SumFam.proj L =
      smashProj pointedModules.proj (altSlice.forget _ ≫ p) := by
  refine (homVertexEquiv _ _).injective (Eq.trans ?_ ((vertex_mem_fibre_iff _ _ _).1 v.2.1.1))
  exact congrArg (fun φ => φ) (by
    conv_rhs => rw [← (homVertexEquiv _ _).apply_symm_apply v.1]
    rfl)

/-- At the module colour an action takes the values of `A`. -/
theorem sumValue_module (v : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌) (l)
    (a : Fin (baseSet (altSlice.forget _ ≫ p) l).card) :
    sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (pointedModules.module, l))
        (finProdFinEquiv ((0 : Fin 1), a)) =
      sumValue (A.app _ ((altSlice.forget _).app _ l)) a := by
  have h := (congrArg (homVertexEquiv _ _).symm ((vertex_mem_fibre_iff _ _ _).1 v.2.2)).trans
    (Equiv.symm_apply_apply _ _)
  have h' := congrArg (fun f => f.app (op ⦋0⦌) l)
    ((homVertexEquiv_symm_pre_app (lift (SSet.const pointedModules.module) (𝟙 _)) v.1).symm.trans h)
  exact congrArg₂ sumValue h' (by simp [finProdFinEquiv])

variable [Quasicategory O]

/-- An action is additive along inert morphisms of families. -/
theorem sumValue_inert (v : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌)
    {w w' : (pointedModules.{0} : SSet.{0}) _⦋0⦌} (f : nerveEquiv w.1.1 ⟶ nerveEquiv w'.1.1)
    (hf : IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f)) (l)
    (b : Fin (nerveEquiv w'.1.1).card) (a : Fin (baseSet (altSlice.forget _ ≫ p) l).card)
    {c : Fin (nerveEquiv w.1.1).card} (hc : ∀ c', f.1.2 c' = some b ↔ c' = c) :
    sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (w', l)) (finProdFinEquiv (b, a)) =
      sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (w, l)) (finProdFinEquiv (c, a)) := by
  refine ((sumValue_along (selfActions_comp_proj v) f l b a).2 fun e he => ?_).trans ?_
  · refine (((vertex_mem_fullSubcomplex_iff _).1 v.2.1.2).1 e _
      ((FieldTheoryResults.DefectTriple.isInertEdgeOver_moduleOperad_iff _).2 (he ▸ hf)) ?_).2
    rw [σ_naturality_apply]
    exact isInertEdgeOver_σ_zero p _
  · exact push_eq_of_forall f.1.2 _ hc

/-- A member of an object of `pointedModules` has one marked point or none.  Accordingly an action
takes there the value of `A` or its own value at the algebra colour. -/
theorem sumValue_eq_or (v : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌)
    (w : (pointedModules.{0} : SSet.{0}) _⦋0⦌) (l) (c : Fin (nerveEquiv w.1.1).card)
    (a : Fin (baseSet (altSlice.forget _ ≫ p) l).card) :
    (ModuleFamily.markedCount (nerveEquiv w.1.1) c = 1 ∧
      sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (w, l)) (finProdFinEquiv (c, a)) =
        sumValue (A.app _ ((altSlice.forget _).app _ l)) a) ∨
    (ModuleFamily.markedCount (nerveEquiv w.1.1) c = 0 ∧
      sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (w, l)) (finProdFinEquiv (c, a)) =
        sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (pointedModules.algebra, l))
          (finProdFinEquiv ((0 : Fin 1), a))) := by
  obtain ⟨w', hw', f, b, hf, hc⟩ := pointedModules.exists_keep w c
  have h₁ := sumValue_inert v f hf l b a hc
  have h₂ := (push_eq_of_forall f.1.2 _ hc).symm.trans (ModuleFamily.sum_markedCount f b)
  rcases hw' with rfl | rfl <;> obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  · exact Or.inl ⟨h₂.trans ModuleFamily.markedCount_module, h₁.symm.trans (sumValue_module v l a)⟩
  · refine Or.inr ⟨h₂.trans ?_, h₁.symm⟩
    exact (Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun _ h => h.1)

omit [Quasicategory O] in
/-- At the algebra colour an action is not negative: the unit goes there. -/
theorem sumValue_algebra_nonneg (v : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌) (l)
    (a : Fin (baseSet (altSlice.forget _ ≫ p) l).card) :
    0 ≤ sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (pointedModules.algebra, l))
      (finProdFinEquiv ((0 : Fin 1), a)) := by
  let f : ModuleFamily.algebra.{0} ⟶ ModuleFamily.algebra :=
    ⟨(⟨(fun _ => none, fun _ => []), fun _ => List.nodup_nil, fun _ _ =>
      iff_of_false List.not_mem_nil (Option.some_ne_none _).symm, fun _ h => h.elim,
        fun _ h => h.elim⟩, fun _ => none), fun _ => rfl⟩
  exact (Finset.sum_eq_zero fun _ _ => if_neg (Option.some_ne_none _).symm).symm.trans_le
    (sumValue_along (selfActions_comp_proj v) (w := pointedModules.algebra)
      (w' := pointedModules.algebra) f l (0 : Fin 1) a).1

/-- The value of an action at the algebra colour is added to the values of `A`. -/
theorem sumValue_algebra_add_le (v : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌) (l)
    (a : Fin (baseSet (altSlice.forget _ ≫ p) l).card) :
    sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (pointedModules.algebra, l))
        (finProdFinEquiv ((0 : Fin 1), a)) + sumValue (A.app _ ((altSlice.forget _).app _ l)) a ≤
      sumValue (A.app _ ((altSlice.forget _).app _ l)) a := by
  have n₀ : ModuleFamily.markedCount ModuleFamily.actingPair.{0} (0 : Fin 2) = 0 :=
    (Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem
      fun (i : Fin 2) (h : i = 1 ∧ i = 0) => absurd (h.1.symm.trans h.2) (by decide))
  have n₁ : ModuleFamily.markedCount ModuleFamily.actingPair.{0} (1 : Fin 2) = 1 :=
    Set.ncard_eq_one.2 ⟨(1 : Fin 2), Set.ext fun (i : Fin 2) => (and_self_iff : i = 1 ∧ i = 1 ↔ _)⟩
  obtain ⟨-, h₀⟩ := (sumValue_eq_or v pointedModules.pair l (0 : Fin 2) a).resolve_left
    fun h => absurd (n₀.symm.trans h.1) (by decide)
  obtain ⟨-, h₁⟩ := (sumValue_eq_or v pointedModules.pair l (1 : Fin 2) a).resolve_right
    fun h => absurd (n₁.symm.trans h.1) (by decide)
  refine (congrArg₂ (· + ·) h₀ h₁).symm.trans_le ?_
  refine (Fin.sum_univ_two fun c : Fin 2 => sumValue (((homVertexEquiv _ _).symm v.1).app
    (op ⦋0⦌) (pointedModules.pair, l)) (finProdFinEquiv (c, a))).symm.trans_le ?_
  exact (sumValue_along (selfActions_comp_proj v) (w := pointedModules.pair)
    (w' := pointedModules.module) (ModuleFamily.regroup ModuleFamily.actingPair
      (fun _ => (0 : Fin 1)) ≫ ModuleFamily.act) l (0 : Fin 1) a).1.trans_eq (sumValue_module v l a)

omit [Quasicategory O] in
/-- At the algebra colour an action is carried along the arrows out of `X`. -/
theorem sumValue_algebra_edge (v : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌)
    (t : (altSlice (SSet.const X : (Δ[0] : SSet.{0}) ⟶ O)) _⦋1⦌) {B B' : FinPtd.{0}} (ψ : B ⟶ B')
    (hψ : (altSlice.forget _ ≫ p).app _ t = ComposableArrows.mk₁ ψ) (b : Fin B'.card) :
    sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌)
        (pointedModules.algebra, (altSlice _).δ 0 t)) (finProdFinEquiv ((0 : Fin 1), b)) =
      SumFam.push ψ (fun a => sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌)
        (pointedModules.algebra, (altSlice _).δ 1 t)) (finProdFinEquiv ((0 : Fin 1), a))) b := by
  have hidx : (smashProj pointedModules.proj (altSlice.forget _ ≫ p)).app (op ⦋1⦌)
      ((pointedModules : SSet.{0}).σ 0 pointedModules.algebra, t) =
        ComposableArrows.mk₁ (FinPtd.smash.{0}.map ((𝟙 (FinPtd.of 1), ψ) :
          (FinPtd.of 1, B) ⟶ (FinPtd.of 1, B'))) := by
    change Functor.prod' (pointedModules.proj.app (op ⦋1⦌) ((pointedModules : SSet.{0}).σ 0
      pointedModules.algebra)) ((altSlice.forget _ ≫ p).app _ t) ⋙ _ = _
    rw [hψ, app_σ_zero]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h := (sumValue_edge _ (selfActions_comp_proj v)
    ((pointedModules : SSet.{0}).σ 0 pointedModules.algebra, t) _ hidx
      (finProdFinEquiv ((0 : Fin 1), b))).2
        (((vertex_mem_fullSubcomplex_iff _).1 v.2.1.2).2 pointedModules.algebra rfl t)
  let F := (homVertexEquiv _ _).symm v.1
  let y (a : Fin B.card) : L := sumValue (F.app (op ⦋0⦌) (pointedModules.algebra,
    (altSlice _).δ 1 t)) (finProdFinEquiv ((0 : Fin 1), a))
  have e₀ : ((pointedModules : SSet.{0}) ⊗ altSlice _).δ 0
      ((pointedModules : SSet.{0}).σ 0 pointedModules.algebra, t) =
        (pointedModules.algebra, (altSlice _).δ 0 t) :=
    congrArg (·, _) (δ_comp_σ_self_apply (S := (pointedModules : SSet.{0})) (i := 0) _)
  have e₁ : ((pointedModules : SSet.{0}) ⊗ altSlice _).δ 1
      ((pointedModules : SSet.{0}).σ 0 pointedModules.algebra, t) =
        (pointedModules.algebra, (altSlice _).δ 1 t) :=
    congrArg (·, _) (δ_comp_σ_succ_apply (S := (pointedModules : SSet.{0})) (i := 0) _)
  rw [e₀, e₁] at h
  have hy (z : Fin (1 * B.card)) : sumValue (F.app (op ⦋0⦌) (pointedModules.algebra,
      (altSlice _).δ 1 t)) z = 1 • y (finProdFinEquiv.symm z).2 := by
    obtain ⟨⟨c, a⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain rfl : c = 0 := Subsingleton.elim _ _
    rw [one_nsmul, Equiv.symm_apply_apply]
  refine h.trans ((congrArg (fun f => SumFam.push _ f _) (funext hy)).trans
    ((push_smash (some : Fin 1 → Option (Fin 1)) ψ (fun _ => 1) y 0 b).trans ?_))
  exact (congrArg (· • _) (congrFun (SumFam.push_some _) 0)).trans (one_nsmul _)

variable (p A X) in
omit [Quasicategory O] in
/-- Only the unit acts on `A`: at the algebra colour the actions are zero. -/
abbrev OnlyUnitActs : Prop :=
  ∀ (v : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌) (l)
    (a : Fin (baseSet (altSlice.forget _ ≫ p) l).card),
    sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (pointedModules.algebra, l))
      (finProdFinEquiv ((0 : Fin 1), a)) = 0

/-- Only the unit acts on `A` if only the unit acts on its values at the target of an arrow out of
`X` that lies over an identity. -/
theorem onlyUnitActs_of_edge {Y : O _⦋0⦌} (e : Edge X Y)
    (he : p.app _ e.edge = (NFin.{0}).σ 0 (p.app _ X)) (h : ∀ (a : ℕ) (z : L), 0 ≤ z →
      z + sumValue (A.app _ Y) a ≤ sumValue (A.app _ Y) a → z = 0) : OnlyUnitActs p A X := by
  intro v l a
  obtain ⟨t, ht, het⟩ := (altSlice.leftFibrations_forget
    (SSet.const X : (Δ[0] : SSet.{0}) ⟶ O)).exists_lift_edge (identityArrow X) e.edge
      (e.src_eq.trans (SSet.yonedaEquiv_const X).symm)
  have hY : (altSlice.forget _).app _ ((altSlice _).δ 0 t) = Y :=
    (δ_naturality_apply (altSlice.forget _) 0 t).trans ((congrArg (O.δ 0) het).trans e.tgt_eq)
  have start {B : FinPtd.{0}} (hB : (altSlice.forget _ ≫ p).app _ t = ComposableArrows.mk₁ (𝟙 B))
      (b : Fin B.card) : sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌)
        (pointedModules.algebra, (altSlice _).δ 1 t)) (finProdFinEquiv ((0 : Fin 1), b)) = 0 := by
    have hb := (sumValue_algebra_edge v t (𝟙 B) hB b).trans (congrFun (SumFam.push_some _) b)
    obtain rfl := (baseSet_δ t hB).2
    refine hb.symm.trans (h b _ (sumValue_algebra_nonneg v _ b) ?_)
    exact (congrArg (fun y => _ + sumValue (A.app _ y) b ≤ sumValue (A.app _ y) b) hY).mp
      (sumValue_algebra_add_le v _ b)
  have hB : (altSlice.forget _ ≫ p).app _ t = ComposableArrows.mk₁ (𝟙 (baseSet p X)) :=
    (congrArg (p.app _) het).trans (he.trans ((σ_naturality_apply p 0 X).symm.trans
      (app_σ_zero p X)))
  obtain ⟨t', ht', rfl⟩ : ∃ t', (altSlice (SSet.const X : (Δ[0] : SSet.{0}) ⟶ O)).δ 1 t' =
      identityArrow X ∧ (altSlice (SSet.const X : (Δ[0] : SSet.{0}) ⟶ O)).δ 0 t' = l := by
    obtain ⟨t'⟩ := (show IsStronglyInitial (identityArrow X) from
      HomInitial.isStronglyInitial_identity X).nonempty_edge l
    exact ⟨t'.edge, t'.src_eq, t'.tgt_eq⟩
  obtain ⟨B, B', ψ, hψ⟩ := ComposableArrows.mk₁_surjective
    ((altSlice.forget _ ≫ p).app _ t' : ComposableArrows FinPtd.{0} 1)
  obtain rfl : baseSet p X = B := (baseSet_δ t hB).1.symm.trans
    ((congrArg (baseSet _) (ht.trans ht'.symm)).trans (baseSet_δ t' hψ).1)
  obtain rfl := (baseSet_δ t' hψ).2
  refine (sumValue_algebra_edge v t' ψ hψ a).trans (Finset.sum_eq_zero fun b _ => ?_)
  rw [ht', ← ht]
  exact ite_eq_right_iff.2 fun _ => start hB b

/-- In the natural numbers only the unit acts. -/
theorem onlyUnitActs_nat {A : O ⟶ nerve (SumFam ℕ)} : OnlyUnitActs p A X := fun v l a =>
  Nat.le_zero.1 (Nat.le_of_add_le_add_right ((sumValue_algebra_add_le v l a).trans_eq
    (zero_add _).symm))

/-- **The actions on `A`**: at a member the number of its marked points times the value of `A`. -/
theorem sumValue_selfActions (hz : OnlyUnitActs p A X)
    (v : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌)
    (w : (pointedModules.{0} : SSet.{0}) _⦋0⦌) (l) (c : Fin (nerveEquiv w.1.1).card)
    (a : Fin (baseSet (altSlice.forget _ ≫ p) l).card) :
    sumValue (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (w, l)) (finProdFinEquiv (c, a)) =
      ModuleFamily.markedCount (nerveEquiv w.1.1) c •
        sumValue (A.app _ ((altSlice.forget _).app _ l)) a := by
  rcases sumValue_eq_or v w l c a with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, h', one_nsmul]
  · rw [h, h', hz, zero_nsmul]

omit [Quasicategory O] in
/-- The unit acts on `A`. -/
theorem nonempty_selfActions (hA : IsOperadMap p (SumFam.proj L) A) (X : O _⦋0⦌) :
    Nonempty ((selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌) := by
  let G : (pointedModules.{0} : SSet.{0}) ⊗ altSlice (SSet.const X : (Δ[0] : SSet.{0}) ⟶ O) ⟶
      nerve (SumFam L) :=
    ((pointedModules.ι ≫ moduleOperad.ι) ⊗ₘ (altSlice.forget _ ≫ A)) ≫ countTensorMap
  have hG : G ≫ SumFam.proj L = smashProj pointedModules.proj (altSlice.forget _ ≫ p) := by
    conv_rhs => rw [← hA.1]
    rfl
  refine ⟨⟨homVertexEquiv _ _ G, ⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) hG),
    (vertex_mem_fullSubcomplex_iff _).2 ⟨fun e l he hl => ?_, fun w hw l => ?_⟩⟩, ?_⟩⟩
  · rw [Equiv.symm_apply_apply]
    refine ⟨(congrArg (fun F => NFin.IsInertEdge (F.app _ (e, l))) hG).mpr
      (isInertEdge_smashProj pointedModules.proj (altSlice.forget _ ≫ p) he.1 hl.1), ?_⟩
    exact isCoCartesianEdge_countTensorMap e.1.1 _ (hA.2 _ hl).2
  · rw [Equiv.symm_apply_apply]
    have hδ : (nerve (SumFam L)).δ 0 (G.app _ ((pointedModules : SSet.{0}).σ 0 w, l)) =
        countTensorMap.app _ (w.1.1, (altSlice.forget _ ≫ A).app _
          ((altSlice (SSet.const X : (Δ[0] : SSet.{0}) ⟶ O)).δ 0 l)) :=
      (δ_naturality_apply G 0 _).symm.trans (congrArg (fun x => G.app (op ⦋0⦌) (x, _))
        (δ_comp_σ_self_apply (i := 0) w))
    have hδ' : (nerve (SumFam L)).δ 1 (G.app _ ((pointedModules : SSet.{0}).σ 0 w, l)) =
        countTensorMap.app _ (w.1.1, (altSlice.forget _ ≫ A).app _
          ((altSlice (SSet.const X : (Δ[0] : SSet.{0}) ⟶ O)).δ 1 l)) :=
      (δ_naturality_apply G 1 _).symm.trans (congrArg (fun x => G.app (op ⦋0⦌) (x, _))
        (δ_comp_σ_succ_apply (i := 0) w))
    have key (y) (z : Fin ((nerveEquiv w.1.1).card * (nerveEquiv y).card)) :
        sumValue (countTensorMap.app (op ⦋0⦌) (w.1.1, (y : (nerve (SumFam L)) _⦋0⦌))) z = 0 := by
      obtain ⟨⟨c, a⟩, rfl⟩ := finProdFinEquiv.surjective z
      refine (sumValue_countTensorMap w.1.1 _ rfl c a).trans ?_
      rw [show ModuleFamily.markedCount (nerveEquiv w.1.1) c = 0 from
        (Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun i h =>
          Set.notMem_empty i (hw ▸ h.1)), zero_nsmul]
    refine isCoCartesianEdge_of_forall_eq_zero _ (congrArg (fun x => (nerveEquiv x).card) hδ')
      (fun x => ?_) (congrArg (fun x => (nerveEquiv x).card) hδ) fun y => ?_
    · rw [hδ']
      exact key _ x
    · rw [hδ]
      exact key _ y
  · refine (vertex_mem_fibre_iff _ _ _).2 ((homVertexEquiv _ _).symm.injective ?_)
    refine (homVertexEquiv_symm_pre_app _ _).trans
      (Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm)
    refine (congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ G)).trans ?_
    have hm : lift (SSet.const pointedModules.module) (𝟙 _) ≫ smashProj pointedModules.proj
        (altSlice.forget (SSet.const X : (Δ[0] : SSet.{0}) ⟶ O) ≫ p) = altSlice.forget _ ≫ p := by
      refine Eq.trans ?_ (moduleInclusion_comp_smashProj _)
      ext Δ x
      rfl
    refine NerveOver.hom_ext (SumFam.index L) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hG).trans (hm.trans ?_))) fun l => ext_sumValue (one_mul _) rfl fun j => ?_
    · rw [← hA.1]
      rfl
    · refine Eq.trans ?_ ((sumValue_countTensorMap pointedModules.module.1.1 _ rfl
        (0 : Fin 1) j).trans
          ((congrArg (· • _) ModuleFamily.markedCount_module).trans (one_nsmul _)))
      have h {n : ℕ} (j : Fin n) : (j : ℕ) = finProdFinEquiv ((0 : Fin 1), j) := by
        simp [finProdFinEquiv]
      exact congrArg (sumValue _) (h j)

/-- There is only one action on `A`. -/
theorem eq_of_selfActions (hz : OnlyUnitActs p A X)
    (v z : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌) : v = z := by
  refine Subtype.ext ((homVertexEquiv _ _).symm.injective (NerveOver.hom_ext (SumFam.index L)
    ((selfActions_comp_proj v).trans (selfActions_comp_proj z).symm) ?_))
  rintro ⟨w, l⟩
  have card (u : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌) :
      (nerveEquiv (((homVertexEquiv _ _).symm u.1).app (op ⦋0⦌) (w, l))).card =
        (nerveEquiv w.1.1).card * (baseSet (altSlice.forget _ ≫ p) l).card :=
    congrArg (fun g => ((g.app (op ⦋0⦌) (w, l) : ComposableArrows FinPtd.{0} 0).obj 0).card)
      (selfActions_comp_proj u)
  refine ext_sumValue (card v) (card z) fun j => ?_
  obtain ⟨⟨c, a⟩, rfl⟩ := finProdFinEquiv.surjective j
  exact (sumValue_selfActions hz v w l c a).trans (sumValue_selfActions hz z w l c a).symm

/-- **The centralizer of the identity of an algebra on which only the unit acts** is the unit. -/
theorem isModuleCentralizer_sumFam_iff (hA : IsOperadMap p (SumFam.proj L) A) (X : O _⦋0⦌)
    (hz : OnlyUnitActs p A X) {f : (pointedModules.{0} : SSet.{0}) ⟶ nerve (SumFam L)}
    (hf : f ≫ SumFam.proj L = lift (𝟙 _) (SSet.const X) ≫ smashProj pointedModules.proj p) :
    IsModuleCentralizer p (SumFam.proj L) A X f ↔
      ∀ w (c : Fin (nerveEquiv w.1.1).card) (a : Fin (baseSet p X).card),
        sumValue (f.app _ w) (finProdFinEquiv (c, a)) =
          ModuleFamily.markedCount (nerveEquiv w.1.1) c • sumValue (A.app _ X) a := by
  have hX : (altSlice.forget _).app _ (identityArrow X) = X := SSet.yonedaEquiv_const X
  have val (z : (selfActions p (SumFam.proj L) A X : SSet.{0}) _⦋0⦌) (w)
      (c : Fin (nerveEquiv w.1.1).card) (a : Fin (baseSet p X).card) :
      sumValue ((lift (𝟙 _) (SSet.const (identityArrow X)) ≫ (homVertexEquiv _ _).symm z.1).app _ w)
        (finProdFinEquiv (c, a)) =
          ModuleFamily.markedCount (nerveEquiv w.1.1) c • sumValue (A.app _ X) a := by
    have gen {D : ℕ} (hD : (baseSet (altSlice.forget _ ≫ p) (identityArrow X)).card = D)
        (a : Fin D) : sumValue (((homVertexEquiv _ _).symm z.1).app (op ⦋0⦌) (w, identityArrow X))
          (finProdFinEquiv (c, a)) =
            ModuleFamily.markedCount (nerveEquiv w.1.1) c • sumValue (A.app _ X) a := by
      subst hD
      exact (sumValue_selfActions hz z w _ c a).trans (by rw [hX])
    refine Eq.trans ?_ (gen (congrArg (fun x => (baseSet p x).card) hX) a)
    have hw : (SSet.const (identityArrow X) : (pointedModules.{0} : SSet.{0}) ⟶ _).app
      (op ⦋0⦌) w = identityArrow X := SSet.const_app_vertex _ w
    exact congrArg (fun l => sumValue (((homVertexEquiv _ _).symm z.1).app (op ⦋0⦌) (w, l))
      (finProdFinEquiv (c, a))) hw
  constructor
  · rintro ⟨-, -, z, rfl, -⟩
    exact val z
  · obtain ⟨z⟩ := nonempty_selfActions hA X
    refine fun h => ⟨inferInstance, hA, z, ?_, NerveOver.isHomTerminal_of_forall_eq (SumFam.index L)
      (inf_le_left.trans inf_le_left) z fun v => eq_of_selfActions hz v z⟩
    have hπ : (lift (𝟙 _) (SSet.const (identityArrow X)) ≫ (homVertexEquiv _ _).symm z.1) ≫
        SumFam.proj L = f ≫ SumFam.proj L := by
      have h : lift (𝟙 (pointedModules.{0} : SSet.{0})) (SSet.const (identityArrow X)) ≫
          (_ ◁ altSlice.forget _) = lift (𝟙 _) (SSet.const X) := by
        rw [lift_whiskerLeft, const_comp, hX]
      rw [hf, Category.assoc, selfActions_comp_proj, ← h, Category.assoc]
      rfl
    refine NerveOver.hom_ext (SumFam.index L) hπ fun w => ?_
    have card : (nerveEquiv (f.app (op ⦋0⦌) w)).card =
        (nerveEquiv w.1.1).card * (baseSet p X).card :=
      (congrArg (fun g => ((g.app (op ⦋0⦌) w : ComposableArrows FinPtd.{0} 0).obj 0).card) hf).trans
        (congrArg (fun x => (nerveEquiv w.1.1).card * (baseSet p x).card)
          (SSet.const_app_vertex X w))
    refine ext_sumValue ((congrArg (fun g => ((g.app (op ⦋0⦌) w :
      ComposableArrows FinPtd.{0} 0).obj 0).card) hπ).trans card) card fun j => ?_
    obtain ⟨⟨c, a⟩, rfl⟩ := finProdFinEquiv.surjective j
    exact (val z w c a).trans (h w c a).symm

end Endomorphisms

end ChainFactorization
