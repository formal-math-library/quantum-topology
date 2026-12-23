import Canon.Lemmas.ComplementaryLemmas.Join.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Strictly final vertices

A vertex `t` of a simplicial set `Y` is strictly final if every simplex of `Y`, the empty one
included, has exactly one extension by `t` as a new last vertex. A map to `Y` from the join of a
simplicial set with the boundary of a simplex extends to the join with the whole simplex, if it
sends the last vertex of the simplex to a strictly final vertex.

## Main definitions

* `ComplementaryLemmas.Join.IsStrictlyFinal`: strictly final vertices.

## Main statements

* `ComplementaryLemmas.Join.IsStrictlyFinal.exists_extension`: the extension of maps from joins.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open AugmentedSimplexCategory (inl inr inl' inr')

noncomputable section

namespace ComplementaryLemmas.Join

variable {K L Y : SSet.{u}}

/-- The object `[0]` of `Δ₊`. -/
abbrev pt₀ : AugmentedSimplexCategory := WithInitial.of ⦋0⦌

/-- A vertex `t` is strictly final if every simplex, also the empty one, has exactly one extension
by `t` as a new last vertex. -/
def IsStrictlyFinal (t : Y _⦋0⦌) : Prop :=
  ∀ (r : AugmentedSimplexCategory) (y : (trivAugmentationPresheaf Y).obj (op r)),
    ∃! s : (trivAugmentationPresheaf Y).obj (op (r ⊗ pt₀)),
      (trivAugmentationPresheaf Y).map (inl r pt₀).op s = y ∧
        (trivAugmentationPresheaf Y).map (inr r pt₀).op s = t

/-- The inclusion of `p ⊗ q` in `p ⊗ (q ⊗ [0])`. -/
theorem inl_associator (p q r : AugmentedSimplexCategory) :
    inl (p ⊗ q) r ≫ (α_ p q r).hom = p ◁ inl q r := by
  apply AugmentedSimplexCategory.tensorObj_hom_ext
  · rw [AugmentedSimplexCategory.inl_comp_inl_comp_associator]
    exact ((AugmentedSimplexCategory.inl_comp_tensorHom (𝟙 p) (inl q r)).trans
      (Category.id_comp _)).symm
  · rw [AugmentedSimplexCategory.inr_comp_inl_comp_associator]
    exact (AugmentedSimplexCategory.inr_comp_tensorHom (𝟙 p) (inl q r)).symm

/-- The extension property of a strictly final vertex on the last factor of a triple join. -/
theorem IsStrictlyFinal.existsUnique {t : Y _⦋0⦌} (ht : IsStrictlyFinal t)
    (p q : AugmentedSimplexCategory) (y : (trivAugmentationPresheaf Y).obj (op (p ⊗ q))) :
    ∃! s : (trivAugmentationPresheaf Y).obj (op (p ⊗ (q ⊗ pt₀))),
      (trivAugmentationPresheaf Y).map (p ◁ inl q pt₀).op s = y ∧
        (trivAugmentationPresheaf Y).map (inr q pt₀ ≫ inr p (q ⊗ pt₀)).op s = t := by
  obtain ⟨s, ⟨h₁, h₂⟩, hs⟩ := ht (p ⊗ q) y
  have e {r : AugmentedSimplexCategory} (f : r ⟶ (p ⊗ q) ⊗ pt₀)
      (s : (trivAugmentationPresheaf Y).obj (op (p ⊗ (q ⊗ pt₀)))) :
      (trivAugmentationPresheaf Y).map f.op
        ((trivAugmentationPresheaf Y).map (α_ p q pt₀).hom.op s) =
        (trivAugmentationPresheaf Y).map (f ≫ (α_ p q pt₀).hom).op s := by
    rw [op_comp, Functor.map_comp_apply]
  have hinv : (trivAugmentationPresheaf Y).map (α_ p q pt₀).hom.op
      ((trivAugmentationPresheaf Y).map (α_ p q pt₀).inv.op s) = s := by
    rw [← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id, Functor.map_id_apply]
  have hl := inl_associator p q pt₀
  have hr := AugmentedSimplexCategory.inr_comp_associator p q pt₀
  refine ⟨(trivAugmentationPresheaf Y).map (α_ p q pt₀).inv.op s, ⟨?_, ?_⟩, fun s' hs' ↦ ?_⟩
  · rw [← hl, ← e, hinv, h₁]
  · rw [← hr, ← e, hinv, h₂]
  · rw [← hs ((trivAugmentationPresheaf Y).map (α_ p q pt₀).hom.op s') ⟨?_, ?_⟩,
      ← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id, Functor.map_id_apply]
    · rw [e, hl, hs'.1]
    · rw [e, hr, hs'.2]

/-- The last vertex of the simplex on a join. -/
theorem inr_inr_val (F : join.obj (K, L) ⟶ Y) {p q : AugmentedSimplexCategory}
    (x : (trivAugmentationPresheaf K).obj (op p))
    (y : (trivAugmentationPresheaf L).obj (op (q ⊗ pt₀))) :
    (trivAugmentationPresheaf Y).map (inr q pt₀ ≫ inr p (q ⊗ pt₀)).op (val F x y) =
      val F (p := WithInitial.star) (q := pt₀) (trivAugmentationPt K)
        ((trivAugmentationPresheaf L).map (inr q pt₀).op y) := by
  have h : inr q pt₀ ≫ inr p (q ⊗ pt₀) = WithInitial.starInitial.to p ⊗ₘ inr q pt₀ := by
    rw [← AugmentedSimplexCategory.inr_comp_tensorHom (WithInitial.starInitial.to p)]
    exact Category.id_comp _
  rw [h]
  refine (val_map F (WithInitial.starInitial.to p) (inr q pt₀) x y).symm.trans ?_
  exact congrArg (fun x' ↦ val F (p := WithInitial.star) (q := pt₀) x' _) (Subsingleton.elim _ _)

/-- A simplex of `Δⁿ⁺¹`, possibly empty, as a map of `Δ₊`. -/
def toHom (n : ℕ) : (q : AugmentedSimplexCategory) →
    (trivAugmentationPresheaf (Δ[n + 1] : SSet.{u})).obj (op q) →
      (q ⟶ WithInitial.of ⦋n⦌ ⊗ pt₀)
  | .of _, s => (stdSimplex.objEquiv s : _ ⟶ ⦋n + 1⦌)
  | .star, _ => WithInitial.starInitial.to _

/-- These maps are compatible with the simplicial operators. -/
theorem toHom_map (n : ℕ) {q q' : AugmentedSimplexCategory} (g : q' ⟶ q)
    (s : (trivAugmentationPresheaf (Δ[n + 1] : SSet.{u})).obj (op q)) :
    toHom n q' ((trivAugmentationPresheaf (Δ[n + 1] : SSet.{u})).map g.op s) = g ≫ toHom n q s := by
  rcases q with q | q <;> rcases q' with q' | q'
  · rfl
  · exact WithInitial.starInitial.hom_ext _ _
  · exact (show PEmpty from g).elim
  · exact WithInitial.starInitial.hom_ext _ _

/-- The face opposite to the last vertex, as a simplex of the boundary. -/
def lastFace (n : ℕ) : (∂Δ[n + 1] : SSet.{u}) _⦋n⦌ := yonedaEquiv (boundary.ι (Fin.last (n + 1)))

/-- The last face as a map of `Δ`. -/
theorem objEquiv_lastFace (n : ℕ) :
    stdSimplex.objEquiv (lastFace.{u} n).1 = SimplexCategory.δ (Fin.last (n + 1)) := by
  have h : (∂Δ[n + 1] : SSet.Subcomplex.{u} _).ι.app _ (lastFace n) =
      yonedaEquiv (stdSimplex.δ (Fin.last (n + 1))) := by
    rw [lastFace, ← yonedaEquiv_comp, boundary.ι_ι]
  exact (congrArg stdSimplex.objEquiv h).trans (stdSimplex.objEquiv.apply_symm_apply _)

/-- The last face as a map of `Δ₊`. -/
theorem toHom_lastFace (n : ℕ) :
    toHom n _ ((trivAugmentationPresheafMap (∂Δ[n + 1] : SSet.Subcomplex.{u} _).ι).app
      (op (WithInitial.of ⦋n⦌)) (lastFace n)) = inl (WithInitial.of ⦋n⦌) pt₀ := by
  refine (objEquiv_lastFace.{u} n).trans
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
  refine Eq.trans ?_ (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ i).symm
  exact Fin.succAbove_last_apply i

/-- A simplex of the boundary of `Δⁿ⁺¹` lies in the last face or ends in the last vertex: the form
for the last vertex `v` of the simplex. -/
theorem exists_map_or_eq {n m : ℕ} (y : (∂Δ[n + 1] : SSet.{u}) _⦋m⦌) (v : ⦋0⦌ ⟶ ⦋m⦌)
    (hv : v.toOrderHom 0 = Fin.last m) :
    (∃ g : ⦋m⦌ ⟶ ⦋n⦌, (∂Δ[n + 1] : SSet.{u}).map g.op (lastFace n) = y) ∨
      v ≫ stdSimplex.objEquiv y.1 = inr' ⦋n⦌ ⦋0⦌ := by
  by_cases h : (stdSimplex.objEquiv y.1).toOrderHom (Fin.last m) = Fin.last (n + 1)
  · refine Or.inr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
    refine Eq.trans ?_ (AugmentedSimplexCategory.inr'_eval ⦋n⦌ ⦋0⦌ i).symm
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    exact (congrArg _ hv).trans (h.trans (Fin.ext rfl))
  · have hf := SimplexCategory.factor_δ_spec (stdSimplex.objEquiv y.1) (Fin.last (n + 1))
      fun i hi ↦ h (le_antisymm (Fin.le_last _)
        (hi.symm.trans_le ((stdSimplex.objEquiv y.1).toOrderHom.monotone (Fin.le_last i))))
    refine Or.inl ⟨SimplexCategory.factor_δ (stdSimplex.objEquiv y.1) (Fin.last (n + 1)), ?_⟩
    refine Subtype.ext (stdSimplex.objEquiv.injective (Eq.trans ?_ hf))
    exact congrArg (SimplexCategory.factor_δ _ _ ≫ ·) (objEquiv_lastFace.{u} n)

/-- A simplex of the boundary of `Δⁿ⁺¹` lies in the last face or ends in the last vertex. -/
theorem exists_map_or_last {n : ℕ} {q : AugmentedSimplexCategory}
    (y : (trivAugmentationPresheaf (∂Δ[n + 1] : SSet.{u})).obj (op (q ⊗ pt₀))) :
    (∃ g : q ⊗ pt₀ ⟶ WithInitial.of ⦋n⦌,
      (trivAugmentationPresheaf (∂Δ[n + 1] : SSet.{u})).map g.op (lastFace n) = y) ∨
    inr q pt₀ ≫ toHom n _ ((trivAugmentationPresheafMap ∂Δ[n + 1].ι).app _ y) =
      inr (WithInitial.of ⦋n⦌) pt₀ := by
  rcases q with k | _
  · refine exists_map_or_eq (m := k.len + 1) y (inr' k ⦋0⦌) ?_
    exact (AugmentedSimplexCategory.inr'_eval k ⦋0⦌ 0).trans (Fin.ext rfl)
  · exact exists_map_or_eq (m := 0) y (𝟙 _) rfl

/-- A map from the join with the boundary of a simplex extends to the join with the simplex, if
the last vertex of the simplex goes to a strictly final vertex. -/
theorem IsStrictlyFinal.exists_extension {t : Y _⦋0⦌} (ht : IsStrictlyFinal t) {n : ℕ}
    (a : join.obj (K, (∂Δ[n + 1] : SSet.{u})) ⟶ Y)
    (h : ∀ v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌, v.1 = stdSimplex.obj₀Equiv.symm (Fin.last _) →
      val a (p := WithInitial.star) (q := pt₀) (trivAugmentationPt K) v = t) :
    ∃ F : join.obj (K, Δ[n + 1]) ⟶ Y,
      join.map (X := (K, _)) (Y := (K, _)) (𝟙 K, ∂Δ[n + 1].ι) ≫ F = a := by
  choose G hG hG' using fun (p : AugmentedSimplexCategory)
    (x : (trivAugmentationPresheaf K).obj (op p)) ↦
      ht.existsUnique p (WithInitial.of ⦋n⦌) (val a x (lastFace n))
  have hGf {p p' : AugmentedSimplexCategory} (f : p' ⟶ p)
      (x : (trivAugmentationPresheaf K).obj (op p)) :
      G p' ((trivAugmentationPresheaf K).map f.op x) =
        (trivAugmentationPresheaf Y).map (f ▷ _).op (G p x) := by
    refine (hG' p' _ _ ⟨?_, ?_⟩).symm
    · rw [← Functor.map_comp_apply, ← op_comp, whisker_exchange, op_comp, Functor.map_comp_apply,
        (hG p x).1]
      exact (val_map_left a f x _).symm
    · rw [← Functor.map_comp_apply, ← op_comp, Category.assoc, ← tensorHom_id,
        AugmentedSimplexCategory.inr_comp_tensorHom, Category.id_comp, (hG p x).2]
  have hT {q q' : AugmentedSimplexCategory} (g : q' ⟶ q)
      (y : (trivAugmentationPresheaf (∂Δ[n + 1] : SSet.{u})).obj (op q)) :
      toHom n q' ((trivAugmentationPresheafMap ∂Δ[n + 1].ι).app _
        ((trivAugmentationPresheaf _).map g.op y)) =
        g ≫ toHom n q ((trivAugmentationPresheafMap ∂Δ[n + 1].ι).app _ y) := by
    rw [NatTrans.naturality_apply]
    exact toHom_map n g _
  have face {q : AugmentedSimplexCategory} (g : q ⟶ WithInitial.of ⦋n⦌)
      (p : AugmentedSimplexCategory) (x : (trivAugmentationPresheaf K).obj (op p)) :
      (trivAugmentationPresheaf Y).map (p ◁ toHom n _
        ((trivAugmentationPresheafMap ∂Δ[n + 1].ι).app _
          ((trivAugmentationPresheaf _).map g.op (lastFace n)))).op (G p x) =
        val a x ((trivAugmentationPresheaf _).map g.op (lastFace n)) := by
    rw [hT g (lastFace n), toHom_lastFace, MonoidalCategory.whiskerLeft_comp, op_comp,
      Functor.map_comp_apply, (hG p x).1]
    exact (val_map_right a g x _).symm
  have step (q : AugmentedSimplexCategory)
      (hq : ∀ (y : (trivAugmentationPresheaf (∂Δ[n + 1] : SSet.{u})).obj (op q))
        (p : AugmentedSimplexCategory) (x : (trivAugmentationPresheaf K).obj (op p)),
        (trivAugmentationPresheaf Y).map (p ◁ toHom n q
          ((trivAugmentationPresheafMap ∂Δ[n + 1].ι).app _ y)).op (G p x) = val a x y)
      (y : (trivAugmentationPresheaf (∂Δ[n + 1] : SSet.{u})).obj (op (q ⊗ pt₀)))
      (p : AugmentedSimplexCategory) (x : (trivAugmentationPresheaf K).obj (op p)) :
      (trivAugmentationPresheaf Y).map (p ◁ toHom n _
        ((trivAugmentationPresheafMap ∂Δ[n + 1].ι).app _ y)).op (G p x) = val a x y := by
    obtain ⟨g, rfl⟩ | hy := exists_map_or_last y
    · exact face g p x
    · refine (ht.existsUnique p q (val a x
        ((trivAugmentationPresheaf _).map (inl q pt₀).op y))).unique
          ⟨?_, ?_⟩ ⟨(val_map_right a _ x y).symm, ?_⟩
      · rw [← hq, hT, MonoidalCategory.whiskerLeft_comp, op_comp, Functor.map_comp_apply]
      · rw [← Functor.map_comp_apply, ← op_comp, Category.assoc, ← id_tensorHom,
          AugmentedSimplexCategory.inr_comp_tensorHom, reassoc_of% hy, (hG p x).2]
      · refine (inr_inr_val a x y).trans (h _ (stdSimplex.obj₀Equiv.injective ?_))
        refine Eq.trans ?_ (stdSimplex.obj₀Equiv.apply_symm_apply _).symm
        refine (congrArg (fun θ : pt₀ ⟶ WithInitial.of ⦋n⦌ ⊗ pt₀ ↦
          SimplexCategory.Hom.toOrderHom (b := ⦋n + 1⦌) θ 0) ((hT (inr q pt₀) y).trans hy)).trans ?_
        exact (AugmentedSimplexCategory.inr'_eval ⦋n⦌ ⦋0⦌ 0).trans (Fin.ext rfl)
  have key (q : AugmentedSimplexCategory) :
      ∀ (y : (trivAugmentationPresheaf (∂Δ[n + 1] : SSet.{u})).obj (op q))
        (p : AugmentedSimplexCategory) (x : (trivAugmentationPresheaf K).obj (op p)),
        (trivAugmentationPresheaf Y).map (p ◁ toHom n q
          ((trivAugmentationPresheafMap ∂Δ[n + 1].ι).app _ y)).op (G p x) = val a x y := by
    have h₀ : ∀ (y : (trivAugmentationPresheaf (∂Δ[n + 1] : SSet.{u})).obj (op WithInitial.star))
        (p : AugmentedSimplexCategory) (x : (trivAugmentationPresheaf K).obj (op p)),
        (trivAugmentationPresheaf Y).map (p ◁ toHom n WithInitial.star
          ((trivAugmentationPresheafMap ∂Δ[n + 1].ι).app _ y)).op (G p x) = val a x y := by
      intro y p x
      rw [← Subsingleton.elim ((trivAugmentationPresheaf (∂Δ[n + 1] : SSet.{u})).map
        (WithInitial.starInitial.to (WithInitial.of ⦋n⦌)).op (lastFace n)) y]
      exact face _ p x
    rcases q with k | _
    · obtain ⟨m⟩ := k
      induction m with
      | zero => exact step WithInitial.star h₀
      | succ m hm => exact step (WithInitial.of ⦋m⦌) hm
    · exact h₀
  refine ⟨desc (fun p q x θ ↦ (trivAugmentationPresheaf Y).map (p ◁ toHom n q θ).op (G p x))
    fun {p q p' q'} f g x θ ↦ ?_, hom_ext fun p q x y ↦ ?_⟩
  · rw [hGf, toHom_map, ← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange, tensorHom_def',
      Category.assoc]
  · exact (val_joinRight _ _ x y).trans ((val_desc _ _ _ _).trans (key q y p x))

end ComplementaryLemmas.Join
