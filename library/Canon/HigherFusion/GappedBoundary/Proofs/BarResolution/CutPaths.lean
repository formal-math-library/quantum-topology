/-
Fillers of cut simplices in paths with prescribed ends.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.CutExtension

/-!
# Paths at cut simplices

In an injectively fibrant Segal space with three indices, two vertices at the index `(L, b, 0)`
together with a natural family of edges between their faces, at the faces that miss an end of the
first simplex or lie on the boundary of the second, are the ends and the faces of one edge.

## Main results

* `HigherFusion.BarResolution.exists_cut_path`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen SSet.stdSimplex
open HigherFusion.Condensation Canon Canon.MultiSimplicialSpace

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

noncomputable section

namespace HigherFusion.BarResolution

variable {B : MultiSimplicialSpace.{0} 3} {L b : ℕ}

/-- The constant simplicial interval, as a diagram. -/
abbrev intervalShape : MultiSimplicialSpace.{0} 3 :=
  (Functor.const _).obj Δ[1]

/-- The cells over `(0, b, 0)` times an interval that lie on the boundary of the second index or
over an end of the interval. -/
def pathBoundaryAt (b : ℕ) (K : (MultiSimplex 3)ᵒᵖ) :
    ((mapSpace.uliftCorep (op (cutIndex 0 b)) ⊗ intervalShape).obj K).Subcomplex where
  obj _ := {x | FactorsBelow (degree (cutIndex 0 b)) x.1.down.unop ∨
    ∃ i : Fin 2, ∀ j, (objEquiv x.2).toOrderHom j = i}
  map _ := fun _ hx => hx.imp id fun ⟨i, hi⟩ => ⟨i, fun _ => hi _⟩

/-- The diagram of these cells. -/
def pathBoundary (b : ℕ) : MultiSimplicialSpace.{0} 3 where
  obj K := (pathBoundaryAt b K : SSet)
  map {K K'} h := SSet.Subcomplex.lift ((pathBoundaryAt b K).ι ≫
    (mapSpace.uliftCorep (op (cutIndex 0 b)) ⊗ intervalShape).map h) (by
    rintro m _ ⟨⟨x, hx⟩, rfl⟩
    refine hx.imp (fun ⟨e, a, c, he, hac⟩ => ⟨e, h.unop ≫ a, c, he, ?_⟩) id
    rw [Category.assoc, hac]
    rfl)
  map_id K := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((mapSpace.uliftCorep (op (cutIndex 0 b)) ⊗
      intervalShape).map_id K) m) x.1)
  map_comp f g := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((mapSpace.uliftCorep (op (cutIndex 0 b)) ⊗
      intervalShape).map_comp f g) m) x.1)

/-- The inclusion of these cells. -/
def pathBoundaryι (b : ℕ) :
    pathBoundary b ⟶ mapSpace.uliftCorep (op (cutIndex 0 b)) ⊗ intervalShape where
  app K := (pathBoundaryAt b K).ι
  naturality _ _ _ := rfl

instance mono_pathBoundaryι (b : ℕ) : Mono (pathBoundaryι b) := by
  have : ∀ K, Mono ((pathBoundaryι b).app K) := fun K => by
    have : ∀ m, Mono (((pathBoundaryι b).app K).app m) := fun m =>
      (mono_iff_injective _).2 fun _ _ h => Subtype.ext h
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

variable (x : Fin 2 → (B.obj (op (cutIndex L b))) _⦋0⦌)
  (e : ∀ ⦃K : MultiSimplex 3⦄ (g : K ⟶ cutIndex L b), IsProperCut g → (B.obj (op K)) _⦋1⦌)
  (he : ∀ ⦃K K' : MultiSimplex 3⦄ (g : K ⟶ cutIndex L b) (hg : IsProperCut g) (h : K' ⟶ K),
    (B.map h.op).app (op ⦋1⦌) (e g hg) = e (h ≫ g) (hg.comp h))
  (hx : ∀ ⦃K : MultiSimplex 3⦄ (g : K ⟶ cutIndex L b) (hg : IsProperCut g) (i : Fin 2),
    (B.obj (op K)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (e g hg) =
      (B.map g.op).app (op ⦋0⦌) (x i))

open Classical in
/-- The prescribed value at a face and a simplex of the interval. -/
def pathValue {K : MultiSimplex 3} (g : K ⟶ cutIndex L b) {m : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{0}).obj m) : (B.obj (op K)).obj m :=
  if hg : IsProperCut g then (B.obj (op K)).map (objEquiv t).op (e g hg)
  else (B.obj (op K)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
    ((B.map g.op).app (op ⦋0⦌) (x ((objEquiv t).toOrderHom 0)))

theorem pathValue_simplexMap {K : MultiSimplex 3} (g : K ⟶ cutIndex L b)
    {m m' : SimplexCategoryᵒᵖ} (ψ : m ⟶ m') (t : (Δ[1] : SSet.{0}).obj m)
    (ht : IsProperCut g ∨ ∃ i : Fin 2, ∀ j, (objEquiv t).toOrderHom j = i) :
    (B.obj (op K)).map ψ (pathValue x e g t) = pathValue x e g ((Δ[1] : SSet.{0}).map ψ t) := by
  by_cases hg : IsProperCut g
  · rw [pathValue, pathValue, dif_pos hg, dif_pos hg, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp]
    rfl
  · obtain ⟨i, hi⟩ := ht.resolve_left hg
    rw [pathValue, pathValue, dif_neg hg, dif_neg hg, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp]
    refine congrArg₂ (fun p q => (B.obj (op K)).map p ((B.map g.op).app (op ⦋0⦌) (x q))) rfl ?_
    exact (hi _).trans (hi _).symm

include he hx

theorem pathValue_map {K K' : MultiSimplex 3} (g : K ⟶ cutIndex L b) (h : K' ⟶ K)
    {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj m)
    (ht : IsProperCut g ∨ ∃ i : Fin 2, ∀ j, (objEquiv t).toOrderHom j = i) :
    (B.map h.op).app m (pathValue x e g t) = pathValue x e (h ≫ g) t := by
  have hc : ∀ v : (B.obj (op (cutIndex L b))) _⦋0⦌,
      (B.map h.op).app (op ⦋0⦌) ((B.map g.op).app (op ⦋0⦌) v) =
        (B.map (h ≫ g).op).app (op ⦋0⦌) v := fun v =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp g.op h.op) (op ⦋0⦌)) v).symm
  by_cases hg : IsProperCut g
  · rw [pathValue, pathValue, dif_pos hg, dif_pos (hg.comp h), NatTrans.naturality_apply,
      he g hg h]
  · obtain ⟨i, hi⟩ := ht.resolve_left hg
    rw [pathValue, dif_neg hg, NatTrans.naturality_apply, hc]
    by_cases hg' : IsProperCut (h ≫ g)
    · rw [pathValue, dif_pos hg', ← hx (h ≫ g) hg', ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, ← op_comp]
      refine congrArg (fun p => (B.obj (op K')).map p (e (h ≫ g) hg')) (congrArg Quiver.Hom.op ?_)
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
      exact (hi 0).trans (hi j).symm
    · rw [pathValue, dif_neg hg']

omit he hx in
theorem pathValue_congr {K : MultiSimplex 3} {g g' : K ⟶ cutIndex L b} (h : g = g')
    {m : SimplexCategoryᵒᵖ} {t t' : (Δ[1] : SSet.{0}).obj m} (h' : t = t') :
    pathValue x e g t = pathValue x e g' t' := by
  rw [h, h']

/-- The prescribed values on a product all whose cells have one. -/
def pathMap (A : SSet.{0}) (V : MultiSimplicialSpace.{0} 3)
    (θ : ∀ (K : MultiSimplex 3) (m : SimplexCategoryᵒᵖ),
      ((V ⊗ rowShape₀ A).obj (op K)).obj m → (K ⟶ cutIndex L b))
    (τ : ∀ (K : MultiSimplex 3) (m : SimplexCategoryᵒᵖ),
      ((V ⊗ rowShape₀ A).obj (op K)).obj m → (Δ[1] : SSet.{0}).obj m)
    (hθ : ∀ K m y, IsProperCut (θ K m y) ∨
      ∃ i : Fin 2, ∀ j, (objEquiv (τ K m y)).toOrderHom j = i)
    (hm : ∀ K m m' (ψ : m ⟶ m') y, θ K m' (((V ⊗ rowShape₀ A).obj (op K)).map ψ y) = θ K m y ∧
      τ K m' (((V ⊗ rowShape₀ A).obj (op K)).map ψ y) = (Δ[1] : SSet.{0}).map ψ (τ K m y))
    (hK : ∀ K K' (f : K' ⟶ K) m y,
      θ K' m (((V ⊗ rowShape₀ A).map f.op).app m y) = f ≫ θ K m y ∧
        τ K' m (((V ⊗ rowShape₀ A).map f.op).app m y) = τ K m y) :
    V ⊗ rowShape₀ A ⟶ B where
  app K :=
    { app := fun m => ↾fun y => pathValue x e (θ K.unop m y) (τ K.unop m y)
      naturality := fun m m' ψ => ConcreteCategory.hom_ext _ _ fun y =>
        (pathValue_congr x e (hm _ m m' ψ y).1 (hm _ m m' ψ y).2).trans
          (pathValue_simplexMap x e _ ψ _ (hθ _ _ y)).symm }
  naturality K K' f := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y =>
    (pathValue_congr x e (hK _ _ f.unop m y).1 (hK _ _ f.unop m y).2).trans
      (pathValue_map x e he hx _ f.unop _ (hθ _ _ y)).symm

/-- **Paths at cut simplices.** -/
theorem exists_cut_path (hB : IsInjectivelyFibrant B) (hS : HigherCat.IsNUpleSegal (n := 3) B)
    (hL : 2 ≤ L) :
    ∃ p : (B.obj (op (cutIndex L b))) _⦋1⦌,
      (∀ i : Fin 2, (B.obj (op (cutIndex L b))).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op p = x i) ∧
      ∀ ⦃K : MultiSimplex 3⦄ (g : K ⟶ cutIndex L b) (hg : IsProperCut g),
        (B.map g.op).app (op ⦋1⦌) p = e g hg := by
  have hS' : B.IsNUpleSegalSpace :=
    ⟨hB.kanComplex_obj, fun i k => HigherCat.Bridge.canon_isSegalSpace (hS i k)⟩
  let V' : MultiSimplicialSpace.{0} 3 := mapSpace.uliftCorep (op (cutIndex 0 b)) ⊗ intervalShape
  let w : pathBoundary b ⟶ V' := pathBoundaryι b
  let c := (endFacets L).ι
  let f := (alongDirection (0 : Fin 3) fun _ => ⦋0⦌).map (discreteSpaceMap c)
  let u : V' ⊗ rowShape₀ (endFacets L) ⟶ B := pathMap x e he hx _ _
    (fun _ _ y => cutHom (objEquiv y.2.2.1) y.1.1.down.unop) (fun _ _ y => y.1.2)
    (fun _ _ y => .inl (.inl (mem_endFacets.1 y.2.2.2)))
    (fun _ _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ f _ y => ⟨(comp_cutHom f _ _).symm, rfl⟩
  let v : pathBoundary b ⊗ rowShape₀ (Δ[L]) ⟶ B := pathMap x e he hx _ _
    (fun _ _ y => cutHom (objEquiv y.2.2) y.1.1.1.down.unop) (fun _ _ y => y.1.1.2)
    (fun _ _ y => y.1.2.imp (fun h => .inr (not_surjective_of_factorsBelow h)) id)
    (fun _ _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ f _ y => ⟨(comp_cutHom f _ _).symm, rfl⟩
  have sq : CommSq (curry u) f ((MonoidalClosed.pre w).app B) (curry v) := ⟨by
    rw [curry_pre_app, ← curry_natural_left]
    rfl⟩
  have := hasLiftingProperty_pre_of_innerAnodyne hS' hB (0 : Fin 3) (fun _ => ⦋0⦌) c
    (innerAnodyne_endFacets hL) w
  have h₁ : (V' ◁ f) ≫ uncurry sq.lift = u := by
    rw [← uncurry_natural_left, sq.fac_left, uncurry_curry]
  have h₂ : (w ▷ _) ≫ uncurry sq.lift = v := by
    rw [← uncurry_pre_app, sq.fac_right, uncurry_curry]
  let s : ∀ {K : MultiSimplex 3} {m : SimplexCategoryᵒᵖ}, (K ⟶ cutIndex L b) →
      (Δ[1] : SSet.{0}).obj m → ((V' ⊗ rowShape₀ (Δ[L])).obj (op K)).obj m := fun {K m} g t =>
    ((⟨Quiver.Hom.op (Fin.cases (SimplexCategory.const _ _ 0) fun j => g j.succ)⟩, t),
      ⟨fun _ => SimplexCategory.const _ _ 0⟩, objEquiv.symm (g 0))
  let t₁ : (Δ[1] : SSet.{0}).obj (op ⦋1⦌) := objEquiv.symm (𝟙 _)
  let p := ((uncurry sq.lift).app (op (cutIndex L b))).app (op ⦋1⦌) (s (𝟙 _) t₁)
  have hcut : ∀ {K : MultiSimplex 3} (g : K ⟶ cutIndex L b) {m} (t : (Δ[1] : SSet.{0}).obj m),
      cutHom (L := L) (g 0) (s g t).1.1.down.unop = g := fun g m t => by
    funext j
    induction j using Fin.cases <;> rfl
  have hrow : ∀ {K : MultiSimplex 3} (g : K ⟶ cutIndex L b) {m} (t : (Δ[1] : SSet.{0}).obj m),
      (IsProperCut g ∨ ∃ i : Fin 2, ∀ j, (objEquiv t).toOrderHom j = i) →
      ((uncurry sq.lift).app (op K)).app m (s g t) = pathValue x e g t := fun {K} g {m} t ht => by
    have ht' : ((∀ i, (g 0).toOrderHom i ≠ (0 : Fin (L + 1))) ∨
        ∀ i, (g 0).toOrderHom i ≠ Fin.last L) ∨
        (FactorsBelow (degree (cutIndex 0 b)) (s g t).1.1.down.unop ∨
          ∃ i : Fin 2, ∀ j, (objEquiv t).toOrderHom j = i) := by
      rcases ht with (hg | hg) | ht
      exacts [.inl hg, .inr (.inl ((exists_surjective_fac _ le_rfl).resolve_right
        fun h => hg (h 1))), .inr (.inr ht)]
    rcases ht' with hg | hg
    · let y : ((V' ⊗ rowShape₀ (endFacets L)).obj (op K)).obj m :=
        ((s g t).1, (s g t).2.1, ⟨(s g t).2.2, mem_endFacets.2 hg⟩)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h₁ (op K))
        m) y).trans ?_
      exact pathValue_congr x e (hcut g t) rfl
    · let y : ((pathBoundary b ⊗ rowShape₀ (Δ[L])).obj (op K)).obj m :=
        (⟨(s g t).1, hg⟩, (s g t).2)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h₂ (op K))
        m) y).trans ?_
      exact pathValue_congr x e (hcut g t) rfl
  refine ⟨p, fun i => ?_, fun K g hg => ?_⟩
  · refine (NatTrans.naturality_apply ((uncurry sq.lift).app (op (cutIndex L b)))
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (s (𝟙 _) t₁)).symm.trans ?_
    refine (congrArg (((uncurry sq.lift).app (op (cutIndex L b))).app (op ⦋0⦌))
      (?_ : _ = s (𝟙 _) ((Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op t₁))).trans ?_
    · rfl
    refine (hrow (𝟙 _) _ (.inr ⟨i, fun _ => rfl⟩)).trans ?_
    by_cases hg : IsProperCut (𝟙 (cutIndex L b))
    · rw [pathValue, dif_pos hg]
      refine (hx (𝟙 _) hg i).trans ?_
      rw [op_id, B.map_id]
      rfl
    · rw [pathValue, dif_neg hg, op_id, B.map_id,
        Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
      exact ConcreteCategory.congr_hom ((B.obj (op (cutIndex L b))).map_id (op ⦋0⦌)) _
  · have hs : ((V' ⊗ rowShape₀ (Δ[L])).map g.op).app (op ⦋1⦌) (s (𝟙 _) t₁) = s g t₁ := by
      refine Prod.ext (Prod.ext (ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun j => ?_))) rfl)
        (Prod.ext (ULift.ext _ _ (funext fun j => Subsingleton.elim _ _)) ?_)
      · induction j using Fin.cases with
        | zero => exact Subsingleton.elim (α := K 0 ⟶ ⦋0⦌) _ _
        | succ j => exact Category.comp_id (g j.succ)
      · exact objEquiv.injective (Category.comp_id (g 0))
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((uncurry sq.lift).naturality g.op) (op ⦋1⦌)) (s (𝟙 _) t₁)).symm.trans ?_
    refine (congrArg (((uncurry sq.lift).app (op K)).app (op ⦋1⦌)) hs).trans ?_
    rw [hrow g t₁ (.inl hg), pathValue, dif_pos hg, Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom ((B.obj (op K)).map_id (op ⦋1⦌)) _

end HigherFusion.BarResolution
