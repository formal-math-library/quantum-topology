/-
The 3-cells of the part on the finite tensor categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Discrete
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomFamilies

/-!
# The 3-morphisms of the part on the finite tensor categories

A simplicial set is discrete if all its simplices are constant.  The spaces of 3-morphisms of the
part on the finite tensor categories are discrete, since a transformation between maps of algebras
is determined by its ends and its values.

## Main results

* `ComparisonTheorems.TCPresentation.isWeakEquivalence_component`: the components of a discrete simplicial
  set are points.
* `ComparisonTheorems.TCPresentation.exists_eq_const_of_threeCells`: the spaces of 3-morphisms of the part
  on the finite tensor categories are discrete.
-/

universe u w

open CategoryTheory Simplicial Opposite
open Canon (MultiSimplicialSpace MultiSimplex)
open Canon.MultiSimplicialSpace HigherCat HigherCat.Bridge

namespace ComparisonTheorems.TCPresentation

section

variable {Z : SSet.{u}} (hZ : ∀ {p : ℕ} (s : Δ[p] ⟶ Z), ∃ v, s = SSet.const v)

include hZ

/-- Every vertex of a constant simplex is the one of which it is a degeneracy. -/
theorem exists_map_const_eq {l : SimplexCategoryᵒᵖ} (τ : Z.obj l) :
    ∃ v : Z _⦋0⦌, τ = Z.map (SimplexCategory.const l.unop ⦋0⦌ 0).op v ∧
      ∀ f : ⦋0⦌ ⟶ l.unop, Z.map f.op τ = v := by
  obtain ⟨v, hv⟩ := hZ (p := l.unop.len) (SSet.yonedaEquiv.symm τ)
  have h : τ = Z.map (SimplexCategory.const l.unop ⦋0⦌ 0).op v :=
    SSet.yonedaEquiv.symm_apply_eq.1 hv
  refine ⟨v, h, fun f => ?_⟩
  rw [h, ← CategoryTheory.comp_apply, ← Functor.map_comp, ← op_comp,
    Subsingleton.elim (f ≫ _) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Vertices of one component of a simplicial set with constant simplices are equal. -/
theorem eq_of_π₀_mk_eq {x y : Z _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y) : x = y := by
  have := congrArg (SSet.π₀.lift (fun z : Z _⦋0⦌ => z) fun a b e => ?_) h
  · simpa using this
  · obtain ⟨v, -, hv⟩ := exists_map_const_eq hZ e.edge
    exact e.src_eq.symm.trans ((hv (SimplexCategory.δ 1)).trans
      ((hv (SimplexCategory.δ 0)).symm.trans e.tgt_eq))

/-- The components of a simplicial set with constant simplices are points. -/
theorem isWeakEquivalence_component :
    (∀ x y : Z _⦋0⦌, SSet.π₀.mk x = SSet.π₀.mk y → x = y) ∧ ∀ x : Z _⦋0⦌,
      Canon.IsWeakEquivalence
        (Limits.terminal.from (Canon.componentsSubcomplex Z {SSet.π₀.mk x} : SSet)) := by
  refine ⟨fun x y => eq_of_π₀_mk_eq hZ, fun x => ?_⟩
  have hx {l : SimplexCategoryᵒᵖ} (τ : (Canon.componentsSubcomplex Z {SSet.π₀.mk x} : SSet).obj l) :
      τ.1 = Z.map (SimplexCategory.const l.unop ⦋0⦌ 0).op x := by
    obtain ⟨v, h, hv⟩ := exists_map_const_eq hZ τ.1
    have := τ.2 0
    rw [hv] at this
    rw [h, eq_of_π₀_mk_eq hZ this]
  have h₀ (i : Fin 1) : Z.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op x = x := by
    obtain ⟨v, -, hv⟩ := exists_map_const_eq hZ x
    exact (hv _).trans ((hv (𝟙 _)).symm.trans (by simp))
  have : Limits.IsTerminal (Canon.componentsSubcomplex Z {SSet.π₀.mk x} : SSet) :=
    Limits.IsTerminal.ofUniqueHom (fun _ => SSet.const ⟨x, fun i => congrArg SSet.π₀.mk (h₀ i)⟩)
      fun _ m => by
        ext l w
        exact Subtype.ext (hx _)
  have := Limits.isIso_of_isTerminal this Limits.terminalIsTerminal (Limits.terminal.from _)
  exact .of_isIso _

end

/-- A map from an object equal to `[0]` to `[1]` is a coface map. -/
theorem exists_const_comp_δ_eq {a : SimplexCategory} (h : a = ⦋0⦌) (g : a ⟶ ⦋1⦌) :
    ∃ i : Fin 2, SimplexCategory.const a ⦋0⦌ 0 ≫ SimplexCategory.δ i = g := by
  subst h
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, SimplexCategory.δ i 0 = g 0 := by
    generalize g 0 = b
    fin_cases b
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  exact ⟨i, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    exact hi))⟩

section

variable {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)} {x y : X.Object} {k k' : MultiSimplex n}
  {L : SSet.{u}}

/-- The ends of a family of morphisms are constant. -/
theorem exists_homι_comp_eq_const (s : L ⟶ (Hom x y).obj (op k)) (i : Fin 2) :
    ∃ v, (s ≫ (homι x y).app (op k)) ≫ X.map ((MultiSimplex.cons n).map (X := (⦋0⦌, k))
      (Y := (⦋1⦌, k)) (SimplexCategory.δ i, 𝟙 k)).op = SSet.const v :=
  ⟨_, hom_family_comp s i⟩

/-- A restriction of a family of morphisms is constant as a family of points if it is so as a
family of morphisms. -/
theorem exists_homι_comp_eq_const_of {s : L ⟶ (Hom x y).obj (op k)} {w : k' ⟶ k}
    (h : ∃ v, s ≫ (Hom x y).map w.op = SSet.const v) :
    ∃ v, (s ≫ (homι x y).app (op k)) ≫ X.map ((MultiSimplex.cons n).map (X := (⦋1⦌, k'))
      (Y := (⦋1⦌, k)) (𝟙 _, w)).op = SSet.const v := by
  obtain ⟨v, hv⟩ := h
  exact ⟨_, (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) ((homι x y).naturality w.op).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (homι x y).app (op k')) hv).trans
      (SSet.const_comp _ _))))⟩

end

section

variable {X : MultiSimplicialSpace.{u} 3} {x y : X.Object} {f g : (Hom x y).Object}
  {F G : (Hom f g).Object} {L : SSet.{u}}

/-- The multi-index of the 3-morphisms. -/
abbrev threeCell : MultiSimplex 3 :=
  (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌,
    (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0)))

/-- A family of 3-morphisms as a family of points. -/
def threeCells (s : L ⟶ (Hom F G).obj (op (MultiSimplex.zero 0))) : L ⟶ X.obj (op threeCell) :=
  ((s ≫ (homι F G).app _) ≫ (homι f g).app _) ≫ (homι x y).app _

/-- The map of multi-indices that picks an end of a 3-morphism. -/
abbrev threeCellEnd (i : Fin 2) :
    (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌,
      (MultiSimplex.cons 0).obj (⦋0⦌, MultiSimplex.zero 0))) ⟶ threeCell :=
  (MultiSimplex.cons 2).map (X := (⦋1⦌, _)) (Y := (⦋1⦌, _)) (𝟙 _, (MultiSimplex.cons 1).map
    (X := (⦋1⦌, _)) (Y := (⦋1⦌, _)) (𝟙 _, (MultiSimplex.cons 0).map
      (X := (⦋0⦌, _)) (Y := (⦋1⦌, _)) (SimplexCategory.δ i, 𝟙 _)))

/-- The map of multi-indices that picks an end of the ends of a 3-morphism. -/
abbrev threeCellSide (i : Fin 2) :
    (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋0⦌,
      (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0))) ⟶ threeCell :=
  (MultiSimplex.cons 2).map (X := (⦋1⦌, _)) (Y := (⦋1⦌, _)) (𝟙 _, (MultiSimplex.cons 1).map
    (X := (⦋0⦌, _)) (Y := (⦋1⦌, _)) (SimplexCategory.δ i, 𝟙 _))

/-- If a restriction of a family is constant, then so are the restrictions of that restriction. -/
theorem exists_comp_eq_const_of_factor {n : ℕ} {X : MultiSimplicialSpace.{u} n}
    {K K' K'' : MultiSimplex n} {z : L ⟶ X.obj (op K)} {w' : K' ⟶ K}
    (h : ∃ v, z ≫ X.map w'.op = SSet.const v) {w : K'' ⟶ K} (w'' : K'' ⟶ K') (hw : w'' ≫ w' = w) :
    ∃ v, z ≫ X.map w.op = SSet.const v := by
  obtain ⟨v, hv⟩ := h
  refine ⟨(X.map w''.op).app _ v, ?_⟩
  rw [← hw, op_comp, Functor.map_comp, ← Category.assoc, hv]
  exact SSet.const_comp _ _

/-- The ends of a family of 3-morphisms are constant. -/
theorem exists_threeCells_comp_eq_const (s : L ⟶ (Hom F G).obj (op (MultiSimplex.zero 0)))
    {K : MultiSimplex 3} (w : K ⟶ threeCell) (h : K 2 = ⦋0⦌) :
    ∃ v, threeCells s ≫ X.map w.op = SSet.const v := by
  obtain ⟨i, hi⟩ := exists_const_comp_δ_eq h (w 2)
  refine exists_comp_eq_const_of_factor (w' := threeCellEnd i) (exists_homι_comp_eq_const_of
    (exists_homι_comp_eq_const_of (exists_homι_comp_eq_const s i))) (fun j => match j with
    | 0 => w 0
    | 1 => w 1
    | 2 => SimplexCategory.const (K 2) ⦋0⦌ 0) (funext fun j => ?_)
  match j with
  | 0 => exact Category.comp_id (w 0 : K 0 ⟶ ⦋1⦌)
  | 1 => exact Category.comp_id (w 1 : K 1 ⟶ ⦋1⦌)
  | 2 => exact hi

/-- The ends of the ends of a family of 3-morphisms are constant. -/
theorem exists_threeCells_comp_eq_const' (s : L ⟶ (Hom F G).obj (op (MultiSimplex.zero 0)))
    {K : MultiSimplex 3} (w : K ⟶ threeCell) (h : K 1 = ⦋0⦌) :
    ∃ v, threeCells s ≫ X.map w.op = SSet.const v := by
  obtain ⟨i, hi⟩ := exists_const_comp_δ_eq h (w 1)
  refine exists_comp_eq_const_of_factor (w' := threeCellSide i) (exists_homι_comp_eq_const_of
    (exists_homι_comp_eq_const (s ≫ (homι F G).app _) i)) (fun j => match j with
    | 0 => w 0
    | 1 => SimplexCategory.const (K 1) ⦋0⦌ 0
    | 2 => w 2) (funext fun j => ?_)
  match j with
  | 0 => exact Category.comp_id (w 0 : K 0 ⟶ ⦋1⦌)
  | 1 => exact hi
  | 2 => exact Category.comp_id (w 2 : K 2 ⟶ ⦋1⦌)

end

/-- Spaces of morphisms are subspaces. -/
theorem mono_homι_app {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)} (x y : X.Object)
    (k : (MultiSimplex n)ᵒᵖ) : Mono ((homι x y).app k) :=
  inferInstanceAs (Mono (SSet.Subcomplex.ι _))

/-- A simplex whose image under a monomorphism is constant is constant. -/
theorem exists_eq_const_of_mono {p : ℕ} {Z W : SSet.{u}} {s : Δ[p] ⟶ Z} {i : Z ⟶ W} (hi : Mono i)
    (h : ∃ v, s ≫ i = SSet.const v) : ∃ v, s = SSet.const v := by
  obtain ⟨v, hv⟩ := h
  let t₀ : (Δ[p] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hs : (SSet.const t₀ : Δ[p] ⟶ Δ[p]) ≫ s = s := by
    rw [← cancel_mono i, Category.assoc, hv]
    rfl
  exact ⟨_, hs.symm.trans (SSet.const_comp _ _)⟩

section

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}
  {x y : ((toGammaSpace (tensorPart ι)).level 1).Object} {f g : (Hom x y).Object}
  {F G : (Hom f g).Object}

/-- The spaces of 3-morphisms of the part on the finite tensor categories are discrete. -/
theorem exists_eq_const_of_threeCells (hι : IsAlgRowsEmbedding (rexProj k) ι) {p : ℕ}
    (s : Δ[p] ⟶ (Hom F G).obj (op (MultiSimplex.zero 0))) : ∃ v, s = SSet.const v := by
  let i := (tensorPart.inclusion ι).app (1 : ℕ)
  have hc {K : MultiSimplex 3} (w : K ⟶ threeCell)
      (h : ∃ v, threeCells s ≫ ((toGammaSpace (tensorPart ι)).level 1).map w.op = SSet.const v) :
      ∃ v, (threeCells s ≫ i.app (op threeCell)) ≫ (Y.obj (1 : ℕ)).map w.op = SSet.const v := by
    obtain ⟨v, hv⟩ := h
    rw [toGammaSpace_level_map] at hv
    exact ⟨_, (Category.assoc _ _ _).trans ((congrArg (threeCells s ≫ ·)
      (i.naturality w.op).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ i.app (op K)) hv).trans (SSet.const_comp _ _))))⟩
  have hs := exists_eq_const hι (K := threeCell) rfl (z := threeCells s ≫ i.app _)
    (fun w h => hc w (exists_threeCells_comp_eq_const s w h))
    fun w h => hc w (exists_threeCells_comp_eq_const' s w h)
  exact exists_eq_const_of_mono (mono_homι_app _ _ _) (exists_eq_const_of_mono (mono_homι_app _ _ _)
    (exists_eq_const_of_mono (mono_homι_app _ _ _) (exists_eq_const_of_mono
      (inferInstanceAs (Mono (SSet.Subcomplex.ι _))) hs)))

end

end ComparisonTheorems.TCPresentation
