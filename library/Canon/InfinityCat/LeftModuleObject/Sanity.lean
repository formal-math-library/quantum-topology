/-
Tests of left module objects over algebras in monoidal infinity-categories.
-/
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.InfinityCat.LeftModuleObject
import Canon.Lemmas.InfinityCat.TypeFamiliesAlgebra
import Canon.InfinityCat.Models.TypeFamiliesCoCartesian
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.FoundationalLemmas.LeftModule.Separation
import Canon.Lemmas.FoundationalLemmas.SelfTensoredFibres.Source
import Canon.Models.FoundationalLemmas.LeftModule.ActionEdges
import Canon.Models.FoundationalLemmas.LeftModule.SameObjects

/-!
# Tests of left module objects

Every algebra is a left module over itself, with the multiplication as action. The simplicial set
`LC^⊗` is a coCartesian fibration over the base whose objects over `[n]` have as marked sources
arbitrary objects over `[n + 1]`, and whose fibre over `[n]` is the product of `n + 1` copies of the
underlying infinity-category, and whose transport to the marked entry is the tensor product. In the
types with the disjoint union as tensor product, a functor `G` from the opposite of `Δ` to types
gives a section over the empty algebra; it is a left module, with underlying type the value at
`[0]`, if `G` is constant, so every type is a module over the unit, and it is not a left module if
`G` is represented by `[1]`. In the types with the cartesian product a monoid acting on a type from
the left is a left module over the algebra of the monoid, with the unit acting by the identity; for
the permutations of three points the order of the factors is seen, and neither the multiplication
edge nor the action edge of this module is coCartesian. Maps over a section that is no algebra, with
coCartesian edges only at the intervals inside `[1]`, or over another algebra than the given one,
even one with the same objects, are no left modules.
-/

namespace InfinityCat.LeftModuleObjectSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

/-! ### Last vertex inclusions -/

/-- The edge of `N(Δᵒᵖ)` of a map of the simplex category. -/
abbrev edge {a b : SimplexCategory} (f : a ⟶ b) : (NDelta.{u} 1) _⦋1⦌ :=
  ComposableArrows.mk₁ (show op (DeltaN.of.{u} fun _ : Fin 1 => b) ⟶ op (DeltaN.of fun _ => a)
    from Quiver.Hom.op (fun _ => f))

/-- Adding a top vertex to the inclusion of an interval that keeps the last vertex gives the
inclusion of an interval. -/
theorem isInertMap_addTop {a b : SimplexCategory} {f : a ⟶ b} (h : IsInertMap f)
    (hl : f.toOrderHom (Fin.last _) = Fin.last _) :
    IsInertMap (SimplexCategory.addTop.map f) := by
  have hz : ((SimplexCategory.addTop.map f).toOrderHom 0 : ℕ) = (f.toOrderHom 0 : ℕ) :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc f 0)
  have hl' := h (Fin.last _)
  rw [hl] at hl'
  intro (i : Fin (a.len + 2))
  induction i using Fin.lastCases with
  | last =>
    refine (congrArg Fin.val (SimplexCategory.addTop_map_apply_last f)).trans ?_
    rw [hz]
    change b.len + 1 = _ + (a.len + 1)
    simp only [Fin.val_last] at hl'
    omega
  | cast j =>
    refine (congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc f j)).trans ?_
    rw [hz]
    exact h j

/-- Adding the marked vertex to a last vertex inclusion gives an inert morphism. -/
theorem isInertEdge_addMarked {e : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsLastVertexEdge e) :
    NDelta.IsInertEdge ((NDelta.addMarked.{u}).app _ e) := fun k => by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact isInertMap_addTop (he.1 0) he.2

/-- The inclusion of `[0]` at the last vertex of `[1]` is a last vertex inclusion. -/
theorem isLastVertexEdge_δ_zero :
    NDelta.IsLastVertexEdge (edge.{u} (SimplexCategory.δ (0 : Fin 2))) :=
  ⟨fun _ i => by fin_cases i; rfl, rfl⟩

/-- The inclusion of `[0]` at the first vertex of `[1]` is inert but not a last vertex
inclusion. -/
theorem not_isLastVertexEdge_δ_one :
    NDelta.IsInertEdge (edge.{u} (SimplexCategory.δ (1 : Fin 2))) ∧
      ¬ NDelta.IsLastVertexEdge (edge.{u} (SimplexCategory.δ (1 : Fin 2))) :=
  ⟨fun _ i => by fin_cases i; rfl, fun h => absurd h.2 (by decide)⟩

/-- The morphism `[1] → [2]` that leaves out `1` keeps the last vertex and is no inclusion of an
interval, so it is not a last vertex inclusion. -/
theorem not_isLastVertexEdge_mul :
    ¬ NDelta.IsLastVertexEdge (edge.{u} (SimplexCategory.δ (1 : Fin 3))) :=
  fun h => absurd (h.1 0 1) (by decide)

/-- With the marked vertex added, the inclusion of `[0]` at the first vertex of `[1]` becomes
the active map `[1] → [2]`, the multiplication, and the one at the last vertex the inert map
onto the last interval. -/
theorem addMarked_edge :
    (NDelta.addMarked.{u}).app _ (edge (SimplexCategory.δ (1 : Fin 2))) =
        edge (SimplexCategory.δ (1 : Fin 3)) ∧
      (NDelta.addMarked.{u}).app _ (edge (SimplexCategory.δ (0 : Fin 2))) =
        edge (SimplexCategory.δ (0 : Fin 3)) := by
  constructor <;>
  · refine (nerveMap_app_mk₁ DeltaN.addMarked.{u}.op _).trans ?_
    refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun _ => ?_))
    ext i : 3
    fin_cases i <;> rfl

/-! ### General properties -/

section General

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- A left module is a section of `LC^⊗` over `N(Δᵒᵖ)`. -/
theorem comp_toBase [IsDeltaMonoidal 1 p] {A : NDelta.{u} 1 ⟶ C}
    {M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})} (h : IsLeftModuleObject p A M) :
    M ≫ selfTensored.toBase p = 𝟙 _ := by
  rw [selfTensored.toBase, ← Category.assoc, h.comp_toOperad, h.isAlgebra.1]

/-- The value of a left module at `[n]` is a family over `[n + 1]`, so the underlying object is
an object of `C` over `[1]`. -/
theorem source_app_over [IsDeltaMonoidal 1 p] {A : NDelta.{u} 1 ⟶ C}
    {M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})} (h : IsLeftModuleObject p A M) (n : ℕ) :
    p.app _ ((selfTensored.source p).app _ (M.app _ (NDelta.pt fun _ => ⦋n⦌))) =
      NDelta.pt fun _ => ⦋n + 1⦌ := by
  have h1 : M ≫ selfTensored.source p ≫ p = NDelta.addMarked.{u} := by
    rw [selfTensored.source_comp, ← Category.assoc, comp_toBase h, Category.id_comp]
  refine (congrArg (fun φ => φ.app _ (NDelta.pt fun _ => ⦋n⦌)) h1).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- The underlying object of a left module lies over the corolla. -/
theorem leftModuleUnderlying_over [IsDeltaMonoidal 1 p] {A : NDelta.{u} 1 ⟶ C}
    {M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})} (h : IsLeftModuleObject p A M) :
    p.app _ (leftModuleUnderlying p M) = NDelta.corolla 1 :=
  source_app_over h 0

/-- The marked source of a left module at the inclusion of `[0]` at the first vertex of `[1]`,
the action, lies over the multiplication `[1] → [2]`, and at the inclusion at the last vertex
over the inclusion of the last interval. -/
theorem source_app_edge [IsDeltaMonoidal 1 p] {A : NDelta.{u} 1 ⟶ C}
    {M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})} (h : IsLeftModuleObject p A M) :
    p.app _ ((selfTensored.source p).app _ (M.app _ (edge (SimplexCategory.δ (1 : Fin 2))))) =
        edge (SimplexCategory.δ (1 : Fin 3)) ∧
      p.app _ ((selfTensored.source p).app _ (M.app _ (edge (SimplexCategory.δ (0 : Fin 2))))) =
        edge (SimplexCategory.δ (0 : Fin 3)) := by
  have h1 : M ≫ selfTensored.source p ≫ p = NDelta.addMarked.{u} := by
    rw [selfTensored.source_comp, ← Category.assoc, comp_toBase h, Category.id_comp]
  exact ⟨(congrArg (fun φ => φ.app _ (edge (SimplexCategory.δ (1 : Fin 2)))) h1).trans
      addMarked_edge.1,
    (congrArg (fun φ => φ.app _ (edge (SimplexCategory.δ (0 : Fin 2)))) h1).trans
      addMarked_edge.2⟩

/-- `LC^⊗` is a coCartesian fibration over the base. -/
theorem isCoCartesianFibration_toBase [hp : IsDeltaMonoidal 1 p] :
    IsCoCartesianFibration (selfTensored.toBase p) :=
  selfTensored.isCoCartesianFibration_toBase hp.isCoCartesianFibration

/-- **The transport of `LC^⊗` is the tensor product.**  A coCartesian edge of `LC^⊗` over the
inclusion of `[0]` at the first vertex of `[1]` has as marked source a coCartesian edge over the
morphism `[1] → [2]` that leaves out `1`, the one that gives the tensor product of `C`: the pair
`(X, M)` goes to `X ⊗ M`. -/
theorem source_transport_act [hp : IsDeltaMonoidal 1 p]
    (e : (selfTensored p : SSet.{u}) _⦋1⦌) (he : IsCoCartesianEdge (selfTensored.toBase p) e)
    (hb : (selfTensored.toBase p).app _ e = edge (SimplexCategory.δ (1 : Fin 2))) :
    IsCoCartesianEdge p ((selfTensored.source p).app _ e) ∧
      p.app _ ((selfTensored.source p).app _ e) = edge (SimplexCategory.δ (1 : Fin 3)) :=
  ⟨selfTensored.isCoCartesianEdge_source hp.isCoCartesianFibration he,
    ((congrArg (fun φ => φ.app _ e) (selfTensored.source_comp (p := p))).trans
      (congrArg ((NDelta.addMarked.{u}).app _) hb)).trans addMarked_edge.1⟩

/-- What a left module gives: its edge at the inclusion of `[0]` at the last vertex of `[1]` is
coCartesian over the base, and its value at `[n]` is a coCartesian edge of `C` from its marked
source, over `[n + 1]`. -/
theorem module_edges [IsDeltaMonoidal 1 p] {A : NDelta.{u} 1 ⟶ C}
    {M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})} (h : IsLeftModuleObject p A M) (n : ℕ) :
    IsCoCartesianEdge (selfTensored.toBase p)
        (M.app _ (edge (SimplexCategory.δ (0 : Fin 2)))) ∧
      IsCoCartesianEdge p (ihomEdge (M.app _ (NDelta.pt fun _ => ⦋n⦌)).1) ∧
      p.app _ ((selfTensored.source p).app _ (M.app _ (NDelta.pt fun _ => ⦋n⦌))) =
        NDelta.pt fun _ => ⦋n + 1⦌ :=
  ⟨h.isCoCartesianEdge _ isLastVertexEdge_δ_zero, selfTensored.isCoCartesianEdge_vertex _,
    source_app_over h n⟩

/-- An object of `LC^⊗` is a coCartesian edge from its marked source, over the base with the
marked vertex added, to its family without the marked entry. -/
theorem objects (x : (selfTensored p : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge p (ihomEdge x.1) ∧
      p.app _ ((selfTensored.source p).app _ x) =
        (NDelta.addMarked.{u}).app _ (p.app _ ((selfTensored.toOperad p).app _ x)) :=
  ⟨selfTensored.isCoCartesianEdge_vertex x,
    congrArg (fun φ => φ.app _ x) (selfTensored.source_comp (p := p))⟩

/-- Every object over `[n + 1]` is the marked source of an object of `LC^⊗` over `[n]`. -/
theorem exists_source_eq [hp : IsDeltaMonoidal 1 p] (c : C _⦋0⦌) (n : ℕ)
    (hc : p.app _ c = NDelta.pt fun _ => ⦋n + 1⦌) :
    ∃ x : (selfTensored p : SSet.{u}) _⦋0⦌,
      (selfTensored.toBase p).app _ x = NDelta.pt (fun _ => ⦋n⦌) ∧
        (selfTensored.source p).app _ x = c := by
  obtain ⟨σ, -, h₂, h₃⟩ := selfTensored.exists_extension hp.isCoCartesianFibration
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _)
    (yonedaEquiv.symm (NDelta.pt fun _ => ⦋n⦌)) (yonedaEquiv.symm c)
    (Subcomplex.isInitialBot.hom_ext _ _)
    (by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hc]
      exact congrArg yonedaEquiv.symm (ComposableArrows.ext₀ rfl))
    (Subcomplex.isInitialBot.hom_ext _ _)
  refine ⟨yonedaEquiv σ, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₃, Equiv.apply_symm_apply]

/-- The fibre of `LC^⊗` over `[n]` is `A^{×n} × A`, for `A` the underlying infinity-category: the
marked source followed by the functors of the `n + 1` cells is an equivalence. -/
theorem fibre_eq_members [IsDeltaMonoidal 1 p] (n : ℕ) :
    ∃ (G : (fibre (selfTensored.toBase p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
        fibre p (NDelta.pt fun _ => ⦋n + 1⦌))
      (F : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌) →
        ((fibre p (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre p (NDelta.corolla 1))),
      G ≫ (fibre p _).ι = (fibre (selfTensored.toBase p) _).ι ≫ selfTensored.source p ∧
        (∀ c, IsAssociatedFunctor p (NDelta.cellEdge _ c) (F c)) ∧
          IsEquivalence (G ≫ Pi.lift F) :=
  FoundationalLemmas.SelfTensoredFibres.exists_isEquivalence_members n

/-! ### An algebra as a module over itself -/

/-- The edge classified by the image of a map into the edges is the image of the edge. -/
theorem ihomEdge_map {X Y : SSet.{u}} (g : X ⟶ Y) (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    ihomEdge (((ihom (Δ[1] : SSet.{u})).map g).app _ v) = g.app _ (ihomEdge v) := by
  rw [ihomEdge, ihomEdge, ← SSet.yonedaEquiv_comp, Category.assoc, ← ihom.ev_naturality,
    lift_whiskerLeft_assoc, const_comp]

/-- The edge of the forgetting of the marked vertex at an object is inert. -/
theorem isInertEdge_markedArrow (y : (NDelta.{u} 1) _⦋0⦌) :
    NDelta.IsInertEdge (ihomEdge ((NDelta.markedArrow.{u}).app _ y)) := by
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective y
  have h : ihomEdge ((NDelta.markedArrow.{u}).app _ (ComposableArrows.mk₀ x)) =
      ComposableArrows.mk₁
        ((NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _).app x) := by
    refine (ihomEdge_app NDelta.markedArrow _).trans ?_
    rw [NDelta.markedArrow, MonoidalClosed.uncurry_curry]
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)).trans
      (component_nerveHomotopy _ x)
    rw [comp_lift, lift_snd, lift_fst]
    rfl
  rw [h]
  intro k i
  change ((Fin.last _).succAbove i : ℕ) = ((Fin.last _).succAbove 0 : ℕ) + i
  rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply, Fin.val_castSucc, Fin.val_castSucc,
    Fin.val_zero, zero_add]

variable [hp : IsDeltaMonoidal 1 p] {A : NDelta.{u} 1 ⟶ C}

/-- **Every algebra is a left module over itself.**  The underlying object is that of the
algebra and the action is the multiplication. -/
theorem exists_regular_module (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A) :
    ∃ M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u}), IsLeftModuleObject p A M ∧
      M ≫ selfTensored.source p = NDelta.addMarked ≫ A ∧
      leftModuleUnderlying p M = A.app _ (NDelta.corolla 1) ∧
      (selfTensored.source p).app _ (M.app _ (edge (SimplexCategory.δ (1 : Fin 2)))) =
        A.app _ (edge (SimplexCategory.δ (1 : Fin 3))) := by
  let k : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    NDelta.markedArrow ≫ (ihom (Δ[1] : SSet.{u})).map A
  have hend : ∀ i, k ≫ arrowEnd C i = (NDelta.markedArrow ≫ arrowEnd _ i) ≫ A := fun i => by
    rw [Category.assoc, map_arrowEnd, Category.assoc]
  have h1 : k ≫ arrowEnd C 1 = A := by
    rw [hend, NDelta.markedArrow_arrowEnd_one, Category.id_comp]
  have h0 : k ≫ arrowEnd C 0 = NDelta.addMarked ≫ A := by
    rw [hend, NDelta.markedArrow_arrowEnd_zero]
  have hle : Subcomplex.range k ≤ selfTensored p := by
    refine selfTensored.range_le k ?_ fun y => ?_
    · rw [← Category.assoc, h1, hA.1, Category.id_comp, Category.assoc, ← Functor.map_comp,
        hA.1, CategoryTheory.Functor.map_id, Category.comp_id]
    · rw [show k.app _ y = ((ihom (Δ[1] : SSet.{u})).map A).app _
        ((NDelta.markedArrow.{u}).app _ y) from rfl, ihomEdge_map]
      exact hA.2 _ (isCoCartesianEdge_id _) (isInertEdge_markedArrow y)
  have hs : Subcomplex.lift k hle ≫ selfTensored.source p = NDelta.addMarked ≫ A := by
    rw [selfTensored.source, Subcomplex.lift_ι_assoc, h0]
  refine ⟨Subcomplex.lift k hle, ⟨hA, ?_, fun e he => ?_⟩, hs, ?_, ?_⟩
  · rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, h1]
  · refine selfTensored.isCoCartesianEdge_toBase hp.isCoCartesianFibration ?_
    rw [show (selfTensored.source p).app _ ((Subcomplex.lift k hle).app _ e) =
      A.app _ ((NDelta.addMarked.{u}).app _ e) from congrArg (fun φ => φ.app _ e) hs]
    exact hA.2 _ (isCoCartesianEdge_id _) (isInertEdge_addMarked he)
  · exact (congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌)) hs).trans
      (congrArg (A.app _) (nerveMap_app_mk₀ DeltaN.addMarked.{u}.op _))
  · exact (congrArg (fun φ => φ.app (op ⦋1⦌) (edge (SimplexCategory.δ (1 : Fin 2)))) hs).trans
      (congrArg (A.app _) addMarked_edge.1)

end General

/-! ### Modules in the types with the disjoint union -/

section Types

/-- The last, marked cell of an interval with the marked vertex added. -/
noncomputable def marked (x : (DeltaN.{1} 1)ᵒᵖ) :
    Fin ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).obj x).card :=
  DeltaN.cellEquiv (DeltaN.addMarked.{1}.obj x.unop).shape fun k => Fin.last (x.unop.shape k).len

/-- For a map of the simplex category with the marked vertex added the marked cell goes to the
marked cell. -/
theorem cut_addMarked_marked {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) :
    (DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f (marked x) = some (marked y) := by
  refine (DeltaN.cut_map_eq_some_iff (DeltaN.addMarked.map f.unop) _ _).2 fun k => ?_
  change (SimplexCategory.addTop.map (f.unop k)).toOrderHom (Fin.last _).castSucc ≤
    (Fin.last _).castSucc ∧ (Fin.last ((x.unop.shape k).len + 1)) ≤
      (SimplexCategory.addTop.map (f.unop k)).toOrderHom (Fin.last _)
  constructor
  · exact le_of_eq_of_le (SimplexCategory.addTop_map_apply_castSucc (f.unop k) _)
      (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _))
  · exact (SimplexCategory.addTop_map_apply_last (f.unop k)).ge

/-- The marked cell goes to the base point when the marked vertex is left out. -/
theorem cut_skipMarked_marked (x : (DeltaN.{1} 1)ᵒᵖ) :
    (DeltaN.cut 1).map ((NatTrans.op DeltaN.skipMarked.{1} :
      DeltaN.addMarked.op ⟶ 𝟭 _).app x) (marked x) = none := by
  refine (DeltaN.cut_map_eq_none_iff (DeltaN.skipMarked.{1}.app x.unop) _).2 fun d h => ?_
  have h2 : ((Fin.last (x.unop.shape 0).len).succ : ℕ) ≤
      ((Fin.last ((x.unop.shape 0).len + 1)).succAbove (d 0).succ : ℕ) := (h 0).2
  rw [Fin.succAbove_last_apply, Fin.val_castSucc, Fin.val_succ, Fin.val_succ, Fin.val_last] at h2
  have hd : (d 0 : ℕ) < (x.unop.shape 0).len := (d 0).2
  omega

variable (G : (DeltaN.{1} 1)ᵒᵖ ⥤ Type)

/-- The families with the value of `G` as marked member and all other members empty. -/
noncomputable def moduleFam : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeFam where
  obj x := ⟨((DeltaN.addMarked.op ⋙ DeltaN.cut 1).obj x).card,
    fun i => PLift (i = marked x) × G.obj x⟩
  map {_ y} f := ⟨((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f,
      fun z => some ⟨marked y, ⟨rfl⟩, G.map f z.2.2⟩),
    fun z => (cut_addMarked_marked f).symm.trans
      (congrArg ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f) z.2.1.down.symm)⟩
  map_id x := TypeFam.hom_ext ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map_id x) (funext fun z => by
    obtain ⟨i, ⟨hi⟩, g⟩ := z
    obtain rfl : i = marked x := hi
    simp only [CategoryTheory.Functor.map_id]
    rfl)
  map_comp f g := TypeFam.hom_ext ((DeltaN.addMarked.op ⋙ DeltaN.cut 1).map_comp f g)
    (funext fun w => by
      simp only [CategoryTheory.Functor.map_comp]
      rfl)

/-- The forgetting of the marked member, to the families of empty types. -/
noncomputable def forgetMarked :
    moduleFam G ⟶ TypeFam.constFam (DeltaN.cut.{1} 1) PEmpty where
  app x := ⟨((DeltaN.cut 1).map ((NatTrans.op DeltaN.skipMarked.{1} :
      DeltaN.addMarked.op ⟶ 𝟭 _).app x), fun _ => none),
    fun z => (cut_skipMarked_marked x).symm.trans (congrArg _ z.2.1.down.symm)⟩
  naturality _ _ f := TypeFam.hom_ext
    (((DeltaN.cut 1).map_comp _ _).symm.trans
      ((congrArg (DeltaN.cut 1).map ((NatTrans.op DeltaN.skipMarked.{1} :
        DeltaN.addMarked.op ⟶ 𝟭 _).naturality f)).trans ((DeltaN.cut 1).map_comp _ _)))
    (funext fun _ => rfl)

/-- The types with one tensor product, the disjoint union. -/
noncomputable abbrev types : pullback TypeFam.proj (NDelta.cut.{1} 1) ⟶ NDelta.{1} 1 :=
  TypeFam.deltaProj 1

/-- The types with one tensor product form a monoidal infinity-category. -/
theorem isDeltaMonoidal_types : IsDeltaMonoidal 1 types :=
  TypeFam.isDeltaMonoidal_deltaProj 1

attribute [local instance] isDeltaMonoidal_types

/-- The empty algebra, the unit of the disjoint union. -/
noncomputable abbrev emptyAlg : NDelta.{1} 1 ⟶ pullback TypeFam.proj (NDelta.cut.{1} 1) :=
  TypeFam.constMap (Φ := DeltaN.cut.{1} 1) (TypeFam.isPullback_deltaProj 1) PEmpty (𝟭 _)

/-- The map out of the cylinder on the base given by the forgetting of the marked member. -/
noncomputable def homotopy : nerve (DeltaN.{1} 1)ᵒᵖ ⊗ Δ[1] ⟶
    pullback TypeFam.proj (NDelta.cut.{1} 1) :=
  (TypeFam.isPullback_deltaProj 1).lift (nerveHomotopy (forgetMarked G))
    (nerveHomotopy (NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _)) (by
      refine (nerveHomotopy_comp_nerveMap_eq_whiskerRight (forgetMarked G) TypeFam.index).trans
        (Eq.trans ?_ (nerveHomotopy_comp_nerveMap_eq_whiskerRight
          (NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _) (DeltaN.cut 1)).symm)
      rfl)

/-- The homotopy over the finite families of types. -/
theorem homotopy_fst : homotopy G ≫ TypeFam.deltaFst 1 = nerveHomotopy (forgetMarked G) :=
  (TypeFam.isPullback_deltaProj 1).lift_fst _ _ _

/-- The homotopy over the base. -/
theorem homotopy_snd : homotopy G ≫ types =
    nerveHomotopy (NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _) :=
  (TypeFam.isPullback_deltaProj 1).lift_snd _ _ _

/-- Every functor `G` to types gives a section of `LC^⊗` over the empty algebra with marked
entries the values of `G`. -/
theorem exists_section :
    ∃ M : NDelta.{1} 1 ⟶ (selfTensored types : SSet.{1}),
      M ≫ selfTensored.toOperad types = emptyAlg ∧
        (M ≫ selfTensored.source types) ≫ TypeFam.deltaFst 1 = nerveMap (moduleFam G) ∧
        (M ≫ selfTensored.source types) ≫ types = NDelta.addMarked := by
  have sq := TypeFam.isPullback_deltaProj 1
  let k : NDelta.{1} 1 ⟶ (ihom (Δ[1] : SSet.{1})).obj _ :=
    MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ homotopy G)
  have hkp : k ≫ (ihom (Δ[1] : SSet.{1})).map types = NDelta.markedArrow := by
    rw [← MonoidalClosed.curry_natural_right, NDelta.markedArrow]
    refine congrArg MonoidalClosed.curry ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) (homotopy_snd G)
  have h1 : k ≫ arrowEnd _ 1 = emptyAlg := by
    rw [curry_arrowEnd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    change ι₁ ≫ homotopy G = emptyAlg
    apply sq.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (homotopy_fst G)).trans
        ((ι₁_nerveHomotopy _).trans (TypeFam.constMap_fst sq PEmpty (𝟭 _)).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (homotopy_snd G)).trans
        ((ι₁_nerveHomotopy _).trans (TypeFam.constMap_snd sq PEmpty (𝟭 _)).symm))
  have h0 : k ≫ arrowEnd _ 0 = ι₀ ≫ homotopy G := by
    rw [curry_arrowEnd]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    rfl
  have hle : Subcomplex.range k ≤ selfTensored types := by
    refine selfTensored.range_le k ?_ fun y => ?_
    · rw [hkp, ← Category.assoc, h1]
      exact (congrArg (· ≫ NDelta.markedArrow) (TypeFam.constMap_snd sq PEmpty (𝟭 _))).trans
        (Category.id_comp _) |>.symm
    · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective y
      have h : ihomEdge (k.app _ (ComposableArrows.mk₀ x)) = SSet.yonedaEquiv
          (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ homotopy G) := by
        refine (ihomEdge_app k _).trans ?_
        rw [MonoidalClosed.uncurry_curry]
        refine congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)
        rw [comp_lift, lift_snd, lift_fst]
        rfl
      rw [h]
      refine IsCoCartesianEdge.of_isPullback sq ?_
      rw [← SSet.yonedaEquiv_comp, Category.assoc, homotopy_fst,
        component_nerveHomotopy]
      exact TypeFam.isCoCartesianEdge_of_bijective _ fun z => z.2.elim
  refine ⟨Subcomplex.lift k hle, ?_, ?_, ?_⟩
  · rw [selfTensored.toOperad, Subcomplex.lift_ι_assoc, h1]
  · rw [selfTensored.source, Subcomplex.lift_ι_assoc, h0]
    exact (Category.assoc _ _ _).trans
      ((congrArg (ι₀ ≫ ·) (homotopy_fst G)).trans (ι₀_nerveHomotopy _))
  · rw [selfTensored.source, Subcomplex.lift_ι_assoc, h0]
    exact (Category.assoc _ _ _).trans
      ((congrArg (ι₀ ≫ ·) (homotopy_snd G)).trans (ι₀_nerveHomotopy _))

/-- **Every type is a module over the unit.**  For a constant functor the section is a left
module over the empty algebra, with the type as underlying object. -/
theorem exists_module (W : Type) :
    ∃ M : NDelta.{1} 1 ⟶ (selfTensored types : SSet.{1}),
      IsLeftModuleObject types emptyAlg M ∧ ∃ X : TypeFam,
        (TypeFam.deltaFst 1).app _ (leftModuleUnderlying types M) = nerveEquiv.symm X ∧
          Nonempty (X.total ≃ W) := by
  obtain ⟨M, h1, h2, h3⟩ := exists_section ((Functor.const (DeltaN.{1} 1)ᵒᵖ).obj W)
  let z : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  refine ⟨M, ⟨TypeFam.isDeltaAlg_constMap _ PEmpty (𝟭 _), h1, fun e _ => ?_⟩,
    (moduleFam ((Functor.const _).obj W)).obj z, ?_,
    ⟨{ toFun := fun a => a.2.2
       invFun := fun w => ⟨marked z, ⟨rfl⟩, w⟩
       left_inv := ?_
       right_inv := fun _ => rfl }⟩⟩
  · refine selfTensored.isCoCartesianEdge_toBase
      isDeltaMonoidal_types.isCoCartesianFibration
      (IsCoCartesianEdge.of_isPullback (TypeFam.isPullback_deltaProj 1) ?_)
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    rw [show (TypeFam.deltaFst 1).app (op ⦋1⦌) ((selfTensored.source types).app (op ⦋1⦌)
        (M.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) = _ from
      (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) h2).trans
        (nerveMap_app_mk₁ _ f)]
    refine TypeFam.isCoCartesianEdge_of_bijective _ ?_
    rintro ⟨i, ⟨hi⟩, g⟩
    obtain rfl : i = marked y := hi
    refine ⟨⟨marked x, ⟨rfl⟩, g⟩, rfl, ?_⟩
    rintro ⟨j, ⟨hj⟩, g'⟩ h
    obtain rfl : j = marked x := hj
    have h' := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2)
    change g' = g at h'
    rw [h']
  · exact (congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌)) h2).trans
      (nerveMap_app_mk₀ _ _)
  · rintro ⟨i, ⟨hi⟩, w⟩
    obtain rfl : i = marked z := hi
    rfl

/-- An edge of the families of types has injective partial map. -/
def InjEdge (e : (nerve TypeFam) _⦋1⦌) : Prop :=
  Function.Injective (ComposableArrows.hom e).1.2

/-- The first edge of a triangle has injective partial map if the long edge has. -/
theorem injEdge_of_triangle (σ : (nerve TypeFam) _⦋2⦌) (h : InjEdge ((nerve TypeFam).δ 1 σ)) :
    InjEdge ((nerve TypeFam).δ 2 σ) := fun x₁ x₂ hx => by
  refine h ?_
  let s : ComposableArrows TypeFam 2 := σ
  have e : s.map' 0 2 = s.map' 0 1 ≫ s.map' 1 2 := s.map'_comp 0 1 2
  change (s.map' 0 2).1.2 x₁ = (s.map' 0 2).1.2 x₂
  rw [e]
  have hx' : (s.map' 0 1).1.2 x₁ = (s.map' 0 1).1.2 x₂ := hx
  exact congrArg (fun t => Option.bind t (s.map' 1 2).1.2) hx'

/-- **A section that is not a left module.**  The section of the functor represented by `[1]`
lies over the empty algebra but sends the inclusion of `[0]` at the last vertex of `[1]` to an
edge that is not coCartesian over the base. -/
theorem exists_section_not_module :
    ∃ M : NDelta.{1} 1 ⟶ (selfTensored types : SSet.{1}),
      IsDeltaAlg (𝟙 (NDelta.{1} 1)) types emptyAlg ∧
        M ≫ selfTensored.toOperad types = emptyAlg ∧ ¬ IsLeftModuleObject types emptyAlg M := by
  let G : (DeltaN.{1} 1)ᵒᵖ ⥤ Type := yoneda.obj (DeltaN.of fun _ => ⦋1⦌)
  have hp := isDeltaMonoidal_types.isCoCartesianFibration
  have sq := TypeFam.isPullback_deltaProj 1
  obtain ⟨M, h1, h2, h3⟩ := exists_section G
  refine ⟨M, TypeFam.isDeltaAlg_constMap _ PEmpty (𝟭 _), h1, fun hM => ?_⟩
  let x : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋1⦌)
  let y : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋0⦌)
  let f : x ⟶ y := Quiver.Hom.op (fun _ => SimplexCategory.δ (0 : Fin 2))
  let e : (NDelta.{1} 1) _⦋1⦌ := ComposableArrows.mk₁ f
  have he : IsCoCartesianEdge (selfTensored.toBase types) (M.app _ e) :=
    hM.isCoCartesianEdge e isLastVertexEdge_δ_zero
  have hbase : (selfTensored.toBase types).app _ (M.app _ e) = e :=
    congrArg (fun φ => φ.app (op ⦋1⦌) e) (comp_toBase hM)
  -- a competing edge, whose partial map is injective
  let α := (DeltaN.addMarked.op ⋙ DeltaN.cut 1).map f
  let t : (nerve TypeFam) _⦋1⦌ :=
    ComposableArrows.mk₁ (TypeFam.toPush α ((moduleFam G).obj x).mem)
  obtain ⟨a, ha₁, ha₂⟩ := exists_app_of_isPullback sq t ((NDelta.addMarked.{1}).app _ e)
    (by
      refine (nerveMap_app_mk₁ TypeFam.index _).trans ?_
      exact ((congrArg ((NDelta.cut 1).app _) (nerveMap_app_mk₁ DeltaN.addMarked.op f)).trans
        (nerveMap_app_mk₁ (DeltaN.cut 1) _)).symm)
  have hstart : (pullback TypeFam.proj (NDelta.cut.{1} 1)).δ 1 a =
      (selfTensored.source types).app _ ((selfTensored types : SSet.{1}).δ 1 (M.app _ e)) := by
    refine app_ext_of_isPullback sq ?_ ?_
    · refine (δ_naturality_apply (TypeFam.deltaFst 1) 1 a).trans
        ((congrArg ((nerve TypeFam).δ 1) ha₁).trans ?_)
      refine Eq.trans ?_ ((δ_naturality_apply (M ≫ selfTensored.source types ≫ TypeFam.deltaFst 1)
        1 e).symm.trans
          (congrArg (fun z => (selfTensored.source types ≫ TypeFam.deltaFst 1).app _ z)
          (δ_naturality_apply M 1 e)))
      refine Eq.trans ?_ (congrArg (fun φ => (nerve TypeFam).δ 1 (φ.app (op ⦋1⦌) e))
        (h2.symm.trans (Category.assoc _ _ _)))
      refine Eq.trans ?_ (congrArg ((nerve TypeFam).δ 1) (nerveMap_app_mk₁ (moduleFam G) f)).symm
      exact ComposableArrows.ext₀ rfl
    · refine (δ_naturality_apply types 1 a).trans
        ((congrArg ((NDelta.{1} 1).δ 1) ha₂).trans ?_)
      refine Eq.trans ?_ ((δ_naturality_apply (M ≫ selfTensored.source types ≫ types)
        1 e).symm.trans (congrArg (fun z => (selfTensored.source types ≫ types).app _ z)
          (δ_naturality_apply M 1 e)))
      exact congrArg (fun φ => (NDelta.{1} 1).δ 1 (φ.app (op ⦋1⦌) e))
        (h3.symm.trans (Category.assoc _ _ _))
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := selfTensored.exists_edge_source hp
    ((selfTensored types : SSet.{1}).δ 1 (M.app _ e)) e
    ((congrArg ((NDelta.{1} 1).δ 1) hbase).symm.trans
      (δ_naturality_apply (selfTensored.toBase types) 1 _).symm) a hstart ha₂
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := he.exists_two_simplex u hu₁ ((NDelta.{1} 1).σ 1 e)
    ((δ_comp_σ_succ_apply 1 e).trans hbase.symm)
    ((δ_comp_σ_self_apply 1 e).trans hu₂.symm)
  let F := selfTensored.source types ≫ TypeFam.deltaFst 1
  have e₁ : (nerve TypeFam).δ 1 (F.app _ σ) = t :=
    (δ_naturality_apply F 1 σ).symm.trans ((congrArg (F.app _) hσ₁).trans
      ((congrArg ((TypeFam.deltaFst 1).app _) hu₃).trans ha₁))
  have e₂ : (nerve TypeFam).δ 2 (F.app _ σ) = ComposableArrows.mk₁ ((moduleFam G).map f) :=
    (δ_naturality_apply F 2 σ).symm.trans ((congrArg (F.app _) hσ₂).trans
      ((congrArg (fun φ => φ.app (op ⦋1⦌) e) h2).trans (nerveMap_app_mk₁ _ f)))
  have hinj : InjEdge (ComposableArrows.mk₁ ((moduleFam G).map f)) := by
    rw [← e₂]
    refine injEdge_of_triangle _ ?_
    rw [e₁]
    rintro ⟨i, ⟨hi⟩, g⟩ z h
    obtain rfl : i = marked x := hi
    exact (TypeFam.eq_of_toPushFun_eq_some α _ (h.symm.trans (TypeFam.toPushFun_mk α
      ((moduleFam G).obj x).mem ⟨marked x, cut_addMarked_marked f⟩ (⟨rfl⟩, g)))).symm
  let g₀ : G.obj x := fun _ => 𝟙 ⦋1⦌
  let g₁ : G.obj x := fun _ => SimplexCategory.const ⦋1⦌ ⦋1⦌ 1
  have hg : G.map f g₀ = G.map f g₁ := funext fun _ => by
    ext i : 3
    fin_cases i
    rfl
  have h := @hinj ⟨marked x, ⟨rfl⟩, g₀⟩ ⟨marked x, ⟨rfl⟩, g₁⟩
    (congrArg (fun g => some (⟨marked y, ⟨rfl⟩, g⟩ : ((moduleFam G).obj y).total)) hg)
  have h' : g₀ = g₁ := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj h).2)
  have h'' := congrArg (fun g : DeltaN.of (fun _ => ⦋1⦌) ⟶ DeltaN.of (fun _ => ⦋1⦌) =>
    (g 0).toOrderHom 0) h'
  exact absurd h'' (by decide)

end Types

/-! ### Monoids acting on types -/

section Actions

open FoundationalLemmas.MonoidAction

attribute [local instance] isDeltaMonoidal_prodTypes

/-- A monoid acting on a type from the left is a left module over the algebra of the monoid in
the types with the cartesian product, and the type is the underlying object. -/
theorem exists_action_module (M X : Type) [Monoid M] [MulAction M X] :
    ∃ m : NDelta.{1} 1 ⟶ (selfTensored prodTypes : SSet.{1}),
      IsLeftModuleObject prodTypes (monoidAlg M) m ∧ ∃ W : TypeProd,
        prodFst.app _ (leftModuleUnderlying prodTypes m) = nerveEquiv.symm W ∧
          ∃ i, Nonempty (W.mem i ≃ X) :=
  ⟨_, isLeftModuleObject_actionModule M X, _, leftModuleUnderlying_actionModule M X, _,
    ⟨underlyingEquiv M X⟩⟩

/-- The module keeps the order of the factors: for the permutations of three points acting on
the points, the marked source of the value of the module at the morphism `[0] → [2]` is the map
that takes two factors `g`, `h` and a point `a` to `(g * h) • a`, and it is not the map to
`h • g • a`. -/
theorem action_order :
    IsLeftModuleObject prodTypes (monoidAlg (Equiv.Perm (Fin 3)))
        (actionModule (Equiv.Perm (Fin 3)) (Fin 3)) ∧
      prodFst.app (op ⦋1⦌) ((selfTensored.source prodTypes).app (op ⦋1⦌)
          ((actionModule (Equiv.Perm (Fin 3)) (Fin 3)).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))))) =
        ComposableArrows.mk₁ ((actionFam (Equiv.Perm (Fin 3)) (Fin 3)).map
          (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))) ∧
      (∀ v, underlyingEquiv (Equiv.Perm (Fin 3)) (Fin 3)
        (((actionFam (Equiv.Perm (Fin 3)) (Fin 3)).map
          (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))).map (markedCell (obj 0)) v) =
      (slotEquivFactor Nat.zero_lt_two (v (cell₂ _ _ 0) (index_act_two _ _ 0)) *
          slotEquivFactor Nat.one_lt_two (v (cell₂ _ _ 1) (index_act_two _ _ 1))) •
        slotEquivElement 2 (v (cell₂ _ _ 2) (index_act_two _ _ 2))) ∧
      ∃ v, underlyingEquiv (Equiv.Perm (Fin 3)) (Fin 3)
        (((actionFam (Equiv.Perm (Fin 3)) (Fin 3)).map
          (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))).map (markedCell (obj 0)) v) ≠
        slotEquivFactor Nat.one_lt_two (v (cell₂ _ _ 1) (index_act_two _ _ 1)) •
          slotEquivFactor Nat.zero_lt_two (v (cell₂ _ _ 0) (index_act_two _ _ 0)) •
            slotEquivElement 2 (v (cell₂ _ _ 2) (index_act_two _ _ 2)) :=
  ⟨isLeftModuleObject_actionModule _ _, actionModule_source_app _ _ _,
    fun v => actionModule_act_two _ _ v, exists_act_two_ne_swapped⟩

/-- The coCartesian condition is only for the last vertex inclusions: the module of a monoid
with an element other than one is a left module, and neither the edge of `[1] → [2]` that leaves
out `1` (the multiplication) nor that of `[0] → [1]` at the first vertex (the action) goes to a
coCartesian edge. -/
theorem action_edges_not_isCoCartesianEdge (M X : Type) [Monoid M] [MulAction M X] (m : M)
    (hm : m ≠ 1) (a : X) :
    IsLeftModuleObject prodTypes (monoidAlg M) (actionModule M X) ∧
      ¬ IsCoCartesianEdge (selfTensored.toBase prodTypes)
        ((actionModule M X).app _ (edge (SimplexCategory.δ (1 : Fin 3)))) ∧
      ¬ IsCoCartesianEdge (selfTensored.toBase prodTypes)
        ((actionModule M X).app _ (edge (SimplexCategory.δ (1 : Fin 2)))) :=
  ⟨isLeftModuleObject_actionModule M X, not_isCoCartesianEdge_mul M X m hm a,
    not_isCoCartesianEdge_act M X m hm a⟩

/-- The unit of the algebra acts by the identity: the marked source of the module of a monoid at
the morphism `[1] → [0]` is the map that takes a point `a` to the pair of `1` and `a`. -/
theorem action_unit (M X : Type) [Monoid M] [MulAction M X] :
    IsLeftModuleObject prodTypes (monoidAlg M) (actionModule M X) ∧
      prodFst.app (op ⦋1⦌) ((selfTensored.source prodTypes).app (op ⦋1⦌)
          ((actionModule M X).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (arrow (SimplexCategory.σ (0 : Fin 1)))))) =
        ComposableArrows.mk₁ ((actionFam M X).map (arrow (SimplexCategory.σ (0 : Fin 1)))) ∧
      ∀ v w, slotEquivFactor Nat.zero_lt_one
          (((actionFam M X).map (arrow (SimplexCategory.σ (0 : Fin 1)))).map (cell₁ M X 0) v) =
            1 ∧
        slotEquivElement 1
          (((actionFam M X).map (arrow (SimplexCategory.σ (0 : Fin 1)))).map (cell₁ M X 1) w) =
            underlyingEquiv M X (w (markedCell (obj 0)) (index_unit M X)) :=
  ⟨isLeftModuleObject_actionModule M X, actionModule_source_app M X _,
    fun v w => actionModule_unit M X v w⟩

/-- The permutations of three points. -/
abbrev S₃ : Type := Equiv.Perm (Fin 3)

/-- The map of families of the module of the permutations of three points at the morphism
`[0] → [2]`. -/
noncomputable abbrev actTwo :=
  (actionFam S₃ (Fin 3)).map (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))

/-- An argument of the map at the morphism `[0] → [2]`: two factors and a point. -/
abbrev ActTwoInput : Type :=
  ∀ i, actTwo.index i = some (markedCell (obj 0)) → ((actionFam S₃ (Fin 3)).obj (obj 2)).mem i

/-- The point to which an argument of the map at the morphism `[0] → [2]` is taken. -/
noncomputable def actTwoValue (v : ActTwoInput) : Fin 3 :=
  underlyingEquiv S₃ (Fin 3) (actTwo.map (markedCell (obj 0)) v)

/-- The two factors and the point of an argument of the map at the morphism `[0] → [2]`. -/
noncomputable def actTwoParts (v : ActTwoInput) : S₃ × S₃ × Fin 3 :=
  (slotEquivFactor Nat.zero_lt_two (v (cell₂ _ _ 0) (index_act_two _ _ 0)),
    slotEquivFactor Nat.one_lt_two (v (cell₂ _ _ 1) (index_act_two _ _ 1)),
    slotEquivElement 2 (v (cell₂ _ _ 2) (index_act_two _ _ 2)))

/-- The module of the permutations of three points takes `g`, `h`, `a` to `(g * h) • a`, and
not always to `h • g • a`. -/
theorem action_order_values :
    IsLeftModuleObject prodTypes (monoidAlg S₃) (actionModule S₃ (Fin 3)) ∧
      (∀ v, actTwoValue v = ((actTwoParts v).1 * (actTwoParts v).2.1) • (actTwoParts v).2.2) ∧
      ∃ v, actTwoValue v ≠ (actTwoParts v).2.1 • (actTwoParts v).1 • (actTwoParts v).2.2 :=
  ⟨action_order.1, action_order.2.2.1, action_order.2.2.2⟩

/-- The map of the previous test is the marked source of the value of the module at the morphism
`[0] → [2]`. -/
theorem action_order_source :
    IsLeftModuleObject prodTypes (monoidAlg S₃) (actionModule S₃ (Fin 3)) ∧
      prodFst.app (op ⦋1⦌) ((selfTensored.source prodTypes).app (op ⦋1⦌)
          ((actionModule S₃ (Fin 3)).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))))) =
        ComposableArrows.mk₁ actTwo :=
  ⟨action_order.1, action_order.2.1⟩

/-- The map of families of the module of a monoid at the morphism `[1] → [0]`, the unit. -/
noncomputable abbrev unitMap (M X : Type) [Monoid M] [MulAction M X] :=
  (actionFam M X).map (arrow (SimplexCategory.σ (0 : Fin 1)))

/-- The unit inserts the factor `1`. -/
theorem action_unit_factor (M X : Type) [Monoid M] [MulAction M X] :
    IsLeftModuleObject prodTypes (monoidAlg M) (actionModule M X) ∧
      ∀ v, slotEquivFactor Nat.zero_lt_one ((unitMap M X).map (cell₁ M X 0) v) = 1 :=
  ⟨(action_unit M X).1, fun _ => intervalProd_self _ _⟩

/-- The unit keeps the point. -/
theorem action_unit_point (M X : Type) [Monoid M] [MulAction M X] :
    IsLeftModuleObject prodTypes (monoidAlg M) (actionModule M X) ∧
      ∀ w, slotEquivElement 1 ((unitMap M X).map (cell₁ M X 1) w) =
        underlyingEquiv M X (w (markedCell (obj 0)) (index_unit M X)) := by
  refine ⟨(action_unit M X).1, fun w => ((action_unit M X).2.2 (fun i _ => ?_) w).2⟩
  obtain rfl : i = markedCell (obj 0) := Fin.ext (Nat.lt_one_iff.1 i.2)
  exact w _ (index_unit M X)

/-- A left module whose marked sources at the two inclusions of `[0]` in `[1]` lie over the
multiplication and over the last interval, and whose edges at the multiplication `[1] → [2]` and at
the action, the inclusion at the first vertex, are not coCartesian: only inclusions of intervals
that keep the last vertex are asked to be. -/
theorem exists_module_active_edges :
    ∃ (C : SSet.{1}) (p : C ⟶ NDelta.{1} 1) (_ : IsDeltaMonoidal 1 p) (A : NDelta.{1} 1 ⟶ C)
      (M : NDelta.{1} 1 ⟶ (selfTensored p : SSet.{1})), IsLeftModuleObject p A M ∧
      p.app _ ((selfTensored.source p).app _ (M.app _ (edge (SimplexCategory.δ (1 : Fin 2))))) =
        edge (SimplexCategory.δ (1 : Fin 3)) ∧
      p.app _ ((selfTensored.source p).app _ (M.app _ (edge (SimplexCategory.δ (0 : Fin 2))))) =
        edge (SimplexCategory.δ (0 : Fin 3)) ∧
      ¬ IsCoCartesianEdge (selfTensored.toBase p)
          (M.app _ (edge (SimplexCategory.δ (1 : Fin 3)))) ∧
      ¬ IsCoCartesianEdge (selfTensored.toBase p)
          (M.app _ (edge (SimplexCategory.δ (1 : Fin 2)))) := by
  have h := action_edges_not_isCoCartesianEdge (Equiv.Perm (Fin 3)) (Fin 3) (Equiv.swap 0 1)
    (by decide) 0
  exact ⟨_, prodTypes, inferInstance, _, _, h.1, (source_app_edge h.1).1, (source_app_edge h.1).2,
    h.2⟩

/-- Some left module has an edge at the action, the inclusion of `[0]` at the first vertex of
`[1]`, that is not coCartesian. -/
theorem exists_module_action_edge :
    ∃ (C : SSet.{1}) (p : C ⟶ NDelta.{1} 1) (_ : IsDeltaMonoidal 1 p) (A : NDelta.{1} 1 ⟶ C)
      (M : NDelta.{1} 1 ⟶ (selfTensored p : SSet.{1})), IsLeftModuleObject p A M ∧
      ¬ IsCoCartesianEdge (selfTensored.toBase p)
          (M.app _ (edge (SimplexCategory.δ (1 : Fin 2)))) :=
  let ⟨C, p, hp, A, M, h, _, _, _, hn⟩ := exists_module_active_edges
  ⟨C, p, hp, A, M, h, hn⟩

/-- A module over one algebra need not be a module over another one with the same objects: two
monoid structures on the truth values. -/
theorem exists_same_objects_not_module :
    ∃ (C : SSet.{1}) (p : C ⟶ NDelta.{1} 1) (_ : IsDeltaMonoidal 1 p)
      (A A' : NDelta.{1} 1 ⟶ C) (M : NDelta.{1} 1 ⟶ (selfTensored p : SSet.{1})),
      IsLeftModuleObject p A M ∧ IsDeltaAlg (𝟙 (NDelta.{1} 1)) p A' ∧
      (∀ v, A.app (op ⦋0⦌) v = A'.app (op ⦋0⦌) v) ∧ ¬ IsLeftModuleObject p A' M := by
  obtain ⟨A, A', M, h, hA', -, hv, hne⟩ := exists_same_objects
  exact ⟨_, prodTypes, inferInstance, A, A', M, h, hA', hv,
    fun h' => hne (h.comp_toOperad.symm.trans h'.comp_toOperad)⟩

end Actions

/-! ### The three conditions are independent -/

section Independence

attribute [local instance] isDeltaMonoidal_types DeltaMonoidalSanity.isDeltaMonoidal_id

/-- The coCartesian condition does not follow from lying over an algebra. -/
theorem exists_not_module :
    ∃ (C : SSet.{1}) (p : C ⟶ NDelta.{1} 1) (_ : IsDeltaMonoidal 1 p) (A : NDelta.{1} 1 ⟶ C)
      (M : NDelta.{1} 1 ⟶ (selfTensored p : SSet.{1})), IsDeltaAlg (𝟙 (NDelta.{1} 1)) p A ∧
      M ≫ selfTensored.toOperad p = A ∧ ¬ IsLeftModuleObject p A M := by
  obtain ⟨M, h⟩ := exists_section_not_module
  exact ⟨_, types, isDeltaMonoidal_types, emptyAlg, M, h⟩

/-- The underlying object of a module is in general not that of the algebra. -/
theorem exists_module_ne_algebra :
    ∃ (C : SSet.{1}) (p : C ⟶ NDelta.{1} 1) (_ : IsDeltaMonoidal 1 p) (A : NDelta.{1} 1 ⟶ C)
      (M : NDelta.{1} 1 ⟶ (selfTensored p : SSet.{1})), IsLeftModuleObject p A M ∧
      leftModuleUnderlying p M ≠ A.app _ (NDelta.corolla 1) := by
  obtain ⟨M, hM, X, hX, ⟨e⟩⟩ := exists_module PUnit
  refine ⟨_, types, isDeltaMonoidal_types, emptyAlg, M, hM, fun h => ?_⟩
  let z : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.corolla 1)
  have h1 : nerveEquiv.symm X =
      nerveEquiv.symm ((TypeFam.constFam (DeltaN.cut.{1} 1) PEmpty).obj z) :=
    hX.symm.trans ((congrArg ((TypeFam.deltaFst 1).app (op ⦋0⦌)) h).trans
      (TypeFam.constMap_app_symm _ PEmpty (𝟭 _) z))
  obtain rfl := nerveEquiv.symm.injective h1
  exact (e.symm PUnit.unit).2.elim

/-- Lying over a section of `C^⊗` is not enough: it has to be an algebra. -/
theorem exists_over_section_not_module :
    ∃ (C : SSet.{1}) (p : C ⟶ NDelta.{1} 1) (_ : IsDeltaMonoidal 1 p) (A : NDelta.{1} 1 ⟶ C)
      (M : NDelta.{1} 1 ⟶ (selfTensored p : SSet.{1})), A ≫ p = 𝟙 _ ∧
      M ≫ selfTensored.toOperad p = A ∧
      (∀ e, NDelta.IsLastVertexEdge e → IsCoCartesianEdge (selfTensored.toBase p) (M.app _ e)) ∧
      ¬ IsLeftModuleObject p A M := by
  obtain ⟨A, M, h₁, h₂, h₃, h₄⟩ := FoundationalLemmas.LeftModuleFamilies.exists_over_section
  exact ⟨_, types, isDeltaMonoidal_types, A, M, h₁, h₂, h₃, fun h => h₄ h.isAlgebra⟩

/-- The coCartesian condition is for intervals of every length, not only for those inside
`[1]`. -/
theorem exists_short_edges_not_module :
    ∃ (C : SSet.{1}) (p : C ⟶ NDelta.{1} 1) (_ : IsDeltaMonoidal 1 p) (A : NDelta.{1} 1 ⟶ C)
      (M : NDelta.{1} 1 ⟶ (selfTensored p : SSet.{1})), IsDeltaAlg (𝟙 (NDelta.{1} 1)) p A ∧
      M ≫ selfTensored.toOperad p = A ∧
      (∀ e, NDelta.IsLastVertexEdge e → ((ComposableArrows.left e).unop.shape 0).len ≤ 1 →
        IsCoCartesianEdge (selfTensored.toBase p) (M.app _ e)) ∧
      ¬ IsLeftModuleObject p A M := by
  obtain ⟨A, M, h₁, h₂, h₃, h₄⟩ := FoundationalLemmas.LeftModuleFamilies.exists_short_only
  exact ⟨_, types, isDeltaMonoidal_types, A, M, h₁, h₂, h₃, fun h => h₄ h.isCoCartesianEdge⟩

/-- A section of `LC^⊗` that is a left module over one algebra is none over another. -/
theorem exists_section_not_over_algebra :
    ∃ (C : SSet.{1}) (p : C ⟶ NDelta.{1} 1) (_ : IsDeltaMonoidal 1 p) (A A' : NDelta.{1} 1 ⟶ C)
      (M : NDelta.{1} 1 ⟶ (selfTensored p : SSet.{1})), IsLeftModuleObject p A M ∧
      IsDeltaAlg (𝟙 (NDelta.{1} 1)) p A' ∧ M ≫ selfTensored.toBase p = 𝟙 _ ∧
      (∀ e, NDelta.IsLastVertexEdge e → IsCoCartesianEdge (selfTensored.toBase p) (M.app _ e)) ∧
      ¬ IsLeftModuleObject p A' M := by
  obtain ⟨A, A', M, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    FoundationalLemmas.LeftModuleFamilies.exists_over_one_of_two
  exact ⟨_, types, isDeltaMonoidal_types, A, A', M, ⟨h₁, h₃, h₅⟩, h₂, h₄, h₅,
    fun h => h₆ (h₃.symm.trans h.comp_toOperad)⟩

/-- A constant map to `LC^⊗` of the identity of the base. -/
theorem exists_const : ∃ M : NDelta.{u} 1 ⟶ (selfTensored (𝟙 (NDelta.{u} 1)) : SSet.{u}),
    M ≫ selfTensored.toOperad _ = SSet.const (NDelta.pt fun _ => ⦋5⦌) ∧
      ∀ e, IsCoCartesianEdge (selfTensored.toBase _) (M.app _ e) := by
  have hp := DeltaMonoidalSanity.isDeltaMonoidal_id.{u} (n := 1)
  obtain ⟨x, hx, -⟩ := exists_source_eq (p := 𝟙 (NDelta.{u} 1)) (NDelta.pt fun _ => ⦋5 + 1⦌) 5 rfl
  refine ⟨SSet.const x, ?_, fun e => selfTensored.isCoCartesianEdge_toBase
    hp.isCoCartesianFibration (isCoCartesianEdge_id _)⟩
  rw [const_comp]
  exact congrArg SSet.const hx

/-- Lying over a map does not make it an algebra. -/
theorem exists_over_not_algebra :
    ∃ (C : SSet.{u}) (p : C ⟶ NDelta.{u} 1) (_ : IsDeltaMonoidal 1 p) (A : NDelta.{u} 1 ⟶ C)
      (M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})), M ≫ selfTensored.toOperad p = A ∧
      (∀ e, NDelta.IsLastVertexEdge e → IsCoCartesianEdge (selfTensored.toBase p) (M.app _ e)) ∧
      ¬ IsLeftModuleObject p A M := by
  obtain ⟨M, h1, h2⟩ := exists_const.{u}
  refine ⟨_, _, DeltaMonoidalSanity.isDeltaMonoidal_id, _, M, h1, fun e _ => h2 e, fun h => ?_⟩
  have h3 := congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.corolla.{u} 1)) h.isAlgebra.1
  have h4 : ((NDelta.pt.{u} fun _ : Fin 1 => ⦋5⦌ : (NDelta.{u} 1) _⦋0⦌)) = NDelta.corolla 1 := h3
  have h5 := congrArg (fun z : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 0 => ((z.obj 0).unop.shape 0).len)
    h4
  exact absurd h5 (by decide)

/-- A map to `LC^⊗` with coCartesian edges need not be a section over a given algebra. -/
theorem exists_not_over_algebra :
    ∃ (C : SSet.{u}) (p : C ⟶ NDelta.{u} 1) (_ : IsDeltaMonoidal 1 p) (A : NDelta.{u} 1 ⟶ C)
      (M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})), IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A ∧
      (∀ e, NDelta.IsLastVertexEdge e → IsCoCartesianEdge (selfTensored.toBase p) (M.app _ e)) ∧
      ¬ IsLeftModuleObject p A M := by
  obtain ⟨M, h1, h2⟩ := exists_const.{u}
  refine ⟨_, _, DeltaMonoidalSanity.isDeltaMonoidal_id, 𝟙 _, M,
    ⟨Category.comp_id _, fun e _ _ => isCoCartesianEdge_id _⟩, fun e _ => h2 e, fun h => ?_⟩
  have h3 := congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.corolla.{u} 1))
    (h1.symm.trans h.comp_toOperad)
  have h4 : ((NDelta.pt.{u} fun _ : Fin 1 => ⦋5⦌ : (NDelta.{u} 1) _⦋0⦌)) = NDelta.corolla 1 := h3
  have h5 := congrArg (fun z : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 0 => ((z.obj 0).unop.shape 0).len)
    h4
  exact absurd h5 (by decide)

end Independence

end InfinityCat.LeftModuleObjectSanity
