/-
Tests of the right action of a monoidal infinity-category on itself.
-/
import Canon.InfinityCat.RightSelfTensored
import Canon.Lemmas.InfinityCat.RightSelfTensored
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.TruthValuesCut
import Canon.Lemmas.FurtherTheory.LeftTensored.LocallyCoCartesian
import Canon.Lemmas.FurtherTheory.RightSelfTensored.Closed
import Canon.Lemmas.FurtherTheory.RightSelfTensored.Fibres
import Canon.Lemmas.FurtherNotions.RightSelfTensored.SourceLifting
import Canon.Models.FurtherTheory.RightSelfTensored.InertFamilies

/-!
# Tests of the right action of a monoidal infinity-category on itself

For a fibration of infinity-operads over `Assoc^⊗` the right action of its planar form is the
infinity-category of the inert morphisms, over the operad of right modules, that forget the first
point, and keeping only the marked source is a trivial fibration.  A monoidal infinity-category is
right tensored over itself, by the functor `(a, m) ↦ m ⊗ a`, and its right action is the left
action of its reverse.  So it is enriched over itself from the right when it is left closed, and
cotensored when it is right closed.

The fibre over `[n]` is the product of the underlying infinity-category with its `n`-th power, and
the marked entry is the first one: at the base itself, the edge of `[0] → [1]` at the first vertex
becomes inert and the one at the last vertex becomes the multiplication, and the edge that forgets
the last vertex is not an object.  Every algebra is a right module over itself.

Over `N(Δᵒᵖ)` the right action is a coCartesian fibration, and over the monoidal infinity-category
it has locally coCartesian lifts, along which the marked entry is multiplied.  For a monoid this is
the multiplication from the right.  In the truth values, where not every edge is coCartesian, the
objects are the edges that keep the value of each entry but the marked one.
-/

namespace InfinityCat.RightSelfTensoredSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherNotions (arrowsOverMarkedFirst)

/-- The edge of `N(Δᵒᵖ)` of a map of the simplex category. -/
abbrev edge {a b : SimplexCategory} (f : a ⟶ b) : (NDelta.{u} 1) _⦋1⦌ :=
  ComposableArrows.mk₁ (show op (DeltaN.of.{u} fun _ : Fin 1 => b) ⟶ op (DeltaN.of fun _ => a)
    from Quiver.Hom.op (fun _ => f))

/-- With the marked first vertex added, the inclusion of `[0]` at the last vertex of `[1]`
becomes the active map `[1] → [2]`, the multiplication of the marked entry by the other, and
the inclusion at the first vertex becomes inert. -/
theorem addMarkedFirst_edge :
    (NDelta.addMarkedFirst.{u}).app _ (edge (SimplexCategory.δ (0 : Fin 2))) =
        edge (SimplexCategory.δ (1 : Fin 3)) ∧
      (NDelta.addMarkedFirst.{u}).app _ (edge (SimplexCategory.δ (1 : Fin 2))) =
        edge (SimplexCategory.δ (2 : Fin 3)) := by
  constructor <;>
  · refine (nerveMap_app_mk₁ DeltaN.addMarkedFirst.{u}.op _).trans ?_
    refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun _ => ?_))
    ext i : 3
    fin_cases i <;> rfl

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- An object is a coCartesian edge from its marked source, over the base with the marked first
vertex added, to its family without the marked entry. -/
theorem objects (x : (rightSelfTensored p : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge p (ihomEdge x.1) ∧
      p.app _ ((rightSelfTensored.source p).app _ x) =
        (NDelta.addMarkedFirst.{u}).app _
          (p.app _ ((rightSelfTensored.toOperad p).app _ x)) :=
  ⟨rightSelfTensored.isCoCartesianEdge_vertex x,
    congrArg (fun φ => φ.app _ x) (rightSelfTensored.source_comp (p := p))⟩

/-- The simplices of every dimension, not only the objects, lie over the marked edges of their
images: an edge is a square over a morphism with the marked first vertex added. -/
theorem simplices_over :
    (rightSelfTensored p).ι ≫ (ihom (Δ[1] : SSet.{u})).map p =
      rightSelfTensored.toBase p ≫ NDelta.markedFirstArrow :=
  rightSelfTensored.ι_map

/-- Every object over `[n + 1]` is the marked source of an object over `[n]`. -/
theorem exists_source_eq [hp : IsDeltaMonoidal 1 p] (c : C _⦋0⦌) (n : ℕ)
    (hc : p.app _ c = NDelta.pt fun _ => ⦋n + 1⦌) :
    ∃ x : (rightSelfTensored p : SSet.{u}) _⦋0⦌,
      (rightSelfTensored.toBase p).app _ x = NDelta.pt (fun _ => ⦋n⦌) ∧
        (rightSelfTensored.source p).app _ x = c := by
  obtain ⟨σ, -, h₂, h₃⟩ := rightSelfTensored.exists_extension hp.isCoCartesianFibration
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

/-- **The fibre over `[n]` is `A × A^{×n}`**, for `A` the underlying infinity-category: the marked
source followed by the functors of the `n + 1` cells is an equivalence. -/
theorem fibre_eq_members [IsDeltaMonoidal 1 p] (n : ℕ) :
    ∃ (G : (fibre (rightSelfTensored.toBase p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
        fibre p (NDelta.pt fun _ => ⦋n + 1⦌))
      (F : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌) →
        ((fibre p (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre p (NDelta.corolla 1))),
      G ≫ (fibre p _).ι = (fibre (rightSelfTensored.toBase p) _).ι ≫ rightSelfTensored.source p ∧
        (∀ c, IsAssociatedFunctor p (NDelta.cellEdge _ c) (F c)) ∧
          IsEquivalence (G ≫ Pi.lift F) :=
  FurtherTheory.RightSelfTensoredFibres.exists_isEquivalence_members n

/-- The map to the monoidal infinity-category is a categorical fibration, and its source is an
infinity-category. -/
theorem isIsofibration_toOperad [hp : IsDeltaMonoidal 1 p] :
    Quasicategory (rightSelfTensored p : SSet.{u}) ∧
      InfinityCat.IsIsofibration (rightSelfTensored.toOperad p) :=
  have h := (FurtherTheory.SelfAction.isLeftTensored_rightSelfTensored hp).isIsofibration
  ⟨h.1, h⟩

/-- The right action is a coCartesian fibration over the base. -/
theorem isCoCartesianFibration_toBase [hp : IsDeltaMonoidal 1 p] :
    IsCoCartesianFibration (rightSelfTensored.toBase p) :=
  rightSelfTensored.isCoCartesianFibration_toBase hp.isCoCartesianFibration

/-- The edge from `[1]` to `[0]` that forgets the last vertex is an object of the left action of
the base on itself and not of the right one, which forgets the first vertex. -/
theorem markedArrow_not_mem :
    (NDelta.markedArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌) ∉
      (rightSelfTensored (𝟙 (NDelta.{u} 1))).obj (op ⦋0⦌) := by
  rintro ⟨-, h⟩
  have hl : (NDelta.markedArrow.{u} ≫ arrowEnd _ 1).app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌) =
      NDelta.pt fun _ => ⦋0⦌ := by rw [NDelta.markedArrow_arrowEnd_one]; rfl
  change ((ihom (Δ[1] : SSet.{u})).map (𝟙 (NDelta.{u} 1))).app (op ⦋0⦌)
      ((NDelta.markedArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌)) =
    (NDelta.markedFirstArrow.{u}).app (op ⦋0⦌)
      ((arrowEnd _ 1).app (op ⦋0⦌) ((NDelta.markedArrow.{u}).app _ (NDelta.pt fun _ => ⦋0⦌))) at h
  rw [CategoryTheory.Functor.map_id] at h
  have h' : (NDelta.markedArrow.{u}).app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌) =
      (NDelta.markedFirstArrow.{u}).app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌) :=
    h.trans (congrArg ((NDelta.markedFirstArrow.{u}).app _) hl)
  have key : ∀ {F : DeltaN.{u} 1 ⥤ DeltaN.{u} 1} (α : 𝟭 (DeltaN.{u} 1) ⟶ F) (y : (DeltaN.{u} 1)ᵒᵖ),
      ihomEdge ((MonoidalClosed.curry (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫
        nerveHomotopy (NatTrans.op α : F.op ⟶ 𝟭 _))).app (op ⦋0⦌) (nerveEquiv.symm y)) =
      ComposableArrows.mk₁ ((NatTrans.op α : F.op ⟶ 𝟭 _).app y) := by
    intro F α y
    refine (ihomEdge_app _ _).trans ?_
    rw [MonoidalClosed.uncurry_curry]
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)).trans
      (component_nerveHomotopy _ y)
    rw [comp_lift, lift_snd, lift_fst]
  have h2 := ((key DeltaN.skipMarked (op (DeltaN.of fun _ => ⦋0⦌))).symm.trans
    (congrArg ihomEdge h')).trans (key DeltaN.skipMarkedFirst (op (DeltaN.of fun _ => ⦋0⦌)))
  have h3 := congrArg (fun e : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 =>
    (((ComposableArrows.hom e).unop 0).toOrderHom 0 : ℕ)) h2
  exact absurd h3 (by decide)

/-- The edge of the forgetting of the marked first vertex is inert. -/
theorem isInertEdge_markedFirstArrow (y : (NDelta.{u} 1) _⦋0⦌) :
    NDelta.IsInertEdge (ihomEdge ((NDelta.markedFirstArrow.{u}).app _ y)) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective y
  have h : ihomEdge ((NDelta.markedFirstArrow.{u}).app _ (nerveEquiv.symm x)) =
      ComposableArrows.mk₁
        ((NatTrans.op DeltaN.skipMarkedFirst.{u} : DeltaN.addMarkedFirst.op ⟶ 𝟭 _).app x) :=
    ihomEdge_curry_nerveHomotopy _ _
  rw [h]
  intro k i
  change ((0 : Fin ((x.unop.shape k).len + 2)).succAbove i).val =
    ((0 : Fin ((x.unop.shape k).len + 2)).succAbove 0).val + i.val
  rw [Fin.succAbove_zero]
  exact Nat.add_comm i.val 1

/-- The forgetting of the marked entry lies over an inert morphism, so the edge of an object is
an inert morphism: coCartesian over an inert one. -/
theorem isInertEdge_object (x : (rightSelfTensored p : SSet.{u}) _⦋0⦌) :
    NDelta.IsInertEdge (p.app _ (ihomEdge x.1)) := by
  rw [← ihomEdge_map_app, show ((ihom (Δ[1] : SSet.{u})).map p).app _ x.1 =
    (NDelta.markedFirstArrow.{u}).app _ ((rightSelfTensored.toBase p).app _ x) from x.2.2]
  exact isInertEdge_markedFirstArrow _

/-- An inclusion of intervals that keeps the first vertex stays one when the marked first vertex
is added. -/
theorem isInertEdge_addMarkedFirst {e : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsInertEdge e)
    (h0 : ((ComposableArrows.hom e).unop 0).toOrderHom 0 = 0) :
    NDelta.IsInertEdge ((NDelta.addMarkedFirst.{u}).app _ e) := fun k => by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  set f := (ComposableArrows.hom e).unop 0
  change IsInertMap (SimplexCategory.addBottom.map f)
  have hz : ((SimplexCategory.addBottom.map f).toOrderHom 0 : ℕ) = 0 :=
    congrArg Fin.val (SimplexCategory.addBottom_map_apply_zero f)
  intro i
  rw [hz]
  induction i using Fin.cases with
  | zero => exact hz
  | succ j =>
    refine (congrArg Fin.val (SimplexCategory.addBottom_map_apply_succ f j)).trans ?_
    have hj := he 0 j
    change (f.toOrderHom j : ℕ) = (f.toOrderHom 0 : ℕ) + j at hj
    rw [h0] at hj
    rw [Fin.val_succ, Fin.val_succ, hj]
    simp

/-- **An algebra is a right module over itself.**  It gives a section of the right action with
marked entry the algebra: the inclusions that keep the first vertex go to coCartesian edges, and
the edge of the last vertex of `[1]` is the multiplication. -/
theorem exists_regular_module [hp : IsDeltaMonoidal 1 p] {A : NDelta.{u} 1 ⟶ C}
    (hA : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A) :
    ∃ M : NDelta.{u} 1 ⟶ (rightSelfTensored p : SSet.{u}),
      M ≫ rightSelfTensored.toOperad p = A ∧
      M ≫ rightSelfTensored.source p = NDelta.addMarkedFirst ≫ A ∧
      (∀ e, NDelta.IsInertEdge e → ((ComposableArrows.hom e).unop 0).toOrderHom 0 = 0 →
        IsCoCartesianEdge (rightSelfTensored.toBase p) (M.app _ e)) ∧
      (rightSelfTensored.source p).app _ (M.app _ (edge (SimplexCategory.δ (0 : Fin 2)))) =
        A.app _ (edge (SimplexCategory.δ (1 : Fin 3))) := by
  let k : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    NDelta.markedFirstArrow ≫ (ihom (Δ[1] : SSet.{u})).map A
  have hend : ∀ i, k ≫ arrowEnd C i = (NDelta.markedFirstArrow ≫ arrowEnd _ i) ≫ A := fun i => by
    rw [Category.assoc, map_arrowEnd, Category.assoc]
  have h1 : k ≫ arrowEnd C 1 = A := by
    rw [hend, NDelta.markedFirstArrow_arrowEnd_one, Category.id_comp]
  have h0 : k ≫ arrowEnd C 0 = NDelta.addMarkedFirst ≫ A := by
    rw [hend, NDelta.markedFirstArrow_arrowEnd_zero]
  have hle : Subcomplex.range k ≤ rightSelfTensored p := by
    refine rightSelfTensored.range_le k ?_ fun y => ?_
    · rw [← Category.assoc, h1, hA.1, Category.id_comp, Category.assoc, ← Functor.map_comp,
        hA.1, CategoryTheory.Functor.map_id, Category.comp_id]
    · rw [show k.app _ y = ((ihom (Δ[1] : SSet.{u})).map A).app _
        ((NDelta.markedFirstArrow.{u}).app _ y) from rfl, ihomEdge_map_app]
      exact hA.2 _ (isCoCartesianEdge_id _) (isInertEdge_markedFirstArrow y)
  have hs : Subcomplex.lift k hle ≫ rightSelfTensored.source p = NDelta.addMarkedFirst ≫ A := by
    rw [rightSelfTensored.source, Subcomplex.lift_ι_assoc, h0]
  refine ⟨Subcomplex.lift k hle, ?_, hs, fun e he h => ?_, ?_⟩
  · rw [rightSelfTensored.toOperad, Subcomplex.lift_ι_assoc, h1]
  · refine rightSelfTensored.isCoCartesianEdge_toBase hp.isCoCartesianFibration ?_
    rw [show (rightSelfTensored.source p).app _ ((Subcomplex.lift k hle).app _ e) =
      A.app _ ((NDelta.addMarkedFirst.{u}).app _ e) from congrArg (fun φ => φ.app _ e) hs]
    exact hA.2 _ (isCoCartesianEdge_id _) (isInertEdge_addMarkedFirst he h)
  · exact (congrArg (fun φ => φ.app (op ⦋1⦌) (edge (SimplexCategory.δ (0 : Fin 2)))) hs).trans
      (congrArg (A.app _) addMarkedFirst_edge.1)

/-- **The universal property of Notation 4.2.2.17.**  The maps from `K` to the edges of `C` over the
forgetting of a first entry, over `τ : K ⟶ N(Δᵒᵖ)`, are the maps `Δ¹ × K ⟶ C` over the marked edges
of `τ`. -/
theorem exists_equiv_arrowsOverMarkedFirst {K : SSet.{u}} (τ : K ⟶ NDelta.{u} 1) :
    ∃ e : {σ : K ⟶ (arrowsOverMarkedFirst p : SSet.{u}) //
          σ ≫ (arrowsOverMarkedFirst p).ι ≫ arrowEnd C 1 ≫ p = τ} ≃
        {h : (Δ[1] : SSet.{u}) ⊗ K ⟶ C //
          h ≫ p = MonoidalClosed.uncurry (τ ≫ NDelta.markedFirstArrow)},
      ∀ σ, (e σ).1 = MonoidalClosed.uncurry (σ.1 ≫ (arrowsOverMarkedFirst p).ι) := by
  have hι : (arrowsOverMarkedFirst p).ι ≫ (ihom (Δ[1] : SSet.{u})).map p =
      ((arrowsOverMarkedFirst p).ι ≫ arrowEnd C 1 ≫ p) ≫ NDelta.markedFirstArrow := by
    ext Δ x
    exact x.2
  refine ⟨Equiv.ofBijective (fun σ => ⟨MonoidalClosed.uncurry (σ.1 ≫ (arrowsOverMarkedFirst p).ι),
    ?_⟩) ⟨fun σ σ' h => Subtype.ext ?_, fun h => ?_⟩, fun _ => rfl⟩
  · rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, hι, ← Category.assoc, σ.2]
  · exact (cancel_mono (arrowsOverMarkedFirst p).ι).1
      (MonoidalClosed.uncurry_injective (congrArg Subtype.val h))
  · have hmap : MonoidalClosed.curry h.1 ≫ (ihom (Δ[1] : SSet.{u})).map p =
        τ ≫ NDelta.markedFirstArrow := by
      rw [← MonoidalClosed.curry_natural_right, h.2, MonoidalClosed.curry_uncurry]
    have htarget : MonoidalClosed.curry h.1 ≫ arrowEnd C 1 ≫ p = τ := by
      rw [← map_arrowEnd, ← Category.assoc, hmap, Category.assoc,
        NDelta.markedFirstArrow_arrowEnd_one, Category.comp_id]
    have hboth : MonoidalClosed.curry h.1 ≫ (ihom (Δ[1] : SSet.{u})).map p =
        (MonoidalClosed.curry h.1 ≫ arrowEnd C 1 ≫ p) ≫ NDelta.markedFirstArrow := by
      rw [hmap, htarget]
    have hle : Subcomplex.range (MonoidalClosed.curry h.1) ≤ arrowsOverMarkedFirst p := by
      rintro Δ _ ⟨y, rfl⟩
      exact congrArg (fun φ => φ.app Δ y) hboth
    refine ⟨⟨Subcomplex.lift _ hle, by rw [Subcomplex.lift_ι_assoc, htarget]⟩, Subtype.ext ?_⟩
    exact (congrArg MonoidalClosed.uncurry (Subcomplex.lift_ι _ hle)).trans
      (MonoidalClosed.uncurry_curry _)

/-- The right action is the full part of these edges on the coCartesian ones. -/
theorem mem_iff_vertices {n : ℕ} (x : (arrowsOverMarkedFirst p : SSet.{u}) _⦋n⦌) :
    x.1 ∈ (rightSelfTensored p).obj (op ⦋n⦌) ↔ ∀ v : (⦋0⦌ : SimplexCategory) ⟶ ⦋n⦌,
      IsCoCartesianEdge p (ihomEdge ((arrowsOverMarkedFirst p : SSet.{u}).map v.op x).1) :=
  ⟨fun h => h.1, fun h => ⟨h, x.2⟩⟩

/-- The universal property over the base: a family of edges over the marked edges of `τ`, all
coCartesian, is that of exactly one map to the right action over `τ`. -/
theorem existsUnique_family {K : SSet.{u}} (τ : K ⟶ NDelta.{u} 1)
    (h : (Δ[1] : SSet.{u}) ⊗ K ⟶ C)
    (hp : h ≫ p = MonoidalClosed.uncurry (τ ≫ NDelta.markedFirstArrow))
    (hco : ∀ k, IsCoCartesianEdge p
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const k) ≫ h))) :
    ∃! σ : K ⟶ (rightSelfTensored p : SSet.{u}),
      σ ≫ rightSelfTensored.toBase p = τ ∧
        MonoidalClosed.uncurry (σ ≫ (rightSelfTensored p).ι) = h := by
  have hmap : MonoidalClosed.curry h ≫ (ihom (Δ[1] : SSet.{u})).map p =
      τ ≫ NDelta.markedFirstArrow := by
    rw [← MonoidalClosed.curry_natural_right, hp, MonoidalClosed.curry_uncurry]
  have htarget : MonoidalClosed.curry h ≫ arrowEnd C 1 ≫ p = τ := by
    rw [← map_arrowEnd, ← Category.assoc, hmap, Category.assoc,
      NDelta.markedFirstArrow_arrowEnd_one, Category.comp_id]
  have hle : Subcomplex.range (MonoidalClosed.curry h) ≤ rightSelfTensored p :=
    rightSelfTensored.range_le _ (by rw [hmap, htarget]) fun k => by
      rw [ihomEdge_app, MonoidalClosed.uncurry_curry]
      exact hco k
  refine ⟨Subcomplex.lift _ hle, ⟨?_, ?_⟩, fun σ hσ => ?_⟩
  · rw [rightSelfTensored.toBase, rightSelfTensored.toOperad, Category.assoc,
      ← Category.assoc _ (rightSelfTensored p).ι, Subcomplex.lift_ι, htarget]
  · rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
  · rw [← cancel_mono (rightSelfTensored p).ι, Subcomplex.lift_ι, ← hσ.2,
      MonoidalClosed.curry_uncurry]

/-- At the vertex `0` the marked point is the first one and alone carries the module. -/
theorem gammaRight_colours (X : (DeltaN.{u} 1)ᵒᵖ) :
    (FurtherTheory.RightCut.markedRM.obj (0, X)).n = (X.unop.shape 0).len + 1 ∧
      ∀ k, (FurtherTheory.RightCut.markedRM.obj (0, X)).col k =
        if k.val = 0 then LM.Color.m else LM.Color.a :=
  ⟨rfl, fun k => by simp [FurtherTheory.RightCut.markedRM, FurtherTheory.RightCut.colour]⟩

/-- The planar form of a map to `Assoc^⊗`: its base change to `N(Δᵒᵖ)`. -/
noncomputable abbrev planar {V : SSet.{u}} (q : V ⟶ assNerve.{u}) :=
  pullback.snd q FurtherTheory.RightCut.assocCut.{u}

/-- The base change of a map to `Assoc^⊗` to the operad of right modules. -/
noncomputable abbrev overRM {V : SSet.{u}} (q : V ⟶ assNerve.{u}) :=
  pullback.snd q EkModule.rmToAss.{u}

/-- The inert morphisms of the base change to `RM^⊗` that lie over the forgetting of the first
point. -/
noncomputable abbrev inertMorphisms {V : SSet.{u}} (q : V ⟶ assNerve.{u}) :=
  FurtherTheory.RightCut.inertMarkedEdges (overRM q)

/-- **The inert morphisms over the operad of right modules.**  Let `q : V ⟶ Assoc^⊗` be a fibration
of infinity-operads, for instance a monoidal infinity-category.  The inert morphisms of its base
change to `RM^⊗` that lie over the forgetting of the first point form an infinity-category over
`N(Δᵒᵖ)`.  It is isomorphic to the right action of the planar form of `q`, and the isomorphism
keeps the edges in `V`. -/
theorem exists_iso_inertMorphisms {V : SSet.{u}} (q : V ⟶ assNerve.{u})
    (hq : IsFibrationOfOperads assProj q) :
    ∃ e : (rightSelfTensored (planar q) : SSet.{u}) ≅ (inertMorphisms q : SSet.{u}),
      e.hom ≫ (inertMorphisms q).ι ≫ pullback.snd _ _ = rightSelfTensored.toBase (planar q) ∧
        e.hom ≫ (inertMorphisms q).ι ≫ pullback.fst _ _ ≫
            (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _) =
          (rightSelfTensored (planar q)).ι ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _) :=
  FurtherTheory.RightCut.exists_iso_inertMarkedEdges q hq

section Action

open FurtherTheory

/-- The action from the right is the action from the left of the reversed monoidal
infinity-category. -/
theorem eq_selfTensored_reversedMonoidal :
    rightSelfTensored p = selfTensored (reversedMonoidal p) :=
  ModuleReversal.rightSelfTensored_eq_selfTensored p

/-- **A monoidal infinity-category is right tensored over itself**: left tensored over its
reverse, by the map that forgets the marked entry. -/
theorem isLeftTensored_reversedMonoidal [hp : IsDeltaMonoidal 1 p] :
    IsLeftTensored (reversedMonoidal p) (rightSelfTensored.toOperad p) :=
  SelfAction.isLeftTensored_rightSelfTensored hp

/-- Reversing linear orders keeps an inclusion of intervals. -/
theorem isInertMap_rev {a b : SimplexCategory} {f : a ⟶ b} (hf : IsInertMap f) :
    IsInertMap (SimplexCategory.rev.map f) := fun i => by
  change Fin (a.len + 1) at i
  change b.len + 1 - ((f.toOrderHom i.rev : ℕ) + 1) =
    b.len + 1 - ((f.toOrderHom (Fin.rev 0) : ℕ) + 1) + i
  have h0 := hf (Fin.rev 0)
  have hlt := (f.toOrderHom (Fin.rev 0)).isLt
  have hi := i.isLt
  rw [hf i.rev, Fin.val_rev, hf (Fin.rev 0), Fin.val_rev, Fin.val_zero]
  rw [Fin.val_rev, Fin.val_zero] at h0
  omega

/-- The reversal of `N(Δᵒᵖ)` keeps the inclusions of intervals. -/
theorem isInertEdge_reverse_iff (e : (NDelta.{u} 1) _⦋1⦌) :
    NDelta.IsInertEdge ((NDelta.reverse.{u} 1).app _ e) ↔ NDelta.IsInertEdge e := by
  refine ⟨fun h k => ?_, fun h k => isInertMap_rev (h k)⟩
  have := isInertMap_rev (h k)
  exact (SimplexCategory.rev_map_rev_map ((ComposableArrows.hom e).unop k)) ▸ this

/-- The reversal exchanges the inclusions of intervals that keep the first vertex with those that
keep the last. -/
theorem isLastVertexEdge_reverse_iff (e : (NDelta.{u} 1) _⦋1⦌) :
    NDelta.IsLastVertexEdge ((NDelta.reverse.{u} 1).app _ e) ↔
      NDelta.IsInertEdge e ∧ ((ComposableArrows.hom e).unop 0).toOrderHom 0 = 0 := by
  refine and_congr (isInertEdge_reverse_iff e) ?_
  change (((ComposableArrows.hom e).unop 0).toOrderHom (Fin.last _).rev).rev = Fin.last _ ↔ _
  rw [Fin.rev_last, ← Fin.rev_zero, Fin.rev_inj]

/-- Reversing the edges of `N(Δᵒᵖ)` twice does nothing. -/
theorem reverse_app_reverse (e : (NDelta.{u} 1) _⦋1⦌) :
    (NDelta.reverse.{u} 1).app _ ((NDelta.reverse.{u} 1).app _ e) = e :=
  congrArg (fun φ => φ.app _ e) (NDelta.reverse_reverse.{u} 1)

/-- A map `A` is an algebra in the reverse, read along the reversal, exactly when it is one. -/
theorem isDeltaAlg_reverse_iff (A : NDelta.{u} 1 ⟶ C) :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (reversedMonoidal p) (NDelta.reverse 1 ≫ A) ↔
      IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A := by
  have hr := NDelta.reverse_reverse.{u} 1
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h e _ he => ?_, fun h e _ he => ?_⟩
  · have h' := congrArg (fun t => NDelta.reverse.{u} 1 ≫ t ≫ NDelta.reverse 1) h
    simpa only [reversedMonoidal, Category.assoc, hr, reassoc_of% hr, Category.comp_id,
      Category.id_comp] using h'
  · rw [reversedMonoidal, Category.assoc, reassoc_of% h, hr]
  · have h' := h ((NDelta.reverse.{u} 1).app _ e) (isCoCartesianEdge_id _)
      ((isInertEdge_reverse_iff e).2 he)
    rw [NatTrans.comp_app_apply, reverse_app_reverse] at h'
    exact (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff p _).1 h'
  · exact (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff p _).2
      (h _ (isCoCartesianEdge_id _) ((isInertEdge_reverse_iff e).2 he))

/-- **Right modules.**  The analogue for the right action of the conditions of Remark 4.2.2.19:
a section `F` over `N(Δᵒᵖ)` whose families form an algebra and which sends the inclusions of
intervals that keep the first vertex to coCartesian edges.  Read along the reversal, such sections
are the left module objects of the reverse. -/
theorem isLeftModuleObject_reverse_iff [IsDeltaMonoidal 1 (reversedMonoidal p)]
    (F : NDelta.{u} 1 ⟶ (rightSelfTensored p : SSet.{u})) :
    IsLeftModuleObject (reversedMonoidal p)
        (NDelta.reverse 1 ≫ F ≫ rightSelfTensored.toOperad p)
        (NDelta.reverse 1 ≫ F ≫ Subcomplex.homOfLE
          (ModuleReversal.rightSelfTensored_eq_selfTensored p).le) ↔
      IsDeltaAlg (𝟙 (NDelta.{u} 1)) p (F ≫ rightSelfTensored.toOperad p) ∧
        ∀ e, NDelta.IsInertEdge e → ((ComposableArrows.hom e).unop 0).toOrderHom 0 = 0 →
          IsCoCartesianEdge (rightSelfTensored.toBase p) (F.app _ e) := by
  suffices h : ∀ (R : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex)
      (hR : R = selfTensored (reversedMonoidal p)) (F : NDelta.{u} 1 ⟶ (R : SSet.{u})),
      IsLeftModuleObject (reversedMonoidal p) (NDelta.reverse 1 ≫ F ≫ R.ι ≫ arrowEnd C 1)
          (NDelta.reverse 1 ≫ F ≫ Subcomplex.homOfLE hR.le) ↔
        IsDeltaAlg (𝟙 (NDelta.{u} 1)) p (F ≫ R.ι ≫ arrowEnd C 1) ∧
          ∀ e, NDelta.IsInertEdge e → ((ComposableArrows.hom e).unop 0).toOrderHom 0 = 0 →
            IsCoCartesianEdge ((R.ι ≫ arrowEnd C 1) ≫ p) (F.app _ e) from
    h _ (ModuleReversal.rightSelfTensored_eq_selfTensored p) F
  rintro _ rfl F
  have key : ∀ e, IsCoCartesianEdge (selfTensored.toBase (reversedMonoidal p)) e ↔
      IsCoCartesianEdge (((selfTensored (reversedMonoidal p)).ι ≫ arrowEnd C 1) ≫ p) e := fun e =>
    ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff
      (((selfTensored (reversedMonoidal p)).ι ≫ arrowEnd C 1) ≫ p) e
  constructor
  · rintro ⟨h₁, -, h₃⟩
    refine ⟨(isDeltaAlg_reverse_iff _).1 h₁, fun e he h0 => (key _).1 ?_⟩
    have h' := h₃ _ ((isLastVertexEdge_reverse_iff e).2 ⟨he, h0⟩)
    rw [NatTrans.comp_app_apply, reverse_app_reverse] at h'
    exact h'
  · rintro ⟨h₁, h₂⟩
    refine ⟨(isDeltaAlg_reverse_iff _).2 h₁, rfl, fun e he => (key _).2 ?_⟩
    have h' := (isLastVertexEdge_reverse_iff ((NDelta.reverse.{u} 1).app _ e)).1
      ((reverse_app_reverse e).symm ▸ he)
    exact h₂ _ h'.1 h'.2

variable (p) in
/-- The infinity-category of the objects that act. -/
noncomputable abbrev acting : SSet.{u} :=
  deltaUnderlying 1 (reversedMonoidal p)

variable (p) in
/-- The infinity-category of the objects that are acted on: those of the right action over `[0]`. -/
noncomputable abbrev acted : SSet.{u} :=
  tensoredUnderlying (reversedMonoidal p) (rightSelfTensored.toOperad p)

/-- `E` sends an object that acts to itself, and `R` sends one that is acted on to its marked
entry. -/
def AreEntries (E : acting p ⟶ deltaUnderlying 1 p) (R : acted p ⟶ deltaUnderlying 1 p) : Prop :=
  E ≫ (deltaUnderlying 1 p).ι = (deltaUnderlying 1 (reversedMonoidal p)).ι ∧
    R ≫ (deltaUnderlying 1 p).ι =
      (tensoredUnderlying (reversedMonoidal p) (rightSelfTensored.toOperad p)).ι ≫
        rightSelfTensored.source p

/-- The marked entry identifies the objects that are acted on with those of the monoidal
infinity-category. -/
theorem exists_areEntries [hp : IsDeltaMonoidal 1 p] :
    ∃ (E : acting p ⟶ deltaUnderlying 1 p) (R : acted p ⟶ deltaUnderlying 1 p),
      AreEntries E R ∧ IsEquivalence R :=
  let ⟨E, R, hE, hR, hR', _⟩ := SelfAction.exists_right_action hp
  ⟨E, R, ⟨hE, hR⟩, hR'⟩

/-- **The action functor is `(a, m) ↦ m ⊗ a`.**  The marked entry carries every action functor to
the tensor product with the two factors exchanged. -/
theorem areNaturallyEquivalent_action [hp : IsDeltaMonoidal 1 p]
    {E : acting p ⟶ deltaUnderlying 1 p} {R : acted p ⟶ deltaUnderlying 1 p}
    (h : AreEntries E R) {T : acting p ⊗ acted p ⟶ acted p}
    (hT : IsActionFunctor (reversedMonoidal p) (rightSelfTensored.toOperad p) T)
    {P : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      deltaUnderlying 1 p}
    (hP : IsMonoidalProduct p P) :
    AreNaturallyEquivalent (T ≫ R)
      (lift (snd (acting p) (acted p) ≫ R) (fst (acting p) (acted p) ≫ E) ≫ P) := by
  obtain ⟨E', R', hE, hR, -, key⟩ := SelfAction.exists_right_action hp
  obtain rfl : E = E' := (cancel_mono _).1 (h.1.trans hE.symm)
  obtain rfl : R = R' := (cancel_mono _).1 (h.2.trans hR.symm)
  exact key T P hT hP

/-- Every functor `a ↦ F (a, b)` has a right adjoint. -/
def HasAdjointsFirst {A B D : SSet.{u}} (F : A ⊗ B ⟶ D) : Prop :=
  ∀ b, ∃ G, IsLeftAdjoint (lift (𝟙 _) (SSet.const b) ≫ F) G

/-- Every functor `b ↦ F (a, b)` has a right adjoint. -/
def HasAdjointsSecond {A B D : SSet.{u}} (F : A ⊗ B ⟶ D) : Prop :=
  ∀ a, ∃ G, IsLeftAdjoint (lift (SSet.const a) (𝟙 _) ≫ F) G

/-- **Enriched means left closed, cotensored means right closed.**  The functors `a ↦ m ⊗ a` of the
right action have right adjoints exactly when the monoidal infinity-category is left closed, and
the functors `m ↦ m ⊗ a` exactly when it is right closed. -/
theorem closed_iff [hp : IsDeltaMonoidal 1 p] {T : acting p ⊗ acted p ⟶ acted p}
    (hT : IsActionFunctor (reversedMonoidal p) (rightSelfTensored.toOperad p) T)
    {P : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
      deltaUnderlying 1 p}
    (hP : IsMonoidalProduct p P) :
    (HasAdjointsFirst T ↔ HasAdjointsSecond P) ∧ (HasAdjointsSecond T ↔ HasAdjointsFirst P) :=
  ⟨SelfAction.forall_exists_isLeftAdjoint_iff hp hT hP,
    SelfAction.forall_exists_isLeftAdjoint_module_iff hp hT hP⟩

/-- Every morphism of families has a locally coCartesian lift to the right action, with a given
marked entry at its source. -/
theorem exists_isLocallyCoCartesianEdge [hp : IsDeltaMonoidal 1 p]
    (x : (rightSelfTensored p : SSet.{u}) _⦋0⦌) (φ : C _⦋1⦌)
    (hφ : C.δ 1 φ = (rightSelfTensored.toOperad p).app _ x) :
    ∃ e : (rightSelfTensored p : SSet.{u}) _⦋1⦌,
      (rightSelfTensored p : SSet.{u}).δ 1 e = x ∧ (rightSelfTensored.toOperad p).app _ e = φ ∧
        IsLocallyCoCartesianEdge (rightSelfTensored.toOperad p) e :=
  LeftTensored.exists_isLocallyCoCartesianEdge
    (SelfAction.isLeftTensored_rightSelfTensored hp) x φ hφ

/-- The reversal sends the edge of the first vertex of `[n]` to that of the last one. -/
theorem reverse_firstVertexEdge (n : ℕ) :
    (NDelta.reverse.{u} 1).app _ (edge (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) =
      (NDelta.lastVertexEdge n).edge := by
  refine (nerveMap_app_mk₁ (DeltaN.reverse.{u} 1).op _).trans ?_
  refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun _ => ?_))
  ext i : 3
  exact Fin.rev_zero _

/-- **The transport.**  Let `ρ` be the projection of the end of `e` to the marked entry.  Then `e`
is locally coCartesian over its morphism of families exactly when `e` followed by `ρ` is
coCartesian over `N(Δᵒᵖ)`: along `α : [n] ⟶ [m]` the new marked entry is the old one multiplied
from the right by the entries before `α 0`. -/
theorem isLocallyCoCartesianEdge_iff [hp : IsDeltaMonoidal 1 p]
    {x x' m : (rightSelfTensored p : SSet.{u}) _⦋0⦌} {e : Edge x x'} {ρ : Edge x' m} {d : Edge x m}
    (t : Edge.CompStruct e ρ d) (n : ℕ)
    (hρ : IsCoCartesianEdge (rightSelfTensored.toBase p) ρ.edge)
    (hn : (rightSelfTensored.toBase p).app _ ρ.edge = edge (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) :
    IsLocallyCoCartesianEdge (rightSelfTensored.toOperad p) e.edge ↔
      IsCoCartesianEdge (rightSelfTensored.toBase p) d.edge :=
  (LeftTensored.isLocallyCoCartesianEdge_iff (SelfAction.isLeftTensored_rightSelfTensored hp) t n
    ((ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff (rightSelfTensored.toBase p) _).2 hρ)
    ((congrArg ((NDelta.reverse.{u} 1).app _) hn).trans (reverse_firstVertexEdge n))).trans
      (ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff (rightSelfTensored.toBase p) _)

end Action

/-- Keeping only the marked source is a trivial fibration to the families over the base with a
further first vertex: so the fibre over `[n]` is that of `C` over `[n + 1]`. -/
theorem source_lifting [hp : IsDeltaMonoidal 1 p] {n : ℕ}
    (σ : (∂Δ[n] : SSet.{u}) ⟶ (rightSelfTensored p : SSet.{u})) (τ : Δ[n] ⟶ NDelta.{u} 1)
    (a : Δ[n] ⟶ C) (hσ : σ ≫ rightSelfTensored.toBase p = ∂Δ[n].ι ≫ τ)
    (ha : a ≫ p = τ ≫ NDelta.addMarkedFirst.{u})
    (hia : ∂Δ[n].ι ≫ a = σ ≫ rightSelfTensored.source p) :
    ∃ σ' : Δ[n] ⟶ (rightSelfTensored p : SSet.{u}),
      ∂Δ[n].ι ≫ σ' = σ ∧ σ' ≫ rightSelfTensored.toBase p = τ ∧
        σ' ≫ rightSelfTensored.source p = a :=
  rightSelfTensored.exists_extension hp.isCoCartesianFibration _ σ τ a hσ ha hia

/-- **The marked source over any operad.**  For a fibration of infinity-operads over `Assoc^⊗`,
monoidal or not, keeping only the marked source is a trivial fibration too. -/
theorem source_lifting_planar {V : SSet.{u}} {q : V ⟶ assNerve.{u}}
    (hq : IsFibrationOfOperads assProj q) {n : ℕ}
    (σ : (∂Δ[n] : SSet.{u}) ⟶ (rightSelfTensored (planar q) : SSet.{u})) (τ : Δ[n] ⟶ NDelta.{u} 1)
    (a : Δ[n] ⟶ pullback q FurtherTheory.RightCut.assocCut)
    (hσ : σ ≫ rightSelfTensored.toBase (planar q) = ∂Δ[n].ι ≫ τ)
    (ha : a ≫ planar q = τ ≫ NDelta.addMarkedFirst)
    (hia : ∂Δ[n].ι ≫ a = σ ≫ rightSelfTensored.source (planar q)) :
    ∃ σ' : Δ[n] ⟶ (rightSelfTensored (planar q) : SSet.{u}),
      ∂Δ[n].ι ≫ σ' = σ ∧ σ' ≫ rightSelfTensored.toBase (planar q) = τ ∧
        σ' ≫ rightSelfTensored.source (planar q) = a := by
  have sq := IsPullback.of_hasPullback q FurtherTheory.RightCut.assocCut.{u}
  refine FurtherNotions.exists_source_extension (Straightening.innerFibration_of_isPullback sq
    ⟨hq.1.1⟩) (fun c t hc => ?_) σ τ a hσ ha hia
  have h₀ := FurtherTheory.RightCut.inert_markedFirstArrow t
  have h₁ : (NDelta.{u} 1).δ 1 (ihomEdge ((NDelta.markedFirstArrow.{u}).app _ t)) =
      (planar q).app _ c :=
    (ihomEdge_δ_one_eq _).trans ((congrArg (fun φ => φ.app _ t)
      NDelta.markedFirstArrow_arrowEnd_zero).trans hc.symm)
  obtain ⟨e, he, heq, hec⟩ := FurtherTheory.InertLifts.exists_isCoCartesianEdge hq
    ((pullback.fst q _).app _ c) (FurtherTheory.RightCut.assocCut.app _
      (ihomEdge ((NDelta.markedFirstArrow.{u}).app _ t)))
    ⟨h₀, AssCocartesian.isCocartesianEdge_assProj _ h₀⟩
    (by rw [← δ_naturality_apply, h₁]; exact congrArg (fun φ => φ.app _ c) sq.w.symm)
  obtain ⟨e', he', hep⟩ := exists_app_of_isPullback sq e _ heq
  refine ⟨e', app_ext_of_isPullback sq ?_ ?_, hep, .of_isPullback sq (he' ▸ hec)⟩
  · rw [δ_naturality_apply, he', he]
  · rw [δ_naturality_apply, hep, h₁]

section TruthValues

open PropFam

/-- In the truth values with disjunction an edge from a pair of propositions to one proposition,
over the forgetting of the first point, is the edge of an object exactly when the proposition is
the second member of the pair: a weaker proposition does not give an object. -/
theorem truthValues_object_iff
    (p : Fin (DeltaN.numCells (DeltaN.addMarkedFirst.{u}.obj (DeltaN.corolla 1)).shape) → Prop)
    (q : Fin (DeltaN.numCells (DeltaN.corolla.{u} 1).shape) → Prop)
    (h : ∀ a a', (DeltaN.cut 1).map (DeltaN.skipMarkedFirst.app (DeltaN.corolla.{u} 1)).op a =
      some a' → p a → q a')
    (b : Fin (DeltaN.numCells (DeltaN.corolla.{u} 1).shape)) :
    (∃ x : (rightSelfTensored (deltaProj.{u} 1) : SSet.{u}) _⦋0⦌,
        ihomEdge x.1 = pullEdge (isPullback_deltaProj 1)
          (DeltaN.skipMarkedFirst.app (DeltaN.corolla.{u} 1)).op p q h) ↔
      (q b ↔ p (DeltaN.cellEquiv _ fun _ => (1 : Fin 2))) := by
  have hb : ∀ b' : Fin (DeltaN.numCells (DeltaN.corolla.{u} 1).shape), b' = b := fun b' =>
    Fin.ext (by
      have := DeltaN.numCells_corolla.{u} 1
      omega)
  have hf : DeltaN.skipMarkedFirst.app (DeltaN.corolla.{u} 1) =
      DeltaN.cellHom.{u} _ fun _ => (1 : Fin 2) := by
    funext k
    ext i : 3
    fin_cases i <;> rfl
  have push : (∀ a', q a' ↔ ∃ a, (DeltaN.cut 1).map
      (DeltaN.skipMarkedFirst.app (DeltaN.corolla.{u} 1)).op a = some a' ∧ p a) ↔
      (q b ↔ p (DeltaN.cellEquiv _ fun _ => (1 : Fin 2))) := by
    have key : ∀ a j, (DeltaN.cut 1).map (DeltaN.skipMarkedFirst.app (DeltaN.corolla.{u} 1)).op a =
        some j ↔ a = DeltaN.cellEquiv _ fun _ => (1 : Fin 2) := fun a j => by
      rw [hf]
      exact DeltaN.cut_map_cellHom_eq_some_iff _ _ a j
    have hex : ∀ j, (∃ a, (DeltaN.cut 1).map
        (DeltaN.skipMarkedFirst.app (DeltaN.corolla.{u} 1)).op a = some j ∧ p a) ↔
        p (DeltaN.cellEquiv _ fun _ => (1 : Fin 2)) := fun j =>
      ⟨fun ⟨a, ha, hp⟩ => (key a j).1 ha ▸ hp, fun hp => ⟨_, (key _ j).2 rfl, hp⟩⟩
    exact ⟨fun hq => (hq b).trans (hex b), fun hq a' => by rw [hb a']; exact hq.trans (hex b).symm⟩
  refine (Iff.trans ?_ (isCoCartesianEdge_pullEdge_iff (isPullback_deltaProj 1) _ p q h)).trans push
  refine ⟨fun ⟨x, hx⟩ => hx ▸ rightSelfTensored.isCoCartesianEdge_vertex x, fun hco => ?_⟩
  obtain ⟨v, hv⟩ := exists_ihomEdge_eq (pullEdge (isPullback_deltaProj 1)
    (DeltaN.skipMarkedFirst.app (DeltaN.corolla.{u} 1)).op p q h)
  refine ⟨⟨v, (vertex_mem_fullSubcomplex_iff _).2 (by change IsCoCartesianEdge _ _; rwa [hv]),
    ihomEdge_injective ?_⟩, hv⟩
  rw [ihomEdge_map_app, hv]
  refine (snd_pullEdge (isPullback_deltaProj 1)
    (DeltaN.skipMarkedFirst.app (DeltaN.corolla.{u} 1)).op p q h).trans ?_
  have hy : (arrowEnd _ 1 ≫ deltaProj.{u} 1).app _ v =
      nerveEquiv.symm (op (DeltaN.corolla.{u} 1)) :=
    (congrArg ((deltaProj.{u} 1).app _) ((ihomEdge_δ_zero_eq v).symm.trans
      ((congrArg ((pullback proj (NDelta.cut.{u} 1)).δ 0) hv).trans
        (δ_zero_pullEdge (isPullback_deltaProj 1)
          (DeltaN.skipMarkedFirst.app (DeltaN.corolla.{u} 1)).op p q h)))).trans
      ((snd_pullVertex (isPullback_deltaProj 1) _ q).trans (ComposableArrows.ext₀ rfl))
  change _ = ihomEdge ((NDelta.markedFirstArrow.{u}).app _
    ((arrowEnd _ 1 ≫ deltaProj.{u} 1).app _ v))
  rw [hy]
  exact (ihomEdge_curry_nerveHomotopy
    (NatTrans.op DeltaN.skipMarkedFirst.{u} : DeltaN.addMarkedFirst.op ⟶ 𝟭 _)
    (op (DeltaN.corolla.{u} 1))).symm

/-- An edge from two false propositions to a true one over the forgetting of the first point
lies over the marked edge, and is the edge of no object. -/
theorem truthValues_not_object :
    ∃ h, ∀ x : (rightSelfTensored (deltaProj.{u} 1) : SSet.{u}) _⦋0⦌,
      ihomEdge x.1 ≠ pullEdge (isPullback_deltaProj 1)
        (DeltaN.skipMarkedFirst.app (DeltaN.corolla.{u} 1)).op (fun _ => False) (fun _ => True) h :=
  ⟨fun _ _ _ _ => trivial, fun x hx =>
    ((truthValues_object_iff (fun _ => False) (fun _ => True) _
      ⟨0, (DeltaN.numCells_corolla.{u} 1).symm ▸ Nat.one_pos⟩).1 ⟨x, hx⟩).1 trivial⟩

end TruthValues

section Monoid

open MonoidNerve (vertex opHom edge_target)

variable (M : Type u) [Monoid M]

/-- For a monoid an object over `[n]` with marked family `(m, a₁, …, aₙ)` has family
`(a₁, …, aₙ)`: the first entry is the one left out. -/
theorem monoid_toOperad {n : ℕ} (x : (rightSelfTensored (MonoidNerve.proj M) : SSet.{u}) _⦋0⦌)
    {z : Fin (n + 1) → M}
    (hx : (rightSelfTensored.toBase (MonoidNerve.proj M)).app _ x = NDelta.pt (fun _ => ⦋n⦌))
    (hz : (rightSelfTensored.source (MonoidNerve.proj M)).app _ x = vertex M z) :
    (rightSelfTensored.toOperad (MonoidNerve.proj M)).app _ x = vertex M fun i => z i.succ := by
  have hp : (MonoidNerve.proj M).app _ (ihomEdge x.1) = ComposableArrows.mk₁
      (opHom.{u} (SimplexCategory.δ (0 : Fin (n + 2)))) := by
    rw [← ihomEdge_map_app, show ((ihom (Δ[1] : SSet.{u})).map (MonoidNerve.proj M)).app _ x.1 =
      (NDelta.markedFirstArrow.{u}).app _
        ((rightSelfTensored.toBase (MonoidNerve.proj M)).app _ x) from x.2.2, hx]
    exact ihomEdge_curry_nerveHomotopy _ _
  rw [← MonoidNerve.barMap_δ_zero M z]
  exact (ihomEdge_δ_zero_eq x.1).symm.trans
    (edge_target M _ ((ihomEdge_δ_one_eq x.1).trans hz) hp)

/-- **The action is from the right.**  Out of an object with marked family `(m, a)`, the edge of
the last vertex of `[1]` ends at `m * a`. -/
theorem monoid_action (e : (rightSelfTensored (MonoidNerve.proj M) : SSet.{u}) _⦋1⦌) (m a : M)
    (he : (rightSelfTensored.source (MonoidNerve.proj M)).app _
      ((rightSelfTensored (MonoidNerve.proj M) : SSet.{u}).δ 1 e) = vertex M ![m, a])
    (hb : (rightSelfTensored.toBase (MonoidNerve.proj M)).app _ e =
      edge (SimplexCategory.δ (0 : Fin 2))) :
    (rightSelfTensored.source (MonoidNerve.proj M)).app _
      ((rightSelfTensored (MonoidNerve.proj M) : SSet.{u}).δ 0 e) =
        vertex M fun _ : Fin 1 => m * a := by
  have base : (MonoidNerve.proj M).app _ ((rightSelfTensored.source (MonoidNerve.proj M)).app _ e) =
      (NDelta.addMarkedFirst.{u}).app _ (edge (SimplexCategory.δ (0 : Fin 2))) := by
    rw [← NatTrans.comp_app_apply, rightSelfTensored.source_comp, NatTrans.comp_app_apply, hb]
  have h₁ := (δ_naturality_apply (rightSelfTensored.source (MonoidNerve.proj M)) 1 e).symm.trans he
  rw [δ_naturality_apply, edge_target M _ h₁ (base.trans addMarkedFirst_edge.1)]
  exact congrArg (vertex M) (funext fun j => MonoidNerve.barFunctor_map_opHom_δ_one ![m, a] j)

/-- Out of the same object the edge of the first vertex of `[1]` ends at `m`: the acting element is
left out. -/
theorem monoid_action_first (e : (rightSelfTensored (MonoidNerve.proj M) : SSet.{u}) _⦋1⦌)
    (m a : M) (he : (rightSelfTensored.source (MonoidNerve.proj M)).app _
      ((rightSelfTensored (MonoidNerve.proj M) : SSet.{u}).δ 1 e) = vertex M ![m, a])
    (hb : (rightSelfTensored.toBase (MonoidNerve.proj M)).app _ e =
      edge (SimplexCategory.δ (1 : Fin 2))) :
    (rightSelfTensored.source (MonoidNerve.proj M)).app _
      ((rightSelfTensored (MonoidNerve.proj M) : SSet.{u}).δ 0 e) =
        vertex M fun _ : Fin 1 => m := by
  have base : (MonoidNerve.proj M).app _ ((rightSelfTensored.source (MonoidNerve.proj M)).app _ e) =
      (NDelta.addMarkedFirst.{u}).app _ (edge (SimplexCategory.δ (1 : Fin 2))) := by
    rw [← NatTrans.comp_app_apply, rightSelfTensored.source_comp, NatTrans.comp_app_apply, hb]
  have h₁ := (δ_naturality_apply (rightSelfTensored.source (MonoidNerve.proj M)) 1 e).symm.trans he
  rw [δ_naturality_apply, edge_target M _ h₁ (base.trans addMarkedFirst_edge.2)]
  refine congrArg (vertex M) ((MonoidNerve.barMap_δ_last (n := 1) M ![m, a]).trans ?_)
  funext j
  fin_cases j
  rfl

/-- **Several acting elements.**  Out of an object with marked family `(m, a₁, …, aₙ)`, the edge of
the vertex `i` of `[n]` ends at `m * a₁ * ⋯ * aᵢ`. -/
theorem monoid_action_product {n : ℕ}
    (e : (rightSelfTensored (MonoidNerve.proj M) : SSet.{u}) _⦋1⦌) (m : M) (a : Fin n → M)
    (i : Fin (n + 1)) (he : (rightSelfTensored.source (MonoidNerve.proj M)).app _
      ((rightSelfTensored (MonoidNerve.proj M) : SSet.{u}).δ 1 e) =
        vertex M (Fin.cons m a : Fin (n + 1) → M))
    (hb : (rightSelfTensored.toBase (MonoidNerve.proj M)).app _ e =
      edge (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) :
    (rightSelfTensored.source (MonoidNerve.proj M)).app _
      ((rightSelfTensored (MonoidNerve.proj M) : SSet.{u}).δ 0 e) =
        vertex M fun _ : Fin 1 => m * ((List.ofFn a).take i).prod := by
  have base : (MonoidNerve.proj M).app _ ((rightSelfTensored.source (MonoidNerve.proj M)).app _ e) =
      (NDelta.addMarkedFirst.{u}).app _ (edge (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) := by
    rw [← NatTrans.comp_app_apply, rightSelfTensored.source_comp, NatTrans.comp_app_apply, hb]
  have h₁ := (δ_naturality_apply (rightSelfTensored.source (MonoidNerve.proj M)) 1 e).symm.trans he
  have h₂ := edge_target M (SimplexCategory.addBottom.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) h₁
    (base.trans (nerveMap_app_mk₁ DeltaN.addMarkedFirst.{u}.op _))
  rw [δ_naturality_apply, h₂]
  refine congrArg (vertex M) (funext fun j : Fin 1 => ?_)
  obtain rfl : j = 0 := Subsingleton.elim j 0
  change ((List.range' 0 (i + 1)).map fun k =>
    if h : k < n + 1 then (Fin.cons m a : Fin (n + 1) → M) ⟨k, h⟩ else 1).prod = _
  rw [List.range'_succ, List.map_cons, List.prod_cons]
  refine congrArg₂ (· * ·) rfl (congrArg List.prod (List.ext_getElem ?_ fun j hj _ => ?_))
  · simp only [List.length_map, List.length_range', List.length_take, List.length_ofFn]
    omega
  · have hj' : j < n := by
      simp only [List.length_map, List.length_range'] at hj
      omega
    simp only [List.getElem_map, List.getElem_range', List.getElem_take, List.getElem_ofFn]
    rw [dif_pos (by omega)]
    refine Eq.trans (congrArg _ (Fin.ext ?_)) (Fin.cons_succ (α := fun _ => M) m a ⟨j, hj'⟩)
    simp only [Fin.val_succ]
    omega

/-- Over every map of intervals there is an edge out of an object with any given marked family. -/
theorem monoid_exists_edge {k n : ℕ} (φ : (⦋k⦌ : SimplexCategory) ⟶ ⦋n⦌) (z : Fin (n + 1) → M) :
    ∃ e : (rightSelfTensored (MonoidNerve.proj M) : SSet.{u}) _⦋1⦌,
      (rightSelfTensored.toBase (MonoidNerve.proj M)).app _ e = edge φ ∧
        (rightSelfTensored.source (MonoidNerve.proj M)).app _
          ((rightSelfTensored (MonoidNerve.proj M) : SSet.{u}).δ 1 e) = vertex M z := by
  have hp := (MonoidNerve.isDeltaMonoidal_proj M)
  obtain ⟨x, hx₁, hx₂⟩ := exists_source_eq (hp := hp) (vertex M z) n (MonoidNerve.proj_vertex M _)
  obtain ⟨e, he₁, he₂, -⟩ := rightSelfTensored.exists_isCoCartesianEdge_source
    hp.isCoCartesianFibration x (edge φ)
    ((ComposableArrows.ext₀ rfl :
      (NDelta.{u} 1).δ 1 (edge φ) = NDelta.pt fun _ => ⦋n⦌).trans hx₁.symm)
  exact ⟨e, he₂, by rw [he₁, hx₂]⟩

end Monoid

end InfinityCat.RightSelfTensoredSanity
