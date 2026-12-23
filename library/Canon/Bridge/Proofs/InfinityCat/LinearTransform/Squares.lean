import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.SpansTrivial
import Canon.InfinityCat.IntegralTransform
import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies

/-!
# The squares of an integral transform are determined by their inputs

Let `qE : E ⟶ N(Δᵒᵖ)` be monoidal and `hB : B ⟶ E`, `f : A ⟶ B` be maps, `hB` over the base and
preserving coCartesian edges.  The data of an integral transform project to the objects of `B`,
as tensored over `A`, and the kernels by a trivial fibration: by the Segal condition the family
over `[n + 2]` is determined by its first `n + 1` entries and its last, and the square by
pushforward.

## Main results

* `InfinityCat.selfTensored.exists_squares`: a family of coCartesian squares extends from the
  two sides through a corner.
* `InfinityCat.transformData.rlp_fst`: the projection is a trivial fibration.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

/-! ### The two directions of a family of squares -/

section squareFlip

variable {K K' X Y : SSet.{u}}

/-- Exchange the directions of a family of squares: a family of edges parametrised by
`K ⊗ Δ[1]` is one parametrised by `Δ[1] ⊗ K`, the direction of the edges becoming the
parameter. -/
noncomputable def squareFlip : (K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X) ≃
    ((Δ[1] : SSet.{u}) ⊗ K ⟶ (ihom (Δ[1] : SSet.{u})).obj X) where
  toFun L := curry
    (lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫ uncurry L)
  invFun M := curry
    (lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _)) ≫ uncurry M)
  left_inv L := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_curry, uncurry_curry, ← Category.assoc, comp_lift, comp_lift]
    simp
  right_inv M := by
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_curry, uncurry_curry, ← Category.assoc, comp_lift, comp_lift]
    simp

/-- Exchanging directions commutes with maps of the target. -/
theorem squareFlip_map (L : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (g : X ⟶ Y) :
    squareFlip L ≫ (ihom (Δ[1] : SSet.{u})).map g =
      squareFlip (L ≫ (ihom (Δ[1] : SSet.{u})).map g) := by
  apply MonoidalClosed.uncurry_injective
  simp [squareFlip, uncurry_natural_right, uncurry_curry]

/-- Exchanging directions commutes with maps of the parameters. -/
theorem whiskerLeft_squareFlip (i : K' ⟶ K)
    (L : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    (Δ[1] : SSet.{u}) ◁ i ≫ squareFlip L = squareFlip (i ▷ Δ[1] ≫ L) := by
  apply MonoidalClosed.uncurry_injective
  simp only [squareFlip, Equiv.coe_fn_mk, uncurry_natural_left, uncurry_curry, ← Category.assoc]
  congr 1

/-- The ends of a flipped family of squares are its sides at the ends of the parameter. -/
theorem squareFlip_arrowEnd (L : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    squareFlip L ≫ arrowEnd X i =
      uncurry (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ L) := by
  rw [squareFlip, Equiv.coe_fn_mk, curry_arrowEnd, uncurry_natural_left, ← Category.assoc]
  congr 1

/-- The sides of a flipped family of squares at the ends of the parameter are its ends. -/
theorem lift_const_squareFlip (L : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ squareFlip L =
      curry ((β_ (Δ[1] : SSet.{u}) K).hom ≫ L ≫ arrowEnd X i) := by
  apply MonoidalClosed.uncurry_injective
  simp only [uncurry_natural_left, squareFlip, Equiv.coe_fn_mk, uncurry_curry]
  rw [← lift_const_uncurry, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The edge of a family at a vertex, read from its map of two variables. -/
theorem ihomEdge_lift_const_squareFlip (L : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (i : Fin 2) (k : K _⦋0⦌) :
    ihomEdge ((lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ squareFlip L).app _ k) =
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫
        (Δ[1] : SSet.{u}) ◁ lift (SSet.const k) (𝟙 _) ≫ uncurry L) := by
  rw [ihomEdge_app, lift_const_squareFlip, uncurry_curry, ← lift_const_uncurry]
  refine congrArg SSet.yonedaEquiv ?_
  simp only [← Category.assoc]
  congr 1

end squareFlip

/-- A vertex of `Δ[1] ⊗ K` lies on one of the two ends. -/
theorem exists_eq_lift_const_app {K : SSet.{u}} (y : ((Δ[1] : SSet.{u}) ⊗ K) _⦋0⦌) :
    ∃ (i : Fin 2) (k : K _⦋0⦌),
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K)).app _ k = y := by
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective y.1
  exact ⟨i, y.2, Prod.ext ((const_app_vertex _ _).trans hi) rfl⟩

/-! ### The marked intervals -/

namespace NDelta

/-- The source of the interval of the last two vertices adds two marked vertices. -/
theorem lastIntervalArrow_arrowEnd_zero :
    lastIntervalArrow.{u} ≫ arrowEnd _ 0 = addMarked.{u} ≫ addMarked.{u} := by
  rw [lastIntervalArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact (ι₀_nerveHomotopy
    (NatTrans.op DeltaN.lastInterval.{u} : (DeltaN.addMarked ⋙ DeltaN.addMarked).op ⟶ _)).trans
      rfl

/-- The target of the interval of the last two vertices is the corolla. -/
theorem lastIntervalArrow_arrowEnd_one :
    lastIntervalArrow.{u} ≫ arrowEnd _ 1 = SSet.const (corolla.{u} 1) := by
  rw [lastIntervalArrow, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  exact (ι₁_nerveHomotopy
    (NatTrans.op DeltaN.lastInterval.{u} : (DeltaN.addMarked ⋙ DeltaN.addMarked).op ⟶ _)).trans
      (nerveMap_const (op (DeltaN.corolla.{u} 1)))

/-- The marked edge one vertex further starts where the interval of the last two vertices
starts. -/
theorem addMarked_markedArrow_arrowEnd_zero :
    (addMarked.{u} ≫ markedArrow.{u}) ≫ arrowEnd _ 0 =
      lastIntervalArrow.{u} ≫ arrowEnd _ 0 := by
  rw [Category.assoc, markedArrow_arrowEnd_zero, lastIntervalArrow_arrowEnd_zero]

/-- The edge of `N(Δᵒᵖ)` given by the interval of the last two vertices. -/
theorem ihomEdge_lastIntervalArrow (x : (DeltaN.{u} 1)ᵒᵖ) :
    ihomEdge ((lastIntervalArrow.{u}).app _ (nerveEquiv.symm x)) =
      ComposableArrows.mk₁
        ((NatTrans.op DeltaN.lastInterval.{u} :
          (DeltaN.addMarked ⋙ DeltaN.addMarked).op ⟶ _).app x) := by
  refine (ihomEdge_app lastIntervalArrow _).trans ?_
  rw [lastIntervalArrow, uncurry_curry]
  refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)).trans
    (component_nerveHomotopy _ x)
  rw [comp_lift, lift_snd, lift_fst]
  rfl

end NDelta

variable {A B E : SSet.{u}} {qE : E ⟶ NDelta.{u} 1}

/-- Functors associated to any edges with the shape of forgetting the last cell and of keeping
it alone form an equivalence. -/
theorem IsDeltaMonoidal.isCategoricalEquivalence_of_splitLast (hq : IsDeltaMonoidal 1 qE) (m : ℕ)
    {s a b : (NDelta.{u} 1) _⦋0⦌} {e : Edge s a} {e' : Edge s b}
    (he : e.edge = (NDelta.edgeOfHom.{u}
      (SimplexCategory.δ (Fin.last (m + 1)) : ⦋m⦌ ⟶ ⦋m + 1⦌)).edge)
    (he' : e'.edge = (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last m))).edge)
    {F : (fibre qE s : SSet.{u}) ⟶ fibre qE a} {G : (fibre qE s : SSet.{u}) ⟶ fibre qE b}
    (hF : IsAssociatedFunctor qE e F) (hG : IsAssociatedFunctor qE e' G) :
    IsCategoricalEquivalence_o (lift F G) := by
  obtain rfl : s = NDelta.pt fun _ => ⦋m + 1⦌ := by
    rw [← e.src_eq, he]; exact Edge.src_eq _
  obtain rfl : a = NDelta.pt fun _ => ⦋m⦌ := by
    rw [← e.tgt_eq, he]; exact Edge.tgt_eq _
  obtain rfl : b = NDelta.corolla 1 := by
    rw [← e'.tgt_eq, he']; exact Edge.tgt_eq _
  obtain rfl := Edge.ext he
  obtain rfl : e' = NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last m)) := Edge.ext he'
  exact hq.isCategoricalEquivalence_splitLast m hF hG

/-- The functors associated to the marked edge one vertex further and to the interval of the last
two vertices split the fibre over their start. -/
theorem IsDeltaMonoidal.isCategoricalEquivalence_splitMarked (hq : IsDeltaMonoidal 1 qE)
    (t : (NDelta.{u} 1) _⦋0⦌)
    {F : (fibre qE ((arrowEnd _ 0).app _ ((NDelta.addMarked ≫ NDelta.markedArrow).app _ t)) :
        SSet.{u}) ⟶
      fibre qE ((arrowEnd _ 1).app _ ((NDelta.addMarked ≫ NDelta.markedArrow).app _ t))}
    {G : (fibre qE ((arrowEnd _ 0).app _ ((NDelta.addMarked ≫ NDelta.markedArrow).app _ t)) :
        SSet.{u}) ⟶ fibre qE ((arrowEnd _ 1).app _ ((NDelta.lastIntervalArrow).app _ t))}
    (hF : IsAssociatedFunctor qE (arrowOf ((NDelta.addMarked ≫ NDelta.markedArrow).app _ t)) F)
    (hG : IsAssociatedFunctor qE
      (edgeSpans.rightEdge NDelta.addMarked_markedArrow_arrowEnd_zero t) G) :
    IsCategoricalEquivalence_o (lift F G) := by
  obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, I = fun _ => ⦋n⦌ :=
    ⟨(I 0).len, funext fun k => by rw [Subsingleton.elim k 0, SimplexCategory.mk_len]⟩
  refine hq.isCategoricalEquivalence_of_splitLast (n + 1) ?_ ?_ hF hG
  · refine (arrowOf_edge _).trans ((congrArg ihomEdge ?_).trans
      ((ihomEdge_markedArrow
        ((DeltaN.addMarked.{u}).op.obj (op (DeltaN.of fun _ => ⦋n⦌)))).trans ?_))
    · exact congrArg (fun y => (NDelta.markedArrow.{u}).app _ y)
        (ComposableArrows.ext₀ rfl)
    · refine congrArg (ComposableArrows.mk₁ ·) ?_
      rfl
  · have hr : ∀ {T S : SSet.{u}} {v w : T ⟶ (ihom (Δ[1] : SSet.{u})).obj S}
        (h : v ≫ arrowEnd S 0 = w ≫ arrowEnd S 0) (t : T _⦋0⦌),
        (edgeSpans.rightEdge h t).edge = ihomEdge (w.app _ t) :=
      fun _ _ => arrowOf_edge _
    refine (hr _ _).trans ((NDelta.ihomEdge_lastIntervalArrow _).trans ?_)
    refine congrArg (ComposableArrows.mk₁ ·) (congrArg Quiver.Hom.op ?_)
    funext k
    ext i : 3
    fin_cases i <;> rfl

namespace selfTensored

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- A family of coCartesian squares over the two marked edges extends along a monomorphism from
its two sides through the corner next to its first vertex. -/
theorem exists_squares (hp : IsCoCartesianFibration p) {K : SSet.{u}} (Z : K.Subcomplex)
    (τ : K ⟶ NDelta.{u} 1) (l α : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hl : l ≫ (ihom (Δ[1] : SSet.{u})).map p = τ ≫ NDelta.addMarked ≫ NDelta.markedArrow)
    (hα : α ≫ (ihom (Δ[1] : SSet.{u})).map p = τ ≫ NDelta.markedArrow)
    (hlα : l ≫ arrowEnd C 1 = α ≫ arrowEnd C 0)
    (hlc : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (ihomEdge (l.app _ k)))
    (hαc : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (ihomEdge (α.app _ k)))
    (y₀ : (Z : SSet.{u}) ⟶ (selfTensored (toBase p) : SSet.{u}))
    (hy₀τ : y₀ ≫ toBase (toBase p) = Z.ι ≫ τ)
    (hy₀l : y₀ ≫ source (toBase p) ≫ (selfTensored p).ι = Z.ι ≫ l)
    (hy₀α : y₀ ≫ (selfTensored (toBase p)).ι ≫ (ihom (Δ[1] : SSet.{u})).map (toOperad p) =
      Z.ι ≫ α) :
    ∃ y : K ⟶ (selfTensored (toBase p) : SSet.{u}),
      Z.ι ≫ y = y₀ ∧ y ≫ toBase (toBase p) = τ ∧
        y ≫ source (toBase p) ≫ (selfTensored p).ι = l ∧
        y ≫ (selfTensored (toBase p)).ι ≫ (ihom (Δ[1] : SSet.{u})).map (toOperad p) = α := by
  have := quasicategory_nDelta_one.{u}
  let M := NDelta.markedArrow.{u}
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let ψ₀ : (Z : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfTensored p : SSet.{u}) :=
    y₀ ≫ (selfTensored (toBase p)).ι
  have hψ₀ : ψ₀ ≫ (ihom (Δ[1] : SSet.{u})).map (toBase p) = Z.ι ≫ τ ≫ M := by
    rw [Category.assoc, ι_map, ← Category.assoc, hy₀τ, Category.assoc]
  -- the edge out of the first vertex along the base
  have hs : (l ≫ arrowEnd C 0) ≫ p =
      (τ ≫ M ≫ (ihom (Δ[1] : SSet.{u})).map NDelta.addMarked) ≫ arrowEnd _ 0 := by
    rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, hl]
    simp only [Category.assoc, map_arrowEnd, M, NDelta.markedArrow_arrowEnd_zero]
    rw [← Category.assoc NDelta.markedArrow, NDelta.markedArrow_arrowEnd_zero]
  obtain ⟨b, hbZ, hbp, hbs, hbc⟩ := hp.exists_edges Z.ι
    (τ ≫ M ≫ (ihom (Δ[1] : SSet.{u})).map NDelta.addMarked) (l ≫ arrowEnd C 0)
    (ψ₀ ≫ (ihom (Δ[1] : SSet.{u})).map (source p)) hs
    (by
      rw [Category.assoc, ← Functor.map_comp, source_comp, Functor.map_comp, reassoc_of% hψ₀])
    (by
      rw [Category.assoc, map_arrowEnd, ← Category.assoc Z.ι, ← hy₀l]
      simp only [ψ₀, source, Category.assoc])
    (fun k => by
      rw [NatTrans.comp_app_apply, ihomEdge_ihomMap]
      exact isCoCartesianEdge_source hp (isCoCartesianEdge_vertex (y₀.app _ k)))
  -- the square
  let P : (Δ[1] : SSet.{u}) ⊗ K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) :=
    uncurry (τ ≫ M) ≫ M
  let H := squareFlip.symm P
  have hP : ∀ i : Fin 2, P ≫ arrowEnd _ i = uncurry (τ ≫ M ≫ (ihom (Δ[1] : SSet.{u})).map
      (M ≫ arrowEnd _ i)) := fun i => by
    rw [← Category.assoc τ, uncurry_natural_right, Category.assoc]
  have hH : ∀ i : Fin 2, lift (𝟙 K) (SSet.const (v i)) ≫ H =
      τ ≫ M ≫ (ihom (Δ[1] : SSet.{u})).map (M ≫ arrowEnd _ i) := fun i => by
    apply MonoidalClosed.uncurry_injective
    rw [← hP, ← squareFlip_arrowEnd, Equiv.apply_symm_apply]
  have hH₀ : (β_ (Δ[1] : SSet.{u}) K).hom ≫ H ≫ arrowEnd _ 0 =
      uncurry (τ ≫ NDelta.addMarked ≫ M) := by
    apply MonoidalClosed.curry_injective
    rw [curry_uncurry, ← lift_const_squareFlip, Equiv.apply_symm_apply, ← Category.assoc,
      lift_const_uncurry, Category.assoc τ, NDelta.markedArrow_arrowEnd_zero, Category.assoc]
  let Ψ₀ : (Δ[1] : SSet.{u}) ⊗ (Z : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    uncurry ψ₀ ≫ (selfTensored p).ι
  let G := squareFlip.symm Ψ₀
  have hG : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (v i)) ≫ G =
      ψ₀ ≫ (ihom (Δ[1] : SSet.{u})).map ((selfTensored p).ι ≫ arrowEnd C i) := fun i => by
    apply MonoidalClosed.uncurry_injective
    rw [← squareFlip_arrowEnd, Equiv.apply_symm_apply, uncurry_natural_right, Category.assoc]
  obtain ⟨L, hLZ, hL₀, hL₁, hLp, hLs, hLc⟩ := hp.exists_squares Z H
    ((β_ (Δ[1] : SSet.{u}) K).inv ≫ uncurry l) b α G
    (by
      rw [Category.assoc, ← uncurry_natural_right, hl, ← hH₀, Iso.inv_hom_id_assoc])
    (by
      rw [hbp]
      refine Eq.trans ?_ (hH 0).symm
      rw [show M ≫ arrowEnd _ 0 = NDelta.addMarked from NDelta.markedArrow_arrowEnd_zero])
    (by
      rw [hα]
      refine Eq.trans ?_ (hH 1).symm
      rw [show M ≫ arrowEnd _ 1 = 𝟙 _ from NDelta.markedArrow_arrowEnd_one,
        CategoryTheory.Functor.map_id, Category.comp_id])
    (by
      apply squareFlip.injective
      rw [← squareFlip_map, Equiv.apply_symm_apply, ← whiskerLeft_squareFlip,
        Equiv.apply_symm_apply, Category.assoc, ι_map, ← Category.assoc,
        ← uncurry_natural_right, hψ₀, uncurry_natural_left, Category.assoc])
    (by
      rw [hbs, ← lift_const_uncurry, ← Category.assoc ι₀]
      congr 1)
    (by
      rw [← hlα, ← lift_const_uncurry, ← Category.assoc ι₁]
      congr 1)
    (by
      rw [← cancel_epi (β_ (Δ[1] : SSet.{u}) (Z : SSet.{u})).hom]
      apply MonoidalClosed.curry_injective
      rw [← lift_const_squareFlip, Equiv.apply_symm_apply, ← Category.assoc,
        lift_const_uncurry,
        show (β_ (Δ[1] : SSet.{u}) (Z : SSet.{u})).hom ≫ Z.ι ▷ Δ[1] ≫
          (β_ (Δ[1] : SSet.{u}) K).inv ≫ uncurry l = uncurry (Z.ι ≫ l) by
          rw [uncurry_natural_left]
          simp only [← Category.assoc]
          congr 1,
        curry_uncurry, ← hy₀l]
      simp only [ψ₀, source, Category.assoc])
    (by
      refine (hG 0).trans ?_
      rw [hbZ]
      rfl)
    (by
      refine (hG 1).trans ?_
      rw [← hy₀α, Category.assoc]
      rfl)
    hbc hαc
  have hend : squareFlip L ≫ arrowEnd C 1 = uncurry α := by
    rw [squareFlip_arrowEnd]; exact congrArg uncurry hL₁
  have hle : Subcomplex.range (squareFlip L) ≤ selfTensored p := by
    refine range_le _ ?_ fun z => ?_
    · rw [squareFlip_map, hLp, Equiv.apply_symm_apply, reassoc_of% hend, ← uncurry_natural_right, hα]
    · obtain ⟨i, k, rfl⟩ := exists_eq_lift_const_app z
      rw [← NatTrans.comp_app_apply]
      have h₀ : lift (SSet.const (v 0)) (𝟙 K) ≫ squareFlip L = l := by
        rw [lift_const_squareFlip, hLs, Iso.hom_inv_id_assoc, curry_uncurry]
      fin_cases i
      · exact h₀ ▸ hlc k
      · have hside : ∀ j : Fin 2, IsCoCartesianEdge p (SSet.yonedaEquiv
            (lift (𝟙 Δ[1]) (SSet.const (v j)) ≫
              (Δ[1] : SSet.{u}) ◁ lift (SSet.const k) (𝟙 _) ≫ uncurry L)) := fun j => by
          have := (congrArg (IsCoCartesianEdge p) (ihomEdge_app L _)).mp (hLc (k, v j))
          convert this using 2
          rw [← Category.assoc]
          congr 1
        refine (ihomEdge_lift_const_squareFlip L 1 k).symm ▸
          isCoCartesianEdge_square hp.1 _ ?_ (hside 0) (hside 1)
        rw [← ihomEdge_lift_const_squareFlip, h₀]; exact hlc k
  let ψ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfTensored p : SSet.{u}) :=
    curry (Subcomplex.lift (squareFlip L) hle)
  have hψ : ∀ {Y : SSet.{u}} (g : (selfTensored p : SSet.{u}) ⟶ Y),
      uncurry (ψ ≫ (ihom (Δ[1] : SSet.{u})).map g) = Subcomplex.lift _ hle ≫ g := fun g => by
    rw [uncurry_natural_right, uncurry_curry]
  have hψsrc : ψ ≫ (ihom (Δ[1] : SSet.{u})).map (source p) = b := by
    apply MonoidalClosed.uncurry_injective
    rw [hψ, source, ← Category.assoc, Subcomplex.lift_ι, squareFlip_arrowEnd]
    exact congrArg uncurry hL₀
  have hψop : ψ ≫ (ihom (Δ[1] : SSet.{u})).map (toOperad p) = α := by
    apply MonoidalClosed.uncurry_injective
    rw [hψ, toOperad, ← Category.assoc, Subcomplex.lift_ι, hend]
  have hψbase : ψ ≫ (ihom (Δ[1] : SSet.{u})).map (toBase p) = τ ≫ M := by
    rw [toBase, Functor.map_comp, reassoc_of% hψop, hα]
  have hψend : ψ ≫ arrowEnd _ 1 ≫ toBase p = τ := by
    rw [← map_arrowEnd, reassoc_of% hψbase, NDelta.markedArrow_arrowEnd_one, Category.comp_id]
  have hle' : Subcomplex.range ψ ≤ selfTensored (toBase p) :=
    range_le ψ (by rw [hψbase, hψend]) fun k => by
      refine isCoCartesianEdge_toBase hp ?_
      rw [← ihomEdge_ihomMap, ← NatTrans.comp_app_apply, hψsrc]
      exact hbc k
  refine ⟨Subcomplex.lift ψ hle', ?_, ?_, ?_, ?_⟩
  · rw [← cancel_mono (selfTensored (toBase p)).ι, Category.assoc, Subcomplex.lift_ι]
    apply MonoidalClosed.uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, ← cancel_mono (selfTensored p).ι, Category.assoc,
      Subcomplex.lift_ι, whiskerLeft_squareFlip, hLZ, Equiv.apply_symm_apply]
  · change Subcomplex.lift ψ hle' ≫ ((selfTensored (toBase p)).ι ≫ arrowEnd _ 1) ≫ toBase p = τ
    rw [Category.assoc, ← Category.assoc _ (selfTensored (toBase p)).ι, Subcomplex.lift_ι, hψend]
  · rw [source, ← Category.assoc, ← Category.assoc, Subcomplex.lift_ι, curry_arrowEnd,
      Category.assoc, Subcomplex.lift_ι, lift_const_squareFlip, hLs, Iso.hom_inv_id_assoc,
      curry_uncurry]
  · rw [← Category.assoc, Subcomplex.lift_ι, hψop]

end selfTensored

namespace transformData

variable {qB : B ⟶ NDelta.{u} 1} {f : A ⟶ B} {hB : B ⟶ E}

/-- **The data of an integral transform are trivially fibred over their inputs**: an object of
`B`, as tensored over `A`, and a kernel determine the square up to a contractible choice. -/
theorem rlp_fst (hE : IsDeltaMonoidal 1 qE) (hh : IsMonoidalFunctor qB qE hB) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.fst _ _ : transformData qB f hB qE ⟶ _) := by
  have := quasicategory_nDelta_one.{u}
  have hp := hE.isCoCartesianFibration
  have hsp : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (edgeSpans.toEnds qE (NDelta.addMarked ≫ NDelta.markedArrow) NDelta.lastIntervalArrow) :=
    edgeSpans.rlp_toEnds NDelta.addMarked_markedArrow_arrowEnd_zero hp
      fun t F G hF hG => hE.isCategoricalEquivalence_splitMarked t hF hG
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {g c} sq => ?_⟩
  let Z : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let a : Δ[n] ⟶ (selfTensored qB : SSet.{u}) := c ≫ fst _ _ ≫ pullback.snd _ _
  let α : Δ[n] ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    a ≫ (selfTensored qB).ι ≫ (ihom (Δ[1] : SSet.{u})).map hB
  let τ : Δ[n] ⟶ NDelta.{u} 1 := a ≫ selfTensored.toBase qB
  let κ : Δ[n] ⟶ E := c ≫ snd _ _ ≫ (deltaUnderlying 1 qE).ι
  have hα : α ≫ (ihom (Δ[1] : SSet.{u})).map qE = τ ≫ NDelta.markedArrow := by
    simp only [α, τ, Category.assoc, ← Functor.map_comp, hh.1, selfTensored.ι_map]
  have hαc : ∀ k : (Δ[n] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge qE (ihomEdge (α.app _ k)) :=
    fun k => by
    change IsCoCartesianEdge qE
      (ihomEdge (((ihom (Δ[1] : SSet.{u})).map hB).app _ (a.app _ k).1))
    rw [ihomEdge_ihomMap]
    exact hh.2 _ (selfTensored.isCoCartesianEdge_vertex _)
  have hατ : α ≫ arrowEnd E 1 ≫ qE = τ := by
    rw [← map_arrowEnd, reassoc_of% hα, NDelta.markedArrow_arrowEnd_one, Category.comp_id]
  -- the boundary
  let w : (Z : SSet.{u}) ⟶ transformSquares qE := g ≫ pullback.snd _ _
  let r₀ : (Z : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    w ≫ pullback.fst _ _ ≫ (coCartesianArrows qE).ι
  let y₀ : (Z : SSet.{u}) ⟶ (selfTensored (selfTensored.toBase qE) : SSet.{u}) :=
    w ≫ pullback.snd _ _
  let l₀ : (Z : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    y₀ ≫ selfTensored.source (selfTensored.toBase qE) ≫ (selfTensored qE).ι
  have hin : w ≫ transformSquares.inputs qE = lift (Z.ι ≫ α) (Z.ι ≫ κ) := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% sq.w]
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [α, a, κ, leftModuleOfFunctor.arrow, Z]
  have hy₀α : y₀ ≫ (selfTensored (selfTensored.toBase qE)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad qE) = Z.ι ≫ α := by
    have := congrArg (· ≫ fst _ _) hin
    simpa [transformSquares.inputs, y₀] using this
  have hr₀κ : r₀ ≫ arrowEnd E 1 = Z.ι ≫ κ := by
    have := congrArg (· ≫ snd _ _) hin
    simpa [transformSquares.inputs, r₀] using this
  have hy₀τ : y₀ ≫ selfTensored.toBase (selfTensored.toBase qE) = Z.ι ≫ τ := by
    rw [← hατ, ← Category.assoc Z.ι, ← hy₀α]
    simp only [Category.assoc]
    rw [reassoc_of% map_arrowEnd (selfTensored.toOperad qE) (1 : Fin 2)]
    rfl
  have hl₀ : l₀ ≫ (ihom (Δ[1] : SSet.{u})).map qE =
      (Z.ι ≫ τ) ≫ NDelta.addMarked ≫ NDelta.markedArrow := by
    simp only [l₀, Category.assoc, selfTensored.ι_map]
    rw [reassoc_of% selfTensored.source_comp, reassoc_of% hy₀τ]
  have hwc := congrArg (w ≫ ·) (pullback.condition
    (f := (coCartesianArrows qE).ι ≫
      CartesianMonoidalCategory.lift (arrowEnd E 0) ((ihom (Δ[1] : SSet.{u})).map qE)))
  have hr₀ : r₀ ≫ (ihom (Δ[1] : SSet.{u})).map qE = (Z.ι ≫ τ) ≫ NDelta.lastIntervalArrow := by
    have := congrArg (· ≫ snd _ _) hwc
    simp only [Category.assoc, lift_snd] at this
    rw [← hy₀τ]
    simpa [r₀, y₀] using this
  have hlr₀ : l₀ ≫ arrowEnd E 0 = r₀ ≫ arrowEnd E 0 := by
    have := congrArg (· ≫ fst _ _) hwc
    simp only [Category.assoc, lift_fst] at this
    simp only [r₀, l₀, y₀, selfTensored.source, Category.assoc] at this ⊢
    exact this.symm
  have hl₀α : l₀ ≫ arrowEnd E 1 = Z.ι ≫ α ≫ arrowEnd E 0 := by
    rw [← Category.assoc Z.ι, ← hy₀α]
    simp only [l₀, selfTensored.source, Category.assoc, map_arrowEnd, selfTensored.toOperad]
  obtain ⟨σ₀, hσ₀l, hσ₀r, hσ₀b⟩ := edgeSpans.exists_lift qE
    (NDelta.addMarked ≫ NDelta.markedArrow) NDelta.lastIntervalArrow (Z.ι ≫ τ) l₀ r₀ hl₀ hr₀ hlr₀
    (fun k => selfTensored.isCoCartesianEdge_vertex _)
    (fun k => (vertex_mem_fullSubcomplex_iff _).1
      ((w ≫ pullback.fst _ _).app _ k).2)
  -- the span over the simplex
  let e : Δ[n] ⟶ spanEnds qE (NDelta.addMarked ≫ NDelta.markedArrow) NDelta.lastIntervalArrow :=
    pullback.lift (lift (α ≫ arrowEnd E 0) κ) τ (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, lift_fst, lift_fst_assoc]
        rw [← map_arrowEnd, reassoc_of% hα, NDelta.markedArrow_arrowEnd_zero,
          NDelta.markedArrow_arrowEnd_one, Category.comp_id]
      · simp only [Category.assoc, tensorHom_snd, lift_snd, lift_snd_assoc]
        rw [NDelta.lastIntervalArrow_arrowEnd_one, comp_const]
        simp only [κ, Category.assoc]
        rw [show (deltaUnderlying 1 qE).ι ≫ qE = SSet.const (NDelta.corolla.{u} 1) from
            fibre_ι_comp _ _, comp_const, comp_const])
  have hsq : CommSq σ₀ Z.ι
      (edgeSpans.toEnds qE (NDelta.addMarked ≫ NDelta.markedArrow) NDelta.lastIntervalArrow) e :=
    ⟨by
      apply pullback.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, edgeSpans.toEnds_left, reassoc_of% hσ₀l, hl₀α,
            Category.assoc]
          simp only [e, α, Category.assoc, pullback.lift_fst_assoc, lift_fst]
        · rw [Category.assoc, Category.assoc, edgeSpans.toEnds_right, reassoc_of% hσ₀r, hr₀κ]
          simp only [e, Category.assoc, pullback.lift_fst_assoc, lift_snd]
      · rw [Category.assoc, edgeSpans.toEnds_base, hσ₀b]
        simp only [e, Category.assoc, pullback.lift_snd]⟩
  have := hsp Z.ι (inferInstanceAs (Mono Z.ι))
  let σ := hsq.lift
  let l := σ ≫ edgeSpans.left qE (NDelta.addMarked ≫ NDelta.markedArrow) NDelta.lastIntervalArrow
  let r := σ ≫ edgeSpans.right qE (NDelta.addMarked ≫ NDelta.markedArrow) NDelta.lastIntervalArrow
  have hσb : σ ≫ edgeSpans.base qE _ _ = τ := by
    rw [← edgeSpans.toEnds_base, reassoc_of% hsq.fac_right, pullback.lift_snd]
  have hl : l ≫ (ihom (Δ[1] : SSet.{u})).map qE = τ ≫ NDelta.addMarked ≫ NDelta.markedArrow := by
    rw [Category.assoc, edgeSpans.left_map, reassoc_of% hσb]
  have hr : r ≫ (ihom (Δ[1] : SSet.{u})).map qE = τ ≫ NDelta.lastIntervalArrow := by
    rw [Category.assoc, edgeSpans.right_map, reassoc_of% hσb]
  have hlα : l ≫ arrowEnd E 1 = α ≫ arrowEnd E 0 := by
    rw [Category.assoc, ← edgeSpans.toEnds_left, reassoc_of% hsq.fac_right,
      pullback.lift_fst_assoc, lift_fst]
  have hrκ : r ≫ arrowEnd E 1 = κ := by
    rw [Category.assoc, ← edgeSpans.toEnds_right, reassoc_of% hsq.fac_right,
      pullback.lift_fst_assoc, lift_snd]
  have hrc : Subcomplex.range r ≤ coCartesianArrows qE :=
    range_le_fullSubcomplex r fun k => edgeSpans.isCoCartesianEdge_right qE _ _ _
  obtain ⟨y, hyZ, hyτ, hyl, hyα⟩ := selfTensored.exists_squares hp Z τ l α hl hα hlα
    (fun k => edgeSpans.isCoCartesianEdge_left qE _ _ _) hαc y₀ hy₀τ
    (by rw [← Category.assoc Z.ι, hsq.fac_left, hσ₀l]) hy₀α
  let z : Δ[n] ⟶ transformSquares qE := pullback.lift (Subcomplex.lift r hrc) y (by
    rw [← Category.assoc, Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, selfTensored.source]
      rw [Category.assoc, ← edgeSpans.left_start, ← Category.assoc σ,
        show σ ≫ edgeSpans.left qE _ _ = l from rfl, ← hyl]
      simp only [selfTensored.source, Category.assoc]
    · simp only [Category.assoc, lift_snd]
      rw [hr, reassoc_of% hyτ])
  have hzin : z ≫ transformSquares.inputs qE = lift α κ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [transformSquares.inputs, Category.assoc, lift_fst, z,
        pullback.lift_snd_assoc, hyα]
    · simp only [transformSquares.inputs, Category.assoc, lift_snd, z,
        pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc, hrκ]
  refine ⟨⟨⟨pullback.lift c z ?_, ?_, pullback.lift_fst _ _ _⟩⟩⟩
  · rw [hzin]
    apply CartesianMonoidalCategory.hom_ext <;> simp [α, a, κ, leftModuleOfFunctor.arrow]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, sq.w]
    · rw [Category.assoc, pullback.lift_snd]
      apply pullback.hom_ext
      · rw [← cancel_mono (coCartesianArrows qE).ι, Category.assoc, Category.assoc,
          pullback.lift_fst_assoc, Subcomplex.lift_ι, ← Category.assoc Z.ι, hsq.fac_left, hσ₀r]
        rfl
      · rw [Category.assoc, pullback.lift_snd, hyZ]

end transformData

end InfinityCat
