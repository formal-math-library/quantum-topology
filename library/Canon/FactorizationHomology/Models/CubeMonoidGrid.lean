import Canon.FactorizationHomology.Models.CubeMonoid
import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FactorizationHomology.Grid
import Canon.Lemmas.FactorizationHomology.GridBoxes
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# The algebra of a commutative monoid on grids of boxes

On grids in the standard cube the algebra of a commutative monoid `A` over the little cubes is
the family of the powers of `A` by the boxes, with the sums along the morphisms of grids.  For
another commutative monoid `B` the two such diagrams are isomorphic over pointed finite sets
exactly when `B` is isomorphic to `A`.

## Main definitions and results

* `FactorizationHomology.pointFamIso`: the boxes and the components of their cubes.
* `FactorizationHomology.gridPowers A`: the diagram of the powers of `A` on grids.
* `FactorizationHomology.nonempty_addEquiv_of_iso`, `FactorizationHomology.exists_iso_of_addEquiv`:
  the comparison of two monoids on grids.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FactorizationHomology

noncomputable section

open scoped Classical

variable {n : ℕ}

/-- The components of the cubes of a grid are the boxes of the grid. -/
def pointFamIso (n : ℕ) :
    pointFam (Grid.cells : CubeGrid.{1} n ⥤ FinPtd.{1}) ≅
      CubeGrid.toCubes.{1} n ⋙ FrFam.componentsFunctor n :=
  NatIso.ofComponents (fun g =>
    { hom := ⟨(some, fun x => some ⟨x.1, ConnectedComponents.mk ((0 : Fin 1),
          (⟨0, fun d => by simp⟩ : Cube n))⟩), fun _ => rfl⟩
      inv := ⟨(some, fun x => some ⟨x.1, PUnit.unit⟩), fun _ => rfl⟩
      hom_inv_id := TypeFam.hom_ext rfl (funext fun _ => rfl)
      inv_hom_id := TypeFam.hom_ext rfl (funext fun ⟨i, c⟩ => congrArg some
        (Sigma.ext rfl (heq_of_eq (subsingleton_connectedComponents_cube.elim _ c)))) })
    fun {g g'} f => by
      have h : Grid.cells.map f = FrFam.Hom.index ((CubeGrid.toCubes n).map f) :=
        funext fun i => (FrFam.Slot.index_ofOption (Y := CubeGrid.cubes g') _ _
          fun _ _ => Option.some_ne_none _).symm
      refine TypeFam.hom_ext (funext fun i => ?_) (funext fun x => ?_)
      · exact (Option.bind_fun_some _).trans (congrFun h i)
      · have key : ∀ (y z : Option ((CubeGrid.toCubes.{1} n ⋙
            FrFam.componentsFunctor n).obj g').total),
            y.map Sigma.fst = z.map Sigma.fst → y = z := by
          intro y z hyz
          rcases y with _ | ⟨i, c⟩ <;> rcases z with _ | ⟨i', c'⟩ <;>
            simp only [Option.map_none, Option.map_some] at hyz
          · rfl
          · cases hyz
          · cases hyz
          · obtain rfl := Option.some.inj hyz
            exact congrArg some (Sigma.ext rfl
              (heq_of_eq (subsingleton_connectedComponents_cube.elim c c')))
        refine key _ _ (((pointFam Grid.cells).map f ≫ _).2 x |>.trans ?_)
        refine Eq.trans ?_ ((_ ≫ (CubeGrid.toCubes n ⋙ FrFam.componentsFunctor n).map f :
          _ ⟶ _).2 x).symm
        exact (Option.bind_fun_some _).trans (congrFun h x.1)

variable (A B : Type) [AddCommMonoid A] [AddCommMonoid B]

/-- The powers of `A` by the boxes of grids, with the sums along morphisms of grids. -/
def gridPowers (n : ℕ) : CubeGrid.{1} n ⥤ TypeProd :=
  pointFam Grid.cells ⋙ TypeProd.free A

variable {A B}

/-- The value at the one point. -/
abbrev pointValue (y : PUnit.{1} →₀ A) : A :=
  y PUnit.unit

/-- A value of the pushforward along a partial map of finite sets is the sum over the fibre. -/
theorem mapPartial_apply_eq_sum {α β : Type} [Fintype α] (φ : α → Option β) (z : α →₀ A)
    (b : β) : Finsupp.mapPartial φ z b = ∑ a, if φ a = some b then z a else 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp [Finsupp.mapPartial_zero]
  | add z z' hz hz' =>
    rw [Finsupp.mapPartial_add, Finsupp.add_apply, hz, hz', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split <;> simp
  | single a m =>
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Finsupp.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    unfold Finsupp.mapPartial
    rw [Finsupp.mapDomain_single, Finsupp.single_eq_same]
    change Finsupp.single (φ a) m (some b) = _
    rw [Finsupp.single_apply]

/-- Along a morphism the powers are mapped by the sums over the fibres. -/
theorem gridPowers_map_apply {g g' : CubeGrid.{1} n} (f : g ⟶ g')
    (j : Fin ((gridPowers A n).obj g').card)
    (x : ∀ i, ((gridPowers A n).map f).index i = some j → ((gridPowers A n).obj g).mem i) :
    pointValue (A := A) (((gridPowers A n).map f).map j x) =
      ∑ i : Fin (DeltaN.numCells g.shape),
        if h : Grid.cells.map f i = some j then pointValue (A := A) (x i h) else 0 := by
  have h0 : ((gridPowers A n).map f).map j x =
      TypeProd.freeMap A ((pointFam Grid.cells).map f)
        (TypeProd.extend (Grid.cells.map f) j x) j := rfl
  rw [h0]
  refine (TypeProd.freeMap_apply _ _ _ _).trans ?_
  let : Fintype ((pointFam (Grid.cells : CubeGrid.{1} n ⥤ FinPtd.{1})).obj g).total :=
    inferInstanceAs (Fintype (Σ _ : Fin (DeltaN.numCells g.shape), PUnit.{1}))
  refine (mapPartial_apply_eq_sum (A := A) _ _ _).trans ?_
  refine Fintype.sum_equiv (M := A) (Equiv.sigmaUnique (Fin (DeltaN.numCells g.shape)) fun _ => PUnit.{1})
    _ _ fun ⟨i, u⟩ => ?_
  change _ = dite (Grid.cells.map f i = some j) (fun h => pointValue (A := A) (x i h))
    fun _ => 0
  by_cases h : Grid.cells.map f i = some j
  · refine ((if_pos ?_).trans ?_).trans (dif_pos h).symm
    · exact congrArg (Option.map fun i' => (⟨i', u⟩ : Σ _, PUnit.{1})) h
    · refine (TypeProd.sigmaFinsuppEquivPiFinsupp_symm_apply (A := A)
        (X := (pointFam Grid.cells).obj g) _ i u).trans ?_
      exact congrArg (fun y : PUnit.{1} →₀ A => y u)
        (TypeProd.extend_of_eq (X := fun _ => PUnit.{1} →₀ A) x h)
  · refine Eq.trans (if_neg fun h' => ?_) (dif_neg h (t := fun h => pointValue (A := A) (x i h))
      (e := fun _ => 0)).symm
    obtain ⟨j', hj', e⟩ := Option.map_eq_some_iff.1 h'
    exact h (hj'.trans (congrArg some (congrArg Sigma.fst e)))

/-- The component of a morphism of diagrams over pointed sets at one member. -/
theorem app_map_eq {g : CubeGrid.{1} n} (α : (gridPowers B n).obj g ⟶ (gridPowers A n).obj g)
    (hα : α.index = some) (j : Fin (DeltaN.numCells g.shape))
    (y : ∀ i, α.index i = some j → PUnit.{1} →₀ B) :
    α.map j y = α.map j fun _ _ => y j (congrFun hα j) := by
  congr 1
  funext i hi
  obtain rfl : i = j := Option.some.inj ((congrFun hα i).symm.trans hi)
  rfl

/-- If two monoids give isomorphic diagrams on grids, over pointed finite sets, they are
isomorphic: the bijection at one box is additive by the two boxes and the empty grid. -/
theorem nonempty_addEquiv_of_iso (hn : 0 < n) (e : gridPowers B n ≅ gridPowers A n)
    (he : ∀ g, (e.hom.app g).index = some) : Nonempty (B ≃+ A) := by
  let o := CubeGrid.mainBox n
  let j := CubeGrid.mainCell n
  let ψ : ∀ g : CubeGrid.{1} n, Fin (DeltaN.numCells g.shape) → B → A := fun g i b =>
    pointValue (A := A) ((e.hom.app g).map i fun _ _ => Finsupp.single PUnit.unit b)
  -- naturality, read at the one cell of the box
  have key : ∀ {g : CubeGrid.{1} n} (f : g ⟶ o), (∀ i, Grid.cells.map f i = some j) →
      ∀ x : Fin (DeltaN.numCells g.shape) → B, ψ o j (∑ i, x i) = ∑ i, ψ g i (x i) := by
    intro g f hf x
    have hnat := e.hom.naturality f
    let X : ∀ i, ((gridPowers B n).map f ≫ e.hom.app o).index i = some j →
        PUnit.{1} →₀ B := fun i _ => Finsupp.single PUnit.unit (x i)
    have h1 := TypeProd.map_eq_of_eq hnat j X
    change (e.hom.app o).map j _ = ((gridPowers A n).map f).map j _ at h1
    have h2 := (congrArg (pointValue (A := A)) (app_map_eq (e.hom.app o) (he o) j _).symm).trans
      ((congrArg (pointValue (A := A)) h1).trans (gridPowers_map_apply f j _))
    refine Eq.trans ?_ (h2.trans (Finset.sum_congr rfl fun i _ => ?_))
    · have hs : (Finsupp.single PUnit.unit (∑ i, x i) : PUnit.{1} →₀ B) =
          ((gridPowers B n).map f).map j fun i _ => Finsupp.single PUnit.unit (x i) :=
        Finsupp.ext fun u => by
          refine Eq.trans ?_ (gridPowers_map_apply (A := B) f j _).symm
          refine Finsupp.single_eq_same.trans (Finset.sum_congr rfl fun i _ => ?_)
          refine Eq.trans ?_ (dif_pos (hf i)).symm
          exact Finsupp.single_eq_same.symm
      exact congrArg (fun y : PUnit.{1} →₀ B => pointValue (A := A) ((e.hom.app o).map j
        fun _ _ => y)) hs
    · exact (dif_pos (hf i)).trans (congrArg (pointValue (A := A))
        (app_map_eq (e.hom.app g) (he g) i _))
  have h0 : ψ o j 0 = 0 := by
    have hN := CubeGrid.numCells_noBoxes hn
    have he' : IsEmpty (Fin (DeltaN.numCells (CubeGrid.noBoxes n).shape)) := by
      rw [hN]
      infer_instance
    simpa using key (CubeGrid.noBoxesHom n) (fun i => he'.elim i) fun _ => 0
  have hadd : ∀ a b, ψ o j (a + b) = ψ o j a + ψ o j b := by
    have hN := CubeGrid.numCells_twoBoxes hn
    have k2 : ∀ a b, ψ o j (a + b) = ψ _ (Fin.cast hN.symm 0) a + ψ _ (Fin.cast hN.symm 1) b := by
      intro a b
      have h := key (CubeGrid.twoBoxesHom n) CubeGrid.cells_map_twoBoxesHom
        fun i => ![a, b] (Fin.cast hN i)
      rw [← (finCongr hN).symm.sum_comp fun i => ![a, b] (Fin.cast hN i),
        ← (finCongr hN).symm.sum_comp fun i => ψ _ i (![a, b] (Fin.cast hN i))] at h
      simpa [Fin.sum_univ_two] using h
    intro a b
    have ha : ψ o j a = _ := (congrArg (ψ o j) (add_zero a).symm).trans (k2 a 0)
    have hb : ψ o j b = _ := (congrArg (ψ o j) (zero_add b).symm).trans (k2 0 b)
    have h00 : ψ o j 0 = _ := (congrArg (ψ o j) (add_zero (0 : B)).symm).trans (k2 0 0)
    rw [h0] at h00
    rw [k2, ha, hb]
    exact (add_zero _).symm.trans ((congrArg (_ + ·) h00).trans (by abel))
  have hbij : Function.Bijective (ψ o j) := by
    have hb := TypeProd.bijective_map_of_isIso (e.hom.app o) j
    let v : B ≃ (∀ i, (e.hom.app o).index i = some j → PUnit.{1} →₀ B) :=
      { toFun := fun b _ _ => Finsupp.single PUnit.unit b
        invFun := fun y => y j (congrFun (he o) j) PUnit.unit
        left_inv := fun b => Finsupp.single_eq_same
        right_inv := fun y => by
          funext i hi
          obtain rfl : i = j := Option.some.inj ((congrFun (he o) i).symm.trans hi)
          exact (Finsupp.unique_single _).symm }
    exact (((Finsupp.uniqueEquiv PUnit.unit : (PUnit.{1} →₀ A) ≃ A)).bijective.comp hb).comp v.bijective
  exact ⟨AddEquiv.ofBijective (⟨⟨ψ o j, h0⟩, hadd⟩ : B →+ A) hbij⟩

/-- Isomorphic monoids give diagrams on grids that are isomorphic over pointed finite sets. -/
theorem exists_iso_of_addEquiv (φ : B ≃+ A) :
    ∃ e : gridPowers B n ≅ gridPowers A n, ∀ g, (e.hom.app g).index = some := by
  let c : ∀ (C D : Type) [AddCommMonoid C] [AddCommMonoid D] (χ : C →+ D) (g : CubeGrid.{1} n),
      (gridPowers C n).obj g ⟶ (gridPowers D n).obj g := fun C D _ _ χ g =>
    ⟨some, fun j x => Finsupp.mapRange χ χ.map_zero (x j rfl)⟩
  refine ⟨NatIso.ofComponents (fun g =>
    { hom := c B A φ.toAddMonoidHom g
      inv := c A B φ.symm.toAddMonoidHom g
      hom_inv_id := TypeProd.hom_ext rfl fun j x => Finsupp.ext fun u => φ.symm_apply_apply _
      inv_hom_id := TypeProd.hom_ext rfl fun j x => Finsupp.ext fun u => φ.apply_symm_apply _ })
    fun {g g'} f => ?_, fun _ => rfl⟩
  refine TypeProd.hom_ext (funext fun i => Option.bind_fun_some _) fun j x => ?_
  refine Finsupp.ext fun u => ?_
  rw [TypeProd.comp_map, TypeProd.comp_map]
  refine Eq.trans ?_ (gridPowers_map_apply (A := A) f j _).symm
  refine (congrArg φ (gridPowers_map_apply (A := B) f j _)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Grid.cells.map f i = some j
  · refine ((congrArg φ (dif_pos h)).trans ?_).trans (dif_pos h).symm
    rfl
  · exact ((congrArg φ (dif_neg h)).trans (map_zero φ)).trans (dif_neg h).symm

end

end FactorizationHomology
