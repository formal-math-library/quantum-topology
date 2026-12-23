import Canon.FactorizationHomology.Grid
import Canon.Lemmas.InfinityCat.TypeFamiliesConstant
import Canon.InfinityCat.Models.TypeProductsFree
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FactorizationHomology.FramedOperad
import Canon.Lemmas.InfinityCat.CoCartesianPreserve

/-!
# Commutative monoids as algebras over the little cubes

A commutative monoid `A` is an algebra over the little `n`-cubes in sets with the cartesian
product: a union of cubes goes to the power of `A` by its set of cubes, a family to the family of
these powers and an embedding to the map that adds the values over the cubes in one cube.  It is
also an algebra with `n` compatible multiplications, all equal to the addition.

## Main definitions and results

* `FactorizationHomology.FrFam.componentsFunctor`: a piece goes to its set of connected
  components.
* `FactorizationHomology.monoidAlgebra A n`, `FactorizationHomology.isSymMonFunctor_monoidAlgebra`:
  the algebra of `A` over the little cubes.
* `FactorizationHomology.monoidDeltaAlg A n`, `FactorizationHomology.isDeltaAlg_monoidDeltaAlg`:
  `A` with `n` equal multiplications.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FactorizationHomology

noncomputable section

variable {n : ℕ}

/-- The open cube is preconnected. -/
theorem preconnectedSpace_cube : PreconnectedSpace (Cube n) :=
  isPreconnected_iff_preconnectedSpace.1 (by
    have h : Cube n = Set.pi Set.univ fun _ : Fin n => Set.Ioo (-1 : ℝ) 1 := by
      ext x
      simp [Cube, abs_lt]
    rw [h]
    exact isPreconnected_univ_pi fun _ => isPreconnected_Ioo)

/-- Two points in the same cube of a union of cubes are in the same connected component. -/
theorem connectedComponents_mk_cube_eq {k : ℕ} (c : Fin k) (y y' : Cube n) :
    (ConnectedComponents.mk (c, y) : ConnectedComponents (Fin k × Cube n)) =
      ConnectedComponents.mk (c, y') := by
  have := preconnectedSpace_cube (n := n)
  have hs := (isPreconnected_range (ConnectedComponents.continuous_coe.comp
    ((continuous_const (y := c)).prodMk (continuous_id (X := Cube n))))).subsingleton
  exact hs ⟨y, rfl⟩ ⟨y', rfl⟩

/-- A union of one cube has one connected component. -/
theorem subsingleton_connectedComponents_cube :
    Subsingleton (ConnectedComponents (Fin 1 × Cube n)) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨⟨c, y⟩, rfl⟩ := ConnectedComponents.surjective_coe a
  obtain ⟨⟨c', y'⟩, rfl⟩ := ConnectedComponents.surjective_coe b
  obtain rfl : c = c' := Subsingleton.elim _ _
  exact connectedComponents_mk_cube_eq c y y'

namespace FrFam

/-- The family of the sets of connected components of a family of pieces. -/
def componentsObj (X : FrFam.{1} n) : TypeFam :=
  ⟨X.card, fun i => ConnectedComponents (X.piece i).pts⟩

/-- Where a slot sends a component. -/
def componentOfSlot {P : Piece n} {Y : FrFam.{1} n} (s : Slot P Y)
    (c : ConnectedComponents P.pts) : Option (componentsObj Y).total :=
  Sum.elim (fun _ => none)
    (fun x => some ⟨x.1, x.2.map.continuous.connectedComponentsMap c⟩) s

/-- The partial map of components lies over the index map. -/
theorem componentOfSlot_map_fst {P : Piece n} {Y : FrFam.{1} n} (s : Slot P Y)
    (c : ConnectedComponents P.pts) : (componentOfSlot s c).map Sigma.fst = s.index := by
  rcases s with u | ⟨j, e⟩ <;> rfl

/-- The functor from families of pieces to families of types that sends a piece to the set of
its connected components and an embedding to the map of components. -/
def componentsFunctor (n : ℕ) : FrFam.{1} n ⥤ TypeFam where
  obj X := componentsObj X
  map f := ⟨(Hom.index f, fun c => componentOfSlot (f.1 c.1) c.2),
    fun c => componentOfSlot_map_fst _ _⟩
  map_id X := TypeFam.hom_ext rfl (funext fun ⟨i, c⟩ => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rfl)
  map_comp {X Y Z} f g := TypeFam.hom_ext (indexFunctor n |>.map_comp f g) (funext fun ⟨i, c⟩ => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change componentOfSlot (Slot.comp g.1 (f.1 i)) _ =
      (componentOfSlot (f.1 i) _).bind fun d => componentOfSlot (g.1 d.1) d.2
    rcases hf : f.1 i with u | ⟨j, e⟩
    · rfl
    · rcases hg : g.1 j with u | ⟨l, e'⟩
      · rw [Slot.comp_inr_inl g.1 j e hg]
        change none = componentOfSlot (g.1 j) _
        rw [hg]
        rfl
      · rw [Slot.comp_inr_inr g.1 j e hg]
        change _ = componentOfSlot (g.1 j) _
        rw [hg]
        rfl)

/-- Along a path of morphisms the components of the images of a point stay the same. -/
theorem isConstantOnEdges_componentsFunctor (n : ℕ) :
    CoherentNerve.IsConstantOnEdges (componentsFunctor n) := by
  intro X Y e
  have hidx := isConstantOnEdges_indexFunctor n e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq] at hidx ⊢
  refine TypeFam.hom_ext hidx (funext fun ⟨i, c⟩ => ?_)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let g : ∀ j : Fin Y.card, Emb1 (X.piece i) (Y.piece j) → ConnectedComponents (Y.piece j).pts :=
    fun j e => ConnectedComponents.mk (e.map x)
  have hg : ∀ j, Continuous (g j) := fun j => ConnectedComponents.continuous_coe.comp
    ((continuous_eval_const x :
      Continuous fun h : C((X.piece i).pts, (Y.piece j).pts) => h x).comp
      (Emb1.continuous_map _ _))
  let Φ : (X ⟶ Y) → PUnit.{1} ⊕ Σ j : Fin Y.card, ConnectedComponents (Y.piece j).pts := fun f =>
    Sum.map id (Sigma.map (id : Fin Y.card → Fin Y.card) g) (f.1 i)
  have hΦ : Continuous Φ := (Continuous.sumMap continuous_id (Continuous.sigma_map hg)).comp
    ((continuous_apply i).comp (continuous_subtype_val : Continuous fun f : X ⟶ Y => f.1))
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hsub := (isPreconnected_range (hΦ.comp
    (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) (op ⦋1⦌) e).continuous)).subsingleton
  have key : ∀ f : X ⟶ Y, componentOfSlot (f.1 i) (ConnectedComponents.mk x) =
      Sum.elim (fun _ => none) some (Φ f) := fun f => by
    change componentOfSlot (f.1 i) _ = Sum.elim (fun _ => none) some (Sum.map _ _ (f.1 i))
    rcases f.1 i with u | ⟨j, ε⟩ <;> rfl
  exact (key _).trans ((congrArg (Sum.elim (fun _ => none) some)
    (hsub ⟨_, rfl⟩ ⟨_, rfl⟩)).trans (key _).symm)

end FrFam

/-- The morphism to the unions of cubes is a bijection on cubes. -/
theorem existsUnique_components_unionHom {m l : ℕ} {k : Fin m → ℕ}
    {α : Fin m → Option (Fin l)} {N : Fin l → ℕ}
    (e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃ Fin (N j))
    (y : (FrFam.componentsObj (RectFam.cubesFam.{1} (n := n) N)).total) :
    ∃! x, ((FrFam.componentsFunctor n).map (RectFam.unionHom.{1} (n := n) e).1).1.2 x =
      some y := by
  obtain ⟨j, d⟩ := y
  obtain ⟨⟨c, p⟩, rfl⟩ := ConnectedComponents.surjective_coe d
  obtain ⟨⟨i, a⟩, rfl⟩ := (e j).surjective c
  refine ⟨⟨i.1, ConnectedComponents.mk (a, p)⟩, ?_, ?_⟩
  · change FrFam.componentOfSlot (RectFam.unionSlot e i.1) _ = _
    rw [RectFam.unionSlot_of_some e i.2]
    rfl
  · rintro ⟨i', d'⟩ h
    obtain ⟨⟨a', p'⟩, rfl⟩ := ConnectedComponents.surjective_coe d'
    change FrFam.componentOfSlot (RectFam.unionSlot e i') _ = _ at h
    rcases hα : α i' with _ | j'
    · have h1 := (congrArg (Option.map Sigma.fst) h).symm.trans
        ((FrFam.componentOfSlot_map_fst _ _).trans (RectFam.index_unionSlot e i'))
      rw [hα] at h1
      cases h1
    · rw [RectFam.unionSlot_of_some e hα] at h
      have h' := Option.some.inj h
      obtain rfl : j' = j := congrArg Sigma.fst h'
      have h2 := eq_of_heq (Sigma.mk.inj h').2
      have h3 : e j' ⟨⟨i', hα⟩, a'⟩ = e j' ⟨i, a⟩ :=
        congrArg (Continuous.connectedComponentsLift
          (continuous_fst : Continuous (Prod.fst : Fin (N j') × Cube n → Fin (N j')))) h2
      cases (e j').injective h3
      exact congrArg (Sigma.mk _) (connectedComponents_mk_cube_eq a' p' p)

variable (A : Type) [AddCommMonoid A]

/-- The functor from families of pieces to sets that sends a piece to the finitely supported
functions on its components with values in `A`. -/
def monoidFunctor (n : ℕ) : FrFam.{1} n ⥤ TypeProd :=
  FrFam.componentsFunctor n ⋙ TypeProd.free A

/-- The functor of a monoid is constant on paths of morphisms. -/
theorem isConstantOnEdges_monoidFunctor (n : ℕ) :
    CoherentNerve.IsConstantOnEdges (monoidFunctor A n) := fun _ _ e =>
  congrArg (TypeProd.free A).map (FrFam.isConstantOnEdges_componentsFunctor n e)

/-- The commutative monoid `A` as an algebra over the little `n`-cubes. -/
def monoidAlgebra (n : ℕ) : (cubeFamilies.{1} n : SSet.{1}) ⟶ nerve TypeProd :=
  (cubeFamilies n).ι ≫ FrOp.toNerve (isConstantOnEdges_monoidFunctor A n)

/-- The algebra of a commutative monoid over the little cubes is symmetric monoidal: the value
at a union of cubes is the product of the values at the cubes. -/
theorem isSymMonFunctor_monoidAlgebra (n : ℕ) :
    IsSymMonFunctor (cubeFamilies.proj n) TypeProd.proj (monoidAlgebra A n) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨e, hm⟩ he
  obtain ⟨X, Y, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ e
  obtain ⟨hX, hY, hr⟩ := pieces_of_edge_mem_cubeFamilies f hm
  obtain ⟨⟨m⟩, P⟩ := X
  obtain ⟨k, hk⟩ : ∃ k : Fin m → ℕ, P = fun i => Sum.inl (k i) := by
    choose k hk using hX
    exact ⟨k, funext hk⟩
  subst hk
  let α : Fin m → Option (Fin Y.card) := FrFam.Hom.index f
  let u := RectFam.unionHom.{1} (n := n) (α := α) (k := k)
    fun j => Fintype.equivFin (Σ i : {i // α i = some j}, Fin (k i))
  refine isCoCartesianEdge_app_of_edge TypeProd.index (q := cubeFamilies.proj n)
    (monoidAlgebra A n) rfl he
    (u := ⟨_, RectFam.unionHom_mem_cubeFamilies _⟩)
    (RectFam.isCoCartesianEdge_unionHom fun j =>
      Fintype.equivFin (Σ i : {i // α i = some j}, Fin (k i))) ?_ ?_ ?_
  · exact Subtype.ext ((FrOp.δ_one_ofNerve_app_mk₁ u.1).trans
      (FrOp.δ_one_ofNerve_app_mk₁ f).symm)
  · refine (FrOp.proj_app_edge u.1).trans (Eq.trans ?_ (FrOp.proj_app_edge f).symm)
    exact congrArg (ComposableArrows.mk₁ (X₀ := FinPtd.of.{1} m) (X₁ := FinPtd.of Y.card))
      (RectFam.index_unionHom _)
  · change IsCoCartesianEdge TypeProd.proj ((FrOp.toNerve _).app _
      ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ u.1)))
    rw [FrOp.toNerve_app_edge]
    have h := (TypeProd.isSymMonFunctor_nerveMap_free A).2 _
      (TypeFam.isCoCartesianEdge_of_bijective ((FrFam.componentsFunctor n).map u.1)
        (existsUnique_components_unionHom _))
    rw [nerveMap_app_mk₁] at h
    exact h

/-- The set of points of a set of cells as a family of one-point types. -/
abbrev pointFam {B : Type 1} [Category.{0} B] (Φ : B ⥤ FinPtd.{1}) : B ⥤ TypeFam :=
  TypeFam.constFam Φ PUnit.{1}

/-- The algebra with `n` multiplications, all the addition of `A`, in a chosen pullback of sets
with the cartesian product along the cut functor. -/
def monoidDeltaAlg (n : ℕ) : NDelta.{1} n ⟶ pullback TypeProd.proj (NDelta.cut.{1} n) :=
  pullback.lift (nerveMap (pointFam (DeltaN.cut n) ⋙ TypeProd.free A)) (𝟙 _) rfl

/-- The algebra with `n` multiplications of `A` in sets. -/
theorem monoidDeltaAlg_fst (n : ℕ) :
    monoidDeltaAlg A n ≫ pullback.fst _ _ = nerveMap (pointFam (DeltaN.cut n) ⋙ TypeProd.free A) :=
  pullback.lift_fst _ _ _

/-- A commutative monoid is an algebra with `n` compatible multiplications. -/
theorem isDeltaAlg_monoidDeltaAlg (n : ℕ) :
    IsDeltaAlg (𝟙 (NDelta.{1} n)) (pullback.snd TypeProd.proj (NDelta.cut.{1} n))
      (monoidDeltaAlg A n) := by
  refine ⟨pullback.lift_snd _ _ _, fun e _ hin => ?_⟩
  obtain ⟨j, j', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  apply IsCoCartesianEdge.of_isPullback
    (IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} n))
  have h1 : (pullback.fst TypeProd.proj (NDelta.cut.{1} n)).app _
      ((monoidDeltaAlg A n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((TypeProd.free A).map ((pointFam (DeltaN.cut n)).map f)) :=
    (congrArg (fun φ : NDelta.{1} n ⟶ nerve TypeProd => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (monoidDeltaAlg_fst A n)).trans (nerveMap_app_mk₁ _ f)
  rw [h1]
  have h := (TypeProd.isSymMonFunctor_nerveMap_free A).2 _
    (TypeFam.isCoCartesianEdge_of_bijective ((pointFam (DeltaN.cut n)).map f) fun ⟨i', w⟩ => by
      obtain ⟨i, hi, hi'⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert hin i'
      refine ⟨⟨i, w⟩, ?_, ?_⟩
      · change ((DeltaN.cut n).map f i).map _ = _
        have hi1 : (DeltaN.cut n).map f i = some i' := hi
        rw [hi1]
        rfl
      · rintro ⟨i₂, w₂⟩ h
        obtain ⟨i₃, hi₃, h3⟩ := Option.map_eq_some_iff.1 h
        obtain rfl : i₃ = i' := congrArg Sigma.fst h3
        obtain rfl : w₂ = w := rfl
        exact congrArg (fun a => (⟨a, w₂⟩ : Σ _, PUnit.{1})) (hi' i₂ hi₃))
  rw [nerveMap_app_mk₁] at h
  exact h

end

end FactorizationHomology
