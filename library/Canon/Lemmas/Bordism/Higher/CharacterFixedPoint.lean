/-
Homotopy fixed points with one underlying framed field theory, given by homomorphisms to a
discrete group.
-/
import Canon.HigherCat.SingularCompHom
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.EquivariantPairing
import Canon.Lemmas.HigherCat.MonoidalFunAction
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.SingleObj

/-!
# Homotopy fixed points with one underlying framed field theory

A topological group `Γ` acts on the `n`-framed field theories through a continuous homomorphism
`χ : Γ → O(n)`. The nerve of the category with one object whose arrows are the elements of a
discrete group `M` is the classifying space of `M`, and the framed field theory with values in
it that is constant at its only vertex is fixed by `Γ`. Every continuous homomorphism
`w : Γ → M` makes this theory a homotopy fixed point, `characterFixedPoint w χ`, and the one of
`w` lies in the path component of the one of the trivial homomorphism for the trivial `w` only.
So homotopy fixed points with the same underlying framed field theory can lie in different path
components.

To tell them apart, let `v` be a map from a simplicial set `Y` with an action of a simplicial
group `G` to the nerve that does not change under the vertices of `G`. An equivariant map from
the universal space of `G` to `Y` sends the edge from the unit to a vertex `g` of `G` to an edge
of `Y`, whose image under `v` is an element of `M`, and an edge between two equivariant maps
conjugates this element.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace HigherBord.CharacterFixedPoint

open HigherCat HigherCat.homotopyFixedPoints

variable {M : Type} [Group M]

/-! ### The element of the group at an edge -/

/-- The element of the group `M` at an edge of the nerve of the category with one object whose
arrows are the elements of `M`. -/
def label (x : (nerve (SingleObj M)) _⦋1⦌) : M :=
  x.map' 0 1

/-- The elements at the faces of a triangle: the one at the long edge is the product of the
other two. -/
theorem label_δ_one (x : (nerve (SingleObj M)) _⦋2⦌) :
    label ((nerve (SingleObj M)).δ 1 x) =
      label ((nerve (SingleObj M)).δ 0 x) * label ((nerve (SingleObj M)).δ 2 x) :=
  x.map'_comp 0 1 2

variable {G Y : SSet.{0}} [GrpObj G] [ModObj G Y]

/-- The edge of the universal space of a simplicial group from the unit to a vertex `g`. -/
def unitEdge (g : G _⦋0⦌) : (universalSpace G) _⦋1⦌ :=
  fun i => G.map (⦋1⦌.const ⦋0⦌ 0).op (if i = 0 then oneApp G _ else g)

/-- The element of the group at the value of a homotopy fixed point, an equivariant map from the
universal space, at the edge from the unit to the vertex `g`. -/
def holonomy (v : Y ⟶ nerve (SingleObj M)) (g : G _⦋0⦌)
    (h : (homotopyFixedPoints G Y) _⦋0⦌) : M :=
  label (v.app (op ⦋1⦌) (h.1.app (op ⦋1⦌) (⦋1⦌.const ⦋0⦌ 0).op (unitEdge g)))

/-- An edge between two homotopy fixed points conjugates their elements of the group, for a map
to the nerve that does not change under the vertex `g`. -/
theorem exists_holonomy_mul_eq (v : Y ⟶ nerve (SingleObj M)) (g : G _⦋0⦌)
    (hv : ∀ y : Y _⦋1⦌, v.app (op ⦋1⦌) (smulApp G Y (G.map (⦋1⦌.const ⦋0⦌ 0).op g) y) =
      v.app (op ⦋1⦌) y) {h h' : (homotopyFixedPoints G Y) _⦋0⦌} (e : SSet.Edge h h') :
    ∃ m : M, holonomy v g h' * m = m * holonomy v g h := by
  obtain ⟨η, h0, h1⟩ := e
  let T (φ ψ : ⦋2⦌ ⟶ ⦋1⦌) : (nerve (SingleObj M)) _⦋2⦌ :=
    v.app (op ⦋2⦌) (η.1.app (op ⦋2⦌) ψ.op ((universalSpace G).map φ.op (unitEdge g)))
  let L (φ ψ : ⦋1⦌ ⟶ ⦋1⦌) : M := label (v.app (op ⦋1⦌)
    (η.1.app (op ⦋1⦌) ψ.op ((universalSpace G).map φ.op (unitEdge g))))
  have hT (φ ψ : ⦋2⦌ ⟶ ⦋1⦌) (i : Fin 3) : label ((nerve (SingleObj M)).δ i (T φ ψ)) =
      L (SimplexCategory.δ i ≫ φ) (SimplexCategory.δ i ≫ ψ) := by
    have e1 := congrArg (fun f => f (η.1.app (op ⦋2⦌) ψ.op
      ((universalSpace G).map φ.op (unitEdge g)))) (v.naturality (SimplexCategory.δ i).op)
    have e2 := congrArg (fun f => f ((universalSpace G).map φ.op (unitEdge g)))
      (η.1.naturality (SimplexCategory.δ i).op ψ.op)
    have e3 : (universalSpace G).map (SimplexCategory.δ i).op
        ((universalSpace G).map φ.op (unitEdge g)) =
        (universalSpace G).map (SimplexCategory.δ i ≫ φ).op (unitEdge g) := by
      rw [op_comp, Functor.map_comp_apply]
    refine congrArg label (e1.symm.trans (congrArg (v.app (op ⦋1⦌)) ?_))
    exact e2.symm.trans (congrArg (η.1.app (op ⦋1⦌) (SimplexCategory.δ i ≫ ψ).op) e3)
  have t1 := label_δ_one (T (SimplexCategory.σ 0) (SimplexCategory.σ 1))
  have t2 := label_δ_one (T (SimplexCategory.σ 1) (SimplexCategory.σ 0))
  have c0 : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by decide
  have c1 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ := by decide
  have c2 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      ⦋1⦌.const ⦋1⦌ 0 := by decide
  have d0 : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      ⦋1⦌.const ⦋1⦌ 1 := by decide
  have d1 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by decide
  have d2 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 _ := by decide
  rw [hT, hT, hT, c0, c1, c2, d0, d1, d2] at t1 t2
  have e0 : L (𝟙 _) (⦋1⦌.const ⦋1⦌ 0) = holonomy v g h := by
    subst h0
    have h2 : ⦋1⦌.const ⦋1⦌ 0 = ⦋1⦌.const ⦋0⦌ 0 ≫ SimplexCategory.δ (1 : Fin 2) := by decide
    refine congrArg (fun z => label (v.app (op ⦋1⦌) z)) ?_
    rw [h2, op_id, Functor.map_id_apply]
    rfl
  have e1 : L (𝟙 _) (⦋1⦌.const ⦋1⦌ 1) = holonomy v g h' := by
    subst h1
    have h2 : ⦋1⦌.const ⦋1⦌ 1 = ⦋1⦌.const ⦋0⦌ 0 ≫ SimplexCategory.δ (0 : Fin 2) := by decide
    refine congrArg (fun z => label (v.app (op ⦋1⦌) z)) ?_
    rw [h2, op_id, Functor.map_id_apply]
    rfl
  have e2 : L (⦋1⦌.const ⦋1⦌ 1) (𝟙 _) = L (⦋1⦌.const ⦋1⦌ 0) (𝟙 _) := by
    have h2 : (universalSpace G).map (⦋1⦌.const ⦋1⦌ 1).op (unitEdge g) =
        smulApp G (universalSpace G) (G.map (⦋1⦌.const ⦋0⦌ 0).op g)
          ((universalSpace G).map (⦋1⦌.const ⦋1⦌ 0).op (unitEdge g)) := by
      funext i
      have h3 (b : ⦋1⦌ ⟶ ⦋1⦌) (x : G _⦋0⦌) : G.map b.op (G.map (⦋1⦌.const ⦋0⦌ 0).op x) =
          G.map (⦋1⦌.const ⦋0⦌ 0).op x := by
        rw [← Functor.map_comp_apply, ← op_comp]
        rfl
      refine (h3 _ _).trans (Eq.symm ?_)
      rw [smulApp_universalSpace_apply]
      refine (congrArg (mulApp G _) (h3 _ _)).trans ?_
      change mulApp G (G.map _ g) (G.map _ (oneApp G _)) = G.map _ g
      rw [map_oneApp, mulApp_oneApp]
    refine congrArg label (Eq.trans ?_ (hv _))
    exact congrArg (v.app (op ⦋1⦌)) ((congrArg (η.1.app (op ⦋1⦌) _) h2).trans (η.2 _ _ _ _))
  refine ⟨L (⦋1⦌.const ⦋1⦌ 0) (𝟙 _), ?_⟩
  rw [← e0, ← e1, ← t1, t2, e2]

/-- Whether the element of the group at a homotopy fixed point is the unit depends on the path
component of the homotopy fixed point only, for a map to the nerve that does not change under the
vertex `g`. -/
theorem holonomy_eq_one_iff (v : Y ⟶ nerve (SingleObj M)) (g : G _⦋0⦌)
    (hv : ∀ y : Y _⦋1⦌, v.app (op ⦋1⦌) (smulApp G Y (G.map (⦋1⦌.const ⦋0⦌ 0).op g) y) =
      v.app (op ⦋1⦌) y) {h h' : (homotopyFixedPoints G Y) _⦋0⦌}
    (e : SSet.π₀.mk h = SSet.π₀.mk h') : holonomy v g h = 1 ↔ holonomy v g h' = 1 := by
  refine iff_of_eq (congrArg (SSet.π₀.lift (fun h => holonomy v g h = 1) fun h h' E => ?_) e)
  obtain ⟨m, hm⟩ := exists_holonomy_mul_eq v g hv E
  refine propext ⟨fun e => ?_, fun e => ?_⟩
  · rw [e, mul_one] at hm
    exact mul_eq_right.1 hm
  · rw [e, one_mul] at hm
    exact mul_eq_left.1 hm.symm

/-! ### The homotopy fixed point of a homomorphism -/

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace M] [DiscreteTopology M]

/-- A continuous homomorphism to a discrete group is constant along a singular simplex. -/
theorem apply_eq_apply (w : Γ →ₜ* M) {l : ℕ} (γ : C(ExtSimplex l, Γ)) (s t : ExtSimplex l) :
    w (γ s) = w (γ t) :=
  have := ExtSimplex.preconnectedSpace l
  PreconnectedSpace.constant this (f := fun s => w (γ s)) (w.continuous_toFun.comp γ.continuous)

variable [IsTopologicalGroup Γ] (w : Γ →ₜ* M)

/-- The map from the universal space of `Γ` to the nerve of the discrete group `M` given by a
continuous homomorphism `w : Γ → M`: the edge from `g_i` to `g_j` of a family of singular
simplices of `Γ` goes to `w(g_j)⁻¹ w(g_i)`, the homomorphism being constant along singular
simplices. -/
def characterMap : universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop Γ) ⟶
    nerve (SingleObj M) where
  app c := ↾fun x =>
    { obj := fun _ => SingleObj.star M
      map := fun {i j} _ =>
        (w ((show C(ExtSimplex c.unop.len, Γ) from x j) (ExtSimplex.vertex 0)))⁻¹ *
          w ((show C(ExtSimplex c.unop.len, Γ) from x i) (ExtSimplex.vertex 0))
      map_id := fun i => inv_mul_cancel _
      map_comp := fun {i j k} _ _ => by
        rw [SingleObj.comp_as_mul]
        group }
  naturality c d θ := by
    ext x
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    have h (k : Fin (d.unop.len + 1)) : w ((show C(ExtSimplex d.unop.len, Γ) from
        (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop Γ)).map θ x k)
          (ExtSimplex.vertex 0)) = w ((show C(ExtSimplex c.unop.len, Γ) from
            x (θ.unop.toOrderHom k)) (ExtSimplex.vertex 0)) :=
      apply_eq_apply w (show C(ExtSimplex c.unop.len, Γ) from x (θ.unop.toOrderHom k)) _ _
    exact congrArg₂ (fun a b : M => a⁻¹ * b) (h j) (h i)

/-- The map to the nerve given by a homomorphism does not change under the group. -/
theorem characterMap_smulApp {c : SimplexCategoryᵒᵖ}
    (g : (ContinuousMap.yonedaPresheaf extSimplexTop Γ).obj c)
    (x : (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop Γ)).obj c) :
    (characterMap w).app c (smulApp _ _ g x) = (characterMap w).app c x := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  change (w (_ * _))⁻¹ * w (_ * _) = (w _)⁻¹ * w _
  rw [map_mul, map_mul]
  group

omit [IsTopologicalGroup Γ] in
/-- The map of the trivial homomorphism sends every simplex to the degenerate simplex at the
vertex of the nerve. -/
theorem characterMap_one_app {c : SimplexCategoryᵒᵖ} (b : op ⦋0⦌ ⟶ c)
    (x : (universalSpace (ContinuousMap.yonedaPresheaf extSimplexTop Γ)).obj c) :
    (characterMap (1 : Γ →ₜ* M)).app c x =
      (nerve (SingleObj M)).map b (ComposableArrows.mk₀ (SingleObj.star M)) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact inv_mul_cancel (1 : M)

variable {n : ℕ} (χ : Γ →ₜ* Matrix.orthogonalGroup (Fin n) ℝ)

/-- The homotopy fixed point of `Γ`, which acts through `χ`, on the framed field theories with
values in the nerve of the discrete group `M` that a continuous homomorphism `w : Γ → M` gives:
the constant framed field theories at the simplices of the map of `w` to the nerve. -/
noncomputable def characterFixedPoint :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (nerve (SingleObj M))) χ
    (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
      (symmMonoidalFun (PBordFrGamma n n) (constSSetGamma n (nerve (SingleObj M)))).core) _⦋0⦌ :=
  letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (nerve (SingleObj M))) χ
  ⟨Functor.HomObj.ofNatTrans (characterMap w ≫ symmMonoidalFun.constMap (PBordFrGamma n n) _),
    fun c _ g x => (congrArg ((symmMonoidalFun.constMap (PBordFrGamma n n) _).app c)
      (characterMap_smulApp w g x)).trans (Subtype.ext rfl)⟩

/-- The framed field theory underlying the homotopy fixed point of a homomorphism is the constant
one, whatever the homomorphism. -/
theorem forget_characterFixedPoint :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (nerve (SingleObj M))) χ
    (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) (characterFixedPoint w χ) =
      symmMonoidalFun.constObj (PBordFrGamma n n) (K := nerve (SingleObj M))
        (ComposableArrows.mk₀ (SingleObj.star M)) := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (nerve (SingleObj M))) χ
  refine (homotopyFixedPoints.forget_app_apply _ _ (op ⦋0⦌) _).trans
    (Eq.trans ?_ (symmMonoidalFun.constMap_app_zero (PBordFrGamma n n) _))
  exact congrArg ((symmMonoidalFun.constMap (PBordFrGamma n n) (nerve (SingleObj M))).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The value at the empty bordism of a framed field theory does not change under the group. -/
theorem evalObj_emptyObj_smulApp {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (g : Γ)
    (c : SimplexCategoryᵒᵖ) (y : (symmMonoidalFun (PBordFrGamma n n) C).core.obj c) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    (symmMonoidalFun.evalObj (A := PBordFrGamma n n) C (PBordStrGamma.emptyObj _ _ n n)).app c
        (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop Γ) _
          ((ContinuousMap.yonedaPresheaf extSimplexTop Γ).map (c.unop.const ⦋0⦌ 0).op
            (ContinuousMap.const _ g)) y) =
      (symmMonoidalFun.evalObj (A := PBordFrGamma n n) C (PBordStrGamma.emptyObj _ _ n n)).app c
        y := by
  refine (symmMonoidalFun.evalObj_smul
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
    (PBordFrGamma n n) C (ContinuousMap.const _ (χ g)) _ c y).trans ?_
  refine congrArg (fun p => (symmMonoidalFun.evalObj (A := PBordFrGamma n n) C p).app c y) ?_
  exact Subtype.ext (Prod.ext rfl (funext fun _ => Set.image_empty _))

/-- The element of the group at the homotopy fixed point of a homomorphism `w`, for the value at
the empty bordism and a point `g` of `Γ`, is the inverse of `w(g)`. -/
theorem holonomy_characterFixedPoint (g : Γ) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (nerve (SingleObj M))) χ
    holonomy (symmMonoidalFun.evalObj (A := PBordFrGamma n n)
        (constSSetGamma n (nerve (SingleObj M))) (PBordStrGamma.emptyObj _ _ n n))
      (ContinuousMap.const _ g) (characterFixedPoint w χ) = (w g)⁻¹ := by
  change (w g)⁻¹ * w 1 = _
  rw [map_one, mul_one]

/-- The homotopy fixed points of a homomorphism and of the trivial homomorphism, which have the
same underlying framed field theory, lie in one path component only if the homomorphism is
trivial. -/
theorem π₀_mk_characterFixedPoint_eq_iff :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (nerve (SingleObj M))) χ
    SSet.π₀.mk (characterFixedPoint w χ) = SSet.π₀.mk (characterFixedPoint 1 χ) ↔ w = 1 := by
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom n (constSSetGamma n (nerve (SingleObj M))) χ
  refine ⟨fun e => ContinuousMonoidHom.ext fun g => ?_, fun e => by rw [e]⟩
  have h := holonomy_eq_one_iff (symmMonoidalFun.evalObj (A := PBordFrGamma n n)
    (constSSetGamma n (nerve (SingleObj M))) (PBordStrGamma.emptyObj _ _ n n))
      (G := ContinuousMap.yonedaPresheaf extSimplexTop Γ) (ContinuousMap.const _ g)
      (evalObj_emptyObj_smulApp χ g (op ⦋1⦌)) e
  exact inv_eq_one.1 ((holonomy_characterFixedPoint w χ g).symm.trans
    (h.2 ((holonomy_characterFixedPoint 1 χ g).trans inv_one)))

/-- The restriction of constant functors along a pairing of the bordisms gives the constant
functors: every simplex of constant functors goes to the same simplex of constant functors. -/
theorem pair_constMap {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {S K : SSet.{0}}
    (j : ∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ),
      (A.obj m).obj k ⊗ S ⟶ (A'.obj m).obj k)
    (hmap : ∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
      (A.obj m).map g ▷ S ≫ j m k' = j m k ≫ (A'.obj m).map g)
    (happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
      (A.map f).app k ▷ S ≫ j m' k = j m k ≫ (A'.map f).app k)
    (c : SimplexCategoryᵒᵖ) (x : K.obj c) (s : S.obj c) :
    (symmMonoidalFun.pair j hmap happ (constSSetGamma n K)).app c
      ((symmMonoidalFun.constMap A' K).app c x, s) = (symmMonoidalFun.constMap A K).app c x :=
  Subtype.ext rfl

end HigherBord.CharacterFixedPoint
