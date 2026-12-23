import Canon.AlgebraicTopology.SimplicialSpace.Bisimplicial
import Canon.AlgebraicTopology.SimplicialSpace.GeometricRealization.Sanity
import Canon.AlgebraicTopology.HomotopyColimit.Borel

universe u w

section

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SimplexCategory

namespace CategoryTheory.BisimplicialObject.Sanity

open _root_.CategoryTheory.SimplicialObject

/-- Every level `Z_{m,n}` of a bisimplicial k-space is a k-space.
Catalogue: ht-def-bisimplicial-space. -/
theorem bisimplicialKSpace_obj_isKSpace (Z : BisimplicialKSpace.{u, w})
    (m n : SimplexCategoryᵒᵖ) : UCompactlyGeneratedSpace.{u} (Z.obj (m, n)).toTop :=
  (Z.obj (m, n)).is_compactly_generated

/-- Horizontal and vertical face operators of a bisimplicial object commute:
`d_j^v ∘ d_i^h = d_i^h ∘ d_j^v : Z_{m+1,n+1} → Z_{m,n}`.
Catalogue: ht-def-bisimplicial-space. -/
theorem face_comm {C : Type*} [Category C] (Z : BisimplicialObject C) (m n : ℕ)
    (i : Fin (m + 2)) (j : Fin (n + 2)) :
    Z.map (Prod.mkHom (SimplexCategory.δ i).op (𝟙 (op ⦋n + 1⦌))) ≫
        Z.map (Prod.mkHom (𝟙 (op ⦋m⦌)) (SimplexCategory.δ j).op) =
      Z.map (Prod.mkHom (𝟙 (op ⦋m + 1⦌)) (SimplexCategory.δ j).op) ≫
        Z.map (Prod.mkHom (SimplexCategory.δ i).op (𝟙 (op ⦋n⦌))) := by
  rw [← Z.map_comp, ← Z.map_comp]
  congr 1

/-- The diagonal of the external product `(X ⊠ Y)_{m,n} = X_m ⊗ Y_n` is the levelwise product
`[n] ↦ X_n ⊗ Y_n`, with `θ` acting by `X(θ) ⊗ Y(θ)`.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
theorem diagonal_externalProduct {C : Type*} [Category C] [MonoidalCategory C]
    (X Y : SimplicialObject C) :
    (diagonal C).obj (Functor.prod X Y ⋙ tensor C) = Functor.prod' X Y ⋙ tensor C :=
  rfl

/-- The diagonal of `Z_{m,n} = X_n` (constant horizontally) is `X`, and so is the diagonal of
`Z_{m,n} = X_m` (constant vertically).
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
theorem diagonal_snd_fst {C : Type*} [Category C] (X : SimplicialObject C) :
    (diagonal C).obj (Prod.snd _ _ ⋙ X) = X ∧ (diagonal C).obj (Prod.fst _ _ ⋙ X) = X :=
  ⟨rfl, rfl⟩

/-- The point `∗` of the topological `0`-simplex. -/
noncomputable def pt : toTop.{u}.obj ⦋0⦌ := default

/-- The point `[x, ∗]` of `|W|` for a `0`-simplex `x` of a simplicial space. -/
noncomputable def vertex (W : SimplicialObject TopCat.{u}) (x : W _⦋0⦌) :
    geometricRealization.obj W :=
  coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj W) ⦋0⦌
    ((x, pt) : W _⦋0⦌ × toTop.{u}.obj ⦋0⦌)

/-- In `|W|` the two vertices of a `1`-simplex `w` are joined by the path `t ↦ [w, t]`. -/
theorem joined_vertex (W : SimplicialObject TopCat.{u}) (w : W _⦋1⦌) :
    Joined (vertex W (W.δ 1 w)) (vertex W (W.δ 0 w)) := by
  let F := (realizationBifunctor (𝟭 SimplexCategory)).obj W
  have key : ∀ i : Fin 2, vertex W (W.δ i w) =
      coend.ι F ⦋1⦌ ((w, toTop.{u}.map (SimplexCategory.δ i) pt) :
        W _⦋1⦌ × toTop.{u}.obj ⦋1⦌) :=
    fun i ↦ ConcreteCategory.congr_hom (coend.condition F (SimplexCategory.δ i))
      ((w, pt) : W _⦋1⦌ × toTop.{u}.obj ⦋0⦌)
  rw [key 1, key 0]
  exact Joined.map (f := fun t : toTop.{u}.obj ⦋1⦌ ↦ coend.ι F ⦋1⦌
      ((w, t) : W _⦋1⦌ × toTop.{u}.obj ⦋1⦌))
    (PathConnectedSpace.joined _ _)
    ((coend.ι F ⦋1⦌).hom.continuous.comp (continuous_const.prodMk continuous_id))

/-- The point `[[z, ∗], ∗]` of the iterated realization for `z ∈ Z_{0,0}`. -/
noncomputable def itVertex (Z : BisimplicialObject TopCat.{u}) (z : Z.obj (op ⦋0⦌, op ⦋0⦌)) :
    geometricRealization.obj (Functor.curry.obj Z ⋙ geometricRealization) :=
  vertex (Functor.curry.obj Z ⋙ geometricRealization)
    (vertex ((Functor.curry.obj Z).obj (op ⦋0⦌)) z)

/-- The iterated realization of the constant bisimplicial space at a point is a point.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem iteratedRealization_const_punit :
    Nonempty (iteratedRealization.obj ((Functor.const _).obj (TopCat.of PUnit.{u + 1})) ≅
      TopCat.of PUnit.{u + 1}) := by
  let W := Functor.curry.obj ((Functor.const (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)).obj
    (TopCat.of PUnit.{u + 1})) ⋙ geometricRealization
  have e : ∀ m, Nonempty (W.obj m ≅ TopCat.of PUnit.{u + 1}) :=
    fun _ ↦ SimplicialObject.Sanity.geometricRealization_const_punit
  let eW : W ≅ (SimplicialObject.const TopCat.{u}).obj (TopCat.of PUnit.{u + 1}) :=
    NatIso.ofComponents (fun m ↦ (e m).some) (fun _ ↦ TopCat.isTerminalPUnit.hom_ext _ _)
  obtain ⟨e₀⟩ := SimplicialObject.Sanity.geometricRealization_const_punit.{u}
  exact ⟨geometricRealization.mapIso eW ≪≫ e₀⟩

/-- For `Z_{m,n} = Y_m` (a simplicial space in the horizontal direction), the two vertices of a
`1`-simplex `σ ∈ Y_1` are joined by a path in `|Z|^it`: the horizontal direction is realized.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem joined_iteratedRealization_fst (Y : SimplicialObject TopCat.{u}) (σ : Y _⦋1⦌) :
    Joined (itVertex (Prod.fst _ _ ⋙ Y) (Y.δ 1 σ) : iteratedRealization.obj (Prod.fst _ _ ⋙ Y))
      (itVertex (Prod.fst _ _ ⋙ Y) (Y.δ 0 σ)) := by
  let Z : BisimplicialObject TopCat.{u} := Prod.fst _ _ ⋙ Y
  let W : SimplicialObject TopCat.{u} := Functor.curry.obj Z ⋙ geometricRealization
  let w : W _⦋1⦌ := vertex ((Functor.curry.obj Z).obj (op ⦋1⦌)) σ
  have key : ∀ i : Fin 2, W.δ i w = vertex ((Functor.curry.obj Z).obj (op ⦋0⦌)) (Y.δ i σ) :=
    fun i ↦ ConcreteCategory.congr_hom (coend.ι_map ((realizationBifunctor (𝟭 _)).map
      ((Functor.curry.obj Z).map (SimplexCategory.δ i).op)) ⦋0⦌)
      ((σ, pt) : Y _⦋1⦌ × toTop.{u}.obj ⦋0⦌)
  have h := joined_vertex W w
  rw [key 1, key 0] at h
  exact h

/-- For `Z_{m,n} = Y_n` (a simplicial space in the vertical direction), the two vertices of a
`1`-simplex `σ ∈ Y_1` are joined by a path in `|Z|^it`: the vertical direction is realized.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem joined_iteratedRealization_snd (Y : SimplicialObject TopCat.{u}) (σ : Y _⦋1⦌) :
    Joined (itVertex (Prod.snd _ _ ⋙ Y) (Y.δ 1 σ) : iteratedRealization.obj (Prod.snd _ _ ⋙ Y))
      (itVertex (Prod.snd _ _ ⋙ Y) (Y.δ 0 σ)) := by
  let Z : BisimplicialObject TopCat.{u} := Prod.snd _ _ ⋙ Y
  let W : SimplicialObject TopCat.{u} := Functor.curry.obj Z ⋙ geometricRealization
  exact Joined.map (f := vertex W) (joined_vertex ((Functor.curry.obj Z).obj (op ⦋0⦌)) σ)
    ((coend.ι ((realizationBifunctor (𝟭 SimplexCategory)).obj W) ⦋0⦌).hom.continuous.comp
      (continuous_id.prodMk continuous_const))

/-- `Sing(X_0)` for `X` the constant simplicial space at the topological `1`-simplex. -/
noncomputable abbrev singSimplex : SSet.{0} :=
  (levelwiseSingular.obj ((SimplicialObject.const TopCat.{0}).obj (toTop.{0}.obj ⦋1⦌))).obj (op ⦋0⦌)

/-- In `Sing ∘ X` for `X` constant at the topological `1`-simplex `Δ^1`, `Sing(X_0)` has a
`1`-simplex (the identity of `Δ^1`) whose two faces differ: the faces of `Sing` are not identities.
Catalogue: ht-con-levelwise-singular-complex-and-realization-of-a-simplicial-t. -/
theorem levelwiseSingular_exists_faces_ne :
    ∃ σ : singSimplex _⦋1⦌,
      SimplicialObject.δ singSimplex 0 σ ≠ SimplicialObject.δ singSimplex 1 σ := by
  refine ⟨⟨𝟙 _⟩, fun h ↦ ?_⟩
  have h' := congrArg (fun τ : ULift.{0} (toTop.{0}.obj ⦋0⦌ ⟶ toTop.{0}.obj ⦋1⦌) ↦
    ((show toTop.{0}.obj ⦋0⦌ ⟶ toTop.{0}.obj ⦋1⦌ from τ.down) pt).down) h
  have hv : ∀ i : Fin 2, (toTop.{0}.map (SimplexCategory.δ i) pt).down =
      stdSimplex.vertex (S := ℝ) (SimplexCategory.δ i 0) := by
    intro i
    rw [show (pt : toTop.{0}.obj ⦋0⦌) = ⟨stdSimplex.vertex 0⟩ from Subsingleton.elim _ _]
    exact stdSimplex.map_vertex _ _
  change (toTop.{0}.map (SimplexCategory.δ 0) pt).down =
    (toTop.{0}.map (SimplexCategory.δ 1) pt).down at h'
  rw [hv 0, hv 1] at h'
  exact absurd (stdSimplex.vertex_injective h') (by decide)

/-- The point `[v] ∈ |S|` of a vertex `v` of a simplicial set. -/
noncomputable def ssetVertex {S : SSet.{u}} (v : S _⦋0⦌) : SSet.toTop.obj S :=
  (show toTop.{u}.obj ⦋0⦌ ⟶ SSet.toTop.obj S from
    ((sSetTopAdj.unit.app S).app (op ⦋0⦌) v).down) pt

/-- In `|S|` the two vertices of a `1`-simplex are joined by a path. -/
theorem joined_ssetVertex (S : SSet.{u}) (σ : S _⦋1⦌) :
    Joined (ssetVertex (SimplicialObject.δ S 1 σ)) (ssetVertex (SimplicialObject.δ S 0 σ)) := by
  have key : ∀ i : Fin 2, ssetVertex (SimplicialObject.δ S i σ) =
      (show toTop.{u}.obj ⦋1⦌ ⟶ SSet.toTop.obj S from
        ((sSetTopAdj.unit.app S).app (op ⦋1⦌) σ).down) (toTop.{u}.map (SimplexCategory.δ i) pt) :=
    fun i ↦ by
      have h := congrArg (fun τ : ULift.{0} (toTop.{u}.obj ⦋0⦌ ⟶ SSet.toTop.obj S) ↦
        (show toTop.{u}.obj ⦋0⦌ ⟶ SSet.toTop.obj S from τ.down) pt)
        (NatTrans.naturality_apply (sSetTopAdj.unit.app S) (SimplexCategory.δ i).op σ)
      exact h
  rw [key 1, key 0]
  exact Joined.map (PathConnectedSpace.joined _ _)
    (show toTop.{u}.obj ⦋1⦌ ⟶ SSet.toTop.obj S from
      ((sSetTopAdj.unit.app S).app (op ⦋1⦌) σ).down).hom.continuous

/-- In each level `|Sing(X_n)|` of `|-| ∘ Sing ∘ X` the two vertices of a singular `1`-simplex are
joined by a path (the realization is not the discrete vertex set).
Catalogue: ht-con-levelwise-singular-complex-and-realization-of-a-simplicial-t. -/
theorem joined_levelwiseSingularRealization (Y : SimplicialObject TopCat.{u})
    (n : SimplexCategoryᵒᵖ) (σ : ((levelwiseSingular.obj Y).obj n) _⦋1⦌) :
    Joined (ssetVertex (SimplicialObject.δ ((levelwiseSingular.obj Y).obj n) 1 σ) :
        (levelwiseSingularRealization.obj Y).obj n)
      (ssetVertex (SimplicialObject.δ ((levelwiseSingular.obj Y).obj n) 0 σ)) :=
  joined_ssetVertex _ σ

/-- For `X` constant at the empty space, `Sing(X_n)` has no `k`-simplices (`Δ^k` is nonempty):
`Sing(∅) = ∅`.
Catalogue: ht-con-levelwise-singular-complex-and-realization-of-a-simplicial-t. -/
theorem isEmpty_levelwiseSingular_empty (n k : SimplexCategoryᵒᵖ) :
    IsEmpty (((levelwiseSingular.obj ((SimplicialObject.const TopCat.{u}).obj
      (TopCat.of PEmpty))).obj n).obj k) :=
  ⟨fun σ ↦ PEmpty.elim ((TopCat.toSSetObjEquiv _ k σ) (stdSimplex.vertex 0))⟩

/-- The counit evaluates singular simplices: `ε_X [f, t] = f(t)` for `f : Δ^k → X_n`, `t ∈ Δ^k`.
Catalogue: ht-con-counit-of-the-geometric-realization-singular-complex-adjunct. -/
theorem singularRealizationCounit_apply (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (k : ℕ) (f : (TopCat.toSSet.obj (X.obj n)) _⦋k⦌) (t : toTop.{u}.obj ⦋k⦌) :
    (singularRealizationCounit X).app n
      ((show toTop.{u}.obj ⦋k⦌ ⟶ SSet.toTop.obj (TopCat.toSSet.obj (X.obj n)) from
        ((sSetTopAdj.unit.app (TopCat.toSSet.obj (X.obj n))).app (op ⦋k⦌) f).down) t) =
        (show toTop.{u}.obj ⦋k⦌ ⟶ X.obj n from f.down) t :=
  congrArg (fun φ : TopCat.toSSet.obj (X.obj n) ⟶ TopCat.toSSet.obj (X.obj n) ↦
    (show toTop.{u}.obj ⦋k⦌ ⟶ X.obj n from (φ.app (op ⦋k⦌) f).down) t)
    (sSetTopAdj.right_triangle_components (X.obj n))

/-- The counit `ε_X` is surjective in every degree (`x = ε [const_x, ∗]`).
Catalogue: ht-con-counit-of-the-geometric-realization-singular-complex-adjunct. -/
theorem singularRealizationCounit_surjective (X : SimplicialObject TopCat.{u})
    (n : SimplexCategoryᵒᵖ) : Function.Surjective ((singularRealizationCounit X).app n) :=
  fun x ↦ ⟨_, singularRealizationCounit_apply X n 0
    ⟨TopCat.ofHom (ContinuousMap.const _ x)⟩ pt⟩

/-- The cone on the fixed-point diagram `BG ⥤ Top` of a `G`-space `Y` whose point is the
subspace `{y | ∀ g, g y = y}`, with the inclusion as projection. -/
def fixedPointsCone {G : Type w} [Group G] (Y : Action TopCat.{u} G) :
    Cone ((Action.fixedPointDiagram TopCat ⊤).obj Y) where
  pt := TopCat.of {x : Y.V // ∀ g : G, TopCat.Hom.hom (Y.ρ g) x = x}
  π :=
    { app _ := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality _ _ g := by ext x; exact (x.2 g.1).symm }

/-- The subspace of fixed points is a limit of the fixed-point diagram. -/
def fixedPointsConeIsLimit {G : Type w} [Group G] (Y : Action TopCat.{u} G) :
    IsLimit (fixedPointsCone Y) where
  lift s := TopCat.ofHom ⟨fun x ↦ ⟨s.π.app (SingleObj.star _) x, fun g ↦
      ConcreteCategory.congr_hom
        (s.w (show SingleObj.star (⊤ : Subgroup G) ⟶ SingleObj.star _ from ⟨g, trivial⟩)) x⟩,
    (s.π.app _).hom.continuous.subtype_mk _⟩
  fac _ _ := rfl
  uniq _ m hm := by
    ext x; exact Subtype.ext (ConcreteCategory.congr_hom (hm (SingleObj.star _)) x)

/-- `Y^G = Action.fixedPointsFunctor TopCat ⊤` is homeomorphic to the subspace
`{y | ∀ g, g y = y}`. -/
noncomputable def fixedPointsIso {G : Type w} [Group G] (Y : Action TopCat.{u} G) :
    (Action.fixedPointsFunctor TopCat.{u} ⊤).obj Y ≅ (fixedPointsCone Y).pt :=
  limit.isoLimitCone ⟨_, fixedPointsConeIsLimit Y⟩

/-- Under `fixedPointsIso` the inclusion `X^G ⟶ X` is the subspace inclusion. -/
theorem fixedPointsι_app_fixedPointsIso_inv {G : Type w} [Group G]
    (X : SimplicialObject (Action TopCat.{u} G)) (n : SimplexCategoryᵒᵖ)
    (x : (fixedPointsCone (X.obj n)).pt) :
    (fixedPointsι X).app n ((fixedPointsIso (X.obj n)).inv x) = x.1 :=
  ConcreteCategory.congr_hom
    (limit.isoLimitCone_inv_π ⟨_, fixedPointsConeIsLimit (X.obj n)⟩ (SingleObj.star _)) x

/-- Agreement with `HomotopyColimit.Borel`: in each degree `X^G` is homeomorphic to Borel's
fixed-point space `Action.fixedPoints X_n = {x | ∀ g, g x = x}`, compatibly with the inclusions
into `X_n`.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem exists_iso_borel_fixedPoints {G : Type u} [Group G]
    (X : SimplicialObject (Action TopCat.{u} G)) (n : SimplexCategoryᵒᵖ) :
    ∃ e : (fixedPoints X).obj n ≅ _root_.Action.fixedPoints (X.obj n),
      ∀ x, (fixedPointsι X).app n (e.inv x) = x.1 :=
  ⟨fixedPointsIso (X.obj n), fixedPointsι_app_fixedPointsIso_inv X n⟩

/-- `Σ_2` acting on the discrete two-point space by permutations. -/
def swapAction : Action TopCat.{0} (Equiv.Perm (Fin 2)) where
  V := TopCat.of (Fin 2)
  ρ :=
    { toFun := fun g ↦ TopCat.ofHom ⟨g, continuous_of_discreteTopology⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- The swap action of `Σ_2` on two points has no fixed points: `X^G` of the constant simplicial
G-space at it is empty in every degree.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem isEmpty_fixedPoints_swap (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((fixedPoints ((SimplicialObject.const _).obj swapAction)).obj n) :=
  ⟨fun x ↦ by
    let y := (fixedPointsIso swapAction).hom x
    have h : (Equiv.swap (0 : Fin 2) 1) y.1 = y.1 := y.2 (Equiv.swap 0 1)
    have key : ∀ y : Fin 2, Equiv.swap (0 : Fin 2) 1 y ≠ y := by decide
    exact key _ h⟩

/-- For the trivial action on a space `A`, every point is fixed: `X^G ⟶ X` is surjective.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem fixedPointsι_surjective_trivial {G : Type w} [Group G] (A : TopCat.{u})
    (n : SimplexCategoryᵒᵖ) :
    Function.Surjective
      ((fixedPointsι ((SimplicialObject.const _).obj (Action.trivial G A))).app n) :=
  fun a ↦ ⟨(fixedPointsIso _).inv ⟨a, fun _ ↦ rfl⟩, fixedPointsι_app_fixedPointsIso_inv _ n _⟩

/-- For the trivial group every point of every simplicial G-space is fixed: `X^G ⟶ X` is
surjective.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem fixedPointsι_surjective_punit (X : SimplicialObject (Action TopCat.{u} PUnit.{w + 1}))
    (n : SimplexCategoryᵒᵖ) : Function.Surjective ((fixedPointsι X).app n) :=
  fun a ↦ ⟨(fixedPointsIso (X.obj n)).inv ⟨a, fun g ↦ by
    obtain rfl : g = 1 := Subsingleton.elim _ _
    rw [Action.ρ_one]
    rfl⟩, fixedPointsι_app_fixedPointsIso_inv X n _⟩

/-- Every level of a bisimplicial k-space (with carrier in `Type`) is compactly coherent: a set
meeting every compact set in a relatively open set is open, the classical k-space condition. It
fails for a bisimplicial object in all spaces (the cocountable line is not compactly coherent).
Catalogue: ht-def-bisimplicial-space. -/
theorem bisimplicialKSpace_obj_compactlyCoherentSpace :
    ∀ (Z : BisimplicialKSpace) (m n : SimplexCategoryᵒᵖ),
      CompactlyCoherentSpace.{0} (Z.obj (m, n)) := fun _ _ _ ↦
  CompactlyCoherentSpace.of_isOpen fun _ hA ↦ UCompactlyGeneratedSpace.isOpen fun _ f ↦
    (f.continuous.subtype_mk Set.mem_range_self).isOpen_preimage _
      (hA _ (isCompact_range f.continuous))

/-- The diagonal of the projection `(m, n) ↦ [n]` takes the value `[1]` at `[1]`; a diagonal
built from one row `[n] ↦ Z_{n,0}` gives `[0]`.
Catalogue: ht-def-diagonal-of-a-bisimplicial-space. -/
theorem diagonal_prodSnd_obj_one :
    ((diagonal SimplexCategoryᵒᵖ).obj (Prod.snd _ _)).obj (op ⦋1⦌) = op ⦋1⦌ :=
  rfl

/-- For `Z_{m,n} = Δ[1]_m` (the discrete `Δ[1]` in the horizontal direction), the images of a
point of `|Z'|^it` (`Z'_{m,n} = Δ[0]_m`) under the two vertex inclusions `δ^1, δ^0 : Δ[0] → Δ[1]`
are joined by a path: the horizontal direction is realized.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem exists_joined_iteratedRealization_fst_stdSimplex :
    ∃ p : iteratedRealization.obj
        (Prod.fst _ _ ⋙ SSet.stdSimplex.{0}.obj ⦋0⦌ ⋙ TopCat.discrete),
      Joined (iteratedRealization.map (Functor.whiskerLeft (Prod.fst _ _)
          (Functor.whiskerRight (SSet.stdSimplex.map (SimplexCategory.δ 1)) TopCat.discrete)) p)
        (iteratedRealization.map (Functor.whiskerLeft (Prod.fst _ _)
          (Functor.whiskerRight (SSet.stdSimplex.map (SimplexCategory.δ 0))
            TopCat.discrete)) p) := by
  have hv : ∀ (W W' : SimplicialObject TopCat.{0}) (g : W ⟶ W') (x : W _⦋0⦌),
      geometricRealization.map g (vertex W x) = vertex W' (g.app _ x) := fun _ _ g x ↦
    ConcreteCategory.congr_hom (coend.ι_map ((realizationBifunctor (𝟭 _)).map g) ⦋0⦌) (x, pt)
  have key : ∀ i : Fin 2, iteratedRealization.map (Functor.whiskerLeft (Prod.fst _ _)
      (Functor.whiskerRight (SSet.stdSimplex.map (SimplexCategory.δ i)) TopCat.discrete))
        (itVertex _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
      itVertex (Prod.fst _ _ ⋙ SSet.stdSimplex.{0}.obj ⦋1⦌ ⋙ TopCat.discrete)
        (SimplicialObject.δ (SSet.stdSimplex.{0}.obj ⦋1⦌ ⋙ TopCat.discrete) i
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := fun i ↦
    (hv _ _ _ _).trans (congrArg (vertex _) (hv _ _ _ _))
  refine ⟨itVertex _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)), ?_⟩
  rw [key 1, key 0]
  exact joined_iteratedRealization_fst _ _

/-- For `Z_{m,n} = Δ[1]_n` (the discrete `Δ[1]` in the vertical direction), the images of a
point of `|Z'|^it` (`Z'_{m,n} = Δ[0]_n`) under the two vertex inclusions are joined by a path:
the vertical direction is realized.
Catalogue: ht-con-iterated-geometric-realization-of-a-bisimplicial-space. -/
theorem exists_joined_iteratedRealization_snd_stdSimplex :
    ∃ p : iteratedRealization.obj
        (Prod.snd _ _ ⋙ SSet.stdSimplex.{0}.obj ⦋0⦌ ⋙ TopCat.discrete),
      Joined (iteratedRealization.map (Functor.whiskerLeft (Prod.snd _ _)
          (Functor.whiskerRight (SSet.stdSimplex.map (SimplexCategory.δ 1)) TopCat.discrete)) p)
        (iteratedRealization.map (Functor.whiskerLeft (Prod.snd _ _)
          (Functor.whiskerRight (SSet.stdSimplex.map (SimplexCategory.δ 0))
            TopCat.discrete)) p) := by
  have hv : ∀ (W W' : SimplicialObject TopCat.{0}) (g : W ⟶ W') (x : W _⦋0⦌),
      geometricRealization.map g (vertex W x) = vertex W' (g.app _ x) := fun _ _ g x ↦
    ConcreteCategory.congr_hom (coend.ι_map ((realizationBifunctor (𝟭 _)).map g) ⦋0⦌) (x, pt)
  have key : ∀ i : Fin 2, iteratedRealization.map (Functor.whiskerLeft (Prod.snd _ _)
      (Functor.whiskerRight (SSet.stdSimplex.map (SimplexCategory.δ i)) TopCat.discrete))
        (itVertex _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) =
      itVertex (Prod.snd _ _ ⋙ SSet.stdSimplex.{0}.obj ⦋1⦌ ⋙ TopCat.discrete)
        (SimplicialObject.δ (SSet.stdSimplex.{0}.obj ⦋1⦌ ⋙ TopCat.discrete) i
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := fun i ↦
    (hv _ _ _ _).trans (congrArg (vertex _) (hv _ _ _ _))
  refine ⟨itVertex _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)), ?_⟩
  rw [key 1, key 0]
  exact joined_iteratedRealization_snd _ _

/-- `levelwiseSingular_exists_faces_ne` with its test object written out: in `Sing(X_0)` for `X`
constant at `Δ^1`, the identity `1`-simplex has distinct faces.
Catalogue: ht-con-levelwise-singular-complex-and-realization-of-a-simplicial-t. -/
theorem levelwiseSingular_const_toTop_one_exists_faces_ne :
    ∃ σ : ((levelwiseSingular.obj ((SimplicialObject.const TopCat.{0}).obj
        (toTop.{0}.obj ⦋1⦌))).obj (op ⦋0⦌)) _⦋1⦌,
      SimplicialObject.δ ((levelwiseSingular.obj ((SimplicialObject.const TopCat.{0}).obj
          (toTop.{0}.obj ⦋1⦌))).obj (op ⦋0⦌)) 0 σ ≠
        SimplicialObject.δ ((levelwiseSingular.obj ((SimplicialObject.const TopCat.{0}).obj
          (toTop.{0}.obj ⦋1⦌))).obj (op ⦋0⦌)) 1 σ :=
  levelwiseSingular_exists_faces_ne

/-- For `X` constant at `Δ^1`, the level `|Sing(X_0)|` has two distinct points joined by a path
(the vertices of the identity simplex, told apart by the counit): it is not a discrete space.
Catalogue: ht-con-levelwise-singular-complex-and-realization-of-a-simplicial-t. -/
theorem exists_ne_joined_levelwiseSingularRealization :
    ∃ a b : (levelwiseSingularRealization.obj ((SimplicialObject.const TopCat.{0}).obj
        (toTop.{0}.obj ⦋1⦌))).obj (op ⦋0⦌), a ≠ b ∧ Joined a b := by
  let X := (SimplicialObject.const TopCat.{0}).obj (toTop.{0}.obj ⦋1⦌)
  let σ : (TopCat.toSSet.obj (X.obj (op ⦋0⦌))) _⦋1⦌ := ⟨𝟙 _⟩
  let S := TopCat.toSSet.obj (X.obj (op ⦋0⦌))
  refine ⟨ssetVertex (SimplicialObject.δ S 1 σ), ssetVertex (SimplicialObject.δ S 0 σ),
    fun h ↦ ?_, joined_ssetVertex S σ⟩
  have e : ∀ i : Fin 2, (singularRealizationCounit X).app (op ⦋0⦌)
      (ssetVertex (SimplicialObject.δ S i σ)) =
        (show toTop.{0}.obj ⦋0⦌ ⟶ X.obj (op ⦋0⦌) from (SimplicialObject.δ S i σ).down) pt :=
    fun i ↦ singularRealizationCounit_apply X (op ⦋0⦌) 0 _ pt
  have h' := congrArg (fun y ↦ ((singularRealizationCounit X).app (op ⦋0⦌) y).down) h
  simp only [e] at h'
  have hv : ∀ i : Fin 2, (toTop.{0}.map (SimplexCategory.δ i) pt).down =
      stdSimplex.vertex (S := ℝ) (SimplexCategory.δ i 0) := by
    intro i
    rw [show (pt : toTop.{0}.obj ⦋0⦌) = ⟨stdSimplex.vertex 0⟩ from Subsingleton.elim _ _]
    exact stdSimplex.map_vertex _ _
  change (toTop.{0}.map (SimplexCategory.δ 1) pt).down =
    (toTop.{0}.map (SimplexCategory.δ 0) pt).down at h'
  rw [hv 0, hv 1] at h'
  exact absurd (stdSimplex.vertex_injective h') (by decide)

/-- `isEmpty_fixedPoints_swap` with its test object written out: `Σ_2` permuting the discrete
two-point space has no fixed points in any degree.
Catalogue: ht-not-fixed-points-of-a-simplicial-g-space. -/
theorem isEmpty_fixedPoints_ofMulAction_perm (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((fixedPoints ((SimplicialObject.const _).obj
      ((TopCat.discrete.mapAction (Equiv.Perm (Fin 2))).obj
        (Action.ofMulAction (Equiv.Perm (Fin 2)) (Fin 2))))).obj n) :=
  ⟨fun x ↦ by
    let y := (fixedPointsIso _).hom x
    have h : (Equiv.swap (0 : Fin 2) 1) y.1 = y.1 := y.2 (Equiv.swap 0 1)
    have key : ∀ y : Fin 2, Equiv.swap (0 : Fin 2) 1 y ≠ y := by decide
    exact key _ h⟩

end CategoryTheory.BisimplicialObject.Sanity

end
