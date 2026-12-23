import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization

universe u

namespace SSet

namespace StabilizationFurtherChecks

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Limits Simplicial SimplicialCategory

variable {S T : SSet.{u}}

/-- The `j`-th vertex of a simplex of dimension `m`. -/
def vtx {m : ℕ} (x : S _⦋m⦌) (j : Fin (m + 1)) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x

/-- Simplicial maps commute with taking vertices. -/
theorem vtx_app (h : S ⟶ T) {m : ℕ} (x : S _⦋m⦌) (j : Fin (m + 1)) :
    h.app _ (vtx x j) = vtx (h.app _ x) j := by
  unfold vtx
  exact NatTrans.naturality_apply h _ x

/-- Vertices of the simplex obtained by applying a simplicial operator. -/
theorem vtx_map {l m : ℕ} (r : ⦋l⦌ ⟶ ⦋m⦌) (x : S _⦋m⦌) (j : Fin (l + 1)) :
    vtx (S.map r.op x) j = vtx x (r.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

/-- A `0`-simplex is its own unique vertex. -/
theorem vtx_zero (x : S _⦋0⦌) (j : Fin 1) : vtx x j = x := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The constant edge at a given vertex. -/
def degEdge (x : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x

/-- The constant edge at `x` starts and ends at `x`. -/
theorem vtx_degEdge (x : S _⦋0⦌) (j : Fin 2) :
    vtx (degEdge x) j = x := by
  rw [degEdge, vtx_map]
  exact vtx_zero x _

/-- The map `Δ[m] ⟶ S` classifying a simplex takes the `j`-th vertex to the `j`-th vertex. -/
theorem yonedaEquiv_symm_app_vtx {m : ℕ} (x : S _⦋m⦌) (j : Fin (m + 1)) :
    (yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm j) = vtx x j := rfl

/-- The simplex classified by a map out of `Δ[m]` has as vertices the images of the vertices of
`Δ[m]`. -/
theorem vtx_yonedaEquiv {m : ℕ} (h : Δ[m] ⟶ S) (j : Fin (m + 1)) :
    vtx (yonedaEquiv h) j = h.app _ (stdSimplex.obj₀Equiv.symm j) := by
  refine (yonedaEquiv_symm_app_vtx (yonedaEquiv h) j).symm.trans ?_
  rw [Equiv.symm_apply_apply]

/-- The unique vertex of the point `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

/-- Every vertex of `Δ[0]` is `pt`. -/
theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    v = pt :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

/-- A composite of simplicial maps is computed simplex by simplex. -/
theorem comp_app_apply {W : SSet.{u}} (h : S ⟶ T) (l : T ⟶ W)
    {m : SimplexCategoryᵒᵖ} (x : S.obj m) :
    (h ≫ l).app _ x = l.app _ (h.app _ x) := rfl

/-- The constant map at `y` takes each vertex to `y`. -/
theorem const_app_zero (y : T _⦋0⦌) (x : S _⦋0⦌) :
    (const y : S ⟶ T).app _ x = y :=
  vtx_zero y 0

/-- The map `Δ[0] ⟶ S` classifying a vertex takes that vertex as its only value. -/
theorem yonedaEquiv_symm_app_zero (x : S _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (yonedaEquiv.symm x).app _ v = x := by
  obtain rfl := eq_pt v
  exact (yonedaEquiv_symm_app_vtx x 0).trans (vtx_zero x 0)

/-- Postcomposing the classifying map of a simplex classifies the image simplex. -/
theorem yonedaEquiv_symm_comp' {m : ℕ} (x : S _⦋m⦌) (h : S ⟶ T) :
    yonedaEquiv.symm x ≫ h = yonedaEquiv.symm (h.app _ x) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Commutativity of a pullback square, evaluated at a simplex. -/
theorem pullback_cond_app {W : SSet.{u}} (h : S ⟶ W) (l : T ⟶ W)
    {m : SimplexCategoryᵒᵖ} (z : (pullback h l).obj m) :
    h.app _ ((pullback.fst h l).app _ z) = l.app _ ((pullback.snd h l).app _ z) := by
  have square := NatTrans.congr_app (pullback.condition (f := h) (g := l)) m
  exact ConcreteCategory.congr_hom square z

/-- The simplex of `L ⊗ A` with the two given components. -/
abbrev pair {L A : SSet.{u}} {m : ℕ} (x : L _⦋m⦌) (v : A _⦋m⦌) :
    (L ⊗ A) _⦋m⦌ :=
  (x, v)

/-- Vertices in a product are taken componentwise. -/
theorem vtx_pair {L V : SSet.{u}} {m : ℕ} (x : L _⦋m⦌) (v : V _⦋m⦌)
    (j : Fin (m + 1)) :
    vtx (pair x v) j = pair (vtx x j) (vtx v j) :=
  rfl

/-- `L ◁ h` fixes the first component and applies `h` to the second. -/
theorem whiskerLeft_app_pair {L V W : SSet.{u}} (h : V ⟶ W) {m : ℕ}
    (x : L _⦋m⦌) (v : V _⦋m⦌) :
    (L ◁ h).app _ (pair x v) = pair x (h.app _ v) :=
  rfl

/-- The data exhibiting `M` as an exponential `R^L`: maps into `M` correspond to maps
`L ⊗ - ⟶ R`. -/
structure ExpData (M L R : SSet.{u}) where
  /-- The bijection between maps into `M` and their transposes. -/
  Φ {V : SSet.{u}} : (V ⟶ M) ≃ (L ⊗ V ⟶ R)
  /-- Transposing is compatible with precomposition. -/
  nat {V W : SSet.{u}} (h : V ⟶ W) (l : W ⟶ M) :
    Φ (h ≫ l) = L ◁ h ≫ Φ l

namespace ExpData

variable {M L R : SSet.{u}} (D : ExpData M L R)

/-- The value at a vertex of `L` of a vertex of the exponential `R^L`. -/
def ev (x : L _⦋0⦌) (y : M _⦋0⦌) : R _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm y)).app _ (pair x pt)

/-- On vertices, the transpose of `h` is given by evaluating the values of `h`. -/
theorem Φ_app {V : SSet.{u}} (h : V ⟶ M) (x : L _⦋0⦌) (v : V _⦋0⦌) :
    (D.Φ h).app _ (pair x v) = D.ev x (h.app _ v) := by
  symm
  rw [ev, ← yonedaEquiv_symm_comp', D.nat]
  rw [comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

/-- Evaluating the map `V ⟶ R^L` that corresponds to `h : L ⊗ V ⟶ R` recovers `h` on vertices. -/
theorem ev_symm_app {V : SSet.{u}} (h : L ⊗ V ⟶ R) (x : L _⦋0⦌) (v : V _⦋0⦌) :
    D.ev x ((D.Φ.symm h).app _ v) = h.app _ (pair x v) := by
  refine (D.Φ_app (D.Φ.symm h) x v).symm.trans ?_
  rw [Equiv.apply_symm_apply]

/-- A map `L ⟶ R`, regarded as a vertex of `R^L`. -/
def vert (h : L ⟶ R) : M _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst L Δ[0] ≫ h))

/-- Evaluating the vertex that comes from `h` at `x` gives `h x`. -/
theorem ev_vert (h : L ⟶ R) (x : L _⦋0⦌) :
    D.ev x (D.vert h) = h.app _ x := by
  unfold ev vert
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

/-- If `R` is the nerve of a preorder, the values of a vertex of `R^L` increase along each edge
`b` of `L`. -/
theorem le_ev_nerve {J : Type u} [Preorder J] (D' : ExpData M L (nerve J))
    (y : M _⦋0⦌) (b : L _⦋1⦌) :
    nerveEquiv (D'.ev (vtx b 0) y) ≤ nerveEquiv (D'.ev (vtx b 1) y) := by
  have increasing : ∀ t : L ⊗ Δ[0] ⟶ nerve J,
      nerveEquiv (vtx (t.app _ (pair b (degEdge pt))) 0) ≤
        nerveEquiv (vtx (t.app _ (pair b (degEdge pt))) 1) := fun t =>
    leOfHom ((t.app _ (pair b (degEdge pt))).map (homOfLE (Fin.zero_le 1)))
  have key := increasing (D'.Φ (yonedaEquiv.symm y))
  rw [← vtx_app, ← vtx_app] at key
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at key
  exact key

end ExpData

/-- The internal hom `ihom L R` is an exponential `R^L`, by currying. -/
def expIhom (L R : SSet.{u}) : ExpData ((ihom L).obj R) L R where
  Φ :=
    ⟨uncurry, curry,
      curry_uncurry, uncurry_curry⟩
  nat h l := uncurry_natural_left h l

/-- The simplicial hom `sHom L R` is an exponential `R^L`. -/
def expSHom (L R : SSet.{u}) : ExpData (sHom L R) L R where
  Φ {V} :=
    (Functor.functorHomEquiv L R V).trans (Functor.homObjEquiv L R V)
  nat _ _ := rfl

/-- For `ihom L R`, evaluation agrees with the counit of the tensor-hom adjunction. -/
theorem expIhom_ev {L R : SSet.{u}} (x : L _⦋0⦌)
    (y : ((ihom L).obj R) _⦋0⦌) :
    (expIhom L R).ev x y = ((ihom.ev L).app R).app _ (pair x y) := by
  unfold ExpData.ev
  change (uncurry (yonedaEquiv.symm y)).app _ (pair x pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

/-- For `ihom L R`, evaluation commutes with maps out of `R`. -/
theorem expIhom_ev_map {L R R' : SSet.{u}} (t : R ⟶ R') (x : L _⦋0⦌)
    (y : ((ihom L).obj R) _⦋0⦌) :
    (expIhom L R').ev x (((ihom L).map t).app _ y) =
      t.app _ ((expIhom L R).ev x y) := by
  rw [expIhom_ev, expIhom_ev]
  have square := NatTrans.congr_app (ihom.ev_naturality L t) (Opposite.op ⦋0⦌)
  exact ConcreteCategory.congr_hom square (pair (A := (ihom L).obj R) x y)

/-- Restricting to a vertex of `Δ[1]` and then evaluating in `W^{Δ⁰}` is evaluation at that
vertex. -/
theorem evS_evVertex (W : SSet.{u}) (j : Fin 2)
    (b : (sHom Δ[1] W) _⦋0⦌) :
    (expSHom Δ[0] W).ev pt ((W.evVertex j).app _ b) =
      (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm j) b := by
  have restrict : (expSHom Δ[0] W).ev pt ((W.evVertex j).app _ b) = (expSHom Δ[1] W).ev
      ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) b := rfl
  rw [restrict, const_app_zero]

/-- Sending a vertex of `W` into `W^{Δ⁰}` and evaluating there gives the vertex back. -/
theorem evS_toE (W : SSet.{u}) (w : W _⦋0⦌) :
    (expSHom Δ[0] W).ev pt (W.toEHomStdSimplexZero.app _ w) = w := by
  have operator : ∃ r : Opposite.op ⦋0⦌ ⟶ Opposite.op ⦋0⦌,
      (expSHom Δ[0] W).ev pt (W.toEHomStdSimplexZero.app _ w) = W.map r w := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := operator
  have trivial_r : r = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hr, trivial_r, Functor.map_id_apply]

/-- At a vertex `x` of `L`, the leg of a cocone under `d` has source `d x` and target the apex. -/
theorem cocone_leg {L W : SSet.{u}} (d : L ⟶ W)
    (c : (coconeSpace d) _⦋0⦌) (x : L _⦋0⦌) :
    (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm 0) ((expIhom L _).ev x (coconeLegs c)) =
        d.app _ x ∧
      (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm 1) ((expIhom L _).ev x (coconeLegs c)) =
        coconeApex c := by
  have square := pullback_cond_app _ _ c
  constructor
  · -- the source, read off from the first component of the square
    have first : ((ihom L).map (W.evVertex 0)).app _ (coconeLegs c) =
        (const (diagramVertex (d ≫ W.toEHomStdSimplexZero))).app _ (coconeApex c) :=
      congrArg Prod.fst square
    have source := congrArg (fun t => (expSHom Δ[0] W).ev pt ((expIhom L _).ev x t)) first
    dsimp only at source
    have diagram : diagramVertex (d ≫ W.toEHomStdSimplexZero) =
        (expIhom L (sHom Δ[0] W)).vert (d ≫ W.toEHomStdSimplexZero) := rfl
    rw [expIhom_ev_map, evS_evVertex] at source
    rw [const_app_zero, diagram, ExpData.ev_vert, comp_app_apply, evS_toE] at source
    exact source
  · -- the target, read off from the second component
    have second : ((ihom L).map (W.evVertex 1)).app _ (coconeLegs c) =
        ((expIhom L (sHom Δ[0] W)).Φ.symm (snd L W ≫ W.toEHomStdSimplexZero)).app _
          (coconeApex c) :=
      congrArg Prod.snd square
    have target := congrArg (fun t => (expSHom Δ[0] W).ev pt ((expIhom L _).ev x t)) second
    dsimp only at target
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at target
    exact target.trans (evS_toE W _)

/-- The apex of a cocone in the nerve of a preorder is an upper bound for the diagram. -/
theorem le_coconeApex {L : SSet.{u}} {J : Type u} [Preorder J]
    {d : L ⟶ nerve J} (b : (coconeSpace d) _⦋0⦌) (x : L _⦋0⦌) :
    nerveEquiv (d.app _ x) ≤ nerveEquiv (coconeApex b) := by
  obtain ⟨source, target⟩ := cocone_leg d b x
  have key := ExpData.le_ev_nerve (expSHom Δ[1] (nerve J)) ((expIhom L _).ev x (coconeLegs b))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at key
  erw [source, target] at key
  exact key

/-- Sequential colimits do not all exist in `N(ℤ≥0)`: the identity diagram on `N(ℤ≥0)` admits no
cocone, because an apex `n` would require a leg `n + 1 ⟶ n`. The statement thereby pins down the
direction of the cocones, as the same diagram does have cones, for instance with apex `0`.
See more: Lurie, Higher Algebra, Definition 1.2.2.12.
Catalogue: qt-def-sequential-colimit. -/
theorem not_hasSequentialColimits_seqIndex :
    ¬ HasSequentialColimits seqIndex.{u} := by
  intro all
  obtain ⟨b, -⟩ := all (𝟙 _)
  have absurdity := le_coconeApex b
    (nerveEquiv.symm (⟨(nerveEquiv (coconeApex b)).down + 1⟩ : ULift.{u} ℕ))
  change
    (nerveEquiv (nerveEquiv.symm (⟨(nerveEquiv (coconeApex b)).down + 1⟩ : ULift.{u} ℕ))).down ≤
      (nerveEquiv (coconeApex b)).down at absurdity
  rw [Equiv.apply_symm_apply] at absurdity
  exact Nat.not_succ_le_self _ absurdity

end StabilizationFurtherChecks

end SSet
