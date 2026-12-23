import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Setting
import Canon.HigherCat.HomSpace
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.GammaSetMonoid
import Canon.Lemmas.HigherCat.CoherentEvalEdge
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.GammaMonoidFunctor

/-!
# Theories with values in a commutative monoid and the components of the classifying diagonal

A symmetric monoidal functor with values in a commutative monoid is constant on the components of
the classifying diagonal of its source and additive. Conversely, when the components of the
diagonals form a special `Γ`-set, taking components is such a functor.

## Main definitions

* `CobordismGeneral.toComponents X`: the map that takes the component in the classifying diagonal.
* `CobordismGeneral.componentTheory`: taking components, as a map to the `Γ`-object of a monoid.
* `CobordismGeneral.objectValue Z x`: the value of a functor into a monoid at an object.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace CobordismGeneral

open HigherCat NUpleSimplicialSpace

variable {n : ℕ}

/-- The multi-index `(0, …, 0)` mapped to a multi-index by a choice of one vertex in each
direction. -/
def vertexIndex (K : Fin n → SimplexCategory) (v : ∀ i, Fin ((K i).len + 1)) : zeroIndex n ⟶ K :=
  fun i => SimplexCategory.const ⦋0⦌ (K i) (v i)

section Components

variable (X : NUpleSimplicialSpace.{u} n)

/-- The component of an object in the classifying diagonal. -/
def objectClass (x : X.Obj) : SSet.π₀ (classifyingDiagonal X) :=
  SSet.π₀.mk (X := classifyingDiagonal X) x

/-- The object of `X` at a choice of vertices of a vertex of a level. -/
def objectAt (K : (Fin n → SimplexCategory)ᵒᵖ) (v : ∀ i, Fin ((K.unop i).len + 1))
    (x : (X.obj K) _⦋0⦌) : X.Obj :=
  (X.map (vertexIndex K.unop v).op).app _ x

/-- Objects at comparable choices of vertices of the two ends of an edge of a level are joined by
an edge of the classifying diagonal. -/
theorem π₀_mk_objectAt_eq_of_le (K : (Fin n → SimplexCategory)ᵒᵖ)
    (v w : ∀ i, Fin ((K.unop i).len + 1)) (hvw : ∀ i, v i ≤ w i) {x y : (X.obj K) _⦋0⦌}
    (e : SSet.Edge x y) :
    objectClass X (objectAt X K v x) = objectClass X (objectAt X K w y) := by
  let θ : (Functor.pi' fun _ : Fin n => 𝟭 SimplexCategory).obj ⦋1⦌ ⟶ K.unop := fun i =>
    SimplexCategory.mkHom ⟨![v i, w i], Fin.monotone_iff_le_succ.2 fun j => by
      fin_cases j; exact hvw i⟩
  refine SSet.π₀.sound (SSet.Edge.mk ((X.map θ.op).app _ e.edge) ?_ ?_)
  · refine ((NatTrans.naturality_apply (X.map θ.op ≫
        X.map ((Functor.pi' fun _ : Fin n => 𝟭 SimplexCategory).map
          (SimplexCategory.δ (1 : Fin 2))).op) (SimplexCategory.δ (1 : Fin 2)).op e.edge).symm.trans
      ?_)
    have h : (X.obj K).map (SimplexCategory.δ (1 : Fin 2)).op e.edge = x := e.src_eq
    rw [h, ← Functor.map_comp]
    refine congrArg (fun g => (X.map g).app _ x) (Quiver.Hom.unop_inj (funext fun i => ?_))
    exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  · refine ((NatTrans.naturality_apply (X.map θ.op ≫
        X.map ((Functor.pi' fun _ : Fin n => 𝟭 SimplexCategory).map
          (SimplexCategory.δ (0 : Fin 2))).op) (SimplexCategory.δ (0 : Fin 2)).op e.edge).symm.trans
      ?_)
    have h : (X.obj K).map (SimplexCategory.δ (0 : Fin 2)).op e.edge = y := e.tgt_eq
    rw [h, ← Functor.map_comp]
    refine congrArg (fun g => (X.map g).app _ y) (Quiver.Hom.unop_inj (funext fun i => ?_))
    exact SimplexCategory.Hom.ext_zero_left _ _ rfl

/-- All objects at choices of vertices of one vertex of a level lie in one component of the
classifying diagonal. -/
theorem π₀_mk_objectAt_eq (K : (Fin n → SimplexCategory)ᵒᵖ)
    (v w : ∀ i, Fin ((K.unop i).len + 1)) (x : (X.obj K) _⦋0⦌) :
    objectClass X (objectAt X K v x) = objectClass X (objectAt X K w x) :=
  (π₀_mk_objectAt_eq_of_le X K 0 v (fun _ => Fin.zero_le _) (SSet.Edge.id x)).symm.trans
    (π₀_mk_objectAt_eq_of_le X K 0 w (fun _ => Fin.zero_le _) (SSet.Edge.id x))

/-- The component in the classifying diagonal of a component of a level. -/
def levelClass (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.π₀ (X.obj K) → SSet.π₀ (classifyingDiagonal X) :=
  SSet.π₀.lift (fun x => objectClass X (objectAt X K 0 x))
    fun _ _ e => π₀_mk_objectAt_eq_of_le X K 0 0 (fun _ => le_rfl) e

/-- An object of a level reindexed along a map is an object at the images of the vertices. -/
theorem objectAt_map {K L : (Fin n → SimplexCategory)ᵒᵖ} (g : K ⟶ L)
    (v : ∀ i, Fin ((L.unop i).len + 1)) (x : (X.obj K) _⦋0⦌) :
    objectAt X L v ((X.map g).app _ x) =
      objectAt X K (fun i => (g.unop i).toOrderHom (v i)) x := by
  rw [objectAt, ← NatTrans.comp_app_apply, ← Functor.map_comp]
  refine congrArg (fun h => (X.map h).app _ x) (Quiver.Hom.unop_inj (funext fun i => ?_))
  exact SimplexCategory.Hom.ext_zero_left _ _ rfl

/-- Taking components in the classifying diagonal, a map to a constant discrete space. -/
def toComponents : X ⟶ NUpleSimplicialSpace.const n
    (discrete.obj (SSet.π₀ (classifyingDiagonal X))) where
  app K := discreteHomEquiv.symm (levelClass X K)
  naturality K L g := discreteHomEquiv.injective (funext fun c => by
    induction c using SSet.π₀.rec with | _ x
    change levelClass X L (SSet.π₀.mk (vertex (n := ⦋0⦌) ((X.map g).app _ x) 0)) =
      levelClass X K (SSet.π₀.mk (vertex (n := ⦋0⦌) x 0))
    simp only [vertex, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
    show objectClass X (objectAt X L 0 _) = objectClass X (objectAt X K 0 x)
    rw [objectAt_map]
    exact π₀_mk_objectAt_eq X K _ _ x)

end Components

/-- The component at an object of `toComponents` is its component in the diagonal. -/
theorem toComponents_obj (X : NUpleSimplicialSpace.{u} n) (x : X.Obj) :
    ((toComponents X).app (op (zeroIndex n))).app (op ⦋0⦌) x = objectClass X x := by
  change levelClass X _ (SSet.π₀.mk (vertex (n := ⦋0⦌) x 0)) = _
  simp only [vertex, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  refine congrArg (objectClass X) ?_
  have h : vertexIndex (zeroIndex n) 0 = 𝟙 _ :=
    funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
  show (X.map (vertexIndex (zeroIndex n) 0).op).app _ x = x
  rw [h, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Taking components is natural. -/
theorem toComponents_naturality {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (x : (X.obj K) _⦋0⦌) :
    ((toComponents Y).app K).app (op ⦋0⦌) ((f.app K).app _ x) =
      SSet.mapπ₀ ((classifyingDiagonalFunctor n).map f)
        (((toComponents X).app K).app (op ⦋0⦌) x) := by
  change levelClass Y K (SSet.π₀.mk (vertex (n := ⦋0⦌) _ 0)) =
    SSet.mapπ₀ _ (levelClass X K (SSet.π₀.mk (vertex (n := ⦋0⦌) x 0)))
  simp only [vertex, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  show objectClass Y (objectAt Y K 0 _) = SSet.mapπ₀ _ (objectClass X (objectAt X K 0 x))
  refine congrArg SSet.π₀.mk ?_
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (f.naturality (vertexIndex K.unop 0).op) (op ⦋0⦌)) x).symm

section GammaComponents

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The `Γ`-set of components of the classifying diagonals. -/
def componentSet : SegalGamma ⥤ Type u :=
  A ⋙ classifyingDiagonalFunctor n ⋙ SSet.π₀Functor

variable (h : ∀ m, Function.Bijective (GammaSetMonoid.components (componentSet A) m))

/-- Taking components, as a map to the `Γ`-object of the monoid of components. -/
noncomputable def componentTheory :
    letI := GammaSetMonoid.addCommMonoid h
    A ⟶ (gammaConst n).obj (AddCommMonCat.of ((componentSet A).obj (1 : ℕ))) :=
  letI := GammaSetMonoid.addCommMonoid h
  { app := fun m => toComponents (A.obj m) ≫ (Functor.const _).map
      (discrete.map ((GammaSetMonoid.toGammaSet h).app m))
    naturality := fun m k f => by
      refine NatTrans.ext (funext fun K => discrete_hom_ext fun x => ?_)
      change GammaSetMonoid.components (componentSet A) k
          (((toComponents (A.obj k)).app K).app (op ⦋0⦌) (((A.map f).app K).app _ x)) =
        gammaPush f.hom.toFun (GammaSetMonoid.components (componentSet A) m
          (((toComponents (A.obj m)).app K).app (op ⦋0⦌) x))
      rw [toComponents_naturality]
      exact GammaSetMonoid.components_map h f (((toComponents (A.obj m)).app K).app (op ⦋0⦌) x) }

end GammaComponents

section Values

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {M : Type u} [AddCommMonoid M]

/-- The value at an object of a symmetric monoidal functor into a commutative monoid. -/
def objectValue (Z : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).Obj)
    (x : (A.obj (1 : ℕ)).Obj) : M :=
  gammaConst.toElement
    ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of M)) x).app (op ⦋0⦌) Z)

/-- Functors in one component take the same values. -/
theorem objectValue_eq_of_π₀_mk_eq
    {Z Z' : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).Obj}
    (e : (SSet.π₀.mk Z : SSet.π₀ (symmMonoidalFun A _).core) = SSet.π₀.mk Z')
    (x : (A.obj (1 : ℕ)).Obj) : objectValue Z x = objectValue Z' x :=
  congrArg (fun c => gammaConst.toElement (n := n) (k := op (zeroIndex n))
      (discreteHomEquiv (S := Fin 1 → M)
        (symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of M)) x) c)) e

/-- The value of the functor of a map is its component. -/
theorem objectValue_ofNatTrans (F : A ⟶ (gammaConst n).obj (AddCommMonCat.of M))
    (x : (A.obj (1 : ℕ)).Obj) :
    objectValue (symmMonoidalFun.ofNatTrans F) x = gammaConst.toElement
      (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x) := by
  rw [objectValue, symmMonoidalFun.evalObj_eq]
  refine congrArg gammaConst.toElement ?_
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- The value at a vertex of a level, read at the object at any choice of vertices. -/
theorem objectValue_objectAt
    (Z : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (v : ∀ i, Fin ((K.unop i).len + 1))
    (x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌) :
    objectValue Z (objectAt (A.obj (1 : ℕ)) K v x) = gammaConst.toElement
      ((symmMonoidalFun.evalAt ((gammaConst n).obj (AddCommMonCat.of M)) K x).app (op ⦋0⦌) Z) := by
  rw [objectValue, symmMonoidalFun.evalObj_eq]
  let d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), K)
  let d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (zeroIndex n))
  let g : d ⟶ d' := (𝟙 _, (vertexIndex K.unop v).op)
  let F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
    (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))
  have h := congrArg (fun t => t.app (op ⦋0⦌) Z) (coherentNat.evalAt_map (F := F)
    (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M))) g
    (hasConstantPaths_discrete _) (x, ULift.up (Quot.mk _ (toZero K.unop))))
  have e₁ : (F.map g).app (op ⦋0⦌) (x, ULift.up (Quot.mk _ (toZero K.unop))) =
      (objectAt (A.obj (1 : ℕ)) K v x, ULift.up (Quot.mk _ (toZero (zeroIndex n)))) := by
    refine Prod.ext ?_ ?_
    · show (((Functor.uncurry.obj A).map g).app (op ⦋0⦌) x) = _
      simp only [g, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app,
        Category.id_comp]
      rfl
    · exact ULift.ext _ _
        ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n (op (zeroIndex n))).elim _ _)
  have e₂ : ∀ w : Fin 1 → M,
      ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M))).map g).app (op ⦋0⦌) w =
        w := by
    intro w
    simp only [g, Functor.uncurry_obj_map]
    erw [CategoryTheory.Functor.map_id]
    rfl
  rw [e₁] at h
  exact congrArg gammaConst.toElement (h.trans (e₂ _))

/-- Objects in one component of the classifying diagonal have the same value. -/
theorem objectValue_eq_of_objectClass_eq
    (Z : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).Obj)
    {x y : (A.obj (1 : ℕ)).Obj}
    (e : objectClass (A.obj (1 : ℕ)) x = objectClass (A.obj (1 : ℕ)) y) :
    objectValue Z x = objectValue Z y := by
  refine congrArg (SSet.π₀.lift (X := classifyingDiagonal (A.obj (1 : ℕ))) (objectValue Z) ?_) e
  intro x₀ x₁ a
  let K : (Fin n → SimplexCategory)ᵒᵖ :=
    op ((Functor.pi' fun _ : Fin n => 𝟭 SimplexCategory).obj ⦋1⦌)
  let X := A.obj (1 : ℕ)
  have key : ∀ b : Fin 2, (classifyingDiagonal X).map (SimplexCategory.δ b).op a.edge =
      objectAt X K (fun _ => (SimplexCategory.δ b).toOrderHom 0)
        ((X.obj K).map (SimplexCategory.δ b).op a.edge) := by
    intro b
    refine (NatTrans.naturality_apply (X.map ((Functor.pi' fun _ : Fin n => 𝟭 SimplexCategory).map
      (SimplexCategory.δ b)).op) (SimplexCategory.δ b).op a.edge).symm.trans ?_
    refine congrArg
      (fun g => (X.map g).app (op ⦋0⦌) ((X.obj K).map (SimplexCategory.δ b).op a.edge))
      (Quiver.Hom.unop_inj (funext fun i => ?_))
    exact SimplexCategory.Hom.ext_zero_left _ _ rfl
  have e₀ := (key 1).symm.trans a.src_eq
  have e₁ := (key 0).symm.trans a.tgt_eq
  refine (congrArg (objectValue Z) e₀).symm.trans (Eq.trans ?_ (congrArg (objectValue Z) e₁))
  refine (objectValue_objectAt Z K _ _).trans (Eq.trans ?_ (objectValue_objectAt Z K _ _).symm)
  refine congrArg gammaConst.toElement (congrArg
    (fun t : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).core ⟶
      discrete.obj (Fin 1 → M) => t.app (op ⦋0⦌) Z) ?_)
  let z : (X.obj K) _⦋1⦌ := a.edge
  exact eq_of_homotopy_discrete (coherentNat.evalAtHomotopy
    (F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
      (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)))
    (Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)))
    (((1 : ℕ), K) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (z, ULift.up (Quot.mk _ (toZero K.unop))))

/-- The value at a monoidal product is the sum of the values. -/
theorem objectValue_fold
    (Z : (symmMonoidalFun A ((gammaConst n).obj (AddCommMonCat.of M))).Obj)
    (p : (A.obj (2 : ℕ)).Obj) :
    objectValue Z (objMap (A.map SegalGamma.fold) p) =
      objectValue Z (objMap (A.map (SegalGamma.segalMorphism 2 0)) p) +
        objectValue Z (objMap (A.map (SegalGamma.segalMorphism 2 1)) p) := by
  let c : ((NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)).obj (op (zeroIndex n)) _⦋0⦌ :=
    ULift.up (Quot.mk _ (toZero (zeroIndex n)))
  let F := Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma
    (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))
  let d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((2 : ℕ), op (zeroIndex n))
  let w : Fin 2 → M := (coherentNat.evalAt (F := F)
    (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M))) d (p, c)).app (op ⦋0⦌) Z
  have key : ∀ g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
      objectValue Z (objMap (A.map g) p) = gammaPush g.hom.toFun w 0 := by
    intro g
    let d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (zeroIndex n))
    have h := congrArg (fun t => t.app (op ⦋0⦌) Z) (coherentNat.evalAt_map (F := F)
      (G := Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M)))
      ((g, 𝟙 _) : d ⟶ d') (hasConstantPaths_discrete _) (p, c))
    have e₁ : (F.map ((g, 𝟙 _) : d ⟶ d')).app (op ⦋0⦌) (p, c) =
        (objMap (A.map g) p, c) := by
      refine Prod.ext ?_ ?_
      · show (((Functor.uncurry.obj A).map ((g, 𝟙 _) : d ⟶ d')).app (op ⦋0⦌) p) = _
        simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
        rfl
      · exact ULift.ext _ _
          ((NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex n (op (zeroIndex n))).elim _ _)
    have e₂ : ((Functor.uncurry.obj ((gammaConst n).obj (AddCommMonCat.of M))).map
        ((g, 𝟙 _) : d ⟶ d')).app (op ⦋0⦌) w = gammaPush g.hom.toFun w := by
      simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
      rfl
    rw [e₁] at h
    rw [objectValue, symmMonoidalFun.evalObj_eq]
    exact congrFun (h.trans e₂) 0
  rw [key, key, key]
  exact (congrFun (gammaConst_map_fold (n := n) w (op (zeroIndex n)) (op ⦋0⦌)) 0).trans
    (congrArg₂ (· + ·)
      (congrFun (gammaConst_map_segalMorphism (n := n) 2 0 w (op (zeroIndex n)) (op ⦋0⦌)) 0).symm
      (congrFun (gammaConst_map_segalMorphism (n := n) 2 1 w (op (zeroIndex n)) (op ⦋0⦌)) 0).symm)

end Values

end CobordismGeneral
