import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareCoCartesian
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.InfinityCat.CoCartesianTransfer

/-!
# `π₀` of the animated algebra of a dg algebra is `H₀`, naturally

The map of semifree algebras to the nerve of commutative algebras given by `H₀` is naturally
isomorphic to the one through animated algebras and `π₀`.

* `DerivedGeometry.toAnimatedPiZeroIso`: the isomorphism at an algebra.
* `DerivedGeometry.naturalOnEdges_toAnimatedPiZeroIso`: it is natural.
* `DerivedGeometry.isCoCartesianEdge_toAnimated_app`: so, when passing to animated algebras is an
  equivalence, it takes edges coCartesian for `H₀` to edges coCartesian for `π₀`.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet CommDGAlgCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

theorem constants_comp_pointValue (S : CommDGAlgCat.{u} k) :
    constants S (op ⦋0⦌) ≫ pointValue S = 𝟙 _ :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
    (AlgEquiv.ofBijective _ (bijective_constants_zero S)).symm_apply_apply x))

/-- `H₀` of `S ⊗ Ω(Δ⁰)` is `H₀(S)`. -/
def zeroHomologyPointEquiv (S : CommDGAlgCat.{u} k) :
    ((tensorForms S).obj (op ⦋0⦌)).zeroHomology ≃ₐ[k] S.zeroHomology :=
  AlgEquiv.ofAlgHom (zeroHomologyMap (pointValue S)) (zeroHomologyMap (constants S (op ⦋0⦌)))
    (by rw [← zeroHomologyMap_comp, constants_comp_pointValue, zeroHomologyMap_id])
    (by rw [← zeroHomologyMap_comp, pointValue_comp_constants, zeroHomologyMap_id])

theorem hom_heq {A A' B B' : CommAlgCat.{u} k} (hA : A = A') (hB : B' = B) (f : A ⟶ B)
    (g : A' ⟶ B') (h : ∀ (a : A) (a' : A'), a ≍ a' → f.hom a ≍ g.hom a') : f ≍ g := by
  subst hA hB
  exact heq_of_eq (CommAlgCat.hom_ext (AlgHom.ext fun a => eq_of_heq (h a a HEq.rfl)))

/-- The component of the constant at a cycle of degree zero. -/
def constantComponent (R : CommDGAlgCat.{u} k) (b : zeroCycles R) : π₀ (pointsSpace R ⟨1⟩) :=
  π₀.mk (componentPoint (a := ⟨1⟩)
    (MvPolynomial.aeval fun _ => b : MvPolynomial (Fin 1) k →ₐ[k] _))

theorem piZeroClass_heq_constantComponent {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    (i : Fin (m.unop.len + 1)) (b : zeroCycles (simplexAlgebra σ i).1) :
    (piZeroClass σ i b : π₀ (pointsSpace (simplexAlgebra σ i).1 ⟨1⟩)) ≍
      constantComponent (simplexAlgebra σ i).1 b :=
  heq_of_eq (piZeroClass_apply σ i b)

theorem constantComponent_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (σ : (DGAlgebra k).obj m)
    (i : Fin (m'.unop.len + 1)) (b : zeroCycles (simplexAlgebra σ (θ.unop.toOrderHom i)).1) :
    constantComponent (simplexAlgebra ((DGAlgebra k).map θ σ) i).1 b =
      constantComponent (simplexAlgebra σ (θ.unop.toOrderHom i)).1 b :=
  rfl

/-- The component of a cycle at a vertex of a face is that at the vertex. -/
theorem piZeroClass_map_heq {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (σ : (DGAlgebra k).obj m)
    (i : Fin (m'.unop.len + 1)) (b : zeroCycles (simplexAlgebra σ (θ.unop.toOrderHom i)).1) :
    piZeroClass ((DGAlgebra k).map θ σ) i b ≍ piZeroClass σ (θ.unop.toOrderHom i) b :=
  ((piZeroClass_heq_constantComponent ((DGAlgebra k).map θ σ) i b).trans
    (heq_of_eq (constantComponent_map θ σ i b))).trans
      (piZeroClass_heq_constantComponent σ (θ.unop.toOrderHom i) b).symm

variable [Algebra ℚ k]

/-- `H₀` of the algebra at a vertex of a simplex is `π₀` of its animated algebra there. -/
def simplexPiZeroIso {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m) (i : Fin (m.unop.len + 1)) :
    (semifreeZeroHomology k).obj (simplexAlgebra σ i) ≅
      (animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).obj i :=
  CommAlgCat.isoMk ((zeroHomologyPointEquiv (simplexAlgebra σ i).1).trans (zeroHomologyEquiv σ i))

theorem simplexPiZeroIso_hom_apply {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    (i : Fin (m.unop.len + 1))
    (a : zeroCycles ((tensorForms (simplexAlgebra σ i).1).obj (op ⦋0⦌))) :
    (simplexPiZeroIso σ i).hom.hom (toZeroHomology _ a) =
      piZeroClass σ i (zeroCyclesMap (pointValue _) a) :=
  rfl

/-- The identifications along a simplex are natural. -/
theorem simplexPiZeroIso_naturality {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    (semifreeZeroHomology k).map (simplexHom σ h) ≫ (simplexPiZeroIso σ j).hom =
      (simplexPiZeroIso σ i).hom ≫
        (animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h) := by
  refine CommAlgCat.hom_ext (zeroHomology_hom_ext
    (A := (tensorForms (simplexAlgebra σ i).1).obj (op ⦋0⦌)) fun a => ?_)
  refine Eq.trans ?_ (piZeroChain_map_piZeroClass σ h (zeroCyclesMap (pointValue _) a)).symm
  refine (simplexPiZeroIso_hom_apply σ j
    (zeroCyclesMap ((simplexHom σ h).1.app (op ⦋0⦌)) a)).trans ?_
  refine congrArg (piZeroClass σ j) ?_
  have e : (simplexHom σ h).1.app (op ⦋0⦌) ≫ pointValue (simplexAlgebra σ j).1 =
      pointValue (simplexAlgebra σ i).1 ≫ simplexMap σ h := by
    show _ = pointValue _ ≫ underlyingAlgMap (simplexHom σ h)
    rw [underlyingAlgMap, ← Category.assoc, pointValue_comp_constants, Category.id_comp]
    rfl
  exact congrArg (fun g => zeroCyclesMap g a) e

omit [Algebra ℚ k] in
theorem semifreeZeroHomology_obj_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    (σ : (DGAlgebra k).obj m) (i : Fin (m'.unop.len + 1)) :
    (semifreeZeroHomology k).obj (simplexAlgebra ((DGAlgebra k).map θ σ) i) =
      (semifreeZeroHomology k).obj (simplexAlgebra σ (θ.unop.toOrderHom i)) :=
  congrArg (semifreeZeroHomology k).obj rfl

omit [Algebra ℚ k] in
/-- The objects of the image of a face of a simplex in a nerve. -/
theorem obj_app_app_map {D : Type (u + 1)} [Category.{u} D] {X Y : SSet.{u + 1}} (T : X ⟶ Y)
    (q : Y ⟶ nerve D) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (σ : X.obj m)
    (i : Fin (m'.unop.len + 1)) :
    (q.app m (T.app m σ) : ComposableArrows D m.unop.len).obj (θ.unop.toOrderHom i) =
      (q.app m' (T.app m' (X.map θ σ)) : ComposableArrows D m'.unop.len).obj i := by
  rw [NatTrans.naturality_apply T θ σ, NatTrans.naturality_apply q θ]
  rfl

omit [Algebra ℚ k] in
theorem piZeroChain_obj_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    (σ : (DGAlgebra k).obj m) (i : Fin (m'.unop.len + 1)) :
    (animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).obj (θ.unop.toOrderHom i) =
      (animatedAlgebras.piZeroChain ((toAnimated k).app m' ((DGAlgebra k).map θ σ))).obj i :=
  obj_app_app_map (toAnimated k) (animatedAlgebras.piZero k) θ σ i

/-- The identification at a vertex of a face is that at the vertex. -/
theorem simplexPiZeroIso_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (σ : (DGAlgebra k).obj m)
    (i : Fin (m'.unop.len + 1)) :
    (simplexPiZeroIso ((DGAlgebra k).map θ σ) i).hom ≍
      (simplexPiZeroIso σ (θ.unop.toOrderHom i)).hom := by
  refine hom_heq (semifreeZeroHomology_obj_map θ σ i) (piZeroChain_obj_map θ σ i) _ _
    fun a a' h => ?_
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a'
  rw [eq_of_heq h]
  exact ((heq_of_eq (simplexPiZeroIso_hom_apply ((DGAlgebra k).map θ σ) i c)).trans
    (piZeroClass_map_heq θ σ i (zeroCyclesMap (pointValue _) c))).trans
      (heq_of_eq (simplexPiZeroIso_hom_apply σ (θ.unop.toOrderHom i) c)).symm

/-- `H₀` of a semifree algebra is `π₀` of its animated algebra. -/
def toAnimatedPiZeroIso (x : (DGAlgebra k) _⦋0⦌) :
    nerveEquiv ((dgAlgebraPiZero k).app _ x) ≅
      nerveEquiv ((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ x)) :=
  simplexPiZeroIso x 0

/-- Isomorphisms at the vertices between a map to a nerve and a composite map to it are natural
along the edges. -/
def NaturalOnEdges {D : Type (u + 1)} [Category.{u} D] {X Y : SSet.{u + 1}} {p : X ⟶ nerve D}
    {T : X ⟶ Y} {q : Y ⟶ nerve D}
    (θ : ∀ x : X _⦋0⦌, nerveEquiv (p.app _ x) ≅ nerveEquiv (q.app _ (T.app _ x))) : Prop :=
  ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y),
    nerve.homEquiv (e.map p) ≫ (θ y).hom = (θ x).hom ≫ nerve.homEquiv (e.map (T ≫ q))

omit [Algebra ℚ k] in
/-- A family of isomorphisms between two maps to a nerve is natural when along each simplex of
dimension one it restricts from a natural family. -/
theorem naturalOnEdges_of_chains {D : Type (u + 1)} [Category.{u} D] {X Y : SSet.{u + 1}}
    {p : X ⟶ nerve D} {T : X ⟶ Y} {q : Y ⟶ nerve D}
    (θ : ∀ x : X _⦋0⦌, nerveEquiv (p.app _ x) ≅ nerveEquiv (q.app _ (T.app _ x)))
    (s : ∀ (σ : X _⦋1⦌) (i : Fin 2),
      (p.app _ σ : ComposableArrows D 1).obj i ⟶ (q.app _ (T.app _ σ) : ComposableArrows D 1).obj i)
    (hs : ∀ (t : op ⦋1⦌ ⟶ op ⦋0⦌) (σ : X _⦋1⦌),
      (θ (X.map t σ)).hom ≍ s σ (t.unop.toOrderHom (0 : Fin 1)))
    (sq : ∀ (σ : X _⦋1⦌) {i j : Fin 2} (h : i ≤ j),
      (p.app _ σ : ComposableArrows D 1).map (homOfLE h) ≫ s σ j =
        s σ i ≫ (q.app _ (T.app _ σ) : ComposableArrows D 1).map (homOfLE h)) :
    NaturalOnEdges θ := by
  have key : ∀ {A A' B B₁ C C' E E₁ : D} (f : A ⟶ B) (g : B ⟶ C) (r : A ⟶ E)
      (g' : E ⟶ C) (a a' : A' = A) (b : B = B₁) (b' : B₁ = B) (c c' : C = C') (d : E = E₁)
      (d' : E₁ = E), f ≫ g = r ≫ g' →
      (eqToHom a ≫ f ≫ eqToHom b) ≫ eqToHom b' ≫ g ≫ eqToHom c =
        (eqToHom a' ≫ r ≫ eqToHom d) ≫ eqToHom d' ≫ g' ≫ eqToHom c' := by
    intro A A' B B₁ C C' E E₁ f g r g' a a' b b' c c' d d' H
    subst a b c d
    simpa using H
  rintro _ _ ⟨σ, rfl, rfl⟩
  have conj : ∀ {A A' B B' : D} (f : A ⟶ B) (g : A' ⟶ B') (hA : A = A') (hB : B' = B), f ≍ g →
      f = eqToHom hA ≫ g ≫ eqToHom hB := by
    intro A A' B B' f g hA hB h
    subst hA hB
    rw [eq_of_heq h, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hp : ∀ (i : Fin 2), nerveEquiv (p.app _ (X.map (SimplexCategory.δ i).op σ)) =
      (p.app _ σ : ComposableArrows D 1).obj
        ((SimplexCategory.δ i).op.unop.toOrderHom (0 : Fin 1)) := fun i =>
    (congrArg nerveEquiv (NatTrans.naturality_apply p (SimplexCategory.δ i).op σ)).trans rfl
  have hq : ∀ (i : Fin 2), (q.app _ (T.app _ σ) : ComposableArrows D 1).obj
        ((SimplexCategory.δ i).op.unop.toOrderHom (0 : Fin 1)) =
      nerveEquiv (q.app _ (T.app _ (X.map (SimplexCategory.δ i).op σ))) := fun i =>
    ((congrArg (fun v => nerveEquiv (q.app (op ⦋0⦌) v))
      (NatTrans.naturality_apply T (SimplexCategory.δ i).op σ)).trans
        ((congrArg nerveEquiv
          (NatTrans.naturality_apply q (SimplexCategory.δ i).op (T.app _ σ))).trans rfl)).symm
  have h₀ := conj _ _ (hp 0) (hq 0) (hs (SimplexCategory.δ 0).op σ)
  have h₁ := conj _ _ (hp 1) (hq 1) (hs (SimplexCategory.δ 1).op σ)
  show nerve.homEquiv ((Edge.mk (x₀ := X.δ 1 σ) (x₁ := X.δ 0 σ) σ rfl rfl).map p) ≫
      (θ (X.map (SimplexCategory.δ 0).op σ)).hom =
    (θ (X.map (SimplexCategory.δ 1).op σ)).hom ≫
      nerve.homEquiv ((Edge.mk (x₀ := X.δ 1 σ) (x₁ := X.δ 0 σ) σ rfl rfl).map (T ≫ q))
  rw [h₀, h₁]
  exact key _ _ _ _ _ _ _ _ _ _ _ _ (sq σ (Fin.zero_le (1 : Fin 2)))

/-- The identifications along a simplex of dimension one, between the two chains. -/
abbrev chainPiZeroHom (σ : (DGAlgebra k) _⦋1⦌) (i : Fin 2) :
    ((dgAlgebraPiZero k).app _ σ : ComposableArrows (CommAlgCat.{u} k) 1).obj i ⟶
      ((animatedAlgebras.piZero k).app _ ((toAnimated k).app _ σ) :
        ComposableArrows (CommAlgCat.{u} k) 1).obj i :=
  (simplexPiZeroIso σ i).hom

/-- The identification at a vertex of a face of dimension zero. -/
theorem toAnimatedPiZeroIso_map (θ : op ⦋1⦌ ⟶ op ⦋0⦌) (σ : (DGAlgebra k) _⦋1⦌) :
    (toAnimatedPiZeroIso ((DGAlgebra k).map θ σ)).hom ≍
      chainPiZeroHom σ (θ.unop.toOrderHom (0 : Fin 1)) :=
  simplexPiZeroIso_map θ σ (0 : Fin 1)

/-- The identification of `H₀` with `π₀` of the animated algebra is natural along the edges. -/
theorem naturalOnEdges_toAnimatedPiZeroIso :
    NaturalOnEdges (T := toAnimated k) (q := animatedAlgebras.piZero k) toAnimatedPiZeroIso :=
  naturalOnEdges_of_chains _ chainPiZeroHom toAnimatedPiZeroIso_map fun σ _ _ h =>
    simplexPiZeroIso_naturality σ h

/-- An equivalence from dg algebras to animated algebras takes the edges coCartesian for `H₀` to
edges coCartesian for `π₀`. -/
theorem isCoCartesianEdge_toAnimated_app (hT : InfinityCat.IsEquivalence (toAnimated k))
    {e : (DGAlgebra k) _⦋1⦌} (he : InfinityCat.IsCoCartesianEdge (dgAlgebraPiZero k) e) :
    InfinityCat.IsCoCartesianEdge (animatedAlgebras.piZero k) ((toAnimated k).app _ e) :=
  InfinityCat.IsEquivalence.isCoCartesianEdge_app.{u + 1, u} hT toAnimatedPiZeroIso
    (fun e => naturalOnEdges_toAnimatedPiZeroIso e) he

end DerivedGeometry

end
