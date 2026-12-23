import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.Laft.CocycleHomotopy
import Canon.Lemmas.DerivedGeometry.Laft.DiscreteFamilies
import Canon.Lemmas.InfinityCat.ElementsOver

/-!
# A prestack that the truncations do not see

To an animated algebra attach the sequences of classes of maps from the spheres into its space of
elements, two sequences being identified when from some degree on they agree or both consist of
constant classes.  An algebra without homotopy above some degree has one such germ, while the
cocycle algebra without bound has at least two.

## Main definitions

* `DerivedGeometry.germs`: the invariant of spaces.
* `DerivedGeometry.germPrestack k`: the prestack of germs.

## Main results

* `DerivedGeometry.germPrestack.subsingleton_fibre`: one germ over algebras without high
  homotopy.
* `DerivedGeometry.germPrestack.exists_fibre_ne`: two germs over the cocycle algebra.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat Filter

noncomputable section

namespace DerivedGeometry

open animatedAlgebras

/-- The sequences of classes of maps from the spheres. -/
abbrev SphereSequence (X : InfinityCat.Kan.{u}) : Type u :=
  ∀ m, (homotopyClassesFunctor (sphere.{u} m)).obj X

/-- A class of a constant map. -/
def IsConstantClass {m : ℕ} {X : InfinityCat.Kan.{u}}
    (c : (homotopyClassesFunctor (sphere.{u} m)).obj X) : Prop :=
  c ∈ Set.range (constantClass (sphere.{u} m) (X := X.obj))

/-- Two sequences have one germ if from some degree on they agree or are both constant. -/
def germSetoid (X : InfinityCat.Kan.{u}) : Setoid (SphereSequence X) where
  r c c' := ∀ᶠ m in atTop, c m = c' m ∨ IsConstantClass (c m) ∧ IsConstantClass (c' m)
  iseqv :=
    { refl := fun _ => Eventually.of_forall fun _ => Or.inl rfl
      symm := fun h => h.mono fun _ hm => hm.imp Eq.symm And.symm
      trans := fun h h' => (h.and h').mono fun m hm => by
        rcases hm with ⟨h₁ | h₁, h₂ | h₂⟩
        · exact Or.inl (h₁.trans h₂)
        · exact Or.inr ⟨h₁ ▸ h₂.1, h₂.2⟩
        · exact Or.inr ⟨h₁.1, h₂ ▸ h₁.2⟩
        · exact Or.inr ⟨h₁.1, h₂.2⟩ }

/-- The image of a class of a constant map is one. -/
theorem IsConstantClass.map {m : ℕ} {X Y : InfinityCat.Kan.{u}} (f : X ⟶ Y)
    {c : (homotopyClassesFunctor (sphere.{u} m)).obj X} (h : IsConstantClass c) :
    IsConstantClass ((homotopyClassesFunctor (sphere.{u} m)).map f c) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨mapπ₀ f.hom a, constantClass_map _ f.hom a⟩

/-- The germs of sequences of classes of maps from spheres. -/
def germs : InfinityCat.Kan.{u} ⥤ Type u where
  obj X := Quotient (germSetoid X)
  map {X Y} f := ↾(Quotient.map
    (fun c m => (homotopyClassesFunctor (sphere.{u} m)).map f (c m) :
      SphereSequence X → SphereSequence Y)
    (fun c c' h => h.mono fun m hm =>
      hm.imp (congrArg ((homotopyClassesFunctor (sphere.{u} m)).map f))
        fun hc => ⟨hc.1.map f, hc.2.map f⟩))
  map_id X := by
    ext q
    induction q using Quotient.inductionOn with
    | h c => exact congrArg (Quotient.mk _) (funext fun m =>
        Functor.map_id_apply (homotopyClassesFunctor (sphere.{u} m)) _ (c m))
  map_comp f g := by
    ext q
    induction q using Quotient.inductionOn with
    | h c => exact congrArg (Quotient.mk _) (funext fun m =>
        Functor.map_comp_apply (homotopyClassesFunctor (sphere.{u} m)) f g (c m))

/-- Germs depend on maps only up to homotopy. -/
theorem isConstantOnEdges_germs : CoherentNerve.IsConstantOnEdges germs.{u} := by
  intro X Y e
  ext q
  induction q using Quotient.inductionOn with
  | h c => exact congrArg (Quotient.mk _) (funext fun m => congrArg (fun g => g (c m))
      (isConstantOnEdges_homotopyClassesFunctor (sphere.{u} m) e))

/-- Where evaluation of classes is injective from some degree on, all germs agree. -/
theorem subsingleton_germs {X : InfinityCat.Kan.{u}} {n : ℕ}
    (h : ∀ m, n < m → Function.Injective (evaluateClass (basePoint.{u} m) (X := X.obj))) :
    Subsingleton (germs.obj X) := by
  refine ⟨fun q q' => Quotient.inductionOn₂ q q' fun c c' => Quotient.sound ?_⟩
  have key : ∀ m, n < m → ∀ d : (homotopyClassesFunctor (sphere.{u} m)).obj X,
      IsConstantClass d := fun m hm d => by
    refine ⟨evaluateClass (basePoint.{u} m) (X := X.obj) d, h m hm ?_⟩
    obtain ⟨x, hx⟩ := π₀.mk_surjective (evaluateClass (basePoint.{u} m) (X := X.obj) d)
    rw [← hx]
    exact (evaluateClass_classOf _ (SSet.const x)).trans (congrArg π₀.mk (const_app_zero x _))
  filter_upwards [eventually_gt_atTop n] with m hm
  exact Or.inr ⟨key m hm _, key m hm _⟩

namespace CocycleAlgebra

/-- The class of the indicator of a face is not the class of a constant map. -/
theorem not_isConstantClass_sphereClass {b : ℕ∞} {m : ℕ} (hb : Allowed b (m + 1)) :
    ¬ IsConstantClass (X := space b) (classOf (sphere.{0} m) (sphereClass hb)) := by
  rintro ⟨a, ha⟩
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  have : SSet.KanComplex ((ObjectProperty.ι fun Y : SSet.{0} => Y.KanComplex).obj (space b)) :=
    (space b).property
  exact not_extendsToSimplex_sphereClass hb ((extendsToSimplex_iff_of_classOf_eq ha.symm).2
    ⟨SSet.const x, SSet.comp_const _ _⟩)

/-- The cocycle algebra without bound has two germs. -/
theorem nontrivial_germs : Nontrivial (germs.obj (space ⊤)) := by
  let z : (space ⊤).obj _⦋0⦌ := fun _ : Fin 1 => (0 : TrivSqZeroExt F₂ (cocycles ⊤ 0))
  let c₀ : SphereSequence (space ⊤) := fun m => classOf (sphere.{0} m) (SSet.const z)
  let c₁ : SphereSequence (space ⊤) := fun m =>
    if h : 1 ≤ m then classOf (sphere.{0} m) (sphereClass (b := ⊤) ⟨by omega, le_top⟩) else c₀ m
  refine ⟨⟨Quotient.mk _ c₀, Quotient.mk _ c₁, fun h => ?_⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Quotient.exact h)
  have hc₀ : ∀ m, IsConstantClass (c₀ m) := fun m => ⟨π₀.mk z, rfl⟩
  have h1 : c₁ (N + 1) = classOf (sphere.{0} (N + 1)) (sphereClass (b := ⊤) ⟨by omega, le_top⟩) :=
    dif_pos (Nat.succ_pos N)
  refine not_isConstantClass_sphereClass (b := ⊤) (m := N + 1) ⟨by omega, le_top⟩ ?_
  refine Eq.subst (motive := fun t => IsConstantClass t) h1 ?_
  rcases hN (N + 1) (Nat.le_succ N) with h' | h'
  · exact h' ▸ hc₀ _
  · exact h'.2

end CocycleAlgebra

variable {k : Type u} [CommRing k]

/-- The set of germs of the space at one variable, along a simplex of animated algebras. -/
def germChain {n : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj n) :
    ComposableArrows (Type u) n.unop.len :=
  CategoryTheory.Prod.sectL (Fin (n.unop.len + 1)) (op (⟨1⟩ : PolynomialAlgebraCat k)) ⋙
    valuesFunctor isConstantOnEdges_germs (simplexValues σ)

variable (k) in
/-- The germs, as a map to the nerve of the category of sets. -/
def germMap : animatedAlgebras k ⟶ nerve (Type u) where
  app _ := ↾fun σ => germChain σ
  naturality n m θ := by
    ext σ
    change germChain ((animatedAlgebras k).map θ σ) =
      (germChain σ).whiskerLeft (SimplexCategory.toCat.map θ.unop).toFunctor
    unfold germChain valuesFunctor
    rw [simplexValues_map]
    refine (congrArg (fun r => CategoryTheory.Prod.sectL _ _ ⋙ FunctorNerve.functorOfMap r)
      (Category.assoc _ _ _)).trans ?_
    exact (congrArg (CategoryTheory.Prod.sectL _ _ ⋙ ·) (FunctorNerve.functorOfMap_comp _ _)).trans
      rfl

variable (k) in
/-- The prestack whose points over an animated algebra are the germs of its homotopy. -/
def germPrestack : Prestack k :=
  ⟨nerveElements (germMap k) CategoryTheory.uliftFunctor.{u + 1}, leftFibrations_elementsOver _ _⟩

namespace germPrestack

variable (k) in
/-- The germs form a strictly discrete left fibration. -/
theorem isDiscrete : IsDiscreteLeftFibration (germPrestack k).obj.hom :=
  isDiscreteLeftFibration_nerveElements _ _

/-- Points with the same algebra and germ are equal. -/
theorem points_ext {y y' : (germPrestack k).points _⦋0⦌}
    (h₁ : (germPrestack k).proj.app _ y = (germPrestack k).proj.app _ y')
    (h₂ : (Limits.pullback.snd (germMap k) (nerveMap (CategoryOfElements.π
        CategoryTheory.uliftFunctor.{u + 1, u}))).app _ y =
      (Limits.pullback.snd (germMap k) (nerveMap (CategoryOfElements.π
        CategoryTheory.uliftFunctor.{u + 1, u}))).app _ y') : y = y' := by
  have key : ∀ {Z : SSet.{u + 1}} (g : (germPrestack k).points ⟶ Z)
      (z : (germPrestack k).points _⦋0⦌), SSet.yonedaEquiv (SSet.yonedaEquiv.symm z ≫ g) =
        g.app _ z := fun g z =>
    (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
  exact SSet.yonedaEquiv.symm.injective (Limits.pullback.hom_ext
    (SSet.yonedaEquiv.injective ((key _ y).trans (h₁.trans (key _ y').symm)))
    (SSet.yonedaEquiv.injective ((key _ y).trans (h₂.trans (key _ y').symm))))

/-- There is at most one point over an algebra without homotopy above some degree. -/
theorem subsingleton_fibre (A : (animatedAlgebras k) _⦋0⦌) {n : ℕ}
    (h : ∀ m, n < m → Subsingleton (homotopyGroup m A (0 : Fin 1)))
    {y y' : (germPrestack k).points _⦋0⦌} (hy : (germPrestack k).proj.app _ y = A)
    (hy' : (germPrestack k).proj.app _ y' = A) : y = y' := by
  refine points_ext (hy.trans hy'.symm) ?_
  have : Subsingleton ((CategoryTheory.uliftFunctor.{u + 1, u}).obj (((germMap k).app _ A :
      ComposableArrows (Type u) 0).obj 0)) :=
    have := subsingleton_germs (X := kanObj (simplexValues A)
        ((0 : Fin 1), op (⟨1⟩ : PolynomialAlgebraCat k))) fun m hm =>
      (subsingleton_homotopyGroup_iff_injective A (0 : Fin 1) m).1 (h m hm)
    ⟨fun a b => ULift.ext _ _ (Subsingleton.elim (α := germs.obj (kanObj (simplexValues A)
      ((0 : Fin 1), op (⟨1⟩ : PolynomialAlgebraCat k)))) a.down b.down)⟩
  have key : ∀ z : (germPrestack k).points _⦋0⦌, (germPrestack k).proj.app _ z = A →
      ∃ a, ((Limits.pullback.snd (germMap k) (nerveMap (CategoryOfElements.π
        CategoryTheory.uliftFunctor.{u + 1, u}))).app _ z : ComposableArrows _ 0).obj 0 =
          ⟨((germMap k).app _ A : ComposableArrows (Type u) 0).obj 0, a⟩ := fun z hz => by
    refine exists_eq_elements ?_
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.pullback.condition
      (f := germMap k) (g := nerveMap (CategoryOfElements.π CategoryTheory.uliftFunctor.{u + 1, u}))) _) z
    exact congrArg (fun c : ComposableArrows (Type u) 0 => c.obj 0)
      (e.symm.trans (congrArg ((germMap k).app _) hz))
  obtain ⟨a, ha⟩ := key y hy
  obtain ⟨a', ha'⟩ := key y' hy'
  exact ComposableArrows.ext₀ (ha.trans ((congrArg (Sigma.mk _) (@Subsingleton.elim _ this a a')).trans
    ha'.symm))

/-- The germs over an animated algebra. -/
abbrev Germ (A : (animatedAlgebras k) _⦋0⦌) : Type u :=
  germs.obj (kanObj (simplexValues A) ((0 : Fin 1), op (⟨1⟩ : PolynomialAlgebraCat k)))

/-- The element of a germ over an algebra. -/
abbrev element (A : (animatedAlgebras k) _⦋0⦌) (c : Germ A) :
    (CategoryTheory.uliftFunctor.{u + 1, u}).Elements :=
  ⟨((germMap k).app _ A : ComposableArrows (Type u) 0).obj 0, ULift.up c⟩

/-- Every germ over an algebra is a point over it, and different germs are different points. -/
theorem exists_point (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ y : Germ A → (germPrestack k).points _⦋0⦌,
      (∀ c, (germPrestack k).proj.app _ (y c) = A) ∧ Function.Injective y := by
  have w : ∀ c, SSet.yonedaEquiv.symm A ≫ germMap k =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (element A c) :
        (nerve (CategoryTheory.uliftFunctor.{u + 1, u}).Elements : SSet.{u + 1}) _⦋0⦌) ≫
        nerveMap (CategoryOfElements.π CategoryTheory.uliftFunctor.{u + 1, u}) := fun c => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (congrArg ((nerveMap (CategoryOfElements.π
      CategoryTheory.uliftFunctor.{u + 1, u})).app _) (Equiv.apply_symm_apply _ _)).symm
    exact ComposableArrows.ext₀ rfl
  let y : Germ A → (germPrestack k).points _⦋0⦌ := fun c =>
    SSet.yonedaEquiv (Limits.pullback.lift _ _ (w c))
  have hs : ∀ c, (Limits.pullback.snd (germMap k) (nerveMap (CategoryOfElements.π
      CategoryTheory.uliftFunctor.{u + 1, u}))).app _ (y c) =
        ComposableArrows.mk₀ (element A c) := fun c =>
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (Limits.pullback.lift_snd _ _ (w c)))).trans (Equiv.apply_symm_apply _ _)
  refine ⟨y, fun c => ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (Limits.pullback.lift_fst _ _ (w c)))).trans (Equiv.apply_symm_apply _ _), fun a a' e => ?_⟩
  have e' : element A a = element A a' := congrArg (fun c : ComposableArrows _ 0 => c.obj 0)
    ((hs a).symm.trans ((congrArg _ e).trans (hs a')))
  exact ULift.up.inj (eq_of_heq (Sigma.mk.inj_iff.1 e').2)

/-- Over an algebra without homotopy above some degree there is exactly one point. -/
theorem existsUnique_fibre (A : (animatedAlgebras k) _⦋0⦌) {n : ℕ}
    (h : ∀ m, n < m → Subsingleton (homotopyGroup m A (0 : Fin 1))) :
    ∃! y : (germPrestack k).points _⦋0⦌, (germPrestack k).proj.app _ y = A := by
  obtain ⟨y, hy, -⟩ := exists_point A
  let X := kanObj (simplexValues A) ((0 : Fin 1), op (⟨1⟩ : PolynomialAlgebraCat k))
  obtain ⟨x, -⟩ := π₀.mk_surjective (X := X.obj) (0 : (piZeroChain A).obj (0 : Fin 1))
  let c : Germ A := Quotient.mk _ (fun m => constantClass (sphere.{u} m) (π₀.mk x))
  exact ⟨y c, hy c, fun z hz => subsingleton_fibre A h hz (hy c)⟩

open CocycleAlgebra

/-- The cocycle algebra without bound, as an animated algebra. -/
abbrev total : (animatedAlgebras F₂) _⦋0⦌ :=
  simplicialSimplex (m := op ⦋0⦌) (ComposableArrows.mk₀ (algebra ⊤))

/-- There are two points over the cocycle algebra without bound. -/
theorem exists_fibre_ne : ∃ y y' : (germPrestack F₂).points _⦋0⦌,
    (germPrestack F₂).proj.app _ y = total ∧ (germPrestack F₂).proj.app _ y' = total ∧ y ≠ y' := by
  have hn : Nontrivial (Germ total) := by
    rw [Germ, show kanObj (simplexValues total) ((0 : Fin 1), op (⟨1⟩ : PolynomialAlgebraCat F₂)) =
      space ⊤ from kanObj_eq_space (b := ⊤) (n := op ⦋0⦌)
        (ComposableArrows.mk₀ (algebra ⊤)) (0 : Fin 1) rfl]
    exact nontrivial_germs
  obtain ⟨a, a', ha⟩ := hn.exists_pair_ne
  obtain ⟨y, hy, hinj⟩ := exists_point total
  exact ⟨y a, y a', hy a, hy a', fun e => ha (hinj e)⟩

/-- The inclusion of the stages in the tower. -/
abbrev stages : (nerve (AsSmall.{1} ℕᵒᵖ) : SSet.{1}) ⟶ nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) :=
  nerveMap (AsSmall.down ⋙ WithInitial.incl ⋙ AsSmall.up)

/-- The arrow from the cone point to a vertex of the tower. -/
def coneArrow (v : (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) _⦋0⦌) :
    (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) _⦋1⦌ :=
  ComposableArrows.mk₁ ((AsSmall.up (C := WithInitial ℕᵒᵖ)).map
    (WithInitial.starInitial.to ((AsSmall.down.obj ((v : ComposableArrows _ 0).obj 0)))))

/-- Maps in the shape of a tower are unique. -/
theorem subsingleton_hom (a b : AsSmall.{1} (WithInitial ℕᵒᵖ)) : Subsingleton (a ⟶ b) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have h : ∀ a b : WithInitial ℕᵒᵖ, Subsingleton (a ⟶ b) := fun a b =>
    match a, b with
    | .of x, .of y => inferInstanceAs (Subsingleton (x ⟶ y))
    | .of _, .star => ⟨fun f => f.elim⟩
    | .star, _ => ⟨fun f g => WithInitial.starInitial.hom_ext f g⟩
  exact ⟨fun f g => ULift.ext _ _ ((h a b).elim _ _)⟩

/-- Edges in the shape of a tower with the same ends are equal. -/
theorem edge_ext {a b : (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) _⦋1⦌}
    (h₀ : (a : ComposableArrows _ 1).obj 0 = (b : ComposableArrows _ 1).obj 0)
    (h₁ : (a : ComposableArrows _ 1).obj 1 = (b : ComposableArrows _ 1).obj 1) : a = b :=
  ComposableArrows.ext₁ h₀ h₁ (@Subsingleton.elim _ (subsingleton_hom _ _) _ _)

/-- The cone point of the tower. -/
abbrev conePoint : (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) _⦋0⦌ :=
  ComposableArrows.mk₀ ((AsSmall.up (C := WithInitial ℕᵒᵖ)).obj WithInitial.star)

/-- The cone point of the tower goes to the cocycle algebra without bound. -/
theorem tower_conePoint : CocycleAlgebra.tower.app _ conePoint = total :=
  congrArg (fun x : (nerve (SimplicialObject (CommAlgCat.{0} F₂)) : SSet.{1}) _⦋0⦌ =>
    simplicialSimplex x) (ComposableArrows.ext₀ rfl)

/-- A point over the cone point spreads to a family of points over the tower. -/
theorem exists_family (z : (germPrestack F₂).points _⦋0⦌)
    (hz : (germPrestack F₂).proj.app _ z = total) :
    ∃ σ : (overSHom (Over.mk CocycleAlgebra.tower) (germPrestack F₂).obj) _⦋0⦌,
      σ.1.app (op ⦋0⦌) (𝟙 _) conePoint = z := by
  let hd := isDiscrete F₂
  have hz' : ∀ v, (germPrestack F₂).obj.hom.app _ z =
      vertexOf (CocycleAlgebra.tower.app _ (coneArrow v)) 0 := fun v => by
    refine hz.trans (tower_conePoint.symm.trans ?_)
    rw [vertexOf_app]
    exact congrArg _ (ComposableArrows.ext₀ rfl)
  let L := fun v => (hd 1 (CocycleAlgebra.tower.app _ (coneArrow v)) z (hz' v)).choose
  have hL : ∀ v, (germPrestack F₂).obj.hom.app _ (L v) =
      CocycleAlgebra.tower.app _ (coneArrow v) ∧ vertexOf (L v) 0 = z := fun v =>
    (hd 1 (CocycleAlgebra.tower.app _ (coneArrow v)) z (hz' v)).choose_spec.1
  have he : ∀ v, (germPrestack F₂).obj.hom.app _ (vertexOf (L v) 1) =
      CocycleAlgebra.tower.app _ v := fun v => by
    rw [← vertexOf_app, (hL v).1, vertexOf_app]
    exact congrArg _ (ComposableArrows.ext₀ rfl)
  have hE : ∀ f, vertexOf (hd.liftSimplex CocycleAlgebra.tower (fun v => vertexOf (L v) 1) he
      (n := ⦋1⦌) f) 1 = vertexOf (L (vertexOf f 1)) 1 := fun f => by
    let τ : (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) _⦋2⦌ :=
      ComposableArrows.mk₂ ((coneArrow (vertexOf f 0) : ComposableArrows _ 1).hom)
        ((f : ComposableArrows _ 1).hom)
    obtain ⟨s, ⟨hs, hs₀⟩, -⟩ := hd 2 (CocycleAlgebra.tower.app _ τ) z (by
      refine hz.trans (tower_conePoint.symm.trans ?_)
      rw [vertexOf_app]
      exact congrArg _ (ComposableArrows.ext₀ rfl))
    have face : ∀ v (θ : ⦋1⦌ ⟶ ⦋2⦌), θ.toOrderHom 0 = 0 →
        (nerve _ : SSet.{1}).map θ.op τ = coneArrow v →
        (germPrestack F₂).points.map θ.op s = L v := fun v θ h0 hτ => by
      refine hd.simplex_ext ?_ ?_
      · rw [(hL v).1, ← hτ, NatTrans.naturality_apply, NatTrans.naturality_apply]
        exact congrArg _ hs
      · rw [(hL v).2, vertexOf_map]
        exact (congrArg (vertexOf s) h0).trans hs₀
    let θ₀ : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 2
    let θ₁ : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ 1
    have f₀ : (germPrestack F₂).points.map θ₀.op s = L (vertexOf f 0) :=
      face _ θ₀ rfl (edge_ext rfl rfl)
    have f₁ : (germPrestack F₂).points.map θ₁.op s = L (vertexOf f 1) :=
      face _ θ₁ rfl (edge_ext rfl rfl)
    have fl : (germPrestack F₂).points.map (SimplexCategory.δ (0 : Fin 3)).op s =
        hd.liftSimplex CocycleAlgebra.tower _ he f := by
      refine hd.simplex_ext ?_ ?_
      · rw [IsDiscreteLeftFibration.app_liftSimplex, NatTrans.naturality_apply, hs,
          ← NatTrans.naturality_apply]
        exact congrArg _ (edge_ext rfl rfl)
      · rw [IsDiscreteLeftFibration.start_liftSimplex, ← f₀, vertexOf_map, vertexOf_map]
        rfl
    rw [← fl, ← f₁, vertexOf_map, vertexOf_map]
    rfl
  let σ := hd.liftMap CocycleAlgebra.tower (fun v => vertexOf (L v) 1) he hE
  refine ⟨⟨{ app := fun m _ => σ.app m, naturality := fun _ _ => σ.naturality _ },
    fun m _ => congr_app (hd.liftMap_comp CocycleAlgebra.tower (fun v => vertexOf (L v) 1) he hE) m⟩, ?_⟩
  refine (hd.liftMap_app_vertex CocycleAlgebra.tower (fun v => vertexOf (L v) 1) he hE conePoint).trans ?_
  have hdeg : L conePoint = (germPrestack F₂).points.σ 0 z := by
    refine hd.simplex_ext ?_ ?_
    · rw [(hL conePoint).1, SSet.σ_naturality_apply]
      refine Eq.trans ?_ (congrArg _ (tower_conePoint.trans hz.symm))
      rw [← SSet.σ_naturality_apply]
      exact congrArg _ (edge_ext rfl rfl)
    · rw [(hL conePoint).2, vertexOf_zero_one]
      exact (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) z).symm
  rw [hdeg]
  refine Eq.trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (germPrestack F₂).points.map θ.op _)
    (SimplexCategory.Hom.ext_zero_left _ (SimplexCategory.δ 0) rfl)) ?_
  exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) z

/-- Over the cocycle tower the points over the stages do not determine the points over the
whole tower. -/
theorem not_isLocalAlong_tower :
    ¬ SSet.IsLocalAlong (Over.homMk stages rfl : Over.mk (stages ≫ CocycleAlgebra.tower) ⟶
      Over.mk CocycleAlgebra.tower) (germPrestack F₂).obj := by
  intro hloc
  obtain ⟨y, y', hy, hy', hne⟩ := exists_fibre_ne
  let hd := isDiscrete F₂
  obtain ⟨σ, hσ⟩ := exists_family y hy
  obtain ⟨σ', hσ'⟩ := exists_family y' hy'
  refine hne (hσ.symm.trans ((congrArg (fun t : (overSHom (Over.mk CocycleAlgebra.tower)
    (germPrestack F₂).obj) _⦋0⦌ => t.1.app (op ⦋0⦌) (𝟙 _) conePoint)
      (hd.eq_of_isLocalAlong hloc σ σ' (hd.overSHom_ext _ _ fun v => ?_))).trans hσ'))
  obtain ⟨⟨⟨w⟩⟩, rfl⟩ : ∃ c : AsSmall.{1} ℕᵒᵖ, v = ComposableArrows.mk₀ c :=
    ⟨_, ComposableArrows.ext₀ rfl⟩
  have hA : (stages ≫ CocycleAlgebra.tower).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (AsSmall.up.obj (op w))) =
      (animatedAlgebras F₂).δ 0 (CocycleAlgebra.tower.app _ (towerArrow w)) := by
    refine Eq.trans ?_ (SSet.δ_naturality_apply CocycleAlgebra.tower 0 (towerArrow w))
    exact congrArg (CocycleAlgebra.tower.app _) (ComposableArrows.ext₀ rfl)
  refine subsingleton_fibre ((animatedAlgebras F₂).δ 0 (CocycleAlgebra.tower.app _ (towerArrow w)))
    (n := w) (fun i hi => subsingleton_towerOf_target Nat.mono_cast w (Nat.cast_lt.2 hi)) ?_ ?_
  · exact (ConcreteCategory.congr_hom (((overSHomPrecomp (Over.homMk stages rfl :
      Over.mk (stages ≫ CocycleAlgebra.tower) ⟶ Over.mk CocycleAlgebra.tower) _).app _ σ).2
        (op ⦋0⦌) (𝟙 _)) _).trans hA
  · exact (ConcreteCategory.congr_hom (((overSHomPrecomp (Over.homMk stages rfl :
      Over.mk (stages ≫ CocycleAlgebra.tower) ⟶ Over.mk CocycleAlgebra.tower) _).app _ σ').2
        (op ⦋0⦌) (𝟙 _)) _).trans hA

end germPrestack

end DerivedGeometry

end
