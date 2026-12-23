import Canon.DerivedGeometry.Etale
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.Kaehler
import Canon.Lemmas.DerivedGeometry.EtaleLift.SquareZeroKernel
import Canon.Lemmas.DerivedGeometry.FreeModuleMaps
import Mathlib.RingTheory.RingHom.FiniteType

/-!
# Free modules onto cotangent complexes of maps of finite type on `π₀`

The components of the pair of a cotangent complex of `f : A ⟶ B` are the Kähler differentials of
`π₀ B` over `π₀ A`.  If `π₀` of `f` is of finite type, these are spanned by finitely many elements,
so a free module of finite rank over `B` maps onto the cotangent complex on components, and the
map of its square-zero extensions is surjective on `π₀` with a square-zero kernel.

## Main results

* `DerivedGeometry.Cotangent.exists_edge_free_surjective`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat

noncomputable section

namespace InfinityCat.FunctorNerve

variable {A : Type} [Category.{u} A] {D : Type (u + 1)} [Category.{u} D]

/-- Evaluating a simplex of maps at an object is evaluating its chain of functors. -/
theorem toFunctorNerve_evaluation (a : A) :
    toFunctorNerve A D ≫ nerveMap ((evaluation A D).obj a) =
      SSet.evalAt (nerve D) (ComposableArrows.mk₀ ((AsSmall.up (C := A)).obj a)) := by
  have h : ofFunctorNerve A D ≫
      SSet.evalAt (nerve D) (ComposableArrows.mk₀ ((AsSmall.up (C := A)).obj a)) =
        nerveMap ((evaluation A D).obj a) := by
    refine (InfinityCat.comp_evalAt (ofFunctorNerve A D) _).trans ?_
    unfold ofFunctorNerve
    rw [uncurry_curry]
    ext d y
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j g => heq_of_eq
      ((congrArg (((y.map g).app a) ≫ ·) ((y.obj j).map_id a)).trans (Category.comp_id _))
  rw [← h, reassoc_of% toFunctorNerve_ofFunctorNerve]

end InfinityCat.FunctorNerve

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Components of values at a pair are values of components. -/
theorem animatedModules.valueComponents_eq (P : PolynomialModuleCat k) :
    animatedModules.valueComponents P =
      pairComponents k ≫ nerveMap ((evaluation _ (Type u)).obj (op P)) := by
  rw [pairComponents, componentsPresheaves, Category.assoc, Category.assoc,
    FunctorNerve.toFunctorNerve_evaluation]
  refine congrArg (animatedModules.ι k ≫ ·) ?_
  rw [← Category.id_comp ((ihom (opIndex (PolynomialModuleCat k))).map componentsMap)]
  refine Eq.trans ?_ (InfinityCat.comp_evalAt _ _).symm
  rw [uncurry_natural_right, ← Category.assoc]
  exact congrArg (· ≫ componentsMap)
    ((Category.id_comp _).symm.trans (InfinityCat.comp_evalAt _ _))

/-- A morphism with the edge of an isomorphism is an isomorphism. -/
theorem isIso_of_mk₁_eq {D : Type*} [Category D] {a b a' b' : D} {p : a ⟶ b} {q : a' ⟶ b'}
    (h : ComposableArrows.mk₁ p = ComposableArrows.mk₁ q) [IsIso p] : IsIso q :=
  ((MorphismProperty.isomorphisms D).arrow_mk_iso_iff
    (eqToIso (ComposableArrows.arrowEquiv.symm.injective h))).1 ‹_›

/-- An edge whose class is a renaming lies over an isomorphism. -/
theorem isIso_arrowBelow_of_eqToHom {D : Type (u + 1)} [Category.{u} D] {X : SSet.{u + 1}}
    (p : X ⟶ nerve D) {a b : X _⦋0⦌} (e : SSet.Edge a b) (h : a = b)
    (he : homotopyHom e = eqToHom (congrArg homotopyObj h)) : IsIso (arrowBelow p e) := by
  subst h
  have h' := ((indexFunctor_map p e).symm.trans (congrArg (indexFunctor p).map he)).trans
    ((indexFunctor p).map_id _)
  rw [h']
  exact IsIso.id _

/-- A value of a conjugate of a natural map. -/
theorem mem_range_conj {C : Type*} [Category C] {P Q P' Q' : C ⥤ Type u} {γ : P ⟶ Q} (l' : P ≅ P')
    (l : Q ≅ Q') {X : C} (x : Q'.obj X) (h : l.inv.app X x ∈ Set.range (γ.app X)) :
    x ∈ Set.range ((l'.inv ≫ γ ≫ l.hom).app X) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨l'.hom.app X z, by simp [hz]⟩

/-- An algebra is of finite type if a ring map isomorphic to its structure map is. -/
theorem finiteType_of_square {R S R' S' : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing R'] [CommRing S'] {F : R' →+* S'} (hF : F.FiniteType) (i : R ≃+* R') (j : S ≃+* S')
    (h : ∀ x, F (i x) = j (algebraMap R S x)) : Algebra.FiniteType R S := by
  refine RingHom.finiteType_algebraMap.1 ?_
  rw [show algebraMap R S = j.symm.toRingHom.comp (F.comp i.toRingHom) from
    RingHom.ext fun x => ((congrArg j.symm (h x)).trans (j.symm_apply_apply _)).symm]
  exact (RingHom.FiniteType.of_surjective _ j.symm.surjective).comp
    (hF.comp (RingHom.FiniteType.of_surjective _ i.surjective))

namespace AlgebraPresheaf

/-- A chain of presheaves that on points is a map of algebras has that map on its algebras. -/
theorem exists_algEquiv_of_points {P Q : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u} {α : P ⟶ Q}
    (c : ComposableArrows (IsProductPreserving k).FullSubcategory 1)
    (hc : c ⋙ ObjectProperty.ι _ = ComposableArrows.mk₁ α) {C B : CommAlgCat.{u} k}
    (p : P ≅ (points k).obj C) (q : Q ≅ (points k).obj B) (f : C ⟶ B)
    (h : α ≫ q.hom = p.hom ≫ (points k).map f) :
    ∃ (i : C ≃ₐ[k] Carrier (c.obj (0 : Fin 2))) (j : B ≃ₐ[k] Carrier (c.obj (1 : Fin 2))),
      ∀ x, mapHom (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) (i x) = j (f.hom x) := by
  let t := eqToIso hc.symm
  let p' := p.symm ≪≫ t.app (0 : Fin 2)
  let q' := q.symm ≪≫ t.app (1 : Fin 2)
  have hn : p'.hom ≫ (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom =
      (points k).map f ≫ q'.hom := by
    refine (Category.assoc _ _ _).trans ((congrArg (p.inv ≫ ·)
      (t.hom.naturality (homOfLE (Fin.zero_le (1 : Fin 2)))).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.hom.app _) ?_).trans
      (Category.assoc _ _ _))
    exact (Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).2 h |>.trans (Category.assoc _ _ _))
  refine ⟨AlgEquiv.ofBijective _ (homOfPoints_bijective p'),
    AlgEquiv.ofBijective _ (homOfPoints_bijective q'), fun x => ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hn (op ⟨1⟩)) _).trans ?_
  refine congrArg (q'.hom.app (op ⟨1⟩)) ?_
  exact MvPolynomial.algHom_ext fun l => ((congrArg f.hom
    (MvPolynomial.aeval_X (fun _ : Fin 1 => x) l))).trans
      (MvPolynomial.aeval_X (fun _ : Fin 1 => f.hom x) l).symm

end AlgebraPresheaf

namespace PolynomialModuleCat

variable {C N B M : Type u} [CommRing C] [Algebra k C] [AddCommGroup N] [Module C N] [CommRing B]
  [Algebra k B] [AddCommGroup M] [Module B M]

/-- A map of points that is bijective at the zero module and reaches generators is bijective on
algebras and surjective on modules. -/
theorem bijective_and_surjective_of_range {Ψ : points (k := k) C N ⟶ points B M} {φ : C →ₐ[k] B}
    {g : N →ₛₗ[φ.toRingHom] M}
    (hg : ∀ (P : PolynomialModuleCat k) (x : (P.algebra.Ring →ₐ[k] C) × (Fin P.rank → N)),
      Ψ.app (op P) x = (φ.comp x.1, fun i => g (x.2 i)))
    (h : Function.Bijective (Ψ.app (op ((zeroModule k).obj ⟨1⟩)))) {m : ℕ} {w : Fin m → M}
    (hw : Submodule.span B (Set.range w) = ⊤)
    (hr : ((MvPolynomial.aeval fun i : Fin 0 => i.elim0, w) :
        (MvPolynomial (Fin 0) k →ₐ[k] B) × (Fin m → M)) ∈
      Set.range (Ψ.app (op (basisPair k m)))) :
    Function.Bijective φ ∧ Function.Surjective g := by
  have hs : Function.Surjective φ := fun b => by
    obtain ⟨(x : (MvPolynomial (Fin 1) k →ₐ[k] C) × (Fin 0 → N)), hx⟩ :=
      h.2 ((MvPolynomial.aeval fun _ : Fin 1 => b, fun i : Fin 0 => i.elim0) :
        (MvPolynomial (Fin 1) k →ₐ[k] B) × (Fin 0 → M))
    refine ⟨x.1 (MvPolynomial.X 0), ?_⟩
    have e : φ.comp x.1 = MvPolynomial.aeval fun _ : Fin 1 => b :=
      congrArg Prod.fst ((hg ((zeroModule k).obj ⟨1⟩) x).symm.trans hx)
    exact (DFunLike.congr_fun e (MvPolynomial.X 0)).trans (MvPolynomial.aeval_X _ _)
  refine ⟨⟨fun a a' ha => ?_, hs⟩, fun v => ?_⟩
  · let pt (a : C) : (MvPolynomial (Fin 1) k →ₐ[k] C) × (Fin 0 → N) :=
      (MvPolynomial.aeval fun _ => a, fun i => i.elim0)
    have e : pt a = pt a' := h.1 (((hg ((zeroModule k).obj ⟨1⟩) (pt a)).trans
      (Prod.ext (MvPolynomial.algHom_ext fun i =>
        (congrArg φ (MvPolynomial.aeval_X (fun _ : Fin 1 => a) i)).trans
        (ha.trans (congrArg φ (MvPolynomial.aeval_X (fun _ : Fin 1 => a') i)).symm))
        (funext fun i : Fin 0 => i.elim0))).trans (hg ((zeroModule k).obj ⟨1⟩) (pt a')).symm)
    simpa [pt] using DFunLike.congr_fun (congrArg Prod.fst e) (MvPolynomial.X 0)
  · have hv : v ∈ Submodule.span B (Set.range w) := hw ▸ Submodule.mem_top
    obtain ⟨(x : (MvPolynomial (Fin 0) k →ₐ[k] C) × (Fin m → N)), hx⟩ := hr
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact ⟨x.2 i, congrFun (congrArg Prod.snd ((hg (basisPair k m) x).symm.trans hx)) i⟩
    | zero => exact ⟨0, map_zero g⟩
    | add a b _ _ ha hb =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨b, rfl⟩ := hb
      exact ⟨a + b, map_add g a b⟩
    | smul c a _ ha =>
      obtain ⟨a, rfl⟩ := ha
      obtain ⟨c, rfl⟩ := hs c
      exact ⟨c • a, g.map_smulₛₗ c a⟩

/-- On square-zero extensions a map of pairs that is bijective on algebras and surjective on
modules is surjective with a square-zero kernel. -/
theorem surjective_and_mul_eq_zero_of_pairs {P Q : (PolynomialModuleCat k)ᵒᵖ ⥤ Type u}
    {γ : P ⟶ Q} (l : P ≅ points C N) (l' : Q ≅ points B M) {φ : C →ₐ[k] B}
    {g : N →ₛₗ[φ.toRingHom] M}
    (hg : ∀ (R : PolynomialModuleCat k) (x : (R.algebra.Ring →ₐ[k] C) × (Fin R.rank → N)),
      (l.inv ≫ γ ≫ l'.hom).app (op R) x = (φ.comp x.1, fun i => g (x.2 i)))
    (hφ : Function.Bijective φ) (hgs : Function.Surjective g)
    (c : ComposableArrows (AlgebraPresheaf.IsProductPreserving k).FullSubcategory 1)
    (hc : c ⋙ ObjectProperty.ι _ =
      ComposableArrows.mk₁ (Functor.whiskerLeft (differentials k).op γ)) :
    Function.Surjective (AlgebraPresheaf.mapHom (c.map (homOfLE (Fin.zero_le (1 : Fin 2))))) ∧
      ∀ x y, AlgebraPresheaf.mapHom (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) x = 0 →
        AlgebraPresheaf.mapHom (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) y = 0 → x * y = 0 := by
  let : Module k N := Module.compHom N (algebraMap k C)
  have : IsScalarTower k C N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module Cᵐᵒᵖ N := Module.compHom N (RingEquiv.toOpposite C).symm.toRingHom
  have : IsCentralScalar C N := ⟨fun _ _ => rfl⟩
  let : Module k M := Module.compHom M (algebraMap k B)
  have : IsScalarTower k B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module Bᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite B).symm.toRingHom
  have : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
  let p := Functor.isoWhiskerLeft (differentials k).op l ≪≫ differentialsPointsIso
  let q := Functor.isoWhiskerLeft (differentials k).op l' ≪≫ differentialsPointsIso
  obtain ⟨f, hf⟩ := PolynomialAlgebraCat.exists_map_points
    (p.inv ≫ Functor.whiskerLeft (differentials k).op γ ≫ q.hom)
  have hval : ∀ (R : PolynomialAlgebraCat k) (ξ : R.Ring →ₐ[k] TrivSqZeroExt C N),
      f.comp ξ = squareZeroPoint (φ.comp ((TrivSqZeroExt.fstHom k C N).comp ξ))
        fun i => g (ξ (MvPolynomial.X i)).snd := fun R ξ => by
    let y : (R.Ring →ₐ[k] C) × (Fin R.arity → N) :=
      ((TrivSqZeroExt.fstHom k C N).comp ξ, fun i => (ξ (MvPolynomial.X i)).snd)
    have h : l'.hom.app (op ((differentials k).obj R)) (γ.app (op ((differentials k).obj R))
        (l.inv.app (op ((differentials k).obj R)) y)) = (φ.comp y.1, fun i => g (y.2 i)) :=
      hg ((differentials k).obj R) y
    have h₁ : (differentialsPointsIso (A := C) (M := N)).inv.app (op R) ξ = y := rfl
    have h₂ : (differentialsPointsIso (A := B) (M := M)).hom.app (op R)
        ((φ.comp y.1, fun i => g (y.2 i)) : (R.Ring →ₐ[k] B) × (Fin R.arity → M)) =
          squareZeroPoint (φ.comp y.1) fun i => g (y.2 i) := rfl
    refine (hf R ξ).symm.trans (Eq.trans ?_ h₂)
    refine Eq.trans ?_ (congrArg ((differentialsPointsIso (A := B) (M := M)).hom.app (op R)) h)
    exact congrArg (fun t => (differentialsPointsIso (A := B) (M := M)).hom.app (op R)
      (l'.hom.app _ (γ.app _ (l.inv.app (op ((differentials k).obj R)) t)))) h₁
  have hf' : ∀ x, (f x).fst = φ x.fst ∧ (f x).snd = g x.snd := fun x => by
    let ξ : MvPolynomial (Fin 1) k →ₐ[k] TrivSqZeroExt C N := MvPolynomial.aeval fun _ => x
    have e := hval ⟨1⟩ ξ
    have e' := DFunLike.congr_fun e (MvPolynomial.X 0)
    simp [ξ, squareZeroPoint] at e'
    rw [e']
    simp
  obtain ⟨i, j, hij⟩ := AlgebraPresheaf.exists_algEquiv_of_points c hc
    (C := CommAlgCat.of k (TrivSqZeroExt C N)) (B := CommAlgCat.of k (TrivSqZeroExt B M)) p q
    (CommAlgCat.ofHom f) ((Iso.inv_comp_eq p).1 (NatTrans.ext (funext fun R =>
      ConcreteCategory.hom_ext _ _ fun ξ => hf R.unop ξ)))
  refine ⟨fun y => ?_, fun x y hx hy => ?_⟩
  · obtain ⟨y, rfl⟩ := j.surjective y
    obtain ⟨a, ha⟩ := hφ.2 y.fst
    obtain ⟨n, hn⟩ := hgs y.snd
    refine ⟨i (TrivSqZeroExt.inl a + TrivSqZeroExt.inr n), (hij _).trans (congrArg j ?_)⟩
    refine TrivSqZeroExt.ext ((hf' _).1.trans ?_) ((hf' _).2.trans ?_) <;> simp [ha]
    exact hn
  · obtain ⟨x, rfl⟩ := i.surjective x
    obtain ⟨y, rfl⟩ := i.surjective y
    rw [hij, map_eq_zero_iff _ j.injective] at hx hy
    have h₀ : ∀ z, f z = 0 → z.fst = 0 := fun z hz =>
      hφ.1 (((hf' z).1.symm.trans (congrArg TrivSqZeroExt.fst hz)).trans (map_zero φ).symm)
    rw [← map_mul, show x * y = 0 from TrivSqZeroExt.ext (by simp [h₀ x hx])
      (by simp [h₀ x hx, h₀ y hy]), map_zero]

end PolynomialModuleCat

namespace animatedModules

open PolynomialModuleCat

/-- **A map out of a free module through given components.** -/
theorem exists_edge_free_components (X : (animatedModules k) _⦋0⦌) {m : ℕ}
    (w : (animatedModules.components X).obj (op (basisPair k m))) :
    ∃ (r : SSet.Edge (free m ((toAlgebra k).app _ X)) X)
      (γ : animatedModules.components (free m ((toAlgebra k).app _ X)) ⟶
        animatedModules.components X),
      homotopyHom (r.map (toAlgebra k)) =
          eqToHom (congrArg homotopyObj (toAlgebra_free m ((toAlgebra k).app _ X))) ∧
        (pairComponents k).app (op ⦋1⦌) r.edge = ComposableArrows.mk₁ γ ∧
        w ∈ Set.range (γ.app (op (basisPair k m))) ∧
        IsIso (Functor.whiskerLeft (zeroModule k).op γ) := by
  have hobj : ∀ Y : (animatedModules k) _⦋0⦌,
      (nerveEquiv ((valueComponents (basisPair k m)).app _ Y) : Type u) =
        (animatedModules.components Y).obj (op (basisPair k m)) := fun Y => by
    rw [valueComponents_eq]
    rfl
  obtain ⟨r, hr, hw⟩ := exists_edge_free_mem_range X
    (cast (valueComponents_vertex (basisPair k m) X) (cast (hobj X).symm w))
  rw [cast_cast] at hw
  obtain ⟨γ, hγ⟩ := exists_pairComponents_eq r
  refine ⟨r, γ, hr, hγ, ?_, ?_⟩
  · have e : (r.map (valueComponents (basisPair k m))).edge =
        ComposableArrows.mk₁ (γ.app (op (basisPair k m))) := by
      rw [valueComponents_eq]
      change (nerveMap _).app _ ((pairComponents k).app _ r.edge) = _
      rw [hγ]
      exact nerveMap_app_mk₁ _ γ
    rw [FunctorNerve.edge_eq_mk₁] at e
    obtain ⟨a, ha⟩ := hw
    exact mem_range_of_heq (hobj _).symm (hobj X).symm
      (congr_arg_heq (fun c : ComposableArrows (Type u) 1 => c.hom) e).symm (cast_heq _ w).symm ha
  · have e : (r.map (toAlgebra k ≫ animatedAlgebras.ι k ≫
        componentsPresheaves (PolynomialAlgebraCat k))).edge =
          ComposableArrows.mk₁ (Functor.whiskerLeft (zeroModule k).op γ) := by
      have he : toAlgebra k ≫ animatedAlgebras.ι k ≫
          componentsPresheaves (PolynomialAlgebraCat k) =
            squareZeroTriangle k ≫ triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 0 := by
        change _ = squareZeroTriangle k ≫ SSet.evalAt _ _ ≫
          componentsPresheaves (PolynomialAlgebraCat k)
        rw [reassoc_of% squareZeroTriangle_vertex k 0, reassoc_of% Cotangent.toAlgebra_ι]
        rfl
      exact (congrArg (fun φ => φ.app (op ⦋1⦌) r.edge) he).trans
        (triangleComponents_squareZeroTriangle 0 hγ)
    have hiso : IsIso (arrowBelow (animatedAlgebras.ι k ≫
        componentsPresheaves (PolynomialAlgebraCat k)) (r.map (toAlgebra k))) :=
      isIso_arrowBelow_of_eqToHom _ _ (toAlgebra_free m ((toAlgebra k).app _ X)) hr
    refine @isIso_of_mk₁_eq _ _ _ _ _ _ (arrowBelow _ (r.map (toAlgebra k))) _ ?_ hiso
    exact (mk₁_arrowBelow _ _).trans e

/-- The components of the map of square-zero extensions of an edge of pairs. -/
theorem componentsPresheaves_trivialSquareZero_edge {X Y : (animatedModules k) _⦋0⦌}
    (e : SSet.Edge X Y) {γ : animatedModules.components X ⟶ animatedModules.components Y}
    (hγ : (pairComponents k).app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ γ) :
    (componentsPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (e.map (trivialSquareZero k)).edge.1 =
      ComposableArrows.mk₁ (Functor.whiskerLeft (differentials k).op γ) := by
  have he : trivialSquareZero k ≫ animatedAlgebras.ι k ≫
      componentsPresheaves (PolynomialAlgebraCat k) =
        squareZeroTriangle k ≫ triangleComponents (PolynomialAlgebraCat k)ᵒᵖ 1 := by
    change _ = squareZeroTriangle k ≫ SSet.evalAt _ _ ≫
      componentsPresheaves (PolynomialAlgebraCat k)
    rw [reassoc_of% squareZeroTriangle_vertex_one k]
  exact (congrArg (fun φ => φ.app (op ⦋1⦌) e.edge) he).trans
    (triangleComponents_squareZeroTriangle 1 hγ)

/-- **A free module of finite rank maps onto a pair with finitely generated components.** -/
theorem exists_edge_free_surjective_of_components {X : (animatedModules k) _⦋0⦌} {B M : Type u}
    [CommRing B] [Algebra k B] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (l : animatedModules.components X ≅ points B M) :
    ∃ (m : ℕ) (r : SSet.Edge (free m ((toAlgebra k).app _ X)) X),
      homotopyHom (r.map (toAlgebra k)) =
          eqToHom (congrArg homotopyObj (toAlgebra_free m ((toAlgebra k).app _ X))) ∧
        Function.Surjective (animatedAlgebras.piZeroMap (r.map (trivialSquareZero k)).edge) ∧
        ∀ x y, animatedAlgebras.piZeroMap (r.map (trivialSquareZero k)).edge x = 0 →
          animatedAlgebras.piZeroMap (r.map (trivialSquareZero k)).edge y = 0 → x * y = 0 := by
  obtain ⟨m, w, hw⟩ := Module.Finite.exists_fin (R := B) (M := M)
  let v : (MvPolynomial (Fin 0) k →ₐ[k] B) × (Fin m → M) :=
    (MvPolynomial.aeval fun i : Fin 0 => i.elim0, w)
  obtain ⟨r, γ, hr, hγ, hrange, hiso⟩ :=
    exists_edge_free_components X (l.inv.app (op (basisPair k m)) v)
  obtain ⟨C, N, ⟨l'⟩⟩ := PolynomialModuleCat.exists_iso_points
    (isProductive_pairComponents (free m ((toAlgebra k).app _ X)))
  let Ψ : points (k := k) C N ⟶ points B M := l'.inv ≫ γ ≫ l.hom
  obtain ⟨φ, g, hg⟩ := exists_map_points Ψ
  have : IsIso (Functor.whiskerLeft (zeroModule k).op Ψ) := by
    rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp]
    infer_instance
  have hbij : Function.Bijective (Ψ.app (op ((zeroModule k).obj ⟨1⟩))) :=
    (isIso_iff_bijective _).1 (inferInstanceAs
      (IsIso ((Functor.whiskerLeft (zeroModule k).op Ψ).app (op ⟨1⟩))))
  have hv : v ∈ Set.range (Ψ.app (op (basisPair k m))) :=
    mem_range_conj l' l (X := op (basisPair k m)) v hrange
  obtain ⟨hφ, hgs⟩ := bijective_and_surjective_of_range hg hbij hw hv
  exact ⟨m, r, hr, surjective_and_mul_eq_zero_of_pairs l' l hg hφ hgs
    (modelChain isProductInvariant_componentsFunctor (r.map (trivialSquareZero k)).edge)
    ((valuesChain_componentsFunctor _).trans (componentsPresheaves_trivialSquareZero_edge r hγ))⟩

end animatedModules

namespace Cotangent

open animatedModules PolynomialModuleCat

variable {f : (animatedAlgebraMaps k) _⦋0⦌}

/-- The components of the map of a derivation are those of `f`. -/
theorem componentsPresheaves_edge (d : (derivationsOf f) _⦋0⦌) :
    (componentsPresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (SSet.yonedaEquiv (SSet.homOfVertex f)).1 =
      ComposableArrows.mk₁ (derivations.componentsBase d.1) := by
  have hd : (derivations.toMap k).app _ d.1 = f := (vertex_mem_fibre_iff _ _ _).1 d.2
  have e : (SSet.yonedaEquiv (SSet.homOfVertex f)).1 = SSet.yonedaEquiv (mapHom f) := by
    rw [mapHom, InfinityCat.homOfVertex_map, SSet.yonedaEquiv_comp]
    rfl
  rw [e, ← SSet.yonedaEquiv_comp]
  refine Eq.trans ?_ (mk₁_conj _ _ _).symm
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
  exact congrArg (fun t : (animatedAlgebraMaps k) _⦋0⦌ =>
    SSet.yonedaEquiv (mapHom t ≫ componentsPresheaves (PolynomialAlgebraCat k))) hd.symm

/-- **A free module of finite rank maps onto a cotangent complex**, if the map is of finite type
on `π₀`: by an edge over the identity of the algebra whose map of square-zero extensions is
surjective on `π₀` with a square-zero kernel. -/
theorem exists_edge_free_surjective
    (hu : ∀ U, ∃ x : (underObjects (squareZeroTriangle k) U) _⦋0⦌, IsStronglyInitial x)
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d)
    (hft : (animatedAlgebras.piZeroMap (SSet.yonedaEquiv (SSet.homOfVertex f))).FiniteType) :
    ∃ (m : ℕ) (r : SSet.Edge (free m ((toAlgebra k).app _ (derivationsOf.pair d)))
        (derivationsOf.pair d)),
      homotopyHom (r.map (toAlgebra k)) = eqToHom (congrArg homotopyObj
          (toAlgebra_free m ((toAlgebra k).app _ (derivationsOf.pair d)))) ∧
        Function.Surjective (animatedAlgebras.piZeroMap (r.map (trivialSquareZero k)).edge) ∧
        ∀ x y, animatedAlgebras.piZeroMap (r.map (trivialSquareZero k)).edge x = 0 →
          animatedAlgebras.piZeroMap (r.map (trivialSquareZero k)).edge y = 0 → x * y = 0 := by
  obtain ⟨A₀, B₀, _, _, _, _, _, _, a, l, h⟩ := exists_inducesOnComponents_kaehler f d hu hd
  let e := SSet.yonedaEquiv (SSet.homOfVertex f)
  obtain ⟨i, j, hij⟩ := AlgebraPresheaf.exists_algEquiv_of_points
    (modelChain isProductInvariant_componentsFunctor e)
    ((valuesChain_componentsFunctor e).trans (componentsPresheaves_edge d))
    (C := CommAlgCat.of k A₀) (B := CommAlgCat.of k B₀) a
    (Functor.isoWhiskerLeft (zeroModule k).op l ≪≫ zeroModulePointsIso)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A₀ B₀))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ zeroModulePointsIso.hom)
      (componentsBase_eq h)).trans (Category.assoc _ _ _)))
  have : Algebra.FiniteType A₀ B₀ := finiteType_of_square hft i.toRingEquiv j.toRingEquiv hij
  exact exists_edge_free_surjective_of_components l

end Cotangent

end DerivedGeometry

end
