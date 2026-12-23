import Canon.AlgebraicTopology.Quasicategory.LeftFibration.Sanity
import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.DerivedGeometry.Prestack
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.FurtherTheory.PrestackYoneda.Restriction
import Canon.Lemmas.FurtherTheory.PrestackYoneda.SliceFibre
import Canon.Lemmas.FurtherTheory.PrestackYoneda.Straightening
import Canon.Lemmas.FurtherTheory.PrestackYoneda.TwoContractible
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LeftFibrationHomotopies
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Mathlib.Data.ZMod.Basic

/-!
# Tests for prestacks

* The final prestack is the identity of the infinity-category of animated algebras; prestacks
  form an infinity-category with the prestacks as objects, and maps respect the algebras.
* A point of a prestack moves along every map of algebras out of its algebra.
* The points of `Spec A` over an algebra `B` are the maps of algebras from `A` to `B`, and its
  identity point is initial among all of its points, as for a corepresented functor.
* Composites of maps of prestacks are unique only up to homotopy: the triangles are not
  determined by their short edges, as they would be in a nerve of an ordinary category.
* Maps of prestacks are the maps on points over animated algebras, each map being one of them.
  They realise the Yoneda lemma: every point over `A` is the value of a map out of `Spec A` at the
  identity point, and a map out of `Spec A` is determined by that value up to equivalence.  An
  endomorphism can move points: there is one which exchanges two points over the same algebra.
* Yoneda for the infinity-category: the space of maps from `Spec A` to `Y` maps to the space of
  points of `Y` over `A` by a trivial fibration, and maps with the same point are homotopic edges
  of prestacks; an edge to the final prestack is unique.  The space of maps from `Spec A` to
  `Spec B` is the space of maps of algebras from `B` to `A`.
* Straightening: the infinity-category of prestacks is equivalent to that of functors from animated
  algebras to spaces, and the space of points over an algebra is the value of the functor.
* The setting of the source: over a `ℚ`-algebra the infinity-category of prestacks is equivalent
  to that of functors from connective commutative dg algebras to spaces.
* A single algebra without its maps is no prestack: over `k = 𝔽₂` the vertex of the ground field
  does not receive the lift of the diagonal map to `𝔽₂ × 𝔽₂`.
-/

namespace DerivedGeometry.PrestackSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open FurtherTheory.PrestackYoneda

variable {k : Type u} [CommRing k]

/-- The final prestack, with one point over each animated algebra. -/
theorem exists_terminal :
    ∃ Y : Prestack k, Y.points = animatedAlgebras k ∧ IsIso Y.proj :=
  ⟨⟨Over.mk (𝟙 _), SSet.leftFibrations_id _⟩, rfl, (inferInstance : IsIso (𝟙 (animatedAlgebras k)))⟩

/-- The points of `Spec A` over `B` are the maps of animated algebras from `A` to `B`. -/
theorem exists_point_over_iff (A B : (animatedAlgebras k) _⦋0⦌) :
    (∃ x : (Prestack.Spec A).points _⦋0⦌, (Prestack.Spec A).proj.app _ x = B) ↔
      Nonempty (Edge A B) := by
  constructor
  · rintro ⟨⟨⟨G, v⟩, h₀, h₁⟩, rfl⟩
    let c : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[0] ⊗ Δ[0]) ⊗ Δ[1] :=
      lift (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)) (𝟙 _)
    have h : ∀ (j : Fin 2) (w : (Δ[0] ⊗ Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k),
        (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm j))) ≫ G = w →
        G.app _ ((stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0),
          stdSimplex.obj₀Equiv.symm j) =
          w.app _ (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
      rintro j w rfl
      exact congrArg (G.app _) rfl
    refine ⟨Edge.mk (yonedaEquiv (c ≫ G)) ?_ ?_⟩
    · rw [← InfinityCat.yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply, NatTrans.comp_app_apply]
      refine Eq.trans (congrArg (G.app _) ?_) ((h 0 _ h₀).trans ?_)
      · exact Prod.ext (Prod.ext (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
          (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))) rfl
      · change (SSet.const A : (Δ[0] : SSet.{u + 1}) ⟶ _).app _ (stdSimplex.obj₀Equiv.symm 0) = A
        simp; rfl
    · rw [← InfinityCat.yonedaEquiv_symm_app_one, Equiv.symm_apply_apply, NatTrans.comp_app_apply]
      refine Eq.trans (congrArg (G.app _) ?_) ((h 1 _ h₁).trans ?_)
      · exact Prod.ext (Prod.ext (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
          (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))) rfl
      · change v.app _ (stdSimplex.obj₀Equiv.symm 0) = yonedaEquiv v
        exact congrArg (v.app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  · rintro ⟨e⟩
    refine ⟨InfinityCat.altSlice.coconeVertexOf (snd _ _ ≫ yonedaEquiv.symm e.edge) B ?_ ?_,
      SSet.yonedaEquiv_const B⟩
    · rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, e.src_eq]
    · rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq]

/-- The identity point lies over the algebra. -/
theorem proj_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    (Prestack.Spec A).proj.app _ (Prestack.Spec.identityPoint A) = A :=
  Prestack.Spec.proj_identityPoint A

/-- The identity point is initial among all points of `Spec A`. -/
theorem isStronglyInitial_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    InfinityCat.IsStronglyInitial (Prestack.Spec.identityPoint A) :=
  have := animatedAlgebras.quasicategory k
  InfinityCat.HomInitial.isStronglyInitial_identity A

/-- A map of prestacks sends a point to a point over the same algebra. -/
theorem map_point_over {X Y : Prestack k} (f : X ⟶ Y) (x : X.points _⦋0⦌) :
    Y.proj.app _ ((Prestack.Hom.points f).app _ x) = X.proj.app _ x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.Hom.points_proj f) _) x

/-- Prestacks form an infinity-category. -/
theorem quasicategory_prestacks : SSet.Quasicategory (prestacks k) :=
  SSet.LFib.quasicategory_nerve _

/-- Every prestack is an object of the infinity-category of prestacks. -/
theorem exists_prestacks_vertex (Y : Prestack k) :
    ∃ v : (prestacks k) _⦋0⦌, v.obj ⟨⟨0⟩⟩ = Y :=
  SSet.LFib.exists_nerve_vertex _ Y

/-- There is at most one map of prestacks to the final prestack, in every degree: maps of
prestacks respect the algebras of the points. -/
theorem subsingleton_prestacks_sHom_terminal (X : Prestack k) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((SimplicialCategory.sHom X
      (⟨Over.mk (𝟙 _), SSet.leftFibrations_id _⟩ : Prestack k)).obj n) :=
  SSet.LFib.subsingleton_sHom_id X n

/-- Composites of maps of prestacks are unique only up to homotopy: two triangles with the same
short edges and distinct long ones. -/
theorem exists_triangles_ne (k : Type u) [CommRing k] :
    ∃ σ τ : (prestacks k) _⦋2⦌, (prestacks k).δ 0 σ = (prestacks k).δ 0 τ ∧
      (prestacks k).δ 2 σ = (prestacks k).δ 2 τ ∧ (prestacks k).δ 1 σ ≠ (prestacks k).δ 1 τ := by
  let C := animatedAlgebras k
  let X : Prestack k := ⟨Over.mk (𝟙 C), SSet.leftFibrations_id _⟩
  let Y : Prestack k := ⟨Over.mk (snd twoContractible.{u} C), leftFibrations_twoContractible_snd C⟩
  let pt : Bool → twoContractible.{u} _⦋0⦌ := fun b => ⟨fun _ => b⟩
  let f : Bool → (X ⟶ Y) := fun b =>
    ObjectProperty.homMk (Over.homMk (lift (SSet.const (pt b)) (𝟙 C)) (lift_snd _ _))
  let h : twoContractible.{u} _⦋1⦌ := ⟨fun i => decide (i = 1)⟩
  let e : (SimplicialCategory.sHom X Y) _⦋1⦌ :=
    ⟨{ app := fun m θ => ↾fun x => (twoContractible.{u}.map θ h, x)
       naturality := fun {m m'} φ θ => by
         ext x
         exact Prod.ext (by change twoContractible.{u}.map (θ ≫ φ) h = _; rfl) rfl },
      fun m θ => rfl⟩
  have h1 : (SimplicialCategory.sHom X Y).δ 1 e = SimplicialCategory.homEquiv' X Y (f false) := by
    apply Subtype.ext
    apply Functor.HomObj.ext
    funext m θ
    ext x
    exact Prod.ext (ULift.ext _ _ (funext fun j => by
      change decide ((SimplexCategory.δ (1 : Fin 2)).toOrderHom (θ.unop.toOrderHom j) = 1) = false
      rw [Subsingleton.elim (α := Fin 1) (θ.unop.toOrderHom j) 0]
      rfl)) rfl
  have h0 : (SimplicialCategory.sHom X Y).δ 0 e = SimplicialCategory.homEquiv' X Y (f true) := by
    apply Subtype.ext
    apply Functor.HomObj.ext
    funext m θ
    ext x
    exact Prod.ext (ULift.ext _ _ (funext fun j => by
      change decide ((SimplexCategory.δ (0 : Fin 2)).toOrderHom (θ.unop.toOrderHom j) = 1) = true
      rw [Subsingleton.elim (α := Fin 1) (θ.unop.toOrderHom j) 0]
      rfl)) rfl
  let c : (SimplicialCategory.sHom X Y) _⦋1⦌ :=
    CoherentNerve.constSimplex (f true) (op ⦋1⦌)
  have hc : ∀ i : Fin 2,
      (SimplicialCategory.sHom X Y).δ i c = SimplicialCategory.homEquiv' X Y (f true) := fun i =>
    (CoherentNerve.map_constSimplex _ _).trans (CoherentNerve.constSimplex_zero _)
  obtain ⟨σ, a0, a1, a2⟩ := (CoherentNerve.exists_two_simplex_iff _ _).2 ⟨e, h1, h0⟩
  obtain ⟨τ, b0, b1, b2⟩ := (CoherentNerve.exists_two_simplex_iff _ _).2 ⟨c, hc 1, hc 0⟩
  refine ⟨σ, τ, a0.trans b0.symm, a2.trans b2.symm, fun hne => ?_⟩
  have hmk := CoherentNerve.ofNerve_app_injective _ (op ⦋1⦌) (a1.symm.trans (hne.trans b1))
  have hf : f false = f true := by
    have := Functor.congr_hom hmk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    exact this.trans ((Category.id_comp _).trans (Category.comp_id _))
  have := congrArg (fun g : X ⟶ Y =>
    (((g.hom.left ≫ fst _ _).app _ (animatedAlgebras.ofAlgebra (k := k) k)).down 0)) hf
  exact Bool.false_ne_true this

/-- The vertex of the ground field alone is not a prestack over `𝔽₂`. -/
theorem not_prestack_point :
    ∀ Y : Prestack (ZMod 2), Y.obj ≠ Over.mk (SSet.const
      (animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2)) : Δ[0] ⟶ animatedAlgebras (ZMod 2)) := by
  intro Y hY
  have h := Y.property
  rw [hY] at h
  let f : CommAlgCat.of (ZMod 2) (ZMod 2) ⟶ CommAlgCat.of (ZMod 2) (ZMod 2 × ZMod 2) :=
    CommAlgCat.ofHom (Algebra.ofId (ZMod 2) (ZMod 2 × ZMod 2))
  let e : (animatedAlgebras (ZMod 2)) _⦋1⦌ :=
    (animatedAlgebras.ofAlgebraFunctor (ZMod 2)).app _ (ComposableArrows.mk₁ f)
  have hv : ∀ A : CommAlgCat.{0} (ZMod 2),
      (animatedAlgebras.ofAlgebraFunctor (ZMod 2)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ A) =
        animatedAlgebras.ofAlgebra (k := ZMod 2) A := fun A => by
    apply Subtype.ext
    refine (SSet.diagramVertex_homOfVertex_eq _).symm.trans ?_
    exact congrArg SSet.diagramVertex ((homOfVertex_curry (algebraPointsMap (ZMod 2)) _).trans
      (algebraPointsMap_const (ZMod 2) A))
  have hd₁ : (nerve (CommAlgCat.{0} (ZMod 2))).map (SimplexCategory.δ (1 : Fin 2)).op
      (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ (CommAlgCat.of (ZMod 2) (ZMod 2)) :=
    ComposableArrows.ext₀ rfl
  have hd₀ : (nerve (CommAlgCat.{0} (ZMod 2))).map (SimplexCategory.δ (0 : Fin 2)).op
      (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₀ (CommAlgCat.of (ZMod 2) (ZMod 2 × ZMod 2)) :=
    ComposableArrows.ext₀ rfl
  have hsrc : (animatedAlgebras (ZMod 2)).δ 1 e =
      animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2) := by
    exact (NatTrans.naturality_apply (animatedAlgebras.ofAlgebraFunctor (ZMod 2))
      (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans
        ((congrArg ((animatedAlgebras.ofAlgebraFunctor (ZMod 2)).app _) hd₁).trans (hv _))
  have htgt : (animatedAlgebras (ZMod 2)).δ 0 e =
      animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2 × ZMod 2) := by
    exact (NatTrans.naturality_apply (animatedAlgebras.ofAlgebraFunctor (ZMod 2))
      (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans
        ((congrArg ((animatedAlgebras.ofAlgebraFunctor (ZMod 2)).app _) hd₀).trans (hv _))
  have hl : HasLiftingProperty (horn.{1} 1 0).ι
      (SSet.const (animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2)) : Δ[0] ⟶ _) :=
    h _ (leftHornInclusions.intro (n := 0) 0 (by decide))
  have sq : CommSq (stdSimplex.isTerminalObj₀.from _) (horn.{1} 1 0).ι
      (SSet.const (animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2)) : Δ[0] ⟶ _)
      (yonedaEquiv.symm e) := ⟨by
    rw [SSet.horn_one_zero_ι_eq, SSet.const_comp, SSet.comp_const,
      InfinityCat.yonedaEquiv_symm_app_zero, hsrc]⟩
  have hfac := congrArg (fun φ : (Δ[1] : SSet.{1}) ⟶ animatedAlgebras (ZMod 2) =>
    φ.app _ (stdSimplex.obj₀Equiv.symm 1)) sq.fac_right
  simp only [SSet.comp_const, InfinityCat.yonedaEquiv_symm_app_one, htgt] at hfac
  have hpt : animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2) =
      animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2 × ZMod 2) :=
    Eq.trans (by
      change _ = (animatedAlgebras (ZMod 2)).map _ _
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id_apply]) hfac
  have key : ∀ {A B : (animatedAlgebras (ZMod 2)) _⦋0⦌}, A = B →
      ((spaceAt (SSet.homOfVertex A.1) (⟨1⟩ : PolynomialAlgebraCat (ZMod 2))) _⦋0⦌ ≃
        (spaceAt (SSet.homOfVertex B.1) (⟨1⟩ : PolynomialAlgebraCat (ZMod 2))) _⦋0⦌) :=
    fun h => h ▸ Equiv.refl _
  obtain ⟨a⟩ := pointsEquiv (ZMod 2)
  obtain ⟨b⟩ := pointsEquiv (ZMod 2 × ZMod 2)
  exact absurd (Fintype.card_congr (a.symm.trans ((key hpt).trans b))) (by decide)
where
  /-- The points of a discrete algebra at one variable are its elements. -/
  pointsEquiv (A : Type) [CommRing A] [Algebra (ZMod 2) A] :
      Nonempty ((spaceAt (SSet.homOfVertex (animatedAlgebras.ofAlgebra (k := ZMod 2) A).1)
        (⟨1⟩ : PolynomialAlgebraCat (ZMod 2))) _⦋0⦌ ≃ A) := by
    rw [animatedAlgebras.ofAlgebra, SSet.homOfVertex_diagramVertex_eq, spaceAt_spacesOfFunctor]
    exact ⟨{ toFun := fun φ =>
               (show MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2] A from φ) (MvPolynomial.X 0)
             invFun := fun a =>
               (MvPolynomial.aeval fun _ => a : MvPolynomial (Fin 1) (ZMod 2) →ₐ[ZMod 2] A)
             left_inv := fun φ => MvPolynomial.algHom_ext fun i => by
               rw [Subsingleton.elim i 0]; simp
             right_inv := fun a => by simp }⟩

/-- Nor is a prestack with a single point, lying over the ground field: being a prestack is
invariant under isomorphisms over animated algebras. -/
theorem not_prestack_point_iso :
    ∀ (Y : Prestack (ZMod 2)) (e : (Δ[0] : SSet.{1}) ≅ Y.points),
      e.hom ≫ Y.proj ≠ SSet.const (animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2)) :=
  fun Y e h => by
    have : SSet.leftFibrations.{1}.RespectsIso :=
      inferInstanceAs SSet.leftHornInclusions.{1}.rlp.RespectsIso
    exact not_prestack_point
      ⟨Over.mk (SSet.const (animatedAlgebras.ofAlgebra (k := ZMod 2) (ZMod 2)) : Δ[0] ⟶ _),
        (SSet.leftFibrations.{1}.arrow_mk_iso_iff
          (Arrow.isoMk e (Iso.refl _) (h.trans (Category.comp_id _).symm))).2 Y.property⟩ rfl

/-- Points move along maps of algebras: a point of a prestack over `A` and a map of algebras from
`A` to `B` give a point over `B`, the end of an edge over the map. -/
theorem exists_edge_of_point (Y : Prestack k) (y : Y.points _⦋0⦌) (e : (animatedAlgebras k) _⦋1⦌)
    (he : (animatedAlgebras k).δ 1 e = Y.proj.app _ y) :
    ∃ e' : Y.points _⦋1⦌, Y.points.δ 1 e' = y ∧ Y.proj.app _ e' = e := by
  have := Y.property _ (leftHornInclusions.intro (n := 0) 0 (by decide))
  have sq : CommSq (SSet.const y) (horn.{u + 1} 1 0).ι Y.proj (yonedaEquiv.symm e) := ⟨by
    rw [SSet.horn_one_zero_ι_eq, SSet.const_comp, SSet.const_comp,
      InfinityCat.yonedaEquiv_symm_app_zero, he]⟩
  obtain ⟨l, h, hl⟩ : ∃ l : Δ[1] ⟶ Y.points, (horn.{u + 1} 1 0).ι ≫ l = SSet.const y ∧
      l ≫ Y.proj = yonedaEquiv.symm e := ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  refine ⟨SSet.yonedaEquiv l, ?_, ?_⟩
  · replace h := congrArg (fun φ => SSet.yonedaEquiv (horn.ι (0 : Fin 2) 1 (by decide) ≫ φ)) h
    rw [SSet.horn_one_zero_ι_eq, SSet.const_comp, SSet.comp_const, SSet.comp_const,
      SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    rw [← InfinityCat.yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply, h]
  · rw [← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]

/-- The maps on points of maps of prestacks are exactly the maps over animated algebras. -/
theorem exists_hom_points_iff {Y Z : Prestack k} (g : Y.points ⟶ Z.points) :
    (∃ f : Y ⟶ Z, Prestack.Hom.points f = g) ↔ g ≫ Z.proj = Y.proj :=
  ⟨fun ⟨f, hf⟩ => hf ▸ Prestack.Hom.points_proj f,
    fun hg => ⟨ObjectProperty.homMk (Over.homMk g hg), rfl⟩⟩

/-- A map of prestacks is determined by what it does to points. -/
theorem hom_points_injective {Y Z : Prestack k} {f f' : Y ⟶ Z}
    (h : Prestack.Hom.points f = Prestack.Hom.points f') : f = f' :=
  InducedCategory.hom_ext (Over.OverMorphism.ext h)

/-- The map on points of an identity is the identity. -/
theorem hom_points_id (Y : Prestack k) : Prestack.Hom.points (𝟙 Y) = 𝟙 Y.points := rfl

/-- The map on points of a composite is the composite of the maps on points. -/
theorem hom_points_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Prestack.Hom.points (f ≫ g) = Prestack.Hom.points f ≫ Prestack.Hom.points g := rfl

/-- Yoneda: every point of a prestack over `A` is the image of the identity point under a map
out of `Spec A`. -/
theorem exists_hom_spec {A : (animatedAlgebras k) _⦋0⦌} (Y : Prestack k) (y : Y.points _⦋0⦌)
    (hy : Y.proj.app _ y = A) :
    ∃ f : Prestack.Spec A ⟶ Y,
      (Prestack.Hom.points f).app _ (Prestack.Spec.identityPoint A) = y := by
  obtain ⟨g, hg, hgy⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
    (Prestack.Spec A).proj (isStronglyInitial_identityPoint A) y
    (hy.trans (proj_identityPoint A).symm)
  obtain ⟨f, hf⟩ := (exists_hom_points_iff g).2 hg
  exact ⟨f, hf ▸ hgy⟩

/-- Yoneda: two maps out of `Spec A` with the same value at the identity point are naturally
equivalent on points. -/
theorem areNaturallyEquivalent_hom_spec {A : (animatedAlgebras k) _⦋0⦌} {Y : Prestack k}
    (f g : Prestack.Spec A ⟶ Y)
    (h : (Prestack.Hom.points f).app _ (Prestack.Spec.identityPoint A) =
      (Prestack.Hom.points g).app _ (Prestack.Spec.identityPoint A)) :
    InfinityCat.AreNaturallyEquivalent (Prestack.Hom.points f) (Prestack.Hom.points g) :=
  have := animatedAlgebras.quasicategory k
  SSet.leftFibrations.areNaturallyEquivalent_of_isStronglyInitial Y.property
    (isStronglyInitial_identityPoint A) _ _
    ((Prestack.Hom.points_proj f).trans (Prestack.Hom.points_proj g).symm) h

/-- An endomorphism of a prestack can move a point: exchanging the two contractible points over
each algebra does. -/
theorem exists_endomorphism_moves_point (k : Type u) [CommRing k] :
    ∃ (Y : Prestack k) (f : Y ⟶ Y) (x : Y.points _⦋0⦌),
      (Prestack.Hom.points f).app _ x ≠ x := by
  let Y : Prestack k := ⟨Over.mk (snd twoContractible.{u} (animatedAlgebras k)),
    leftFibrations_twoContractible_snd _⟩
  let σ : twoContractible.{u} ⟶ twoContractible.{u} :=
    { app := fun n => ↾fun x => ⟨fun i => !x.down i⟩ }
  obtain ⟨f, hf⟩ := (exists_hom_points_iff (Y := Y) (Z := Y)
    (lift (fst _ _ ≫ σ) (snd _ _))).2 (lift_snd _ _)
  refine ⟨Y, f, (⟨fun _ => false⟩, animatedAlgebras.ofAlgebra (k := k) k), fun h => ?_⟩
  rw [hf] at h
  exact Bool.false_ne_true (congrFun (congrArg (fun p => (Prod.fst p).down) h) 0).symm

/-- The identity point, as a map over animated algebras from the point at `A`. -/
noncomputable def identityPointOver (A : (animatedAlgebras k) _⦋0⦌) :
    Over.mk (SSet.const A : Δ[0] ⟶ animatedAlgebras k) ⟶ (Prestack.Spec A).obj :=
  Over.homMk (yonedaEquiv.symm (Prestack.Spec.identityPoint A)) (by
    apply yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    exact (proj_identityPoint A).trans (SSet.yonedaEquiv_const A).symm)

/-- Yoneda: evaluation at the identity point, from the space of maps of prestacks out of `Spec A`
to the space of points over `A`, is a trivial fibration. -/
theorem trivialFibrations_spec_eval (A : (animatedAlgebras k) _⦋0⦌) (Y : Prestack k) :
    trivialFibrations (show SimplicialCategory.sHom (Prestack.Spec A) Y ⟶
      overSHom (Over.mk (SSet.const A : Δ[0] ⟶ animatedAlgebras k)) Y.obj
      from overSHomPrecomp (identityPointOver A) Y.obj) :=
  trivialFibrations_overSHomPrecomp Y.property (identityPointOver A)
    (isStronglyInitial_identityPoint A).leftAnodyne

/-- Yoneda in the infinity-category of prestacks: two maps out of `Spec A` with the same point
over `A` are homotopic edges. -/
theorem exists_homotopic_edges_spec {A : (animatedAlgebras k) _⦋0⦌} {Y : Prestack k}
    (f g : Prestack.Spec A ⟶ Y)
    (h : (Prestack.Hom.points f).app _ (Prestack.Spec.identityPoint A) =
      (Prestack.Hom.points g).app _ (Prestack.Spec.identityPoint A)) :
    ∃ S : (prestacks k) _⦋2⦌,
      (prestacks k).δ 0 S =
        (CoherentNerve.ofNerve (Prestack k)).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 Y)) ∧
      (prestacks k).δ 1 S =
        (CoherentNerve.ofNerve (Prestack k)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
      (prestacks k).δ 2 S =
        (CoherentNerve.ofNerve (Prestack k)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  obtain ⟨H, h₀, h₁, hH⟩ := SSet.leftFibrations.exists_homotopy_of_isStronglyInitial Y.property
    (isStronglyInitial_identityPoint A) _ _
    ((Prestack.Hom.points_proj f).trans (Prestack.Hom.points_proj g).symm) h
  obtain ⟨e, he⟩ := InfinityCat.exists_sHomEdge_of_mapOverHomotopy (f := f) (g := g) H
    (hH.trans (congrArg _ (Prestack.Hom.points_proj f))) h₀ h₁
  exact (CoherentNerve.exists_two_simplex_iff f g).2 ⟨e, he⟩

/-- A map of prestacks to the final one is the projection of the points, so there is only one. -/
theorem eq_of_hom_terminal {X : Prestack k}
    (f g : X ⟶ (⟨Over.mk (𝟙 _), SSet.leftFibrations_id _⟩ : Prestack k)) : f = g :=
  hom_points_injective (((Category.comp_id _).symm.trans (Prestack.Hom.points_proj f)).trans
    ((Category.comp_id _).symm.trans (Prestack.Hom.points_proj g)).symm)

/-- An edge of the infinity-category of prestacks into the final prestack is determined by its
source. -/
theorem eq_of_edges_to_terminal (k : Type u) [CommRing k] (X : Prestack k)
    (e e' : (prestacks k) _⦋1⦌) (he : ((prestacks k).δ 1 e).obj ⟨⟨0⟩⟩ = X)
    (het : ((prestacks k).δ 0 e).obj ⟨⟨0⟩⟩ = (⟨Over.mk (𝟙 _), SSet.leftFibrations_id _⟩ : Prestack k))
    (he' : ((prestacks k).δ 1 e').obj ⟨⟨0⟩⟩ = X)
    (het' : ((prestacks k).δ 0 e').obj ⟨⟨0⟩⟩ = (⟨Over.mk (𝟙 _), SSet.leftFibrations_id _⟩ : Prestack k)) :
    e = e' := by
  have key : ∀ {a b a' b' : Prestack k} (φ : a ⟶ b) (φ' : a' ⟶ b'), a = X → a' = X →
      b = (⟨Over.mk (𝟙 _), SSet.leftFibrations_id _⟩ : Prestack k) →
      b' = (⟨Over.mk (𝟙 _), SSet.leftFibrations_id _⟩ : Prestack k) →
      ComposableArrows.mk₁ φ = ComposableArrows.mk₁ φ' := by
    rintro a b a' b' φ φ' rfl rfl rfl rfl
    rw [eq_of_hom_terminal φ φ']
  rw [CoherentNerve.eq_ofOrderFunctor_mk₁ e, CoherentNerve.eq_ofOrderFunctor_mk₁ e']
  exact congrArg (fun c => CoherentNerve.ofOrderFunctor (CoherentNerve.down 1 ⋙ c))
    (key _ _ he he' het het')

/-- The space of points of `Spec A` over `B` is the space of maps of algebras from `A` to `B`. -/
theorem exists_isIso_points_mapSpace (A B : (animatedAlgebras k) _⦋0⦌) :
    ∃ θ : Limits.pullback (Prestack.Spec A).proj (SSet.const B : Δ[0] ⟶ animatedAlgebras k) ⟶
      SSet.mapSpace (animatedAlgebras k) A B, IsIso θ :=
  exists_isIso_pullback_mapSpace A B

/-- The Yoneda embedding is fully faithful: the maps of prestacks from `Spec A` to `Spec B` form
the space of maps of algebras from `B` to `A`. -/
theorem exists_trivialFibration_mapSpace (A B : (animatedAlgebras k) _⦋0⦌) :
    ∃ φ : SimplicialCategory.sHom (Prestack.Spec A) (Prestack.Spec B) ⟶
      SSet.mapSpace (animatedAlgebras k) B A, trivialFibrations φ :=
  let ⟨θ, _⟩ := exists_isIso_overSHom_mapSpace B A
  ⟨_, trivialFibrations_comp (trivialFibrations_spec_eval A (Prestack.Spec B))
    (trivialFibrations_of_isIso θ)⟩

/-- Straightening: prestacks are the functors from animated algebras to spaces, and the space of
points of a prestack over an algebra is the value of its functor. -/
theorem exists_equivalence_functors (k : Type u) [CommRing k] :
    ∃ Φ : (ihom (SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k))).obj
        SSet.infinityCategoryOfSpaces.{u + 1} ⟶ prestacks k,
      InfinityCat.IsEquivalence Φ ∧ ∀ A : (animatedAlgebras k) _⦋0⦌,
        InfinityCat.AreEquivalentFunctors (Φ ≫ InfinityFoundations.leftFibrationFibre A)
          (lift (SSet.const (ULift.up A)) (𝟙 _) ≫
            (ihom.ev (SSet.uliftFunctor.{u + 2, u + 1}.obj (animatedAlgebras k))).app _) := by
  obtain ⟨Φ, hΦ, -, h⟩ := exists_straightening.{u + 1}
  exact ⟨Φ (animatedAlgebras k), hΦ _, h _⟩

/-- In characteristic zero prestacks are the functors from connective commutative dg algebras to
spaces, and the value at a dg algebra is the space of points over its animated algebra. -/
theorem exists_equivalence_functors_dgAlgebra (k : Type u) [CommRing k] [Algebra ℚ k] :
    ∃ Φ : (ihom (SSet.uliftFunctor.{u + 2, u + 1}.obj (DGAlgebra k))).obj
        SSet.infinityCategoryOfSpaces.{u + 1} ⟶ prestacks k,
      InfinityCat.IsEquivalence Φ ∧ ∀ B : (DGAlgebra k) _⦋0⦌,
        InfinityCat.AreEquivalentFunctors
          (Φ ≫ InfinityFoundations.leftFibrationFibre ((toAnimated k).app _ B))
          (lift (SSet.const (ULift.up B)) (𝟙 _) ≫
            (ihom.ev (SSet.uliftFunctor.{u + 2, u + 1}.obj (DGAlgebra k))).app _) :=
  exists_straightening_along (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)

end DerivedGeometry.PrestackSanity
