import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.Universal
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.BaseChange
import Canon.Lemmas.InfinityCat.ArrowMapLifting
import Canon.Lemmas.InfinityCat.FullInclusionClasses
import Canon.Lemmas.InfinityCat.TriangleOutOfArrow
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses

/-!
# Maps out of a cotangent complex in the homotopy category of pairs

The square-zero triangle of a pair consists of animated algebras.  A map out of the pair of a
cotangent complex of `f : A ⟶ B` into a pair `Y` is the same as a map of triangles out of
`A ⟶ B ⟶ B` into that of `Y`, that is, a map of arrows from `f` into its zero section; when maps
of arrows out of `f` are given by their starts and their ends on `π₀`, so are these maps of pairs.

## Main results

* `DerivedGeometry.Cotangent.exists_squareZeroAlgebraTriangles`: the triangles.
* `DerivedGeometry.Cotangent.exists_sectionClass`: the classification.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat SSet

noncomputable section

namespace InfinityCat

/-- Composition with a morphism is bijective if it is so after a faithful functor. -/
theorem bijective_comp_map_of_faithful {P T T' : Type*} [Category P] [Category T] [Category T']
    {F : P ⥤ T} {I : T ⥤ T'} {G : P ⥤ T'} (hF : F ⋙ I = G)
    (hI : ∀ {a b : T} (p q : a ⟶ b), I.map p = I.map q → p = q) {a : T} {c : T'} {L Y : P}
    {m : a ⟶ F.obj L} {e : c ⟶ G.obj L} (ha : I.obj a = c)
    (hm : I.map m = eqToHom ha ≫ e ≫ eqToHom (Functor.congr_obj hF L).symm)
    (hG : Function.Bijective fun v : L ⟶ Y => e ≫ G.map v) :
    Function.Bijective fun v : L ⟶ Y => m ≫ F.map v := by
  subst hF ha
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hm
  subst hm
  refine ⟨fun v v' h => hG.1 ?_, fun q => ?_⟩
  · exact (I.map_comp _ _).symm.trans ((congrArg I.map h).trans (I.map_comp _ _))
  · obtain ⟨v, hv⟩ := hG.2 (I.map q)
    exact ⟨v, hI _ _ ((I.map_comp _ _).trans hv)⟩

/-- An arrow in a full subobject whose image is universal classifies maps out of its object. -/
theorem exists_bijective_of_isUniversalArrow_image {P T T' : SSet.{u}} [SSet.Quasicategory P]
    [SSet.Quasicategory T] [SSet.Quasicategory T'] {F : P ⟶ T} {i : T ⟶ T'}
    (hi : SSet.IsFullInclusion i) {G : P ⟶ T'} (hF : F ≫ i = G) {c : T' _⦋0⦌} {a : T _⦋0⦌}
    {L : P _⦋0⦌} {e : SSet.Edge c (G.app _ L)} (he : IsUniversalArrow G e) (ha : i.app _ a = c) :
    ∃ m : (hoObj a : hoFunctor.obj T) ⟶ (hoFunctor.map F).toFunctor.obj (hoObj L),
      ∀ Y : hoFunctor.obj P, Function.Bijective
        fun v : hoObj L ⟶ Y => m ≫ (hoFunctor.map F).toFunctor.map v := by
  have hL : i.app _ (F.app _ L) = G.app _ L := by rw [← hF]; rfl
  obtain ⟨g, hg⟩ := hi.exists_lift (SSet.yonedaEquiv.symm e.edge) fun t => by
    obtain ⟨j, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
    · exact ⟨a, ha.trans (e.src_eq.symm.trans (yonedaEquiv_symm_app_zero _).symm)⟩
    · exact ⟨F.app _ L, hL.trans (e.tgt_eq.symm.trans (yonedaEquiv_symm_app_one _).symm)⟩
  have hg' : i.app _ (SSet.yonedaEquiv g) = e.edge := by
    rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]
  let ê : SSet.Edge a (F.app _ L) := SSet.Edge.mk (SSet.yonedaEquiv g)
    (hi.app_injective ((NatTrans.naturality_apply i _ _).trans
      ((congrArg _ hg').trans (e.src_eq.trans ha.symm))))
    (hi.app_injective ((NatTrans.naturality_apply i _ _).trans
      ((congrArg _ hg').trans (e.tgt_eq.trans hL.symm))))
  refine ⟨Truncated.HomotopyCategory.homMk ê.toTruncated, fun Y => ?_⟩
  obtain ⟨Y, rfl⟩ : ∃ w, Y = hoObj w := ⟨Y.as.as, rfl⟩
  have hF' : (hoFunctor.map F).toFunctor ⋙ (hoFunctor.map i).toFunctor =
      (hoFunctor.map G).toFunctor := by
    change (hoFunctor.map F ≫ hoFunctor.map i).toFunctor = _
    rw [← Functor.map_comp, hF]
  refine bijective_comp_map_of_faithful hF' (fun {x y} p q h => ?_) (congrArg hoObj ha)
    ((hoMap_homMk i ê).trans (homMk_eq_conj_of_edge_eq (ê.map i) e hg' ha hL))
    (he.bijective_homMk Y)
  obtain ⟨x, rfl⟩ : ∃ w, x = hoObj w := ⟨x.as.as, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ w, y = hoObj w := ⟨y.as.as, rfl⟩
  obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq p
  obtain ⟨q, rfl⟩ := TwoCells.exists_homMk_eq q
  exact hi.homMk_eq_of_map h

/-- Precomposition with an equality does not change classifying arrows. -/
theorem exists_bijective_of_map {P T R : Type*} [Category P] [Category T] [Category R]
    (F : P ⥤ T) (D : T ⥤ R) {a : T} {x : R} {L : P} (hx : x = D.obj a) (m : a ⟶ F.obj L)
    (hm : ∀ Y, Function.Bijective fun v : L ⟶ Y => D.map (m ≫ F.map v)) :
    ∃ n : x ⟶ D.obj (F.obj L),
      ∀ Y, Function.Bijective fun v : L ⟶ Y => n ≫ D.map (F.map v) := by
  subst hx
  exact ⟨D.map m, fun Y => by simpa only [Functor.map_comp] using hm Y⟩

/-- Maps of triangles out of an arrow that classify maps of another category give maps of
arrows that do. -/
theorem exists_bijective_arrowClass {P C : SSet.{u}} [SSet.Quasicategory C]
    {F : P ⟶ (ihom (Δ[2] : SSet.{u})).obj C} {x : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {L : hoFunctor.obj P}
    (hm : ∃ m : (hoFunctor.map (arrowTriangle C)).toFunctor.obj (hoObj x) ⟶
        (hoFunctor.map F).toFunctor.obj L,
      ∀ Y : hoFunctor.obj P, Function.Bijective
        fun v : L ⟶ Y => m ≫ (hoFunctor.map F).toFunctor.map v) :
    ∃ n : (hoObj x : hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C)) ⟶
        (hoFunctor.map (triangleFirstEdge C)).toFunctor.obj ((hoFunctor.map F).toFunctor.obj L),
      ∀ Y : hoFunctor.obj P, Function.Bijective fun v : L ⟶ Y =>
        n ≫ (hoFunctor.map (triangleFirstEdge C)).toFunctor.map
          ((hoFunctor.map F).toFunctor.map v) := by
  obtain ⟨m, hm⟩ := hm
  refine exists_bijective_of_map _ _ (congrArg hoObj ?_) m fun Y =>
    (bijective_map_triangleFirstEdge C x ((hoFunctor.map F).toFunctor.obj Y)).comp (hm Y)
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (arrowTriangle_triangleFirstEdge C) (op ⦋0⦌)) x).symm

end InfinityCat

namespace DerivedGeometry.Cotangent

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- Square-zero triangles are triangles of animated algebras. -/
theorem exists_squareZeroAlgebraTriangles :
    ∃ Sq : animatedModules k ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k),
      Sq ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) = squareZeroTriangle k := by
  refine exists_algebraTriangles _ fun X i => ?_
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  exacts [⟨_, (congrArg (fun φ => φ.app _ X) (squareZeroTriangle_evalAt_zero k)).symm⟩,
    ⟨_, (congrArg (fun φ => φ.app _ X) (squareZeroTriangle_vertex_one k)).symm⟩,
    ⟨_, (congrArg (fun φ => φ.app _ X) (squareZeroTriangle_evalAt_two k)).symm⟩]

variable {Sq : animatedModules k ⟶ (ihom (Δ[2] : SSet.{u + 1})).obj (animatedAlgebras k)}
  (hSq : Sq ≫ (ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k) = squareZeroTriangle k)

include hSq in
/-- The vertices of the triangles of animated algebras. -/
theorem algebraTriangles_evalAt (v : (Δ[2] : SSet.{u + 1}) _⦋0⦌) :
    Sq ≫ SSet.evalAt (animatedAlgebras k) v ≫ animatedAlgebras.ι k =
      squareZeroTriangle k ≫ SSet.evalAt (algebraPresheaves k) v := by
  rw [← hSq, Category.assoc]
  refine congrArg (Sq ≫ ·) ?_
  ext n x
  rfl

include hSq in
/-- The triangle starts at the algebra of the pair. -/
theorem algebraTriangles_zero :
    Sq ≫ SSet.evalAt (animatedAlgebras k) (SSet.stdSimplex.obj₀Equiv.symm 0) =
      animatedModules.toAlgebra k := by
  have : Mono (animatedAlgebras.ι k) :=
    (SSet.isFullInclusion_infinityCat_fullSubcomplex _).mono
  rw [← cancel_mono (animatedAlgebras.ι k), Category.assoc, algebraTriangles_evalAt hSq]
  exact (squareZeroTriangle_vertex k 0).trans (toAlgebra_ι k).symm

variable {f : (animatedAlgebraMaps k) _⦋0⦌}

/-- The triangle of a map is its triangle of animated algebras, in functors to spaces. -/
theorem map_arrowTriangle :
    ((ihom (Δ[2] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app _
        ((InfinityCat.arrowTriangle (animatedAlgebras k)).app _ f) =
      SSet.diagramVertex (topTriangle f) := by
  rw [← SSet.diagramVertex_homOfVertex_eq (((ihom (Δ[2] : SSet.{u + 1})).map _).app _ _)]
  refine congrArg SSet.diagramVertex ?_
  rw [← NatTrans.comp_app_apply, ← (pre (SSet.stdSimplex.σ (1 : Fin 2))).naturality,
    NatTrans.comp_app_apply, SSet.homOfVertex_pre_app_vertex]
  rfl

include hSq in
/-- **Maps out of a cotangent complex are maps of triangles.** -/
theorem exists_triangleClass {x : (trianglesUnder f) _⦋0⦌} (hx : IsStronglyInitial x)
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d) :
    ∃ m : (hoFunctor.map (InfinityCat.arrowTriangle (animatedAlgebras k))).toFunctor.obj (hoObj f) ⟶
        (hoFunctor.map Sq).toFunctor.obj (hoObj (derivationsOf.pair d)),
      ∀ Y : hoFunctor.obj (animatedModules k), Function.Bijective
        fun v : hoObj (derivationsOf.pair d) ⟶ Y => m ≫ (hoFunctor.map Sq).toFunctor.map v := by
  obtain ⟨e, he, -⟩ := exists_universalArrow hx hd
  have : SSet.Quasicategory (animatedModules k) :=
    inferInstanceAs (SSet.Quasicategory (InfinityCat.fullSubcomplex
      ((ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _ :
        SSet.{u + 1}))
  have := animatedAlgebras.quasicategory k
  exact exists_bijective_of_isUniversalArrow_image
    ((SSet.isFullInclusion_infinityCat_fullSubcomplex _).ihom _) hSq he map_arrowTriangle

include hSq in
/-- **Maps out of a cotangent complex are maps of arrows into zero sections.** -/
theorem exists_arrowClass {x : (trianglesUnder f) _⦋0⦌} (hx : IsStronglyInitial x)
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d) :
    ∃ n : (hoObj f : hoFunctor.obj (animatedAlgebraMaps k)) ⟶
        (hoFunctor.map (triangleFirstEdge (animatedAlgebras k))).toFunctor.obj
          ((hoFunctor.map Sq).toFunctor.obj (hoObj (derivationsOf.pair d))),
      ∀ Y : hoFunctor.obj (animatedModules k), Function.Bijective
        fun v : hoObj (derivationsOf.pair d) ⟶ Y =>
          n ≫ (hoFunctor.map (triangleFirstEdge (animatedAlgebras k))).toFunctor.map
            ((hoFunctor.map Sq).toFunctor.map v) := by
  have := animatedAlgebras.quasicategory k
  exact exists_bijective_arrowClass (exists_triangleClass hSq hx hd)

include hSq in
/-- **Maps out of a cotangent complex of a map that lifts maps of arrows** are given by their
start and their end on `π₀`. -/
theorem exists_sectionClass (hf : have := animatedAlgebras.quasicategory k
      LiftsArrowMaps (animatedAlgebras.piZero k) (hoObj f))
    {x : (trianglesUnder f) _⦋0⦌} (hx : IsStronglyInitial x)
    {d : (derivationsOf f) _⦋0⦌} (hd : IsCotangentComplex f d) :
    ∃ n : (hoObj f : hoFunctor.obj (animatedAlgebraMaps k)) ⟶
        (hoFunctor.map (triangleFirstEdge (animatedAlgebras k))).toFunctor.obj
          ((hoFunctor.map Sq).toFunctor.obj (hoObj (derivationsOf.pair d))),
      ∀ Y : hoFunctor.obj (animatedModules k),
        let G := (hoFunctor.map Sq).toFunctor ⋙
          (hoFunctor.map (triangleFirstEdge (animatedAlgebras k))).toFunctor
        let S := (hoFunctor.map (arrowEnd (animatedAlgebras k) 0)).toFunctor
        let E := (hoFunctor.map (arrowEnd (animatedAlgebras k) 1)).toFunctor ⋙
          (hoFunctor.map (animatedAlgebras.piZero k)).toFunctor
        have := animatedAlgebras.quasicategory k
        (∀ (a : S.obj (hoObj f) ⟶ S.obj (G.obj Y)) (b : E.obj (hoObj f) ⟶ E.obj (G.obj Y)),
          (hoFunctor.map (animatedAlgebras.piZero k)).toFunctor.map
              ((arrowHom (animatedAlgebras k)).app (hoObj f)) ≫ b =
            (hoFunctor.map (animatedAlgebras.piZero k)).toFunctor.map a ≫
              (hoFunctor.map (animatedAlgebras.piZero k)).toFunctor.map
                ((arrowHom (animatedAlgebras k)).app (G.obj Y)) →
          ∃ v : hoObj (derivationsOf.pair d) ⟶ Y,
            S.map (n ≫ G.map v) = a ∧ E.map (n ≫ G.map v) = b) ∧
        ∀ v v' : hoObj (derivationsOf.pair d) ⟶ Y,
          S.map (n ≫ G.map v) = S.map (n ≫ G.map v') →
            E.map (n ≫ G.map v) = E.map (n ≫ G.map v') → v = v' := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨n, hn⟩ := exists_arrowClass hSq hx hd
  refine ⟨n, fun Y => ⟨fun a b hab => ?_, fun v v' h₀ h₁ => (hn Y).1 (hf.2 _ _ _ h₀ h₁)⟩⟩
  obtain ⟨m, hm₀, hm₁⟩ := hf.1 _ a b hab
  obtain ⟨v, rfl⟩ := (hn Y).2 m
  exact ⟨v, hm₀, hm₁⟩

end DerivedGeometry.Cotangent
