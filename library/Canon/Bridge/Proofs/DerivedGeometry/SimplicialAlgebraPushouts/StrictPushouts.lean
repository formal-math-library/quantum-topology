import Canon.Bridge.Proofs.DerivedGeometry.SimplicialAlgebraPushouts.CofibrantLocalization
import Canon.Bridge.Proofs.InfinityCat.CatLimits.StrictSpan
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.CofibrationFlat
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.CylinderFactorization
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Invertible
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.MappingPullback
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.NerveStrictSquare
import Canon.Lemmas.InfinityCat.Stable.SpanEdges
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareSpanEquivalence

/-!
# Strict pushouts of simplicial algebras present the pushouts of animated algebras

A strict pushout of cofibrant algebras along a cofibration is a pushout square of the coherent
nerve.  Every pushout square there is naturally equivalent to such a square, since a map of
cofibrant algebras is a cofibration followed by a homotopy equivalence.

## Main results

* `DerivedGeometry.SimplicialAlgebra.isPushoutSquare_strictSquare_cofibrant`,
  `DerivedGeometry.SimplicialAlgebra.exists_strictPushout_cofibrant`.
* `DerivedGeometry.exists_strictPushout_of_isPushoutSquare`.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1 and Corollary 5.5.9.3.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet Limits InfinityCat CoherentNerve

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The values of a family of diagrams along a path in their shape. -/
abbrev alongPath {J I : Type*} [Category J] [Category I] {D : Type*} [Category D]
    (G : J ⥤ I ⥤ D) (t : J ⥤ I) : J ⥤ D :=
  Functor.prod' (𝟭 J) t ⋙ Functor.uncurry.obj G

/-- An edge of a coherent nerve out of the vertex of an object is the edge of a map out of it. -/
theorem exists_eq_ofNerve_mk₁ (e : (SimplicialNerve C) _⦋1⦌) {a : C}
    (ha : (((SimplicialNerve C).δ 1 e).obj ⟨⟨0⟩⟩) = a) :
    ∃ (b : C) (f : a ⟶ b), e = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  subst ha
  exact ⟨_, _, eq_ofOrderFunctor_mk₁ e⟩

attribute [local instance 2000] Preorder.smallCategory

/-- The strict square of a square with its coordinates exchanged. -/
theorem squareTransposition_comp_strictSquare (S : Fin 2 × Fin 2 ⥤ C) :
    squareTransposition ≫ strictSquare S = strictSquare
      ((show Monotone (Prod.swap : Fin 2 × Fin 2 → Fin 2 × Fin 2) from
        fun _ _ h => ⟨h.2, h.1⟩).functor ⋙ S) :=
  rfl

end CoherentNerve

namespace DerivedGeometry.SimplicialAlgebra

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k]

/-- The coherent nerve of the cofibrant algebras is a quasicategory. -/
theorem quasicategory_cofibrantNerve : Quasicategory (SimplicialNerve (Cofibrant k)) := by
  have := kanComplex_sHom_cofibrant k
  infer_instance

/-- **A strict pushout of cofibrant algebras along a cofibration is a pushout square of their
coherent nerve.** -/
theorem isPushoutSquare_strictSquare_cofibrant (S : Fin 2 × Fin 2 ⥤ Cofibrant k)
    (hS : IsPushout
      (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))).hom
      (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide))).hom
      (S.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide))).hom
      (S.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))).hom)
    (hi : cofibrations k
      (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))).hom) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (strictSquare S))
      ((unitSquareTriangle 1 0).map (strictSquare S)) := by
  have := kanComplex_sHom_cofibrant k
  have := quasicategory_cofibrantNerve (k := k)
  rw [← isPushoutSquare_transposition_iff, squareTransposition_comp_strictSquare]
  exact isPushoutSquare_strictSquare _
    (fun T => isPullback_eHomWhiskerRight hS T.obj)
    (fun T => fibration_eHomWhiskerRight hi T.obj)

/-- The end of a factorisation through the mapping cylinder is invertible in the coherent
nerve. -/
theorem exists_cofibration_invertibleEdge {X Y : Cofibrant k} (f : X ⟶ Y) :
    ∃ (Z : Cofibrant k) (i : X ⟶ Z) (r : Z ⟶ Y), cofibrations k i.hom ∧ i ≫ r = f ∧
      SSet.IsInvertibleEdge (SimplicialNerve (Cofibrant k))
        ((ofNerve (Cofibrant k)).app (op ⦋1⦌) (ComposableArrows.mk₁ r)) := by
  obtain ⟨Cyl, i, r, s, e, hCyl, hi, hir, hsr, he₁, he₀⟩ :=
    exists_cofibration_factorization f.hom X.property Y.property
  exact ⟨⟨Cyl, hCyl⟩, ObjectProperty.homMk i, ObjectProperty.homMk r, hi,
    ObjectProperty.hom_ext _ hir, isInvertibleEdge_of_weakEquivalence _
      (simplicialWeakEquivalences_of_homotopies r s e he₁ he₀
        ((sHom Y.obj Y.obj).σ 0 (homEquiv' Y.obj Y.obj (𝟙 Y.obj)))
        ((δ_comp_σ_succ_apply 0 _).trans (congrArg (homEquiv' Y.obj Y.obj) hsr.symm))
        (δ_comp_σ_self_apply 0 _))⟩

/-- **Every pushout square of cofibrant algebras is naturally equivalent to a strict pushout
along a cofibration.** -/
theorem exists_strictPushout_cofibrant
    (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ SimplicialNerve (Cofibrant k))
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ S : Fin 2 × Fin 2 ⥤ Cofibrant k,
      IsPushout
        (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))).hom
        (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide))).hom
        (S.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide))).hom
        (S.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))).hom ∧
      cofibrations k (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))).hom ∧
      AreNaturallyEquivalent z (strictSquare S) := by
  have := kanComplex_sHom_cofibrant k
  have := quasicategory_cofibrantNerve (k := k)
  let a : Cofibrant k := (z.app _ (unitSquareVertex 0 0)).obj ⟨⟨0⟩⟩
  obtain ⟨b, f₀, hf₀⟩ := exists_eq_ofNerve_mk₁ (z.app _ (unitSquareEdge 0 0 0 1).edge) (a := a)
    (congrArg (fun v => v.obj ⟨⟨0⟩⟩) ((unitSquareEdge 0 0 0 1).map z).src_eq)
  obtain ⟨c, f₁, hf₁⟩ := exists_eq_ofNerve_mk₁ (z.app _ (unitSquareEdge 0 0 1 0).edge) (a := a)
    (congrArg (fun v => v.obj ⟨⟨0⟩⟩) ((unitSquareEdge 0 0 1 0).map z).src_eq)
  obtain ⟨Z, i, r, hi, hir, hr⟩ := exists_cofibration_invertibleEdge f₀
  -- the strict pushout
  have hpo := IsPushout.of_hasPushout i.hom f₁.hom
  let d : Cofibrant k := ⟨pushout i.hom f₁.hom,
    isCofibrant_of_cofibrations (cofibrations_of_isPushout hpo.flip hi) c.property⟩
  have w : f₁ ≫ (ObjectProperty.homMk (pushout.inr i.hom f₁.hom) : c ⟶ d) =
      i ≫ ObjectProperty.homMk (pushout.inl i.hom f₁.hom) :=
    ObjectProperty.hom_ext _ hpo.w.symm
  let S := squareOf w
  have hS : IsPushout
      (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))).hom
      (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide))).hom
      (S.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide))).hom
      (S.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))).hom := by
    rw [squareOf_first, squareOf_second, squareOf_third, squareOf_fourth]
    exact hpo
  have hiS : cofibrations k
      (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))).hom := by
    rw [squareOf_second]
    exact hi
  refine ⟨S, hS, hiS, ?_⟩
  -- the cylinder of the two spans
  let φ₁ : (ComposableArrows.mk₁ (𝟙 a.obj)) ⟶ ComposableArrows.mk₁ (𝟙 c.obj) :=
    ComposableArrows.homMk₁ f₁.hom f₁.hom ((Category.id_comp _).trans (Category.comp_id _).symm)
  let φ₀ : (ComposableArrows.mk₁ (𝟙 a.obj)) ⟶ ComposableArrows.mk₁ r.hom :=
    ComposableArrows.homMk₁ i.hom (i.hom ≫ r.hom) (Category.id_comp _)
  let T : Fin 2 × Fin 2 ⥤ ComposableArrows (SimplicialObject (CommAlgCat.{u} k)) 1 :=
    squareOf (pushout.condition (f := φ₁) (g := φ₀))
  have hT : ∀ (p : Fin 2 × Fin 2) (t : Fin 2), (p.1 = 0 ∨ p.2 = 0) →
      isCofibrant k ((T.obj p).obj t) := by
    rintro ⟨p, q⟩ t hpq
    fin_cases p <;> fin_cases q <;> fin_cases t
    all_goals first
      | exact a.property
      | exact c.property
      | exact b.property
      | exact Z.property
      | exact absurd hpq (by decide)
  let F (d : SimplexCategoryᵒᵖ)
      (x : ((squareSpan.{u + 1} : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).obj d) :
      Fin (d.unop.len + 1) ⥤ SimplicialObject (CommAlgCat.{u} k) :=
    alongPath ((squareVertices x.1.1).monotone.functor ⋙ T)
      (stdSimplex.asOrderHom x.2).monotone.functor
  have hF : ∀ d x l, isCofibrant k ((F d x).obj l) := fun d x l =>
    hT (squareVertices x.1.1 l) (stdSimplex.asOrderHom x.2 l)
      (x.1.2.imp (fun h => h l) fun h => h l)
  let H : (squareSpan.{u + 1} : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (Cofibrant k) :=
    { app := fun d => ↾fun x => (isCofibrant k).lift (F d x) (hF d x)
      naturality := fun _ _ _ => rfl }
  have h10 : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) := by decide
  have h01 : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) := by decide
  have hH₀ : ι₀ ≫ H ≫ ofNerve (Cofibrant k) = squareSpan.ι ≫ strictSquare S := by
    refine squareSpan_hom_ext ?_ ?_
    · refine congrArg ((ofNerve (Cofibrant k)).app _) (ComposableArrows.ext₁ rfl rfl ?_)
      ext1
      change (T.map (homOfLE h10)).app 0 ≫ (T.obj (1, 0)).map (𝟙 0) =
        𝟙 _ ≫ (S.map (homOfLE h10)).hom ≫ 𝟙 _
      rw [squareOf_first, squareOf_first, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    · refine congrArg ((ofNerve (Cofibrant k)).app _) (ComposableArrows.ext₁ rfl rfl ?_)
      ext1
      change (T.map (homOfLE h01)).app 0 ≫ (T.obj (0, 1)).map (𝟙 0) =
        𝟙 _ ≫ (S.map (homOfLE h01)).hom ≫ 𝟙 _
      rw [squareOf_second, squareOf_second, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
  have hH₁ : ι₁ ≫ H ≫ ofNerve (Cofibrant k) = squareSpan.ι ≫ z := by
    refine squareSpan_hom_ext ?_ ?_
    · refine Eq.trans (congrArg ((ofNerve (Cofibrant k)).app _) ?_) hf₁.symm
      refine ComposableArrows.ext₁ rfl rfl ?_
      ext1
      change (T.map (homOfLE h10)).app 1 ≫ (T.obj (1, 0)).map (𝟙 1) = 𝟙 _ ≫ f₁.hom ≫ 𝟙 _
      rw [squareOf_first, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    · refine Eq.trans (congrArg ((ofNerve (Cofibrant k)).app _) ?_) hf₀.symm
      refine ComposableArrows.ext₁ rfl rfl ?_
      ext1
      change (T.map (homOfLE h01)).app 1 ≫ (T.obj (0, 1)).map (𝟙 1) = 𝟙 _ ≫ f₀.hom ≫ 𝟙 _
      rw [squareOf_second, CategoryTheory.Functor.map_id, Category.id_comp, ← hir]
      rfl
  refine areNaturallyEquivalent_of_isPushoutSquare hz
    (isPushoutSquare_strictSquare_cofibrant S hS hiS) ?_
  refine AreNaturallyEquivalent.symm ⟨H ≫ ofNerve _, hH₀, hH₁, fun v => ?_⟩
  have key : ∀ (p : Fin 2 × Fin 2) (hp : p.1 = 0 ∨ p.2 = 0),
      InvertsEdge (ofNerve (Cofibrant k)) (ComposableArrows.mk₁
        (ObjectProperty.homMk ((T.obj p).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) :
          (⟨_, hT p 0 hp⟩ : Cofibrant k) ⟶ ⟨_, hT p 1 hp⟩)) := by
    rintro ⟨p, q⟩ hpq
    fin_cases p <;> fin_cases q
    all_goals first
      | exact invertsEdge_id a
      | exact invertsEdge_id c
      | exact (isInvertibleEdge_iff_edge _).2 hr
      | exact absurd hpq (by decide)
  have e : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ H ≫ ofNerve (Cofibrant k)) =
      (ofNerve (Cofibrant k)).app (op ⦋1⦌) (ComposableArrows.mk₁
        (ObjectProperty.homMk ((T.obj (squareVertices v.1 0)).map
          (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) :
            (⟨_, hT _ 0 (v.2.imp (fun h => h 0) fun h => h 0)⟩ : Cofibrant k) ⟶
              ⟨_, hT _ 1 (v.2.imp (fun h => h 0) fun h => h 0)⟩)) := by
    refine congrArg ((ofNerve (Cofibrant k)).app _) (ComposableArrows.ext₁ rfl rfl ?_)
    ext1
    change (T.map (homOfLE (le_refl (squareVertices v.1 0)))).app 0 ≫ _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    rw [show T.map (homOfLE (le_refl (squareVertices v.1 0))) = 𝟙 _ from T.map_id _,
      NatTrans.id_app, Category.id_comp]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  rw [e]
  exact key _ (v.2.imp (fun h => h 0) fun h => h 0)

end DerivedGeometry.SimplicialAlgebra

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

open SimplicialAlgebra

/-- **Every pushout square of animated algebras is naturally equivalent to the image of a strict
pushout of simplicial algebras along a map that is flat at every level.** -/
theorem exists_strictPushout_of_isPushoutSquare (k : Type u) [CommRing k]
    (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k)
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ S : Fin 2 × Fin 2 ⥤ SimplicialObject (CommAlgCat.{u} k),
      IsPushout (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide)))
        (S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) by decide)))
        (S.map (homOfLE (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) by decide)))
        (S.map (homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) by decide))) ∧
      (∀ n, ((S.map (homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1) by decide))).app
        n).hom.toRingHom.Flat) ∧
      AreNaturallyEquivalent z
        (squareNerveMap S ≫ animatedAlgebras.ofSimplicialAlgebraFunctor k) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_cofibrantNerve (k := k)
  obtain ⟨Φ, hΦ, hL⟩ := exists_cofibrant_equivalence k
  obtain ⟨-, -, G, hG₁, hG₂⟩ := id hΦ
  have hG : InfinityCat.IsEquivalence G :=
    ⟨inferInstance, inferInstance, Φ, hG₂.symm, hG₁.symm⟩
  obtain ⟨S, hS, hi, e⟩ := exists_strictPushout_cofibrant (z ≫ G) (hG.isPushoutSquare_comp hz)
  refine ⟨S ⋙ (isCofibrant k).ι, hS, fun n => flat_of_cofibrations hi n, ?_⟩
  have e₁ : AreNaturallyEquivalent z (z ≫ G ≫ Φ) := by
    have h := (hG₂.comp_left z).symm
    rwa [Category.comp_id] at h
  exact e₁.trans ((e.comp_right Φ).trans (hL.comp_left (squareNerveMap S)))

end DerivedGeometry
