import Canon.Lemmas.ComplementaryLemmas.TwoCategory.SquareValues

/-!
# Squares and homotopies

Homotopic maps of simplicial objects in simplicial sets induce homotopic maps on squares.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.TwoCategory

/-- Every edge of the walking equivalence is invertible. -/
theorem isInvertibleEdge_coherentIso (e : SSet.coherentIso.{u} _⦋1⦌) :
    SSet.coherentIso.IsInvertibleEdge e := by
  let F : WalkingIso.{u} ⥤ WalkingIso.{u} :=
    WalkingIso.fromIso (Codiscrete.iso (e.obj 0) (e.obj 1))
  exact ⟨(SSet.coherentIso.invStructHom.map (nerveMap F)).ofEq
    (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))⟩

/-- A pair of invertible edges is invertible. -/
theorem isInvertibleEdge_prod {A B : SSet.{u}} {a : A _⦋1⦌} {b : B _⦋1⦌}
    (ha : A.IsInvertibleEdge a) (hb : B.IsInvertibleEdge b) :
    (A ⊗ B : SSet.{u}).IsInvertibleEdge (a, b) := by
  obtain ⟨p⟩ := ha
  obtain ⟨q⟩ := hb
  exact ⟨{ inv := SSet.Edge.mk (p.inv.edge, q.inv.edge) (Prod.ext p.inv.src_eq q.inv.src_eq)
              (Prod.ext p.inv.tgt_eq q.inv.tgt_eq)
           homInvId := SSet.Edge.CompStruct.mk (p.homInvId.simplex, q.homInvId.simplex)
              (Prod.ext p.homInvId.d₂ q.homInvId.d₂) (Prod.ext p.homInvId.d₀ q.homInvId.d₀)
              (Prod.ext p.homInvId.d₁ q.homInvId.d₁)
           invHomId := SSet.Edge.CompStruct.mk (p.invHomId.simplex, q.invHomId.simplex)
              (Prod.ext p.invHomId.d₂ q.invHomId.d₂) (Prod.ext p.invHomId.d₀ q.invHomId.d₀)
              (Prod.ext p.invHomId.d₁ q.invHomId.d₁) }⟩

variable {S T : SimplicialObject SSet.{u}} (A : SimplicialObject SSet.{u})

/-- The value of a map of simplicial objects at the simplices of level `p`. -/
noncomputable abbrev innerValue (S : SimplicialObject SSet.{u}) (p : SimplexCategoryᵒᵖ) :
    A.obj p ⊗ SimplicialObject.strictMaps A S ⟶ S.obj p :=
  MonoidalClosed.uncurry (A := A.obj p) (X := S.obj p)
    (Enriched.FunctorCategory.enrichedHomπ SSet.{u} A S p)

theorem innerValue_map (S : SimplicialObject SSet.{u}) {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') :
    innerValue A S p ≫ S.map θ = (A.map θ ▷ _) ≫ innerValue A S p' := by
  have h := Enriched.FunctorCategory.enrichedHom_condition SSet.{u} A S θ
  rw [eHomWhiskerLeft_eq_ihom_map, ← pre_app_eq_eHomWhiskerRight] at h
  exact (MonoidalClosed.uncurry_natural_right (Enriched.FunctorCategory.enrichedHomπ SSet.{u} A S p)
    (S.map θ)).symm.trans ((congrArg MonoidalClosed.uncurry h).trans
      (MonoidalClosed.uncurry_pre_app _ _ _))

variable (H : S ⟶ T ⋙ ihom SSet.coherentIso.{u})

/-- A homotopy acts on the values of maps of simplicial objects. -/
noncomputable def homotopyValue (p : SimplexCategoryᵒᵖ) :
    A.obj p ⊗ (SSet.coherentIso.{u} ⊗ SimplicialObject.strictMaps A S) ⟶ T.obj p :=
  lift (snd _ _ ≫ fst _ _) ((A.obj p ◁ snd _ _) ≫ innerValue A S p) ≫
    MonoidalClosed.uncurry (H.app p)

theorem homotopyValue_map {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') :
    homotopyValue A H p ≫ T.map θ = (A.map θ ▷ _) ≫ homotopyValue A H p' := by
  have h : MonoidalClosed.uncurry (H.app p) ≫ T.map θ =
      (SSet.coherentIso.{u} ◁ S.map θ) ≫ MonoidalClosed.uncurry (H.app p') := by
    rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_left]
    exact congrArg MonoidalClosed.uncurry (H.naturality θ).symm
  rw [homotopyValue, homotopyValue, Category.assoc, h, lift_whiskerLeft_assoc, Category.assoc,
    innerValue_map, comp_lift_assoc, whiskerRight_snd_assoc, whisker_exchange_assoc]

theorem curry_homotopyValue_condition {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') :
    MonoidalClosed.curry (homotopyValue A H p) ≫ (ihom (A.obj p)).map (T.map θ) =
      MonoidalClosed.curry (homotopyValue A H p') ≫
        (MonoidalClosed.pre (A.map θ)).app (T.obj p') := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, homotopyValue_map]

/-- A homotopy acts on maps of simplicial objects. -/
noncomputable def homotopyInner :
    SSet.coherentIso.{u} ⊗ SimplicialObject.strictMaps A S ⟶
      SimplicialObject.strictMaps A T :=
  Limits.end_.lift (fun p => MonoidalClosed.curry (homotopyValue A H p)) fun p p' θ => by
    change _ ≫ eHomWhiskerLeft SSet.{u} _ (T.map θ) = _ ≫ eHomWhiskerRight SSet.{u} (A.map θ) _
    rw [eHomWhiskerLeft_eq_ihom_map, ← pre_app_eq_eHomWhiskerRight]
    exact curry_homotopyValue_condition A H θ

theorem homotopyInner_value (p : SimplexCategoryᵒᵖ) :
    (A.obj p ◁ homotopyInner A H) ≫ innerValue A T p = homotopyValue A H p := by
  have h : homotopyInner A H ≫ Enriched.FunctorCategory.enrichedHomπ SSet.{u} A T p =
      MonoidalClosed.curry (homotopyValue A H p) := Limits.end_.lift_π _ _ _
  exact (MonoidalClosed.uncurry_natural_left _ _).symm.trans
    ((congrArg MonoidalClosed.uncurry h).trans (MonoidalClosed.uncurry_curry _))

/-- A homotopy acts on the cores. -/
noncomputable def homotopyCore :
    SSet.coherentIso.{u} ⊗ ((SimplicialObject.strictMaps A S).isoCore : SSet.{u}) ⟶
      ((SimplicialObject.strictMaps A T).isoCore : SSet.{u}) :=
  SSet.Subcomplex.lift ((SSet.coherentIso.{u} ◁
    (SimplicialObject.strictMaps A S).isoCore.ι) ≫ homotopyInner A H) (by
      rintro U _ ⟨⟨j, σ, hσ⟩, rfl⟩ e
      refine ⟨trivial, ?_⟩
      obtain ⟨I⟩ := isInvertibleEdge_prod
        (isInvertibleEdge_coherentIso (SSet.coherentIso.map e.op j)) (hσ e).2
      exact ⟨(I.map (homotopyInner A H)).ofEq (ConcreteCategory.congr_hom
        ((homotopyInner A H).naturality e.op)
          ((j, σ) : SSet.coherentIso.{u}.obj U × (SimplicialObject.strictMaps A S).obj U))⟩)

section

variable {A} {A' : SimplicialObject SSet.{u}} (g : A' ⟶ A)

/-- Precomposition with a map of simplicial objects. -/
noncomputable def preInner (S : SimplicialObject SSet.{u}) :
    SimplicialObject.strictMaps A S ⟶ SimplicialObject.strictMaps A' S :=
  letI := Enriched.FunctorCategory.enrichedOrdinaryCategory (V := SSet.{u}) (C := SSet.{u})
    (J := SimplexCategoryᵒᵖ)
  eHomWhiskerRight SSet.{u} g S

theorem preInner_value (S : SimplicialObject SSet.{u}) (p : SimplexCategoryᵒᵖ) :
    (A'.obj p ◁ preInner g S) ≫ innerValue A' S p = (g.app p ▷ _) ≫ innerValue A S p := by
  have h := eHomWhiskerRight_π g S p
  rw [← pre_app_eq_eHomWhiskerRight] at h
  exact (MonoidalClosed.uncurry_natural_left _ _).symm.trans
    ((congrArg MonoidalClosed.uncurry h).trans (MonoidalClosed.uncurry_pre_app _ _ _))

theorem inner_hom_ext {K : SSet.{u}} {f f' : K ⟶ SimplicialObject.strictMaps A S}
    (h : ∀ p, (A.obj p ◁ f) ≫ innerValue A S p = (A.obj p ◁ f') ≫ innerValue A S p) : f = f' := by
  refine Limits.end_.hom_ext fun p => ?_
  refine MonoidalClosed.uncurry_injective (A := A.obj p) (X := S.obj p) ?_
  exact (MonoidalClosed.uncurry_natural_left _ _).trans
    ((h p).trans (MonoidalClosed.uncurry_natural_left _ _).symm)

theorem homotopyInner_naturality :
    (SSet.coherentIso.{u} ◁ preInner g S) ≫ homotopyInner A' H =
      homotopyInner A H ≫ preInner g T := by
  refine inner_hom_ext fun p => ?_
  rw [MonoidalCategory.whiskerLeft_comp_assoc, homotopyInner_value,
    MonoidalCategory.whiskerLeft_comp_assoc, preInner_value, whisker_exchange_assoc,
    homotopyInner_value, homotopyValue, homotopyValue, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, lift_fst, whiskerLeft_snd_assoc, whiskerLeft_fst,
      whiskerRight_snd_assoc]
  · rw [Category.assoc, lift_snd, Category.assoc, lift_snd,
      ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_snd,
      MonoidalCategory.whiskerLeft_comp_assoc, preInner_value, whisker_exchange_assoc]

end

/-- A homotopy acts on squares. -/
noncomputable def homotopySquare (d : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    SSet.coherentIso.{u} ⊗ (squares.obj S).obj d ⟶ (squares.obj T).obj d :=
  homotopyCore (gray.obj (d.1.unop, d.2.unop)) H

theorem homotopySquare_naturality {d d' : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (f : d ⟶ d') :
    (SSet.coherentIso.{u} ◁ (squares.obj S).map f) ≫ homotopySquare H d' =
      homotopySquare H d ≫ (squares.obj T).map f := by
  refine (cancel_mono (SimplicialObject.strictMaps
    (gray.obj (d'.1.unop, d'.2.unop)) T).isoCore.ι).1 ?_
  have h := homotopyInner_naturality H (gray.map (X := (d'.1.unop, d'.2.unop))
    (Y := (d.1.unop, d.2.unop)) (f.1.unop, f.2.unop))
  exact congrArg ((SSet.coherentIso.{u} ◁ (SimplicialObject.strictMaps
    (gray.obj (d.1.unop, d.2.unop)) S).isoCore.ι) ≫ ·) h

/-- A homotopy of maps of simplicial objects gives a homotopy of maps on squares. -/
noncomputable def squaresHomotopy : squares.obj S ⟶ squares.obj T ⋙ ihom SSet.coherentIso.{u} where
  app d := MonoidalClosed.curry (homotopySquare H d)
  naturality d d' f := by
    apply MonoidalClosed.uncurry_injective
    refine (MonoidalClosed.uncurry_natural_left _ _).trans
      (Eq.trans ?_ (MonoidalClosed.uncurry_natural_right _ _).symm)
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry, homotopySquare_naturality]

/-- Postcomposition with a map of simplicial objects. -/
noncomputable def postInner (φ : S ⟶ T) :
    SimplicialObject.strictMaps A S ⟶ SimplicialObject.strictMaps A T :=
  letI := Enriched.FunctorCategory.enrichedOrdinaryCategory (V := SSet.{u}) (C := SSet.{u})
    (J := SimplexCategoryᵒᵖ)
  eHomWhiskerLeft SSet.{u} A φ

theorem postInner_value (φ : S ⟶ T) (p : SimplexCategoryᵒᵖ) :
    (A.obj p ◁ postInner A φ) ≫ innerValue A T p = innerValue A S p ≫ φ.app p := by
  have h := eHomWhiskerLeft_π A φ p
  rw [eHomWhiskerLeft_eq_ihom_map] at h
  exact (MonoidalClosed.uncurry_natural_left _ _).symm.trans
    ((congrArg MonoidalClosed.uncurry h).trans (MonoidalClosed.uncurry_natural_right _ _))

variable {φ : S ⟶ T} {j : SSet.coherentIso.{u} _⦋0⦌}
  (h : ∀ p, H.app p ≫ SSet.evalAt (T.obj p) j = φ.app p)

include h in
theorem lift_homotopyInner :
    lift (SSet.const j) (𝟙 _) ≫ homotopyInner A H = postInner A φ := by
  refine inner_hom_ext fun p => ?_
  have h' : lift (SSet.const j) (𝟙 _) ≫ MonoidalClosed.uncurry (H.app p) = φ.app p := by
    rw [← curry_evalAt, MonoidalClosed.curry_uncurry]
    exact h p
  rw [MonoidalCategory.whiskerLeft_comp_assoc, homotopyInner_value, postInner_value, ← h',
    homotopyValue, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, Category.comp_id,
      ← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]

include h in
/-- The ends of the homotopy on squares. -/
theorem squaresHomotopy_evalAt (d : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    (squaresHomotopy H).app d ≫ SSet.evalAt ((squares.obj T).obj d) j = (squares.map φ).app d := by
  refine (curry_evalAt (homotopySquare H d) j).trans ?_
  refine (cancel_mono (SimplicialObject.strictMaps
    (gray.obj (d.1.unop, d.2.unop)) T).isoCore.ι).1 ?_
  exact congrArg ((SimplicialObject.strictMaps
    (gray.obj (d.1.unop, d.2.unop)) S).isoCore.ι ≫ ·)
      (lift_homotopyInner (gray.obj (d.1.unop, d.2.unop)) H h)

/-- Homotopic maps of simplicial objects induce homotopic maps on squares. -/
theorem Homotopic.squares {φ ψ : S ⟶ T} (h : Homotopic (J := SimplexCategoryᵒᵖ) φ ψ) :
    Homotopic (squares.map φ) (squares.map ψ) := by
  induction h with
  | rel φ ψ h =>
    obtain ⟨H, hH⟩ := h
    exact .rel _ _ ⟨squaresHomotopy H, fun d => ⟨squaresHomotopy_evalAt H (fun p => (hH p).1) d,
      squaresHomotopy_evalAt H (fun p => (hH p).2) d⟩⟩
  | refl φ => exact .refl _
  | symm φ ψ _ h => exact .symm _ _ h
  | trans φ ψ χ _ _ h h' => exact .trans _ _ _ h h'

end ComplementaryLemmas.TwoCategory
