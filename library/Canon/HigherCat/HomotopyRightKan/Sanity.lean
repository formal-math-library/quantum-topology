import Canon.HigherCat.HomotopyPullback.Sanity
import Canon.HigherCat.HomotopyRightKan
import Canon.HigherCat.HomotopyRightKan.Witnesses.Criterion
import Canon.Lemmas.HigherCat.CoherentReindexEval
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.FurtherNotions.HomotopyLimit.Cospan

/-!
# Tests of homotopy right Kan extensions

Along an identity the homotopy right Kan extensions are the weak equivalences, along a fully
faithful functor they restrict to weakly equivalent values, and along the functor out of the empty
category they are the diagrams of contractible values, the homotopy limit of the empty diagram.

The homotopy limits of cospans are the homotopy pullbacks: fibre products along Kan fibrations,
products, spaces of paths.  The limit of a cospan of Kan complexes need not be its homotopy limit.
-/

namespace HigherCat.HomotopyRightKan.Sanity

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- The identity is universal in a representable presheaf. -/
def representableElement (d : D) : UniversalElement (yoneda.obj d) (op d) where
  elt := 𝟙 d
  arrow p := p.op
  map_arrow p := Category.comp_id p
  arrow_map g := congrArg Quiver.Hom.op (Category.comp_id g.unop)

/-- Along a fully faithful functor the identity stays universal in the restricted presheaf. -/
def restrictedElement {f : C ⥤ D} (hf : f.FullyFaithful) (c : C) :
    UniversalElement (f.op ⋙ yoneda.obj (f.obj c)) (op c) where
  elt := 𝟙 (f.obj c)
  arrow {c'} p := (hf.preimage (X := c'.unop) (Y := c) p).op
  map_arrow p := (Category.comp_id _).trans (hf.map_preimage p)
  arrow_map g := congrArg Quiver.Hom.op
    ((congrArg hf.preimage (Category.comp_id (f.map g.unop))).trans (hf.preimage_map g.unop))

/-- At a value of a fully faithful functor the defining map is `η` there, up to the coherent
Yoneda lemma. -/
theorem isWeakEquivalence_defining_iff {f : C ⥤ D} (hf : f.FullyFaithful)
    {G : Dᵒᵖ ⥤ SSet.{0}} {F : Cᵒᵖ ⥤ SSet.{0}} (η : f.op ⋙ G ⟶ F) (c : C) :
    IsWeakEquivalence (coherentNat.reindex f.op
        (yoneda.obj (f.obj c) ⋙ SimplicialObject.const Type) G ≫ coherentNat.postcomp _ η) ↔
      IsWeakEquivalence (η.app (op c)) := by
  have hD := (representableElement (f.obj c)).isWeakEquivalence_evalAt G
  have hC := (restrictedElement hf c).isWeakEquivalence_evalAt F
  have e : (coherentNat.reindex f.op (yoneda.obj (f.obj c) ⋙ discrete) G ≫
        coherentNat.postcomp _ η) ≫
        coherentNat.evalAt (F := (f.op ⋙ yoneda.obj (f.obj c)) ⋙ discrete) (op c)
          (restrictedElement hf c).elt =
      coherentNat.evalAt (F := yoneda.obj (f.obj c) ⋙ discrete) (op (f.obj c))
        (representableElement (f.obj c)).elt ≫ η.app (op c) := by
    rw [Category.assoc]
    erw [coherentNat.postcomp_evalAt]
    rw [← Category.assoc]
    erw [coherentNat.reindex_evalAt]
    rfl
  constructor
  · intro h
    refine hD.of_comp_left ?_
    rw [← e]
    exact h.comp hC
  · intro h
    refine hC.of_comp_right ?_
    rw [e]
    exact hD.comp h

/-- A homotopy right Kan extension along a fully faithful functor extends: its restriction is
weakly equivalent to the diagram. -/
theorem isWeakEquivalence_of_fullyFaithful {f : C ⥤ D} (hf : f.FullyFaithful)
    {G : Dᵒᵖ ⥤ SSet.{0}} {F : Cᵒᵖ ⥤ SSet.{0}} (hF : ∀ c, SSet.KanComplex (F.obj c))
    {η : f.op ⋙ G ⟶ F} (h : IsHomotopyRightKanExtension f η) (c : C) :
    IsWeakEquivalence (η.app (op c)) :=
  (isWeakEquivalence_defining_iff hf η c).1 ((isHomotopyRightKanExtension_iff hF η).1 h _)

/-- Along the identity, exhibiting a homotopy right Kan extension is being a weak equivalence. -/
theorem identity_iff {G F : Cᵒᵖ ⥤ SSet.{0}} (hF : ∀ c, SSet.KanComplex (F.obj c))
    (η : (𝟭 C).op ⋙ G ⟶ F) :
    IsHomotopyRightKanExtension (𝟭 C) η ↔ ∀ c, IsWeakEquivalence (η.app c) := by
  refine ⟨fun h c => isWeakEquivalence_of_fullyFaithful (.id C) hF h c.unop,
    fun h => (isHomotopyRightKanExtension_iff hF η).2 fun d => ?_⟩
  exact (isWeakEquivalence_defining_iff (.id C) η d).2 (h (op d))

/-- The source's independence of the replacement: composing with a weak equivalence of diagrams
of Kan complexes changes nothing. -/
theorem comp_iff {f : C ⥤ D} {G : Dᵒᵖ ⥤ SSet.{0}} {F F₁ : Cᵒᵖ ⥤ SSet.{0}}
    (hF : ∀ c, SSet.KanComplex (F.obj c)) (hF₁ : ∀ c, SSet.KanComplex (F₁.obj c))
    (η : f.op ⋙ G ⟶ F) (v : F ⟶ F₁) (hv : ∀ c, IsWeakEquivalence (v.app c)) :
    IsHomotopyRightKanExtension f (η ≫ v) ↔ IsHomotopyRightKanExtension f η := by
  rw [isHomotopyRightKanExtension_iff hF₁, isHomotopyRightKanExtension_iff hF]
  refine forall_congr' fun d => ?_
  rw [coherentNat.postcomp_comp, ← Category.assoc]
  have hp := coherentNat.isWeakEquivalence_postcomp_of_levelwise
    (f.op ⋙ yoneda.obj d ⋙ SimplicialObject.const Type) hv hF hF₁
  exact ⟨fun h => hp.of_comp_right h, fun h => h.comp hp⟩

/-- Independence of the replacement for every diagram: composing with a levelwise weak equivalence
changes nothing. -/
theorem comp_iff_of_isWeakEquivalence {f : C ⥤ D} {G : Dᵒᵖ ⥤ SSet.{0}} {F F₁ : Cᵒᵖ ⥤ SSet.{0}}
    (η : f.op ⋙ G ⟶ F) (v : F ⟶ F₁) (hv : ∀ c, IsWeakEquivalence (v.app c)) :
    IsHomotopyRightKanExtension f (η ≫ v) ↔ IsHomotopyRightKanExtension f η := by
  let u (F : Cᵒᵖ ⥤ SSet.{0}) : F ⟶ F ⋙ kanReplacement := Functor.whiskerLeft F kanReplacementUnit
  have hu F c : IsWeakEquivalence ((u F).app c) := isWeakEquivalence_kanReplacementUnit_app _
  have hK (F : Cᵒᵖ ⥤ SSet.{0}) c : SSet.KanComplex ((F ⋙ kanReplacement).obj c) :=
    kanComplex_kanReplacement_obj _
  have hn {F F₁ : Cᵒᵖ ⥤ SSet.{0}} (v : F ⟶ F₁) :
      v ≫ u F₁ = u F ≫ Functor.whiskerRight v kanReplacement := by
    ext1; ext1 c
    exact kanReplacementUnit.naturality (v.app c)
  have hR {F F₁ : Cᵒᵖ ⥤ SSet.{0}} {v : F ⟶ F₁} (hv : ∀ c, IsWeakEquivalence (v.app c)) c :
      IsWeakEquivalence ((Functor.whiskerRight v kanReplacement).app c) := by
    refine (hu F c).of_comp_left ?_
    have := congr_app (hn v) c
    rw [NatTrans.comp_app, NatTrans.comp_app] at this
    rw [← this]
    exact (hv c).comp (hu F₁ c)
  have key {F : Cᵒᵖ ⥤ SSet.{0}} (η : f.op ⋙ G ⟶ F) :
      IsHomotopyRightKanExtension f (η ≫ u F) ↔ IsHomotopyRightKanExtension f η := by
    refine ⟨fun ⟨F', w, hF', hw, h⟩ => ⟨F', u F ≫ w, hF', fun c => ?_, ?_⟩,
      fun ⟨F', w, hF', hw, h⟩ => ?_⟩
    · exact (hu F c).comp (hw c)
    · simpa only [Category.assoc] using h
    · rw [← comp_iff (hK F) (hK F') _ _ (hR hw), Category.assoc, ← hn, ← Category.assoc,
        comp_iff hF' (hK F') _ _ (hu F')]
      exact (isHomotopyRightKanExtension_iff hF' _).2 h
  rw [← key, ← key η, Category.assoc, hn, ← Category.assoc, comp_iff (hK F) (hK F₁) _ _ (hR hv)]

/-- The source's remark on the replacement: what one of them shows, every other one shows too. -/
theorem iff_forall {f : C ⥤ D} {G : Dᵒᵖ ⥤ SSet.{0}} {F : Cᵒᵖ ⥤ SSet.{0}} (η : f.op ⋙ G ⟶ F) :
    IsHomotopyRightKanExtension f η ↔ ∀ (F' : Cᵒᵖ ⥤ SSet.{0}) (w : F ⟶ F'),
      (∀ c, SSet.KanComplex (F'.obj c)) → (∀ c, IsWeakEquivalence (w.app c)) →
        ∀ d : D, IsWeakEquivalence
          (coherentNat.reindex f.op (yoneda.obj d ⋙ SimplicialObject.const Type) G ≫
            coherentNat.postcomp _ (η ≫ w)) :=
  ⟨fun h _ w hF' hw => (isHomotopyRightKanExtension_iff hF' _).1
      ((comp_iff_of_isWeakEquivalence η w hw).2 h),
    fun h => ⟨F ⋙ kanReplacement, Functor.whiskerLeft F kanReplacementUnit,
      fun _ => kanComplex_kanReplacement_obj _,
      fun _ => isWeakEquivalence_kanReplacementUnit_app _,
      h _ _ (fun _ => kanComplex_kanReplacement_obj _)
        fun _ => isWeakEquivalence_kanReplacementUnit_app _⟩⟩

/-- One of two points is no homotopy right Kan extension of both along the identity. -/
theorem not_onePoint :
    ¬ IsHomotopyRightKanExtension (𝟭 (Discrete PUnit.{1}))
      (G := (Functor.const _).obj (discrete.obj PUnit))
      (F := (Functor.const _).obj (discrete.obj Bool))
      { app := fun _ => discrete.map (↾fun _ => true) } := fun h => by
  have hb := (isWeakEquivalence_discrete_map_iff _).1
    ((identity_iff (fun _ => discrete_kanComplex Bool) _).1 h (op ⟨PUnit.unit⟩))
  obtain ⟨_, hx⟩ := hb.2 false
  exact Bool.false_ne_true hx.symm

/-- The functor from the empty category to the point. -/
def fromEmpty : Discrete Empty ⥤ Discrete PUnit.{1} :=
  Discrete.functor fun e => e.elim

/-- There is a single homotopy coherent transformation between diagrams on the empty category. -/
theorem isIso_toUnit_empty (P F : (Discrete Empty)ᵒᵖ ⥤ SSet.{0}) :
    IsIso (toUnit (coherentNat P F)) := by
  have : ∀ n, IsIso ((toUnit (coherentNat P F)).app n) := fun n => by
    refine (isIso_iff_bijective _).2 ⟨fun φ ψ _ => Subtype.ext (funext fun m => funext fun σ =>
      (σ.obj 0).unop.as.elim), fun x => ⟨⟨fun m σ => (σ.obj 0).unop.as.elim,
      fun k m θ σ => (σ.obj 0).unop.as.elim⟩, ?_⟩⟩
    rfl
  exact NatIso.isIso_of_isIso_app _

/-- The homotopy right Kan extensions of the empty diagram are the contractible values: the
homotopy limit of the empty diagram is a point. -/
theorem empty_iff (G : (Discrete PUnit.{1})ᵒᵖ ⥤ SSet.{0}) :
    IsHomotopyRightKanExtension fromEmpty (𝟙 (fromEmpty.op ⋙ G)) ↔
      IsWeakEquivalence (toUnit (G.obj (op ⟨PUnit.unit⟩))) := by
  have hK : ∀ c, SSet.KanComplex ((fromEmpty.op ⋙ G).obj c) := fun c => c.unop.as.elim
  rw [isHomotopyRightKanExtension_iff hK]
  have hev : ∀ d, IsWeakEquivalence (coherentNat.evalAt (F := yoneda.obj d ⋙ discrete) (G := G)
      (op d) (representableElement d).elt) := fun d =>
    (representableElement d).isWeakEquivalence_evalAt G
  have key : ∀ d, (coherentNat.reindex fromEmpty.op
        (yoneda.obj d ⋙ SimplicialObject.const Type) G ≫
        coherentNat.postcomp _ (𝟙 (fromEmpty.op ⋙ G))) ≫ toUnit _ =
      coherentNat.evalAt (F := yoneda.obj d ⋙ discrete) (G := G) (op d)
        (representableElement d).elt ≫ toUnit _ := fun d => toUnit_unique _ _
  have hu : ∀ P F : (Discrete Empty)ᵒᵖ ⥤ SSet.{0},
      IsWeakEquivalence (toUnit (coherentNat P F)) := fun P F =>
    haveI := isIso_toUnit_empty P F
    isWeakEquivalence_of_isIso _
  constructor
  · intro h
    refine (hev _).of_comp_left ?_
    rw [← key]
    exact (h ⟨PUnit.unit⟩).comp (hu _ _)
  · rintro h ⟨⟨⟩⟩
    refine (hu _ _).of_comp_right ?_
    rw [key]
    exact (hev _).comp h

/-- Two points are not the homotopy limit of the empty diagram. -/
theorem not_twoPoints_empty :
    ¬ IsHomotopyRightKanExtension fromEmpty
      (𝟙 (fromEmpty.op ⋙ (Functor.const _).obj (discrete.obj Bool))) := fun h => by
  have h' := ((empty_iff _).1 h).bijective_mapπ₀.1
  have e : SSet.π₀.mk (X := discrete.obj Bool) false = SSet.π₀.mk true := h' (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk rfl)
  exact Bool.false_ne_true (congrArg (discreteHomEquiv (𝟙 (discrete.obj Bool))) e)

section Cospans

open Limits HomotopicalAlgebra SSet.modelCategoryQuillen

variable {W X Y Z : SSet.{0}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The cone over the cospan of `f` and `g` that a commuting square is. -/
def squareCone (w : a ≫ f = b ≫ g) :
    (Functor.star.{0} WalkingSpan).op ⋙ (Functor.const _).obj W ⟶
      walkingSpanOpEquiv.functor ⋙ cospan f g :=
  Functor.whiskerLeft walkingSpanOpEquiv.functor (PullbackCone.mk a b w).π

/-- The homotopy limits of cospans are the homotopy pullbacks. -/
theorem squareCone_iff (w : a ≫ f = b ≫ g) :
    IsHomotopyRightKanExtension (Functor.star.{0} WalkingSpan) (squareCone w) ↔
      IsHomotopyPullback a b f g :=
  FurtherNotions.Cospan.isHomotopyRightKanExtension_star_iff (squareCone w)

/-- The fibre product of Kan complexes along a Kan fibration is a homotopy limit. -/
theorem squareCone_of_fibration [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    [Fibration g] (h : IsPullback a b f g) :
    IsHomotopyRightKanExtension (Functor.star.{0} WalkingSpan) (squareCone h.w) :=
  (squareCone_iff h.w).2 (isHomotopyPullback_of_isPullback_of_fibration h)

/-- The homotopy limit of two simplicial sets over the point is their product. -/
theorem squareCone_fst_snd (X Y : SSet.{0}) :
    IsHomotopyRightKanExtension (Functor.star.{0} WalkingSpan)
      (squareCone (a := fst X Y) (b := snd X Y) (f := terminal.from X) (g := terminal.from Y)
        (terminal.hom_ext _ _)) :=
  (squareCone_iff _).2 (isHomotopyPullback_fst_snd X Y)

/-- The paths between two points of a Kan complex are the homotopy limit of the points and the free
paths over the pairs of points. -/
theorem squareCone_paths (Z : SSet.{0}) [SSet.KanComplex Z] (x y : Z _⦋0⦌) :
    IsHomotopyRightKanExtension (Functor.star.{0} WalkingSpan) (squareCone (pullback.condition
      (f := (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ Z ⊗ Z))
      (g := lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)))) := by
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have := fibration_lift_pathSpace_ev Z
  have : SSet.KanComplex (Z ⊗ Z) := kanComplex_tensor Z Z
  have : SSet.KanComplex (pathSpace Z) := inferInstance
  exact squareCone_of_fibration (IsPullback.of_hasPullback _ _)

/-- No cone over the two points of the nerve of the groupoid with two objects and one arrow between
any two is their homotopy limit, not even the limit, which is empty. -/
theorem not_squareCone_codiscrete {W : SSet.{0}} {a b : W ⟶ Δ[0]}
    (w : a ≫ SSet.const (nerveEquiv.symm (Codiscrete.mk true)) =
      b ≫ SSet.const (Y := nerve (Codiscrete Bool)) (nerveEquiv.symm (Codiscrete.mk false))) :
    ¬ IsHomotopyRightKanExtension (Functor.star.{0} WalkingSpan) (squareCone w) := by
  have := kanComplex_nerve_codiscrete Bool
  exact FurtherNotions.Cospan.not_isHomotopyRightKanExtension_of_ne
    (fun h => absurd (congrArg Codiscrete.as (nerveEquiv.symm.injective h)) (by decide))
    (nerve.edgeMk (x := Codiscrete.mk true) (y := Codiscrete.mk false) ⟨⟩) (squareCone w)

end Cospans

end

end HigherCat.HomotopyRightKan.Sanity
