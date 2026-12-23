import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ColourCover
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.EndArcs
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.HomotopicLift

/-!
# The ends of the cap are a point of each sign

The two ends of the upper elbow lie in the components of the positive and the negative point with
colours in the two half planes.  These are contractible and disjoint, so for symmetric monoidal
complete targets with duals maps out of the bordisms with those colours are the pairs of objects
at the two ends.

## Main results

* `CobordismLow.Slices.isHomotopic_precomp_elementMap`: vertices of one component restrict
  homotopically.
* `CobordismLow.Slices.isWeakEquivalence_precomp_labels`: a vertex with two labels is as good as
  the pair of its labels.
* `CobordismLow.Slices.isWeakEquivalence_precomp_fieldPointAt_pair`: colours in two disjoint
  contractible pieces give pairs of objects at points of the two signs.
* `CobordismLow.Slices.isWeakEquivalence_precomp_capEnds`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  HigherBord Canon.Bordism Set
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLow.Slices

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

section Homotopy

variable {N : ℕ} {F : Local.Diagram N} {d : Local.Index N}

/-- An edge between two vertices, as a homotopy of the maps out of the corepresented diagram. -/
def elementHomotopy (e : (F.obj d) _⦋1⦌) :
    Local.corep d ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ F where
  app j :=
    { app := fun l ↦ ↾fun z ↦ (F.map z.1).app l ((SSet.yonedaEquiv.symm e).app l z.2)
      naturality := fun l l' g ↦ by
        ext z
        refine Eq.trans ?_ (NatTrans.naturality_apply (F.map z.1) g _)
        exact congrArg ((F.map z.1).app l') (NatTrans.naturality_apply (SSet.yonedaEquiv.symm e) g
          z.2) }
  naturality j j' f := by
    ext l z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp z.1 f) l) _

/-- The homotopy starts and ends at the maps of the two vertices. -/
theorem ι_elementHomotopy {x y : (F.obj d) _⦋0⦌} (e : SSet.Edge x y) :
    (∀ j, SSet.ι₀ ≫ (elementHomotopy e.edge).app j = (elementMap x).app j) ∧
      ∀ j, SSet.ι₁ ≫ (elementHomotopy e.edge).app j = (elementMap y).app j := by
  constructor <;> intro j <;> ext l f
  · refine congrArg ((F.map f).app l) ?_
    refine Eq.trans ?_ (congrArg ((F.obj d).map (SimplexCategory.const l.unop ⦋0⦌ 0).op) e.src_eq)
    show (F.obj d).map _ e.edge = _
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun g ↦ (F.obj d).map g e.edge) (congrArg Quiver.Hom.op (by
      ext i
      rfl))
  · refine congrArg ((F.map f).app l) ?_
    refine Eq.trans ?_ (congrArg ((F.obj d).map (SimplexCategory.const l.unop ⦋0⦌ 0).op) e.tgt_eq)
    show (F.obj d).map _ e.edge = _
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun g ↦ (F.obj d).map g e.edge) (congrArg Quiver.Hom.op (by
      ext i
      rfl))

/-- **Vertices of one component restrict homotopically.** -/
theorem isHomotopic_precomp_elementMap {x y : (F.obj d) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) (Z : Local.Diagram N) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (elementMap x) Z)
      (Canon.mapSpace.precomp (elementMap y) Z) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b e =>
    obtain ⟨e⟩ := e
    obtain ⟨h₀, h₁⟩ := ι_elementHomotopy e
    exact .of_homotopy _ (Canon.mapSpace.ι₀_precompHomotopy h₀ Z)
      (Canon.mapSpace.ι₁_precompHomotopy h₁ Z)
  | refl a => exact .of_eq rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

end Homotopy

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Adding the point without labels is local. -/
theorem isLocal_coprod_inl (A : Local.Diagram 1) :
    Local.IsLocal
      (coprod.inl : A ⟶ A ⨿ Local.corep (DimensionOne.Index.mk 0 0)) :=
  Local.isLocal_iff.2 fun C hC ↦ by
    let B := Local.corep (DimensionOne.Index.mk 0 0)
    let G := Local.model C
    let O := (Local.Sub.empty B).toDiagram
    have := Local.isIso_terminalFrom_mapSpace (X := O) (fun _ _ ↦ ⟨fun x ↦ x.2⟩) G
    have hB : Canon.IsWeakEquivalence (toUnit (Canon.mapSpace B G)) := by
      have h := (Local.isLocal_empty_corep fun _ ↦ ⦋0⦌).isWeakEquivalence hC
      have : IsIso (toUnit (Canon.mapSpace O G)) := by
        rw [show toUnit (Canon.mapSpace O G) = terminal.from _ ≫ toUnit _ from toUnit_unique _ _]
        have : IsIso (toUnit (⊤_ SSet.{0})) :=
          ⟨terminal.from _, terminal.hom_ext _ _, toUnit_unique _ _⟩
        infer_instance
      exact toUnit_unique (Canon.mapSpace.precomp (Local.Sub.empty B).ι G ≫ toUnit _)
        (toUnit (Canon.mapSpace B G)) ▸ h.comp (Canon.IsWeakEquivalence.of_isIso _)
    have hiso := DimensionOne.isIso_lift_precomp_coprod A B G
    have e : Canon.mapSpace.precomp (coprod.inl : A ⟶ A ⨿ B) G =
        CartesianMonoidalCategory.lift (Canon.mapSpace.precomp (coprod.inl : A ⟶ A ⨿ B) G)
          (Canon.mapSpace.precomp (coprod.inr : B ⟶ A ⨿ B) G) ≫
          (𝟙 _ ⊗ₘ toUnit (Canon.mapSpace B G)) ≫ fst _ _ := by
      rw [tensorHom_fst, Category.comp_id, CartesianMonoidalCategory.lift_fst]
    have : IsIso (fst (Canon.mapSpace A G) (𝟙_ SSet.{0})) :=
      ⟨CartesianMonoidalCategory.lift (𝟙 _) (toUnit _), CartesianMonoidalCategory.hom_ext _ _
        (by simp) (toUnit_unique _ _), CartesianMonoidalCategory.lift_fst _ _⟩
    rw [e]
    exact (Canon.IsWeakEquivalence.of_isIso _).comp
      (((Canon.IsWeakEquivalence.id _).tensorHom hB).comp (Canon.IsWeakEquivalence.of_isIso _))

/-- The point in two directions goes to a vertex as the point in one direction does. -/
theorem pointCurves_elementMap {F : Local.Diagram 1} (x : (F.obj (objectIndex 1)) _⦋0⦌) :
    pointCurves ≫ Functor.whiskerLeft forgetLast (elementMap x) =
      elementMap (F := forgetLast ⋙ F) (d := objectIndex 2) x := by
  refine (Local.elementMap_comp (F := forgetLast ⋙ Local.corep (objectIndex 1))
    (d := objectIndex 2) (𝟙 (objectIndex 1)) _).trans ?_
  exact congrArg (elementMap (F := forgetLast ⋙ F) (d := objectIndex 2)) (elementMap_app_id x)

/-- Maps out of two summands read in two directions are the pairs of maps out of each. -/
theorem isIso_lift_precomp_two {A : Local.Diagram 2} (X : Fin 2 → Local.Diagram 1)
    (f : ∀ i, A ⟶ forgetLast ⋙ X i) (hf : ∀ i, IsIso (f i)) (G : Local.Diagram 2) :
    IsIso (CartesianMonoidalCategory.lift
      (Canon.mapSpace.precomp
        (f 0 ≫ Functor.whiskerLeft forgetLast (Local.sigmaι (X := X) 0)) G)
      (Canon.mapSpace.precomp
        (f 1 ≫ Functor.whiskerLeft forgetLast (Local.sigmaι (X := X) 1)) G)) := by
  let Y : Fin 2 → Local.Diagram 2 := fun i ↦ forgetLast ⋙ X i
  let P := fun i ↦ Canon.mapSpace (Y i) G
  have := Local.isIso_mapSpace_sigma Y G
  let split : (∏ᶜ P) ⟶ P 0 ⊗ P 1 := CartesianMonoidalCategory.lift (Pi.π P 0) (Pi.π P 1)
  have : IsIso split := by
    refine ⟨Pi.lift (Fin.cases (fst _ _)
      fun i : Fin 1 ↦ (Fin.cases (snd _ _) (fun j ↦ j.elim0) i : P 0 ⊗ P 1 ⟶ P i.succ)),
      Pi.hom_ext _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩), CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    all_goals
      simp [split]
      try rfl
  have : ∀ i, IsIso (Canon.mapSpace.precomp (f i) G) := fun i ↦
    ⟨Canon.mapSpace.precomp (inv (f i)) G,
      by rw [← Canon.mapSpace.precomp_comp, IsIso.inv_hom_id, Canon.mapSpace.precomp_id],
      by rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]⟩
  have e : CartesianMonoidalCategory.lift
      (Canon.mapSpace.precomp
        (f 0 ≫ Functor.whiskerLeft forgetLast (Local.sigmaι (X := X) 0)) G)
      (Canon.mapSpace.precomp
        (f 1 ≫ Functor.whiskerLeft forgetLast (Local.sigmaι (X := X) 1)) G) =
      (Pi.lift fun i ↦ Canon.mapSpace.precomp (Local.sigmaι (X := Y) i) G) ≫ split ≫
        (Canon.mapSpace.precomp (f 0) G ⊗ₘ Canon.mapSpace.precomp (f 1) G) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (CartesianMonoidalCategory.lift_fst _ _).trans
        ((Canon.mapSpace.precomp_comp _ _ _).trans ?_)
      simp only [split]
      exact congrArg (· ≫ Canon.mapSpace.precomp (f 0) G)
        (Pi.lift_π (fun i ↦ Canon.mapSpace.precomp (Local.sigmaι (X := Y) i) G) 0).symm
    · refine (CartesianMonoidalCategory.lift_snd _ _).trans
        ((Canon.mapSpace.precomp_comp _ _ _).trans ?_)
      simp only [split]
      exact congrArg (· ≫ Canon.mapSpace.precomp (f 1) G)
        (Pi.lift_π (fun i ↦ Canon.mapSpace.precomp (Local.sigmaι (X := Y) i) G) 1).symm
  have : IsIso (split ≫
      (Canon.mapSpace.precomp (f 0) G ⊗ₘ Canon.mapSpace.precomp (f 1) G)) := inferInstance
  exact e.symm ▸ (IsIso.comp_isIso
    (f := Pi.lift fun i ↦ Canon.mapSpace.precomp (Local.sigmaι (X := Y) i) G))

/-- A label of a vertex with two labels. -/
abbrev labelVertex {F : Local.Diagram 1} (e : (F.obj (DimensionOne.Index.mk 2 0)) _⦋0⦌)
    (β : Fin 2) : ((forgetLast ⋙ F).obj (objectIndex 2)) _⦋0⦌ :=
  (F.map (DimensionOne.segalIndex 2 0 β)).app (op ⦋0⦌) e

/-- **A vertex with two labels restricts as the pair of its labels.** -/
theorem isWeakEquivalence_precomp_labels {F : Local.Diagram 1}
    (hC : IsSymmetricMonoidalComplete C) (e : (F.obj (DimensionOne.Index.mk 2 0)) _⦋0⦌)
    (h : Canon.IsWeakEquivalence (CartesianMonoidalCategory.lift
      (Canon.mapSpace.precomp (elementMap (labelVertex e 0)) (Local.model C))
      (Canon.mapSpace.precomp (elementMap (labelVertex e 1)) (Local.model C)))) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (elementMap e)) (Local.model C)) := by
  let G := Local.model C
  let parts : Fin 2 → Local.Diagram 1 := fun _ ↦ Local.corep (DimensionOne.Index.mk 1 0)
  let join : Local.sigmaDiagram parts ⟶ Local.corep (DimensionOne.Index.mk 2 0) :=
    Local.sigmaDesc fun β : Fin 2 ↦ Local.corepMap (DimensionOne.segalIndex 2 0 β)
  have hj : Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast join) G) :=
    isWeakEquivalence_precomp_forgetLast (Local.isLocal_sigmaDesc_segal 2 fun _ ↦ ⦋0⦌) hC
  refine (Canon.IsWeakEquivalence.comp_iff_left hj).1 ?_
  have key : Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (join ≫ elementMap e)) G =
      Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (elementMap e)) G ≫
        Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast join) G :=
    (congrArg (Canon.mapSpace.precomp · G) (Functor.whiskerLeft_comp forgetLast join
      (elementMap e))).trans (Canon.mapSpace.precomp_comp _ _ _)
  refine key ▸ ?_
  let k : ∀ β, Local.corep (objectIndex 2) ⟶ forgetLast ⋙ Local.sigmaDiagram parts :=
    fun β ↦ pointCurves ≫ Functor.whiskerLeft forgetLast (Local.sigmaι (X := parts) β)
  have : IsIso (CartesianMonoidalCategory.lift (Canon.mapSpace.precomp (k 0) G)
      (Canon.mapSpace.precomp (k 1) G)) :=
    isIso_lift_precomp_two parts (fun _ ↦ pointCurves) (fun _ ↦ isIso_pointCurves) G
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso
    (CartesianMonoidalCategory.lift (Canon.mapSpace.precomp (k 0) G)
      (Canon.mapSpace.precomp (k 1) G)))).1 ?_
  have he : ∀ β, k β ≫ Functor.whiskerLeft forgetLast (join ≫ elementMap e) =
      elementMap (labelVertex e β) := fun β ↦ by
    refine (Category.assoc _ _ _).trans ((congrArg (pointCurves ≫ ·)
      (Functor.whiskerLeft_comp forgetLast (Local.sigmaι (X := parts) β)
        (join ≫ elementMap e)).symm).trans ?_)
    refine (congrArg (fun f ↦ pointCurves ≫ Functor.whiskerLeft forgetLast f)
      ((Category.assoc _ _ _).symm.trans
        (corepMap_elementMap (DimensionOne.segalIndex 2 0 β) e))).trans ?_
    exact pointCurves_elementMap _
  rw [comp_lift, ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, he 0, he 1]
  exact h

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- **Colours in two disjoint contractible open pieces give pairs of objects at points of the two
signs**, for targets with duals. -/
theorem isWeakEquivalence_precomp_fieldPointAt_pair [T1Space X] [ContractibleSpace U]
    [ContractibleSpace V] (oU : IsOpen U) (oV : IsOpen V) (hUV : U ∪ V = univ)
    (hdis : Disjoint U V) (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) (u : U) (v : V) :
    Canon.IsWeakEquivalence (CartesianMonoidalCategory.lift
      (Canon.mapSpace.precomp (fieldPointAt (u : X)) (Local.model C))
      (Canon.mapSpace.precomp (negPointAt (v : X)) (Local.model C))) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hfib := Local.isInjectivelyFibrant_model hT
  have : IsEmpty (U ∩ V : Set X) := Set.isEmpty_coe_sort.2 (Set.disjoint_iff_inter_eq_empty.1 hdis)
  let G := Local.model C
  let a := Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (recolour (interLeft U V))) G
  let b := Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (recolour (interRight U V))) G
  let a' := Canon.mapSpace.precomp (colourMap (interLeft U V)) G
  let b' := Canon.mapSpace.precomp (colourMap (interRight U V)) G
  have wa : a ≫ Canon.mapSpace.precomp (toFields _) G =
      Canon.mapSpace.precomp (toFields _) G ≫ a' := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, toFields_natural]
  have wb : b ≫ Canon.mapSpace.precomp (toFields _) G =
      Canon.mapSpace.precomp (toFields _) G ≫ b' := by
    rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, toFields_natural]
  have hi : Function.Injective (interLeft U V) := fun x y h ↦
    Subtype.ext (congrArg (fun z : U ↦ (z : X)) h)
  have := fibration_precomp_recolour hfib hi
  have := fibration_precomp_colourMap hfib _ hi
  have := Local.kanComplex_mapSpace_model hT (colouredFields V)
  have := Local.kanComplex_mapSpace_model hT (colouredFields (U ∩ V : Set X))
  have := Local.kanComplex_mapSpace_model hT (colouredCurves V)
  have := Local.kanComplex_mapSpace_model hT (colouredCurves (U ∩ V : Set X))
  have hm := Canon.IsWeakEquivalence.pullback_map wa wb
    (isWeakEquivalence_precomp_toFields (X := U) hC)
    (isWeakEquivalence_precomp_toFields (X := V) hC)
    (isWeakEquivalence_precomp_toFields (X := (U ∩ V : Set X)) hC)
  let pairF : pullback a b ⟶ _ ⊗ _ :=
    CartesianMonoidalCategory.lift (pullback.fst a b) (pullback.snd a b)
  let pairC : pullback a' b' ⟶ _ ⊗ _ :=
    CartesianMonoidalCategory.lift (pullback.fst a' b') (pullback.snd a' b')
  have : IsIso pairC :=
    ⟨pullback.lift (fst _ _) (snd _ _) (subsingleton_hom_mapSpace_of_isEmpty _ _),
      pullback.hom_ext (by simp only [pairC, Category.assoc, pullback.lift_fst,
          CartesianMonoidalCategory.lift_fst, Category.id_comp])
        (by simp only [pairC, Category.assoc, pullback.lift_snd,
          CartesianMonoidalCategory.lift_snd, Category.id_comp]),
      CartesianMonoidalCategory.hom_ext _ _
        (by simp only [pairC, Category.assoc, CartesianMonoidalCategory.lift_fst,
          pullback.lift_fst, Category.id_comp])
        (by simp only [pairC, Category.assoc, CartesianMonoidalCategory.lift_snd,
          pullback.lift_snd, Category.id_comp])⟩
  have hpairF : Canon.IsWeakEquivalence pairF := by
    refine (Canon.IsWeakEquivalence.comp_iff_left
      ((isWeakEquivalence_precomp_toFields (X := U) hC).tensorHom
        (isWeakEquivalence_precomp_toFields (X := V) hC))).1 ?_
    have e : pairF ≫ (Canon.mapSpace.precomp (toFields U) G ⊗ₘ
        Canon.mapSpace.precomp (toFields V) G) =
        pullback.map a b a' b' _ _ _ wa wb ≫ pairC := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [pairF, pairC, Category.assoc, tensorHom_fst,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst_assoc,
          pullback.lift_fst]
      · simp only [pairF, pairC, Category.assoc, tensorHom_snd,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc,
          pullback.lift_snd]
    exact e ▸ hm.comp (Canon.IsWeakEquivalence.of_isIso pairC)
  have e : CartesianMonoidalCategory.lift
      (Canon.mapSpace.precomp (fieldPointAt (u : X)) G)
      (Canon.mapSpace.precomp (negPointAt (v : X)) G) =
    restrictFields U V G ≫ pairF ≫
      (Canon.mapSpace.precomp (fieldPointAt u) G ⊗ₘ Canon.mapSpace.precomp (negPointAt v) G) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [pairF, CartesianMonoidalCategory.lift_fst, Category.assoc, tensorHom_fst,
        CartesianMonoidalCategory.lift_fst_assoc, restrictFields, pullback.lift_fst_assoc, a, b]
      rw [← Canon.mapSpace.precomp_comp, fieldPointAt_recolour]
      rfl
    · simp only [pairF, CartesianMonoidalCategory.lift_snd, Category.assoc, tensorHom_snd,
        CartesianMonoidalCategory.lift_snd_assoc, restrictFields, pullback.lift_snd_assoc, a, b]
      rw [← Canon.mapSpace.precomp_comp, negPointAt_recolour]
      rfl
  rw [e]
  exact (isWeakEquivalence_restrictFields U V hC oU oV hUV).comp
    (hpairF.comp ((isWeakEquivalence_precomp_fieldPointAt hC hD u).tensorHom
      (isWeakEquivalence_precomp_negPointAt hC hD v)))

/-- The colours of one side. -/
def sideHalf (β : Fin 2) : Set SideDirections := {x | 0 < poleSign β * x.1.1 1}

/-- The colours of one side are open. -/
theorem isOpen_sideHalf (β : Fin 2) : IsOpen (sideHalf β) :=
  isOpen_lt continuous_const (continuous_const.mul
    ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_subtype_val)))

/-- The colours of one side are contractible. -/
theorem contractibleSpace_sideHalf (β : Fin 2) : ContractibleSpace (sideHalf β) := by
  let s : Set (Fin 2 → ℝ) := {b | 0 < poleSign β * b 1}
  have hs : Convex ℝ s :=
    convex_halfSpace_gt ((poleSign β • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).isLinear)
      0
  have : ContractibleSpace s := hs.contractibleSpace
    ⟨![0, poleSign β], show 0 < poleSign β * poleSign β by rw [poleSign_mul_self]; exact one_pos⟩
  have hmem : ∀ b : s, b.1 1 ≠ 0 := fun b h ↦ by
    have hb : 0 < poleSign β * b.1 1 := b.2
    simp [h] at hb
  let E : sideHalf β ≃ₜ s :=
    { toFun := fun x ↦ ⟨x.1.1.1, x.2⟩
      invFun := fun b ↦ ⟨⟨⟨b.1, fun h ↦ hmem b (congrFun h 1)⟩,
        Or.inr (hmem b), Or.inr (hmem b)⟩, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _ }
  exact E.toHomotopyEquiv.contractibleSpace

/-- The point at which an end arrives is on its side. -/
theorem sideColour_mem (β : Fin 2) : sideColour β ∈ sideHalf β := by
  show 0 < poleSign β * poleSign β
  rw [poleSign_mul_self]
  exact one_pos

/-- The two sides cover the colours of the ends. -/
theorem sideHalf_union : sideHalf 0 ∪ sideHalf 1 = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  have hx : x.1.1 1 ≠ 0 := fun h ↦ by
    rcases x.2.1 with h₁ | h₁
    · rcases x.2.2 with h₂ | h₂
      · linarith
      · exact h₂ h
    · exact h₁ h
  rcases hx.lt_or_gt with h | h
  · exact Or.inr (by simpa [sideHalf, poleSign] using h)
  · exact Or.inl (by simpa [sideHalf, poleSign] using h)

/-- The two sides are disjoint. -/
theorem disjoint_sideHalf : Disjoint (sideHalf 0) (sideHalf 1) :=
  disjoint_left.2 fun x h₀ h₁ ↦ by
    simp [sideHalf, poleSign] at h₀ h₁
    linarith

/-- **The positive end lies in the component of the positive point.** -/
theorem π₀_mk_capEndVertex_zero :
    SSet.π₀.mk (capEndVertex 0) = SSet.π₀.mk (fieldPointVertex (sideColour 0)) := by
  rw [capEndVertex_eq, ← π₀_mk_endArc, endVertex_zero_zero]

/-- **The negative end lies in the component of the negative point.** -/
theorem π₀_mk_capEndVertex_one :
    SSet.π₀.mk (capEndVertex 1) = SSet.π₀.mk
      (((reverseFrames SideDirections).app (objectIndex 1)).app (op ⦋0⦌)
        (fieldPointVertex (sideColour 1))) := by
  rw [capEndVertex_eq, ← π₀_mk_endArc, endVertex_one_zero]

/-- **Maps out of the colours of both halves are the pairs of objects at the two ends of the
cap**, for targets with duals. -/
theorem isWeakEquivalence_precomp_capEnds (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    Canon.IsWeakEquivalence
      (Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast capEnds) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  let G := Local.model C
  have hinl : Local.IsLocal (coprod.inl : Local.corep (DimensionOne.Index.mk 2 0) ⟶
      Local.corep (DimensionOne.Index.mk 2 0) ⨿ Local.corep (DimensionOne.Index.mk 0 0)) :=
    isLocal_coprod_inl _
  refine (Canon.IsWeakEquivalence.comp_iff_left
    (isWeakEquivalence_precomp_forgetLast hinl hC)).1 ?_
  have e : Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast capEnds) G ≫
      Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast coprod.inl) G =
      Canon.mapSpace.precomp (Functor.whiskerLeft forgetLast (elementMap
        (F := Opens.fieldBord (colouredFrameType SideDirections))
        (d := DimensionOne.Index.mk 2 0) (restrictColour capEndsFamily capEndsFamily_mem))) G := by
    rw [← Canon.mapSpace.precomp_comp, ← Functor.whiskerLeft_comp, capEnds, coprod.inl_desc]
  refine e.symm ▸ isWeakEquivalence_precomp_labels hC _ ?_
  have := contractibleSpace_sideHalf 0
  have := contractibleSpace_sideHalf 1
  have h := isWeakEquivalence_precomp_fieldPointAt_pair (sideHalf 0) (sideHalf 1)
      (isOpen_sideHalf 0)
    (isOpen_sideHalf 1) sideHalf_union disjoint_sideHalf hC hD ⟨_, sideColour_mem 0⟩
    ⟨_, sideColour_mem 1⟩
  have := Local.kanComplex_mapSpace_model hT (Local.corep (objectIndex 2))
  refine h.congr_isHomotopic (isHomotopic_lift ?_ ?_)
  · have e₀ : fieldPointAt (sideColour 0) = elementMap (F := colouredFields SideDirections)
        (d := objectIndex 2) (fieldPointVertex (sideColour 0)) :=
      Local.elementMap_comp _ _
    exact e₀ ▸ isHomotopic_precomp_elementMap (F := colouredFields SideDirections)
      (d := objectIndex 2) π₀_mk_capEndVertex_zero.symm G
  · have e₁ : negPointAt (sideColour 1) = elementMap (F := colouredFields SideDirections)
        (d := objectIndex 2) (((reverseFrames SideDirections).app (objectIndex 1)).app (op ⦋0⦌)
          (fieldPointVertex (sideColour 1))) :=
      (congrArg (· ≫ _) (Local.elementMap_comp _ _)).trans (Local.elementMap_comp _ _)
    exact e₁ ▸ isHomotopic_precomp_elementMap (F := colouredFields SideDirections)
      (d := objectIndex 2) π₀_mk_capEndVertex_one.symm G

end CobordismLow.Slices
