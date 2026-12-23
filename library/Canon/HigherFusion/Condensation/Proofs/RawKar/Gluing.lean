import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherFusion.Condensation.Proofs.RawKar.CellsTarget
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Points
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.HigherFusion.Condensation.Proofs.RawKar.ObjectBaseChange
import Canon.HigherFusion.Condensation.Proofs.RawKar.Objects

/-!
# Cells glued to condensations

A functor out of the presentation of a chain of bimodules is a cell and, at each vertex, a
condensation onto the object of the cell there.  Those whose objects `X_j` lie in given components
are the base change of the cells along a map of spaces of objects.  So they form an n-fold Segal
space, Dwyer–Kan equivalent to the cells when every object is a condensate of one in these
components.

## Main results

* `HigherFusion.Condensation.isNFoldSegal_restrictBimoduleShape`
* `HigherFusion.Condensation.isDwyerKanEquivalence_toCells`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- Whether the ends determine the arrows is invariant under levelwise weak equivalences. -/
theorem isWeakEquivalence_ends_iff {X Y : NUpleSimplicialSpace.{u} (n + 1)} (w : X ⟶ Y)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hw : ∀ K, IsWeakEquivalence (w.app K)) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k) ↔
      IsWeakEquivalence ((lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k) := by
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := kX _
  have : SSet.KanComplex ((Y.curry _⦋0⦌).obj k) := kY _
  have h₁ : IsWeakEquivalence (((curryMap w).app (op ⦋1⦌)).app k) := hw _
  have h₀ : IsWeakEquivalence
      (((curryMap w).app (op ⦋0⦌)).app k ⊗ₘ ((curryMap w).app (op ⦋0⦌)).app k) :=
    isWeakEquivalence_tensorHom_of_kanComplex (hw _) (hw _)
  constructor <;> intro h
  · refine IsWeakEquivalence.of_comp_left h₁ ?_
    rw [curryMap_ends]
    exact h.comp h₀
  · refine IsWeakEquivalence.of_comp_right h₀ ?_
    exact (curryMap_ends w k) ▸ h₁.comp h

/-- In the powers by the vertices the ends determine the arrows. -/
theorem isWeakEquivalence_ends_firstPower (Z : SSet.{u}) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift ((firstPower n Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((firstPower n Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k) := by
  let e := (lift ((firstPower n Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((firstPower n Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k
  have : IsIso e := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro L
    rw [isIso_iff_bijective]
    constructor
    · intro f g h
      funext v
      obtain rfl | rfl : v = (0 : Fin 2) ∨ v = (1 : Fin 2) := by
        revert v
        exact fun v => (Fin.exists_fin_two.1 ⟨v, rfl⟩).imp id id
      · exact congrFun (congrArg Prod.fst h) 0
      · exact congrFun (congrArg Prod.snd h) 0
    · intro p
      refine ⟨fun v => if (v : Fin 2) = 0 then p.1 0 else p.2 0,
        Prod.ext (funext fun v => ?_) (funext fun v => ?_)⟩
      · obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
        change (if (0 : Fin 2) = 0 then p.1 0 else p.2 0) = p.1 0
        exact if_pos rfl
      · obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
        change (if (1 : Fin 2) = 0 then p.1 0 else p.2 0) = p.2 0
        exact if_neg (by decide)
  exact isWeakEquivalence_of_isIso e

variable (K : NUpleSimplicialSpace.{u} (n + 1))

/-- The restriction of a functor out of the copies of the walking condensation to the faces at
their objects `Y`. -/
noncomputable abbrev toFaces :
    mapsFrom (vertexPoints.{u} n ⋙ tensorLeft (condensationPresentation.{u} (n + 1))) K ⟶
      mapsFrom (vertexFaces.{u} n) K :=
  mapsFromPrecomp (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1))) K

/-- A functor out of the presentation is a cell and condensations at its vertices. -/
theorem isPullback_mapsFrom_bimoduleShape :
    IsPullback (mapsFromPrecomp (pushout.inl (vertexFacesι.{u} n)
          (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))) K)
      (mapsFromPrecomp (pushout.inr (vertexFacesι.{u} n)
          (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))) K)
      (mapsFromPrecomp (vertexFacesι.{u} n) K) (toFaces K) :=
  IsPullback.of_forall_isPullback_app fun k => coherentNat.isPullback_precomp
    ((IsPushout.of_hasPushout (vertexFacesι.{u} n)
      (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))).app k.unop)

/-- The objects `X` of the condensations at the vertices, in terms of the powers. -/
theorem vertexObjects_pointsAt :
    vertexObjects (pointsAt.{u} n (condensationPresentationX (n + 1))) K =
      pointsPower _ K ≫ firstPowerMap
        (coherentNat.precomp (constantAt (condensationPresentationX (n + 1))
          (𝟙_ (NUpleSimplicialSpace.{u} (n + 1)))) K) := by
  ext k : 2
  refine vertexPower.hom_ext fun v => ?_
  let i := pointsInclusion (𝟙_ (NUpleSimplicialSpace.{u} (n + 1))) k.unop v
  let j := pointsInclusion (condensationPresentation.{u} (n + 1)) k.unop v
  let l := (inv (pointsUnit.{u} n)).app k.unop
  let c := constantAt (condensationPresentationX (n + 1)) (𝟙_ (NUpleSimplicialSpace.{u} (n + 1)))
  let α := (pointsAt.{u} n (condensationPresentationX (n + 1))).app k.unop
  have h : i ≫ l ≫ α = c ≫ j := by
    have e : l = (λ_ ((vertexPoints.{u} n).obj k.unop)).hom := by
      refine (NatIso.isIso_inv_app _ _).trans ?_
      exact IsIso.inv_eq_of_hom_inv_id ((λ_ _).inv_hom_id)
    rw [e, leftUnitor_hom]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [i, j, α, c, pointsInclusion, pointsAt, comp_constantAt]
    · simp [i, j, α, c, pointsInclusion, pointsAt]
      exact (comp_constantAt _ _).symm
  change coherentNat.precomp α K ≫ coherentNat.precomp l K ≫ coherentNat.precomp i K =
    coherentNat.precomp j K ≫ coherentNat.precomp c K
  refine Eq.trans ?_ ((congrArg (coherentNat.precomp · K) h).trans (coherentNat.precomp_comp c j K))
  rw [coherentNat.precomp_comp, coherentNat.precomp_comp, Category.assoc]

variable {K} (hK : IsCompleteNFoldSegal K)
  (S : Set (SSet.π₀ (K.obj (op (zeroIndex (n + 1))))))

/-- The functors out of the presentation with objects `X_j` in `S`, to the cells. -/
noncomputable abbrev toCells : restrictObjects (bimoduleShapeX.{u} n) (X := K) S ⟶
    mapsFrom (representableFunctor.{u} (n + 1)) K :=
  restrictPointsι _ _ ≫ mapsFromPrecomp (pushout.inl (vertexFacesι.{u} n)
    (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))) K

/-- The condensations at the vertices with objects `X` in `S`, to the faces at their objects
`Y`. -/
noncomputable abbrev restrictedToFaces :
    restrictObjects (pointsAt.{u} n (condensationPresentationX (n + 1))) (X := K) S ⟶
      mapsFrom (vertexFaces.{u} n) K :=
  restrictPointsι _ _ ≫ toFaces K

/-- The functors out of the presentation with objects `X_j` in `S` are the cells with such
condensations at their vertices. -/
theorem isPullback_toCells :
    IsPullback (toCells S) (restrictObjectsMap (X := K)
        (pushout.inr (vertexFacesι.{u} n)
          (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))) rfl S)
      (mapsFromPrecomp (vertexFacesι.{u} n) K) (restrictedToFaces S) :=
  (isPullback_restrictPointsMap (unitComponents S) _ _).flip.paste_horiz
    (isPullback_mapsFrom_bimoduleShape K)

include hK

/-- The condensations with objects `X` in `S` at the vertices form an n-fold Segal space in which
the ends determine the arrows. -/
theorem isNFoldSegal_restrictCondensations :
    IsNFoldSegal (restrictObjects (pointsAt.{u} n (condensationPresentationX (n + 1))) (X := K) S) ∧
      ∀ k, IsWeakEquivalence
        ((lift ((restrictObjects (pointsAt.{u} n (condensationPresentationX (n + 1)))
            (X := K) S).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((restrictObjects (pointsAt.{u} n (condensationPresentationX (n + 1)))
            (X := K) S).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k) := by
  have kK : ∀ J, SSet.KanComplex (K.obj J) := fun J => hK.2.1 J.unop
  let r := coherentNat.precomp (constantAt (condensationPresentationX (n + 1))
    (𝟙_ (NUpleSimplicialSpace.{u} (n + 1)))) K
  let T := SSet.mapπ₀ r ⁻¹' unitComponents S
  have : SSet.KanComplex (coherentNat (condensationPresentation.{u} (n + 1)) K) :=
    Bridge.kanComplex_coherentNat _ kK
  have := fibration_componentsSubcomplex_ι T
  have : SSet.KanComplex (componentsSubcomplex _ T : SSet.{u}) :=
    isFibrant_of_fibration (componentsSubcomplex _ T).ι
  -- these condensations are the powers of a union of components
  have sq : IsPullback (firstPowerMap (componentsSubcomplex _ T).ι ≫
        inv (pointsPower (condensationPresentation.{u} (n + 1)) K))
      (firstPowerMap (componentsMap r (unitComponents S)))
      (vertexObjects (pointsAt.{u} n (condensationPresentationX (n + 1))) K)
      (firstPowerMap (componentsSubcomplex _ (unitComponents S)).ι) := by
    refine (isPullback_firstPowerMap (isPullback_componentsSubcomplex r (unitComponents S)
      (componentsMap r (unitComponents S)) rfl)).flip.of_iso (Iso.refl _)
        (asIso (pointsPower _ K)).symm (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · simp [T]
    · simp
    · rw [vertexObjects_pointsAt]
      simp [r]
    · simp
  let e := sq.isoPullback
  have kP : ∀ J, SSet.KanComplex ((restrictObjects (pointsAt.{u} n (condensationPresentationX (n +
      1)))
      (X := K) S).obj J) := fun J =>
    have := kanComplex_mapsFrom (vertexPoints.{u} n ⋙ tensorLeft (condensationPresentation.{u} (n +
        1)))
      kK J
    kanComplex_restrictPoints _ _ J
  have hS := isNFoldSegal_firstPower (n := n) (componentsSubcomplex _ T : SSet.{u})
  have he : ∀ J, IsWeakEquivalence (e.hom.app J) := fun J => isWeakEquivalence_of_isIso _
  exact ⟨(isNFoldSegal_iff_of_levelwise e.hom (fun J => hS.1.kanComplex_obj 0 _) kP he).1 hS,
    fun k => (isWeakEquivalence_ends_iff e.hom (fun J => hS.1.kanComplex_obj 0 _) kP he k).1
      (isWeakEquivalence_ends_firstPower _ k)⟩

/-- The functors out of the faces form an n-fold Segal space in which the ends determine the
arrows. -/
theorem isNFoldSegal_mapsFrom_vertexFaces :
    IsNFoldSegal (mapsFrom (vertexFaces.{u} n) K) ∧
      ∀ k, IsWeakEquivalence
        ((lift ((mapsFrom (vertexFaces.{u} n) K).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((mapsFrom (vertexFaces.{u} n) K).curry.map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k) := by
  have kK : ∀ J, SSet.KanComplex (K.obj J) := fun J => hK.2.1 J.unop
  have : SSet.KanComplex (coherentNat (𝟙_ (NUpleSimplicialSpace.{u} (n + 1))) K) :=
    Bridge.kanComplex_coherentNat _ kK
  let w := inv (verticesPower K) ≫ mapsFromPrecomp (vertexFacesCollapse.{u} n) K
  have hS := isNFoldSegal_firstPower (n := n)
    (coherentNat (𝟙_ (NUpleSimplicialSpace.{u} (n + 1))) K)
  have hw : ∀ J, IsWeakEquivalence (w.app J) := fun J =>
    (isWeakEquivalence_of_isIso ((inv (verticesPower K)).app J)).comp
      (isWeakEquivalence_precomp_vertexFacesCollapse J.unop hK)
  exact ⟨(isNFoldSegal_iff_of_levelwise w (fun J => hS.1.kanComplex_obj 0 _)
      (kanComplex_mapsFrom _ kK) hw).1 hS,
    fun k => (isWeakEquivalence_ends_iff w (fun J => hS.1.kanComplex_obj 0 _)
      (kanComplex_mapsFrom _ kK) hw k).1 (isWeakEquivalence_ends_firstPower _ k)⟩

/-- The square of cells and condensations at the vertices is a homotopy pullback. -/
theorem isHomotopyPullback_toCells (J : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsHomotopyPullback ((toCells S).app J) ((restrictObjectsMap (X := K)
        (pushout.inr (vertexFacesι.{u} n)
          (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1)))) rfl S).app J)
      ((mapsFromPrecomp (vertexFacesι.{u} n) K).app J) ((restrictedToFaces S).app J) := by
  have kK : ∀ J, SSet.KanComplex (K.obj J) := fun J => hK.2.1 J.unop
  have : SSet.KanComplex ((mapsFrom (representableFunctor.{u} (n + 1)) K).obj J) :=
    kanComplex_mapsFrom _ kK J
  have : SSet.KanComplex ((mapsFrom (vertexFaces.{u} n) K).obj J) := kanComplex_mapsFrom _ kK J
  have := (isNFoldSegal_restrictCondensations hK S).1.1.kanComplex_obj 0 J.unop
  have : ∀ d, Mono (((vertexFacesι.{u} n).app J.unop).app d) := fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun q => (mono_iff_injective _).2
      fun x y h => Subtype.ext h
  have : Fibration ((mapsFromPrecomp (vertexFacesι.{u} n) K).app J) :=
    coherentNat.fibration_precomp_of_mono _ kK
  exact .of_isWeakEquivalence_lift ((isPullback_toCells S).app J).w
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst ((isPullback_toCells S).app J))

omit hK in
/-- Where the first index vanishes the cells are the faces. -/
theorem isIso_facesι_zero (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso (((curryMap (mapsFromPrecomp (vertexFacesι.{u} n) K)).app (op ⦋0⦌)).app k) := by
  have hι : IsIso ((vertexFacesι.{u} n).app ((consFunctor n).obj (⦋0⦌, k.unop))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro m
    rw [NatTrans.isIso_iff_isIso_app]
    intro L
    exact (isIso_iff_bijective _).2 ⟨fun x y h => Subtype.ext h,
      fun f => ⟨⟨f, fun i => Subsingleton.elim (α := Fin 1) _ _⟩, rfl⟩⟩
  change IsIso (coherentNat.precomp ((vertexFacesι.{u} n).app _) K)
  refine ⟨coherentNat.precomp (inv ((vertexFacesι.{u} n).app
    ((consFunctor n).obj (⦋0⦌, k.unop)))) K, ?_, ?_⟩ <;>
    (rw [← coherentNat.precomp_comp]; simp [coherentNat.precomp_id])

/-- **The cells with condensations at the vertices form an n-fold Segal space.** -/
theorem isNFoldSegal_restrictBimoduleShape :
    IsNFoldSegal (restrictObjects (bimoduleShapeX.{u} n) (X := K) S) :=
  isNFoldSegal_of_isHomotopyPullback (isHomotopyPullback_toCells hK S)
    (isCompleteNFoldSegal_mapsFrom_representable hK).1
    (isNFoldSegal_restrictCondensations hK S).1 (isNFoldSegal_mapsFrom_vertexFaces hK).1
    fun J =>
      have := kanComplex_mapsFrom (bimoduleShape.{u} n) (fun J => hK.2.1 J.unop) J
      kanComplex_restrictPoints _ _ J

omit hK in
/-- The copy at the only vertex of the zero index, at an object of the presentation. -/
theorem objMap_pointsAt_zero (q : (condensationPresentation.{u} (n + 1)).Obj) :
    objMap ((pointsAt n q).app (zeroIndex (n + 1))) (ULift.up (0 : Fin 1)) =
      objMap (pointsInclusion (condensationPresentation.{u} (n + 1)) (zeroIndex (n + 1)) 0) q :=
  Prod.ext
    (objMap_constantAt (A := (vertexPoints.{u} n).obj (zeroIndex (n + 1))) q (ULift.up (0 : Fin 1)))
    (objMap_constantAt (P := (vertexPoints.{u} n).obj (zeroIndex (n + 1))) (ULift.up (0 : Fin 1))
      q).symm

omit hK in
/-- A condensation with object `X` in `S` is one of the condensations at the only vertex of the
zero index, whose object `Y` is seen on the face there. -/
theorem exists_restrictedToFaces_evalAt (φ : (coherentNat (condensationPresentation.{u} (n + 1)) K)
    _⦋0⦌)
    (hS : SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex (n + 1)))
      (condensationPresentationX (n + 1))).app (op ⦋0⦌) φ) ∈ S) :
    ∃ p₀ : (restrictObjects (pointsAt.{u} n (condensationPresentationX (n + 1))) (X := K) S).Obj,
      (coherentNat.evalAt (F := (vertexFaces.{u} n).obj (zeroIndex (n + 1)))
        (op (zeroIndex (n + 1))) ⟨ULift.up (𝟙 _), fun _ => Subsingleton.elim (α := Fin 1) _ _⟩).app
          (op ⦋0⦌) (objMap (restrictedToFaces S) p₀) =
        (coherentNat.evalAt (op (zeroIndex (n + 1))) (condensationPresentationY (n + 1))).app (op
            ⦋0⦌) φ :=
  by
  let Z := op (zeroIndex (n + 1))
  obtain ⟨p, hp⟩ := ((isIso_iff_bijective
    (((pointsPower (condensationPresentation.{u} (n + 1)) K).app Z).app (op ⦋0⦌))).1
        inferInstance).2
      fun _ => φ
  have hp' : ∀ q, (coherentNat.evalAt Z (objMap ((pointsAt n q).app (zeroIndex (n + 1)))
      (ULift.up (0 : Fin 1)))).app (op ⦋0⦌) p = (coherentNat.evalAt Z q).app (op ⦋0⦌) φ :=
      fun q => by
    rw [objMap_pointsAt_zero, ← congrFun hp (0 : Fin 1)]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (coherentNat.precomp_evalAt (G := K) (pointsInclusion (condensationPresentation.{u} (n + 1))
        (zeroIndex (n + 1)) 0) Z q) (op ⦋0⦌)) p).symm
  have hv : ∀ v, (((vertexObjects (pointsAt.{u} n (condensationPresentationX (n + 1))) K).app Z).app
      (op ⦋0⦌) p v) ∈ (componentsSubcomplex _ (unitComponents S)).obj (op ⦋0⦌) := fun v => by
    obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine mem_componentsSubcomplex_zero.2
      ((π₀_vertexObjects_mem_iff _ S (K := Z) p (0 : Fin 1)).2 ?_)
    exact (congrArg (fun t => SSet.π₀.mk t ∈ S) (hp' _)).mpr hS
  have sq := (Types.isPullback_iff _ _ _ _).1 (((IsPullback.of_hasPullback
    (vertexObjects (pointsAt.{u} n (condensationPresentationX (n + 1))) K)
    (firstPowerMap (componentsSubcomplex _ (unitComponents S)).ι)).app Z).app (op ⦋0⦌))
  obtain ⟨p₀, h₁, -⟩ := sq.2.2 p (fun v => ⟨_, hv v⟩) rfl
  refine ⟨p₀, ?_⟩
  refine (congrArg (fun t => (coherentNat.evalAt (F := (vertexFaces.{u} n).obj (zeroIndex (n + 1)))
    Z _).app (op ⦋0⦌) (objMap (toFaces K) t)) h₁).trans ?_
  refine Eq.trans ?_ (hp' (condensationPresentationY (n + 1)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNat.precomp_evalAt (G := K)
    ((vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1))).app
      (zeroIndex (n + 1))) Z _) (op ⦋0⦌)) p

omit hK in
/-- At the zero index the restriction from the cells to the faces is bijective. -/
theorem isIso_facesι_zeroIndex :
    IsIso ((mapsFromPrecomp (vertexFacesι.{u} n) K).app (op (zeroIndex (n + 1)))) := by
  have e : (consFunctor n).obj (⦋0⦌, zeroIndex n) = zeroIndex (n + 1) :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have h := isIso_facesι_zero (K := K) (op (zeroIndex n))
  change IsIso (coherentNat.precomp
    ((vertexFacesι.{u} n).app ((consFunctor n).obj (⦋0⦌, zeroIndex n))) K) at h
  rw [e] at h
  exact h

/-- **The cells with condensations at the vertices are the cells.** When every object is a
condensate of one in `S`, the forgetful map is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_toCells
    (hex : ∀ z : K.Obj, ∃ x : K.Obj, SSet.π₀.mk x ∈ S ∧ Condenses K x z) :
    IsDwyerKanEquivalence (toCells (K := K) S) := by
  have kK : ∀ J, SSet.KanComplex (K.obj J) := fun J => hK.2.1 J.unop
  refine isDwyerKanEquivalence_of_baseChange (isHomotopyPullback_toCells hK S)
    (isCompleteNFoldSegal_mapsFrom_representable hK).1
    (isNFoldSegal_restrictCondensations hK S).1 (isNFoldSegal_mapsFrom_vertexFaces hK).1
    (fun J =>
      have := kanComplex_mapsFrom (bimoduleShape.{u} n) kK J
      kanComplex_restrictPoints _ _ J)
    (fun k => have := isIso_facesι_zero (K := K) k; isWeakEquivalence_of_isIso _)
    (isNFoldSegal_restrictCondensations hK S).2 (isNFoldSegal_mapsFrom_vertexFaces hK).2
    fun y => ?_
  let Z := op (zeroIndex (n + 1))
  obtain ⟨x, hxS, hxz⟩ := hex ((coherentNat.evalAt (F := representable.{u} (zeroIndex (n + 1))) Z
    (representableGenerator (zeroIndex (n + 1)))).app (op ⦋0⦌) y)
  obtain ⟨φ, hX, hY⟩ := (exists_shapePoint_iff_condenses hK.1 kK x _).2 hxz
  obtain ⟨p₀, hp₀⟩ := exists_restrictedToFaces_evalAt S φ (hX ▸ hxS)
  have := isIso_facesι_zeroIndex (K := K)
  obtain ⟨y', hy'⟩ := ((isIso_iff_bijective
    (((mapsFromPrecomp (vertexFacesι.{u} n) K).app Z).app (op ⦋0⦌))).1 inferInstance).2
      (objMap (restrictedToFaces S) p₀)
  obtain ⟨q, hq, -⟩ := ((Types.isPullback_iff _ _ _ _).1
    (((isPullback_toCells (K := K) S).app Z).app (op ⦋0⦌))).2.2 y' p₀ hy'
  refine ⟨q, ?_⟩
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_mapsFrom_representable hK) _ _).2 ((congrArg SSet.π₀.mk hq).trans ?_)
  apply ((representableUniversalElement (zeroIndex (n + 1))).isWeakEquivalence_evalAt
    K).bijective_mapπ₀.1
  refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  refine (congrArg SSet.π₀.mk ?_).trans hY
  -- the face at the generator is the generator
  let v : ((vertexFaces.{u} n).obj (zeroIndex (n + 1))).Obj :=
    ⟨ULift.up (𝟙 _), fun _ => Subsingleton.elim (α := Fin 1) _ _⟩
  have hev := ConcreteCategory.congr_hom (NatTrans.congr_app (coherentNat.precomp_evalAt (G := K)
    ((vertexFacesι.{u} n).app (zeroIndex (n + 1))) Z v) (op ⦋0⦌)) y'
  refine hev.symm.trans (Eq.trans ?_ hp₀)
  exact congrArg (fun t => (coherentNat.evalAt (G := K) Z v).app (op ⦋0⦌) t) hy'

end HigherFusion.Condensation
