import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.LoopsOfStage

/-!
# Maps fully faithful along one direction and their maps of spaces of morphisms

An extension of the map of an injectively fibrant n-fold Segal space into the stage of a direction
is fully faithful along that direction between points that are degenerate from indices vanishing
above it, is surjective on components at every level, and is a weak equivalence at the levels
with a zero before that direction.  These three properties pass to the maps of spaces of
morphisms, with the direction moved down by one; for the first direction they make those maps
weak equivalences at every level.  So the stages do not change the iterated homotopy categories.

## Main results

* `Canon.MultiSimplicialSpace.IsStageLike.mapHom`
* `Canon.MultiSimplicialSpace.exists_isStageLike`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.MultiSimplicialSpace

open SimplicialSpace

variable {n : ℕ}

/-- A point of a line in direction `i` is based when it is degenerate from a level whose indices
vanish after `i`. -/
def IsBasedPoint (i : Fin n) {X : MultiSimplicialSpace.{u} n} {k : MultiSimplex n}
    (x : ((X.direction i k) _⦋0⦌) _⦋0⦌) : Prop :=
  ∃ (v : MultiSimplex n) (g : (directionFunctor i k).obj ⦋0⦌ ⟶ v) (y : (X.obj (op v)) _⦋0⦌),
    (∀ l, i < l → v l = ⦋0⦌) ∧ (X.map g.op).app (op ⦋0⦌) y = x

/-- The properties of a map into the stage of a direction that pass to spaces of morphisms. -/
structure IsStageLike (i : Fin n) {X Y : MultiSimplicialSpace.{u} n} (f : X ⟶ Y) : Prop where
  /-- The map meets every component of every level. -/
  surjective : ∀ k, Function.Surjective (SSet.mapπ₀ (f.app (op k)))
  /-- Where an earlier index vanishes the map is a weak equivalence. -/
  of_zero : ∀ (k : MultiSimplex n) (l : Fin n), l < i → k l = ⦋0⦌ →
    IsWeakEquivalence (f.app (op k))
  /-- Between based points the map is fully faithful along the direction. -/
  fullyFaithful : ∀ (k : MultiSimplex n) (x y : ((X.direction i k) _⦋0⦌) _⦋0⦌),
    IsBasedPoint i x → IsBasedPoint i y → IsWeakEquivalence (edgesBetweenMap
      (Functor.whiskerLeft (directionFunctor i k).op f : X.direction i k ⟶ Y.direction i k) x y)

/-- The degeneracies of an object are based. -/
theorem isBasedPoint_degenerate (i : Fin n) {X : MultiSimplicialSpace.{u} n} (k : MultiSimplex n)
    (c : X.Object) :
    IsBasedPoint i (k := k) (degenerate c ((directionFunctor i k).obj ⦋0⦌) :) :=
  ⟨MultiSimplex.zero n, MultiSimplex.toZero _, c, fun _ _ ↦ rfl, rfl⟩

variable {X Y : MultiSimplicialSpace.{u} (n + 1)}

/-- A based point of a space of morphisms is based in the space. -/
theorem isBasedPoint_homLine {c c' : X.Object} {j : Fin n} {k : MultiSimplex n}
    {z : (((Hom c c').direction j k) _⦋0⦌) _⦋0⦌} (hz : IsBasedPoint j z) :
    IsBasedPoint j.succ (((homLine (j := j) (k := k) c c').app _).app _ z) := by
  obtain ⟨v, g, y, hv, rfl⟩ := hz
  refine ⟨(MultiSimplex.cons n).obj (⦋1⦌, v),
    (consDirectionIso j k ⦋1⦌).inv.app ⦋0⦌ ≫ (MultiSimplex.cons n).map (Prod.mkHom (𝟙 ⦋1⦌) g),
    ((homι c c').app (op v)).app (op ⦋0⦌) y, fun l hl ↦ ?_, ?_⟩
  · cases l using Fin.cases with
    | zero => exact absurd hl (Fin.not_lt_zero _)
    | succ l => exact hv l (Fin.succ_lt_succ_iff.1 hl)
  · rw [op_comp, X.map_comp]
    exact congrArg ((X.map ((consDirectionIso j k ⦋1⦌).inv.app ⦋0⦌).op).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((homι c c').naturality g.op) (op ⦋0⦌))
        y).symm

/-- A stage-like map of the first direction is a levelwise weak equivalence on spaces of
morphisms. -/
theorem IsStageLike.isLevelwiseWeakEquivalence_mapHom {f : X ⟶ Y} (hf : IsStageLike 0 f)
    (c c' : X.Object) : IsLevelwiseWeakEquivalence (mapHom f c c') := fun k ↦
  isWeakEquivalence_mapHom_of_edgesBetweenMap f c c' k
    (hf.fullyFaithful _ _ _ (isBasedPoint_degenerate _ _ _) (isBasedPoint_degenerate _ _ _))

/-- A stage-like map of a later direction is stage-like on spaces of morphisms. -/
theorem IsStageLike.mapHom (hX : IsInjectivelyFibrant X) (hY : IsInjectivelyFibrant Y)
    {j : Fin n} {f : X ⟶ Y} (hf : IsStageLike j.succ f) (c c' : X.Object) :
    IsStageLike j (MultiSimplicialSpace.mapHom f c c') where
  surjective _ := surjective_mapπ₀_mapHom_app hX hY f c c'
    (hf.of_zero _ 0 (Fin.succ_pos j) rfl) (hf.surjective _)
  of_zero _ l hl hk := isWeakEquivalence_mapHom_app hX.kanComplex_obj hY.kanComplex_obj
    (fun i ↦ fibration_source_target hX i.unop) (fun i ↦ fibration_source_target hY i.unop) c c'
    (hf.of_zero _ 0 (Fin.succ_pos j) rfl) (hf.of_zero _ l.succ (Fin.succ_lt_succ_iff.2 hl) hk)
  fullyFaithful k x y hx hy := isWeakEquivalence_edgesBetweenMap_mapHom hX hY f c c' j k x y
    (hf.fullyFaithful _ _ _ (isBasedPoint_homLine hx) (isBasedPoint_homLine hy))
    fun _ _ ↦ hf.fullyFaithful _ _ _ (isBasedPoint_degenerate _ _ _) (isBasedPoint_degenerate _ _ _)

/-- The based points lie among the simplices with degenerate vertices. -/
theorem IsBasedPoint.mem_pinnedLevel {i : Fin n} {X : MultiSimplicialSpace.{u} n}
    {k : MultiSimplex n} {x : ((X.direction i k) _⦋0⦌) _⦋0⦌} (hx : IsBasedPoint i x) :
    x ∈ (pinnedLevel i X (op ((directionFunctor i k).obj ⦋0⦌))).obj (op ⦋0⦌) := by
  obtain ⟨v, g, y, hv, rfl⟩ := hx
  let p : MultiSimplex n := (directionFunctor i k).obj ⦋0⦌
  refine (mem_pinnedLevel_iff i X _).2 fun w ↦ ?_
  refine ⟨(X.map (((directionFunctors i).map (fromZeroAbove i p)).app ⦋0⦌ ≫
      directionVertex i p w ≫ g).op).app (op ⦋0⦌) y, ?_⟩
  have key : ∀ {a b c : MultiSimplex n} (f : a ⟶ b) (h : b ⟶ c) (z : (X.obj (op c)) _⦋0⦌),
      (X.map f.op).app (op ⦋0⦌) ((X.map h.op).app (op ⦋0⦌) z) =
        (X.map (f ≫ h).op).app (op ⦋0⦌) z := fun f h z ↦ by
    rw [op_comp, X.map_comp, NatTrans.comp_app]
    rfl
  refine (key _ _ y).trans (Eq.trans ?_ (key _ _ y).symm)
  refine congrArg (fun t : _ ⟶ v ↦ (X.map t.op).app (op ⦋0⦌) y) (funext fun l ↦ ?_)
  by_cases hl : i < l
  · have : Subsingleton ((directionFunctor i p).obj ⦋0⦌ l ⟶ v l) := by
      rw [hv l hl]
      infer_instance
    exact @Subsingleton.elim _ this _ _
  · have e : ((directionFunctors i).map (toZeroAbove i p ≫ fromZeroAbove i p)).app ⦋0⦌ l =
        𝟙 ((directionFunctor i p).obj ⦋0⦌ l) := by
      have e' : (toZeroAbove i p ≫ fromZeroAbove i p) l = 𝟙 (p l) := by
        change toZeroAbove i p l ≫ fromZeroAbove i p l = _
        refine (congrArg₂ (· ≫ ·) (dif_neg hl) (dif_neg hl)).trans ?_
        exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
      change dite _ _ _ = _
      by_cases h : l = i
      · exact (dif_pos h).trans (eqToHom_refl _ _)
      · refine (dif_neg h).trans ?_
        refine (congrArg (fun t ↦ eqToHom _ ≫ t ≫ eqToHom _) e').trans ?_
        refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
        exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    rw [Functor.map_comp] at e
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.id_comp _))

/-- An injectively fibrant n-fold Segal space maps into the stage of each direction by a
stage-like extension of the map to the stage. -/
theorem exists_isStageLike {X : MultiSimplicialSpace.{u} n} (hX : IsInjectivelyFibrant X)
    (hN : X.IsNFoldSegalSpace) (i : Fin n) :
    ∃ u : X ⟶ stage i X, SSet.π₀.mk (mapSpace.ofHom (pinnedEndsι i X ≫ u)) =
        SSet.π₀.mk (mapSpace.ofHom (toStage i X)) ∧ IsStageLike i u := by
  have hS := isInjectivelyFibrant_stage hX (isSegalAlong_of_isNFoldSegalSpace hX hN i)
  have : Mono (pinnedEndsι i X) :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ (pinnedEndsι i X) fun q ↦
      inferInstanceAs (Mono (pinnedLevel i X q).ι)
  obtain ⟨u, hu⟩ := hS (pinnedEndsι i X) inferInstance
    (isLevelwiseWeakEquivalence_pinnedEndsι i hX hN) (toStage i X)
  have hu' := congrArg (fun f ↦ SSet.π₀.mk (mapSpace.ofHom f)) hu
  refine ⟨u, hu', fun k ↦ surjective_π₀_of_toStage_extension hX hN hu' (op k),
    fun k l hl hk ↦ ?_, fun k x y hx hy ↦ ?_⟩
  · let q := zeroAbove l k
    have hq : q l = ⦋0⦌ := (if_neg (lt_irrefl l)).trans hk
    have hline : (X.direction i (zeroAbove i q)).IsCompleteSegalSpace :=
      isCompleteSegalSpace_direction_of_zero hN hl _ ((if_neg (not_lt.2 hl.le)).trans hq)
    have ht := isWeakEquivalence_toStage_of_zero hX hline fun m hm ↦ if_pos (hl.trans_le hm)
    have huq : IsWeakEquivalence (u.app (op q)) :=
      (IsWeakEquivalence.comp_iff_right
        (isLevelwiseWeakEquivalence_pinnedEndsι i hX hN (op q))).1
        (ht.congr_isHomotopic (mapSpace.isHomotopic_app_of_π₀_eq hS hu' (op q)).symm)
    refine (IsWeakEquivalence.comp_iff_right (hN.essentiallyConstant l k hk)).1 ?_
    rw [u.naturality]
    exact huq.comp ((isNFoldSegalSpace_stage hX hN i).essentiallyConstant l k hk)
  · exact isWeakEquivalence_edgesBetweenMap_toStage_extension hX hN hu ⟨x, hx.mem_pinnedLevel⟩
      ⟨y, hy.mem_pinnedLevel⟩

end Canon.MultiSimplicialSpace
