import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Active
import Canon.Lemmas.FactorizationHomology.Properties.Lift
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SlicePush

/-!
# The active cubes over a family as those over its union

Finitely many pieces fold by an exact morphism to one framed manifold, and composing with it is
bijective on families of morphisms out of single cubes. So it moves the active cubes over a family
isomorphically to the active cubes over that manifold.

## Main results

* `FactorizationHomology.CubeCollage.exists_activeSlice_iso`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace FactorizationHomology.CubeCollage

open Canon Canon.coherentNerve

variable {n : ℕ} {X Y : FrFam.{0} n}

/-- A morphism of families as an arrow between the vertices of the families. -/
def familyArrow (f : X ⟶ Y) :
    (point (familyVertex X) ⟶[SSet.{0}] point (familyVertex Y)).obj (op ⦋0⦌) :=
  homVertex ((familyHomMap X Y) f)

/-- Composition with an exact morphism forgetting no member is bijective on maps out of cubes. -/
theorem bijective_comp_familyArrow {f : X ⟶ Y} (hf : FrFam.Hom.IsExact f)
    (hne : ∀ i, FrFam.Hom.index f i ≠ none) {A : CubeCollage n} (hA : IsCubes A)
    (L : SimplexCategoryᵒᵖ) :
    Function.Bijective fun g : (A ⟶[SSet.{0}] point (familyVertex X)).obj L =>
      compAt g (constAt (familyArrow f) L) := by
  obtain ⟨k, rfl⟩ : ∃ k, A = cubesObj n k := by
    rcases A with k | Z
    exacts [⟨k, rfl⟩, absurd hA (not_isCubes_familyObj Z)]
  change Function.Bijective fun g : (cubesObj n k ⟶[SSet.{0}] familyObj X).obj L =>
    (compAt g (constAt (familyArrow f) L) : (cubesObj n k ⟶[SSet.{0}] familyObj Y).obj L)
  let T := stdSimplex ℝ (Fin (L.unop.len + 1))
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1
    (convex_stdSimplex ℝ (Fin (L.unop.len + 1))).isPreconnected
  have : Nonempty T := ⟨stdSimplex.vertex 0⟩
  let lower : ∀ Z : FrFam.{0} n,
      (cubesObj n k ⟶[SSet.{0}] familyObj Z).obj L → C(T, cubes n k ⟶ Z) :=
    fun Z g => ⟨fun t => (homAt g t).1,
      (homMap (cubesObj n k) (familyObj Z)).hom.continuous.comp
        (TopCat.toSSetObjEquiv _ L g).continuous⟩
  have hl : ∀ Z, Function.Bijective (lower Z) := fun Z => by
    refine ⟨fun g g' h => homAt_ext fun t => Subtype.ext (DFunLike.congr_fun h t), fun c => ?_⟩
    have hc : ∀ t, IsAllowed (cubesObj n k) (familyObj Z) (c t) :=
      fun t => ⟨fun _ h => absurd h (not_isCubes_familyObj Z),
        fun h => absurd h (not_isCubes_familyObj Z)⟩
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of (cubesObj n k ⟶ familyObj Z)) L).symm
      ⟨fun t => ⟨c t, hc t⟩, c.continuous.subtype_mk hc⟩, ContinuousMap.ext fun t => ?_⟩
    exact congrArg Subtype.val (DFunLike.congr_fun ((TopCat.toSSetObjEquiv
      (TopCat.of (cubesObj n k ⟶ familyObj Z)) L).apply_symm_apply _) t)
  have hb := FrFam.Hom.IsExact.bijective_comp hf hne (A := cubes n k) (fun _ => rfl) (T := T)
  refine (Function.Bijective.of_comp_iff' (hl Y) _).1 ?_
  convert hb.comp (hl X) using 1
  refine funext fun g => ContinuousMap.ext fun t => ?_
  exact congrArg Subtype.val ((homAt_comp g _ t).trans
    (congrArg (homAt g t ≫ ·) (homAt_constAt _ t)))

/-- Following an arrow by a morphism forgetting no member does not change whether it forgets a
member. -/
theorem map_comp_familyArrow_iff {f : X ⟶ Y} (hne : ∀ i, FrFam.Hom.index f i ≠ none)
    {A : CubeCollage n} {L : SimplexCategoryᵒᵖ}
    (g : (A ⟶[SSet.{0}] point (familyVertex X)).obj L) :
    (∀ a, ((toGamma n).map (compAt g (constAt (familyArrow f) L))).toFun a ≠ none) ↔
      ∀ a, ((toGamma n).map g).toFun a ≠ none := by
  rw [show (toGamma n).map (compAt g (constAt (familyArrow f) L)) =
      (toGamma n).map g ≫ indexMap ((familyHomMap X Y) f) from
    ((toGamma n).map_comp _ _).trans (congrArg ((toGamma n).map g ≫ ·)
      (((toGamma n).map_restrict _ _).trans (toGamma_map_homVertex _)))]
  refine forall_congr' fun a => ?_
  show (((toGamma n).map g).toFun a).bind (FrFam.Hom.index f) ≠ none ↔ _
  rcases ((toGamma n).map g).toFun a with - | b
  · exact iff_of_false (fun h => h rfl) fun h => h rfl
  · exact iff_of_true (hne b) (Option.some_ne_none b)

/-- Composing with the morphism preserves and reflects active cubes. -/
theorem push_mem_activeSlice_iff {f : X ⟶ Y} (hne : ∀ i, FrFam.Hom.index f i ≠ none)
    {m : SimplexCategoryᵒᵖ} (x : (SSet.overVertex (familyVertex X)).obj m) :
    (push (familyArrow f)).app m x ∈ (activeSlice Y).obj m ↔ x ∈ (activeSlice X).obj m := by
  refine ((activeRetraction (familyVertex Y)).mem_fixedSlice_iff _).trans
    (Iff.trans (forall_congr' fun i => ?_)
      ((activeRetraction (familyVertex X)).mem_fixedSlice_iff x).symm)
  let z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))) := ⟨⟨i.castSucc⟩⟩
  have hz : z.as.down ≠ Fin.last _ := (Fin.castSucc_lt_last i).ne
  have hobj : objAt ((push (familyArrow f)).app m x).1 z = objAt x.1 z :=
    congrArg Out.obj (dif_neg hz : outArrow (familyArrow f) x z = _)
  refine and_congr (Iff.of_eq (congrArg IsCubes hobj)) ?_
  let p : z ⟶ coneVertex m := CoherentProjection.twoPointPath z (coneVertex m) (Fin.le_last _)
  obtain ⟨g, hg⟩ : ∃ g : (objAt x.1 z ⟶[SSet.{0}] point (familyVertex X)).obj (op ⦋0⦌),
      g ≍ (x.1.map z (coneVertex m)).app (op ⦋0⦌) (ComposableArrows.mk₀ p) :=
    ⟨cast (congrArg (fun B => (objAt x.1 z ⟶[SSet.{0}] B).obj (op ⦋0⦌))
      (point_eq x (coneVertex m) rfl).symm)
      ((x.1.map z (coneVertex m)).app (op ⦋0⦌) (ComposableArrows.mk₀ p)), cast_heq _ _⟩
  have key : ∀ {A A' B B' : CubeCollage n} (_ : A = A') (eB : B = B')
      (s : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)) (s' : (A' ⟶[SSet.{0}] B').obj (op ⦋0⦌)),
      s ≍ s' → ((∀ a, ((toGamma n).map s ≫ eqToHom (congrArg (toGamma n).obj eB)).toFun a ≠ none) ↔
        ∀ a, ((toGamma n).map s').toFun a ≠ none) := by
    rintro A _ B _ rfl rfl s _ ⟨⟩
    rw [eqToHom_refl, Category.comp_id]
  refine (key hobj (point_eq ((push (familyArrow f)).app m x) (coneVertex m) rfl).symm _ _
    (pushed_map_heq_comp hz rfl _ hg)).trans ((map_comp_familyArrow_iff hne g).trans ?_)
  exact (key rfl (point_eq x (coneVertex m) rfl).symm _ g hg.symm).symm

/-- The active cubes over a family are those over the union of its members, one framed
manifold. -/
theorem exists_activeSlice_iso (X : FrFam.{0} n) : ∃ U : FramedManifold n,
    Nonempty ((activeSlice X : SSet.{0}) ≅
      (activeSlice (FrFam.single (Sum.inr U)) : SSet.{0})) := by
  obtain ⟨U, f, hfi, hf⟩ := FrFam.exists_isExact X (k := 1) fun _ => some 0
  have hU : (FrFam.of fun j => Sum.inr (U j) : FrFam.{0} n) =
      FrFam.single (Sum.inr (U 0)) :=
    congrArg FrFam.of (funext fun j => by rw [Subsingleton.elim j 0])
  have hne : ∀ i, FrFam.Hom.index f i ≠ none := fun i =>
    (congrFun hfi i).trans_ne (Option.some_ne_none _)
  refine ⟨U 0, ?_⟩
  rw [← hU]
  let Y := FrFam.of.{0} fun j => (Sum.inr (U j) : Piece n)
  let F : (activeSlice X : SSet.{0}) ⟶ (activeSlice Y : SSet.{0}) :=
    SSet.Subcomplex.lift ((activeSlice X).ι ≫ push (familyArrow f)) (by
      rintro m - ⟨x, rfl⟩
      exact (push_mem_activeSlice_iff hne x.1).2 x.2)
  have : IsIso F := by
    have : ∀ m, IsIso (F.app m) := fun m => (isIso_iff_bijective _).2 <| by
      have hu : ∀ y : (activeSlice Y : SSet.{0}).obj m,
          ∃! x, (push (familyArrow f)).app m x = y.1 := fun y =>
        existsUnique_push_eq (familyArrow f) (Q := IsCubes)
          (fun hA L => bijective_comp_familyArrow hf hne hA L) y.1 fun a ha => by
            obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 ha
            have h := (((activeRetraction (familyVertex Y)).mem_fixedSlice_iff y.1).1 y.2 i).1
            obtain ⟨⟨a⟩⟩ := a
            obtain rfl : i.castSucc = a := hi
            exact h
      refine ⟨fun x x' h => Subtype.ext ?_, fun y => ?_⟩
      · exact (hu (F.app m x')).unique (congrArg Subtype.val h) rfl
      · obtain ⟨x, hx, -⟩ := hu y
        exact ⟨⟨x, (push_mem_activeSlice_iff hne x).1 (hx ▸ y.2)⟩, Subtype.ext hx⟩
    exact NatIso.isIso_of_isIso_app _
  exact ⟨asIso F⟩

end FactorizationHomology.CubeCollage
