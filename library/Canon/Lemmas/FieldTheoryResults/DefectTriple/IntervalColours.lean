/-
The algebra colours read off from families of intervals.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.AlgebraFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.ModuleCubesEdges

/-!
# Intervals as algebra colours

A morphism of families of plain intervals puts the intervals with one target in an order, and so
is an operation of associative algebras, the only one that it represents.  So families of unions
of intervals read as families of algebra colours, functorially and constantly on paths.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.HalfIntervals.operation`: the operation of a morphism of intervals.
* `FieldTheoryResults.DefectTriple.HalfIntervals.readColours`: families of unions of intervals as families
  of algebra colours.
* `FieldTheoryResults.DefectTriple.HalfIntervals.isCoCartesianEdge_readColours`: morphisms bijective on
  intervals go to coCartesian edges.
-/

open CategoryTheory Simplicial Opposite Topology FactorizationHomology InfinityCat
open ChainFactorization SSet SimplicialCategory InfinityCat.OperadicNerve

noncomputable section

namespace FieldTheoryResults.DefectTriple.HalfIntervals

/-- Families of algebra colours. -/
abbrev AlgebraColours : Type 1 :=
  hasNoModulePoint.{1}.FullSubcategory

variable {X Y Z : AlgebraColours}

/-- The member of the target of an interval is given by the index. -/
theorem map_fst_pointTarget {A B : Families} (F : A ⟶ B) (p : Pts A) :
    (pointTarget F p).map Sigma.fst = Fam.Hom.index F p.1 := by
  obtain ⟨i, c⟩ := p
  rcases hF : F.1 i with u | ⟨j, f⟩
  · simp [pointTarget, hF, Fam.Hom.index_of_eq_inl F hF]
  · simp [(pointTarget_of_eq hF c).1, Fam.Hom.index_of_eq_inr F hF]

/-- Every morphism between the intervals of algebra colours represents an operation. -/
theorem exists_represents (F : intervals X.obj ⟶ intervals Y.obj) :
    ∃ f : X ⟶ Y, Represents f.hom F := by
  classical
  let e := ptsEquiv X.obj
  let e' := ptsEquiv Y.obj
  let t : Fin X.obj.points.1 → Option (Fin Y.obj.points.1) := fun a =>
    (pointTarget F (e.symm a)).map e'
  let le : Fin X.obj.points.1 → Fin X.obj.points.1 → Bool := fun a b =>
    decide (lo (pointPart F (e.symm a)) ≤ lo (pointPart F (e.symm b)))
  let fib : Fin Y.obj.points.1 → List (Fin X.obj.points.1) := fun q =>
    (Finset.univ.filter fun a => t a = some q).toList.mergeSort le
  have hmem : ∀ a q, a ∈ fib q ↔ t a = some q := fun a q => by
    simp [fib]
  have hnd : ∀ q, (fib q).Nodup := fun q =>
    (List.mergeSort_perm _ le).nodup_iff.2 (Finset.nodup_toList _)
  have hidx : ∀ a, Fam.Hom.index F (X.obj.index a) = (t a).map Y.obj.index := fun a => by
    have h := map_fst_pointTarget F (e.symm a)
    rw [fst_ptsEquiv_symm] at h
    rw [← h, Option.map_map]
    exact congrArg (fun φ => Option.map φ (pointTarget F (e.symm a)))
      (funext fun r => (index_ptsEquiv r).symm)
  refine ⟨ObjectProperty.homMk ⟨(⟨(t, fib), hnd, hmem, fun a ha => absurd ha (by
      rw [show X.obj.points.2 = ∅ from X.property]; exact Set.notMem_empty a), fun q hq =>
      absurd hq (by rw [show Y.obj.points.2 = ∅ from Y.property]; exact Set.notMem_empty q)⟩,
    Fam.Hom.index F), hidx⟩, rfl, fun p => ?_, fun q => ?_⟩
  · exact (congrArg (fun r => (pointTarget F r).map e') (e.symm_apply_apply p)).symm
  · have hle : (fib q).Pairwise fun a b => le a b = true :=
      List.pairwise_mergeSort (fun a b c h h' => by
        simp only [le, decide_eq_true_eq] at h h' ⊢
        exact h.trans h') (fun a b => by simp [le, le_total]) _
    refine ((hle.and (hnd q)).imp_of_mem ?_)
    intro a b ha hb h
    have h1 := (hmem a q).1 ha
    have h2 := (hmem b q).1 hb
    obtain ⟨r, hr, hrq⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨r', hr', hrq'⟩ := Option.map_eq_some_iff.1 h2
    obtain rfl : r = r' := e'.injective (hrq.trans hrq'.symm)
    exact lt_of_le_of_ne (of_decide_eq_true h.1)
      (apart_of_pointTarget_eq F (fun he => h.2 (e.symm.injective he)) hr hr').lo_ne

/-- The operation that a morphism between intervals represents is unique. -/
theorem Represents.eq {A B : ModuleFamily.{1}} {f g : A ⟶ B} {F : intervals A ⟶ intervals B}
    (hf : Represents f F) (hg : Represents g F) : f = g := by
  have hm : f.1.1.map = g.1.1.map := funext fun a => by
    have h := (hf.2.1 ((ptsEquiv A).symm a)).symm.trans (hg.2.1 _)
    rwa [Equiv.apply_symm_apply] at h
  refine ModuleFamily.hom_ext hm (funext fun q => ?_) (hf.1.symm.trans hg.1)
  have hp : (f.1.1.fibre q).Perm (g.1.1.fibre q) :=
    (List.perm_ext_iff_of_nodup (f.1.1.nodup_fibre q) (g.1.1.nodup_fibre q)).2 fun a => by
      rw [f.1.1.mem_fibre, g.1.1.mem_fibre, hm]
  exact hp.eq_of_pairwise (fun a b _ _ h h' => absurd h (lt_asymm h')) (hf.2.2 q) (hg.2.2 q)

/-- A morphism with the same data represents the same operation. -/
theorem Represents.of_sameOrder {A B : ModuleFamily.{1}} {f : A ⟶ B}
    {F G : intervals A ⟶ intervals B} (hf : Represents f F) (h : SameOrder F G) :
    Represents f G := by
  refine ⟨h.1.symm.trans hf.1, fun p => ?_, fun q => ?_⟩
  · rw [← h.2.1]
    exact hf.2.1 p
  · refine ((hf.2.2 q).and (f.1.1.nodup_fibre q)).imp_of_mem fun {a b} ha hb hab => ?_
    exact (h.2.2 _ _ _ (fun e => hab.2 ((ptsEquiv A).symm.injective e))
      (pointTarget_eq_of_mem hf ha) (pointTarget_eq_of_mem hf hb)).1 hab.1

/-- **The operation that a morphism between intervals of algebra colours represents.** -/
def operation (F : intervals X.obj ⟶ intervals Y.obj) : X ⟶ Y :=
  (exists_represents F).choose

/-- It is represented by the morphism. -/
theorem represents_operation (F : intervals X.obj ⟶ intervals Y.obj) :
    Represents (operation F).hom F :=
  (exists_represents F).choose_spec

/-- The operation of a morphism that represents an operation is that operation. -/
theorem operation_eq {f : X ⟶ Y} {F : intervals X.obj ⟶ intervals Y.obj}
    (h : Represents f.hom F) : operation F = f :=
  ObjectProperty.hom_ext _ ((represents_operation F).eq h)

/-- The identity gives the identity. -/
theorem operation_id (X : AlgebraColours) : operation (𝟙 (intervals X.obj)) = 𝟙 X :=
  operation_eq (represents_id X.obj)

/-- Composites give composites. -/
theorem operation_comp (F : intervals X.obj ⟶ intervals Y.obj)
    (G : intervals Y.obj ⟶ intervals Z.obj) :
    operation (F ≫ G) = operation F ≫ operation G :=
  operation_eq ((represents_operation F).comp (represents_operation G))

/-- Morphisms with the same data give one operation. -/
theorem operation_congr {F G : intervals X.obj ⟶ intervals Y.obj} (h : SameOrder F G) :
    operation F = operation G :=
  operation_eq ((represents_operation G).of_sameOrder h.symm)

/-- Morphisms bijective on intervals give coCartesian edges. -/
theorem isCoCartesianEdge_operation (F : intervals X.obj ⟶ intervals Y.obj)
    (hF : ∀ t, ∃! p, pointTarget F p = some t) :
    IsCoCartesianEdge algebraEnvelope (ComposableArrows.mk₁ (operation F)) := by
  have hr := represents_operation F
  choose p hp hpu using fun q => hF ((ptsEquiv Y.obj).symm q)
  refine (isCoCartesianEdge_algebraEnvelope_iff _).2
    (ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ (fun q => ptsEquiv X.obj (p q))
      fun q => ?_)
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup
    ((operation F).hom.1.1.nodup_fibre q) (List.nodup_singleton _)).2 fun a => ?_)
  rw [List.mem_singleton, (operation F).hom.1.1.mem_fibre]
  constructor
  · intro h
    have h' := pointTarget_eq_of_mem hr (((operation F).hom.1.1.mem_fibre a q).2 h)
    rw [← hpu q _ h', Equiv.apply_symm_apply]
  · rintro rfl
    rw [← hr.2.1, hp q, Option.map_some, Equiv.apply_symm_apply]

/-! ### Families of unions of intervals -/

/-- Unions of intervals as families without half open intervals. -/
abbrev plainFamilies : CubeObj.Families 1 ⥤ Families :=
  familyFunctor (HalfCubes.keepsDisjoint_plain (d := 0))

/-- Two unions without half open intervals with as many intervals are equal. -/
theorem halfCubes_eq {k k' : ℕ} {m : Fin k → Bool} (hk : k = k') (hm : ∀ c, m c = false) :
    (⟨k, m⟩ : HalfCubes 0) = ⟨k', fun _ => false⟩ := by
  subst hk
  exact congrArg (HalfCubes.mk k) (funext hm)

open Classical in
/-- The intervals of algebra colours have no half open interval. -/
theorem intervals_eq_plain (X : AlgebraColours) :
    intervals X.obj = plainFamilies.obj ((forgetFamilies 0).obj (intervals X.obj)) := by
  refine congrArg (Sigma.mk X.obj.card) (funext fun i => halfCubes_eq rfl fun c => ?_)
  exact decide_eq_false fun h => Set.eq_empty_iff_forall_notMem.1 X.property _ h

/-- The algebra colours of a family of unions of intervals. -/
def coloursOf (B : CubeObj.Families 1) : AlgebraColours :=
  ⟨⟨B.1, leftModuleOperad.Pair.mk (Fintype.card (Pts (plainFamilies.obj B))) ∅,
    fun a => ((Fintype.equivFin (Pts (plainFamilies.obj B))).symm a).1⟩, rfl⟩

open Classical in
/-- The intervals of these colours are the intervals. -/
theorem intervals_coloursOf (B : CubeObj.Families 1) :
    intervals (coloursOf B).obj = plainFamilies.obj B := by
  refine congrArg (Sigma.mk B.1) (funext fun i => halfCubes_eq ?_ fun c => ?_)
  · refine (Nat.card_congr ((Fintype.equivFin (Pts (plainFamilies.obj B))).symm.subtypeEquiv
      (q := fun p => p.1 = i) fun a => Iff.rfl)).trans ?_
    refine (Nat.card_congr (Equiv.sigmaSubtype
      (β := fun i => Fin ((plainFamilies.obj B).2 i).card) i)).trans ?_
    exact Nat.card_fin _
  · exact decide_eq_false (Set.notMem_empty _)

/-- **Families of unions of intervals as families of algebra colours.** -/
def readColours : CubeObj.Families 1 ⥤ AlgebraColours where
  obj := coloursOf
  map {B B'} F := operation
    (eqToHom (intervals_coloursOf B) ≫ plainFamilies.map F ≫
      eqToHom (intervals_coloursOf B').symm)
  map_id B := by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    exact operation_id _
  map_comp F G := by
    rw [← operation_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Functor.map_comp]

/-- Renaming along equal families keeps the index. -/
theorem index_eqToHom_conj {A A' B B' : Families} (hA : A' = A) (hB : B = B') (F : A ⟶ B) :
    HEq (Fam.Hom.index (eqToHom hA ≫ F ≫ eqToHom hB)) (Fam.Hom.index F) := by
  subst hA hB
  simp

/-- The colours lie over the index sets. -/
theorem readColours_index :
    readColours ⋙ algebraInclusion ⋙ ModuleFamily.indexFunctor =
      Fam.indexFunctor (CubeObj.points 1) CubeObj.continuous_comp := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun B B' F => ?_
  refine (heq_of_eq (represents_operation _).1.symm).trans
    ((index_eqToHom_conj _ _ _).trans (heq_of_eq ?_))
  exact index_familyFunctor_map _ F

/-- The operations along a path are one. -/
theorem readColours_map_eq_of_path {B B' : CubeObj.Families 1} {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (γ : C(T, B ⟶ B')) (t t' : T) :
    readColours.map (γ t) = readColours.map (γ t') :=
  operation_congr ((SameOrder.comp_left _ (SameOrder.comp_right _ (sameOrder_of_path
    ⟨fun s => plainFamilies.map (γ s), (continuous_familyFunctor_map
      HalfCubes.keepsDisjoint_plain HalfCubes.continuous_plain_map B B').comp γ.continuous⟩ t t'))))

/-- The colours are constant on edges. -/
theorem isConstantOnEdges_readColours : CoherentNerve.IsConstantOnEdges readColours := by
  intro B B' e
  rw [OperadicNerve.Fam.homEquiv'_symm_eq, OperadicNerve.Fam.homEquiv'_symm_eq]
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact readColours_map_eq_of_path (TopCat.toSSetObjEquiv (TopCat.of (B ⟶ B')) (op ⦋1⦌) e) _ _

/-- The targets of intervals without half open ones are those of the unions. -/
theorem pointTarget_plainFamilies {B B' : CubeObj.Families 1} (F : B ⟶ B')
    (p : Pts (plainFamilies.obj B)) :
    pointTarget (plainFamilies.map F) p = cubeTarget F p := by
  obtain ⟨i, c⟩ := p
  change Sum.elim _ _ (componentMap (HalfCubes.plain 0) (F.1 i)) = Sum.elim _ _ (F.1 i)
  rcases F.1 i with u | ⟨j, f⟩ <;> rfl

/-- Renaming along equal families keeps bijectivity on intervals. -/
theorem existsUnique_pointTarget_conj {A A' B B' : Families} (hA : A' = A) (hB : B = B')
    (F : A ⟶ B) (h : ∀ t, ∃! p, pointTarget F p = some t) :
    ∀ t, ∃! p, pointTarget (eqToHom hA ≫ F ≫ eqToHom hB) p = some t := by
  subst hA hB
  simpa using h

/-- **Morphisms bijective on intervals go to coCartesian edges.** -/
theorem isCoCartesianEdge_readColours {B B' : CubeObj.Families 1} (F : B ⟶ B')
    (hF : ∀ q, ∃! p, cubeTarget F p = some q) :
    IsCoCartesianEdge algebraEnvelope (ComposableArrows.mk₁ (readColours.map F)) :=
  isCoCartesianEdge_operation _ (existsUnique_pointTarget_conj _ _ _ fun t => by
    obtain ⟨p, hp, hpu⟩ := hF t
    exact ⟨p, (pointTarget_plainFamilies F p).trans hp, fun p' hp' =>
      hpu p' ((pointTarget_plainFamilies F p').symm.trans hp')⟩)

end FieldTheoryResults.DefectTriple.HalfIntervals

end
