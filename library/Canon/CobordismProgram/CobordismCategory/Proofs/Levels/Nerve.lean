import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Spaces
import Canon.Lemmas.CobordismProgram.LongManifold.Extension
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal

/-!
# The nerve of the cobordism category and long manifolds with cuts

A straight long manifold with cuts is cut into a chain of morphisms of the cobordism category.
This is a map of simplicial spaces to the nerve. In each degree it has a section, the extension
of a chain to a long manifold, and flattening deforms the straight long manifolds into this
section, so it is a weak homotopy equivalence in each degree.

## Main definitions

* `CobordismProgram.LongManifold.nerveLevels F E d`: the nerve as a simplicial space.
* `CobordismProgram.LongManifold.cutNerve F E d`: the map cutting straight long manifolds into
  chains.

## Main results

* `CobordismProgram.LongManifold.isWeakEquivalence_cutNerve`: it is a weak homotopy equivalence
  in each degree.
* `CobordismProgram.LongManifold.isWeakEquivalence_diag_cutNerve`,
  `CobordismProgram.LongManifold.isWeakEquivalence_diag_straightInclusion`: so are the diagonals
  of this map and of the inclusion of the straight long manifolds.
-/

namespace CobordismProgram.LongManifold

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set

noncomputable section

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d p l m : ℕ}

namespace LongCuts

variable (A : LongCuts F E d p l) (h : A.IsStraight)

/-- The object of the cobordism category at a cut. -/
def cutObj (j : Fin (p + 1)) : CobObj F E d l where
  time := A.cuts j
  isSmooth_time := A.isSmooth_cuts j
  cylinder := {z | setTime (A.cuts j (graphParam z)) z ∈ A.graph}
  translate_mem c z hz := by
    rw [mem_ofPred_eq, graphTranslate_eq_setTime, setTime_setTime, graphParam_setTime]
    exact hz
  isFamily := by
    let φ : ℝ → (Fin (l + 1) → ℝ) → ℝ := fun _ e => A.cuts j (simplexRetraction l e)
    have hφ : IsReparam φ fun _ _ => 0 :=
      ⟨(contDiff_comp_retraction (A.isSmooth_cuts j)).comp contDiff_snd,
        fun u e => hasDerivAt_const u _⟩
    have hreg : ∀ q : (Fin 1 → ℝ) × ExtSimplex l, (0 : ℝ) = 0 →
        IsRegularLevel A.graph (moveBase φ q) := by
      intro q _
      have he : moveBase φ q = ((fun _ => A.cuts j q.2), q.2) :=
        Prod.ext (funext fun _ => congrArg (A.cuts j) (simplexRetraction_self _)) rfl
      rw [he]
      exact A.regular j q.2
    rw [← graphMove_const A.isFamily (φ := φ) (φ' := fun _ _ => 0)
      (fun u s => congrArg (A.cuts j) (simplexRetraction_self _)) (fun _ _ => rfl) (h j)]
    exact isStructuredFamily_graphMove hφ (fun _ _ => le_rfl)
      (fun _ => ⟨fun _ => mem_univ _, fun _ => mem_univ _⟩) A.isFamily hreg

/-- Equal cuts give equal objects. -/
theorem cutObj_eq {i j : Fin (p + 1)} (he : A.cuts i = A.cuts j) :
    A.cutObj h i = A.cutObj h j :=
  CobObj.ext he (by simp only [cutObj, he])

/-- The part of the graph between two cuts. -/
def slabGraph (i j : Fin (p + 1)) : Set (GraphInf F E 1 l) :=
  A.graph ∩ {z | A.cuts i (graphParam z) ≤ graphTime z ∧ graphTime z ≤ A.cuts j (graphParam z)}

/-- Two ordered cuts differ exactly when they are ordered strictly. -/
theorem ne_cuts_iff {i j : Fin (p + 1)} (hij : i ≤ j) :
    A.cuts i ≠ A.cuts j ↔ ∀ s, A.cuts i s < A.cuts j s := by
  refine ⟨fun hne s => lt_of_le_of_ne (A.monotone_cuts s hij) ?_,
    fun hlt he => (hlt (ExtSimplex.vertex 0)).ne (congrFun he _)⟩
  exact ((A.eq_or_ne i j).resolve_left fun h' => hne (funext h')) s

/-- The bordism between two different cuts. -/
def cutBordism {i j : Fin (p + 1)} (hlt : ∀ s, A.cuts i s < A.cuts j s) :
    Bordism (A.cutObj h i) (A.cutObj h j) where
  graph := A.slabGraph i j
  time_lt := hlt
  time_le_graphTime _ hz := hz.2.1
  graphTime_le_time _ hz := hz.2.2
  collar_left := by
    obtain ⟨ε, hεc, hpos, hε⟩ := h i
    refine ⟨fun s => min (ε s) (A.cuts j s - A.cuts i s),
      hεc.min ((A.continuous_cuts j).sub (A.continuous_cuts i)),
      fun s => lt_min (hpos s) (sub_pos.2 (hlt s)), fun z h₁ h₂ => ?_⟩
    change A.cuts i (graphParam z) ≤ graphTime z at h₁
    change graphTime z < A.cuts i (graphParam z) + _ at h₂
    have := min_le_left (ε (graphParam z)) (A.cuts j (graphParam z) - A.cuts i (graphParam z))
    have := min_le_right (ε (graphParam z)) (A.cuts j (graphParam z) - A.cuts i (graphParam z))
    exact (and_iff_left ⟨h₁, by linarith⟩).trans
      (hε z (abs_lt.2 ⟨by linarith [hpos (graphParam z)], by linarith⟩))
  collar_right := by
    obtain ⟨ε, hεc, hpos, hε⟩ := h j
    refine ⟨fun s => min (ε s) (A.cuts j s - A.cuts i s),
      hεc.min ((A.continuous_cuts j).sub (A.continuous_cuts i)),
      fun s => lt_min (hpos s) (sub_pos.2 (hlt s)), fun z h₁ h₂ => ?_⟩
    change graphTime z ≤ A.cuts j (graphParam z) at h₁
    change A.cuts j (graphParam z) - _ < graphTime z at h₂
    have := min_le_left (ε (graphParam z)) (A.cuts j (graphParam z) - A.cuts i (graphParam z))
    have := min_le_right (ε (graphParam z)) (A.cuts j (graphParam z) - A.cuts i (graphParam z))
    exact (and_iff_left ⟨by linarith, h₁⟩).trans
      (hε z (abs_lt.2 ⟨by linarith, by linarith [hpos (graphParam z)]⟩))
  isFamily := by
    change IsStructuredFamily F E d (timeSlab (A.cuts i) (A.cuts j))
      (A.slabGraph i j ∩ {z | z.1.1.2 ∈ timeSlab (A.cuts i) (A.cuts j)})
    convert A.isFamily.restrict
      (isOpen_timeSlab (A.continuous_cuts i) (A.continuous_cuts j)) (subset_univ _) using 1
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hz.2.1.le, hz.2.2.le⟩, hz.2⟩⟩

open Classical in
/-- The morphism between two cuts. -/
def cutHom {i j : Fin (p + 1)} (hij : i ≤ j) : A.cutObj h i ⟶ A.cutObj h j :=
  if he : A.cuts i = A.cuts j then eqToHom (A.cutObj_eq h he)
  else CobHom.bordism (A.cutBordism h ((A.ne_cuts_iff hij).1 he))

open Classical in
/-- The graph of the morphism between two cuts. -/
theorem graph?_cutHom {i j : Fin (p + 1)} (hij : i ≤ j) :
    CobHom.graph? (A.cutHom h hij) =
      if A.cuts i = A.cuts j then none else some (A.slabGraph i j) := by
  unfold cutHom
  split
  · exact CobHom.graph?_of_eq _
  · rfl

/-- The chain of morphisms cut out of a straight long manifold. -/
def cutChain : ComposableArrows (CobObj F E d l) p where
  obj := A.cutObj h
  map f := A.cutHom h (leOfHom f)
  map_id i := CobHom.ext_graph (by rw [graph?_cutHom, if_pos rfl]; rfl)
  map_comp {i j k} f g := by
    refine CobHom.ext_graph ?_
    rw [CobHom.graph?_comp, graph?_cutHom, graph?_cutHom, graph?_cutHom]
    by_cases hij : A.cuts i = A.cuts j
    · by_cases hjk : A.cuts j = A.cuts k
      · rw [if_pos hij, if_pos hjk, if_pos (hij.trans hjk)]
        rfl
      · rw [if_pos hij, if_neg hjk, if_neg (hij ▸ hjk)]
        simp only [Option.merge, slabGraph, hij]
    · by_cases hjk : A.cuts j = A.cuts k
      · rw [if_neg hij, if_pos hjk, if_neg (hjk ▸ hij)]
        simp only [Option.merge, slabGraph, hjk]
      · have h1 := (A.ne_cuts_iff (leOfHom f)).1 hij
        have h2 := (A.ne_cuts_iff (leOfHom g)).1 hjk
        have h3 : A.cuts i ≠ A.cuts k := (A.ne_cuts_iff ((leOfHom f).trans (leOfHom g))).2
          fun s => (h1 s).trans (h2 s)
        rw [if_neg hij, if_neg hjk, if_neg h3]
        refine congrArg some (Set.ext fun z => ?_)
        simp only [slabGraph, mem_inter_iff, mem_union, mem_ofPred_eq]
        refine ⟨fun hz => (le_total (graphTime z) (A.cuts j (graphParam z))).imp
          (fun hle => ⟨hz.1, hz.2.1, hle⟩) fun hle => ⟨hz.1, hle, hz.2.2⟩, ?_⟩
        rintro (⟨hz, ha, hb⟩ | ⟨hz, ha, hb⟩)
        · exact ⟨hz, ha, hb.trans (h2 _).le⟩
        · exact ⟨hz, (h1 _).le.trans ha, hb⟩

/-- Cutting into chains is natural in the parameters. -/
theorem cutChain_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    (A.spatial f).cutChain (h.spatial f) = A.cutChain h ⋙ pullbackFunctor f := by
  refine CategoryTheory.Functor.ext (fun j => rfl) fun i j g => CobHom.ext_graph ?_
  refine Eq.trans ?_ (CobHom.graph?_eqToHom rfl rfl _).symm
  refine ((A.spatial f).graph?_cutHom (h.spatial f) (leOfHom g)).trans ?_
  change _ = CobHom.graph? (CobHom.pullback f (A.cutHom h (leOfHom g)))
  rw [CobHom.graph?_pullback, graph?_cutHom]
  by_cases he : A.cuts i = A.cuts j
  · have he' : (A.spatial f).cuts i = (A.spatial f).cuts j :=
      funext fun s => congrFun he (ExtSimplex.map f s)
    rw [if_pos he, if_pos he']
    rfl
  · have he' : (A.spatial f).cuts i ≠ (A.spatial f).cuts j :=
      ((A.spatial f).ne_cuts_iff (leOfHom g)).2 fun s => (A.ne_cuts_iff (leOfHom g)).1 he _
    rw [if_neg he, if_neg he']
    rfl

end LongCuts

/-- The long manifold with cuts of a chain of morphisms. -/
def extendChain (x : ComposableArrows (CobObj F E d l) p) : LongCuts F E d p l where
  cuts j := (x.obj j).time
  isSmooth_cuts j := (x.obj j).isSmooth_time
  monotone_cuts s _ _ hij := CobHom.time_le (x.map (homOfLE hij)) s
  eq_or_ne i j := by
    rcases le_total i j with hij | hij
    · exact (CobHom.time_eq_or_lt (x.map (homOfLE hij))).imp congrFun fun h s => (h s).ne
    · exact (CobHom.time_eq_or_lt (x.map (homOfLE hij))).imp (fun h s => (congrFun h s).symm)
        fun h s => (h s).ne'
  graph := longGraph (x.map (homOfLE (Fin.zero_le (Fin.last p))))
  isFamily := isStructuredFamily_longGraph _
  regular j s := by
    rw [← homOfLE_comp (Fin.zero_le j) (Fin.le_last j), Functor.map_comp]
    exact isRegularLevel_of_isCylindricalAt (isStructuredFamily_longGraph _)
      (isCylindricalAt_longGraph_comp _ _) s

/-- The long manifold of a chain is straight. -/
theorem isStraight_extendChain (x : ComposableArrows (CobObj F E d l) p) :
    (extendChain x).IsStraight := by
  intro j
  change IsCylindricalAt (longGraph (x.map (homOfLE (Fin.zero_le (Fin.last p))))) _
  rw [← homOfLE_comp (Fin.zero_le j) (Fin.le_last j), Functor.map_comp]
  exact isCylindricalAt_longGraph_comp _ _

/-- Extension commutes with pullback along maps of extended simplices. -/
theorem extendChain_pullback (f : Fin (m + 1) → Fin (l + 1))
    (x : ComposableArrows (CobObj F E d l) p) :
    (extendChain x).spatial f = extendChain (x ⋙ pullbackFunctor f) :=
  LongCuts.ext rfl (longGraph_pullback f _)

/-- Cutting the long manifold of a chain gives back the chain. -/
theorem cutChain_extendChain (x : ComposableArrows (CobObj F E d l) p) :
    (extendChain x).cutChain (isStraight_extendChain x) = x := by
  have hobj : ∀ j, (extendChain x).cutObj (isStraight_extendChain x) j = x.obj j := by
    intro j
    refine CobObj.ext rfl (Set.ext fun z => ?_)
    change setTime ((x.obj j).time (graphParam z)) z ∈
      longGraph (x.map (homOfLE (Fin.zero_le (Fin.last p)))) ↔ _
    rw [← homOfLE_comp (Fin.zero_le j) (Fin.le_last j), Functor.map_comp]
    exact setTime_mem_longGraph_comp _ _ z
  refine CategoryTheory.Functor.ext hobj fun i j g => CobHom.ext_graph ?_
  refine Eq.trans ?_ (CobHom.graph?_eqToHom (hobj i) (hobj j).symm _).symm
  refine ((extendChain x).graph?_cutHom (isStraight_extendChain x) (leOfHom g)).trans ?_
  by_cases he : (extendChain x).cuts i = (extendChain x).cuts j
  · rw [if_pos he]
    exact (CobHom.graph?_eq_none _ he).symm
  · rw [if_neg he]
    obtain ⟨U, hU⟩ := CobHom.exists_bordism_of_time_ne (x.map g) he
    rw [hU]
    refine congrArg some (Set.ext fun z => ?_)
    have hmap : x.map (homOfLE (Fin.zero_le (Fin.last p))) =
        x.map (homOfLE (Fin.zero_le i)) ≫ x.map g ≫ x.map (homOfLE (Fin.le_last j)) := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl
    change z ∈ longGraph (x.map (homOfLE (Fin.zero_le (Fin.last p)))) ∧
      (x.obj i).time (graphParam z) ≤ graphTime z ∧
      graphTime z ≤ (x.obj j).time (graphParam z) ↔ z ∈ U.graph
    rw [hmap, hU]
    constructor
    · rintro ⟨hz, ha, hb⟩
      rw [mem_longGraph_comp_of_ge _ _ ha, mem_longGraph_comp_of_le _ _ hb,
        mem_longGraph_bordism U ha hb] at hz
      exact hz
    · intro hz
      refine ⟨?_, U.time_le_graphTime z hz, U.graphTime_le_time z hz⟩
      rw [mem_longGraph_comp_of_ge _ _ (U.time_le_graphTime z hz),
        mem_longGraph_comp_of_le _ _ (U.graphTime_le_time z hz),
        mem_longGraph_bordism U (U.time_le_graphTime z hz) (U.graphTime_le_time z hz)]
      exact hz

/-- Flattening does not see the long manifold outside of the cuts. -/
theorem flatten_extendChain_cutChain (A : LongCuts F E d p l) (h : A.IsStraight) :
    (extendChain (A.cutChain h)).flatten (fun _ => 1) = A.flatten fun _ => 1 := by
  refine LongCuts.ext rfl (Set.ext fun z => mem_graphMove_congr rfl rfl rfl rfl fun w hw => ?_)
  set a := fun k => A.cuts k (graphParam z)
  have ha : Monotone a := A.monotone_cuts _
  have ht : graphTime w = cutFun a (graphTime z) := by
    refine (congrFun (congrArg Prod.fst hw) 0).trans ?_
    change cutPath (LongCuts.time (fun _ => 1) (graphParam z).1) _ (graphTime z) = _
    rw [LongCuts.time_one, cutPath_one, simplexRetraction_self]
    rfl
  have hp : graphParam w = graphParam z :=
    (congrArg (fun q : (Fin 1 → ℝ) × ExtSimplex l => q.2) hw :)
  have hmono : Monotone (cutFun a) :=
    cutPath_one a ▸ monotone_cutPath zero_le_one le_rfl a
  have hlo : A.cuts 0 (graphParam w) ≤ graphTime w := by
    rw [ht, hp]
    exact (cutFun_of_le ha (min_le_right (graphTime z) _)).symm.trans_le
      (hmono (min_le_left _ _))
  have hhi : graphTime w ≤ A.cuts (Fin.last p) (graphParam w) := by
    rw [ht, hp]
    exact (hmono (le_max_left _ _)).trans_eq (cutFun_of_ge ha (le_max_right (graphTime z) _))
  change w ∈ longGraph (A.cutHom h (Fin.zero_le (Fin.last p))) ↔ w ∈ A.graph
  unfold LongCuts.cutHom
  split
  · next he =>
    have heq : ∀ {B C : CobObj F E d l} (e : B = C), longGraph (eqToHom e) = B.cylinder := by
      intro B C e
      subst e
      exact longGraph_id B
    rw [heq]
    change setTime (A.cuts 0 (graphParam w)) w ∈ A.graph ↔ _
    rw [show A.cuts 0 (graphParam w) = graphTime w from
      le_antisymm hlo (hhi.trans_eq (congrFun he _).symm), setTime_self]
  · rw [mem_longGraph_bordism _ hlo hhi]
    exact and_iff_left ⟨hlo, hhi⟩

variable (F E) (d)

/-- The nerve of the cobordism category as a simplicial space. -/
abbrev nerveLevels : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  (cobordismCategory F E d ⋙ nerveFunctor).flip

/-- Cutting straight long manifolds into chains. -/
def cutNerve : straightCuts F E d ⟶ nerveLevels F E d where
  app P :=
    { app := fun _ => TypeCat.ofHom fun A => A.1.cutChain A.2
      naturality := fun _ _ f => by
        ext A : 3
        exact A.1.cutChain_spatial A.2 f.unop.toOrderHom }
  naturality P P' g := by
    ext L A : 4
    refine CategoryTheory.Functor.ext (fun j => rfl) fun i j u => CobHom.ext_graph ?_
    refine Eq.trans ?_ (CobHom.graph?_eqToHom rfl rfl _).symm
    exact (LongCuts.graph?_cutHom (A.1.reindex g.unop.toOrderHom) (A.2.reindex _) (leOfHom u)).trans
      (A.1.graph?_cutHom A.2 (g.unop.toOrderHom.monotone (leOfHom u))).symm

/-- Extending chains to long manifolds with cuts, in one degree. -/
def extendLevel (P : SimplexCategoryᵒᵖ) :
    (nerveLevels F E d).obj P ⟶ (straightCuts F E d).obj P where
  app L := TypeCat.ofHom fun x => ⟨extendChain x, isStraight_extendChain x⟩
  naturality L L' f := by
    ext x : 3
    exact Subtype.ext (extendChain_pullback f.unop.toOrderHom x).symm

/-- Cutting is a weak homotopy equivalence in each degree. -/
theorem isWeakEquivalence_cutNerve (P : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((cutNerve F E d).app P) := by
  refine isWeakEquivalence_of_homotopyInverse _ (extendLevel F E d P) ?_
    (congrArg HomotopyClass.mk ?_)
  · set r := (cutNerve F E d).app P ≫ extendLevel F E d P
    have hid : HomotopyClass.mk (𝟙 ((straightCuts F E d).obj P)) =
        HomotopyClass.mk ((straightInclusion F E d).app P ≫ flattenLevel F E d P.unop.len) :=
      HomotopyClass.mk_eq_of_homotopy (straightFlattenHomotopy F E d P.unop.len)
    have hr : r ≫ (straightInclusion F E d).app P ≫ flattenLevel F E d P.unop.len =
        (straightInclusion F E d).app P ≫ flattenLevel F E d P.unop.len := by
      ext L A : 4
      exact Subtype.ext (flatten_extendChain_cutChain A.1 A.2)
    exact ((congrArg HomotopyClass.mk (Category.comp_id r)).symm.trans
      ((congrArg (HomotopyClass.precomp r _) hid).trans (congrArg HomotopyClass.mk hr))).trans
        hid.symm
  · ext L x : 4
    exact cutChain_extendChain x

/-- The diagonal of cutting is a weak homotopy equivalence. -/
theorem isWeakEquivalence_diag_cutNerve :
    IsWeakEquivalence (Bisimplicial.diag.map (cutNerve F E d)) :=
  Bisimplicial.isWeakEquivalence_diag_map _ (isWeakEquivalence_cutNerve F E d)

/-- The diagonal of the inclusion of the straight long manifolds is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_diag_straightInclusion :
    IsWeakEquivalence (Bisimplicial.diag.map (straightInclusion F E d)) :=
  Bisimplicial.isWeakEquivalence_diag_map _ (isWeakEquivalence_straightInclusion F E d)

end

end CobordismProgram.LongManifold
