/-
Inert morphisms of lettered families under a section that is final on the fibres.
-/
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.LetteredFinal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SplitActions

/-!
# A section that is the final pointed action on small families keeps inert morphisms

Let a map on the lettered families be `b` at the module colour, keep the inert morphisms of each
fibre and be the final pointed action on the small families.  Renaming a letter is an edge between
two final pointed actions, so invertible, and hence the map sends every morphism whose family
part is inert to a coCartesian edge, whatever it does to the letters (Lurie, *Higher algebra*,
Remark 2.1.2.19).

## Main results

* `FieldTheoryResults.DefectTriple.IsCentreSection`.
* `FieldTheoryResults.DefectTriple.IsCentreSection.isCoCartesianEdge`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.SectionKan MonoidalClosed ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} (q : V ⟶ NFin.{u}) {b : V _⦋0⦌}

/-- A map on the lettered families that is `b` at the module colour, keeps the inert morphisms of
the fibres and is `z` on their small families. -/
structure IsCentreSection (z : (smallSections q b : SSet.{u}) _⦋0⦌)
    (G : nerve LetteredFamily.{u} ⟶ V) : Prop where
  /-- It lies over the indices. -/
  comp_eq : G ≫ q = nerveMap letteredIndex
  /-- It is `b` at the module colour. -/
  module_eq : (chainsInSome IsModuleLettered).ι ≫ G = SSet.const b
  /-- It keeps the inert morphisms of the fibres. -/
  keepsInert : ∀ S, LetterFibre.KeepsInert q
    (nerveMap (Functor.Fiber.fiberInclusion : LetterFibre S ⥤ LetteredFamily.{u}) ≫ G)
  /-- It is `z` on their small families. -/
  small_eq : ∀ S : Letters.{u},
    nerveMap (ObjectProperty.ι (LetterFibre.InStage S 0) ⋙ Functor.Fiber.fiberInclusion) ≫ G =
      nerveMap (LetterFibre.toSmall S) ≫ smallMap z

/-- **The section.**  A final pointed action extends to such a map. -/
theorem exists_isCentreSection [IsSymmetricMonoidal q] (hb : q.app _ b = NFin.pt 1)
    {z : (smallSections q b : SSet.{u}) _⦋0⦌} (hz : IsStronglyFinal z) :
    ∃ (t : ∀ S : Letters.{u}, nerve (LetterFibre S) ⟶ V) (G : nerve LetteredFamily.{u} ⟶ V),
      IsFinalDatum q LetteredFamily.toLetters letteredIndex IsModuleLettered (SSet.const b)
        (fun _ => LetterFibre.KeepsInert q) t ∧
      (∀ S, nerveMap Functor.Fiber.fiberInclusion ≫ G = t S) ∧ IsCentreSection q z G := by
  obtain ⟨t, hd, hts⟩ := exists_isFinalDatum hb hz
  obtain ⟨G, hGq, hGA, hGS⟩ :=
    hd.exists_section (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  refine ⟨t, G, hd, hGS, hGq, hGA, fun S => (hGS S).symm ▸ hd.t_mem S, fun S => ?_⟩
  exact (congrArg (nerveMap (ObjectProperty.ι (LetterFibre.InStage S 0)) ≫ ·) (hGS S)).trans (hts S)

open LetterFibre

/-- Renaming the letter of small families. -/
def letterRenaming {R S : Letters.{u}} (g : R ⟶ S) {k : Fin R.down} {l : Fin S.down}
    (h : g.hom.map k = some l) :
    ofSmall k ⋙ ObjectProperty.ι _ ⋙ Functor.Fiber.fiberInclusion ⟶
      ofSmall l ⋙ ObjectProperty.ι _ ⋙ Functor.Fiber.fiberInclusion where
  app X :=
    { onLetters := g
      onFamily := 𝟙 X.obj
      sublist := fun t m hm => by
        classical
        change (if t ∈ X.obj.obj.points.2 then none else some l) = some m at hm
        split at hm
        · cases hm
        next ht =>
          obtain rfl : l = m := Option.some.inj hm
          change ([t].filterMap fun i => if i ∈ X.obj.obj.points.2 then none else some k).Sublist _
          refine (LetteredFamily.sublist_of_eq (List.filterMap_cons_some
            (f := fun i => if i ∈ X.obj.obj.points.2 then none else some k) (if_neg ht))).trans ?_
          exact List.singleton_sublist.2 ((g.hom.mem_fibre k l).2 h) }
  naturality {X Y} f := LetteredFamily.Hom.ext
    ((Category.id_comp g).trans (Category.comp_id g).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

variable {q} {z : (smallSections q b : SSet.{u}) _⦋0⦌} {G : nerve LetteredFamily.{u} ⟶ V}

namespace IsCentreSection

variable (hG : IsCentreSection q z G)

include hG

/-- On small families with one letter the section is `z`. -/
theorem nerveMap_ofSmall {S : Letters.{u}} (l : Fin S.down) :
    nerveMap (ofSmall l ⋙ ObjectProperty.ι _ ⋙ Functor.Fiber.fiberInclusion) ≫ G = smallMap z :=
  congrArg (nerveMap (ofSmall l) ≫ ·) (hG.small_eq S)

variable [IsSymmetricMonoidal q]

/-- **Renaming a letter is coCartesian.** -/
theorem isCoCartesianEdge_renaming (hz : IsStronglyFinal z) {R S : Letters.{u}} (g : R ⟶ S)
    {k : Fin R.down} {l : Fin S.down} (h : g.hom.map k = some l) (X : SmallFamily.{u}) :
    IsCoCartesianEdge q
      (G.app (op ⦋1⦌) (ComposableArrows.mk₁ ((letterRenaming g h).app X))) := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (smallSections q b : SSet.{u}) := quasicategory_relativeSections
  let H : nerve SmallFamily.{u} ⊗ Δ[1] ⟶ V := nerveHomotopy (letterRenaming g h) ≫ G
  -- both ends are the final action
  have hvert : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, lift (𝟙 _) (SSet.const t) ≫ H = smallMap z :=
    fun t => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (ι₀_nerveHomotopy_assoc (letterRenaming g h) G).trans (hG.nerveMap_ofSmall k)
    · exact (ι₁_nerveHomotopy_assoc (letterRenaming g h) G).trans (hG.nerveMap_ofSmall l)
  have hH : Subcomplex.range (curry H) ≤ smallSections q b := by
    refine range_curry_le_relativeSections H ?_ ?_ fun t => ?_
    · rw [Category.assoc, hG.comp_eq]
      refine (nerveHomotopy_comp_nerveMap_eq_whiskerRight (letterRenaming g h)
        letteredIndex).trans ?_
      have e : Functor.whiskerRight (letterRenaming g h) letteredIndex =
          𝟙 (isSmall.ι ⋙ splitInclusion ⋙ ModuleFamily.indexFunctor) :=
        NatTrans.ext (funext fun _ => rfl)
      exact (congrArg (nerveHomotopy (J := SmallFamily.{u})) e).trans
        ((nerveHomotopy_id _).trans rfl)
    · ext d ⟨p, t⟩
      let x : (nerve LetteredFamily.{u}).obj d := (nerveHomotopy (letterRenaming g h)).app d
        ((nerve SmallFamily.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (nerveEquiv.symm smallModule.{u}), t)
      have hx : x ∈ (chainsInSome IsModuleLettered).obj d := ⟨(), fun i => by
        obtain ⟨ε, hε⟩ : ∃ ε, ε = (stdSimplex.objEquiv t).toOrderHom i := ⟨_, rfl⟩
        change ((transformationFunctor (letterRenaming g h)).obj
          (((stdSimplex.objEquiv t).toOrderHom i), smallModule)).family = moduleColour
        rw [← hε]
        fin_cases ε <;> rfl⟩
      exact congrArg (fun φ => φ.app d ⟨x, hx⟩) hG.module_eq
    · rw [hvert t]
      exact (relativeSections_vertex z).1
  let E : (smallSections q b : SSet.{u}) _⦋1⦌ :=
    (Subcomplex.lift (curry H) hH).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))
  have hval : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌,
      (Subcomplex.lift (curry H) hH).app _ t = z := fun t => by
    refine Subtype.ext ((homVertexEquiv _ V).symm.injective ?_)
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (curry H) t).trans ?_
    rw [uncurry_curry, hvert t]
    exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry (smallSections q b).ι z).symm
  have he : ∀ i : Fin 2, (smallSections q b : SSet.{u}).δ i E = z := fun i =>
    (δ_naturality_apply _ i _).symm.trans (hval _)
  obtain ⟨I⟩ := (hz.isInvertibleEdge hz (Edge.mk E (he 1) (he 0))).nonempty_invStruct
  -- the value at the family
  let at' : (smallSections q b : SSet.{u}) ⟶ V :=
    lift (SSet.const (nerveEquiv.symm X)) (𝟙 _) ≫ uncurry (smallSections q b).ι
  have hX : at'.app _ E = G.app (op ⦋1⦌) (ComposableArrows.mk₁ ((letterRenaming g h).app X)) := by
    refine Eq.trans ?_ (congrArg (G.app (op ⦋1⦌))
      (nerveHomotopy_app_σ (letterRenaming g h) (nerveEquiv.symm X)))
    refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋1⦌)
      ((nerve SmallFamily.{u}).σ 0 (nerveEquiv.symm X), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
      (uncurry_curry H))
    refine congrArg (fun x => (uncurry (curry H)).app (op ⦋1⦌) (x, SSet.yonedaEquiv (𝟙 _))) ?_
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (nerve SmallFamily.{u}).map r.op _) (Subsingleton.elim _ _)
  rw [← hX]
  refine isCoCartesianEdge_of_isInvertibleEdge hq.1 ((Edge.mk E (he 1) (he 0)).map at') ?_
  exact LocalizationExistence.isInvertibleEdge_app at' ⟨I.ofEq rfl⟩

omit [IsSymmetricMonoidal q] in
/-- Morphisms of module colours are degenerate. -/
theorem app_module {x y : LetteredFamily.{u}} (φ : x ⟶ y) (hx : x.family = moduleColour)
    (hy : y.family = moduleColour) :
    G.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) = V.σ 0 b := by
  refine (congrArg (fun ψ => ψ.app (op ⦋1⦌) ⟨ComposableArrows.mk₁ φ, (), fun i => by
    fin_cases i
    exacts [hx, hy]⟩) hG.module_eq).trans ?_
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => V.map r.op b) (Subsingleton.elim _ _)

/-- A renaming of the letter of a family with one algebra colour. -/
theorem isCoCartesianEdge_of_onFamily_id (hz : IsStronglyFinal z) {R S : Letters.{u}}
    {Y : SplitFamily.{u}} (t : SplitFamily.Points Y) (ht : ∀ j, j = t) (htY : t ∉ Y.obj.points.2)
    {lx : SplitFamily.Points Y → Option (Fin R.down)}
    {ly : SplitFamily.Points Y → Option (Fin S.down)} {h₁ h₂ h₃ h₄} {k l}
    (hk : lx t = some k) (hl : ly t = some l) (g : R ⟶ S) (hkl : g.hom.map k = some l) {hs} :
    IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁
      ({ onLetters := g, onFamily := 𝟙 Y, sublist := hs } :
        (⟨R, Y, lx, h₁, h₂⟩ : LetteredFamily.{u}) ⟶ ⟨S, Y, ly, h₃, h₄⟩))) := by
  classical
  obtain rfl : lx = fun i => if i ∈ Y.obj.points.2 then none else some k := funext fun i => by
    rw [ht i, if_neg htY, hk]
  obtain rfl : ly = fun i => if i ∈ Y.obj.points.2 then none else some l := funext fun i => by
    rw [ht i, if_neg htY, hl]
  exact hG.isCoCartesianEdge_renaming hz g hkl ⟨Y, fun i j _ => (ht i).trans (ht j).symm⟩

/-- A morphism to a family with one point that is inert on the families. -/
theorem isCoCartesianEdge_to_one (hz : IsStronglyFinal z) {x y : LetteredFamily.{u}} (φ : x ⟶ y)
    (t : SplitFamily.Points y.family) (ht : ∀ j, j = t) {i : SplitFamily.Points x.family}
    (hi : φ.onFamily.hom.1.1.fibre t = [i]) :
    IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
  classical
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hmem : t ∈ y.family.obj.points.2 ↔ i ∈ x.family.obj.points.2 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨l, s, e, hs, -⟩ := φ.onFamily.hom.1.1.exists_fibre_eq h
      rw [hi] at e
      obtain rfl : s = i :=
        (List.singleton_inj.1 (List.append_inj' (s₁ := ([] : List _)) (t₁ := [i]) e rfl).2).symm
      exact hs
    · exact φ.onFamily.hom.1.1.mem_of_map_eq h
        ((φ.onFamily.hom.1.1.mem_fibre i t).1 (hi ▸ List.mem_singleton_self i))
  -- first keep the letters, then rename
  let x' : LetteredFamily.{u} :=
    { letters := x.letters
      family := y.family
      label := fun _ => x.label i
      label_eq_none_iff := fun j => by rw [ht j]; exact (x.label_eq_none_iff i).trans hmem.symm
      label_injective := fun j j' _ _ _ => (ht j).trans (ht j').symm }
  let ψ : x ⟶ x' :=
    { onLetters := 𝟙 _
      onFamily := φ.onFamily
      sublist := fun j k hk => by
        rw [ht j, hi, List.filterMap_cons_some (show x.label i = some k from hk)]
        exact List.Sublist.refl _ }
  let ω : x' ⟶ y :=
    { onLetters := φ.onLetters
      onFamily := 𝟙 _
      sublist := fun j l hl => by
        have h := φ.sublist j l hl
        rw [ht j, hi] at h
        obtain ⟨k, hk⟩ := x.exists_label_eq (i := i) fun e =>
          y.notMem_of_label_eq hl ((ht j).symm ▸ hmem.2 e)
        rw [List.filterMap_cons_some hk] at h
        exact (LetteredFamily.sublist_of_eq
          (List.filterMap_cons_some (f := fun _ => x.label i) hk)).trans h }
  have hφ : ψ ≫ ω = φ := LetteredFamily.Hom.ext (Category.id_comp _) (Category.comp_id _)
  have h₁ : IsCoCartesianEdge q (sectionEdge G ψ).edge := by
    let a : LetterFibre x.letters := ⟨x, rfl⟩
    let a' : LetterFibre x.letters := ⟨x', rfl⟩
    let ψ' : a ⟶ a' := ⟨ψ, IsHomLift.of_fac' _ _ _ rfl rfl (by simp; rfl)⟩
    refine (congrArg (fun e => IsCoCartesianEdge q (G.app (op ⦋1⦌) e))
      (nerveMap_app_mk₁ Functor.Fiber.fiberInclusion ψ')).mp
      (hG.keepsInert x.letters ψ' fun j => ⟨i, ?_⟩)
    change φ.onFamily.hom.1.1.fibre j = [i]
    rw [ht j, hi]
  have h₂ : IsCoCartesianEdge q (sectionEdge G ω).edge := by
    by_cases htY : t ∈ y.family.obj.points.2
    · have hy : y.family = moduleColour := eq_moduleColour t ht htY
      refine (congrArg (IsCoCartesianEdge q) (hG.app_module ω hy hy)).mpr ?_
      exact isCoCartesianEdge_σ hq.1 b
    · obtain ⟨l, hl⟩ := y.exists_label_eq htY
      obtain ⟨k, hk⟩ := x.exists_label_eq (i := i) fun e => htY (hmem.2 e)
      refine hG.isCoCartesianEdge_of_onFamily_id hz t ht htY (lx := fun _ => x.label i)
        (ly := y.label) hk hl φ.onLetters ?_
      exact LetteredFamily.map_label φ
        ((φ.onFamily.hom.1.1.mem_fibre i t).1 (hi ▸ List.mem_singleton_self i)) hk hl
  obtain ⟨σ⟩ := nonempty_compStruct_sectionEdge G ψ ω
  have h₃ := IsCoCartesianEdge.long_of_triangle hq.1 σ.simplex (σ.d₂.symm ▸ h₁) (σ.d₀.symm ▸ h₂)
  rw [← hφ]
  exact (congrArg (IsCoCartesianEdge q) σ.d₁).mp h₃

/-- **Morphisms that are inert on the families go to coCartesian edges.** -/
theorem isCoCartesianEdge (hz : IsStronglyFinal z) {x y : LetteredFamily.{u}} (φ : x ⟶ y)
    (hφ : ∀ t, ∃ i, φ.onFamily.hom.1.1.fibre t = [i]) :
    IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
  refine NonAbsorbing.isCoCartesianEdge_of_rho inferInstance (sectionEdge G φ)
    (n := y.family.obj.card)
    ((congrArg (fun ψ => ψ.app (op ⦋0⦌) (nerveEquiv.symm y)) hG.comp_eq).trans
      (ComposableArrows.ext₀ rfl)) fun c => ?_
  let y' : LetterFibre y.letters := ⟨y, rfl⟩
  obtain ⟨j, rfl⟩ := (SplitFamily.member y.family).surjective c
  let π : y ⟶ (single y' j).1 := (toPart y' (· = j)).1
  refine ⟨_, sectionEdge G π, sectionEdge G (φ ≫ π), ?_, ?_,
    nonempty_compStruct_sectionEdge G φ π, ?_⟩
  · exact (congrArg (fun e => IsCoCartesianEdge q (G.app (op ⦋1⦌) e))
      (nerveMap_app_mk₁ Functor.Fiber.fiberInclusion (toPart y' (· = j)))).mp
      (hG.keepsInert y.letters _ (isInertHom_toPart y' _))
  · refine (congrArg (fun ψ => ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ π)) hG.comp_eq).trans ?_
    exact (nerveMap_app_mk₁ letteredIndex _).trans (fibreIndex_toPart_single y' j)
  · obtain ⟨i, hi⟩ := hφ j
    let s : Pts (single y' j) := (partEquiv y' (· = j)).symm ⟨j, rfl⟩
    refine hG.isCoCartesianEdge_to_one hz (φ ≫ π) s
      (fun s' => (partEquiv y' (· = j)).injective (Subtype.ext ?_)) (i := i) ?_
    · exact ((partEquiv y' (· = j)) s').2.trans ((partEquiv y' (· = j)) s).2.symm
    · change (fibreList (toPart y' (· = j)) s).flatMap φ.onFamily.hom.1.1.fibre = [i]
      rw [fibreList_toPart]
      exact (List.flatMap_singleton _ _).trans ((congrArg φ.onFamily.hom.1.1.fibre
        ((partEquiv y' (· = j)) s).2).trans hi)

end IsCentreSection

end FieldTheoryResults.DefectTriple

end
