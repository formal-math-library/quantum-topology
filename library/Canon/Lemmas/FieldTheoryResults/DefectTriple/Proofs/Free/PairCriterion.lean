/-
The absorption is free when it is coCartesian out of a pair.
-/
import Canon.Lemmas.InfinityCat.Operators.Homotopy
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Free.AbsorptionCriterion

/-!
# Free absorption out of a pair

A map of non-absorbing sections is free at the absorption of the module colour as soon as some
pair of the values at the two colours, mapped to the value of the section at the doubled colour
as the components prescribe, has a coCartesian composite with the absorption: the value at the
doubled colour is the pair of the values at the colours.  Such pairs may be given after each of a
family of monoidal functors that detect coCartesian edges, such as the evaluations of a power
(Lurie, *Higher algebra*, Remark 2.1.2.19 and Proposition 4.2.4.2).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.componentEdge`, `homMk_componentEdge_naturality`
* `FieldTheoryResults.DefectTriple.exists_iso_of_projections`
* `FieldTheoryResults.DefectTriple.hasFreeAbsorption_of_pair`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.SectionKan ChainFactorization
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

variable {U V : SSet.{u}} {qU : U ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}
  {a : (NonAbsorbing.keepingSections qU : SSet.{u}) _⦋0⦌}
  {d : (splitKeepingSections qU : SSet.{u}) _⦋0⦌}

/-- The map on non-absorbing morphisms of a section. -/
abbrev partMap (a : (NonAbsorbing.keepingSections qU : SSet.{u}) _⦋0⦌) :
    nerve NonAbsorbing.{u} ⟶ U :=
  (homVertexEquiv (nerve NonAbsorbing.{u}) U).symm a.1

/-- The map on split families of a section. -/
abbrev splitMap (d : (splitKeepingSections qU : SSet.{u}) _⦋0⦌) : nerve SplitFamily.{u} ⟶ U :=
  (homVertexEquiv (nerve SplitFamily.{u}) U).symm d.1

/-- The component of a map of non-absorbing sections, between the two values. -/
def componentEdge (e : Edge a ((restrictNonAbsorbing qU).app _ d)) (Y : NonAbsorbing.{u}) :
    Edge ((partMap a).app (op ⦋0⦌) (nerveEquiv.symm Y))
      ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm Y.obj)) :=
  Edge.mk (absorbingComponent e Y)
    (by
      obtain ⟨σ, σ', hσ₂, -, hσ'₂, -, hσ₁⟩ := exists_naturality_square e (𝟙 Y)
      rw [← hσ'₂]
      exact ((δ_comp_δ_self_apply (i := 1) σ').symm.trans
        ((congrArg (U.δ 1) hσ₁.symm).trans ((δ_comp_δ_self_apply (i := 1) σ).trans
          (congrArg (U.δ 1) hσ₂)))).trans (sectionEdge (partMap a) (𝟙 Y)).src_eq)
    (by
      obtain ⟨σ, σ', -, -, hσ'₂, hσ'₀, -⟩ := exists_naturality_square e (𝟙 Y)
      rw [← hσ'₂]
      exact ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ').trans
        (congrArg (U.δ 1) hσ'₀)).trans (sectionEdge (splitMap d) (𝟙 Y : Y ⟶ Y).hom).src_eq)

/-- The components commute with the values of the two sections. -/
theorem homMk_componentEdge_naturality [Quasicategory U]
    (e : Edge a ((restrictNonAbsorbing qU).app _ d)) {Y Z : NonAbsorbing.{u}} (h : Y ⟶ Z) :
    HomotopyCategory.homMk (sectionEdge (partMap a) h).toTruncated ≫
        HomotopyCategory.homMk (componentEdge e Z).toTruncated =
      HomotopyCategory.homMk (componentEdge e Y).toTruncated ≫
        HomotopyCategory.homMk (sectionEdge (splitMap d) h.hom).toTruncated := by
  obtain ⟨σ, σ', hσ₂, hσ₀, hσ'₂, hσ'₀, hσ₁⟩ := exists_naturality_square e h
  let mid : Edge ((partMap a).app (op ⦋0⦌) (nerveEquiv.symm Y))
      ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm Z.obj)) :=
    Edge.mk (U.δ 1 σ)
      ((δ_comp_δ_self_apply (i := 1) σ).trans ((congrArg (U.δ 1) hσ₂).trans
        (sectionEdge (partMap a) h).src_eq))
      ((δ_comp_δ_self_apply (i := 0) σ).symm.trans ((congrArg (U.δ 0) hσ₀).trans
        (componentEdge e Z).tgt_eq))
  have k₁ : Edge.CompStruct (sectionEdge (partMap a) h) (componentEdge e Z) mid :=
    Edge.CompStruct.mk σ hσ₂ hσ₀ rfl
  have k₂ : Edge.CompStruct (componentEdge e Y) (sectionEdge (splitMap d) h.hom) mid :=
    Edge.CompStruct.mk σ' hσ'₂ hσ'₀ hσ₁.symm
  exact (HomotopyCategory.homMk_comp_homMk k₁.toTruncated).trans
    (HomotopyCategory.homMk_comp_homMk k₂.toTruncated).symm

/-- The components commute with the values after a functor. -/
theorem homMk_map_naturality [Quasicategory U] (Φ : U ⟶ V)
    (e : Edge a ((restrictNonAbsorbing qU).app _ d)) {Y Z : NonAbsorbing.{u}} (h : Y ⟶ Z) :
    HomotopyCategory.homMk ((componentEdge e Y).map Φ).toTruncated ≫
        HomotopyCategory.homMk ((sectionEdge (splitMap d) h.hom).map Φ).toTruncated =
      HomotopyCategory.homMk ((sectionEdge (partMap a) h).map Φ).toTruncated ≫
        HomotopyCategory.homMk ((componentEdge e Z).map Φ).toTruncated := by
  have h' := congrArg (Truncated.mapHomotopyCategory ((truncation 2).map Φ)).map
    (homMk_componentEdge_naturality e h).symm
  rw [Functor.map_comp, Functor.map_comp] at h'
  exact h'

/-- **A tuple of the values at the points of a family maps isomorphically to the value at the
family, compatibly with the components, after a functor over the pointed sets.** -/
theorem exists_iso_of_projections (hq : IsSymmetricMonoidal q) [Quasicategory U] [Quasicategory V]
    (Φ : U ⟶ V) (hΦ : Φ ≫ q = qU)
    (hΦc : ∀ f, IsCoCartesianEdge qU f → IsCoCartesianEdge q (Φ.app _ f))
    (e : Edge a ((restrictNonAbsorbing qU).app _ d)) (Y : NonAbsorbing.{u}) {W : V _⦋0⦌}
    (hW : q.app _ W = NFin.pt Y.obj.obj.card)
    (ε : Edge W (Φ.app _ ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm Y.obj))))
    (h : ∀ i : Fin Y.obj.obj.card, ∃ (P : NonAbsorbing.{u}) (π : Y ⟶ P)
      (p : Edge W (Φ.app _ ((partMap a).app (op ⦋0⦌) (nerveEquiv.symm P))))
      (f : Edge W (Φ.app _ ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm P.obj)))),
        NonAbsorbing.IsInertArrow π ∧
        ComposableArrows.mk₁ (NonAbsorbing.index.map π) = (NFin.rho Y.obj.obj.card i).edge ∧
        IsCoCartesianEdge q p.edge ∧ q.app _ p.edge = (NFin.rho Y.obj.obj.card i).edge ∧
        Nonempty (Edge.CompStruct p ((componentEdge e P).map Φ) f) ∧
        Nonempty (Edge.CompStruct ε ((sectionEdge (splitMap d) π.hom).map Φ) f)) :
    ∃ φ : HomotopyCategory.mk (V := (truncation 2).obj V) W ⟶
        HomotopyCategory.mk (Φ.app _ ((partMap a).app (op ⦋0⦌) (nerveEquiv.symm Y))),
      IsIso φ ∧ φ ≫ HomotopyCategory.homMk ((componentEdge e Y).map Φ).toTruncated =
        HomotopyCategory.homMk ε.toTruncated := by
  let C : SymmetricMonoidalInfinityCategory.{u} := ⟨V, q, hq⟩
  let hH := Operators.isOperatorCategory_homotopyIndex C
  let H := homotopyIndex C.proj
  have hA : (partMap a ≫ Φ) ≫ q = nerveMap NonAbsorbing.index.{u} := by
    rw [Category.assoc, hΦ]
    exact sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _ a)
  have hD : (splitMap d ≫ Φ) ≫ q = nerveMap splitInclusion.{u} ≫ moduleEnvelope := by
    rw [Category.assoc, hΦ]
    exact sections_vertex_comp ((Subcomplex.homOfLE inf_le_left).app _ d)
  choose P π p f hπ hπρ hp hpρ k₁ k₂ using h
  let n := Y.obj.obj.card
  have hobj : ∀ {v : V _⦋0⦌}, q.app _ v = NFin.pt n →
      H.obj (HomotopyCategory.mk v) = FinPtd.of n := fun {v} hv =>
    (congrArg nerveEquiv hv).trans (nerveEquiv.apply_symm_apply _)
  have htuple : ∀ {v w : V _⦋0⦌} (g : Edge v w) (i : Fin n), IsCoCartesianEdge q g.edge →
      q.app _ g.edge = (NFin.rho n i).edge →
      H.IsStronglyCocartesian (FinPtd.rho.{u} n i) (HomotopyCategory.homMk g.toTruncated) :=
    fun g i hg hgi => (Operators.isUniversalArrow_edgeClass C (e := g) hg).isStronglyCocartesian
      (isHomLift_homMk (Operators.projNerve C) g _ hgi)
  -- the three tuples
  have hpa : IsOperatorTuple H fun i => HomotopyCategory.homMk (p i).toTruncated :=
    fun i => htuple (p i) i (hp i) (hpρ i)
  have haa : IsOperatorTuple H fun i =>
      HomotopyCategory.homMk ((sectionEdge (partMap a) (π i)).map Φ).toTruncated :=
    fun i => htuple _ i (hΦc _ ((vertex_mem_fullSubcomplex_iff _).1 a.2.2 _ _ _ (hπ i)))
      ((congrArg (fun φ : nerve NonAbsorbing.{u} ⟶ NFin.{u} =>
        φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (π i))) hA).trans
          ((nerveMap_app_mk₁ _ _).trans (hπρ i)))
  have hda : IsOperatorTuple H fun i =>
      HomotopyCategory.homMk ((sectionEdge (splitMap d) (π i).hom).map Φ).toTruncated :=
    fun i => htuple _ i (hΦc _ ((vertex_mem_fullSubcomplex_iff _).1 d.2.2 _
      ((congrArg (IsCoCartesianEdge moduleEnvelope) (nerveMap_app_mk₁ splitInclusion _)).mpr
        (hπ i))))
      ((congrArg (fun φ : nerve SplitFamily.{u} ⟶ NFin.{u} =>
        φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (π i).hom)) hD).trans
          ((nerveMap_app_mk₁ (splitInclusion ⋙ ModuleFamily.indexFunctor) _).trans (hπρ i)))
  have hw := hobj hW
  have ha := hobj ((congrArg (fun φ : nerve NonAbsorbing.{u} ⟶ NFin.{u} =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm Y)) hA).trans (ComposableArrows.ext₀ rfl))
  have hd := hobj ((congrArg (fun φ : nerve SplitFamily.{u} ⟶ NFin.{u} =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm Y.obj)) hD).trans (ComposableArrows.ext₀ rfl))
  have hlift : ∀ {v : HomotopyCategory ((truncation 2).obj V)} {z}
      (hv : H.obj v = FinPtd.of n) (g : v ⟶ z) (i : Fin n),
      H.IsStronglyCocartesian (FinPtd.rho.{u} n i) g →
        H.IsHomLift (eqToHom hv ≫ FinPtd.rho.{u} n i) g := fun hv g i hg => by
    have := hg.toIsHomLift
    refine IsHomLift.of_fac' H _ _ rfl (IsHomLift.codomain_eq H (FinPtd.rho.{u} n i) g) ?_
    rw [IsHomLift.fac' H (FinPtd.rho.{u} n i) g]
    simp
  -- the comparison and its inverse
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := hH.existsUnique_components _ ha haa _ (eqToHom hw)
    (fun i => HomotopyCategory.homMk (p i).toTruncated) fun i => hlift hw _ i (hpa i)
  obtain ⟨ψ, ⟨-, hψ⟩, -⟩ := hH.existsUnique_components _ hw hpa _ (eqToHom ha)
    (fun i => HomotopyCategory.homMk ((sectionEdge (partMap a) (π i)).map Φ).toTruncated)
    fun i => hlift ha _ i (haa i)
  refine ⟨φ, ⟨ψ, hpa.hom_ext hH hw fun i => ?_, haa.hom_ext hH ha fun i => ?_⟩,
    hda.hom_ext hH hd fun i => ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hψ i)).trans
      ((hφ i).trans (Category.id_comp _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) (hφ i)).trans
      ((hψ i).trans (Category.id_comp _).symm))
  · obtain ⟨c₁⟩ := k₁ i
    obtain ⟨c₂⟩ := k₂ i
    refine (Category.assoc _ _ _).trans
      ((congrArg (φ ≫ ·) (homMk_map_naturality Φ e (π i))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ HomotopyCategory.homMk ((componentEdge e (P i)).map Φ).toTruncated)
        (hφ i)).trans ((HomotopyCategory.homMk_comp_homMk c₁.toTruncated).trans
          (HomotopyCategory.homMk_comp_homMk c₂.toTruncated).symm))

/-- The doubled module colour, without absorption. -/
abbrev doubledModule : NonAbsorbing.{u} :=
  ⟨doubled moduleColour⟩

/-- The algebra point of the doubled module colour. -/
def addedPoint : AlgebraPoint doubledModule.{u}.obj :=
  ⟨doubledEquiv moduleColour (.inr ⟨(0 : Fin 1), Set.mem_univ _⟩),
    fun h => (mem_doubled_iff moduleColour _).1 h⟩

/-- The module point of the doubled module colour. -/
def keptPoint : NonAbsorbing.ModuleAt doubledModule.{u} :=
  ⟨doubledEquiv moduleColour (.inl (0 : Fin 1)),
    (mem_doubled_iff moduleColour _).2 (Set.mem_univ _)⟩

/-- The doubled module colour has these two points. -/
theorem eq_addedPoint_or_eq_keptPoint (k : Points (doubled moduleColour.{u})) :
    k = addedPoint.1 ∨ k = keptPoint.1 := by
  obtain ⟨s, rfl⟩ := (doubledEquiv moduleColour).surjective k
  rcases s with j | ⟨j, hj⟩
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact Or.inr rfl
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact Or.inl rfl

/-- **The absorption of the module colour is free if, after each functor of a family that detects
coCartesian edges, it is coCartesian out of a pair of the values at the two colours.** -/
theorem hasFreeAbsorption_of_pair (hqU : InnerFibration qU) (hq : IsSymmetricMonoidal q)
    {O : Type*} (Φ : O → (U ⟶ V)) (hΦ : ∀ o, Φ o ≫ q = qU)
    (hΦc : ∀ o f, IsCoCartesianEdge qU f → IsCoCartesianEdge q ((Φ o).app _ f))
    (hdet : ∀ f, (∀ o, IsCoCartesianEdge q ((Φ o).app _ f)) → IsCoCartesianEdge qU f)
    (e : Edge a ((restrictNonAbsorbing qU).app _ d))
    (h : ∀ o, ∃ (W : V _⦋0⦌)
      (p₁ : Edge W ((Φ o).app _
        ((partMap a).app (op ⦋0⦌) (nerveEquiv.symm NonAbsorbing.algebraPoint))))
      (p₂ : Edge W ((Φ o).app _
        ((partMap a).app (op ⦋0⦌) (nerveEquiv.symm NonAbsorbing.module))))
      (ε : Edge W ((Φ o).app _
        ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm (doubled moduleColour)))))
      (f₁ : Edge W ((Φ o).app _
        ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm NonAbsorbing.algebraPoint.obj))))
      (f₂ α : Edge W ((Φ o).app _ ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm moduleColour)))),
      (IsCoCartesianEdge q p₁.edge ∧ q.app _ p₁.edge = ComposableArrows.mk₁
        (NonAbsorbing.index.map (NonAbsorbing.toPoint doubledModule addedPoint))) ∧
      (IsCoCartesianEdge q p₂.edge ∧ q.app _ p₂.edge = ComposableArrows.mk₁
        (NonAbsorbing.index.map (NonAbsorbing.toModule doubledModule keptPoint))) ∧
      Nonempty (Edge.CompStruct p₁ ((componentEdge e NonAbsorbing.algebraPoint).map (Φ o)) f₁) ∧
      Nonempty (Edge.CompStruct ε ((sectionEdge (splitMap d)
        (NonAbsorbing.toPoint doubledModule addedPoint).hom).map (Φ o)) f₁) ∧
      Nonempty (Edge.CompStruct p₂ ((componentEdge e NonAbsorbing.module).map (Φ o)) f₂) ∧
      Nonempty (Edge.CompStruct ε ((sectionEdge (splitMap d)
        (NonAbsorbing.toModule doubledModule keptPoint).hom).map (Φ o)) f₂) ∧
      Nonempty (Edge.CompStruct ε
        ((sectionEdge (splitMap d) (absorption moduleColour)).map (Φ o)) α) ∧
      IsCoCartesianEdge q α.edge) :
    HasFreeAbsorption e moduleColour := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have := hqU
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory U := quasicategory_of_innerFibration qU
  obtain ⟨c, hc'⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (componentEdge e doubledModule).toTruncated ≫
      HomotopyCategory.homMk (sectionEdge (splitMap d) (absorption moduleColour)).toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (componentEdge e doubledModule)
    (sectionEdge (splitMap d) (absorption moduleColour)) c).2 hc'.symm
  refine ⟨s.simplex, s.d₂, s.d₀, s.d₁.symm ▸ hdet _ fun o => ?_⟩
  obtain ⟨W, p₁, p₂, ε, f₁, f₂, α, ⟨hp₁, h₁⟩, ⟨hp₂, h₂⟩, ⟨k₁⟩, ⟨k₁'⟩, ⟨k₂⟩, ⟨k₂'⟩, ⟨kα⟩, hα⟩ :=
    h o
  obtain ⟨φ, hφ, hφε⟩ := exists_iso_of_projections hq (Φ o) (hΦ o) (hΦc o) e doubledModule
    ((congrArg (q.app _) p₁.src_eq.symm).trans ((δ_naturality_apply q 1 p₁.edge).trans
      ((congrArg (NFin.{u}.δ 1) h₁).trans (ComposableArrows.ext₀ rfl)))) ε fun i => by
    obtain ⟨k, rfl⟩ := (member doubledModule.obj).surjective i
    rcases eq_addedPoint_or_eq_keptPoint k with rfl | rfl
    · refine ⟨_, _, p₁, f₁, NonAbsorbing.isInertArrow_toPoint addedPoint, ?_, hp₁, ?_, ⟨k₁⟩,
        ⟨k₁'⟩⟩
      · exact congrArg ComposableArrows.mk₁ (NonAbsorbing.index_toPoint doubledModule addedPoint)
      · exact h₁.trans
          (congrArg ComposableArrows.mk₁ (NonAbsorbing.index_toPoint doubledModule addedPoint))
    · refine ⟨_, _, p₂, f₂, NonAbsorbing.isInertArrow_toModule keptPoint, ?_, hp₂, ?_, ⟨k₂⟩,
        ⟨k₂'⟩⟩
      · exact congrArg ComposableArrows.mk₁ (NonAbsorbing.index_toModule doubledModule keptPoint)
      · exact h₂.trans
          (congrArg ComposableArrows.mk₁ (NonAbsorbing.index_toModule doubledModule keptPoint))
  obtain ⟨ψ, hψ⟩ := TwoCells.exists_homMk_eq (inv φ)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff ψ α (c.map (Φ o))).2 (by
    rw [hψ, ← HomotopyCategory.homMk_comp_homMk (s.map (Φ o)).toTruncated,
      ← HomotopyCategory.homMk_comp_homMk kα.toTruncated, ← hφε, Category.assoc,
      IsIso.inv_hom_id_assoc])
  change IsCoCartesianEdge q (c.map (Φ o)).edge
  refine t.d₁ ▸ IsCoCartesianEdge.long_of_triangle hc.1 t.simplex (t.d₂.symm ▸ ?_)
    (t.d₀.symm ▸ hα)
  have hinv : V.IsInvertibleEdge ψ.edge :=
    (isInvertibleEdge_iff_isIso_homMk ψ).2 (hψ ▸ inferInstance)
  obtain ⟨I⟩ := hinv
  exact isCoCartesianEdge_of_invStruct q ⟨I⟩

end FieldTheoryResults.DefectTriple

end
