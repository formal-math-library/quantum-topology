/-
Free actions recognised on the pair of their algebra and their object.
-/
import Canon.Lemmas.InfinityCat.Monadicity.SplitSectionLimits
import Canon.Lemmas.InfinityCat.SectionKan.PointSections
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Free.PairCriterion

/-!
# Free actions

A map of sections without absorption to an action, given by sections on split families, is
universal when the map of pairs of an algebra and an object to which it corresponds is invertible
on the algebra and, at the module colour, coCartesian out of a pair followed by the absorption
(Lurie, *Higher algebra*, Proposition 4.2.4.2).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.toPairTarget`: a section without absorption as an algebra and an object.
* `FieldTheoryResults.DefectTriple.algebraLeg`, `objectLeg`: the two components of a map to it.
* `FieldTheoryResults.DefectTriple.isUniversalArrow_restrictNonAbsorbing_of_pairs`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.SectionKan ChainFactorization
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {U : SSet.{u}} (qU : U ⟶ NFin.{u})

/-- The value of a section at a vertex is its evaluation there. -/
theorem fullSectionsValue_comp_ι_evalVertex {X K S : SSet.{u}} [Quasicategory S] (q : X ⟶ S)
    (w : K ⟶ S)
    (P : Set (((ihom K).obj X) _⦋0⦌)) (k : K _⦋0⦌) :
    fullSectionsValue q w P k ≫ (fibre q (w.app _ k)).ι =
      (fullSections q w P).ι ≫ evalVertex X k := by
  rw [fullSectionsValue_comp_fibre_ι]
  ext n t
  rfl

/-- The evaluations of restricted maps. -/
theorem restrict_comp_evalVertex {X K K' : SSet.{u}} {A : ((ihom K').obj X).Subcomplex}
    {B : ((ihom K).obj X).Subcomplex} (b : (A : SSet.{u}) ⟶ B) {m : K ⟶ K'}
    (hb : b ≫ B.ι = A.ι ≫ (MonoidalClosed.pre m).app X) (k : K _⦋0⦌) {k' : K' _⦋0⦌}
    (hk : m.app _ k = k') :
    b ≫ B.ι ≫ evalVertex X k = A.ι ≫ evalVertex X k' := by
  subst hk
  rw [← Category.assoc, hb, Category.assoc, pre_evalVertex]

/-- The algebra colour, as a vertex of the families of algebra colours. -/
abbrev algebraVertex : (nerve NonAbsorbing.Algebras.{u}) _⦋0⦌ :=
  nerveEquiv.symm ⟨NonAbsorbing.algebraPoint, NonAbsorbing.isAlgebra_algebraPoint⟩

/-- The algebras paired with the objects at the module colour. -/
abbrev algebraObjectPairs : SSet.{u} :=
  (NonAbsorbing.algebraSections qU : SSet.{u}) ⊗
    (fibre qU ((nerveMap NonAbsorbing.index).app _ NonAbsorbing.moduleVertex) : SSet.{u})

/-- The value of the algebra of a pair at the algebra colour. -/
abbrev algebraValue : algebraObjectPairs qU ⟶ U :=
  fst _ _ ≫ fullSectionsValue qU _ _ algebraVertex ≫ (fibre qU _).ι

/-- The object of a pair. -/
abbrev objectValue : algebraObjectPairs qU ⟶ U :=
  snd _ _ ≫ (fibre qU _).ι

/-- A section without absorption as an algebra and an object. -/
abbrev toPairTarget : (NonAbsorbing.keepingSections qU : SSet.{u}) ⟶ algebraObjectPairs qU :=
  lift (NonAbsorbing.restrictAlgebras qU) (NonAbsorbing.moduleValue qU)

/-- The algebra of a section without absorption has its value at the algebra colour. -/
theorem toPairTarget_algebraValue : toPairTarget qU ≫ algebraValue qU =
    (NonAbsorbing.keepingSections qU).ι ≫
      evalVertex U (nerveEquiv.symm NonAbsorbing.algebraPoint) := by
  have h : (nerveMap NonAbsorbing.algebraInclusion.{u}).app _ algebraVertex =
      (nerveEquiv.symm NonAbsorbing.algebraPoint : (nerve NonAbsorbing.{u}) _⦋0⦌) :=
    ComposableArrows.ext₀ rfl
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  rw [← Category.assoc, lift_fst, fullSectionsValue_comp_ι_evalVertex, ← Category.assoc]
  refine (congrArg (· ≫ evalVertex U algebraVertex) (SectionKan.restrict_ι _ _ _)).trans ?_
  rw [Category.assoc, pre_evalVertex, h]

/-- The object of a section without absorption is its value at the module colour. -/
theorem toPairTarget_objectValue : toPairTarget qU ≫ objectValue qU =
    (NonAbsorbing.keepingSections qU).ι ≫
      evalVertex U (nerveEquiv.symm NonAbsorbing.module) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  rw [← Category.assoc, lift_snd]
  exact fullSectionsValue_comp_ι_evalVertex _ _ _ _

/-- Restriction to non-absorbing morphisms keeps the values. -/
theorem restrictNonAbsorbing_evalVertex (Y : NonAbsorbing.{u}) :
    restrictNonAbsorbing qU ≫ (NonAbsorbing.keepingSections qU).ι ≫
        evalVertex U (nerveEquiv.symm Y) =
      (splitKeepingSections qU).ι ≫ evalVertex U (nerveEquiv.symm Y.obj) :=
  restrict_comp_evalVertex (restrictNonAbsorbing qU) (SectionKan.restrict_ι _ _ _) _
    (ComposableArrows.ext₀ rfl)

variable {qU}

/-- The evaluation of a vertex is the value of its map. -/
theorem evalVertex_app_vertex {X K : SSet.{u}} (k : K _⦋0⦌) (x : ((ihom K).obj X) _⦋0⦌) :
    (evalVertex X k).app _ x = ((homVertexEquiv K X).symm x).app _ k := by
  rw [show (homVertexEquiv K X).symm x = (homVertexEquiv K X).symm
      ((𝟙 ((ihom K).obj X) : _ ⟶ _).app _ x) from rfl,
    homVertexEquiv_symm_app_eq_lift_comp_uncurry, evalVertex, MonoidalClosed.uncurry_id_eq_ev,
    NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  refine congrArg (fun z => ((ihom.ev K).app X).app (op ⦋0⦌) z) ?_
  exact Prod.ext (SSet.const_app_vertex k x) (SSet.const_app_vertex x k).symm

/-- The value of a section at the algebra colour, in the pair of its restrictions. -/
theorem app_algebraValue (d : (splitKeepingSections qU : SSet.{u}) _⦋0⦌) :
    (algebraValue qU).app _ ((restrictNonAbsorbing qU ≫ toPairTarget qU).app _ d) =
      (splitMap d).app (op ⦋0⦌) (nerveEquiv.symm NonAbsorbing.algebraPoint.obj) := by
  rw [← NatTrans.comp_app_apply, Category.assoc, toPairTarget_algebraValue,
    restrictNonAbsorbing_evalVertex]
  exact evalVertex_app_vertex _ _

/-- The value of a section at the module colour, in the pair of its restrictions. -/
theorem app_objectValue (d : (splitKeepingSections qU : SSet.{u}) _⦋0⦌) :
    (objectValue qU).app _ ((restrictNonAbsorbing qU ≫ toPairTarget qU).app _ d) =
      (splitMap d).app (op ⦋0⦌) (nerveEquiv.symm moduleColour) := by
  rw [← NatTrans.comp_app_apply, Category.assoc, toPairTarget_objectValue,
    restrictNonAbsorbing_evalVertex]
  exact evalVertex_app_vertex _ _

variable {d : (splitKeepingSections qU : SSet.{u}) _⦋0⦌}

/-- The algebra component of a map to the pair of a section. -/
def algebraLeg {x : (algebraObjectPairs qU) _⦋0⦌}
    (c : Edge x ((restrictNonAbsorbing qU ≫ toPairTarget qU).app _ d)) :
    Edge ((algebraValue qU).app _ x)
      ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm NonAbsorbing.algebraPoint.obj)) :=
  (c.map (algebraValue qU)).ofEq rfl (app_algebraValue d)

/-- The object component of a map to the pair of a section. -/
def objectLeg {x : (algebraObjectPairs qU) _⦋0⦌}
    (c : Edge x ((restrictNonAbsorbing qU ≫ toPairTarget qU).app _ d)) :
    Edge ((objectValue qU).app _ x) ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm moduleColour)) :=
  (c.map (objectValue qU)).ofEq rfl (app_objectValue d)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A coCartesian edge followed by an invertible edge over an identity is coCartesian over the
same arrow. -/
theorem exists_coCartesian_comp_invertible (hq : InnerFibration q) [Quasicategory V]
    {w b b' : V _⦋0⦌}
    (p : Edge w b) (hp : IsCoCartesianEdge q p.edge) (j : Edge b b')
    (hj : IsIso (HomotopyCategory.homMk j.toTruncated))
    (hj₀ : ∃ z, q.app _ j.edge = NFin.{u}.σ 0 z) :
    ∃ r : Edge w b', IsCoCartesianEdge q r.edge ∧ q.app _ r.edge = q.app _ p.edge ∧
      HomotopyCategory.homMk p.toTruncated ≫ HomotopyCategory.homMk j.toTruncated =
        HomotopyCategory.homMk r.toTruncated := by
  have := hq
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk p.toTruncated ≫ HomotopyCategory.homMk j.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff p j r).2 hr.symm
  obtain ⟨I⟩ := (isInvertibleEdge_iff_isIso_homMk j).2 hj
  refine ⟨r, s.d₁ ▸ IsCoCartesianEdge.long_of_triangle hq s.simplex (s.d₂.symm ▸ hp)
    (s.d₀.symm ▸ isCoCartesianEdge_of_invStruct q ⟨I⟩), ?_, hr.symm⟩
  obtain ⟨z, hz⟩ := hj₀
  have hz' : z = NFin.{u}.δ 0 (q.app _ p.edge) := by
    refine (δ_comp_σ_succ_apply (i := 0) z).symm.trans ((congrArg (NFin.{u}.δ 1) hz.symm).trans ?_)
    refine ((δ_naturality_apply q 1 j.edge).symm.trans ?_).trans (δ_naturality_apply q 0 p.edge)
    exact congrArg (q.app _) (j.src_eq.trans p.tgt_eq.symm)
  have e : q.app _ s.simplex = NFin.{u}.σ 1 (q.app _ p.edge) := nerve_ext_two
    (((δ_naturality_apply q 2 s.simplex).symm.trans (congrArg (q.app _) s.d₂)).trans
      (δ_comp_σ_succ_apply (i := 1) (q.app _ p.edge)).symm)
    (((δ_naturality_apply q 0 s.simplex).symm.trans ((congrArg (q.app _) s.d₀).trans
      (hz.trans (congrArg (NFin.{u}.σ 0) hz')))).trans
      (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl (q.app _ p.edge)).symm)
  exact (congrArg (q.app _) s.d₁).symm.trans ((δ_naturality_apply q 1 s.simplex).trans
    ((congrArg (NFin.{u}.δ 1) e).trans (δ_comp_σ_self_apply (i := 1) (q.app _ p.edge))))

/-- The edges of the values of pairs lie over identities. -/
theorem exists_app_eq_σ {X W S : SSet.{u}} (f : W ⟶ X) (p : X ⟶ S) {z : S _⦋0⦌}
    (h : f ≫ p = SSet.const z) (e : W _⦋1⦌) : ∃ z', p.app _ (f.app _ e) = S.σ 0 z' :=
  ⟨z, (ConcreteCategory.congr_hom (NatTrans.congr_app h _) e).trans (const_app_one _ _)⟩

/-- **A map of sections without absorption is universal when the map of pairs to which it
corresponds is invertible on the algebra and coCartesian at the absorption out of pairs**, after
each functor of a family that detects coCartesian edges. -/
theorem isUniversalArrow_restrictNonAbsorbing_of_pairs (hqU : IsSymmetricMonoidal qU) (hq : IsSymmetricMonoidal q)
    {O : Type*} (Φ : O → (U ⟶ V)) (hΦ : ∀ o, Φ o ≫ q = qU)
    (hΦc : ∀ o f, IsCoCartesianEdge qU f → IsCoCartesianEdge q ((Φ o).app _ f))
    (hdet : ∀ f, (∀ o, IsCoCartesianEdge q ((Φ o).app _ f)) → IsCoCartesianEdge qU f)
    {x : (algebraObjectPairs qU) _⦋0⦌}
    (c : Edge x ((restrictNonAbsorbing qU ≫ toPairTarget qU).app _ d))
    {a : (NonAbsorbing.keepingSections qU : SSet.{u}) _⦋0⦌}
    (e : Edge a ((restrictNonAbsorbing qU).app _ d)) (j : Edge x ((toPairTarget qU).app _ a))
    (hj : InfinityCat.IsInvertibleEdge j) (s : Edge.CompStruct j (e.map (toPairTarget qU)) c)
    (halg : U.IsInvertibleEdge (algebraLeg c).edge)
    (h : ∀ o, ∃ (W : V _⦋0⦌)
      (p₁ : Edge W ((Φ o).app _ ((algebraValue qU).app _ x)))
      (p₂ : Edge W ((Φ o).app _ ((objectValue qU).app _ x)))
      (ε : Edge W ((Φ o).app _
        ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm (doubled moduleColour)))))
      (f₁ : Edge W ((Φ o).app _
        ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm NonAbsorbing.algebraPoint.obj))))
      (f₂ α : Edge W ((Φ o).app _ ((splitMap d).app (op ⦋0⦌) (nerveEquiv.symm moduleColour)))),
      (IsCoCartesianEdge q p₁.edge ∧ q.app _ p₁.edge = ComposableArrows.mk₁
        (NonAbsorbing.index.map (NonAbsorbing.toPoint doubledModule addedPoint))) ∧
      (IsCoCartesianEdge q p₂.edge ∧ q.app _ p₂.edge = ComposableArrows.mk₁
        (NonAbsorbing.index.map (NonAbsorbing.toModule doubledModule keptPoint))) ∧
      Nonempty (Edge.CompStruct p₁ ((algebraLeg c).map (Φ o)) f₁) ∧
      Nonempty (Edge.CompStruct ε ((sectionEdge (splitMap d)
        (NonAbsorbing.toPoint doubledModule addedPoint).hom).map (Φ o)) f₁) ∧
      Nonempty (Edge.CompStruct p₂ ((objectLeg c).map (Φ o)) f₂) ∧
      Nonempty (Edge.CompStruct ε ((sectionEdge (splitMap d)
        (NonAbsorbing.toModule doubledModule keptPoint).hom).map (Φ o)) f₂) ∧
      Nonempty (Edge.CompStruct ε
        ((sectionEdge (splitMap d) (absorption moduleColour)).map (Φ o)) α) ∧
      IsCoCartesianEdge q α.edge) :
    IsUniversalArrow (restrictNonAbsorbing qU) e := by
  have := hqU.isCoCartesianFibration.1
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory U := quasicategory_of_innerFibration qU
  have : Quasicategory (NonAbsorbing.keepingSections qU : SSet.{u}) :=
    quasicategory_fullSections qU _ _
  have : Quasicategory (fibre qU ((nerveMap NonAbsorbing.index).app _
      NonAbsorbing.moduleVertex) : SSet.{u}) := quasicategory_fibre _ _
  have := quasicategory_fullSections qU (nerveMap NonAbsorbing.algebraInclusion ≫
    nerveMap NonAbsorbing.index) (NonAbsorbing.keepingSet qU NonAbsorbing.algebraInclusion)
  have : Quasicategory (algebraObjectPairs qU) := quasicategory_tensorObj _ _
  have hjiso : IsIso (HomotopyCategory.homMk j.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk j).1 ((isInvertibleEdge_iff_edge j).1 hj)
  -- the components of the map are the given ones up to the comparison
  let jA : Edge ((algebraValue qU).app _ x)
      ((partMap a).app (op ⦋0⦌) (nerveEquiv.symm NonAbsorbing.algebraPoint)) :=
    (j.map (algebraValue qU)).ofEq rfl (by
      rw [← NatTrans.comp_app_apply, toPairTarget_algebraValue]
      exact evalVertex_app_vertex _ _)
  let jM : Edge ((objectValue qU).app _ x)
      ((partMap a).app (op ⦋0⦌) (nerveEquiv.symm NonAbsorbing.module)) :=
    (j.map (objectValue qU)).ofEq rfl (by
      rw [← NatTrans.comp_app_apply, toPairTarget_objectValue]
      exact evalVertex_app_vertex _ _)
  have kA : Edge.CompStruct jA (componentEdge e NonAbsorbing.algebraPoint) (algebraLeg c) :=
    Edge.CompStruct.mk (s.map (algebraValue qU)).simplex (s.map (algebraValue qU)).d₂
      ((s.map (algebraValue qU)).d₀.trans (by
        change (toPairTarget qU ≫ algebraValue qU).app _ e.edge = _
        rw [toPairTarget_algebraValue]; rfl)) (s.map (algebraValue qU)).d₁
  have kM : Edge.CompStruct jM (componentEdge e NonAbsorbing.module) (objectLeg c) :=
    Edge.CompStruct.mk (s.map (objectValue qU)).simplex (s.map (objectValue qU)).d₂
      ((s.map (objectValue qU)).d₀.trans (by
        change (toPairTarget qU ≫ objectValue qU).app _ e.edge = _
        rw [toPairTarget_objectValue]; rfl)) (s.map (objectValue qU)).d₁
  have hmap : ∀ {W W' : SSet.{u}} [Quasicategory W] [Quasicategory W'] (f : W ⟶ W')
      {y z : W _⦋0⦌} (l : Edge y z), IsIso (HomotopyCategory.homMk l.toTruncated) →
      IsIso (HomotopyCategory.homMk (l.map f).toTruncated) := fun f _ _ l hl =>
    ((Truncated.mapHomotopyCategory ((truncation 2).map f)).mapIso
      (asIso (HomotopyCategory.homMk l.toTruncated))).isIso_hom
  have hjA : IsIso (HomotopyCategory.homMk jA.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk jA).1
      ((isInvertibleEdge_iff_isIso_homMk (j.map (algebraValue qU))).2 (hmap _ j hjiso))
  have hjM : IsIso (HomotopyCategory.homMk jM.toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk jM).1
      ((isInvertibleEdge_iff_isIso_homMk (j.map (objectValue qU))).2 (hmap _ j hjiso))
  have halg' : U.IsInvertibleEdge (absorbingComponent e NonAbsorbing.algebraPoint) := by
    refine (isInvertibleEdge_iff_isIso_homMk (componentEdge e _)).2 ?_
    have := (isInvertibleEdge_iff_isIso_homMk (algebraLeg c)).1 halg
    rw [← HomotopyCategory.homMk_comp_homMk kA.toTruncated] at this
    exact IsIso.of_isIso_comp_left (HomotopyCategory.homMk jA.toTruncated) _
  -- the pairs are moved along the comparison
  have hmod : HasFreeAbsorption e moduleColour := by
    refine hasFreeAbsorption_of_pair hqU.isCoCartesianFibration.1 hq Φ hΦ hΦc hdet e fun o => ?_
    obtain ⟨W, p₁, p₂, ε, f₁, f₂, α, ⟨hp₁, h₁⟩, ⟨hp₂, h₂⟩, ⟨k₁⟩, hk₁, ⟨k₂⟩, hk₂, hkα, hα⟩ := h o
    obtain ⟨r₁, hr₁, hr₁', hr₁''⟩ :=
      exists_coCartesian_comp_invertible hq.isCoCartesianFibration.1 p₁ hp₁
      (jA.map (Φ o)) (hmap (Φ o) jA hjA) (exists_app_eq_σ (algebraValue qU ≫ Φ o) q (by
        rw [Category.assoc, hΦ, Category.assoc, Category.assoc, fibre_ι_comp, comp_const,
          comp_const]) j.edge)
    obtain ⟨r₂, hr₂, hr₂', hr₂''⟩ :=
      exists_coCartesian_comp_invertible hq.isCoCartesianFibration.1 p₂ hp₂
      (jM.map (Φ o)) (hmap (Φ o) jM hjM) (exists_app_eq_σ (objectValue qU ≫ Φ o) q (by
        rw [Category.assoc, hΦ, Category.assoc]
        exact (congrArg (snd _ _ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)) j.edge)
    refine ⟨W, r₁, r₂, ε, f₁, f₂, α, ⟨hr₁, hr₁'.trans h₁⟩, ⟨hr₂, hr₂'.trans h₂⟩, ?_, hk₁, ?_, hk₂,
      hkα, hα⟩
    · refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_
      rw [← hr₁'', Category.assoc, HomotopyCategory.homMk_comp_homMk (kA.map (Φ o)).toTruncated]
      exact HomotopyCategory.homMk_comp_homMk k₁.toTruncated
    · refine (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_
      rw [← hr₂'', Category.assoc, HomotopyCategory.homMk_comp_homMk (kM.map (Φ o)).toTruncated]
      exact HomotopyCategory.homMk_comp_homMk k₂.toTruncated
  exact isUniversalArrow_restrictNonAbsorbing hqU e halg' hmod

end FieldTheoryResults.DefectTriple

end
