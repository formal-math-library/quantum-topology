/-
Sections on the non-absorbing morphisms as pairs of algebras and objects.
-/
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.SectionKan.Sections
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.AlgebraModuleExtension

/-!
# Sections without absorption are an algebra and an object

Over a symmetric monoidal infinity-category the sections on the morphisms of split families that
absorb no algebra colour which keep coCartesian morphisms are, by restriction, pairs of such a map
on the families of algebra colours and an object at the module colour: the module colour carries no
operations (Lurie, *Higher algebra*, 4.2.4.4 and Lemma 3.1.3.4).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.NonAbsorbing.keepingSections`, `NonAbsorbing.restrictAlgebras`,
  `NonAbsorbing.moduleValue`.
* `NonAbsorbing.isEquivalence_restrictAlgebras_moduleValue`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.KanExtension

noncomputable section

namespace FieldTheoryResults.DefectTriple.NonAbsorbing

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- The maps on a category of non-absorbing morphisms, over the index, that keep coCartesian
morphisms. -/
abbrev keepingSet {Q : Type u} [Category.{0} Q] (G : Q ⥤ NonAbsorbing.{u}) :
    Set (((ihom (nerve Q)).obj V) _⦋0⦌) :=
  {s | KeepsCoCartesian q G ((homVertexEquiv (nerve Q) V).symm s)}

/-- The sections on the non-absorbing morphisms that keep coCartesian morphisms. -/
abbrev keepingSections : ((ihom (nerve NonAbsorbing.{u})).obj V).Subcomplex :=
  fullSections q (nerveMap index) (keepingSet q (𝟭 _))

/-- The maps on the families of algebra colours that keep coCartesian morphisms. -/
abbrev algebraSections : ((ihom (nerve Algebras.{u})).obj V).Subcomplex :=
  fullSections q (nerveMap algebraInclusion ≫ nerveMap index) (keepingSet q algebraInclusion)

/-- Restriction to the families of algebra colours. -/
def restrictAlgebras : (keepingSections q : SSet.{u}) ⟶ (algebraSections q : SSet.{u}) :=
  SectionKan.restrict (nerveMap algebraInclusion) rfl fun s hs _ a b f hf => by
    rw [homVertexEquiv_symm_pre_app]
    refine (congrArg (fun x => IsCoCartesianEdge q
      (((homVertexEquiv (nerve NonAbsorbing.{u}) V).symm s).app _ x))
        (nerveMap_app_mk₁ algebraInclusion f)).mpr ?_
    exact hs _ _ _ hf

/-- The value at the module colour. -/
abbrev moduleValue : (keepingSections q : SSet.{u}) ⟶
    (fibre q ((nerveMap index).app _ moduleVertex) : SSet.{u}) :=
  fullSectionsValue q (nerveMap index) (keepingSet q (𝟭 _)) moduleVertex

/-- **Sections on the non-absorbing morphisms are the pairs of a map on algebra colours and an
object at the module colour.** -/
theorem isEquivalence_restrictAlgebras_moduleValue (hq : IsSymmetricMonoidal q) :
    IsEquivalence (lift (restrictAlgebras q) (moduleValue q)) := by
  have := hq.isCoCartesianFibration.1
  have := SectionKan.quasicategory_fullSections q (nerveMap index) (keepingSet q (𝟭 _))
  have := SectionKan.quasicategory_fullSections q (nerveMap algebraInclusion ≫ nerveMap index)
    (keepingSet q algebraInclusion)
  have : Quasicategory (fibre q ((nerveMap index).app _ moduleVertex) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory ((algebraSections q : SSet.{u}) ⊗
      (fibre q ((nerveMap index).app _ moduleVertex) : SSet.{u})) :=
    quasicategory_tensorObj _ _
  refine isEquivalence_of_trivialFibration _ fun n => ⟨fun {u₀ v₀} sq => ?_⟩
  let A := algebraSections q
  let B := keepingSections q
  let W := fibre q ((nerveMap index).app _ moduleVertex)
  let G₀ : nerve NonAbsorbing.{u} ⊗ (∂Δ[n] : SSet.{u}) ⟶ V :=
    MonoidalClosed.uncurry (u₀ ≫ B.ι)
  let gA : nerve Algebras.{u} ⊗ (Δ[n] : SSet.{u}) ⟶ V :=
    MonoidalClosed.uncurry (v₀ ≫ fst _ _ ≫ A.ι)
  let m : (Δ[n] : SSet.{u}) ⟶ V := v₀ ≫ snd _ _ ≫ W.ι
  have hover : ∀ {Q : Type u} [Category.{0} Q] {v : nerve Q ⟶ NFin.{u}}
      {P : Set (((ihom (nerve Q)).obj V) _⦋0⦌)} {L : SSet.{u}}
      (l : L ⟶ (fullSections q v P : SSet.{u})),
      MonoidalClosed.uncurry (l ≫ (fullSections q v P).ι) ≫ q = fst _ _ ≫ v := by
    intro Q _ v P L l
    refine (comp_ihom_map_eq_const_iff _ _).1 ?_
    rw [Category.assoc, ← Subcomplex.homOfLE_ι (inf_le_left : fullSections q v P ≤ sections q v),
      Category.assoc, fibre_ι_comp, comp_const, comp_const]
  have hkeep : ∀ {Q : Type u} [Category.{0} Q] {G : Q ⥤ NonAbsorbing.{u}} {v : nerve Q ⟶ NFin.{u}}
      {L : SSet.{u}} (l : L ⟶ (fullSections q v (keepingSet q G) : SSet.{u})) (t : L _⦋0⦌),
      KeepsCoCartesian q G (lift (𝟙 _) (SSet.const t) ≫
        MonoidalClosed.uncurry (l ≫ (fullSections q v (keepingSet q G)).ι)) := by
    intro Q _ G v L l t
    rw [← homVertexEquiv_symm_app]
    exact (vertex_mem_fullSubcomplex_iff _).1 (l.app _ t).2.2
  have hsnd : ∀ {L : SSet.{u}} (l : L ⟶ (B : SSet.{u})),
      lift (SSet.const moduleVertex) (𝟙 L) ≫ MonoidalClosed.uncurry (l ≫ B.ι) =
        l ≫ moduleValue q ≫ W.ι := fun {L} l => by
    rw [MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc, Category.id_comp]
    ext d x
    rfl
  have hfst : ∀ {L : SSet.{u}} (l : L ⟶ (B : SSet.{u})),
      nerveMap algebraInclusion ▷ L ≫ MonoidalClosed.uncurry (l ≫ B.ι) =
        MonoidalClosed.uncurry (l ≫ restrictAlgebras q ≫ A.ι) := fun {L} l => by
    have e : restrictAlgebras q ≫ A.ι =
        B.ι ≫ (MonoidalClosed.pre (nerveMap algebraInclusion)).app V :=
      SectionKan.restrict_ι _ _ _
    rw [e]
    exact (MonoidalClosed.uncurry_pre_app (Y := L) (X := V) (l ≫ B.ι)
      (nerveMap algebraInclusion)).symm
  obtain ⟨G, hGq, hGA, hGm, hGk, hG⟩ := exists_extension_algebra_module hq
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) gA (hover (v₀ ≫ fst _ _)) m
    ((congrArg (fun φ => v₀ ≫ snd _ _ ≫ φ) (fibre_ι_comp _ _)).trans
      ((congrArg (v₀ ≫ ·) (comp_const _ _)).trans (comp_const _ _)))
    G₀ (hover u₀) (by
      rw [hfst, ← MonoidalClosed.uncurry_natural_left]
      exact congrArg MonoidalClosed.uncurry (congrArg (· ≫ fst _ _ ≫ A.ι) sq.w)) (by
      rw [hsnd]
      exact congrArg (· ≫ snd _ _ ≫ W.ι) sq.w)
    (hkeep (v₀ ≫ fst _ _)) (hkeep u₀)
  have hl : Subcomplex.range (MonoidalClosed.curry G) ≤ B := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun t => ?_)
    · refine (comp_ihom_map_eq_const_iff _ _).2 ?_
      rw [MonoidalClosed.uncurry_curry]
      exact hGq
    · change KeepsCoCartesian q _ _
      rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry]
      exact hGk t
  refine ⟨⟨⟨Subcomplex.lift _ hl, ?_, ?_⟩⟩⟩
  · rw [← cancel_mono B.ι]
    apply MonoidalClosed.uncurry_injective
    rw [Category.assoc, Subcomplex.lift_ι, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, hG]
  · have hG' : MonoidalClosed.uncurry (Subcomplex.lift _ hl ≫ B.ι) = G := by
      rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
    rw [comp_lift]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, ← cancel_mono A.ι]
      apply MonoidalClosed.uncurry_injective
      rw [Category.assoc, Category.assoc, ← hfst, hG', hGA]
    · rw [lift_snd]
      refine (cancel_mono W.ι).1 ?_
      exact (((Category.assoc _ _ _).trans ((hsnd _).symm.trans
        ((congrArg (lift (SSet.const moduleVertex) (𝟙 _) ≫ ·) hG').trans hGm))).trans
          (Category.assoc _ _ _).symm)

end FieldTheoryResults.DefectTriple.NonAbsorbing

end
