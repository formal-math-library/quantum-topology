import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.ChainFactorization.InertCubes
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.FurtherNotions.LittleCubes.InertSmash
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCoCartesian

/-!
# From the envelopes to the operads

In the operad of left modules, as in that of little cubes, the inert edges are those that are
coCartesian in the symmetric monoidal envelope.  So a functor of two variables that is symmetric
monoidal on the envelopes of left modules and of little cubes restricts to a bifunctor of operads.

## Main results

* `FieldTheoryResults.DefectTriple.isInertEdgeOver_moduleWord_iff`
* `FieldTheoryResults.DefectTriple.image_envelopeBifunctors_le`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- A morphism of words over an inert map multiplies nothing. -/
theorem exists_fibre_eq_singleton {X Y : SplitFamily.{u}} (f : X ⟶ Y)
    (hf : FinPtd.IsInert (ModuleFamily.indexFunctor.map f.hom)) (j : Fin Y.obj.points.1) :
    ∃ i, f.hom.1.1.fibre j = [i] := by
  obtain ⟨b, hb, hu⟩ := hf (Y.obj.index j)
  obtain ⟨i, rfl⟩ := X.property.2 b
  have hi : f.hom.1.1.map i = some j := by
    obtain ⟨j', hj', h⟩ := Option.map_eq_some_iff.1 ((f.hom.2 i).symm.trans hb)
    exact hj'.trans (congrArg some (Y.property.1 h))
  refine ⟨i, (List.perm_singleton.1 ?_)⟩
  refine (List.perm_ext_iff_of_nodup (f.hom.1.1.nodup_fibre j) (List.nodup_singleton i)).2
    fun i' => ?_
  rw [f.hom.1.1.mem_fibre, List.mem_singleton]
  refine ⟨fun h => X.property.1 (hu _ ?_), fun h => h ▸ hi⟩
  exact (f.hom.2 i').trans (congrArg (Option.map Y.obj.index) h)

/-- **A morphism of words over an inert map** is one that is coCartesian among all families. -/
theorem isCoCartesianEdge_iff_isInert {X Y : SplitFamily.{u}} (f : X ⟶ Y) :
    IsCoCartesianEdge moduleEnvelope (ComposableArrows.mk₁ f.hom) ↔
      FinPtd.IsInert (ModuleFamily.indexFunctor.map f.hom) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨ι, hι⟩ := exists_fibre_singleton f.hom h
    have hf : ∀ i j, f.hom.1.1.map i = some j ↔ i = ι j := fun i j => by
      rw [← f.hom.1.1.mem_fibre, hι, List.mem_singleton]
    intro a
    obtain ⟨j, rfl⟩ := Y.property.2 a
    refine ⟨X.obj.index (ι j), (f.hom.2 _).trans
      (congrArg (Option.map Y.obj.index) ((hf _ _).2 rfl)), fun b hb => ?_⟩
    obtain ⟨i, rfl⟩ := X.property.2 b
    obtain ⟨j', hj', e⟩ := Option.map_eq_some_iff.1 ((f.hom.2 i).symm.trans hb)
    exact congrArg X.obj.index ((hf i j).1 (hj'.trans (congrArg some (Y.property.1 e))))
  · choose ι hι using exists_fibre_eq_singleton f h
    exact ModuleFamily.isCoCartesianEdge_of_fibre_singleton _ ι hι

/-- The words of colours, which are the objects of the operad of left modules. -/
abbrev ModuleWord := SplitFamily.{u}

/-- The inclusion of the words of colours in all families. -/
abbrev ModuleWord.ι : ModuleWord.{u} ⥤ ModuleFamily.{u} :=
  ObjectProperty.ι _

/-- The structure map of the operad of left modules. -/
abbrev ModuleWord.proj : nerve ModuleWord.{u} ⟶ NFin.{u} :=
  nerveMap (ModuleWord.ι.{u} ⋙ ModuleFamily.indexFunctor)

/-- The functors of two variables over the smash product that preserve coCartesian edges. -/
def envelopeBifunctors {A B V : SSet.{u}} (p : A ⟶ NFin.{u}) (p' : B ⟶ NFin.{u})
    (q : V ⟶ NFin.{u}) : ((ihom (A ⊗ B)).obj V).Subcomplex :=
  fibre ((ihom (A ⊗ B)).map q) (homVertexEquiv _ _ (smashProj p p')) ⊓
    InfinityCat.fullSubcomplex ((ihom (A ⊗ B)).obj V) {F | ∀ (e : A _⦋1⦌) (e' : B _⦋1⦌),
      IsCoCartesianEdge p e → IsCoCartesianEdge p' e' →
        IsCoCartesianEdge q (((homVertexEquiv (A ⊗ B) V).symm F).app _ (e, e'))}

/-- The bifunctors of ∞-operads: the functors of two variables over the smash product that
preserve inert edges. -/
def inertBifunctors {A B V : SSet.{u}} (p : A ⟶ NFin.{u}) (p' : B ⟶ NFin.{u})
    (q : V ⟶ NFin.{u}) : ((ihom (A ⊗ B)).obj V).Subcomplex :=
  fibre ((ihom (A ⊗ B)).map q) (homVertexEquiv _ _ (smashProj p p')) ⊓
    InfinityCat.fullSubcomplex ((ihom (A ⊗ B)).obj V) {F | ∀ (e : A _⦋1⦌) (e' : B _⦋1⦌),
      IsInertEdgeOver p e → IsInertEdgeOver p' e' →
        IsInertEdgeOver q (((homVertexEquiv (A ⊗ B) V).symm F).app _ (e, e'))}

/-- **Inert edges between words of colours** are those coCartesian among all families. -/
theorem isInertEdgeOver_moduleWord_iff (e : (nerve ModuleWord.{u}) _⦋1⦌) :
    IsInertEdgeOver ModuleWord.proj e ↔
      IsCoCartesianEdge moduleEnvelope ((nerveMap ModuleWord.ι).app _ e) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [CategoryTheory.nerveMap_app_mk₁]
  refine ⟨fun h => (isCoCartesianEdge_iff_isInert f).2 h.1, fun h =>
    ⟨(isCoCartesianEdge_iff_isInert f).1 h, ?_⟩⟩
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (ModuleWord.ι ⋙ ModuleFamily.indexFunctor)
    f).2 fun Z g w hw => ?_
  obtain ⟨k, ⟨h₁, h₂⟩, hk⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff ModuleFamily.indexFunctor
    f.hom).1 h g.hom w hw
  exact ⟨ObjectProperty.homMk k, ⟨h₁, ObjectProperty.hom_ext _ h₂⟩, fun k' hk' =>
    ObjectProperty.hom_ext _ (hk k'.hom ⟨hk'.1, congrArg (·.hom) hk'.2⟩)⟩

/-- The inclusion of the words and the families of single cubes in the two envelopes. -/
abbrev operadPairs (d : ℕ) : nerve ModuleWord.{u} ⊗ (singleCubes.{u} d : SSet.{u}) ⟶
    nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u}) :=
  nerveMap ModuleWord.ι ⊗ₘ (singleCubes d).ι

/-- Functors that are symmetric monoidal in both variables restrict to bifunctors of ∞-operads. -/
theorem image_envelopeBifunctors_le (d : ℕ) {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    (envelopeBifunctors moduleEnvelope (cubeFamilies.proj.{u} d) q).image
        ((MonoidalClosed.pre (operadPairs d)).app V) ≤
      inertBifunctors ModuleWord.proj ((singleCubes d).ι ≫ cubeFamilies.proj.{u} d) q := by
  have hfib := HigherCat.image_fibre_pre_le (operadPairs d) q
    (smashProj moduleEnvelope (cubeFamilies.proj.{u} d))
  refine (Subcomplex.image_le_iff _ _ _).2 fun Δ x hx => ?_
  refine ⟨hfib _ ⟨x, hx.1, rfl⟩, (mem_fullSubcomplex_iff _).2 fun v e e' he he' => ?_⟩
  have hv := (vertex_mem_fibre_iff _ _ _).1 (Subfunctor.map _ v.op hx.1)
  have hvq := (homVertexEquiv_symm_ihom_map q _).symm.trans
    ((congrArg (homVertexEquiv _ _).symm hv).trans (Equiv.symm_apply_apply _ _))
  have key := (mem_fullSubcomplex_iff _).1 hx.2 v ((nerveMap ModuleWord.ι).app _ e) e'.1
    ((isInertEdgeOver_moduleWord_iff e).1 he) ((isInertEdgeOver_singleCubes_iff e').1 he')
  let w : (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u})) _⦋1⦌ :=
    ((nerveMap ModuleWord.ι).app _ e, e'.1)
  refine ⟨(congrArg NFin.IsInertEdge (ConcreteCategory.congr_hom
    (NatTrans.congr_app hvq (op ⦋1⦌)) w)).mpr ?_, key⟩
  exact FurtherNotions.SingleCube.isInert_smash _ he.1 he'.1

end FieldTheoryResults.DefectTriple

end
