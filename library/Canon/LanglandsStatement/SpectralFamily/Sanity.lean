import Canon.DerivedGeometry.NegatedSheaves
import Canon.InfinityCat.CorrespondenceFibre.Sanity
import Canon.LanglandsStatement.LocalSystemPoints.ModuleIdentity
import Canon.LanglandsStatement.LocalSystemPoints.Sanity
import Canon.LanglandsStatement.SpectralFamily
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces
import Canon.Lemmas.LanglandsTheory.SpectralFibre.FromSheaves
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.ModuleFibre.ColourActions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.HeckeAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.LabelPullback
import Canon.Lemmas.SatakeTheory.Tori.Fibres.SheavesWithoutTuple
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.Colimit
import Canon.Lemmas.InfinityCat.PrLLimits.ColimitClause
import Canon.Lemmas.InfinityCat.UnitVertexObject

/-!
# Tests for the family of sheaves on spectral spaces

* The family is a coCartesian fibration over the operators, so that the operations of Hecke actions
  act on its fibres, by pullback and tensor product, and the fibre over the module without labels is
  the infinity-category of sheaves on the prestack of local systems.
* Over a Hecke colour and the module are the pairs of a sheaf `V` on the maps to `W` from formal
  neighbourhoods of points and a sheaf `M` on local systems.  The colour acts by `ev^* V ⊗ p^* M` on
  local systems with these points, and the operation that forgets it gives `p^* M`.
* The localisation functor `(id × p)_! ev^*` of the source comes from the family: act on the
  structure sheaf, then take the left adjoint of the operation that gives the module labels.
* Over every tuple of colours there are objects, the free modules.
* A sheaf on the prestack of local systems gives an object over the module without labels with
  its modules at the local systems.
* With values in a prestack without points a scheme with a rational point has one object over the
  module without labels, and one over a Hecke colour, while a base colour sees the tuples alone and
  has more.
* For a point and two values some object over the module has different modules at the two local
  systems, so the objects are not modules on the tuples alone.
-/

namespace LanglandsStatement.SpectralFamilySanity

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
open RepresentationFamilyFixtures LanglandsSpectral
open LocalSystemPointsSanity hiding twoPoints

noncomputable section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The points at which an object over a tuple of colours has its modules: points over the parts of
the tuple, each with a local system and a dg algebra. -/
abbrev pointsOver (Y : HeckeActionOperad.{u + 1}) : SSet.{u + 1} :=
  partPoints (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
    localSystemPoints.toOperation X W) (constChain Y 0)

/-- The object of free modules over a tuple of colours, in one of two degrees. -/
def freeObject (σ : ComposableArrows HeckeActionOperad.{u + 1} 0) (b : Bool) :
    (spectralFamily X W) _⦋0⦌ :=
  casesObject _ _ σ (SSet.const ⟨b⟩)

/-- Over every tuple of colours there is an object. -/
theorem exists_object (σ : ComposableArrows HeckeActionOperad.{u + 1} 0) :
    ∃ F : (spectralFamily X W) _⦋0⦌, (spectralFamily.proj X W).app _ F = σ :=
  ⟨freeObject X W σ true, rfl⟩

/-- The family is a coCartesian fibration: along every operation of Hecke actions an object has an
image, and compositions of operations are respected. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (spectralFamily.proj X W) :=
  LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W

/-- **The operations act by pullback and tensor product**: along every operation an object has a
coCartesian transport all of whose values are coCartesian edges of modules, the value at the
output being the tensor product of the pullbacks of the inputs. -/
theorem exists_transport_values (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
    (F : (spectralFamily X W) _⦋0⦌) (hF : (spectralFamily.proj X W).app _ F =
      σ.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor) :
    ∃ e : (spectralFamily X W) _⦋1⦌,
      (spectralFamily.proj X W).app _ e = σ ∧ (spectralFamily X W).δ 1 e = F ∧
      IsCoCartesianEdge (spectralFamily.proj X W) e ∧
      ∀ z, IsCoCartesianEdge (moduleFamilyProj k) (e.2.1.app (op ⦋1⦌) z) := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hW := LanglandsTheory.SpectralFibration.leftFibrations_dgPointsOver X W
  have hO := LanglandsTheory.SpectralFibration.liftsAlongOutputs_localSystemPoints X W
  have hpart := hasPartitionExtensions_of_isCoCartesianFamily hm
  obtain ⟨σ₀, s₀, hs₀⟩ := F
  obtain rfl : σ.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor = σ₀ :=
    hF.symm
  obtain ⟨G, hGp, hGM, hG₀⟩ := exists_coCartesian_section hW hO hm.1 hpart σ hs₀
  exact ⟨⟨σ, G, hGp, fun z _ => hGM z⟩, rfl, congrArg (Sigma.mk _) (Subtype.ext hG₀),
    isCoCartesianEdge_of_extends hm.1 (extendsFromSpines_of_leftFibration hW hm.1 hpart)
      (extendsFromEdge_of_coCartesian hW hO hm.1 hpart (e := ⟨σ, G, hGp, fun z _ => hGM z⟩) hGM),
    hGM⟩

/-- The fibre over the module without labels is the infinity-category of sheaves on the prestack of
local systems. -/
theorem exists_isEquivalence_fibre :
    ∃ F : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⟶
      fibre (spectralFamily.proj X W) (nerveEquiv.symm (moduleObject.{u + 1} 0)), IsEquivalence F :=
  ⟨_, LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X W⟩

section Action

open DerivedGeometry.Prestack SatakeTheory
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels wholeObj)

attribute [local instance] quasicategory_dgAlgebra

/-- The sheaves on a prestack with their tensor product. -/
abbrev monoidalSheaves (Y : Prestack k) : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩

/-- **Over the module with `n` labels are the sheaves on local systems with `n` points** of the
curve, and a map of labels pulls them back along the map of tuples. -/
theorem areNaturallyEquivalent_relabel {m n : ℕ} (f : moduleObject.{u + 1} m ⟶ moduleObject n)
    {F} (hF : IsAssociatedFunctor (spectralFamily.proj X W) (nerve.edgeMk f) F) :
    IsEquivalence (fromTupleSheaves X W m) ∧
      AreNaturallyEquivalent (fromTupleSheaves X W m ≫ F)
        (underlyingPullback (tupleChange X W fun i => ULift.up (f.label i.down)) ≫
          fromTupleSheaves X W n) := by
  refine ⟨isEquivalence_fromTupleSheaves X W m,
    (carries_comp hF _).unique (isCoCartesianFibration_proj X W) ?_⟩
  have h := carries_labelPullback (X := X) (W := W) f (M := 𝟙 _) (areNaturallyEquivalent_refl _)
  rwa [Category.id_comp, Category.id_comp] at h

/-- Forgetting the Hecke colour beside the module without labels. -/
abbrev forgetHecke (n : ℕ) : heckeObject.{u + 1} n ⟶ moduleObject 0 :=
  ModuleFibre.forgetColours (wholeObj.{u} n) 0

/-- The module without labels gets some. -/
abbrev addLabels (n : ℕ) : moduleObject.{u + 1} 0 ⟶ moduleObject n :=
  ModuleFibre.relabelModule (moduleObject.{u + 1} 0).points Fin.elim0

/-- The colour is forgotten before the module gets its labels. -/
theorem forgetHecke_comp_addLabels (n : ℕ) :
    forgetHecke.{u} n ≫ addLabels (n + 1) = projectionMap n :=
  LanglandsTheory.hom_moduleObject_ext rfl (fun (a : Fin 1) =>
      compAct_of_none (forgetHecke n) (addLabels (n + 1)) (a := a) rfl)
    (funext fun i => Fin.elim0 i) fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

/-- Over a Hecke colour and the module are the pairs of a sheaf on the maps to `W` from formal
neighbourhoods and one on local systems. -/
theorem exists_heckePair (n : ℕ) :
    ∃ P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⊗
        (QCoh (localSystems X W) : SSet.{u + 1}) ⟶
        fibre (spectralFamily.proj X W) (nerveEquiv.symm (heckeObject n)),
      IsEquivalence P ∧ IsPair (spectralFamily.keepColours_proj X W) (forgetHecke n)
        (fst _ _ ≫ fromSpreadSheaves X W n) (snd _ _ ≫ spectralFamily.fromSheaves X W) P := by
  have hq := isCoCartesianFibration_proj X W
  have := hq.1
  have hqR := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have hid := identifiesFibre_spectralFamily X W (forgetHecke n) rfl (fun _ => rfl)
    Function.bijective_id
  obtain ⟨P, hP⟩ := exists_isPair (spectralFamily.keepColours_proj X W) hq hqR hid
    (fst (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})
      (QCoh (localSystems X W) : SSet.{u + 1}) ≫ fromSpreadSheaves X W n)
    (snd _ _ ≫ spectralFamily.fromSheaves X W)
  refine ⟨P, ?_, hP⟩
  obtain ⟨F, hF, he⟩ := hid
  obtain ⟨-, -, -⟩ := id he
  have hL := isEquivalence_fromSpreadSheaves X W n
  have hM := LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X W
  have : SSet.Quasicategory (fibre (representationFamily.proj X W)
    (nerveEquiv.symm (heckeObject.{u + 1} n).points) : SSet.{u + 1}) := hL.2.1
  have := hM.2.1
  refine he.of_comp_right (IsEquivalence.of_areNaturallyEquivalent
    (LanglandsTheory.isEquivalence_tensorHom hL hM) ?_)
  have e : (fromSpreadSheaves X W n ⊗ₘ spectralFamily.fromSheaves X W) =
      lift (fst _ _ ≫ fromSpreadSheaves X W n) (snd _ _ ≫ spectralFamily.fromSheaves X W) := by
    ext <;> simp
  exact (congrArg₂ AreNaturallyEquivalent e (comp_lift _ _ _)).mpr
    (AreNaturallyEquivalent.prod_lift hP.1.symm (hP.2.unique hq (carries_comp hF P)))

/-- **Representations act on sheaves on local systems by `ev` and the tensor product.**  A sheaf
`V` on the maps to `W` from formal neighbourhoods of `n + 1` points and a sheaf `M` on local systems
give an object over a Hecke colour and the module, and every object is of this kind.  The operation
by which the colour acts sends it to the tensor product of the pullback of `V` along the restriction
of local systems to the neighbourhoods and the pullback of `M` along the projection; the operation
that forgets the colour sends it to the latter. -/
theorem exists_heckeAction (n : ℕ) :
    ∃ P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⊗
        (QCoh (localSystems X W) : SSet.{u + 1}) ⟶
        fibre (spectralFamily.proj X W) (nerveEquiv.symm (heckeObject n)),
      IsEquivalence P ∧
      (∀ F T, IsAssociatedFunctor (spectralFamily.proj X W) (nerve.edgeMk (heckeMap n)) F →
        (monoidalSheaves (localSystemsWithTuples X W (Labels.{u} n))).IsTensorProduct T →
        AreNaturallyEquivalent (P ≫ F)
          ((underlyingPullback (restrictToTuple X W (Labels.{u} n)) ⊗ₘ
            underlyingPullback (forgetTuple X W (Labels.{u} n))) ≫ T ≫
              fromTupleSheaves X W (n + 1))) ∧
      ∀ G, IsAssociatedFunctor (spectralFamily.proj X W) (nerve.edgeMk (projectionMap n)) G →
        AreNaturallyEquivalent (P ≫ G) (snd _ _ ≫
          underlyingPullback (forgetTuple X W (Labels.{u} n)) ≫ fromTupleSheaves X W (n + 1)) := by
  obtain ⟨P, hP, h⟩ := exists_heckePair X W n
  have hq := isCoCartesianFibration_proj X W
  have := hq.1
  let V := fst (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})
    (QCoh (localSystems X W) : SSet.{u + 1})
  let M := snd (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})
    (QCoh (localSystems X W) : SSet.{u + 1})
  have h₀ : M ≫ spectralFamily.fromSheaves X W =
      (M ≫ underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0)))) ≫ fromTupleSheaves X W 0 := by
    rw [Category.assoc, ← fromSheaves_eq]
  have hM (φ : ULift.{u} (Fin 0) → Labels.{u} n) :
      (M ≫ underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0)))) ≫
        underlyingPullback (tupleChange X W φ) =
        M ≫ underlyingPullback (forgetTuple X W (Labels.{u} n)) :=
    (Category.assoc _ _ _).trans (congrArg (M ≫ ·) ((underlyingPullback_comp _ _).symm.trans
      (congrArg underlyingPullback (tupleChange_forgetTuple X W _))))
  refine ⟨P, hP, fun F T hF hT => ?_, fun G hG => ?_⟩
  · have hV : V ≫ underlyingPullback (restrictToPoints X W (id : Fin (n + 1) → _)) =
        V ≫ underlyingPullback (restrictToTuple X W (Labels.{u} n)) :=
      congrArg (fun φ => V ≫ underlyingPullback φ)
        ((congrArg (· ≫ restrictToTuple X W (Labels.{u} n)) (tupleChange_id X W)).trans
          (Category.id_comp _))
    obtain ⟨x, r, t, ht⟩ := exists_isPointwiseTensorOf_pair hT (areNaturallyEquivalent_refl
      (lift (V ≫ underlyingPullback (restrictToTuple X W (Labels.{u} n)))
        (M ≫ underlyingPullback (forgetTuple X W (Labels.{u} n))) ≫ T))
    have key := carries_heckeAction (f := heckeMap.{u + 1} n) (e := id) rfl (h₀ ▸ h)
      ((congrArg₂ (fun a b => IsPointwiseTensorOf (qcohProj
        (localSystemsWithTuples X W (Labels.{u} n))) ![a, b] x r _ t) hV (hM _)).mpr ht)
    have e : (underlyingPullback (restrictToTuple X W (Labels.{u} n)) ⊗ₘ
        underlyingPullback (forgetTuple X W (Labels.{u} n))) =
        lift (V ≫ underlyingPullback (restrictToTuple X W (Labels.{u} n)))
          (M ≫ underlyingPullback (forgetTuple X W (Labels.{u} n))) := by
      ext <;> simp [V, M]
    exact (congrArg (AreNaturallyEquivalent (P ≫ F)) ((congrArg (· ≫ T ≫ _) e).trans
      (Category.assoc _ _ _).symm)).mpr ((carries_comp hF P).unique hq key)
  · have hL := carries_labelPullback (addLabels.{u} (n + 1)) ((congrArg (AreNaturallyEquivalent ·
      (M ≫ underlyingPullback (forgetTuple X W (Labels.{u} n)))) (hM _)).mpr
        (areNaturallyEquivalent_refl _))
    have hG' := h.2.comp (h₀ ▸ hL)
    rw [forgetHecke_comp_addLabels] at hG'
    exact (carries_comp hG P).unique hq hG'

/-- The same with both conditions on the pairs written out. -/
theorem exists_heckeAction_values (n : ℕ) :
    ∃ P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⊗
        (QCoh (localSystems X W) : SSet.{u + 1}) ⟶
        fibre (spectralFamily.proj X W) (nerveEquiv.symm (heckeObject n)),
      IsEquivalence P ∧
      (∀ F T, IsAssociatedFunctor (spectralFamily.proj X W) (nerve.edgeMk (heckeMap n)) F →
        (monoidalSheaves (localSystemsWithTuples X W (Labels.{u} n))).IsTensorProduct T →
        AreNaturallyEquivalent (P ≫ F)
          ((underlyingPullback (restrictToTuple X W (Labels.{u} n)) ⊗ₘ
            underlyingPullback (forgetTuple X W (Labels.{u} n))) ≫ T ≫
              fromTupleSheaves X W (n + 1))) ∧
      ∀ G, IsAssociatedFunctor (spectralFamily.proj X W) (nerve.edgeMk (projectionMap n)) G →
        AreNaturallyEquivalent (P ≫ G) (snd _ _ ≫
          underlyingPullback (forgetTuple X W (Labels.{u} n)) ≫ fromTupleSheaves X W (n + 1)) :=
  exists_heckeAction X W n

/-- The structure sheaf is neutral for a tensor product of sheaves. -/
theorem areNaturallyEquivalent_tensor_structureSheaf (Y : Prestack k) {T}
    (hT : (monoidalSheaves Y).IsTensorProduct T) :
    AreNaturallyEquivalent (lift (𝟙 _) (SSet.const (structureSheaf Y)) ≫ T) (𝟙 _) :=
  FoundationalLemmas.areNaturallyEquivalent_tensor_const hT
    ((isUnitVertex_structureSheaf Y).isUnitObject _)

variable {X W} in
/-- Of the pair of sheaves that `i` gives, the one on local systems is the structure sheaf. -/
def HasStructureSheaf {n : ℕ} (i : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
    fibre (spectralFamily.proj X W) (nerveEquiv.symm (heckeObject n))) : Prop :=
  ∀ G, IsAssociatedFunctor (spectralFamily.proj X W) (nerve.edgeMk (projectionMap n)) G →
    AreNaturallyEquivalent (i ≫ G)
      (SSet.const (structureSheaf (localSystemsWithTuples X W (Labels.{u} n))) ≫
        fromTupleSheaves X W (n + 1))

/-- The colour acts on the structure sheaf of the local systems by `ev^*`. -/
theorem exists_structureAction (n : ℕ) :
    ∃ i : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
        fibre (spectralFamily.proj X W) (nerveEquiv.symm (heckeObject n)),
      HasStructureSheaf i ∧
      ∀ F, IsAssociatedFunctor (spectralFamily.proj X W) (nerve.edgeMk (heckeMap n)) F →
        AreNaturallyEquivalent (i ≫ F) (underlyingPullback (restrictToTuple X W (Labels.{u} n)) ≫
          fromTupleSheaves X W (n + 1)) := by
  obtain ⟨P, -, hP, hQ⟩ := exists_heckeAction X W n
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct
    (monoidalSheaves (localSystemsWithTuples X W (Labels.{u} n)))
  have hO : SSet.const (structureSheaf (localSystems X W)) ≫
      underlyingPullback (forgetTuple X W (Labels.{u} n)) =
      (SSet.const (structureSheaf (localSystemsWithTuples X W (Labels.{u} n))) :
        (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶ _) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (Subtype.ext (pullback_structureSheaf _)))
  refine ⟨lift (𝟙 _) (SSet.const (structureSheaf (localSystems X W))) ≫ P, fun G hG => ?_,
    fun F hF => ?_⟩
  · refine (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm ?_).mp
      ((hQ G hG).comp_left (lift (𝟙 _) (SSet.const (structureSheaf (localSystems X W)))))
    rw [lift_snd_assoc, ← hO, Category.assoc]
  have h := (hP F T hF hT).comp_left (lift (𝟙 _) (SSet.const (structureSheaf (localSystems X W))))
  have e : lift (𝟙 _) (SSet.const (structureSheaf (localSystems X W))) ≫
      (underlyingPullback (restrictToTuple X W (Labels.{u} n)) ⊗ₘ
        underlyingPullback (forgetTuple X W (Labels.{u} n))) =
      underlyingPullback (restrictToTuple X W (Labels.{u} n)) ≫
        lift (𝟙 _) (SSet.const (structureSheaf (localSystemsWithTuples X W (Labels.{u} n)))) := by
    rw [lift_map, comp_lift, Category.id_comp, Category.comp_id, SSet.comp_const, hO]
  have := (isEquivalence_fromTupleSheaves X W (n + 1)).2.1
  have key := ((areNaturallyEquivalent_tensor_structureSheaf _ hT).comp_right
    (fromTupleSheaves X W (n + 1))).comp_left
      (underlyingPullback (restrictToTuple X W (Labels.{u} n)))
  have h' := (congrArg (AreNaturallyEquivalent _) (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ T ≫ fromTupleSheaves X W (n + 1)) e)).trans (Category.assoc _ _ _))).mp h
  exact (congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mpr (h'.trans
    ((congrArg (AreNaturallyEquivalent · _) (congrArg (_ ≫ ·) (Category.assoc _ _ _))).mp key))

/-- Left adjoints correspond under equivalences when their right adjoints do. -/
theorem areNaturallyEquivalent_leftAdjoints {C C' D D' : SSet.QCat.{u}} {F : D ⟶ C} {G : C ⟶ D}
    {F' : D' ⟶ C'} {G' : C' ⟶ D'} (a : InfinityCat.Adjunction F G)
    (a' : InfinityCat.Adjunction F' G') {s : C ⟶ C'} {t : D ⟶ D'} (hs : IsEquivalence s.hom)
    (ht : IsEquivalence t.hom) (h : AreNaturallyEquivalent (s.hom ≫ G'.hom) (G.hom ≫ t.hom)) :
    AreNaturallyEquivalent (t.hom ≫ F'.hom) (F.hom ≫ s.hom) := by
  have hC := C.property
  have hC' := C'.property
  have hD := D.property
  have hD' := D'.property
  obtain ⟨s', as, -, -, ⟨is⟩⟩ := exists_adjoints_of_isEquivalence hs
  obtain ⟨t', at', -, ⟨it⟩, -⟩ := exists_adjoints_of_isEquivalence ht
  obtain ⟨as⟩ := (Adjunction.nonempty_iff_bicategory s s').2 as
  obtain ⟨at'⟩ := (Adjunction.nonempty_iff_bicategory t t').2 at'
  have hs' : AreNaturallyEquivalent (s'.hom ≫ s.hom) (𝟙 C'.obj) :=
    areNaturallyEquivalent_of_isIso is.hom (hm := is.isIso_hom)
  have ht' : AreNaturallyEquivalent (𝟙 D.obj) (t.hom ≫ t'.hom) :=
    areNaturallyEquivalent_of_isIso it.hom (hm := it.isIso_hom)
  obtain ⟨b⟩ := Adjunction.nonempty_comp at' a'
  obtain ⟨c⟩ := Adjunction.nonempty_comp a as
  refine Adjunction.areNaturallyEquivalent_of_rightAdjoint b
    (nonempty_adjunction_of_areNaturallyEquivalent_right c ?_).some
  have h₁ := ht'.comp_left (s'.hom ≫ G.hom)
  have h₂ := (h.symm.comp_right t'.hom).comp_left s'.hom
  have h₃ := hs'.comp_right (G'.hom ≫ t'.hom)
  simp only [Category.assoc, Category.id_comp, Category.comp_id] at h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃)

/-- The sheaves on a prestack. -/
abbrev sheaves (Y : Prestack k) : SSet.QCat.{u + 1} :=
  ⟨QCoh Y, FoundationalLemmas.quasicategory_underlying (monoidalSheaves Y)⟩

/-- The objects of the family over a tuple of colours. -/
abbrev objectsOver (Y : HeckeActionOperad.{u + 1}) : SSet.QCat.{u + 1} :=
  ⟨fibre (spectralFamily.proj X W) (nerveEquiv.symm Y),
    have := (isCoCartesianFibration_proj X W).1; quasicategory_fibre _ _⟩

variable {X W} in
/-- `F` is the operation by which the Hecke colour acts. -/
def IsAction {n : ℕ}
    (F : objectsOver X W (heckeObject n) ⟶ objectsOver X W (moduleObject (n + 1))) : Prop :=
  IsAssociatedFunctor (spectralFamily.proj X W) (nerve.edgeMk (heckeMap n)) F.hom

variable {X W} in
/-- `L` is left adjoint to the operation that gives the module `n + 1` labels. -/
def RemovesLabels {n : ℕ}
    (L : objectsOver X W (moduleObject (n + 1)) ⟶ objectsOver X W (moduleObject 0)) : Prop :=
  ∃ A : objectsOver X W (moduleObject 0) ⟶ objectsOver X W (moduleObject (n + 1)),
    IsAssociatedFunctor (spectralFamily.proj X W) (nerve.edgeMk (addLabels (n + 1))) A.hom ∧
      Nonempty (InfinityCat.Adjunction L A)

variable {X W} in
/-- `p` is left adjoint to the pullback along the projection from local systems with `n + 1` points
to local systems. -/
def IsPushForward {n : ℕ}
    (p : sheaves (localSystemsWithTuples X W (Labels.{u} n)) ⟶ sheaves (localSystems X W)) : Prop :=
  Nonempty (InfinityCat.Adjunction p
    (ObjectProperty.homMk (underlyingPullback (forgetTuple X W (Labels.{u} n)))))

/-- **The localisation functor** `(id × p)_! ev^*` of the source comes from the family: a Hecke
colour acts on the structure sheaf, and the left adjoint of the operation that gives the module
labels is the push-forward. -/
theorem exists_localisation (n : ℕ) :
    ∃ i : sheaves (spreadPrestack X W (Labels.{u} n)) ⟶ objectsOver X W (heckeObject n),
      HasStructureSheaf i.hom ∧
      ∀ F L p, IsAction F → RemovesLabels L → IsPushForward p →
        AreNaturallyEquivalent (i ≫ F ≫ L).hom
          (underlyingPullback (restrictToTuple X W (Labels.{u} n)) ≫ p.hom ≫
            spectralFamily.fromSheaves X W) := by
  obtain ⟨i, hO, hi⟩ := exists_structureAction X W n
  refine ⟨ObjectProperty.homMk i, hO, fun F L p hF ⟨A, hA, ⟨a⟩⟩ ⟨b⟩ => ?_⟩
  let s : sheaves (localSystems X W) ⟶ objectsOver X W (moduleObject 0) :=
    ObjectProperty.homMk (spectralFamily.fromSheaves X W)
  let t : sheaves (localSystemsWithTuples X W (Labels.{u} n)) ⟶
      objectsOver X W (moduleObject (n + 1)) := ObjectProperty.homMk (fromTupleSheaves X W (n + 1))
  have hs : AreNaturallyEquivalent (s.hom ≫ A.hom)
      (underlyingPullback (forgetTuple X W (Labels.{u} n)) ≫ t.hom) := by
    have h := (areNaturallyEquivalent_relabel X W (addLabels.{u} (n + 1)) hA).2.comp_left
      (underlyingPullback (forgetTuple X W (ULift.{u} (Fin 0))))
    refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp h
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.hom) (fromSheaves_eq X W).symm)
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t.hom)
        ((underlyingPullback_comp _ _).symm.trans
          (congrArg underlyingPullback (tupleChange_forgetTuple X W _))))
  have hL : AreNaturallyEquivalent (t.hom ≫ L.hom) (p.hom ≫ s.hom) :=
    areNaturallyEquivalent_leftAdjoints b a
      (LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X W)
      (isEquivalence_fromTupleSheaves X W (n + 1)) hs
  have := (objectsOver X W (moduleObject 0)).property
  exact ((hi F.hom hF).comp_right L.hom).trans
    (hL.comp_left (underlyingPullback (restrictToTuple X W (Labels.{u} n))))

end Action

omit [CharZero k] in
variable {X} in
/-- At a point over a tuple where some point of `X` counts there is a value in `W`. -/
theorem nonempty_points {ρ : HeckeOperation.{u}} {A : (animatedAlgebras k) _⦋0⦌}
    (y : HeckeTuple X (ρ, reducedAlgebra A)) (z : testScheme (reducedAlgebra A) ⟶ X)
    (hz : slotSupports X (outputSlot ρ) y.1 z) (P : (localSystemPoints X W).left _⦋0⦌)
    (hP : (localSystemPoints X W).hom.app _ P = tuplePoint X ρ A y) : Nonempty (W.points _⦋0⦌) := by
  obtain ⟨Q, hQ⟩ := (counts_iff y z).2 hz
  let x : MappingSimplex (heckeSupport X)
    ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj) (op ⦋0⦌) := P
  have h : SSet.yonedaEquiv.symm Q ≫ (heckeSupport X).hom = x.base :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (hom_eq_tuplePoint_iff.2 ⟨_, hQ⟩).trans hP.symm)
  exact ⟨(pullback.fst W.proj (heckeTuples.toAlgebras X)).app _
    (mappingFibration.evalSimplex x (SSet.yonedaEquiv.symm Q) h)⟩

omit [CharZero k] in
/-- Over an operation of whose output every tuple has a point that counts nothing lies when `W` has
no points. -/
theorem isEmpty_partPoints (hW : IsEmpty (W.points _⦋0⦌)) (Y : HeckeActionOperad.{u + 1})
    (hY : ∀ (s : Slot Y) (R : CommAlgCat.{u} k) (y : Fin s.labels → (testScheme R ⟶ X)),
      ∃ z, slotSupports X s y z) :
    IsEmpty ((pointsOver X W Y) _⦋0⦌) := by
  refine ⟨fun q => hW.false (Nonempty.some ?_)⟩
  let ω : pullback (localSystemPoints.toAlgebras X W) (toAnimated k) ⟶ nerve HeckeOperation.{u} :=
    pullback.fst _ _ ≫ localSystemPoints.toOperation X W
  let c : ComposableArrows (SubOperation HeckeActionOperad.toFinPtd (constChain Y 0)) 0 :=
    (pullback.fst (nerveMap (SubOperation.toOperation (constChain Y 0))) ω).app _ q
  let P : (localSystemPoints X W).left _⦋0⦌ :=
    (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k)).app _
      ((pullback.snd (nerveMap (SubOperation.toOperation (constChain Y 0))) ω).app _ q)
  obtain ⟨⟨ρ, A⟩, y, h⟩ := exists_elementsOverMk reducedHeckeChains
    ((localSystemPoints X W).hom.app _ P)
  obtain rfl : ρ = ComposableArrows.mk₀
      ((SubOperation.toOperation (constChain Y 0)).obj (c.obj 0)) := by
    have h₁ : (nerveMap (SubOperation.toOperation (constChain Y 0))).app (op ⦋0⦌) c =
        (localSystemPoints.toOperation X W).app _ P :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := nerveMap (SubOperation.toOperation (constChain Y 0))) (g := ω)) (op ⦋0⦌)) q
    have h₂ : (localSystemPoints.toOperation X W).app _ P = ρ :=
      (congrArg (((heckeTuples X).hom ≫ fst _ _).app (op ⦋0⦌)) h).trans
        (congrArg Prod.fst (fst_elementsOverMk reducedHeckeChains (ρ, A) y))
    exact h₂.symm.trans (h₁.symm.trans (ComposableArrows.ext₀ rfl))
  obtain ⟨z, hz⟩ := hY _ _ y.down.1
  exact nonempty_points W y.down z hz P h

omit [CharZero k] in
/-- Where nothing lies over an object of the operad it has one object at most. -/
theorem subsingleton_of_isEmpty (Y : HeckeActionOperad.{u + 1})
    (hY : IsEmpty ((pointsOver X W Y) _⦋0⦌)) :
    Subsingleton ((fibre (spectralFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌) := by
  refine ⟨fun F G => Subtype.ext ?_⟩
  have hF := (InfinityCat.vertex_mem_fibre_iff _ _ _).1 F.2
  have hG := (InfinityCat.vertex_mem_fibre_iff _ _ _).1 G.2
  obtain ⟨⟨σ, f, hf⟩, hm⟩ := F
  obtain ⟨⟨τ, g, hg⟩, hm'⟩ := G
  obtain rfl : σ = constChain Y 0 := hF.trans (ComposableArrows.ext₀ rfl)
  obtain rfl : τ = constChain Y 0 := hG.trans (ComposableArrows.ext₀ rfl)
  refine CorrespondenceSimplex.ext _ _ (moduleFamilyProj k) rfl (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun z => ?_))
  exact hY.elim ((partPoints _ _).map (SimplexCategory.const ⦋0⦌ d.unop 0).op z)

omit [CharZero k] in
/-- Over the module without labels of a scheme with a rational point there is one object when `W`
has no points. -/
theorem subsingleton_module_of_isEmpty (s : Over.mk (𝟙 _) ⟶ X) (hW : IsEmpty (W.points _⦋0⦌)) :
    Subsingleton ((fibre (spectralFamily.proj X W) (nerveEquiv.symm (moduleObject.{u + 1} 0)) :
      SSet.{u + 1}) _⦋0⦌) := by
  refine subsingleton_of_isEmpty X W _ (isEmpty_partPoints X W hW _ fun t R _ => ?_)
  rcases t with a | i | _
  · exact Fin.elim0 a
  · exact Fin.elim0 i
  · exact ⟨Over.homMk (V := Over.mk (𝟙 (Spec (CommRingCat.of k)))) (testScheme R).hom
      (Category.comp_id _) ≫ s, trivial⟩

omit [CharZero k] in
/-- **Over a Hecke colour the sheaves live on maps to `W`**: when `W` has no points there is one
object over a Hecke colour and the module. -/
theorem subsingleton_hecke_of_isEmpty (s : Over.mk (𝟙 _) ⟶ X) (hW : IsEmpty (W.points _⦋0⦌))
    (n : ℕ) : Subsingleton ((fibre (spectralFamily.proj X W)
      (nerveEquiv.symm (colourObj.{u} (.whole n true))) : SSet.{u + 1}) _⦋0⦌) := by
  refine subsingleton_of_isEmpty X W _ (isEmpty_partPoints X W hW _ fun t R y => ?_)
  rcases t with a | i | _
  · exact ⟨y (0 : Fin (n + 1)), rfl,
      fun t => ⟨(0 : Fin (n + 1)), congrArg (_ ≫ ·) (Category.id_comp _).symm⟩⟩
  · exact Fin.elim0 i
  · exact ⟨Over.homMk (V := Over.mk (𝟙 (Spec (CommRingCat.of k)))) (testScheme R).hom
      (Category.comp_id _) ≫ s, trivial⟩

/-- The modules of a free object are the free modules of its degree. -/
theorem freeObject_value (Y : HeckeActionOperad.{u + 1}) (b : Bool)
    (q : (pointsOver X W Y) _⦋0⦌) :
    (freeObject X W (constChain Y 0) b).2.1.app _ q = (casesSection k).app _
      ((pullback.snd (nerveMap (SubOperation.toOperation (constChain Y 0)))
          (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
            localSystemPoints.toOperation X W) ≫ pullback.snd _ (toAnimated k)).app _ q, ⟨b⟩) :=
  Eq.trans (b := (casesSection k).app (op ⦋0⦌) (_,
      (SSet.const (⟨b⟩ : ULift.{u + 1} Bool) :
        partPoints _ (constChain Y 0) ⟶ boolSet.{u}).app _ q))
    rfl (congrArg (fun x => (casesSection k).app (op ⦋0⦌) (_, x)) (InfinityCat.const_app_zero _ _))

/-- Where something lies over an object of the operad it has two objects. -/
theorem exists_ne_of_point (Y : HeckeActionOperad.{u + 1})
    (q : (pointsOver X W Y) _⦋0⦌) :
    ∃ F G : (fibre (spectralFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌, F ≠ G := by
  have h (b : Bool) : freeObject X W (constChain Y 0) b ∈
      (fibre (spectralFamily.proj X W) (nerveEquiv.symm Y)).obj (op ⦋0⦌) :=
    (InfinityCat.vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)
  refine ⟨⟨_, h true⟩, ⟨_, h false⟩, fun e => ?_⟩
  have hv : (freeObject X W (constChain Y 0) true).2.1 =
      (freeObject X W (constChain Y 0) false).2.1 :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2)
  exact Bool.false_ne_true (congrArg ULift.down (casesSection_separates (k := k)
    ((freeObject_value X W Y true q).symm.trans ((congrArg (fun f => f.app (op ⦋0⦌) q) hv).trans
      (freeObject_value X W Y false q))))).symm

omit [CharZero k] in
variable {X W} in
/-- A point over the identity of a colour with a dg algebra lies over the parts of the colour. -/
theorem exists_partPoint {c : FactorisationColour.{u + 1}} {a : (DGAlgebra k) _⦋0⦌}
    (P : (localSystemPoints X W).left _⦋0⦌)
    (hP : (heckeTuples X).hom.app _ ((localSystemPoints X W).hom.app _ P) =
      basePoint (colourOperation.{u} c) ((toAnimated k).app _ a)) :
    Nonempty ((pointsOver X W (colourObj.{u} c)) _⦋0⦌) := by
  let part : SubOperation HeckeActionOperad.toFinPtd (constChain (colourObj.{u} c) 0) :=
    ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 2)⟩
  let p : Δ[0] ⟶ pullback (localSystemPoints.toAlgebras X W) (toAnimated k) :=
    pullback.lift (SSet.yonedaEquiv.symm P) (SSet.yonedaEquiv.symm a)
      ((SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm
        (congrArg Prod.snd hP)).trans (SSet.yonedaEquiv_symm_comp _ _).symm))
  have hp : p ≫ pullback.fst _ _ ≫ localSystemPoints.toOperation X W =
      SSet.yonedaEquiv.symm ((localSystemPoints.toOperation X W).app _ P) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
      (SSet.yonedaEquiv_symm_comp _ _))
  have ho : (nerveMap (SubOperation.toOperation (constChain (colourObj.{u} c) 0))).app (op ⦋0⦌)
      (ComposableArrows.mk₀ part) = (localSystemPoints.toOperation X W).app _ P :=
    Eq.trans (ComposableArrows.ext₀ rfl) (congrArg Prod.fst hP).symm
  exact ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ part)) p
    ((SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm ho).trans hp.symm)))⟩

/-- Over a base colour they live on the tuples alone: there are two objects, whatever `W`. -/
theorem exists_ne_base (s : Over.mk (𝟙 _) ⟶ X) (n : ℕ) :
    ∃ F G : (fibre (spectralFamily.proj X W)
      (nerveEquiv.symm (colourObj.{u} (.whole n false))) : SSet.{u + 1}) _⦋0⦌, F ≠ G := by
  let y : HeckeTuple X (colourOperation.{u} (.whole n false), reducedAlgebra (groundAnimated k)) :=
    ⟨fun _ => Over.homMk (V := Over.mk (𝟙 (Spec (CommRingCat.of k)))) (testScheme _).hom
      (Category.comp_id _) ≫ s, fun _ _ h => absurd trivial h⟩
  obtain ⟨P, hP, -⟩ := existsUnique_base X W n (groundAnimated k) y
  exact exists_ne_of_point X W _ (exists_partPoint (a := groundPoint k) P
    ((congrArg _ hP).trans (fst_elementsOverMk _ _ _))).some

/-- The points at which an object over the module without labels has its modules. -/
abbrev modulePoints : SSet.{u + 1} := pointsOver X W (moduleObject.{u + 1} 0)

/-- The local system of such a point, with its dg algebra. -/
def systemAt : modulePoints X W ⟶ (Prestack.dgPoints (localSystems X W) : SSet.{u + 1}) :=
  partPoints.toIdentity eq_moduleRoot _ 0 ≫ identityPointsToDgPoints X W

/-- The object over the module without labels that a sheaf on the prestack of local systems
gives. -/
def objectOfSheaf (v : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌) :
    (spectralFamily X W) _⦋0⦌ :=
  ⟨constChain (moduleObject.{u + 1} 0) 0, sectionsToSimplex eq_moduleRoot _ (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (localSystems X W)) (identityPointsToDgPoints X W) v,
    isCorrespondenceSection_sectionsToSimplex eq_moduleRoot _ _ (moduleFamilyProj k) _ _
      (identityPointsToDgPoints_algebra X W) v⟩

/-- It lies over the module without labels. -/
theorem proj_objectOfSheaf (v : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌) :
    (spectralFamily.proj X W).app _ (objectOfSheaf X W v) =
      nerveEquiv.symm (moduleObject.{u + 1} 0) :=
  ComposableArrows.ext₀ rfl

/-- Its module at a point is that of the sheaf at the local system of the point. -/
theorem objectOfSheaf_value (v : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌)
    (z : (modulePoints X W) _⦋0⦌) :
    (objectOfSheaf X W v).2.1.app _ z =
      (Prestack.sectionMap _ v).app _ ((systemAt X W).app _ z) := by
  refine (CorrespondenceFibre.Sanity.sectionsToSimplex_vertex eq_moduleRoot _ (moduleFamilyProj k)
    _ _ v z).trans ?_
  let f := (Prestack.QCoh (localSystems X W)).ι ≫ (Prestack.QCohTensor (localSystems X W)).ι ≫
    fst _ _
  refine Eq.trans ?_ (congrArg
    (fun g : (Prestack.dgPoints (localSystems X W) : SSet.{u + 1}) ⟶ moduleFamily k =>
      g.app (op ⦋0⦌) ((systemAt X W).app _ z))
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry f v).symm)
  exact congrArg ((MonoidalClosed.uncurry f).app _) (Prod.ext rfl (const_app_zero _ v).symm)

section Values

open CentralTwistFixtures

variable (k)

omit [CharZero k] in
/-- The one point of `Spec k` over every algebra. -/
def onePointFunctor :
    CommAlgCat.{u} k ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj (spectrum k)).Elements where
  obj R := ⟨R, Over.homMk (testScheme R).hom (Category.comp_id _)⟩
  map {R S} f := ⟨f, Over.OverMorphism.ext ((Category.comp_id _).symm.trans
    ((Over.w (_ : testScheme S ⟶ spectrum k)).trans
      ((Over.w (_ : testScheme S ⟶ spectrum k)).symm.trans (Category.comp_id _))))⟩

/-- The one point of the de Rham stack of `Spec k` over every animated algebra. -/
def onePoint : animatedAlgebras k ⟶ (schemeDeRham (spectrum k)).points :=
  SSet.Subcomplex.lift
    (lift (animatedAlgebras.reducedPiZero k ≫ nerveMap (onePointFunctor k)) (𝟙 _))
    (by rintro d _ ⟨A, rfl⟩; rfl)

omit [CharZero k] in
/-- It lies over its algebra. -/
theorem onePoint_proj : onePoint k ≫ (schemeDeRham (spectrum k)).proj = 𝟙 _ :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _)

/-- The local systems on a point with two values. -/
abbrev pointSystems : Prestack k := localSystems (spectrum k) (twoPoints k)

/-- The value of a local system on a point, as one of two. -/
def systemValue : (Prestack.dgPoints (pointSystems k) : SSet.{u + 1}) ⟶ boolSet.{u} :=
  (Prestack.dgPoints (pointSystems k)).ι ≫ fst _ _ ≫
    pullback.lift (𝟙 _) ((pointSystems k).proj ≫ onePoint k)
      ((Category.id_comp _).trans (((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (onePoint_proj k)).trans (Category.comp_id _))).symm)) ≫
      (universalLocalSystem (spectrum k) (twoPoints k)).left ≫ whichPoint

variable {k}

omit [CharZero k] in
/-- A map out of the triples that is one of the two points has it as its value. -/
theorem whichPoint_evalSimplex {N : Over (animatedAlgebras k)} (b : Bool)
    (x : MappingSimplex N (twoPoints k).obj (op ⦋0⦌))
    (hx : x.map.left = ((arrowsOut N).obj (Over.mk x.base)).hom ≫ pointSection k b)
    (z : SSet.stdSimplex.obj ⦋0⦌ ⟶ N.left) (hz : z ≫ N.hom = x.base) :
    whichPoint.app _ (mappingFibration.evalSimplex x z hz) = ⟨b⟩ := by
  have hT : pullback.lift (𝟙 _) z (by rw [Category.id_comp]; exact hz.symm) ≫
      constantTriple N x.base ≫ ((arrowsOut N).obj (Over.mk x.base)).hom = x.base := by
    refine ((Category.assoc _ _ _).symm.trans ?_)
    change (_ ≫ _) ≫ pullback.snd _ _ ≫ N.hom = _
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ N.hom) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)))).trans hz
  refine (congrArg (fun y => whichPoint.app (op ⦋0⦌) y)
    (Eq.trans (congrArg SSet.yonedaEquiv ?_)
      (SSet.yonedaEquiv_comp x.base (pointSection k b)))).trans (whichPoint_pointSection b _)
  rw [hx]
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
    (congrArg (· ≫ pointSection k b) hT)

omit [CharZero k] in
/-- Restricted to the module without labels a constant map is one of the two points. -/
theorem comapSimplex_constant (b : Bool)
    (τ : SSet.stdSimplex.obj ⦋0⦌ ⟶ (heckeTuples (spectrum k)).left)
    (x : MappingSimplex (heckeSupport (spectrum k))
      ((Over.pullback (heckeTuples.toAlgebras (spectrum k))).obj (twoPoints k).obj) (op ⦋0⦌))
    (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ animatedAlgebras k) (h : σ ≫ moduleTuples (spectrum k) = x.base)
    (hx : x = constantPoint (heckeSupport (spectrum k)) (heckeTuples.toAlgebras (spectrum k)) τ b) :
    (mappingFibration.comapSimplex (moduleTuples (spectrum k))
        (schemeDeRhamToSupport (spectrum k)) σ x h).map.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      ((arrowsOut (schemeDeRham (spectrum k)).obj).obj (Over.mk σ)).hom ≫ pointSection k b := by
  subst hx
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
    (pullback.lift_fst _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ heckeTuples.toAlgebras (spectrum k) ≫
    pointSection k b) (mappingFibration.triplesAlong_hom (moduleTuples (spectrum k))
      (schemeDeRhamToSupport (spectrum k)) σ _ h)).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pointSection k b) (moduleTuples_toAlgebras (spectrum k))).trans
      (Category.id_comp _))))

variable (k)

/-- The local system with one value over the identity of the module, with the ground ring. -/
def systemVertex (b : Bool) :
    SSet.stdSimplex.obj ⦋0⦌ ⟶ modulePoints (spectrum k) (twoPoints k) :=
  pullback.lift
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀
      (⟨0, 0, 0, le_rfl, le_rfl, moduleRoot.{u}⟩ :
        SubOperation _ (constChain (moduleObject.{u + 1} 0) 0))))
    (pullback.lift (SSet.yonedaEquiv.symm (constantPoint (heckeSupport (spectrum k))
        (heckeTuples.toAlgebras (spectrum k))
        (SSet.yonedaEquiv.symm ((moduleTuples (spectrum k)).app _ (groundAnimated k))) b))
      (SSet.yonedaEquiv.symm (groundPoint k))
      (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
        refine Eq.trans (congrArg ((localSystemPoints.toAlgebras (spectrum k) (twoPoints k)).app _)
          (Equiv.apply_symm_apply _ _)) (Eq.trans ?_ (congrArg ((toAnimated k).app _)
            (Equiv.apply_symm_apply _ _)).symm)
        refine (congrArg ((heckeTuples.toAlgebras (spectrum k)).app _)
          (Equiv.apply_symm_apply _ _)).trans ?_
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (moduleTuples_toAlgebras (spectrum k)) _) (groundAnimated k))))
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      refine Eq.trans (congrArg ((nerveMap (SubOperation.toOperation
          (constChain (moduleObject.{u + 1} 0) 0))).app _) (Equiv.apply_symm_apply _ _))
        (Eq.trans ?_ (congrArg ((localSystemPoints.toOperation (spectrum k) (twoPoints k)).app _)
          (((SSet.yonedaEquiv_comp _ _).symm.trans
            ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans
              (Equiv.apply_symm_apply _ _))))).symm)
      refine Eq.trans ?_ (congrArg (((heckeTuples (spectrum k)).hom ≫ fst _ _).app _)
        (Equiv.apply_symm_apply _ _)).symm
      refine Eq.trans ?_ (congrArg (fun x =>
          (fst (nerve HeckeOperation.{u}) (animatedAlgebras k)).app (op ⦋0⦌) x)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
          moduleTuples (spectrum k) ≫ (heckeTuples (spectrum k)).hom = _) _)
          (groundAnimated k))).symm
      exact Eq.trans (b := (nerveEquiv.symm moduleIdentity.{u} :
          (nerve HeckeOperation.{u} : SSet.{u + 1}) _⦋0⦌))
        (ComposableArrows.ext₀ rfl) rfl))

/-- The value of that local system is its value. -/
theorem systemValue_systemVertex (b : Bool) :
    (systemValue k).app _ ((systemAt (spectrum k) (twoPoints k)).app _
      (SSet.yonedaEquiv (systemVertex k b))) = ⟨b⟩ := by
  let y := (partPoints.toIdentity eq_moduleRoot _ 0).app _ (SSet.yonedaEquiv (systemVertex k b))
  let x := (identityPointsToLocalSystems (spectrum k) (twoPoints k)).app _ y
  have hl₀ : pullback.lift (𝟙 _) ((pointSystems k).proj ≫ onePoint k)
      ((Category.id_comp _).trans (((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (onePoint_proj k)).trans (Category.comp_id _))).symm)) ≫
      pullback.fst (pointSystems k).proj (schemeDeRham (spectrum k)).obj.hom = 𝟙 _ :=
    pullback.lift_fst _ _ _
  have hl := ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ (op ⦋0⦌)) x
  refine (congrArg (fun w => whichPoint.app (op ⦋0⦌) w) (mappingFibration.evalSimplex_congr
    (h := mappingFibration.pairRight_hom _)
    (h' := (mappingFibration.pairRight_hom _).trans (congrArg MappingSimplex.base hl))
    hl rfl)).trans (whichPoint_evalSimplex b x ?_ _ _)
  have hy : (identityPoints.toPoints (spectrum k) (twoPoints k)).app _ y =
      constantPoint (heckeSupport (spectrum k)) (heckeTuples.toAlgebras (spectrum k))
        (SSet.yonedaEquiv.symm ((moduleTuples (spectrum k)).app _ (groundAnimated k))) b := by
    have e : systemVertex k b ≫ partPoints.toIdentity eq_moduleRoot _ 0 ≫
        identityPoints.toPoints (spectrum k) (twoPoints k) =
        SSet.yonedaEquiv.symm (constantPoint (heckeSupport (spectrum k))
          (heckeTuples.toAlgebras (spectrum k))
          (SSet.yonedaEquiv.symm ((moduleTuples (spectrum k)).app _ (groundAnimated k))) b) := by
      refine (congrArg (systemVertex k b ≫ ·) ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ pullback.fst _ _) (pullback.lift_snd _ _ _)))).trans ?_
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst _ _) (pullback.lift_snd _ _ _)).trans ?_)
      exact pullback.lift_fst _ _ _
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv e).trans (Equiv.apply_symm_apply _ _))
  refine comapSimplex_constant b _ _ _ _ (Eq.trans ?_ hy)
  have e₀ : pullback.lift (identityPoints.toPoints (spectrum k) (twoPoints k))
      (identityPoints.toPoints (spectrum k) (twoPoints k) ≫
        localSystemPoints.toAlgebras (spectrum k) (twoPoints k))
      (identityPoints.toPoints_hom (spectrum k) (twoPoints k)) ≫
      pullback.fst (localSystemPoints (spectrum k) (twoPoints k)).hom (moduleTuples (spectrum k)) =
        identityPoints.toPoints (spectrum k) (twoPoints k) :=
    pullback.lift_fst _ _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e₀ (op ⦋0⦌)) y

/-- An object over the module whose degree is the value of the local system. -/
def separatingObject : (spectralFamily (spectrum k) (twoPoints k)) _⦋0⦌ :=
  casesObject _ _ (constChain (moduleObject.{u + 1} 0) 0)
    (systemAt (spectrum k) (twoPoints k) ≫ systemValue k)

/-- It lies over the module without labels. -/
theorem proj_separatingObject :
    (spectralFamily.proj (spectrum k) (twoPoints k)).app _ (separatingObject k) =
      nerveEquiv.symm (moduleObject.{u + 1} 0) :=
  ComposableArrows.ext₀ rfl

/-- Its modules at two local systems with one tuple and one algebra differ. -/
theorem separatingObject_values :
    (separatingObject k).2.1.app _ (SSet.yonedaEquiv (systemVertex k false)) ≠
      (separatingObject k).2.1.app _ (SSet.yonedaEquiv (systemVertex k true)) := by
  intro h
  exact Bool.false_ne_true (congrArg ULift.down ((systemValue_systemVertex k false).symm.trans
    ((casesSection_separates h).trans (systemValue_systemVertex k true))))

end Values

end

end LanglandsStatement.SpectralFamilySanity
