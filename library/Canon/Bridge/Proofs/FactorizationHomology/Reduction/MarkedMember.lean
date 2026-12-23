/-
The values of coherent data at marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Postcomp
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Surfaces
import Canon.Bridge.Proofs.FactorizationHomology.Families.MultiOn
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ConjRepresentatives
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Fibres
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedProjections
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedUnions
import Canon.Bridge.Proofs.FactorizationHomology.Value.UniversalValues

/-!
# Values at marked surfaces

* `FamPseudoOn.MarkedMember V M`: a category with a cocone on the families of marked discs over a
  marked surface, read at a small surface through a bicolimit over its unions of marked discs.
* `FamPseudoOn.exists_markedMember`, `FamPseudoOn.exists_markedMember_of_isDiskUnion`: there is
  one at every marked surface, with the value of the data at a union of marked discs.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat InfinityCat.OperadicNerve Set
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe u w

open Surface PrTensor PrTensor.PrOp.Fam Canon.PresentableLinearCategory

theorem small_of_markedDiscs {X : MarkedPointSurface.{u}} (h : X.IsDiskUnion) :
    Small.{w} X.surface := by
  obtain ⟨c⟩ := nonempty_markedCover h
  have h₁ : Small.{w} (⋃ a, range (Hom.toContinuousMap (c.cover.emb a)) : Set X.surface) :=
    inferInstance
  rw [c.cover.cover] at h₁
  exact small_of_injective (f := fun x : X.surface => (⟨x, trivial⟩ : (univ : Set X.surface)))
    fun _ _ h => congrArg Subtype.val h

namespace FamPseudoOn

variable {k : Type w} [CommRing k]
  (V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion)

section Small

variable (M : CoveredSurface.{w + 1}) [Small.{w} M.marked.surface]

/-- The small copy of a small marked surface. -/
abbrev markedCopy : M.marked.surface ≃ₜ Shrink.{w} M.marked.surface :=
  Shrink.homeomorph.{w} M.marked.surface

/-- The unions of marked discs of a small marked surface. -/
abbrev markedReps : DiskFunctor.Representatives IsMarkedDiscs M (MarkedDiscs (markedCopy M)) :=
  markedDiscsRepresentatives (markedCopy M)

/-- The linear structure on the values at unions of marked discs. -/
abbrev discsStructure : (V.discsFunctor).LinearStructure k :=
  V.markedStructure (R := IsMarkedDiscs) fun _ h => h

/-- The diagram of the values at the unions of marked discs of a small marked surface. -/
abbrev markedDiagram :=
  (V.discsStructure).diagram (markedReps M) (markedDiscs_le_iff (markedCopy M))

/-- The morphism of an inclusion of unions of marked discs. -/
abbrev markedArrow {U U' : MarkedDiscs (markedCopy M)} (f : U ⟶ U') :
    ((markedReps M).obj U).1 ⟶ ((markedReps M).obj U').1 :=
  DiskFunctor.LinearStructure.arrow (markedReps M) (markedDiscs_le_iff (markedCopy M)) (leOfHom f)

theorem markedArrow_incl {U U' : MarkedDiscs (markedCopy M)} (f : U ⟶ U') :
    coveredSingle.map (markedArrow M f) ≫ coveredSingle.map ((markedReps M).incl U') =
      coveredSingle.map ((markedReps M).incl U) :=
  (coveredSingle.map_comp _ _).symm.trans
    (congrArg coveredSingle.map (DiskFunctor.LinearStructure.arrow_incl _ _ _))

variable {V M}

/-- A cocone at a one-member family read on its unions of marked discs through a bicolimit. -/
structure MarkedChart {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    (lift : V.diskFunctor.PathCocone (coveredSingle.obj M) D.carrier) where
  /-- The bicolimit cocone. -/
  σ : V.markedDiagram M ⟶ Canon.constPseudofunctor _ D
  isBicolimit : Canon.IsBicolimit σ
  /-- The leg at a union of marked discs. -/
  iso : ∀ U, lift.cocone.leg (discSingle ((markedReps M).obj U))
      (coveredSingle.map ((markedReps M).incl U)) ≅
    V.discEval ((markedReps M).obj U) ⋙ (σ.app ⟨U⟩).functor
  iso_natural : ∀ {U U' : MarkedDiscs (markedCopy M)} (f : U ⟶ U')
    (z : (V.obj (discSingle ((markedReps M).obj U))).total),
    (lift.cocone.cell (D := discSingle ((markedReps M).obj U))
        (D' := discSingle ((markedReps M).obj U')) (coveredSingle.map (markedArrow M f))
        (coveredSingle.map ((markedReps M).incl U')) (coveredSingle.map ((markedReps M).incl U))
        (markedArrow_incl M f)).hom.app z ≫ (iso U').hom.app _ ≫
      (σ.app ⟨U'⟩).functor.map (eqToHom (congrArg
        (fun u => (V.discEval ((markedReps M).obj U')).obj
          (((V.diskFunctor.map (discSingle ((markedReps M).obj U))
            (discSingle ((markedReps M).obj U'))).obj ⟨coveredSingle.map (markedArrow M f)⟩).obj u))
        (DiskFunctor.obj_of_comp_eq_id (discEval_comp_incl _) z).symm)) =
      (iso U).hom.app z ≫
        (natIso σ f).inv.app ((V.discEval ((markedReps M).obj U)).obj z)

end Small

/-- The value at a marked surface, with its cocone on the families over it. -/
structure MarkedMember (M : CoveredSurface.{w + 1}) where
  /-- The category. -/
  vertex : Canon.PresentableLinearCategory.{w, w, w + 1} k
  /-- The cocone. -/
  lift : V.diskFunctor.PathCocone (coveredSingle.obj M) vertex.carrier
  isMultiOn : ∀ (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion)
    (f : D.1 ⟶ coveredSingle.obj M),
    IsMultiOn (E := toPr vertex) (fun i => Fam.Hom.index f.1 i = some (0 : Fin 1))
      (lift.cocone.leg D f)
  /-- At a small surface it is read on the unions of marked discs. -/
  chart : ∀ [Small.{w} M.marked.surface], MarkedChart lift
  isZeroCat : IsLargeSurface.{w + 1, w} M.marked.surface → IsZeroCat vertex.carrier

variable {V}

/-- The value of a member as an object of `Pr`. -/
abbrev MarkedMember.value {M : CoveredSurface.{w + 1}} (m : V.MarkedMember M) :
    Pr.{w, w, w + 1} k :=
  toPr m.vertex

theorem isMultiOn_discEval_comp (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X})
    {E : Pr.{w, w, w + 1} k} (L : (V.value K.1.marked K.2).carrier ⥤ E.carrier)
    (hL : Canon.IsCocontinuousLinear k L) :
    IsMultiOn (A := V.obj (discSingle K)) (fun _ => True) (V.discEval K ⋙ L) :=
  ⟨Hom.ofFunctor L ⟨hL.additive, hL.linear, hL.preservesColimits⟩,
    fun _ => iff_of_true (congrArg some (Subsingleton.elim (α := Fin 1) _ _)) trivial, ⟨Iso.refl _⟩⟩

variable {M : CoveredSurface.{w + 1}}

/-- The legs at families follow from those at one-member families. -/
theorem isMultiOn_of_discSingle {E : Pr.{w, w, w + 1} k}
    (S : V.diskFunctor.SliceCocone (coveredSingle.obj M) E.carrier)
    (hS : ∀ (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) (e : K.1 ⟶ M),
      IsMultiOn (fun _ => True) (S.leg (discSingle K) (coveredSingle.map e)))
    (D : coveringClass.{w + 1}.In MarkedPointSurface.IsDiskUnion)
    (f : D.1 ⟶ coveredSingle.obj M) :
    IsMultiOn (fun i => Fam.Hom.index f.1 i = some (0 : Fin 1)) (S.leg D f) := by
  let U := markedUnionSystem M
  let a := U.toUnion D f
  have hw : a ≫ coveredSingle.map (U.union D f).2 = f := U.toUnion_comp D f
  refine ((hS _ _).comp ((V.val D (discSingle (U.union D f).1)).obj ⟨a⟩) fun i => ?_).of_iso
    (S.cell (D' := discSingle (U.union D f).1) a _ f hw).symm
  have hi : OperadicNerve.Fam.Hom.index a.1 i = OperadicNerve.Fam.Hom.index f.1 i :=
    (index_comp_coveredSingle a (U.union D f).2 i).symm.trans
      (congrArg (fun F : D.1 ⟶ coveredSingle.obj M => OperadicNerve.Fam.Hom.index F.1 i) hw)
  rw [V.index_val]
  exact ⟨fun h => ⟨(0 : Fin 1), hi.trans h, trivial⟩,
    fun ⟨j, h, _⟩ => hi.symm.trans (h.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)))⟩

/-- A bicolimit over the unions of marked discs gives a value. -/
theorem exists_markedMember_of_bicolimit [Small.{w} M.marked.surface]
    {D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {σ : V.markedDiagram M ⟶ Canon.constPseudofunctor _ D} (hσ : Canon.IsBicolimit σ) :
    ∃ m : V.MarkedMember M, m.vertex = D := by
  let ψ := DiskFunctor.Representatives.Cocone.ofDiagramCocone V.discsStructure
    (markedDiscs_le_iff (markedCopy M)) σ
  let F₁ := V.diskFunctor.comap (hC := CoveredSurface.continuous_comp) (P := IsMarkedDiscs)
    coveredSingle continuous_coveredSingle_map fun X h _ => h
  let ψ₁ : (markedReps M).Cocone F₁ D.carrier :=
    DiskFunctor.Representatives.Cocone.ofConj (F := F₁) (fun K => Cat.of (V.markedValue (fun _ h => h) K).carrier)
      (fun K => oneIncl (V.obj_coveredSingle (R := IsMarkedDiscs) (fun _ h => h) K))
      (fun K => V.discEval K) (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _) ψ
  let G₀ := ((markedReps M).restriction F₁ D.carrier).objPreimage ψ₁
  let G : F₁.PathCocone M D.carrier := ⟨G₀, (markedShrinkSystem F₁ M).pathAction G₀⟩
  let i₀ := ((markedReps M).restriction F₁ D.carrier).objObjPreimageIso ψ₁
  obtain ⟨L, eL, heL⟩ := (markedUnionSystem M).exists_extension (fun X h _ => h) G
  let ι (U : MarkedDiscs (markedCopy M)) :
      L.cocone.leg (discSingle ((markedReps M).obj U))
          (coveredSingle.map ((markedReps M).incl U)) ≅
        V.discEval ((markedReps M).obj U) ⋙ (σ.app ⟨U⟩).functor :=
    eL ((markedReps M).obj U) ((markedReps M).incl U) ≪≫
      DiskFunctor.Representatives.Cocone.appIso i₀ U
  have hlin : ∀ (K : {X : CoveredSurface.{w + 1} // IsMarkedDiscs X}) (e : K.1 ⟶ M),
      IsMultiOn (E := toPr D) (fun _ => True) (L.cocone.leg (discSingle K) (coveredSingle.map e)) :=
    fun K e => by
      let r := (markedReps M).rep K e
      let a := (markedReps M).toRep K e
      refine (((isMultiOn_discEval_comp ((markedReps M).obj r) (E := toPr D)
        ((σ.app ⟨r⟩).functor) ⟨(σ.app ⟨r⟩).additive, (σ.app ⟨r⟩).linear,
          (σ.app ⟨r⟩).preservesColimits⟩).of_iso (ι r).symm).comp
        ((V.val (discSingle K) (discSingle ((markedReps M).obj r))).obj
          ⟨coveredSingle.map a⟩) fun i => ?_).of_iso
        (L.cocone.cell (D := discSingle K) (D' := discSingle ((markedReps M).obj r))
          (coveredSingle.map a) _ _ (DiskFunctor.UnionSystem.map_comp_eq
            ((markedReps M).toRep_incl K e))).symm
      rw [V.index_val]
      exact iff_of_true trivial ⟨(0 : Fin 1), index_coveredSingle_map a i, trivial⟩
  refine ⟨{ vertex := D
            lift := L
            isMultiOn := isMultiOn_of_discSingle (E := toPr D) L.cocone hlin
            chart := @fun _ =>
              { σ := σ
                isBicolimit := hσ
                iso := ι
                iso_natural := fun {U U'} f z => ?_ }
            isZeroCat := fun h => (h inferInstance).elim }, rfl⟩
  have h₁ := heL (markedArrow M f) ((markedReps M).incl U') ((markedReps M).incl U)
    (DiskFunctor.LinearStructure.arrow_incl _ _ _) z
  have h₂ := NatTrans.congr_app (i₀.hom.comm (markedArrow M f)
    (DiskFunctor.LinearStructure.arrow_incl _ _ _)) z
  have h₃ := (DiskFunctor.Representatives.Cocone.ofConjIso_app (F := F₁)
    (fun K => Cat.of (V.markedValue (fun _ h => h) K).carrier)
    (fun K => oneIncl (V.obj_coveredSingle (R := IsMarkedDiscs) (fun _ h => h) K))
    (fun K => V.discEval K) (fun _ => oneIncl_comp_oneEval _) (fun _ => oneEval_comp_oneIncl _) ψ
    (markedArrow M f) (DiskFunctor.LinearStructure.arrow_incl _ _ _) z).trans
      (congrArg (· ≫ _) (DiskFunctor.Representatives.Cocone.ofDiagramCocone_iso V.discsStructure
        (markedDiscs_le_iff (markedCopy M)) σ f _))
  exact natural_paste h₁ h₂ h₃ (eqToHom_map _ _)
where
  natural_paste {A : Type (w + 1)} [Category.{w} A] {s₀ s₁ g₀ g₂ t₀ t₁ t₃ : A}
      {cS : s₀ ⟶ s₁} {e₁ : s₁ ⟶ g₂} {e₀ : s₀ ⟶ g₀} {cG : g₀ ⟶ g₂} {j₀ : g₀ ⟶ t₀} {Y : t₀ ⟶ t₁}
      {j₁ : g₂ ⟶ t₁} {N : t₀ ⟶ t₃} {p : t₃ = t₁} {p' : t₁ = t₃} {E : t₁ ⟶ t₃}
      (h₁ : cS ≫ e₁ = e₀ ≫ cG) (h₂ : j₀ ≫ Y = cG ≫ j₁) (h₃ : Y = N ≫ eqToHom p)
      (hE : E = eqToHom p') : cS ≫ (e₁ ≫ j₁) ≫ E = (e₀ ≫ j₀) ≫ N := by
    subst h₃ hE p
    simp only [eqToHom_refl, Category.comp_id] at h₂ ⊢
    rw [reassoc_of% h₁, ← h₂, Category.assoc]

/-- At a union of marked discs there is a value which is that of the data. -/
theorem exists_markedMember_of_isDiskUnion (hM : M.marked.IsDiskUnion) :
    ∃ m : V.MarkedMember M, m.value = V.value M.marked hM := by
  have : Small.{w} M.marked.surface := small_of_markedDiscs hM
  obtain ⟨D, σ, hσ⟩ := exists_isBicolimit (V.markedDiagram M)
  obtain ⟨G, hG⟩ := exists_universal_marked_of_isBicolimit (markedCopy M) V.discsStructure hσ
  obtain ⟨Φ, hΦ, -⟩ := hG.exists_equivalence_iso
    (DiskFunctor.LinearStructure.isUniversal_tautCocone (L := V.discsStructure) ⟨M, hM⟩)
  obtain ⟨m, hm⟩ := exists_markedMember_of_bicolimit (isBicolimit_postcomp hσ Φ)
  exact ⟨m, (congrArg toPr hm).trans rfl⟩

/-- At every marked surface there is a value. -/
theorem exists_markedMember (V : FamPseudoOn k coveringClass.{w + 1} MarkedPointSurface.IsDiskUnion)
    (M : CoveredSurface.{w + 1}) : Nonempty (V.MarkedMember M) := by
  by_cases h : Small.{w} M.marked.surface
  · obtain ⟨D, σ, hσ⟩ := exists_isBicolimit (V.markedDiagram M)
    obtain ⟨m, -⟩ := exists_markedMember_of_bicolimit hσ
    exact ⟨m⟩
  · exact ⟨{ vertex := asPresentable (PrCat.zero k)
             lift := DiskFunctor.LinearStructure.zeroCocone V.diskFunctor (coveredSingle.obj M)
             isMultiOn := fun _ _ => isMultiOn_of_subsingleton isZeroCat_zero.subsingleton
               isZeroCat_zero.subsingleton_hom _ _
             chart := @fun hs => absurd hs h
             isZeroCat := fun _ => isZeroCat_zero }⟩

end FamPseudoOn

end FactorizationHomology.Bridge

end
