import Canon.Bridge.Proofs.FactorizationHomology.Agree.Faithful
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.BallSide
import Canon.Bridge.Proofs.FactorizationHomology.Finality.WideSlices
import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.ActiveParts
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ConeSlice
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsSifted
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Descent.LandedFibration

/-!
# The discs over an open subset in the active part

In the part of discs and open subsets on the maps sending no point to the base point, the slice
over an open subset with discs as other vertices is the category of discs over that subset, over
active little discs.  So it has the diagonal property over the discs of that part.

## Main definitions

* `Canon.DiscsAndOpens.toPointed`

## Main results

* `Canon.DiscsAndOpens.isDiagonalEquivalence_activeDiscs`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

/-- An isomorphism is an equivalence on spaces of maps. -/
theorem isHomEquivalence_of_isIso {Sb S : SSet.{0}} (f : Sb ⟶ S) [IsIso f] :
    IsHomEquivalence f := by
  have hf : ∀ m, Function.Bijective (f.app m) := fun m ↦
    (isIso_iff_bijective _).1 inferInstance
  intro x y
  have : ∀ m, IsIso ((fibreMap f x y).app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · have : IsIso (fibreMap f x y) := NatIso.isIso_of_isIso_app _
    exact .of_isIso _
  · intro a b h
    exact Subtype.ext (Subtype.ext ((hf _).1 (congrArg (fun z ↦ z.1.1) h :)))
  · rintro ⟨σ, q, hq⟩
    obtain ⟨τ, hτ⟩ := (hf _).2 σ.1
    have hlast : Sb.map (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op τ = y :=
      (hf _).1 ((NatTrans.naturality_apply f _ τ).trans ((congrArg _ hτ).trans σ.2))
    let σ' : (overVertex y).obj m := ⟨τ, hlast⟩
    have hσ' : (overVertex.mapTo f y).app m σ' = σ := Subtype.ext hτ
    refine ⟨⟨σ', q, (hf m).1 ?_⟩, Subtype.ext hσ'⟩
    refine hq.trans ?_
    rw [← hσ']
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (overVertex.mapTo_forget f y) m) σ'

end SSet

namespace Canon.DiscsAndOpens

open FactorizationHomology (totalArrows)
open InfinityCat (FinPtd)

variable {n N : ℕ} (M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ)))

/-- The map to pointed finite sets. -/
def toPointed : nerve M ⟶ CategoryTheory.nerve FinPtd.{0} :=
  (toGamma M).toNerve ≫ CategoryTheory.nerveMap FinPtd.ofSegal.{0}

/-- The vertices of the active part which are families of discs. -/
abbrev IsActiveDiscs (a : (SSet.widePart (toPointed M) totalArrows : SSet.{0}) _⦋0⦌) : Prop :=
  IsDiscsObj (coherentNerve.point a.1)

/-- Active little discs among the active discs of the manifold. -/
def activeInclDiscs : (LittleDiscs.activePart n : SSet.{0}) ⟶
    ((SSet.widePart (toPointed M) totalArrows : SSet.{0}).fullSubcomplex_o (IsActiveDiscs M) :
      SSet.{0}) where
  app m := ↾fun σ ↦ ⟨⟨(inclDiscs M).app m σ.1, fun _ _ _ a ↦ σ.2 _ _ _ _ a⟩, fun _ ↦ rfl⟩
  naturality _ _ u := ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (Subtype.ext (NatTrans.naturality_apply (inclDiscs M) u σ.1))

/-- The active discs of the manifold are active little discs. -/
instance isIso_activeInclDiscs : IsIso (activeInclDiscs M) := by
  have : ∀ m, IsIso ((activeInclDiscs M).app m) := fun m ↦ (isIso_iff_bijective _).2
    ⟨fun σ σ' h ↦ Subtype.ext (inclDiscs_injective m (congrArg (fun z ↦ z.1.1) h :)),
      fun ⟨⟨τ, hτ⟩, hP⟩ ↦ ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  obtain ⟨w, hw⟩ := exists_inclDiscs τ fun i ↦
    (isDiscs_toFamilies_iff ((nerve M).map (SimplexCategory.const ⦋0⦌ m.unop i).op τ)).2 (hP i)
  subst hw
  refine ⟨⟨w, fun x y L p a ↦ ?_⟩, rfl⟩
  let q : x ⟶ y := p.obj 0
  have hxy : x.as.down ≤ y.as.down :=
    ULift.down_le.2 (SimplicialThickening.Path.le (i := x.as) (j := y.as) q)
  have h := hτ x.as.down y.as.down hxy a
  have e : (toGamma M).map ((((inclDiscs M).app m w).map x y).app L p) =
      (toGamma M).ofPath ((inclDiscs M).app m w)
        (CoherentProjection.twoPointPath ⟨⟨x.as.down⟩⟩ ⟨⟨y.as.down⟩⟩ hxy) :=
    ((toGamma M).map_map_app _ p q).trans ((toGamma M).ofPath_eq _ _ _)
  exact (congrArg (fun φ ↦ φ.toFun a) e).trans_ne h

variable (U : TopologicalSpace.Opens M.carrier)

/-- An open subset as a vertex of the active part. -/
abbrev activeOpen : (SSet.widePart (toPointed M) totalArrows : SSet.{0}) _⦋0⦌ :=
  ⟨openVertex M U, SSet.vertex_mem_widePart _⟩

/-- The discs over an open subset in the slice over it of the active part. -/
def discsToActiveSlice : discsOver (M.restrictOpen U) ⟶
    (SSet.overVertex.fullSlice (activeOpen M U) (IsActiveDiscs M) : SSet.{0}) where
  app m := ↾fun σ ↦ ⟨⟨⟨((discsToSlice M U).app m σ).1, fun _ _ h a ↦
        ((range_discsToSlice (M := M) (U := U)).le m ⟨σ, rfl⟩).2 (homOfLE h) a⟩,
      Subtype.ext ((discsToSlice M U).app m σ).2⟩, fun i ↦
    ((congrArg (fun v ↦ IsDiscsObj (coherentNerve.point v))
      (SSet.overVertex.forget_map_const ((discsToSlice M U).app m σ) i))).mpr
        (((range_discsToSlice (M := M) (U := U)).le m ⟨σ, rfl⟩).1 i)⟩
  naturality _ _ u := ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    exact (congrArg Subtype.val (NatTrans.naturality_apply (discsToSlice M U) u σ) :)

/-- The active slice over an open subset consists of the discs over it. -/
instance isIso_discsToActiveSlice : IsIso (discsToActiveSlice M U) := by
  have : ∀ m, IsIso ((discsToActiveSlice M U).app m) := fun m ↦ (isIso_iff_bijective _).2
    ⟨fun σ σ' h ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · have h' : ((discsToSlice M U).app m σ).1 = ((discsToSlice M U).app m σ').1 :=
      (congrArg (fun z ↦ z.1.1.1) h :)
    exact ((mono_iff_injective ((discsToSlice M U).app m)).1 inferInstance) (Subtype.ext h')
  · let τ' : (SSet.overVertex (openVertex M U)).obj m := ⟨τ.1.1, congrArg Subtype.val τ.2⟩
    have hmem : τ' ∈ (activeDiscs M U).obj m := ⟨fun i ↦
      (congrArg (fun v ↦ IsDiscsObj (coherentNerve.point v))
        (SSet.overVertex.forget_map_const τ' i)).mp (hτ i),
      fun {i j} h a ↦ τ.1.2 i j h.le a⟩
    obtain ⟨σ, hσ⟩ := (range_discsToSlice (M := M) (U := U)).ge m hmem
    have h' : ((discsToSlice M U).app m σ).1 = τ.1.1 := congrArg Subtype.val hσ
    exact ⟨σ, Subtype.ext (Subtype.ext (Subtype.ext h'))⟩

theorem discsToActiveSlice_sliceToPart :
    discsToActiveSlice M U ≫ SSet.sliceToPart (IsActiveDiscs M) (activeOpen M U) =
      discsOverForget (M.restrictOpen U) ≫ activeInclDiscs M := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
    Subtype.ext (Subtype.ext ?_)
  refine Eq.trans ?_ (ofCone_eq_inclDiscs _ (DiscCone.isSome_vertexObj_lastFace σ.2))
  refine Eq.trans ?_ (NatTrans.naturality_apply (ofCone M U) (DiscCone.lastFace m.unop).op σ.1).symm
  show (nerve M).map (SSet.overVertex.initialFace m.unop).op _ = _
  rfl

/-- The active slice over an open subset has the diagonal property over the active discs. -/
theorem isDiagonalEquivalence_activeDiscs :
    SSet.IsDiagonalEquivalence (SSet.sliceToPart (IsActiveDiscs M) (activeOpen M U)) := by
  have := SSet.quasicategory_widePart (toPointed M) totalArrows
  have := SSet.quasicategory_fullSubcomplex (X := (SSet.widePart (toPointed M) totalArrows :
    SSet.{0})) (IsActiveDiscs M)
  have h : SSet.IsDiagonalEquivalence
      (discsOverForget (M.restrictOpen U) ≫ activeInclDiscs M) := fun a b ↦ by
    have := (SSet.isWeakEquivalence_diagonalMap_comp_iff
      (SSet.isHomEquivalence_of_isIso (activeInclDiscs M))
      (discsOverForget (M.restrictOpen U)) (a ≫ inv (activeInclDiscs M))
      (b ≫ inv (activeInclDiscs M))).2 (isDiagonalEquivalence_discsOverForget _ _ _)
    rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id] at this
  exact h.of_iso (asIso (discsToActiveSlice M U)) (discsToActiveSlice_sliceToPart M U)

end Canon.DiscsAndOpens
