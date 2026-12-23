import Canon.AlgebraicGeometry.IndCoh.TStructure
import Canon.InfinityCat.Adjunction.Sanity
import Canon.Lemmas.ComplementaryLemmas.IndCoh.CompactComplexes
import Canon.Lemmas.ComplementaryLemmas.IndCoh.ReflectsObjects
import Canon.Lemmas.ComplementaryLemmas.StableBridge.TStructures
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Exchange

namespace ComplementaryLemmas.Plus

open CategoryTheory Simplicial SSet

universe w u

variable {V : SSet.{u}} {μ : V.MonoidalData} {K : CompactCoefficients.{w} μ}
  {C C' C'' : DGCatTCont.{w} V μ}

/-- The monoidal structure on the compact objects is unique: its tensor product. -/
theorem data_tensor (K K' : CompactCoefficients.{w} μ) : K.data.tensor = K'.data.tensor :=
  (cancel_mono (compactObjects.{w} V).ι).1 (K.tensor_ι.trans K'.tensor_ι.symm)

/-- The monoidal structure on the compact objects is unique: its unit. -/
theorem data_unit (K K' : CompactCoefficients.{w} μ) : K.data.unit = K'.data.unit :=
  Subtype.ext (K.unit_ι.trans K'.unit_ι.symm)

/-- The unit of the coefficients is compact. -/
theorem isCompactObject_unit (K : CompactCoefficients.{w} μ) : IsCompactObject.{w} μ.unit := by
  have h := K.data.unit.2 (𝟙 _)
  rw [op_id, CategoryTheory.Functor.map_id] at h
  exact K.unit_ι ▸ h

/-- The restriction of `F` to the objects bounded below is a restriction of `F`. -/
theorem map_ι (P : C.Plus K) (P' : C'.Plus K) (F : C.carrier ⟶ C'.carrier)
    (hF : C.t.IsLeftExactUpToShift C'.t F) : P.map P' F hF ≫ P'.ι = P.ι ≫ F := by
  have := P'.mono_ι
  have h : inv (Subcomplex.toRange P'.ι) ≫ P'.ι = (Subcomplex.range P'.ι).ι := by
    rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)

/-- The truncation of `C` is unique: two of them are isomorphic over `C`. -/
theorem exists_iso (P P' : C.Plus K) : ∃ e : P.obj.carrier ≅ P'.obj.carrier, e.hom ≫ P'.ι = P.ι := by
  have h : C.t.IsLeftExactUpToShift C.t (𝟙 _) := ⟨0, fun n x hx => by rwa [sub_zero]⟩
  have := P.mono_ι
  have := P'.mono_ι
  have e := (map_ι P P' _ h).trans (Category.comp_id _)
  have e' := (map_ι P' P _ h).trans (Category.comp_id _)
  exact ⟨⟨P.map P' _ h, P'.map P _ h,
    (cancel_mono P.ι).1 (by rw [Category.assoc, e', e, Category.id_comp]),
    (cancel_mono P'.ι).1 (by rw [Category.assoc, e, e', Category.id_comp])⟩, e⟩

end ComplementaryLemmas.Plus

namespace ComplementaryLemmas.IndCohTheory

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry
open SSet.Truncated (HomotopyCategory)

universe w u v₁ u₁

variable {S : Type u₁} [Category.{v₁} S] (P : IndCohTheory.{w, u} S)

/-- Ind-coherent sheaves that are bounded below are determined by the quasi-coherent sheaves below
them. -/
theorem nonempty_iso_of_Ψ {X : S} {G G' : P.indCoh.obj (op X) _⦋0⦌} (hG : (P.tIndCoh X).plus G)
    (hG' : (P.tIndCoh X).plus G')
    (h : Nonempty (HomotopyCategory.mk (V := (truncation 2).obj _) ((P.Ψ X).app _ G) ≅
      HomotopyCategory.mk ((P.Ψ X).app _ G'))) :
    Nonempty (HomotopyCategory.mk (V := (truncation 2).obj _) G ≅ HomotopyCategory.mk G') := by
  have := P.quasicategory_indCoh X
  have := P.quasicategory_qcoh X
  let B := InfinityCat.fullSubcomplex (P.indCoh.obj (op X)) {G | (P.tIndCoh X).plus G}
  have : (B : SSet.{u}).Quasicategory := InfinityCat.quasicategory_fullSubcomplex _
  obtain ⟨i⟩ := nonempty_iso_of_isFullyFaithful (P.isFullyFaithful_Ψ X)
    (x := (⟨G, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hG⟩ : (B : SSet.{u}) _⦋0⦌))
    (y := ⟨G', (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hG'⟩) h
  exact ⟨(InfinityCat.HoCat.functor (ObjectProperty.homMk B.ι :
    (⟨_, ‹_›⟩ : SSet.QCat) ⟶ ⟨_, P.quasicategory_indCoh X⟩)).mapIso i⟩

/-- **Uniqueness of the push-forward.** For `G` bounded below, `f_*^IndCoh(G)` is the only
ind-coherent sheaf bounded below over the push-forward of the quasi-coherent sheaf `Ψ_X(G)`. -/
theorem nonempty_iso_push {X Y : S} (f : X ⟶ Y) {g} (adj : InfinityCat.Adjunction (P.pullback f) g)
    {G : P.indCoh.obj (op X) _⦋0⦌} (hG : (P.tIndCoh X).plus G) {H : P.indCoh.obj (op Y) _⦋0⦌}
    (hH : (P.tIndCoh Y).plus H)
    (h : Nonempty (HomotopyCategory.mk (V := (truncation 2).obj _) ((P.Ψ Y).app _ H) ≅
      HomotopyCategory.mk (g.hom.app _ ((P.Ψ X).app _ G)))) :
    Nonempty (HomotopyCategory.mk (V := (truncation 2).obj _) H ≅
      HomotopyCategory.mk ((P.push f).hom.app _ G)) := by
  have := P.quasicategory_qcoh X
  have := P.quasicategory_qcoh Y
  have := P.quasicategory_indCoh X
  obtain ⟨g', ⟨adj'⟩, hg⟩ := P.push_Ψ f
  obtain ⟨n, hn⟩ := hG
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := nonempty_iso_of_areNaturallyEquivalent
    (adj.areNaturallyEquivalent_right adj' (InfinityCat.areNaturallyEquivalent_refl _)) ((P.Ψ X).app _ G)
  obtain ⟨l⟩ := nonempty_iso_of_areNaturallyEquivalent hg G
  exact nonempty_iso_of_Ψ P hH ⟨n, P.ge_push f _ _ hn⟩ ⟨i ≪≫ j ≪≫ l.symm⟩

/-- Coherent sheaves are bounded below. -/
theorem plus_of_isCoh {X : S} {F : P.qcoh.obj (op X) _⦋0⦌} (hF : P.IsCoh X F) : (P.t X).plus F := by
  obtain ⟨G, hG, ⟨e⟩⟩ := (P.isCoh_iff X F).1 hF
  obtain ⟨n, hn⟩ := P.plus_of_isCompactObject X G hG
  exact ⟨n, TStructure.ge_of_iso (P.t X) e (P.ge_Ψ X _ G hn)⟩

/-! ### The point -/

section Point

open InfinityCat FurtherTheory.DerivedInfinityCategory

/-- The identity is continuous and exact. -/
theorem isContinuousExact_id (C : SSet.{u}) : IsContinuousExact.{w} (𝟙 C) := by
  refine ⟨fun K _ p c hc => ?_, fun K _ p c hc => ?_⟩
  · rw [CategoryTheory.Functor.map_id, MapsToColimit, Category.comp_id]
    exact ⟨c, rfl, rfl, hc⟩
  · rw [MapsToColimit, Category.comp_id]
    exact ⟨c, rfl, rfl, hc⟩

variable (k : Type u) [Field k]

/-- Complexes of `k`-vector spaces with their t-structure, as quasi-coherent and as ind-coherent
sheaves on each object of `S`. -/
noncomputable abbrev vectorData (S : Type u₁) [Category.{v₁} S] : IndCohTheoryData.{u + 1} S :=
  have h := (isStableCategory_derivedInfinityCategory (ModuleCat.{u} k)).quasicategory
  { qcoh := (Functor.const _).obj (derivedInfinityCategory (ModuleCat.{u} k))
    quasicategory_qcoh := fun _ => h
    t := fun _ => tStructure (FurtherNotions.StableExample.isTStructure_derived k)
    indCoh := (Functor.const _).obj (derivedInfinityCategory (ModuleCat.{u} k))
    quasicategory_indCoh := fun _ => h
    indCohPush := (Functor.const _).obj (derivedInfinityCategory (ModuleCat.{u} k))
    indCohPush_obj := fun _ => rfl
    Ψ := fun _ => 𝟙 _ }

/-- **Ind-coherent sheaves on the point `Spec k`.** The quasi-coherent and the ind-coherent sheaves
are the complexes of `k`-vector spaces, the coherent ones are the compact complexes. -/
noncomputable def point : IndCohTheory.{u, u + 1} (Discrete PUnit.{u₁ + 1}) where
  toIndCohTheoryData := vectorData k _
  IsCoh _ F := IsCompactObject.{u} F
  isCompactlyGenerated _ := isCompactlyGenerated_derived k
  continuousExact_Ψ _ := isContinuousExact_id _
  isCoh_iff X F := by
    have := (isStableCategory_derivedInfinityCategory (ModuleCat.{u} k)).quasicategory
    exact ⟨fun hF => ⟨F, hF, ⟨Iso.refl _⟩⟩, fun ⟨G, hG, ⟨e⟩⟩ =>
      isCardinalCompact_of_retract (D := derivedInfinityCategory (ModuleCat.{u} k))
        ⟨e.inv, e.hom, e.inv_hom_id⟩ hG⟩
  tIndCoh X := (vectorData k (Discrete PUnit.{u₁ + 1})).t X
  le_iff _ _ _ := Iff.rfl
  ge_Ψ _ _ _ := id
  plus_of_isCompactObject X G hG := by
    obtain ⟨n, hn⟩ := exists_mem_coconnectiveUpTo_of_isCardinalCompact hG
    exact ⟨n, show G ∈ coconnectiveUpTo _ _ (-(-n)) by rwa [neg_neg]⟩
  isFullyFaithful_Ψ X := by
    have := (isStableCategory_derivedInfinityCategory (ModuleCat.{u} k)).quasicategory
    exact (congrArg InfinityCat.IsFullyFaithful (Category.comp_id _)).mpr
      (isFullyFaithful_fullSubcomplex_ι (X := derivedInfinityCategory (ModuleCat.{u} k)) _)
  exists_of_ge X n F hF := ⟨F, hF, ⟨Iso.refl _⟩⟩
  continuousExact_push f := isContinuousExact_id _
  ge_push f n G := id
  push_Ψ {X Y} f := ⟨𝟙 _, ⟨AdjunctionSanity.refl _⟩, InfinityCat.areNaturallyEquivalent_refl _⟩
  adj_proper f _ := ⟨AdjunctionSanity.refl _⟩
  adj_open f _ := ⟨AdjunctionSanity.refl _⟩

end Point

end ComplementaryLemmas.IndCohTheory
