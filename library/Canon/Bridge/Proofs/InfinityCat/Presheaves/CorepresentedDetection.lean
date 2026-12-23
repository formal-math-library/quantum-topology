import Canon.Bridge.Proofs.InfinityCat.Presheaves.CorepresentedDensity
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.GenerationDetects.InitialRetract
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection

/-!
# Edges inverted by a functor with a universal arrow

Let `η : s ⟶ G d` be a universal arrow.  The slice of the source of `G` under `d` is a retract
over it of the base change of the slice under `s`, so if `G` inverts an edge, composition with the
edge is an equivalence on the arrows out of `d`.

## Main results

* `InfinityCat.SolvesBoxes.comp_isIso`: the extension property transports along isomorphisms.
* `InfinityCat.IsUniversalArrow.solvesBoxes`: the extension property at `d`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

noncomputable section

namespace InfinityCat

open HomInitial (endMap)

/-- The extension property passes to base changes. -/
theorem SolvesBoxes.of_isPullback {E S X D : SSet.{u}} {π : X ⟶ S} {t : E ⟶ X} {q : E ⟶ D}
    {G : D ⟶ S} (sq : IsPullback t q π G) {e : Δ[1] ⟶ D} (h : SolvesBoxes π (e ≫ G)) :
    SolvesBoxes q e := fun B A a b ha hb hab => by
  obtain ⟨l, hla, hlb, hl⟩ := h A (a ≫ t) (b ≫ t)
    (by rw [Category.assoc, sq.w, reassoc_of% ha]) (by rw [Category.assoc, sq.w, reassoc_of% hb])
    (by rw [← Category.assoc, hab, Category.assoc])
  refine ⟨sq.lift l (fst _ _ ≫ e) (by rw [hl, Category.assoc]), sq.hom_ext ?_ ?_,
    sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hla]
  · rw [Category.assoc, sq.lift_snd, ha, whiskerLeft_fst_assoc]
  · rw [Category.assoc, sq.lift_fst, hlb]
  · rw [Category.assoc, sq.lift_snd, hb]

/-- The extension property at a vertex transports along an isomorphism of simplicial sets. -/
theorem SolvesBoxes.comp_isIso {C D : SSet.{u}} (F : C ⟶ D) [IsIso F] {d : C _⦋0⦌}
    {e : Δ[1] ⟶ C} (h : SolvesBoxes (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) e) :
    SolvesBoxes (altSlice.forget (SSet.const (F.app _ d) : (Δ[0] : SSet.{u}) ⟶ D)) (e ≫ F) := by
  have := altSlice.isIso_postcomp F (const_comp (X := Δ[0]) d F)
  refine SolvesBoxes.of_isPullback (t := inv (altSlice.postcomp F (const_comp (X := Δ[0]) d F)))
    (G := inv F) (IsPullback.of_horiz_isIso ⟨?_⟩) (by simpa using h)
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, altSlice.postcomp_forget]

variable {D S : SSet.{u}} [Quasicategory D] [Quasicategory S] {G : D ⟶ S} {s : S _⦋0⦌}
  {d : D _⦋0⦌}

/-- Over an edge that `G` inverts, sections of the slice under the object of a universal arrow to
`G` extend. -/
theorem IsUniversalArrow.solvesBoxes {η : Edge s (G.app _ d)} (hη : IsUniversalArrow G η)
    {a b : D _⦋0⦌} (e : Edge a b) (he : IsInvertibleEdge (e.map G)) :
    SolvesBoxes (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))
      (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨w, hw, hinit, -⟩ := exists_isStronglyInitial_of_isUniversalArrow η hη
  let π : altSliceUnder s ⟶ S := altSlice.forget _
  let sq := baseChange.isPullback π G
  have hπ : SSet.leftFibrations π := altSlice.leftFibrations_forget _
  have hq : SSet.leftFibrations ((baseChange.complex π G).ι ≫ fst _ _) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hπ
  obtain ⟨Φ, Ψ, H, hΦ, hΨ, H₀, H₁, hH⟩ := exists_retract_of_isStronglyInitial
    (altSlice.leftFibrations_forget _) hq (HomInitial.isStronglyInitial_identity d) hinit
    (SSet.yonedaEquiv_const d)
  refine SolvesBoxes.of_retract (altSlice.leftFibrations_forget _) Φ Ψ H hΦ hΨ H₀ H₁ hH ?_
  refine SolvesBoxes.of_isPullback sq (solvesBoxes_of_isInvertibleEdge hπ ?_)
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact ⟨I.ofEq rfl⟩

end InfinityCat

end
