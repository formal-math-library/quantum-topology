import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.CoordinatePoints
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.FiniteOverProjectiveSpace
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Coordinates with finite fibres make a proper scheme projective

If systems of coordinates on a proper scheme over an algebraically closed field together separate
rational points up to finite sets, finitely many of them do, as the space of pairs of points is
Noetherian, and their product is then finite.

## Main results

* `AlgebraicGeometry.exists_isClosedImmersion_of_separates`.
-/

open CategoryTheory Limits TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}

/-- A closed set with finitely many closed points is finite. -/
theorem finite_of_finite_inter_closedPoints {X : Type*} [TopologicalSpace X] [JacobsonSpace X]
    {S : Set X} (hS : IsClosed S) (hfin : (S ∩ closedPoints X).Finite) : S.Finite := by
  rw [← hS.closure_eq, ← JacobsonSpace.closure_inter_closedPoints_eq_closure hS.isLocallyClosed]
  have : IsClosed (S ∩ closedPoints X) := by
    rw [← Set.biUnion_of_singleton (S ∩ closedPoints X)]
    exact hfin.isClosed_biUnion fun x hx ↦ hx.2
  rwa [this.closure_eq]

set_option backward.isDefEq.respectTransparency.types false in
/-- A proper map is finite if its fibres over closed points are finite. -/
theorem isFinite_of_finite_fibres {X : Scheme.{u}} (g : Y ⟶ X) [IsProper g] [JacobsonSpace X]
    (h : ∀ x : X, IsClosed {x} → (g ⁻¹' {x}).Finite) : IsFinite g := by
  choose V hV hVf using fun x : closedPoints X ↦
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton g x.1 (h x.1 x.2)
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) V ?_).2 hVf
  refine top_le_iff.1 fun x _ ↦ by_contra fun hx ↦ ?_
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Z := (↑(⨆ a, V a) : Set X)ᶜ) ⟨x, hx⟩
    (⨆ a, V a).isOpen.isClosed_compl.isLocallyClosed
  exact hy (Opens.mem_iSup.2 ⟨⟨y, hyc⟩, hV ⟨y, hyc⟩⟩)

/-- A rational point lies on the equalizer exactly when the two maps agree on it. -/
theorem mem_range_equalizer_iff {W X : Scheme.{u}} (t : W ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    [X.IsSeparated] (f g : W ⟶ X) (c : Spec (.of k) ⟶ W) (hc : c ≫ t = 𝟙 _) :
    c (IsLocalRing.closedPoint k) ∈ Set.range (equalizer.ι f g) ↔ c ≫ f = c ≫ g := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun h ↦ ⟨equalizer.lift c h (IsLocalRing.closedPoint k), by
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (by simp only [equalizer.lift_ι])⟩⟩
  have hz : IsClosed {c (IsLocalRing.closedPoint k)} := ((pointEquivClosedPoint t) ⟨c, hc⟩).2
  have hcl : IsClosed {e} := by
    have := hz.preimage (equalizer.ι f g).continuous
    rwa [show equalizer.ι f g ⁻¹' {c (IsLocalRing.closedPoint k)} = {e} by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← he]
      exact (equalizer.ι f g).isClosedEmbedding.injective.eq_iff] at this
  let p := pointOfClosedPoint (equalizer.ι f g ≫ t) e hcl
  have hp : p ≫ equalizer.ι f g = c := by
    refine ext_of_apply_closedPoint_eq t ?_ hc ?_
    · rw [Category.assoc]
      exact pointOfClosedPoint_comp _ _ _
    · exact (Scheme.Hom.comp_apply _ _ _).trans
        ((congrArg _ (pointOfClosedPoint_apply _ _ _ _)).trans he)
  rw [← hp, Category.assoc, Category.assoc, equalizer.condition]

/-- If systems of coordinates on a proper scheme separate each rational point from all but
finitely many, the scheme is projective. -/
theorem exists_isClosedImmersion_of_separates (s : Y ⟶ Spec (.of k)) [IsProper s] {ι : Type*}
    {n : ι → ℕ} (D : ∀ i, ProjectiveCoordinates s (n i))
    (hfin : ∀ a : Spec (.of k) ⟶ Y, a ≫ s = 𝟙 _ → {b : Spec (.of k) ⟶ Y | b ≫ s = 𝟙 _ ∧
      ∀ i, b ≫ (D i).toProjectiveSpace = a ≫ (D i).toProjectiveSpace}.Finite) :
    ∃ (M : ℕ) (f : Y ⟶ projectiveSpaceRing M k),
      IsClosedImmersion f ∧ f ≫ projectiveSpaceToBase M k = s := by
  have hsep : ∀ m, (projectiveSpaceRing m k).IsSeparated := fun m ↦ by
    constructor
    rw [← terminal.comp_from (projectiveSpaceToBase m k)]
    infer_instance
  let t : pullback s s ⟶ Spec (.of k) := pullback.fst s s ≫ s
  have : IsProper t := inferInstance
  have : IsLocallyNoetherian (pullback s s) := LocallyOfFiniteType.isLocallyNoetherian t
  have : CompactSpace ↥(pullback s s) := QuasiCompact.compactSpace_of_compactSpace t
  have : IsNoetherian (pullback s s) := {}
  let Z : ι → Closeds ↥(pullback s s) := fun i ↦
    ⟨Set.range (equalizer.ι (pullback.fst s s ≫ (D i).toProjectiveSpace)
      (pullback.snd s s ≫ (D i).toProjectiveSpace)),
      (Scheme.Hom.isClosedEmbedding _).isClosed_range⟩
  obtain ⟨W, ⟨F, rfl⟩, hmin⟩ := (wellFounded_lt (α := Closeds ↥(pullback s s))).has_min
    (Set.range fun F : Finset ι ↦ F.inf Z) ⟨_, ∅, rfl⟩
  have hall : ∀ i, F.inf Z ≤ Z i := fun i ↦ by
    classical
    by_contra hi
    refine hmin ((insert i F).inf Z) ⟨_, rfl⟩ ?_
    rw [Finset.inf_insert]
    exact inf_le_right.lt_of_ne fun e ↦ hi (inf_eq_right.1 e)
  obtain ⟨N, E, hE⟩ := ProjectiveCoordinates.exists_separates D F
  have : IsProper (E.toProjectiveSpace ≫ projectiveSpaceToBase N k) := by
    rwa [E.toProjectiveSpace_toBase]
  have : IsProper E.toProjectiveSpace := IsProper.of_comp _ (projectiveSpaceToBase N k)
  have : JacobsonSpace ↥Y := LocallyOfFiniteType.jacobsonSpace s
  have : JacobsonSpace ↥(projectiveSpaceRing N k) :=
    LocallyOfFiniteType.jacobsonSpace (projectiveSpaceToBase N k)
  have hrange : ∀ (a b : Spec (.of k) ⟶ Y) (h : a ≫ s = 𝟙 _ ∧ b ≫ s = 𝟙 _) i,
      pullback.lift a b (h.1.trans h.2.symm) (IsLocalRing.closedPoint k) ∈ Z i ↔
        a ≫ (D i).toProjectiveSpace = b ≫ (D i).toProjectiveSpace := fun a b h i ↦ by
    refine (mem_range_equalizer_iff t _ _ _ ?_).trans ?_
    · rw [pullback.lift_fst_assoc, h.1]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  have : IsFinite E.toProjectiveSpace := by
    refine isFinite_of_finite_fibres _ fun x hx ↦ finite_of_finite_inter_closedPoints
      (hx.preimage E.toProjectiveSpace.continuous) ?_
    rcases Set.eq_empty_or_nonempty (E.toProjectiveSpace ⁻¹' {x} ∩ closedPoints Y) with he | ⟨y, hy⟩
    · rw [he]
      exact Set.finite_empty
    set a := pointOfClosedPoint s y hy.2
    refine ((hfin a (pointOfClosedPoint_comp _ _ _)).image
      fun b ↦ b (IsLocalRing.closedPoint k)).subset fun y' hy' ↦
        ⟨pointOfClosedPoint s y' hy'.2, ⟨pointOfClosedPoint_comp _ _ _, fun i ↦ ?_⟩,
          pointOfClosedPoint_apply _ _ _ _⟩
    have hb := pointOfClosedPoint_comp s y' hy'.2
    have hag := pointOfClosedPoint_comp s y hy.2
    refine ((hrange a _ ⟨hag, hb⟩ i).1 (hall i ?_)).symm
    have heq : a ≫ E.toProjectiveSpace = pointOfClosedPoint s y' hy'.2 ≫ E.toProjectiveSpace := by
      refine ext_of_apply_closedPoint_eq (projectiveSpaceToBase N k) ?_ ?_ ?_
      · rw [Category.assoc, E.toProjectiveSpace_toBase, hag]
      · rw [Category.assoc, E.toProjectiveSpace_toBase, hb]
      · exact ((congrArg E.toProjectiveSpace (pointOfClosedPoint_apply _ _ _ _)).trans
          (Set.mem_singleton_iff.1 hy.1)).trans
            ((congrArg E.toProjectiveSpace (pointOfClosedPoint_apply _ _ _ _)).trans
              (Set.mem_singleton_iff.1 hy'.1)).symm
    rw [← SetLike.mem_coe, Closeds.coe_finset_inf]
    simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply]
    exact fun j hj ↦ (hrange a _ ⟨hag, hb⟩ j).2 (hE _ _ (hag.trans hb.symm) heq j hj)
  exact exists_isClosedImmersion_of_isFinite s E.toProjectiveSpace E.toProjectiveSpace_toBase

end AlgebraicGeometry
