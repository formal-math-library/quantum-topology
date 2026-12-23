import Canon.Bridge.Proofs.HigherCat.Completion.Rezk
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Components

/-!
# Universal completions are Dwyer–Kan equivalences

The stages of the directions, from the last down to the first, replace an n-fold Segal space by a
complete one along surjective Dwyer–Kan equivalences, and a complete one by complete ones along
levelwise weak equivalences, naturally up to homotopy. By the universal property a completion
factors both of them, so it is itself a surjective Dwyer–Kan equivalence: this is two out of six.

## Main results

* `HigherCat.isSurjDwyerKan_of_comp_of_comp`
* `HigherCat.isSurjDwyerKan_of_universal`
* `HigherCat.isDwyerKanEquivalence_of_universal`
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon (mapSpace)
open Canon.MultiSimplicialSpace (exists_isStageLike stage stageMap IsStageLike)

namespace HigherCat

open NUpleSimplicialSpace

/-- Two out of six for weak homotopy equivalences. -/
theorem isWeakEquivalence_of_comp_of_comp {W X Y Z : SSet.{u}} {f : W ⟶ X} {r : X ⟶ Y} {g : Y ⟶ Z}
    (hfr : IsWeakEquivalence (f ≫ r)) (hrg : IsWeakEquivalence (r ≫ g)) : IsWeakEquivalence f := by
  rw [← Bridge.isWeakEquivalence_iff] at hfr hrg
  have hr : Canon.IsWeakEquivalence r := fun T hT => by
    refine ⟨fun a b h => (hfr T hT).1 ?_, fun c => ?_⟩
    · rw [MonoidalClosed.pre_map, NatTrans.comp_app, SSet.mapπ₀_comp_apply,
        SSet.mapπ₀_comp_apply, h]
    · obtain ⟨d, hd⟩ := (hrg T hT).2 c
      rw [MonoidalClosed.pre_map, NatTrans.comp_app, SSet.mapπ₀_comp_apply] at hd
      exact ⟨_, hd⟩
  exact (Bridge.isWeakEquivalence_iff f).1 ((Canon.IsWeakEquivalence.comp_iff_left hr).1 hfr)

/-- A map is a surjective Dwyer–Kan equivalence when it has a composite that is one, with a map
that has a composite that is a levelwise weak homotopy equivalence. -/
theorem isSurjDwyerKan_of_comp_of_comp : ∀ {n : ℕ} {W X Y Z : NUpleSimplicialSpace.{u} n}
    {f : W ⟶ X} {r : X ⟶ Y} {g : Y ⟶ Z}, (∀ K, SSet.KanComplex (X.obj K)) →
    (∀ K, SSet.KanComplex (Z.obj K)) → IsSurjDwyerKan (f ≫ r) →
    (∀ K, IsWeakEquivalence ((r ≫ g).app K)) → IsSurjDwyerKan f := by
  intro n
  induction n with
  | zero =>
    intro W X Y Z f r g _ _ hfr hrg
    exact isWeakEquivalence_of_comp_of_comp hfr (hrg _)
  | succ n ih =>
    intro W X Y Z f r g kX kZ hfr hrg
    refine ⟨fun y => ?_, fun x x' => ?_⟩
    · obtain ⟨x, hx⟩ := hfr.1 (objMap r y)
      refine ⟨x, (hrg (op (zeroIndex (n + 1)))).bijective_mapπ₀.1 ?_⟩
      exact congrArg (SSet.mapπ₀ (g.app (op (zeroIndex (n + 1))))) hx
    · refine ih (r := homSpaceMap r (objMap f x) (objMap f x')) (g := homSpaceMap g _ _)
        (kanComplex_homSpace_obj kX _ _) (kanComplex_homSpace_obj kZ _ _)
        ((homSpaceMap_comp f r x x') ▸ hfr.2 x x') fun K => ?_
      rw [← homSpaceMap_comp]
      exact isWeakEquivalence_homSpaceMapOfEq_app (r ≫ g) rfl rfl kX kZ hrg K

variable {n : ℕ}

/-- From the last direction down, stages complete a map into a complete space along surjective
Dwyer–Kan equivalences, up to homotopy. -/
theorem exists_completeFrom_surjDwyerKan {X A : NUpleSimplicialSpace.{u} n} (f : X ⟶ A)
    (hX : Canon.MultiSimplicialSpace.IsNFoldSegalSpace X) (hX' : Canon.IsInjectivelyFibrant X)
    (hA : Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace A)
    (hA' : Canon.IsInjectivelyFibrant A) (d : ℕ) :
    ∃ (Y B : NUpleSimplicialSpace.{u} n) (u : X ⟶ Y) (e : A ⟶ B) (g : Y ⟶ B),
      Canon.MultiSimplicialSpace.IsNFoldSegalSpace Y ∧ Canon.IsInjectivelyFibrant Y ∧
      (∀ j : Fin n, n ≤ j + d → ∀ k : Canon.MultiSimplex n, (∀ l, j < l → k l = ⦋0⦌) →
        (Canon.MultiSimplicialSpace.direction Y j k).IsCompleteSegalSpace) ∧
      Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace B ∧ Canon.IsInjectivelyFibrant B ∧
      IsSurjDwyerKan u ∧ IsSurjDwyerKan e ∧
      SSet.π₀.mk (mapSpace.ofHom (f ≫ e)) = SSet.π₀.mk (mapSpace.ofHom (u ≫ g)) := by
  induction d with
  | zero =>
    exact ⟨X, A, 𝟙 X, 𝟙 A, f, hX, hX', fun j hj => absurd j.isLt (by omega), hA, hA',
      isSurjDwyerKan_of_forall_isWeakEquivalence _ hX'.kanComplex_obj hX'.kanComplex_obj
        fun _ => isWeakEquivalence_of_isIso _,
      isSurjDwyerKan_of_forall_isWeakEquivalence _ hA'.kanComplex_obj hA'.kanComplex_obj
        fun _ => isWeakEquivalence_of_isIso _, by simp⟩
  | succ d ih =>
    obtain ⟨Y, B, u, e, g, hY, hY', hc, hB, hB', hu, he, sq⟩ := ih
    by_cases hd : n ≤ d
    · exact ⟨Y, B, u, e, g, hY, hY', fun j _ => hc j (by omega), hB, hB', hu, he, sq⟩
    let i : Fin n := ⟨n - (d + 1), by omega⟩
    obtain ⟨uY, hu', sY⟩ := exists_isStageLike hY' hY i
    obtain ⟨uB, he', sB⟩ := exists_isStageLike hB' hB.toIsNFoldSegalSpace i
    have fY := Canon.MultiSimplicialSpace.isInjectivelyFibrant_stage hY'
      (Canon.MultiSimplicialSpace.isSegalAlong_of_isNFoldSegalSpace hY' hY i)
    have fB := Canon.MultiSimplicialSpace.isInjectivelyFibrant_stage hB'
      (Canon.MultiSimplicialSpace.isSegalAlong_of_isNFoldSegalSpace hB' hB.toIsNFoldSegalSpace i)
    refine ⟨stage i Y, stage i B, u ≫ uY, e ≫ uB, stageMap i g,
      Canon.MultiSimplicialSpace.isNFoldSegalSpace_stage hY' hY i, fY,
      fun j hj => Canon.MultiSimplicialSpace.isCompleteSegalSpace_direction_stage_of_le hY' hY
        (fun l hl => hc l (by have := Fin.lt_def.1 hl; simp only [i] at this; omega))
        (Fin.le_def.2 (by simp only [i]; omega)),
      Canon.MultiSimplicialSpace.isCompleteNFoldSegalSpace_stage hB' hB i, fB,
      hu.comp (isSurjDwyerKan_of_isStageLike hY' fY hY sY),
      he.comp (isSurjDwyerKan_of_isStageLike hB' fB hB.toIsNFoldSegalSpace sB), ?_⟩
    rw [← Category.assoc, Category.assoc u]
    exact (mapSpace.π₀_mk_ofHom_comp_right sq uB).trans ((congrArg
        (fun w => SSet.π₀.mk (mapSpace.ofHom w)) (Category.assoc u g uB)).trans
      (mapSpace.π₀_mk_ofHom_comp_left u (Canon.MultiSimplicialSpace.mk_ofHom_stageMap_eq
        hY' hY hB' hB.toIsNFoldSegalSpace g hu' he')))

/-- A completion in the sense of mapping spaces is a surjective Dwyer–Kan equivalence. -/
theorem isSurjDwyerKan_of_universal {X A : NUpleSimplicialSpace.{u} n} {η : X ⟶ A}
    (hη : Canon.MultiSimplicialSpace.IsCompletion η) : IsSurjDwyerKan η := by
  let i := Canon.InjectiveReplacement.unit X
  let j := Canon.InjectiveReplacement.unit A
  have hi := Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit X
  have hj := Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit A
  have hX' : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj X) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun k => hη.isNFold.isKan k
  have hA' : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj A) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun k => hη.isComplete.isKan k
  have cA := hη.isComplete.of_levelwise hj hA'.kanComplex_obj
  obtain ⟨Y, B, u, e, g, hY, hY', hc, hB, hB', hu, he, sq⟩ :=
    exists_completeFrom_surjDwyerKan (Canon.InjectiveReplacement.map η)
      (hη.isNFold.of_levelwise hi hX'.kanComplex_obj) hX' cA hA' n
  have cY : Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace Y :=
    ⟨hY, fun l k hk => hc l (by omega) k hk⟩
  have sq' : SSet.π₀.mk (mapSpace.ofHom (η ≫ j ≫ e)) =
      SSet.π₀.mk (mapSpace.ofHom ((i ≫ u) ≫ g)) := by
    rw [← Category.assoc, ← Canon.InjectiveReplacement.unit_map, Category.assoc, Category.assoc]
    exact mapSpace.π₀_mk_ofHom_comp_left i sq
  obtain ⟨c, hc'⟩ := (hη.universal Y cY hY').bijective_mapπ₀.2
    (SSet.π₀.mk (mapSpace.ofHom (i ≫ u)))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨r, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc'
  have hr : SSet.π₀.mk (mapSpace.ofHom (r ≫ g)) = SSet.π₀.mk (mapSpace.ofHom (j ≫ e)) :=
    (hη.universal B hB hB').bijective_mapπ₀.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
        ← Category.assoc]
      exact (mapSpace.π₀_mk_ofHom_comp_right hc' g).trans sq'.symm)
  refine isSurjDwyerKan_of_comp_of_comp (g := g) hη.isComplete.isKan hB'.kanComplex_obj
    ((isSurjDwyerKan_iff_of_π₀_eq hη.isNFold.isKan hY' hc').2
      ((isSurjDwyerKan_of_isLevelwiseWeakEquivalence hη.isNFold.isKan hX'.kanComplex_obj hi).comp
        hu)) fun K => (Bridge.isWeakEquivalence_iff _).1 ?_
  exact ((hj K).comp (he.isLevelwiseWeakEquivalence hA' hB' cA hB K)).congr_isHomotopic
    (mapSpace.isHomotopic_app_of_π₀_eq hB' hr K).symm

/-- A completion in the sense of mapping spaces is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_of_universal {X A : NUpleSimplicialSpace.{u} n} {η : X ⟶ A}
    (hη : Canon.MultiSimplicialSpace.IsCompletion η) : IsDwyerKanEquivalence η :=
  (isSurjDwyerKan_of_universal hη).isDwyerKanEquivalence hη.isComplete.isKan

end HigherCat
