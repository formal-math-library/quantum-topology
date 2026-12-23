/-
The states on the bounding circle.
-/
import Canon.Lemmas.CircleCore.States.AnnulusStates
import Canon.Lemmas.CircleCore.States.BowlSurfaces
import Canon.Lemmas.CircleCore.States.DentSections
import Canon.Lemmas.CircleCore.States.SurfaceStacks

/-!
# The states on the bounding circle

In every sheet over the bounding circle the states can be recovered from their values, since the
circle can be put round a bowl, and all endomorphisms of the plain sheet are values, since the sheet
can have a dent over the circle. So the states on the bounding circle form the category of double
loops.

## Main results

* `AdditionalLemmas.CircleCore.Bowl.isOver_surface`: the bowl with the core is an annulus.
* `AdditionalLemmas.CircleCore.SheetOver.exists_recovery`: states can be recovered from their values.
* `AdditionalLemmas.CircleCore.SheetOver.isEquivalence_value`: their values are an equivalence.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion

noncomputable section

namespace AdditionalLemmas.CircleCore

namespace Bowl

open DiscFamily

/-- The disc of the core. -/
@[simps]
def coreDisc : DiscFamily 1 where
  discs _ := {core}
  pos h := by
    obtain rfl := Finset.mem_singleton.1 h
    norm_num [core]
  apart h h' hd := (hd (Subsingleton.elim _ _)
    ((Finset.mem_singleton.1 h).trans (Finset.mem_singleton.1 h').symm)).elim
  inside h q hq := by
    obtain rfl := Finset.mem_singleton.1 h
    rw [discHeight_core] at hq
    exact (circleHeight_lt_of_le (by linarith)).trans (by norm_num)

/-- **The bowl with the core is an annulus.** -/
theorem isOver_surface : IsOver surface coreDisc (-206) where
  discs := (Finset.coe_singleton core).symm
  level := rfl
  hasWells := by
    refine ⟨fun {d q} hd hq => ?_, fun {q} h => isCut_top.above (by
      rintro ⟨_, rfl⟩
      exact h core (Finset.mem_singleton_self _))⟩
    obtain rfl := Finset.mem_singleton.1 hd
    have h := discHeight_core q
    change top q = _
    rw [top_of_lt (circleHeight_lt_of_le (by linarith)).le, whole_of_le (by linarith), cap,
      well_of_le (by linarith), h]
    ring

end Bowl

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} (h : IsAdapted f x)
  (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))

include h₀ in
/-- **The states on the bounding circle can be recovered from their values**, in any sheet. -/
theorem SheetOver.exists_recovery (hS : ∀ m, IsNFoldSegal (R.obj m)) (e : SheetOver Discs.circle) :
    ∃ K : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ hoCat (Fill f Discs.circle),
      Nonempty (e.value h (𝟭 _) ⋙ K ≅ 𝟭 _) := by
  have hM : 1 ≤ 3 := by norm_num
  let c : Chart Bowl.surface.bordism := ⟨Bowl.surface.stack 0, Bowl.surface.colouring 0,
    Bowl.surface.bordism_colouring, (Bowl.surface.colouring 0).wholePlate⟩
  let a : SheetOver Bowl.surface.bordism := ⟨c, c.nonempty_sheets.some⟩
  let a' : SheetOver Bowl.capBordism := ⟨Bowl.capChart, Bowl.capChart.nonempty_sheets.some⟩
  have κ' := a'.levelValue h (𝟭 _) Bowl.face_zero_cap Bowl.face_one_cap Bowl.discSheet (a.face rfl)
  rw [Bowl.discSheet.value_eq h h₀] at κ'
  obtain ⟨K, ⟨i⟩⟩ := (Bowl.cells h₀ h.clusters hM).exists_recovery h.target
    (Bowl.hasPlaceBelow_top h₀ h.clusters hM) (Bowl.hasPlaceBelow_deep h₀ h.clusters hM)
    (Bowl.hasPlace h₀ h.clusters hM h) (face_gridsHom f rfl)
    (face_gridsHom f Bowl.surface.face_zero) (face_gridsHom f Bowl.face_one_cap)
    (face_gridsHom f Bowl.face_zero_cap)
    (a.levelValue h (𝟭 _) Bowl.surface.face_zero rfl e (a.face rfl)) κ'
  exact ⟨K, nonempty_iso_of_isOver f h₀ h.target hS rfl Bowl.isOver_surface i⟩

include h₀ in
/-- **The states on the bounding circle form the category of double loops**: their values in a sheet
are an equivalence. -/
theorem SheetOver.isEquivalence_value (hS : ∀ m, IsNFoldSegal (R.obj m)) {B : Type*} [Category* B]
    (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B) [F.IsEquivalence] (e : SheetOver Discs.circle) :
    (e.value h F).IsEquivalence := by
  let V := e.value h (𝟭 _)
  obtain ⟨K, ⟨i⟩⟩ := e.exists_recovery h h₀ hS
  obtain ⟨_, A, _⟩ := e.exists_section h₀ h
  have j : K ⋙ V ≅ 𝟭 _ := ((Functor.whiskeringLeft _ _ _).obj (A ⋙ V)).preimageIso
    (A.isoWhiskerLeft (triangleIso i V ≪≫ V.leftUnitor))
  have : V.IsEquivalence := .mk' K i.symm j
  exact inferInstanceAs (V ⋙ F).IsEquivalence

end AdditionalLemmas.CircleCore

end
