/-
Left adjoints of arrows, and the case of a zero one.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.EndDuals
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.RetractReadings

/-!
# Retracts of identities at an arrow with a zero left adjoint

A class of a retract of the identity of a right adjoint is the mate of one of its left adjoint.
When the identity of the left adjoint has only one endomorphism, so that its retracts are
isomorphic to it, the class is the identity.

## Main results

* `HigherFusion.ReadsIdRetract.conjugate_symm`: mates at the left adjoint.
* `HigherFusion.exists_leftAdjoint_arrow`: left adjoint arrows.
* `HigherFusion.eq_id_of_subsingleton_leftAdjoint`: the zero case.
-/

universe v

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} {hX : IsCompleteNFoldSegal X}
  {x z : X.Obj}

/-- Readings of classes of retracts of identities pass to mates at left adjoints. -/
theorem ReadsIdRetract.conjugate_symm {F : markedObj (n := n + 1) hX z ⟶ markedObj
    (n := n + 1) hX x}
    {F' : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX z}
    (adj : Bicategory.Adjunction F F') {θ : F' ⟶ F'} (h : ReadsIdRetract hX θ) :
    ReadsIdRetract hX ((Bicategory.conjugateEquiv adj adj).symm θ) := by
  let a : F ⟶ F ≫ F' ≫ F := (λ_ _).inv ≫ adj.unit ▷ F ≫ (α_ _ _ _).hom
  let b : F ≫ F' ≫ F ⟶ F := F ◁ adj.counit ≫ (ρ_ _).hom
  have hab : a ≫ b = 𝟙 F := by
    calc
      _ = 𝟙 _ ⊗≫ Bicategory.leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        simp only [a, b, Bicategory.leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  have h₁ : ReadsIdRetract hX (a ≫ b) := by
    obtain ⟨q, ⟨j⟩⟩ := exists_arrowHom_iso hX F
    exact ⟨q, j, 𝟙 _, isIdRetractClass_id q, by rw [hab]; simp⟩
  convert h₁.sandwich ((h.whiskerRight F).whiskerLeft F) using 1
  rw [Bicategory.conjugateEquiv_symm_apply']
  simp only [a, b]
  bicategory

/-- The class of a retract of an identity with a single endomorphism is the identity. -/
theorem IsIdRetractClass.eq_id_of_subsingleton {m : ℕ} {Y : NUpleSimplicialSpace.{v} (m + 2)}
    (hY : IsCompleteNFoldSegal Y) {a : Y.Obj} [Subsingleton (End (hoCat.mk (Y.idHom a)))]
    {φ : hoCat.mk a ⟶ hoCat.mk a} (h : IsIdRetractClass φ) : φ = 𝟙 _ := by
  obtain ⟨e, rfl, ⟨R⟩⟩ := h
  let i : hoCat.mk e ≅ hoCat.mk (Y.idHom a) := ⟨R.i, R.r, R.retract,
    Subsingleton.elim (α := End (hoCat.mk (Y.idHom a))) _ _⟩
  exact (homMk_eq_of_iso hY i).trans (hoCat.homMk_idHom a)

/-- When arrows have adjoints, every arrow has an arrow as left adjoint. -/
theorem exists_leftAdjoint_arrow {X : NUpleSimplicialSpace.{0} 3} (hX : IsCompleteNFoldSegal X)
    (h : AdmitsAdjointCells (X.cells 1)) {x z : X.Obj} (l : (X.homSpace x z).Obj) :
    ∃ f : (X.homSpace z x).Obj, Nonempty (Bicategory.Adjunction
      ((arrowHom (n := 0) hX z x).obj (hoCat.mk f)) ((arrowHom hX x z).obj (hoCat.mk l))) := by
  obtain ⟨⟨g, ⟨adj⟩⟩, -⟩ := adjoints_of_admitsAdjointCells (n := 1) hX h
    ((arrowHom (n := 0) hX x z).obj (hoCat.mk l))
  have := essSurj_markedHom (n := 1) hX (x := z) (y := x)
  let F := arrowHom (n := 0) hX z x
  obtain ⟨f, hf⟩ := hoCat.mk_bijective.2 (F.objPreimage g)
  exact ⟨f, ⟨adj.ofIsoLeft ((F.objObjPreimageIso g).symm ≪≫
    eqToIso (congrArg F.obj hf.symm))⟩⟩

/-- **The zero case**: a class of a retract of the identity of an arrow is the identity when the
identity of a left adjoint has a single endomorphism. -/
theorem eq_id_of_subsingleton_leftAdjoint (hX : IsCompleteNFoldSegal X)
    {f : (X.homSpace z x).Obj} {l : (X.homSpace x z).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX z x).obj (hoCat.mk f))
      ((arrowHom hX x z).obj (hoCat.mk l)))
    [Subsingleton (End (hoCat.mk ((X.homSpace z x).idHom f)))]
    {e : hoCat.mk l ⟶ hoCat.mk l} (he : IsIdRetractClass e) : e = 𝟙 _ := by
  let θ := (arrowHom hX x z).map e
  obtain ⟨φ, hφ, h⟩ :=
    ((readsIdRetract_map (hX := hX) he).conjugate_symm adj).exists_class (Iso.refl _)
  rw [hφ.eq_id_of_subsingleton (isCompleteNFoldSegal_homSpace hX z x)] at h
  have h' : (Bicategory.conjugateEquiv adj adj).symm θ = 𝟙 _ := h.trans (by simp)
  rw [Equiv.symm_apply_eq, Bicategory.conjugateEquiv_id] at h'
  exact (arrowHom hX x z).map_injective (h'.trans ((arrowHom hX x z).map_id _).symm)

end HigherFusion

end
