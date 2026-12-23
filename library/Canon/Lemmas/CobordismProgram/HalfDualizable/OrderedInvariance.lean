import Canon.Lemmas.CobordismProgram.HalfDualizable.Endomorphism
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.Lemmas.CobordismProgram.HalfDualizable.Target

/-!
# Half dualizable objects of ordered targets fill path components

In a target given by categories with ordered hom-sets a right adjoint of a morphism is one in the
order, and so is unchanged when the ends are replaced by isomorphic objects.  Hence objects in one
path component of the space of objects are half dualizable together, and the space of half
dualizable objects is a union of path components.  The max-plus target is one of these targets.

## Main results

* `CobordismProgram.HalfDualizableTarget.isRightAdjointHom_comp_iso`
* `CobordismProgram.HalfDualizableTarget.isHalfDualizable_iff_of_π₀_eq_ordered`
* `CobordismProgram.HalfDualizableTarget.mem_halfDualizableCore_iff_exists_ordered`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace CobordismProgram.HalfDualizableTarget

/-- A right adjoint in an ordered nerve stays one when the source of the left adjoint is replaced
by an isomorphic object. -/
theorem isRightAdjointHom_comp_iso (A : OrderedCat)
    {P P' Q : hoCat ((truncation 1 1).obj (orderedNerve.obj A))} (i : P' ≅ P) {f : P ⟶ Q}
    {g : Q ⟶ P} (h : IsRightAdjointHom (orderedNerve.obj A) f g) :
    IsRightAdjointHom (orderedNerve.obj A) (i.hom ≫ f) (g ≫ i.inv) := by
  obtain ⟨c, rfl⟩ := (orderedHoFunctor_obj_bijective A).2 P
  obtain ⟨c', rfl⟩ := (orderedHoFunctor_obj_bijective A).2 P'
  obtain ⟨d, rfl⟩ := (orderedHoFunctor_obj_bijective A).2 Q
  let F := orderedHoFunctor A
  obtain ⟨l, rfl⟩ := F.map_surjective f
  obtain ⟨r, rfl⟩ := F.map_surjective g
  obtain ⟨h₁, h₂⟩ := le_of_isRightAdjointHom h
  let j : c' ≅ c := F.preimageIso i
  have hj : F.mapIso j = i := Iso.ext (F.map_preimage _)
  obtain ⟨k₁, k₂⟩ := adjoint_conj j (Iso.refl d) h₁ h₂
  have := isRightAdjointHom_of_le k₁ k₂
  simpa [← hj, F] using this

variable {G : SegalGamma ⥤ OrderedCat}

/-- Isomorphic objects of an ordered target are half dualizable together. -/
theorem isHalfDualizable_of_iso_ordered (hC : IsSymmetricMonoidalComplete (G ⋙ orderedNerve))
    {x x₂ : ((G ⋙ orderedNerve).obj (1 : ℕ)).Obj}
    (e : (hoCat.mk (toTruncObj _ x₂) :
        hoCat (((G ⋙ orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ))) ≅
      hoCat.mk (toTruncObj _ x))
    (h : IsHalfDualizable hC x) : IsHalfDualizable hC x₂ := by
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  obtain ⟨y, p, q, hf⟩ := (isHalfDualizable_iff_coevaluation hC x).1 h
  refine (isHalfDualizable_iff_coevaluation hC x₂).2
    ⟨y, @exactPairingCongrLeft _ _ _ _ _ y p e, @exactPairingCongrLeft _ _ _ _ _ y q e, ?_⟩
  have h' := isRightAdjointHom_comp_iso (G.obj (1 : ℕ)) (whiskerRightIso e y) hf
  refine (congrArg₂ (IsRightAdjointHom _) ?_ rfl).mp h'
  change e.hom ▷ y ≫ (β_ _ y).hom ≫ p.evaluation' = (β_ _ y).hom ≫ y ◁ e.hom ≫ p.evaluation'
  rw [BraidedCategory.braiding_naturality_left_assoc]

/-- **In an ordered target half dualizability only depends on the path component.** -/
theorem isHalfDualizable_iff_of_π₀_eq_ordered
    (hC : IsSymmetricMonoidalComplete (G ⋙ orderedNerve))
    {x x₂ : ((G ⋙ orderedNerve).obj (1 : ℕ)).Obj} (h : SSet.π₀.mk x = SSet.π₀.mk x₂) :
    IsHalfDualizable hC x ↔ IsHalfDualizable hC x₂ := by
  let φ := ((G ⋙ orderedNerve).obj (1 : ℕ)).map
    (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op
  have h' : SSet.π₀.mk (φ.app (op ⦋0⦌) x) = SSet.π₀.mk (φ.app (op ⦋0⦌) x₂) :=
    (SSet.mapπ₀_mk φ x).symm.trans ((congrArg (SSet.mapπ₀ φ) h).trans (SSet.mapπ₀_mk φ x₂))
  obtain ⟨e⟩ := CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq
    (X := ((G ⋙ orderedNerve) ⋙ truncation 1 1).obj (1 : ℕ))
    (x := toTruncObj _ x) (y := toTruncObj _ x₂) h'
  exact ⟨isHalfDualizable_of_iso_ordered hC e.symm, isHalfDualizable_of_iso_ordered hC e⟩

/-- **In an ordered target the space of half dualizable objects is a union of path components**:
a simplex lies in it exactly when some vertex of it is half dualizable. -/
theorem mem_halfDualizableCore_iff_exists_ordered
    (hC : IsSymmetricMonoidalComplete (G ⋙ orderedNerve)) {Δ : SimplexCategoryᵒᵖ}
    (s : ((G ⋙ orderedNerve).obj (1 : ℕ)).core.obj Δ) :
    s ∈ (halfDualizableCore hC).obj Δ ↔
      ∃ v : ⦋0⦌ ⟶ Δ.unop,
        IsHalfDualizable hC (((G ⋙ orderedNerve).obj (1 : ℕ)).core.map v.op s) := by
  refine ⟨fun h ↦ ⟨_, h (SimplexCategory.const ⦋0⦌ Δ.unop 0)⟩, fun ⟨v, hv⟩ w ↦ ?_⟩
  refine (isHalfDualizable_iff_of_π₀_eq_ordered hC ?_).1 hv
  rw [SimplexCategory.eq_const_of_zero v, SimplexCategory.eq_const_of_zero w]
  exact π₀_mk_vertex_eq (K := ((G ⋙ orderedNerve).obj (1 : ℕ)).core) s _ _

end CobordismProgram.HalfDualizableTarget
