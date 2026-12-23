import Canon.Lemmas.SharedLemmasB.SurfaceCharacters
import Canon.Lemmas.CharacterVariety.SLnUniversalTrace

/-!
# The invariant functions on the representations in `SL₂`, in three forms

`CharacterVariety.CharRing k Γ` and `Skein.characterRing k n Γ` are rings of functions on the
representations of a group `Γ` that conjugation by invertible matrices leaves unchanged, the first
for matrices of size two and the second for any size.  For the group of a closed surface,
`ChainFactorization.ClassicalCharacterVariety.CoordinateRing` is the ring of functions that the
coaction of an affine group leaves unchanged.  For matrices of size two the three rings agree.

## Main results

* `Checks.UniversalRings.map_charRing`: the first two rings agree, for every group.
* `Checks.UniversalRings.exists_map_characterRing`: the last two agree, for a surface group.
-/

open CharacterVariety HopfAlgebra.SpecialLinearFunctions ChainFactorization Matrix

noncomputable section

namespace Checks.UniversalRings

variable (k : Type*) [CommRing k] (Γ : Type*) [Group Γ]

/-- The isomorphism between the two rings of functions on the representations in `SL₂` that
carries the class of each indeterminate to its class. -/
def repRingEquiv : RepRing k Γ ≃ₐ[k] Skein.SLRepRing k 2 Γ :=
  Ideal.quotientEquivAlgOfEq k (SharedLemmasB.span_repRelations k Γ)

/-- The isomorphism carries the universal matrix of an element to its universal matrix. -/
theorem map_univMatrix (γ : Γ) : (RepRing.univMatrix k Γ γ).map (repRingEquiv k Γ) =
    (Skein.universalRep k 2 Γ γ).1 :=
  rfl

/-- The isomorphism turns one conjugation of the universal matrices into the other. -/
theorem map_conjHom_univMatrix (P : GL (Fin 2) k) (γ : Γ) :
    ((RepRing.univMatrix k Γ γ).map (RepRing.conjHom k Γ P)).map (repRingEquiv k Γ) =
      ((RepRing.univMatrix k Γ γ).map (repRingEquiv k Γ)).map (Skein.conjAction k 2 Γ P) := by
  have h₁ : (RepRing.univMatrix k Γ γ).map (RepRing.conjHom k Γ P) =
      (P⁻¹).1.map (algebraMap k _) * RepRing.univMatrix k Γ γ * P.1.map (algebraMap k _) :=
    RepRing.map_liftHom_univMatrix _ γ
  have h₂ : (Skein.universalRep k 2 Γ γ).1.map (Skein.conjAction k 2 Γ P) =
      (P⁻¹).1.map (algebraMap k _) * (Skein.universalRep k 2 Γ γ).1 * P.1.map (algebraMap k _) :=
    Matrix.ext fun i j => Skein.SLRepRing.lift_entry_universalRep _ γ i j
  have hc (M : Matrix (Fin 2) (Fin 2) k) : (M.map (algebraMap k (RepRing k Γ))).map
      (repRingEquiv k Γ) = M.map (algebraMap k (Skein.SLRepRing k 2 Γ)) :=
    Matrix.ext fun i j => (repRingEquiv k Γ).commutes (M i j)
  rw [map_univMatrix, h₁, h₂, Matrix.map_mul, Matrix.map_mul, map_univMatrix, hc, hc]

/-- The isomorphism turns one conjugation by an invertible matrix into the other. -/
theorem repRingEquiv_conjHom (P : GL (Fin 2) k) (x : RepRing k Γ) :
    repRingEquiv k Γ (RepRing.conjHom k Γ P x) =
      Skein.conjAction k 2 Γ P (repRingEquiv k Γ x) := by
  have h : (repRingEquiv k Γ).toAlgHom.comp (RepRing.conjHom k Γ P) =
      (Skein.conjAction k 2 Γ P).comp (repRingEquiv k Γ).toAlgHom :=
    RepRing.algHom_ext_univMatrix k Γ fun γ => Matrix.ext fun i j => by
      have h := congrFun (congrFun (map_conjHom_univMatrix k Γ P γ) i) j
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply] at h
      rw [Matrix.map_apply, Matrix.map_apply, AlgHom.comp_apply, AlgHom.comp_apply]
      exact h
  exact DFunLike.congr_fun h x

/-- **The invariant functions agree.**  The isomorphism carries the universal character ring of a
group onto the ring of the invariant functions on its representations in `SL₂`. -/
theorem map_charRing :
    (CharRing k Γ).map (repRingEquiv k Γ).toAlgHom = Skein.characterRing k 2 Γ := by
  refine SetLike.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (repRingEquiv k Γ).surjective y
  refine (Function.Injective.mem_set_image (repRingEquiv k Γ).injective).trans ?_
  refine Iff.trans (forall_congr' fun P => ?_) Algebra.mem_iInf.symm
  rw [AlgHom.mem_equalizer, ← repRingEquiv_conjHom]
  exact (repRingEquiv k Γ).injective.eq_iff.symm

/-- **The invariant functions of a closed surface.**  The ring of the functions on the
representations of the group of the closed surface of genus `g` in `SL₂(ℂ)` is isomorphic to the
ring of the fibre of the moment map, the entries of the universal matrix of each generator going to
those of its tautological point, and the invariant functions of the first correspond to those of
the second. -/
theorem exists_map_characterRing (g : ℕ) :
    ∃ e : Skein.SLRepRing ℂ 2 (SurfaceGroup g) ≃ₐ[ℂ]
        ClassicalCharacterVariety.RepRing (HopfAlgebra.SpecialLinearFunctions ℂ 2) g,
      (∀ i a b, e ((Skein.universalRep ℂ 2 (SurfaceGroup g) (PresentedGroup.of i)).1 a b) =
        (ClassicalCharacterVariety.repPoint _ g i).hom (entry ℂ 2 a b)) ∧
      (Skein.characterRing ℂ 2 (SurfaceGroup g)).map e.toAlgHom =
        ClassicalCharacterVariety.CoordinateRing (HopfAlgebra.SpecialLinearFunctions ℂ 2) g := by
  refine ⟨(repRingEquiv ℂ (SurfaceGroup g)).symm.trans
    (SharedLemmasB.SurfaceCharacters.repRingEquiv g), fun i a b => ?_, ?_⟩
  · have h := congrFun (congrFun (map_univMatrix ℂ (SurfaceGroup g) (PresentedGroup.of i)) a) b
    rw [Matrix.map_apply] at h
    rw [AlgEquiv.trans_apply, ← h, AlgEquiv.symm_apply_apply]
    exact (SharedLemmasB.existsUnique_repRing_equiv_surfaceGroup g).choose_spec.1 i a b
  · rw [← map_charRing, Subalgebra.map_map, ← SharedLemmasB.SurfaceCharacters.map_charRing]
    refine congrArg (fun f => (CharRing ℂ (SurfaceGroup g)).map f) (AlgHom.ext fun x => ?_)
    exact congrArg _ ((repRingEquiv ℂ (SurfaceGroup g)).symm_apply_apply x)

end Checks.UniversalRings
