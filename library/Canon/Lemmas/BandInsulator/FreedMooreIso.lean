import Canon.Lemmas.BandInsulator.FreedMooreHom
import Canon.Lemmas.BandInsulator.ReducedKaroubi

/-!
# Freed and Moore's reduced phases are their twisted K-group of the torus

The isomorphism of `AltlandZirnbauer.PhasesModOdd` with `KTheory.ModuleClasses`, where a system or
a bundle is zero if there is an odd automorphism of square one, carries the systems whose Bloch
bundle has an odd automorphism of any square to the bundles with such an automorphism, and back.
So it descends to the quotients by these.

## Main results

* `AltlandZirnbauer.FreedMoorePhases.existsUnique_addEquiv_blochTransform`: the isomorphism, which
  sends a system to any of its Bloch transforms.
-/

noncomputable section

open KTheory

namespace AltlandZirnbauer

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- Every graded bundle on the torus is, up to isomorphism, the graded band of a system. -/
lemma GappedSystem.exists_bandGraded_iso (T : GradedTwistedBundle σ.twist (.trivial _)) :
    ∃ P : GappedSystem σ, P.bandGraded.Iso T :=
  let ⟨_, _, _, hA, hs, hh, hi⟩ := T.exists_band
  ⟨_, (PhasesModOdd.bandGraded_crystallineSystem_iso ⟨hA, hh, hs⟩).trans hi.symm⟩

namespace FreedMoorePhases

/-- Homomorphisms out of the group agree if they agree on systems. -/
lemma hom_ext {G : Type*} [AddCommGroup G] {f g : FreedMoorePhases σ →+ G}
    (h : ∀ P, f (mk P) = g (mk P)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _
    (QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h))

/-- A system whose transform has an odd automorphism has the trivial phase. -/
lemma mk_of_hasOddLinearAutomorphism {P : GappedSystem σ}
    {T : GradedTwistedBundle σ.twist (.trivial _)} (h : P.IsBlochTransform T)
    (h' : T.HasOddLinearAutomorphism) : mk P = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨P, T, h, h', rfl⟩)

variable (σ) in
/-- The quotient map from the phases modulo those with an odd automorphism of square one. -/
def ofPhasesModOdd : PhasesModOdd σ →+ FreedMoorePhases σ :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) <| AddSubgroup.closure_mono
    fun _ ⟨P, T, h, h', e⟩ => ⟨P, T, h, h'.hasOddLinearAutomorphism, e⟩

/-- The Bloch transform is an isomorphism of the group of reduced phases with the twisted K-group of
the torus, whatever the signs of the symmetries are: there is one and only one that sends a system
to the class of its transforms. -/
theorem existsUnique_addEquiv_blochTransform : ∃! Φ : FreedMoorePhases σ ≃+ FreedMooreK σ.twist,
    ∀ (P : GappedSystem σ) (T : GradedTwistedBundle σ.twist (.trivial _)),
      P.IsBlochTransform T → Φ (mk P) = FreedMooreK.mk T := by
  obtain ⟨Φ, hΦ, -⟩ := PhasesModOdd.existsUnique_addEquiv (σ := σ)
  let F : FreedMoorePhases σ →+ FreedMooreK σ.twist := QuotientAddGroup.lift (oddSystemPhases σ)
    (((FreedMooreK.ofModuleClasses _).comp Φ.toAddMonoidHom).comp
      (QuotientAddGroup.mk' (involutionPhases σ))) <| (AddSubgroup.closure_le _).2 <| by
        rintro a ⟨P, T, h, h', rfl⟩
        exact (congrArg _ (hΦ P T h)).trans ((FreedMooreK.ofModuleClasses_mk T).trans
          (FreedMooreK.mk_of_hasOddLinearAutomorphism h'))
  have hF : ∀ P T, P.IsBlochTransform T → F (mk P) = FreedMooreK.mk T := fun P T h =>
    (congrArg (FreedMooreK.ofModuleClasses _) (hΦ P T h)).trans (FreedMooreK.ofModuleClasses_mk T)
  have hs : ∀ (P : GappedSystem σ) T, P.bandGraded.Iso T → Φ.symm (.mk T) = .mk P :=
    fun P T h => Φ.symm_apply_eq.2
      ((hΦ P _ P.isBlochTransform_bandGraded).trans (ModuleClasses.mk_iso h)).symm
  let K : FreedMooreK σ.twist →+ FreedMoorePhases σ :=
    FreedMooreK.liftHom (fun T => ofPhasesModOdd σ (Φ.symm (.mk T)))
      (fun P Q R h => by rw [ModuleClasses.mk_of_isDirectSum h, map_add, map_add]) fun T h => by
        obtain ⟨P, hP⟩ := GappedSystem.exists_bandGraded_iso T
        rw [hs P T hP]
        exact mk_of_hasOddLinearAutomorphism P.isBlochTransform_bandGraded
          (hP.symm.hasOddLinearAutomorphism h)
  have hK : ∀ (P : GappedSystem σ) T, P.bandGraded.Iso T → K (.mk T) = mk P := fun P T h =>
    (FreedMooreK.liftHom_mk _ _ _ T).trans (congrArg (ofPhasesModOdd σ) (hs P T h))
  refine ⟨F.toAddEquiv K (hom_ext fun P => ?_) (FreedMooreK.hom_ext fun T => ?_), hF,
    fun Ψ hΨ => AddEquiv.toAddMonoidHom_injective (hom_ext fun P =>
      (hΨ P _ P.isBlochTransform_bandGraded).trans (hF P _ P.isBlochTransform_bandGraded).symm)⟩
  · exact (congrArg K (hF P _ P.isBlochTransform_bandGraded)).trans
      (hK P _ ⟨_, TwistedBundle.IsIsoMap.refl _, fun _ _ => rfl⟩)
  · obtain ⟨P, hP⟩ := GappedSystem.exists_bandGraded_iso T
    exact (congrArg F (hK P T hP)).trans
      ((hF P _ P.isBlochTransform_bandGraded).trans (FreedMooreK.mk_iso hP))

end FreedMoorePhases

end AltlandZirnbauer

end
