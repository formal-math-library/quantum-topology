import Canon.Lemmas.BandInsulator.SymmorphicBundles
import Canon.Lemmas.KTheory.GradedStable

/-!
# Freed and Moore's K-group of a symmorphic symmetry, and without odd elements

Restriction along the section of a symmorphic group, and its inverse, carry isomorphisms to
isomorphisms, so that they carry bundles with an odd automorphism to such bundles.  If no element of
the group is odd, a bundle with an odd automorphism has isomorphic even and odd parts.

## Main results

* `AltlandZirnbauer.LatticeSymmetry.Symmorphic.existsUnique_freedMooreK_addEquiv`: Freed and Moore's
  K-group of the torus for a symmorphic group is that for its point group.
* `KTheory.FreedMooreK.existsUnique_karoubiK_addEquiv`: without odd elements it is Karoubi's group.
-/

noncomputable section

open AltlandZirnbauer

namespace KTheory

variable {τ : EquivariantTwist}

open GradedTwistedBundle Supplements in
/-- If no element is odd, a graded bundle with an odd automorphism of any square has class zero also
in the group where only those of square one are zero: the automorphism exchanges its even and its
odd part. -/
theorem ModuleClasses.mk_of_hasOddLinearAutomorphism (hc : τ.paritySign = 1) [CompactSpace τ.space]
    [T2Space τ.space] [Fintype (τ.sym ⧸ τ.kernel)] {P : GradedTwistedBundle τ (.trivial τ)}
    (h : P.HasOddLinearAutomorphism) : mk P = 0 := by
  obtain ⟨Q, R, hs⟩ := exists_even_odd hc P
  have h' : (opposite P).IsDirectSum (odd hc Q) (even hc R) := by
    obtain ⟨s, hs, hsg, -⟩ := hs
    refine isDirectSum_iff.2 ⟨s, hs, fun x v => ?_⟩
    simp only [TwistedBundle.Gradation.neg_toFun, map_neg, hsg]
    simp [TwistedBundle.constGradation]
  have hR := mk_neg (even hc R)
  rw [neg_constGradation] at hR
  have e := (hasOddLinearAutomorphism_iff_iso.1 h).evenClass_eq hc
  rw [evenClass_of_even_odd hc hs, h'.evenClass_eq hc, evenClass_odd, evenClass_even,
    zero_add] at e
  rw [mk_of_isDirectSum hs, hR, e, add_neg_cancel]

/-- **Without odd elements Freed and Moore's K-group is Karoubi's**: there is one and only one
isomorphism that sends a graded bundle to its class, over a compact Hausdorff space on which a group
acts through a finite quotient. -/
theorem FreedMooreK.existsUnique_karoubiK_addEquiv (hc : τ.paritySign = 1) [CompactSpace τ.space]
    [T2Space τ.space] [Fintype (τ.sym ⧸ τ.kernel)] :
    ∃! κ : FreedMooreK τ ≃+ KaroubiK τ, ∀ T, κ (.mk T) = .ofGraded T := by
  obtain ⟨e, he⟩ := GradedTwistedBundle.exists_addEquiv_karoubiK (τ := τ) hc
  let F : FreedMooreK τ →+ ModuleClasses τ := liftHom ModuleClasses.mk
    (fun _ _ _ h => ModuleClasses.mk_of_isDirectSum h)
    fun _ h => ModuleClasses.mk_of_hasOddLinearAutomorphism hc h
  have hF : ∀ P, F (.mk P) = .mk P := liftHom_mk _ _ _
  refine ⟨(F.toAddEquiv (ofModuleClasses τ) (hom_ext fun P => ?_)
    (ModuleClasses.hom_ext fun P => ?_)).trans e, fun P => (congrArg e (hF P)).trans (he P),
    fun κ hκ => AddEquiv.toAddMonoidHom_injective (hom_ext fun P =>
      (hκ P).trans ((congrArg e (hF P)).trans (he P)).symm)⟩
  · rw [AddMonoidHom.comp_apply, hF, ofModuleClasses_mk, AddMonoidHom.id_apply]
  · rw [AddMonoidHom.comp_apply, ofModuleClasses_mk, hF, AddMonoidHom.id_apply]

/-- An isomorphism of twisted bundles is homogeneous. -/
lemma TwistedBundle.iso_map_smul {P Q : TwistedBundle τ} {y : τ.space}
    (f : P.bundle.E y ≃ₗ[ℂ] Q.bundle.E y) (c : ℂ) (w : P.bundle.E y) : f (c • w) = c • f w :=
  map_smul f c w

end KTheory

namespace AltlandZirnbauer.LatticeSymmetry.Symmorphic

open KTheory Supplements

variable {d : ℕ} {σ : LatticeSymmetry d} (s : σ.Symmorphic)

/-- Isomorphisms are kept. -/
lemma iso_toPoint {P Q : GradedTwistedBundle σ.twist (.trivial _)} (h : P.Iso Q) :
    (s.toPoint P).Iso (s.toPoint Q) :=
  let ⟨f, hf, hg⟩ := h
  ⟨f, ⟨hf.continuous, hf.continuous_symm, fun _ _ _ _ v => hf.map_op _ _ v⟩, hg⟩

/-- Isomorphisms are kept. -/
lemma iso_ofPoint [CompactSpace s.twist.space] [T2Space s.twist.space]
    {P Q : GradedTwistedBundle s.twist (.trivial _)} (h : P.Iso Q) :
    (s.ofPoint P).Iso (s.ofPoint Q) :=
  let ⟨f, hf, hg⟩ := h
  ⟨f, ⟨hf.continuous, hf.continuous_symm, fun e _ y _ v =>
    (TwistedBundle.iso_map_smul (τ := s.twist) (f y) _ _).trans
      (congrArg _ (hf.map_op (s.map e) _ v))⟩, hg⟩

/-- **A symmorphic group has the K-group of its point group**: there is one and only one isomorphism
of Freed and Moore's K-groups of the torus that sends a graded bundle to its restriction along the
section. -/
theorem existsUnique_freedMooreK_addEquiv [CompactSpace σ.Torus] [T2Space σ.Torus] :
    ∃! ρ : FreedMooreK σ.twist ≃+ FreedMooreK s.twist,
      ∀ (T : GradedTwistedBundle σ.twist (.trivial _))
        (T' : GradedTwistedBundle s.twist (.trivial _)),
        s.IsRestriction T T' → ρ (FreedMooreK.mk T) = FreedMooreK.mk T' := by
  have : CompactSpace s.twist.space := ‹CompactSpace σ.Torus›
  have : T2Space s.twist.space := ‹T2Space σ.Torus›
  let F : FreedMooreK σ.twist →+ FreedMooreK s.twist :=
    FreedMooreK.liftHom (fun T => FreedMooreK.mk (s.toPoint T))
      (fun P Q R h => by
        obtain ⟨f, hf, hg⟩ := isDirectSum_iff.1 h
        exact FreedMooreK.mk_of_isDirectSum
          (isDirectSum_iff.2 ⟨f, s.toPointBundle_isSumMap hf, hg⟩))
      fun P h => FreedMooreK.mk_of_hasOddLinearAutomorphism
        (hasOddLinearAutomorphism_iff_iso.2 (s.iso_toPoint (hasOddLinearAutomorphism_iff_iso.1 h)))
  let G : FreedMooreK s.twist →+ FreedMooreK σ.twist :=
    FreedMooreK.liftHom (fun T => FreedMooreK.mk (s.ofPoint T))
      (fun P Q R h => by
        obtain ⟨f, hf, hg⟩ := isDirectSum_iff.1 h
        exact FreedMooreK.mk_of_isDirectSum
          (isDirectSum_iff.2 ⟨f, s.ofPointBundle_isSumMap hf, hg⟩))
      fun P h => FreedMooreK.mk_of_hasOddLinearAutomorphism
        (hasOddLinearAutomorphism_iff_iso.2 (s.iso_ofPoint (hasOddLinearAutomorphism_iff_iso.1 h)))
  have hF : ∀ T, F (.mk T) = .mk (s.toPoint T) := FreedMooreK.liftHom_mk _ _ _
  have hG : ∀ T, G (.mk T) = .mk (s.ofPoint T) := FreedMooreK.liftHom_mk _ _ _
  refine ⟨F.toAddEquiv G (FreedMooreK.hom_ext fun T => ?_) (FreedMooreK.hom_ext fun T => ?_),
    fun T T' h => (hF T).trans (FreedMooreK.mk_iso (s.iso_toPoint_of_isRestriction h)).symm,
    fun ρ hρ => AddEquiv.toAddMonoidHom_injective (FreedMooreK.hom_ext fun T =>
      (hρ T _ (s.isRestriction_toPoint T)).trans (hF T).symm)⟩
  · rw [AddMonoidHom.comp_apply, hF, hG]
    exact FreedMooreK.mk_iso ⟨_, s.isIsoMap_ofPoint_toPoint _, fun _ _ => rfl⟩
  · rw [AddMonoidHom.comp_apply, hG, hF]
    exact FreedMooreK.mk_iso ⟨_, s.isIsoMap_toPoint_ofPoint _, fun _ _ => rfl⟩

end AltlandZirnbauer.LatticeSymmetry.Symmorphic

end
