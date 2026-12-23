import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Gluing
import Canon.CobordismProgram.MadsenTillmann.Proofs.SingCover
import Canon.CobordismProgram.SpectrumRealisation

/-!
# Maps out of the parts of the Madsen–Tillmann spectrum glue over open covers

The singular complexes of the parts over two open sets meet in that of the part over their
intersection and make up that of the part over a set they cover, up to weak equivalences at every
level.  So spaces of maps out of these parts into a spectrum with Kan levels glue.

## Main results

* `CobordismProgram.MadsenTillmann.isWeakEquivalence_restriction_parts`
-/

open CategoryTheory Simplicial Opposite Set Limits HigherCat
open CobordismProgram.coherentMapsSpace

noncomputable section

namespace CobordismProgram.MadsenTillmann

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (j : ℕ)

/-- The map of singular complexes of an inclusion of parts. -/
abbrev singPartMono {S S' : Set X} (h : S ⊆ S') :
    singularSpectrum.obj (partSpectrum θ j S) ⟶ singularSpectrum.obj (partSpectrum θ j S') :=
  singularSpectrum.map (partMono θ j h)

/-- The values of a singular simplex of a part. -/
abbrev partValue {S : Set X} {n : ℕ} {L : SimplexCategoryᵒᵖ}
    (x : ((singularSpectrum.obj (partSpectrum θ j S)).X n).obj L) :
    C(_root_.stdSimplex ℝ (Fin (L.unop.len + 1)), part θ S (j + n)) :=
  TopCat.toSSetObjEquiv (partSpace θ S (j + n)) L x

/-- A simplex comes from a smaller part exactly when its values lie there. -/
theorem range_singPartMono {S T : Set X} (h : S ⊆ T) {U : Set X} (hS : S = U ∩ T) (n : ℕ) :
    SSet.Subcomplex.range ((singPartMono θ j h).app n) =
      (Canon.singularIn (partIn θ T U (j + n)) :
        ((singularSpectrum.obj (partSpectrum θ j T)).X n).Subcomplex) := by
  ext L x
  constructor
  · rintro ⟨y, rfl⟩ z
    exact part_mono θ (hS.trans_subset inter_subset_left) (j + n)
      (partValue θ j y z).2
  · intro hx
    have hm : ∀ z, (partValue θ j x z).1 ∈ part θ S (j + n) := fun z => by
      rw [hS, part_inter]
      exact ⟨hx z, (partValue θ j x z).2⟩
    exact ⟨(TopCat.toSSetObjEquiv (partSpace θ _ (j + n)) L).symm
      ⟨fun z => ⟨(partValue θ j x z).1, hm z⟩,
        (continuous_subtype_val.comp (partValue θ j x).continuous).subtype_mk hm⟩,
      (TopCat.toSSetObjEquiv (partSpace θ _ (j + n)) L).injective
        (ContinuousMap.ext fun z => Subtype.ext rfl)⟩

/-- Inclusions of parts are monomorphisms on singular complexes. -/
theorem mono_singPartMono {S T : Set X} (h : S ⊆ T) (n : ℕ) :
    Mono ((singPartMono θ j h).app n) :=
  (NatTrans.mono_iff_mono_app _).2 fun L => (mono_iff_injective _).2 fun _ _ e =>
    (TopCat.toSSetObjEquiv (partSpace θ _ (j + n)) L).injective
      (ContinuousMap.ext fun z => Subtype.ext
      (congrArg (fun a : ((singularSpectrum.obj (partSpectrum θ j T)).X n).obj L =>
        (partValue θ j a z).1) e))

/-- The singular complexes of two parts meet in that of the part over the intersection. -/
theorem isPullback_singPartMono {P A B T : Set X} (hA : P ⊆ A) (hB : P ⊆ B) (hAT : A ⊆ T)
    (hBT : B ⊆ T) (hP : A ∩ B ⊆ P) (n : ℕ) :
    IsPullback ((singPartMono θ j hA).app n) ((singPartMono θ j hB).app n)
      ((singPartMono θ j hAT).app n) ((singPartMono θ j hBT).app n) := by
  refine IsPullback.of_forall_isPullback_app fun L => (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun x y e => ?_, fun a b e => ?_⟩
  · have := mono_singPartMono θ j hA n
    exact (mono_iff_injective (((singPartMono θ j hA).app n).app L)).1 inferInstance e.1
  · have he : ∀ z, (partValue θ j a z).1 = (partValue θ j b z).1 :=
      fun z => congrArg (fun q => (partValue θ j q z).1) e
    have hm : ∀ z, (partValue θ j a z).1 ∈ part θ P (j + n) := fun z =>
      part_mono θ hP (j + n) (by
        rw [part_inter]
        exact ⟨(partValue θ j a z).2,
          (he z).symm ▸ (partValue θ j b z).2⟩)
    exact ⟨(TopCat.toSSetObjEquiv (partSpace θ _ (j + n)) L).symm
        ⟨fun z => ⟨(partValue θ j a z).1, hm z⟩,
          (continuous_subtype_val.comp (partValue θ j a).continuous).subtype_mk hm⟩,
      (TopCat.toSSetObjEquiv (partSpace θ _ (j + n)) L).injective
        (ContinuousMap.ext fun z => Subtype.ext rfl),
      (TopCat.toSSetObjEquiv (partSpace θ _ (j + n)) L).injective
        (ContinuousMap.ext fun z => Subtype.ext (he z))⟩

variable {T U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hT : T ⊆ U ∪ V)
  {F : SSet.Spectrum.{0}} (hF : ∀ n, SSet.KanComplex (F.X n))

include hU hV hT hF in
/-- **Gluing of maps out of the parts.** Into a spectrum with Kan levels, the space of maps out of
the part over a set covered by two open sets is the fibre product of those of the two parts over
that of their intersection, up to weak equivalence. -/
theorem isWeakEquivalence_restriction_parts :
    IsWeakEquivalence (pullback.lift
      (f := restriction (singPartMono θ j (S := (U ∩ V) ∩ T) (S' := U ∩ T)
        (inter_subset_inter_left T inter_subset_left)) F)
      (g := restriction (singPartMono θ j (S := (U ∩ V) ∩ T) (S' := V ∩ T)
        (inter_subset_inter_left T inter_subset_right)) F)
      (restriction (singPartMono θ j (S := U ∩ T) (S' := T) inter_subset_right) F)
      (restriction (singPartMono θ j (S := V ∩ T) (S' := T) inter_subset_right) F)
      (by rw [← restriction_comp, ← restriction_comp]; rfl)) := by
  refine isWeakEquivalence_restriction_pair ?_ (fun n => mono_singPartMono θ j _ n)
    (fun n => mono_singPartMono θ j _ n) hF (fun n => ?_) _
  · intro n
    refine isPullback_singPartMono θ j _ _ _ _ ?_ n
    exact fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
  · rw [range_singPartMono θ j _ rfl n, range_singPartMono θ j _ rfl n]
    refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 ?_
    exact
      (isWeakEquivalence_sup_singularIn_part θ hU hV hT (j + n))

end CobordismProgram.MadsenTillmann
