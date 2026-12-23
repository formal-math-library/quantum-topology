import Canon.Lemmas.ClassicalLanglands.Curve.Square.Integral
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Generation
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.GroupClasses
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.PointMap
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Translation
import Canon.Lemmas.ComplementaryLemmas.Picard.Members

/-!
# A connected family of all line bundles of one degree

The line bundles of degree `d` on a smooth projective curve are the members of one family over a
connected proper scheme, the Picard scheme of degree `d`. Over its powers there are families of
all tuples of such line bundles.

## Main results

* `ComplementaryLemmas.Picard.exists_universalBundle`, `ComplementaryLemmas.Picard.exists_universalBundles`
* `ComplementaryLemmas.Picard.exists_family`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands.Picard

noncomputable section

namespace ComplementaryLemmas.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- **All line bundles of degree `d`** are members of one family over a connected scheme that is
smooth and proper. -/
theorem exists_universalBundle (d : ℤ) : ∃ (P : Over (Spec (CommRingCat.of k)))
    (N : (X ⊗ P).left.Modules), (IsProper P.hom ∧ Smooth P.hom ∧ ConnectedSpace P.left) ∧
      (N.IsInvertible ∧ HasFibreDegree N d) ∧
      ∀ (S : Over (Spec (CommRingCat.of k))) (M : (X ⊗ S).left.Modules), Subsingleton S.left →
        M.IsInvertible ∧ HasFibreDegree M d →
          ∃ b : S ⟶ P, Nonempty ((Scheme.Modules.pullback (X ◁ b).left).obj N ≅ M) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨x⟩ := nonempty_unit_hom (X := X)
  obtain ⟨J, r, -, -, -, -, hJ⟩ := C.exists_picardScheme x (d := 0)
  have : Smooth J.hom := SmoothOfRelativeDimension.smooth
    (n := (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) _
  let := jacobianGrpObj C x r
  obtain ⟨f, hf⟩ := C.exists_pointMap x r
  obtain ⟨_, _⟩ := C.isProper_and_connectedSpace x f r
    (fun a b c c' hc hc' => C.classAt_mul_eq_homEquiv x r a b c c' hc hc') hf
  obtain ⟨i⟩ := C.nonempty_picardDegreeFunctor_iso x 0 d
  let r' := r.ofIso i
  obtain ⟨⟨U, hU⟩, hUd, hd⟩ := (r'.homEquiv (𝟙 J)).2
  refine ⟨J, U.1, ⟨‹_›, ‹_›, ‹_›⟩, ⟨U.2, hd⟩, fun S M _ ⟨hM, hd⟩ => ?_⟩
  obtain ⟨τ⟩ := Scheme.LineClass.mk_eq_one_iff.1 (Scheme.LineClass.eq_one_of_subsingleton
    (Scheme.LineClass.mk _ (hM.pullback (sectionAlong x S).left)))
  let R : RigidifiedLineBundle x S := ⟨⟨M, hM⟩, τ⟩
  let e : (picardDegreeFunctor x d).obj (op S) := ⟨Quotient.mk'' R, R, rfl, hd⟩
  have h : (r'.homEquiv (r'.homEquiv.symm e)).1 = (Quotient.mk'' R : Quotient _) :=
    congrArg Subtype.val (r'.homEquiv.apply_symm_apply e)
  have h' : (rigidifiedPicard x).map (r'.homEquiv.symm e).op (r'.homEquiv (𝟙 J)).1 =
      (Quotient.mk'' R : Quotient _) := by
    rw [← h]
    conv_rhs => rw [r'.homEquiv_eq]
    rfl
  rw [hUd] at h'
  obtain ⟨θ, -⟩ := Quotient.exact' h'
  exact ⟨r'.homEquiv.symm e, ⟨θ⟩⟩

/-- **All tuples of line bundles of degree `d`** are members of one family over a connected scheme
that is smooth and proper. -/
theorem exists_universalBundles (d : ℤ) : ∀ n : ℕ, ∃ (S : Over (Spec (CommRingCat.of k)))
    (N : Fin n → (X ⊗ S).left.Modules), (IsProper S.hom ∧ Smooth S.hom ∧ ConnectedSpace S.left) ∧
      (∀ i, (N i).IsInvertible ∧ HasFibreDegree (N i) d) ∧
      ∀ (Z : Over (Spec (CommRingCat.of k))) (M : Fin n → (X ⊗ Z).left.Modules),
        Subsingleton Z.left → (∀ i, (M i).IsInvertible ∧ HasFibreDegree (M i) d) →
          ∃ b : Z ⟶ S, ∀ i, Nonempty ((Scheme.Modules.pullback (X ◁ b).left).obj (N i) ≅ M i)
  | 0 => ⟨𝟙_ _, Fin.elim0, ⟨inferInstanceAs (IsProper (𝟙 _)), inferInstanceAs (Smooth (𝟙 _)),
      inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of k)))⟩, fun i ↦ i.elim0,
      fun Z _ _ _ ↦ ⟨toUnit Z, fun i ↦ i.elim0⟩⟩
  | n + 1 => by
    obtain ⟨P, U, ⟨_, _, _⟩, hU, hP⟩ := exists_universalBundle X d
    obtain ⟨S, N, ⟨_, _, _⟩, hN, hS⟩ := exists_universalBundles d n
    refine ⟨P ⊗ S, Fin.cons ((Scheme.Modules.pullback (X ◁ fst P S).left).obj U)
      fun i ↦ (Scheme.Modules.pullback (X ◁ snd P S).left).obj (N i), ⟨?_, ?_, ?_⟩,
      Fin.cases ⟨hU.1.pullback _, hU.2.pullback _⟩ fun i ↦
        ⟨(hN i).1.pullback _, (hN i).2.pullback _⟩, fun Z M _ hM ↦ ?_⟩
    · exact inferInstanceAs (IsProper (Limits.pullback.fst P.hom S.hom ≫ P.hom))
    · exact inferInstanceAs (Smooth (Limits.pullback.fst P.hom S.hom ≫ P.hom))
    · exact connectedSpace_pullback_of_isAlgClosed P.hom S.hom
    · obtain ⟨b, ⟨e⟩⟩ := hP Z (M 0) ‹_› (hM 0)
      obtain ⟨c, hc⟩ := hS Z (fun i ↦ M i.succ) ‹_› fun i ↦ hM i.succ
      refine ⟨lift b c, Fin.cases ⟨?_⟩ fun i ↦ ?_⟩
      · exact pullbackWhiskerIso _ _ U ≪≫
          (Scheme.Modules.pullbackCongr (by rw [lift_fst])).app U ≪≫ e
      · obtain ⟨e⟩ := hc i
        exact ⟨pullbackWhiskerIso _ _ (N i) ≪≫
          (Scheme.Modules.pullbackCongr (by rw [lift_snd])).app (N i) ≪≫ e⟩

variable {Y : Scheme.{u}} (π : Y ⟶ Spec (CommRingCat.of k))

omit [IsAlgClosed k] in
/-- The exchange of the factors is an isomorphism. -/
theorem exchange_eq (S : Over (Spec (CommRingCat.of k))) :
    exchange π S = (Limits.pullbackSymmetry π S.hom).hom :=
  Limits.pullback.hom_ext
    ((Limits.pullback.lift_fst _ _ _).trans (Limits.pullbackSymmetry_hom_comp_fst _ _).symm)
    ((Limits.pullback.lift_snd _ _ _).trans (Limits.pullbackSymmetry_hom_comp_snd _ _).symm)

/-- The same with the curve as the second factor. -/
theorem exists_family [IsSmoothProjectiveCurve π] (d : ℤ) : ∃ (P : Over (Spec (CommRingCat.of k)))
    (N : (Limits.pullback P.hom π).Modules), IsProper P.hom ∧ ConnectedSpace P.left ∧
      N.IsInvertible ∧ ∀ {Ω : Type u} [Field Ω] (x : Spec (CommRingCat.of Ω) ⟶ _)
        {L : (Limits.pullback x π).Modules}, L.IsInvertible →
          HasFibreDegree (exchanged π (Over.mk x) L) d → ∃ b : Over.mk x ⟶ P,
            Nonempty ((Scheme.Modules.pullback (baseMap π b)).obj N ≅ L) := by
  have : IsSmoothProjectiveCurve (Over.mk π).hom := ‹_›
  obtain ⟨P, N, ⟨hp, -, hc⟩, ⟨hN, -⟩, hP⟩ := exists_universalBundle (Over.mk π) d
  have (S : Over (Spec (CommRingCat.of k))) : IsIso (exchange π S) := by
    rw [exchange_eq]
    infer_instance
  have back {S : Over (Spec (CommRingCat.of k))} (M : (Limits.pullback S.hom π).Modules) :
      (Scheme.Modules.pullback (inv (exchange π S))).obj (exchanged π S M) ≅ M :=
    (Scheme.Modules.pullbackComp _ _).app M ≪≫
      (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id _)).app M ≪≫
        (Scheme.Modules.pullbackId _).app M
  let N' := (Scheme.Modules.pullback (inv (exchange π P))).obj N
  let i : exchanged π P N' ≅ N := (Scheme.Modules.pullbackComp _ _).app N ≪≫
    (Scheme.Modules.pullbackCongr (IsIso.hom_inv_id _)).app N ≪≫ (Scheme.Modules.pullbackId _).app N
  refine ⟨P, N', hp, hc, hN.pullback _, fun {Ω} _ x L hL hd => ?_⟩
  obtain ⟨b, ⟨e⟩⟩ := hP (Over.mk x) _ (inferInstanceAs (Subsingleton (PrimeSpectrum Ω)))
    ⟨hL.pullback _, hd⟩
  exact ⟨b, ⟨(back _).symm ≪≫ (Scheme.Modules.pullback _).mapIso
    ((exchangedBaseChange π b N').symm ≪≫ (Scheme.Modules.pullback _).mapIso i ≪≫ e) ≪≫ back _⟩⟩

end ComplementaryLemmas.Picard

end
