import Canon.Lemmas.ComplementaryLemmas.CurveExtensions.Classes
import Canon.RepresentationTheory.GeometricLanglands.Laumon.ExtClass

/-!
# The function that assigns to an extension its class

Over an algebraically closed field of characteristic zero the classes of the extensions of `Ω^b` by
`Ω^{b+1}` on a smooth projective curve exist, and an extension splits if and only if its class is
zero.

## Main results

* `ComplementaryLemmas.CurveExtensions.extClass_eq_iff`
* `ComplementaryLemmas.CurveExtensions.hasExtClass_zero_iff`
* `ComplementaryLemmas.CurveExtensions.exists_hasExtClass`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon ClassicalLanglands
open AlgebraicGeometry.Scheme.Modules

namespace ComplementaryLemmas.CurveExtensions

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C T : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- Every function on `T` is the class of an extension of `Ω^b` by `Ω^{b+1}`. -/
theorem exists_hasExtClass (b : ℕ) (r : Γ(T.left, ⊤)) :
    ∃ (E : (family C.hom T).Modules) (ι : family.const C.hom T (canonicalPower C (b + 1)) ⟶ E)
      (π : E ⟶ family.const C.hom T (canonicalPower C b)) (w : ι ≫ π = 0),
      (ShortComplex.mk ι π w).ShortExact ∧ HasExtClass rfl ι π r :=
  exists_extension_of_class b r

/-- **An extension has the class zero if and only if it splits.** -/
theorem hasExtClass_zero_iff {b : ℕ} {E : (family C.hom T).Modules}
    {ι : family.const C.hom T (canonicalPower C (b + 1)) ⟶ E}
    {π : E ⟶ family.const C.hom T (canonicalPower C b)} :
    HasExtClass rfl ι π 0 ↔ ∃ σ : family.const C.hom T (canonicalPower C b) ⟶ E, σ ≫ π = 𝟙 _ := by
  have h0 (W : C.left.Opens) (z : Γ(E, pullback.fst C.hom T.hom ⁻¹ᵁ W)) :
      (pullback.snd C.hom T.hom).appLE ⊤ (pullback.fst C.hom T.hom ⁻¹ᵁ W) le_top 0 • z = 0 :=
    (congrArg (· • z) (map_zero _)).trans (zero_smul _ z)
  constructor
  · rintro ⟨x, U, V, c, s, s', hx, -, hs, hs', h⟩
    refine exists_splitting_of_class_zero (isInvertible_tensorPower C b) hx.sup_eq_top hs hs'
      fun W hU hV m ↦ sub_eq_zero.1 ?_
    have e := (h W hU hV m).trans (h0 W _)
    rwa [CurveBridge.residueDegree_eq_one C.hom ⟨x, hx.isClosed⟩, one_smul] at e
  · rintro ⟨σ, hσ⟩
    obtain ⟨x, U, V, c, -, hx⟩ := LanglandsStatement.exists_isLogDifferential_isAffineOpen C
    have h (W : (family C.hom T).Opens) (m : Γ(family.const C.hom T (canonicalPower C b), W)) :
        π.app W (σ.app W m) = m :=
      congrArg (fun f : family.const C.hom T (canonicalPower C b) ⟶ _ ↦ f.app W m) hσ
    refine ⟨x, U, V, c, restrictMap σ _, restrictMap σ _, hx, ?_, fun W ↦ h W.1, fun W ↦ h W.1,
      fun W hU hV m ↦ ((congrArg _ (sub_self _)).trans (smul_zero _)).trans (h0 W _).symm⟩
    rw [CurveBridge.residueDegree_eq_one C.hom ⟨x, hx.isClosed⟩, Nat.cast_one]
    exact one_ne_zero

variable [IsAffine T.left]

/-- Every extension has exactly one class. -/
theorem existsUnique_hasExtClass {a b : ℕ} (h : a = b + 1) {E : (family C.hom T).Modules}
    {ι : family.const C.hom T (canonicalPower C a) ⟶ E}
    {π : E ⟶ family.const C.hom T (canonicalPower C b)} {w : ι ≫ π = 0}
    (hE : (ShortComplex.mk ι π w).ShortExact) : ∃! r, HasExtClass h ι π r := by
  subst h
  exact existsUnique_class hE

/-- **The class of an extension is the only function on `T` with the property that defines it.** -/
theorem extClass_eq_iff {a b : ℕ} (h : a = b + 1) {E : (family C.hom T).Modules}
    {ι : family.const C.hom T (canonicalPower C a) ⟶ E}
    {π : E ⟶ family.const C.hom T (canonicalPower C b)} {w : ι ≫ π = 0}
    (hE : (ShortComplex.mk ι π w).ShortExact) {r : Γ(T.left, ⊤)} :
    extClass h ι π = r ↔ HasExtClass h ι π r := by
  obtain ⟨r', hr', H⟩ := existsUnique_hasExtClass h hE
  have e : HasExtClass h ι π (extClass h ι π) := by
    rw [extClass, dif_pos ⟨r', hr'⟩]
    exact Exists.choose_spec _
  exact ⟨fun he ↦ he ▸ e, fun hr ↦ (H _ e).trans (H _ hr).symm⟩

end ComplementaryLemmas.CurveExtensions

end
