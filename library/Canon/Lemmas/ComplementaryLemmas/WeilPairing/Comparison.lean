import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Functoriality

/-!
# Transposes exist

A homomorphism `f : A → A'` of abelian varieties has a transpose `g : B' → B` between their duals,
and it is a homomorphism. For `f = 1` this compares two duals of an abelian variety.

## Main results

* `ComplementaryLemmas.WeilPairing.exists_transpose`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  AlgebraicGeometry.Scheme

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {K : Type u} [Field K] {A A' B B' : Over (Spec (CommRingCat.of K))} [GrpObj A]
  [GrpObj A'] [GrpObj B] [GrpObj B'] {P : RigidifiedLineBundle η[A] B}
  {P' : RigidifiedLineBundle η[A'] B'}

/-- A line bundle in `Pic⁰` has its inverse images under homomorphisms in `Pic⁰`. -/
theorem isPicZero_whiskerRight {f : A ⟶ A'} [IsMonHom f] {T : Over (Spec (CommRingCat.of K))}
    {L : (A' ⊗ T).left.Modules} (h : IsPicZero A' L) :
    IsPicZero A ((Scheme.Modules.pullback (f ▷ T).left).obj L) := by
  let c := LineClass.mk L h.1
  have h' : LineClass.along (μ[A'] ▷ T) c =
      LineClass.along (fst A' A' ▷ T) c * LineClass.along (snd A' A' ▷ T) c :=
    LineClass.mk_eq_mk_iff.2 h.2
  have e : LineClass.along (μ[A] ▷ T) (LineClass.along (f ▷ T) c) =
      LineClass.along (fst A A ▷ T) (LineClass.along (f ▷ T) c) *
        LineClass.along (snd A A ▷ T) (LineClass.along (f ▷ T) c) := by
    have key := congrArg (LineClass.along ((f ⊗ₘ f) ▷ T)) h'
    rw [LineClass.along_mul, LineClass.along_along, LineClass.along_along, LineClass.along_along,
      ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, ← IsMonHom.mul_hom,
      tensorHom_fst, tensorHom_snd] at key
    rw [LineClass.along_along, LineClass.along_along, LineClass.along_along,
      ← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight, key]
  exact ⟨h.1.pullback _, LineClass.mk_eq_mk_iff.1 e⟩

/-- A family of line bundles in `Pic⁰` has its inverse images under homomorphisms in `Pic⁰`. -/
theorem hasPicZeroFibres_whiskerRight {f : A ⟶ A'} [IsMonHom f]
    {S : Over (Spec (CommRingCat.of K))} {L : (A' ⊗ S).left.Modules} (h : HasPicZeroFibres L) :
    HasPicZeroFibres ((Scheme.Modules.pullback (f ▷ S).left).obj L) := fun k _ b s => by
  have e : (A ◁ s).left ≫ (f ▷ S).left = (f ▷ Over.mk b).left ≫ (A' ◁ s).left := by
    rw [← Over.comp_left, ← Over.comp_left, whisker_exchange]
  exact (isPicZero_whiskerRight (f := f) (h k b s)).of_iso
    ((Scheme.Modules.pullbackComp _ _).app L ≪≫ (Scheme.Modules.pullbackCongr e).symm.app L ≪≫
      ((Scheme.Modules.pullbackComp _ _).app L).symm)

/-- **Transposes exist**: a homomorphism of abelian varieties has a transpose between their duals,
and it is a homomorphism. -/
theorem exists_transpose [IsAbelianVariety A] [IsAbelianVariety A']
    (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw) (hP' : IsDualAbelianVariety A' B' P')
    (hT' : P'.IsTensorLaw) (f : A ⟶ A') [IsMonHom f] : ∃ g : B' ⟶ B, IsMonHom g ∧
    Nonempty ((Scheme.Modules.pullback (A ◁ g).left).obj P.bundle.1 ≅
      (Scheme.Modules.pullback (f ▷ B').left).obj P'.bundle.1) := by
  have h : LineClass.along (sectionAlong η[A] B')
      (LineClass.along (f ▷ B') (LineClass.mk _ P'.bundle.2)) = 1 := by
    have h' : LineClass.along (sectionAlong η[A'] B') (LineClass.mk _ P'.bundle.2) = 1 :=
      LineClass.mk_eq_one_iff.2 ⟨P'.rigidification⟩
    rw [LineClass.along_along, ← h']
    congr 1
    ext1 <;> simp [sectionAlong]
  obtain ⟨r⟩ := LineClass.mk_eq_one_iff.1 h
  obtain ⟨g, ⟨e, -⟩, -⟩ := hP.universal B' ⟨⟨_, P'.bundle.2.pullback (f ▷ B').left⟩, r⟩
    (hasPicZeroFibres_whiskerRight hP'.hasPicZeroFibres)
  have hg : Nonempty ((Scheme.Modules.pullback (A ◁ g).left).obj P.bundle.1 ≅
      (Scheme.Modules.pullback (f ▷ B').left).obj P'.bundle.1) := ⟨e⟩
  have hmul {S : Over (Spec (CommRingCat.of K))} (b b' : S ⟶ B') :
      (b * b') ≫ g = (b ≫ g) * (b' ≫ g) := hP.eq_of_classAt_eq hT (by
    change pointClass P _ = pointClass P _
    rw [pointClass_mul hT, pointClass_transpose hg, pointClass_transpose hg,
      pointClass_transpose hg, pointClass_mul hT', LineClass.along_mul])
  refine ⟨g, ⟨?_, ?_⟩, hg⟩
  · have h₁ := hmul (1 : 𝟙_ _ ⟶ B') 1
    rw [_root_.one_mul, left_eq_mul, Hom.one_def, Hom.one_def] at h₁
    simpa using h₁
  · rw [mul_eq_mul, hmul, mul_eq_mul, comp_mul, tensorHom_fst, tensorHom_snd]

end ComplementaryLemmas.WeilPairing
