import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.CoherenceAssembly
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.HeartCoherent

/-!
# Pushforward preserves coherence once Čech cohomology is finite

Coherence of pushforwards reduces to sheaves with homology only in degree zero, and for these to
finiteness of the cohomology of Čech complexes over opens of the target (Gaitsgory–Rozenblyum,
*A study in derived algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.forall_mem_coherentObjects_pushforward_of_finite_complex`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- **Pushforward preserves coherence once Čech cohomology is finite.** -/
theorem forall_mem_coherentObjects_pushforward_of_finite_complex (f : X ⟶ Y)
    (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y)
    {hqX : SSet.Quasicategory (QCoh X : SSet.{u + 1})}
    {hqY : SSet.Quasicategory (QCoh Y : SSet.{u + 1})}
    (fqc : (⟨(QCoh X : SSet.{u + 1}), hqX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨(QCoh Y : SSet.{u + 1}), hqY⟩)
    (hadj : Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) fqc))
    (hfin : ∀ F ∈ coherentObjects X, (∀ (c : AffineChart X) (a) (n : ℤ), n ≠ 0 →
        ((valueTuple X F c.1).obj a).toDGModule.HomologyVanishes n) →
      ∀ {m : ℕ} {P : Fin m → Set (X.points _⦋0⦌)},
        (∀ i, IsZariskiOpen (animatedAlgebras.piZero k) X.proj (P i) ∧ IsAffineSubprestack (P i)) →
        (∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ i, x ∈ P i) →
        ∀ (D : CoverPoints f P) {Q : Set (Y.points _⦋0⦌)},
          IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q → D.target = {v | v.1.1 ∈ Q} →
          ∀ (G : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
              ((SSet.truncation 2).obj (QCoh Y : SSet.{u + 1})).HomotopyCategory)
            (ε : G ⋙ mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback f)) ⟶ 𝟭 _)
            {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
            (hR : (dgPoints.algebra Y).app _ D.base.1 = algebraVertex R) (q : ℕ),
            Module.Finite R.1.zeroHomology ((FinsetComplex.complex
              ((D.system G ε hR).obj (HomotopyCategory.mk F))).homology q)) :
    ∀ x ∈ coherentObjects X, fqc.hom.app _ x ∈ coherentObjects Y :=
  forall_mem_coherentObjects_pushforward_of_heart f hX hY fqc hadj fun F hF hheart =>
    mem_coherentObjects_pushforward_of_finite_complex f hX hY
      (hadj.some.homotopyCategoryAdjunction) hheart
      (fun hP hcov D _ hQ hD _ hR q => hfin F hF hheart hP hcov D hQ hD _ _ hR q)
      (F' := fqc.hom.app _ F) (Iso.refl _)

end DerivedGeometry.Prestack

end
