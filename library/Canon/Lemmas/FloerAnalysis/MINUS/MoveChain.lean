/-
Chains of moves between doubly pointed diagrams give equivalent minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Assembly
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.FloerAnalysis.MoveSequence

/-!
# The minus complex along chains of moves

A move of doubly pointed diagrams takes a diagram with one basepoint and one further point to
another one.  So a relation between paths of structures on doubly pointed diagrams that every
move gives, and that is transitive through a diagram with a good path, holds along every chain of
moves.  The relation in question is: the minus complexes are equivalent for all their gradings,
and gradings exist on both sides or on neither.

## Main definitions

* `FloerAnalysis.DoublyPointed`: a diagram with one basepoint and one further point.
* `FloerAnalysis.DoublyPointed.AreEquivalent`: equivalence of the minus complexes of two paths.
* `FloerAnalysis.DoublyPointed.AreCorresponding`: with gradings existing on both sides or none.

## Main results

* `FloerAnalysis.DoublyPointed.areCorresponding_of_joined`: the composite of a chain.
* `FloerAnalysis.DoublyPointed.areMinusEquivalent_of_areEquivalent`: back to diagrams with
  analytic data.
-/

open Set
open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- A pointed diagram with one basepoint and one further point. -/
structure DoublyPointed where
  /-- The diagram. -/
  D : PointedDiagram
  /-- The index of its basepoint. -/
  m : Fin D.k
  /-- It has one basepoint only. -/
  k_eq_one : D.k = 1
  /-- The further point. -/
  z : D.Surface

namespace DoublyPointed

/-- The paths of endomorphism fields on the symmetric product of a doubly pointed diagram. -/
abbrev Path (P : DoublyPointed) : Type :=
  ℝ → ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
    TangentSpace 𝓘(ℝ, Fin P.D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin P.D.d → ℂ) x

/-- The gradings of the minus complex of a doubly pointed diagram. -/
abbrev IsKnotGrading (P : DoublyPointed) (J : P.Path) (M : P.D.Generator → ℤ)
    (A : P.D.Generator → Fin 1 → ℚ) : Prop :=
  IsGrading (range ∘ P.D.lower) (range ∘ P.D.upper) (fun _ : Fin 1 => P.D.w P.m)
    (fun _ : Fin 1 => P.z) J (id : Fin 1 → Fin 1) M A

/-- The minus differential of a doubly pointed diagram. -/
abbrev differential (P : DoublyPointed) (J : P.Path) :=
  minusDifferential (range ∘ P.D.lower) (range ∘ P.D.upper) (fun _ : Fin 1 => P.D.w P.m) J

/-- The minus complexes of two doubly pointed diagrams with paths are equivalent for all their
gradings. -/
def AreEquivalent (P : DoublyPointed) (J : P.Path) (Q : DoublyPointed) (J' : Q.Path) : Prop :=
  ∀ M A M' A', P.IsKnotGrading J M A → Q.IsKnotGrading J' M' A' →
    FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
      (maslovPiece M) (alexanderLevel id A) (P.differential J)
      (maslovPiece M') (alexanderLevel id A') (Q.differential J')

variable {P Q R : DoublyPointed} {J : P.Path} {J' : Q.Path} {J'' : R.Path}

/-- The equivalence is symmetric. -/
theorem AreEquivalent.symm (h : P.AreEquivalent J Q J') : Q.AreEquivalent J' P J :=
  fun M A M' A' hP hQ => (h M' A' M A hQ hP).symm

/-- The equivalence is transitive through a complex with a grading. -/
theorem AreEquivalent.trans (h : P.AreEquivalent J Q J') (h' : Q.AreEquivalent J' R J'')
    (hQ : ∃ M A, Q.IsKnotGrading J' M A) : P.AreEquivalent J R J'' := fun M A M'' A'' hP hR => by
  obtain ⟨M', A', hQ⟩ := hQ
  exact (h M A M' A' hP hQ).trans (h' M' A' M'' A'' hQ hR)

/-- One move. -/
def IsMove (P Q : DoublyPointed) : Prop :=
  PointedDiagram.IsMove P.D {P.z} Q.D {Q.z}

/-- A move of pointed diagrams from a doubly pointed diagram leads to a doubly pointed one. -/
theorem exists_of_isMove (P : DoublyPointed) {E : PointedDiagram} {s : Set E.Surface}
    (h : PointedDiagram.IsMove P.D {P.z} E s) :
    ∃ Q : DoublyPointed, (⟨Q.D, {Q.z}⟩ : Σ E : PointedDiagram, Set E.Surface) = ⟨E, s⟩ := by
  suffices hks : E.k = 1 ∧ ∃ q, s = {q} by
    obtain ⟨hk, q, rfl⟩ := hks
    exact ⟨⟨E, ⟨0, by omega⟩, hk, q⟩, rfl⟩
  have hcard : ∀ {D D' : PointedDiagram} {f : D.Surface → D'.Surface},
      InjOn f (range D.w) → f '' range D.w = range D'.w → D'.k = D.k := fun {D D' f} hf he => by
    have h1 : (f '' range D.w).ncard = (range D.w).ncard := hf.ncard_image
    rw [he, ncard_range_of_injective D.w_injective, ncard_range_of_injective D'.w_injective,
      Nat.card_fin, Nat.card_fin] at h1
    exact h1
  rcases h with ⟨e, he, hz⟩ | ⟨e, hw, hz, -⟩ | ⟨e, hw, hz, -⟩ |
    ⟨p, a, b, c, f, hp, -, hs, -, -, -, -, -, -, hw, hz⟩ |
    ⟨p, a, b, c, f, hp, -, hs, -, -, -, -, -, -, hw, hz⟩
  · exact ⟨(hcard e.injective.injOn he.2.2.2).trans P.k_eq_one, e P.z,
      by rw [← hz, image_singleton]⟩
  · exact ⟨(hcard e.injective.injOn hw).trans P.k_eq_one, e P.z, by rw [← hz, image_singleton]⟩
  · exact ⟨(hcard e.injective.injOn hw).trans P.k_eq_one, e P.z, by rw [← hz, image_singleton]⟩
  · have hsub : range P.D.w ⊆ f.source := by
      rw [hs]
      rintro x hx (rfl : x = p)
      exact hp (Or.inl (Or.inr hx))
    exact ⟨(hcard (f.injOn.mono hsub) hw).trans P.k_eq_one, f P.z,
      by rw [← hz, image_singleton]⟩
  · have hsub : range E.w ∪ s ⊆ f.source := by
      rw [hs]
      rintro x hx (rfl : x = p)
      rcases hx with hx | hx
      exacts [hp (Or.inl (Or.inr hx)), hp (Or.inr hx)]
    refine ⟨?_, ?_⟩
    · have := hcard (f.injOn.mono (subset_union_left.trans hsub)) hw
      rw [P.k_eq_one] at this
      exact this.symm
    · obtain ⟨q, hq⟩ : s.Nonempty := by
        rw [← image_nonempty (f := f), hz]
        exact singleton_nonempty _
      refine ⟨q, eq_singleton_iff_unique_mem.2 ⟨hq, fun x hx => ?_⟩⟩
      have h1 : f x = P.z := by simpa [hz] using mem_image_of_mem f hx
      have h2 : f q = P.z := by simpa [hz] using mem_image_of_mem f hq
      exact f.injOn (hsub (Or.inr hx)) (hsub (Or.inr hq)) (h1.trans h2.symm)

/-- The minus complexes of two paths are equivalent and the one has gradings exactly when the
other has. -/
structure AreCorresponding (P : DoublyPointed) (J : P.Path) (Q : DoublyPointed) (J' : Q.Path) :
    Prop where
  /-- Gradings exist on both sides or on neither. -/
  gradings : (∃ M A, P.IsKnotGrading J M A) ↔ ∃ M A, Q.IsKnotGrading J' M A
  /-- The complexes are equivalent. -/
  equivalent : P.AreEquivalent J Q J'

/-- The correspondence is symmetric. -/
theorem AreCorresponding.symm (h : P.AreCorresponding J Q J') : Q.AreCorresponding J' P J :=
  ⟨h.gradings.symm, h.equivalent.symm⟩

/-- The correspondence is transitive. -/
theorem AreCorresponding.trans (h : P.AreCorresponding J Q J')
    (h' : Q.AreCorresponding J' R J'') : P.AreCorresponding J R J'' :=
  ⟨h.gradings.trans h'.gradings, fun M A M'' A'' hP hR =>
    h.equivalent.trans h'.equivalent (h.gradings.1 ⟨M, A, hP⟩) M A M'' A'' hP hR⟩

/-- **The composite of a chain of moves.**  Let a property `Valid` of doubly pointed diagrams be
kept by moves, let the valid ones have data and a good path for all data, and let a move between
valid diagrams, or none, give corresponding complexes for good paths.  Then the complexes at the
ends of a chain of moves correspond. -/
theorem areCorresponding_of_joined (Valid : DoublyPointed → Prop)
    (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop)
    (keep : ∀ P Q, Valid P → IsMove P Q → Valid Q)
    (data : ∀ P, Valid P → Nonempty (AnalyticData P.D))
    (good : ∀ P, Valid P → ∀ A, ∃ J, Good P A J)
    (refl : ∀ P, Valid P → ∀ A A' J J', Good P A J → Good P A' J' → P.AreCorresponding J P J')
    (move : ∀ P Q, Valid P → Valid Q → IsMove P Q → ∀ A A' J J', Good P A J → Good Q A' J' →
      P.AreCorresponding J Q J')
    {P Q : DoublyPointed} (hP : Valid P)
    (h : Relation.ReflTransGen
      (fun R S : Σ E : PointedDiagram, Set E.Surface => PointedDiagram.IsMove R.1 R.2 S.1 S.2)
      ⟨P.D, {P.z}⟩ ⟨Q.D, {Q.z}⟩) :
    Valid Q ∧ ∀ A A' J J', Good P A J → Good Q A' J' → P.AreCorresponding J Q J' := by
  suffices hall : ∀ T : Σ E : PointedDiagram, Set E.Surface,
      Relation.ReflTransGen
        (fun R S : Σ E : PointedDiagram, Set E.Surface => PointedDiagram.IsMove R.1 R.2 S.1 S.2)
        ⟨P.D, {P.z}⟩ T →
      (∃ S : DoublyPointed, (⟨S.D, {S.z}⟩ : Σ E : PointedDiagram, Set E.Surface) = T) ∧
      ∀ S : DoublyPointed, (⟨S.D, {S.z}⟩ : Σ E : PointedDiagram, Set E.Surface) = T →
        Valid S ∧ ∀ A A' J J', Good P A J → Good S A' J' → P.AreCorresponding J S J' from
    (hall _ h).2 Q rfl
  intro T hT
  induction hT with
  | refl =>
    refine ⟨⟨P, rfl⟩, fun S hS => ?_⟩
    obtain ⟨D, m, hk, z⟩ := S
    obtain ⟨D₀, m₀, hk₀, z₀⟩ := P
    simp only [Sigma.mk.inj_iff] at hS
    obtain ⟨rfl, hz⟩ := hS
    obtain rfl : z = z₀ := singleton_eq_singleton_iff.1 (eq_of_heq hz)
    obtain rfl : m = m₀ := Fin.ext (by omega)
    exact ⟨hP, fun A A' J J' => refl _ hP A A' J J'⟩
  | @tail T U _ hstep ih =>
    obtain ⟨⟨S, rfl⟩, ihS⟩ := ih
    obtain ⟨hvS, heS⟩ := ihS S rfl
    refine ⟨exists_of_isMove S hstep, fun R hR => ?_⟩
    subst hR
    have hvR := keep S R hvS hstep
    refine ⟨hvR, fun A A' J J' hJ hJ' => ?_⟩
    obtain ⟨AS⟩ := data S hvS
    obtain ⟨JS, hJS⟩ := good S hvS AS
    exact (heS A AS J JS hJ hJS).trans (move S R hvS hvR hstep AS A' JS J' hJS hJ')

/-- A diagram of the three-sphere with analytic data, at least one circle of each kind and a
second basepoint, as a doubly pointed diagram. -/
abbrev ofAnalytic (D : MinusLaws.SphereDiagram) (hd : 0 < D.genus + 1 - 1) (z : D.Surface) :
    DoublyPointed :=
  ⟨AnalyticBridge.pointed D hd, (0 : Fin 1), rfl, z⟩

/-- Equivalence on the doubly pointed diagrams is equivalence of the diagrams with analytic
data. -/
theorem areMinusEquivalent_of_areEquivalent {D D' : MinusLaws.SphereDiagram}
    {hd : 0 < D.genus + 1 - 1} {hd' : 0 < D'.genus + 1 - 1} {z : D.Surface} {z' : D'.Surface}
    {J : D.StructurePath} {J' : D'.StructurePath}
    (h : (ofAnalytic D hd z).AreEquivalent J (ofAnalytic D' hd' z') J') :
    MinusLaws.AreMinusEquivalent D z J D' z' J' :=
  fun M A M' A' hM hM' => h M A M' A' hM hM'

end DoublyPointed

end FloerAnalysis
