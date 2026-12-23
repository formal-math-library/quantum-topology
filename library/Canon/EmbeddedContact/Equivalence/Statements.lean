/-
Embedded contact homology, Heegaard Floer homology and monopole Floer homology over the field
with two elements: statements.
-/
import Canon.EmbeddedContact.Homology
import Canon.EulerStructure.Opposite
import Canon.EulerStructure.Translate
import Canon.HeegaardFloer.RelativeGrading
import Canon.Manifold3.ContactSpinClass
import Canon.MonopoleFloer.Homology
import Mathlib.Algebra.DirectSum.Basic

/-!
# Embedded contact homology and the two Floer homologies modulo two

For a nondegenerate contact form on a closed connected oriented three-manifold with contact
structure `ξ` the summand of class `Γ` of embedded contact homology belongs to the spin-c structure
`s_ξ + PD(Γ)`.  On the oppositely oriented manifold a spin-c structure is read as the class of the
negated field, which has the same oriented orthogonal planes.

## Main statements

* `EmbeddedContact.exists_addEquiv_isSpinPlusHomology`: embedded contact homology is the plus
  homology of the oppositely oriented manifold.
* `EmbeddedContact.exists_addEquiv_isCheckHomologyModTwo`: plus homology and “to” monopole
  homology agree, through embedded contact homology of the oppositely oriented manifold.
-/

open scoped Manifold ContDiff Polynomial DirectSum

namespace EmbeddedContact

/-- **The theorem of Colin, Ghiggini and Honda.**  Let `(Y, o)` be a closed connected oriented
three-manifold and `α` a nondegenerate contact form on it.  Its contact structure has one spin-c
structure `s₀`.  For every `Γ` in `H₁(Y; ℤ)` there is the structure `t = s₀ + PD(Γ)`, and the
embedded contact homology of class `Γ` over the field with two elements exists, is independent of
the almost complex structure up to a transitive system of isomorphisms and is isomorphic to
`HF⁺(-Y, t)`.  The sum over all `Γ` is isomorphic to the total group `HF⁺(-Y)`.

The spin-c structures enter as classes of vector fields without zeros.  These are the isomorphism
classes of Hermitian rank two bundles with Clifford multiplication, by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`.  The
same bundle with the negated multiplication, a structure on `-Y`, has the class of the negated
field, by `Checks.SeibergWitten.SpincStructure.eulerStructure_reverse`, with the same first Chern
class, by `MonopoleFloer.hasChernValue_opposite_iff`.  An additive map over the field with two
elements is linear, by `ZMod.map_smul`.

Catalogue: qt-thm-w-colinghigginihonda-plus-heegaard-floer-homology
Convention: `F₂`-additive maps are linear; `Spin^c(-Y) = Spin^c(Y)` keeps the spinor bundle and `c₁`, negating Clifford multiplication, so negates the field; groups are relations, so existence is stated; canonical isomorphism means a transitive system between the models.
First proved or stated (we believe): Colin, Ghiggini, Honda (2012), The equivalence of Heegaard Floer homology and embedded contact homology I–III; Taubes (2010), Embedded contact homology and Seiberg–Witten Floer cohomology I–V [independence of auxiliary choices]. -/
theorem exists_addEquiv_isSpinPlusHomology
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hα : Manifold3.IsContactForm o α) (hn : Manifold3.IsNondegenerateReeb α) :
    (∃! s₀, Manifold3.IsContactSpinClass o α s₀) ∧
    (∀ s₀, Manifold3.IsContactSpinClass o α s₀ →
      ∀ Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y),
      (∃ t, SmoothEulerStructure.IsTranslate Γ s₀ t) ∧
      (∃ V : ModuleCat.{0} (ZMod 2), IsEmbeddedContactHomologyModTwo α Γ o V) ∧
      (∃ φ : ∀ V V' : ModuleCat.{0} (ZMod 2), IsEmbeddedContactHomologyModTwo α Γ o V →
          IsEmbeddedContactHomologyModTwo α Γ o V' → (V ≃ₗ[ZMod 2] V'),
        ∀ (V V' V'' : ModuleCat.{0} (ZMod 2)) (h : IsEmbeddedContactHomologyModTwo α Γ o V)
          (h' : IsEmbeddedContactHomologyModTwo α Γ o V')
          (h'' : IsEmbeddedContactHomologyModTwo α Γ o V''),
          (φ V V' h h').trans (φ V' V'' h' h'') = φ V V'' h h'') ∧
      ∀ t, SmoothEulerStructure.IsTranslate Γ s₀ t →
        (∃ (A : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup A),
          HeegaardFloer.IsSpinPlusHomology (-o) (SmoothEulerStructure.conj t) P) ∧
        ∀ (V : ModuleCat.{0} (ZMod 2)) (A : ModuleCat.{0} (ZMod 2)[X])
          (P : ℤ → AddSubgroup A), IsEmbeddedContactHomologyModTwo α Γ o V →
          HeegaardFloer.IsSpinPlusHomology (-o) (SmoothEulerStructure.conj t) P →
          Nonempty (V ≃+ A)) ∧
    (∃ A : ModuleCat.{0} (ZMod 2)[X], HeegaardFloer.IsTotalPlusHomology (-o) A) ∧
    ∀ (V : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y) → ModuleCat.{0} (ZMod 2))
      (A : ModuleCat.{0} (ZMod 2)[X]),
      (∀ Γ, IsEmbeddedContactHomologyModTwo α Γ o (V Γ)) →
      HeegaardFloer.IsTotalPlusHomology (-o) A → Nonempty ((⨁ Γ, V Γ) ≃+ A) :=
  sorry

/-- **Plus homology and monopole homology modulo two.**  For a closed connected oriented
three-manifold `(Y, o)` with a spin-c structure `s`, the groups `HF⁺(Y, s)` and “to” monopole
homology of `(Y, s)` over the field with two elements exist and are isomorphic.  The isomorphism
passes through a nondegenerate contact form on `-Y`, of which there is one: for every such form
some class `Γ` has `s_ξ + PD(Γ)` equal to `s` read on `-Y`, and for this `Γ` the embedded contact
homology of `-Y` is isomorphic to `HF⁺(Y, s)` and to the “from” monopole cohomology of `-Y` in
`s`, which is dual to the “to” homology of `Y` in `s`.

The spin-c structures are those of `EmbeddedContact.exists_addEquiv_isSpinPlusHomology`.

Catalogue: qt-thm-w-hf-plus-agrees-with-monopole-floer-homology-via
Convention: `F₂`-additive maps are linear, module structures are forgotten; the identification of `Spin^c` of `Y` and `-Y` keeps the spinor bundle and `c₁`, negating Clifford multiplication, so negates the field; the composite is stated by its three isomorphisms of summands.
First proved or stated (we believe): Kutluhan–Lee–Taubes (2010), HF=HM; independently, via ECH, Colin–Ghiggini–Honda (2012) combined with Taubes's ECH isomorphism. -/
theorem exists_addEquiv_isCheckHomologyModTwo
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [SecondCountableTopology Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    (∃ (A : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup A),
      HeegaardFloer.IsSpinPlusHomology o s P) ∧
    (∃ B : ModuleCat.{0} (ZMod 2)[X], MonopoleFloer.IsCheckHomologyModTwo o s B) ∧
    (∀ (A B : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup A),
      HeegaardFloer.IsSpinPlusHomology o s P → MonopoleFloer.IsCheckHomologyModTwo o s B →
      Nonempty (A ≃+ B)) ∧
    (∃ α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold3.IsContactForm (-o) α ∧ Manifold3.IsNondegenerateReeb α ∧
        ∃ s₀, Manifold3.IsContactSpinClass (-o) α s₀) ∧
    ∀ (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (s₀ : Manifold.VectorFieldClass (𝓡 3) Y),
      Manifold3.IsContactForm (-o) α → Manifold3.IsNondegenerateReeb α →
      Manifold3.IsContactSpinClass (-o) α s₀ →
      (∃ Γ t, SmoothEulerStructure.IsTranslate Γ s₀ t ∧ SmoothEulerStructure.conj t = s) ∧
      ∀ (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y))
        (t : Manifold.VectorFieldClass (𝓡 3) Y),
        SmoothEulerStructure.IsTranslate Γ s₀ t → SmoothEulerStructure.conj t = s →
        (∃ V : ModuleCat.{0} (ZMod 2), IsEmbeddedContactHomologyModTwo α Γ (-o) V) ∧
        (∃ W : ModuleCat.{0} (ZMod 2), MonopoleFloer.IsHatCohomologyModTwo (-o) t W) ∧
        ∀ (V W : ModuleCat.{0} (ZMod 2)) (A B : ModuleCat.{0} (ZMod 2)[X])
          (P : ℤ → AddSubgroup A),
          IsEmbeddedContactHomologyModTwo α Γ (-o) V →
          MonopoleFloer.IsHatCohomologyModTwo (-o) t W →
          HeegaardFloer.IsSpinPlusHomology o s P → MonopoleFloer.IsCheckHomologyModTwo o s B →
          Nonempty (V ≃+ A) ∧ Nonempty (V ≃+ W) ∧ Nonempty (W ≃+ B) :=
  sorry

end EmbeddedContact
