/-
One complex for all diagrams of all isotopic knots.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.ALG.MinusEquivalence
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.KnotDiagram
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Assembly of the invariance of the minus complex

If any two complexes of a family are filtered homotopy equivalent, one complex on a standard set
of generators is equivalent to all of them.  So the invariance theorem for the minus complex
follows from two facts: for every diagram and a generic path the complex is a filtered complex
with a grading, and two such complexes of isotopic knots are equivalent.

## Main results

* `FloerAnalysis.MinusLaws.exists_fin_reference`.
* `FloerAnalysis.MinusLaws.exists_minusComplex_invariant_of`.
-/

open scoped Manifold ContDiff

open Metric (sphere)

open HeegaardFloer

namespace FloerAnalysis.MinusLaws

/-- A finitely generated free filtered complex is equivalent to one on a standard set of
generators. -/
theorem exists_fin_equivalent {l : ℕ} {ι : Type*} [DecidableEq ι] {comp : Fin l → ι} {G : Type*}
    [Finite G] {g : Fin l → ι → ℚ} {M : G → ℤ} {A : G → ι → ℚ}
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    (h : Grid.IsFilteredComplex g (maslovPiece M) (alexanderLevel comp A) δ)
    (hg : g = fun i => Pi.single (comp i) (1 : ℚ)) :
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → ι → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin l) (ZMod 2))),
      Grid.IsFilteredComplex g (maslovPiece M₀) (alexanderLevel comp A₀) δ₀ ∧
        FilteredHomotopyEquivalent g (maslovPiece M) (alexanderLevel comp A) δ
          (maslovPiece M₀) (alexanderLevel comp A₀) δ₀ := by
  subst hg
  have := Fintype.ofFinite G
  set τ := Fintype.equivFin G
  let e : (G →₀ MvPolynomial (Fin l) (ZMod 2)) ≃ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (Fin (Fintype.card G) →₀ MvPolynomial (Fin l) (ZMod 2)) := Finsupp.domLCongr τ
  have he : ∀ c, e c = Finsupp.mapDomain τ c := fun c => by
    simp [e, Finsupp.equivMapDomain_eq_mapDomain]
  let δ₀ := e.toLinearMap ∘ₗ δ ∘ₗ e.symm.toLinearMap
  have hδ₀ : ∀ c, δ₀ (e c) = e (δ c) := fun c => by simp [δ₀]
  have hgen : ∀ x, e (Finsupp.single x 1) = Finsupp.single (τ x) 1 := fun x => by simp [e]
  have key : ∀ (y : Fin (Fintype.card G)) (x : G),
      δ₀ (Finsupp.single (τ x) 1) y = δ (Finsupp.single x 1) (τ.symm y) := fun y x => by
    rw [← hgen, hδ₀, he, ← τ.apply_symm_apply y, Finsupp.mapDomain_apply τ.injective,
      τ.apply_symm_apply]
  have h₀ : Grid.IsFilteredComplex (fun i => Pi.single (comp i) (1 : ℚ))
      (maslovPiece (M ∘ τ.symm)) (alexanderLevel comp (A ∘ τ.symm)) δ₀ := by
    refine isFilteredComplex _ comp _ δ₀ (fun x y m hm => ?_) (fun x y m hm j => ?_) ?_
    · rw [← τ.apply_symm_apply x, key] at hm
      have := mem_maslovPiece_iff.1
        (h.d_mem_grade (M (τ.symm x)) _ (single_mem_maslovPiece (τ.symm x))) (τ.symm y) m hm
      simpa using this
    · rw [← τ.apply_symm_apply x, key] at hm
      have := mem_alexanderLevel_iff.1
        (h.d_mem_level (A (τ.symm x)) _ (single_mem_alexanderLevel (τ.symm x))) (τ.symm y) m hm j
      simpa using this
    · refine LinearMap.ext fun c => ?_
      rw [← e.apply_symm_apply c, LinearMap.comp_apply, hδ₀, hδ₀,
        ← LinearMap.comp_apply δ δ, h.d_comp_d]
      simp
  refine ⟨_, _, _, δ₀, h₀, .of_generatorEquiv h h₀ τ (fun x => by simp) (fun x => by simp)
    fun x => ?_⟩
  rw [← he, ← hδ₀, hgen]

/-- If any two complexes of a family of finitely generated free filtered complexes are equivalent,
one complex on a standard set of generators is equivalent to all. -/
theorem exists_fin_reference {I : Type*} {l : ℕ} {ι : Type*} [DecidableEq ι] (comp : Fin l → ι)
    {G : I → Type*} (hfin : ∀ i, Finite (G i)) (M : ∀ i, G i → ℤ) (A : ∀ i, G i → ι → ℚ)
    (δ : ∀ i, (G i →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G i →₀ MvPolynomial (Fin l) (ZMod 2)))
    (h : ∀ i, Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp i) (1 : ℚ))
      (maslovPiece (M i)) (alexanderLevel comp (A i)) (δ i))
    (he : ∀ i i', FilteredHomotopyEquivalent (fun i : Fin l => Pi.single (comp i) (1 : ℚ))
      (maslovPiece (M i)) (alexanderLevel comp (A i)) (δ i)
      (maslovPiece (M i')) (alexanderLevel comp (A i')) (δ i')) :
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → ι → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin l) (ZMod 2))),
      Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp i) (1 : ℚ))
        (maslovPiece M₀) (alexanderLevel comp A₀) δ₀ ∧
      ∀ i, FilteredHomotopyEquivalent (fun i : Fin l => Pi.single (comp i) (1 : ℚ))
        (maslovPiece (M i)) (alexanderLevel comp (A i)) (δ i)
        (maslovPiece M₀) (alexanderLevel comp A₀) δ₀ := by
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    have := hfin i₀
    obtain ⟨n, M₀, A₀, δ₀, h₀, e₀⟩ := exists_fin_equivalent (h i₀) rfl
    exact ⟨n, M₀, A₀, δ₀, h₀, fun i => (he i i₀).trans e₀⟩
  · exact ⟨0, fun i => i.elim0, fun i => i.elim0, 0,
      isFilteredComplex _ comp _ 0 (fun x => x.elim0) (fun x => x.elim0) (LinearMap.comp_zero 0),
      fun i => absurd ⟨i⟩ hI⟩

section Statement

/-- The diagrams with analytic data of the oriented three-sphere. -/
abbrev SphereDiagram := AnalyticDiagram (Manifold.sphereOrientation 3)

/-- `D` with the second basepoint `z` is a doubly pointed diagram of the knot `K'`. -/
abbrev IsDiagramOfKnot (D : SphereDiagram) (z : D.Surface)
    (K' : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
    (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
    (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K'

/-- The differential of the minus complex of a diagram for a path of structures. -/
noncomputable abbrev knotDifferential (D : SphereDiagram) (J : D.StructurePath) :=
  minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint) J

/-- The gradings of the minus complex of a doubly pointed diagram. -/
abbrev IsKnotGrading (D : SphereDiagram) (z : D.Surface) (J : D.StructurePath) (M : D.Generator → ℤ)
    (A : D.Generator → Fin 1 → ℚ) : Prop :=
  IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
    (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A

/-- The finitely many discs of index one between the generators, up to translation. -/
def HasFiniteCounts (D : SphereDiagram) (J : D.StructurePath) : Prop :=
  (∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
    IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
    (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
      (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
  ∀ x : D.Generator,
    {p : Σ y : D.Generator,
        WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 |
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) p.2 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
          (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 p.1.1
          p.2).Nonempty}.Finite

/-- The minus complex of a doubly pointed diagram for the path `J` is defined and is a filtered
complex for its gradings. -/
def IsMinusComplex (D : SphereDiagram) (z : D.Surface) (J : D.StructurePath) : Prop :=
  HasFiniteCounts D J ∧ knotDifferential D J ∘ₗ knotDifferential D J = 0 ∧
    (∃ M A, IsKnotGrading D z J M A) ∧
    ∀ M A, IsKnotGrading D z J M A →
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
        (alexanderLevel id A) (knotDifferential D J)

/-- The minus complexes of two diagrams with paths are equivalent for all their gradings. -/
def AreMinusEquivalent (D₁ : SphereDiagram) (z₁ : D₁.Surface) (J₁ : D₁.StructurePath)
    (D₂ : SphereDiagram)
    (z₂ : D₂.Surface) (J₂ : D₂.StructurePath) : Prop :=
  ∀ M₁ A₁ M₂ A₂, IsKnotGrading D₁ z₁ J₁ M₁ A₁ → IsKnotGrading D₂ z₂ J₂ M₂ A₂ →
    FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
      (maslovPiece M₁) (alexanderLevel id A₁) (knotDifferential D₁ J₁)
      (maslovPiece M₂) (alexanderLevel id A₂) (knotDifferential D₂ J₂)

/-- The complexes of a family of pointed diagrams with gradings that are equivalent to each other
have one model. -/
theorem exists_model {I : Type*} (D : I → SphereDiagram) (z : ∀ i, (D i).Surface)
    (J : ∀ i, (D i).StructurePath) (hfin : ∀ i, Finite (D i).Generator)
    (h : ∀ i, IsMinusComplex (D i) (z i) (J i))
    (he : ∀ i i', AreMinusEquivalent (D i) (z i) (J i) (D i') (z i') (J i')) :
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M₀)
        (alexanderLevel id A₀) δ₀ ∧
      ∀ i M A, IsKnotGrading (D i) (z i) (J i) M A →
        FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
          (alexanderLevel id A) (knotDifferential (D i) (J i))
          (maslovPiece M₀) (alexanderLevel id A₀) δ₀ := by
  choose M A hMA using fun i => (h i).2.2.1
  obtain ⟨n, M₀, A₀, δ₀, h₀, e₀⟩ := exists_fin_reference (id : Fin 1 → Fin 1) hfin M A
    (fun i => knotDifferential (D i) (J i)) (fun i => (h i).2.2.2 _ _ (hMA i))
    fun i i' => he i i' _ _ _ _ (hMA i) (hMA i')
  exact ⟨n, M₀, A₀, δ₀, h₀, fun i M' A' hg =>
    (he i i _ _ _ _ hg (hMA i)).trans (e₀ i)⟩

variable (K : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)

/-- **The assembly.**  Suppose that for every diagram of a knot isotopic to `K` a generic path
gives a minus complex, and that any two of these complexes are equivalent.  Then one complex is
equivalent to all of them, which is the invariance of the minus complex. -/
theorem exists_minusComplex_invariant_of
    (P : ∀ D : SphereDiagram, D.Surface → D.StructurePath → Prop)
    (hfin : ∀ K' D z, K.IsotopicB K' → IsDiagramOfKnot D z K' → Finite D.Generator)
    (hgeneric : ∀ K' D z, K.IsotopicB K' → IsDiagramOfKnot D z K' →
      D.HoldsForGenericPath (P D z))
    (hcomplex : ∀ K' D z, K.IsotopicB K' → IsDiagramOfKnot D z K' →
      ∀ J, P D z J → IsMinusComplex D z J)
    (hequiv : ∀ K₁ D₁ z₁, K.IsotopicB K₁ → IsDiagramOfKnot D₁ z₁ K₁ →
      ∀ K₂ D₂ z₂, K.IsotopicB K₂ → IsDiagramOfKnot D₂ z₂ K₂ →
      ∀ J₁, P D₁ z₁ J₁ → ∀ J₂, P D₂ z₂ J₂ → AreMinusEquivalent D₁ z₁ J₁ D₂ z₂ J₂) :
    ∃ (n : ℕ) (M₀ : Fin n → ℤ) (A₀ : Fin n → Fin 1 → ℚ)
      (δ₀ : (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
        (Fin n →₀ MvPolynomial (Fin 1) (ZMod 2))),
      Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M₀)
        (alexanderLevel id A₀) δ₀ ∧
      ∀ K' : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, K.IsotopicB K' →
      ∀ (D : SphereDiagram) (z : D.Surface), IsDiagramOfKnot D z K' →
        D.HoldsForGenericPath fun J =>
          (∀ (x y : D.Generator)
            (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
            IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
            (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
              (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite) ∧
          (∀ x : D.Generator,
            {p : Σ y : D.Generator,
                WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1 |
              IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) p.2 1 ∧
                (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
                  (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 p.1.1
                  p.2).Nonempty}.Finite) ∧
          minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J ∘ₗ
            minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              (fun _ : Fin 1 => D.basepoint) J = 0 ∧
          (∃ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A) ∧
          ∀ M A, IsGrading (Set.range ∘ D.lower) (Set.range ∘ D.upper)
            (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J (id : Fin 1 → Fin 1) M A →
            Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J) ∧
            FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
              (alexanderLevel id A)
              (minusDifferential (Set.range ∘ D.lower) (Set.range ∘ D.upper)
                (fun _ : Fin 1 => D.basepoint) J)
              (maslovPiece M₀) (alexanderLevel id A₀) δ₀ := by
  let I := Σ' (K' : Knot.Link (𝓡 3) ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (D : SphereDiagram)
    (z : D.Surface) (J : D.StructurePath),
    K.IsotopicB K' ∧ IsDiagramOfKnot D z K' ∧ P D z J
  obtain ⟨n, M₀, A₀, δ₀, h₀, he⟩ := exists_model (I := I) (fun i => i.2.1) (fun i => i.2.2.1)
    (fun i => i.2.2.2.1) (fun i => hfin _ _ _ i.2.2.2.2.1 i.2.2.2.2.2.1)
    (fun i => hcomplex _ _ _ i.2.2.2.2.1 i.2.2.2.2.2.1 _ i.2.2.2.2.2.2)
    fun i i' => hequiv _ _ _ i.2.2.2.2.1 i.2.2.2.2.2.1 _ _ _ i'.2.2.2.2.1 i'.2.2.2.2.2.1
      _ i.2.2.2.2.2.2 _ i'.2.2.2.2.2.2
  refine ⟨n, M₀, A₀, δ₀, h₀, fun K' hi D z hd => ?_⟩
  obtain ⟨U, hU, hjU, G, hG, hdense, hP⟩ := hgeneric K' D z hi hd
  refine ⟨U, hU, hjU, G, hG, hdense, fun J hJ => ?_⟩
  obtain ⟨⟨hfin₁, hfin₂⟩, hsq, hex, hfc⟩ := hcomplex K' D z hi hd J.1 (hP J hJ)
  exact ⟨hfin₁, hfin₂, hsq, hex, fun M A hg =>
    ⟨hfc M A hg, he ⟨K', D, z, J.1, hi, hd, hP J hJ⟩ M A hg⟩⟩

end Statement

end FloerAnalysis.MinusLaws
