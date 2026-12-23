/-
Sums and multiples of classes with given domain and index.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Domains and indices of classes between generators

Of a class of Whitney discs between two generators of a pointed diagram only the domain and the
Maslov index matter here.  The pairs of such data add under juxtaposition, change sign under
inversion, and the multiples of those of a loop occur.

## Main definitions

* `FloerAnalysis.BP.HasClass D x y f μ`: some class from `x` to `y` has domain `f` and index `μ`.

## Main results

* `FloerAnalysis.BP.HasClass.trans`, `FloerAnalysis.BP.HasClass.symm`,
  `FloerAnalysis.BP.HasClass.zsmul`: the operations.
-/

open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP

/-- Some class of Whitney discs from `x` to `y` has the domain `f` and the Maslov index `μ`. -/
def HasClass (D : PointedDiagram) (x y : SymmetricProductSpace D.Surface D.d)
    (f : D.Surface → ℤ) (μ : ℤ) : Prop :=
  ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y,
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ

variable {D : PointedDiagram} {x y z : SymmetricProductSpace D.Surface D.d}

/-- Every class has a domain and an index. -/
theorem exists_hasClass (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) :
    ∃ f μ, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  exact ⟨f, μ, hf, hμ⟩

/-- The domain matters only off the circles. -/
theorem HasClass.congr {f g : D.Surface → ℤ} {μ : ℤ} (h : HasClass D x y f μ)
    (hfg : EqOn f g (offCurves (range ∘ D.lower) (range ∘ D.upper))) : HasClass D x y g μ := by
  obtain ⟨φ, hf, hμ⟩ := h
  exact ⟨φ, fun p hp n => hfg hp ▸ hf p hp n, hμ⟩

/-- Classes compose. -/
theorem HasClass.trans (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hy : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hz : z ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) {f g : D.Surface → ℤ} {μ ν : ℤ}
    (hf : HasClass D x y f μ) (hg : HasClass D y z g ν) : HasClass D x z (f + g) (μ + ν) := by
  obtain ⟨φ, hφf, hφ⟩ := hf
  obtain ⟨ψ, hψg, hψ⟩ := hg
  exact ⟨juxtapose φ ψ, isDomain_juxtapose hx hy hz hφf hψg,
    (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hx hy hz hφ hψ
      _).2 rfl⟩

/-- Classes invert. -/
theorem HasClass.symm (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (hy : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) {f : D.Surface → ℤ} {μ : ℤ}
    (hf : HasClass D x y f μ) : HasClass D y x (-f) (-μ) := by
  obtain ⟨φ, hφf, hφ⟩ := hf
  obtain ⟨ψ, -, -, hd, hm⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses hx hy φ
  exact ⟨ψ, hd f hφf, hm μ hφ⟩

/-- The constant class. -/
theorem HasClass.refl (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    (h : ∃ f μ, HasClass D x y f μ) (hy : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) :
    HasClass D x x 0 0 := by
  obtain ⟨f, μ, hf⟩ := h
  simpa using hf.trans hx hy hx (hf.symm hx hy)

/-- Every multiple of the domain and index of a loop occurs. -/
theorem HasClass.zsmul (hx : x ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    {f : D.Surface → ℤ} {μ : ℤ} (hf : HasClass D x x f μ) (m : ℤ) :
    HasClass D x x (m • f) (m * μ) := by
  induction m using Int.induction_on with
  | zero => simpa using HasClass.refl hx ⟨f, μ, hf⟩ hx
  | succ i ih =>
    convert ih.trans hx hx hx hf using 2
    · rw [add_smul, one_smul]
    · ring
  | pred i ih =>
    convert ih.trans hx hx hx (hf.symm hx hx) using 2
    · rw [sub_smul, one_smul, sub_eq_add_neg]
    · ring

end FloerAnalysis.BP
