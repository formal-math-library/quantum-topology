/-
The involutive mapping cone of a complex with a homotopy involution and its correction terms.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.KnotFloer.MappingCone
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Involutive mapping cones and correction terms

A complex over `F[U]`, `F` the field with two elements, is given here by a basis `B` over `F` with
degrees, the differential `δ` and the endomorphism `U`, as for the flavours of Heegaard Floer
homology.  A homotopy involution `ι` of it gives the cone of `Q (1 + ι)` on `C ⊕ Q C`, a complex
over `F[U, Q] / (Q²)`, and with it two correction terms beside that of the complex.

## Main definitions

* `HeegaardFloer.Involutive.IsHomotopyInvolution U δ gr ι`: `ι` is a graded `F[U]`-linear chain
  map with `ι²` chain homotopic to the identity.
* `HeegaardFloer.Involutive.homology U δ ι`, `HeegaardFloer.Involutive.qMap U δ ι`: the homology of
  the cone as a module over `F[U]` and multiplication by `Q` on it.
* `HeegaardFloer.Involutive.qLocalized U δ ι`: the submodule `Q L` of the localisation `L` of the
  homology at `U`.
* `HeegaardFloer.AnalyticDiagram.HoldsForMinusComplex D s P`: a property holds of `CF⁻(D, s)`.
* `HeegaardFloer.IsCorrectionTerm`, `HeegaardFloer.Involutive.IsLowerCorrectionTerm`,
  `HeegaardFloer.Involutive.IsUpperCorrectionTerm`: the three correction terms.
-/

namespace HeegaardFloer

open scoped Polynomial

variable {B : Type*}

/-- The number `d` is the *correction term* of the complex with basis `B`, differential `δ` and
endomorphism `U`, graded by `gr` shifted by `c`: the greatest degree of a homogeneous class of
the homology that no power of `U` kills.

The source's number is the least degree in the infinite tower of `HF⁺`.  For complexes whose `HF^∞`
is one tower the two agree: `HeegaardFloer.isCorrectionTerm_iff_isLeast_plus`.  The minus complex of
a rational homology sphere has a correction term
(`FurtherProofs.FloerNaturality.exists_isCorrectionTerm`).

See more: hendricks-manolescu-involutive-heegaard-floer p.5 ; standard
Convention: minus flavour, so a greatest degree: the source's number, read there from the bottom of the plus tower, when `gr + c` is two more than its absolute grading of `CF⁻`, in which `HF⁻(S³)` is topped at `-2`. With no such class, or no greatest degree, no number qualifies. -/
def IsCorrectionTerm (U δ : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ) (c d : ℚ) : Prop :=
  IsGreatest {q : ℚ | ∃ (k : ℤ) (v : polynomialHomology U δ), v ∈ homologyPiece U δ gr k ∧
    (∀ n : ℕ, (Polynomial.X ^ n : (ZMod 2)[X]) • v ≠ 0) ∧ q = k + c} d

namespace Involutive

open KnotFloer (IsHomogeneous)

/-- The linear map `ι` is a *homotopy involution* of the complex with basis `B`, differential `δ`,
endomorphism `U` and grading `gr`: it is an `F[U]`-linear chain map of degree zero, and
`ι² + 1 = δ H + H δ` for some `F[U]`-linear map `H` of degree one.

See more: hendricks-manolescu-involutive-heegaard-floer p.12
Convention: over the field with two elements, so signs disappear; for any basis and endomorphisms. -/
def IsHomotopyInvolution (U δ : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ)
    (ι : Module.End (ZMod 2) (B →₀ ZMod 2)) : Prop :=
  (ι * U = U * ι ∧ ι * δ = δ * ι ∧ IsHomogeneous gr gr 0 ι) ∧
    ∃ H : Module.End (ZMod 2) (B →₀ ZMod 2),
      H * U = U * H ∧ IsHomogeneous gr gr 1 H ∧ ι * ι + 1 = δ * H + H * δ

variable (B) in
/-- The element `x ↦ x` of the first summand of `C ⊕ Q C`. -/
noncomputable def inclFirst : (B →₀ ZMod 2) →ₗ[ZMod 2] (B ⊕ B →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) Sum.inl

variable (B) in
/-- The element `y ↦ Q y` of the second summand of `C ⊕ Q C`. -/
noncomputable def inclSecond : (B →₀ ZMod 2) →ₗ[ZMod 2] (B ⊕ B →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) Sum.inr

/-- The differential `x + Q y ↦ δ x + Q (δ y + x + ι x)` of the cone. -/
noncomputable def differential (δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    Module.End (ZMod 2) (B ⊕ B →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) (Sum.elim
    (fun b => inclFirst B (δ (Finsupp.single b 1)) +
      inclSecond B (Finsupp.single b 1 + ι (Finsupp.single b 1)))
    fun b => inclSecond B (δ (Finsupp.single b 1)))

/-- The endomorphism `U` of the cone, acting on both summands. -/
noncomputable def coneU (U : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    Module.End (ZMod 2) (B ⊕ B →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) (Sum.elim
    (fun b => inclFirst B (U (Finsupp.single b 1))) fun b => inclSecond B (U (Finsupp.single b 1)))

variable (B) in
/-- Multiplication by `Q` on the cone, `x + Q y ↦ Q x`. -/
noncomputable def coneQ : Module.End (ZMod 2) (B ⊕ B →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) (Sum.elim (fun b => Finsupp.single (Sum.inr b) 1) 0)

/-- The grading of the cone: `Q y` has one degree less than `y`. -/
def grading (gr : B → ℤ) : B ⊕ B → ℤ :=
  Sum.elim gr fun b => gr b - 1

theorem coneQ_apply_inclFirst (v : B →₀ ZMod 2) :
    coneQ B (inclFirst B v) = inclSecond B v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single b r => simp [coneQ, inclFirst, inclSecond, Finsupp.linearCombination_single]

theorem coneQ_apply_inclSecond (v : B →₀ ZMod 2) : coneQ B (inclSecond B v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single b r => simp [coneQ, inclSecond, Finsupp.linearCombination_single]

theorem coneQ_single_inl (b : B) :
    coneQ B (Finsupp.single (Sum.inl b) 1) = inclSecond B (Finsupp.single b 1) := by
  simp [coneQ, inclSecond, Finsupp.linearCombination_single]

theorem coneQ_single_inr (b : B) : coneQ B (Finsupp.single (Sum.inr b) 1) = 0 := by
  simp [coneQ, Finsupp.linearCombination_single]

theorem differential_inclSecond (δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (v : B →₀ ZMod 2) :
    differential δ ι (inclSecond B v) = inclSecond B (δ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp]
    simp only [map_smul]
    simp [differential, inclSecond, Finsupp.linearCombination_single]

theorem coneU_inclSecond (U : Module.End (ZMod 2) (B →₀ ZMod 2)) (v : B →₀ ZMod 2) :
    coneU U (inclSecond B v) = inclSecond B (U v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single b r =>
    rw [show Finsupp.single b r = r • Finsupp.single b (1 : ZMod 2) by simp]
    simp only [map_smul]
    simp [coneU, inclSecond, Finsupp.linearCombination_single]

theorem coneQ_mul_differential (δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    coneQ B * differential δ ι = differential δ ι * coneQ B := by
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply]
  rcases b with b | b
  · rw [coneQ_single_inl, differential_inclSecond]
    simp [differential, Finsupp.linearCombination_single, coneQ_apply_inclFirst,
      coneQ_apply_inclSecond]
  · rw [coneQ_single_inr, map_zero]
    simp [differential, Finsupp.linearCombination_single, coneQ_apply_inclSecond]

theorem coneQ_mul_coneU (U : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    coneQ B * coneU U = coneU U * coneQ B := by
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply]
  rcases b with b | b
  · rw [coneQ_single_inl, coneU_inclSecond]
    simp [coneU, Finsupp.linearCombination_single, coneQ_apply_inclFirst]
  · rw [coneQ_single_inr, map_zero]
    simp [coneU, Finsupp.linearCombination_single, coneQ_apply_inclSecond]

/-- Multiplication by `Q` on the cone as a map of modules over `F[U]`. -/
noncomputable def coneQLinear (U : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    Module.AEval' (coneU U) →ₗ[(ZMod 2)[X]] Module.AEval' (coneU U) :=
  LinearMap.ofAEval _ ((Module.AEval'.of (coneU U)).toLinearMap ∘ₗ coneQ B) fun v => by
    change Module.AEval'.of (coneU U) (coneQ B (coneU U v)) =
      Polynomial.X • Module.AEval'.of (coneU U) (coneQ B v)
    rw [Module.AEval'.X_smul_of, ← Module.End.mul_apply, coneQ_mul_coneU]
    rfl

/-- The *involutive homology* of the complex with differential `δ` and endomorphism `U` and of
the map `ι`: the homology of the cone of `Q (1 + ι)`, that is of `C ⊕ Q C` with the differential
`x + Q y ↦ δ x + Q (δ y + x + ι x)`, as a module over `F[U]`.  It is the homology of
`C ⊗ F[U, Q] / (Q²)` with the differential `δ + Q (1 + ι)`
(`HeegaardFloer.Involutive.exists_equiv_homology_tensor`).  Its structure over `F[U, Q] / (Q²)` is
completed by `HeegaardFloer.Involutive.qMap`.  Involutive equivalences induce isomorphisms
(`HeegaardFloer.Involutive.IsInvolutiveEquivalence.exists_homologyEquiv`).

See more: hendricks-manolescu-involutive-heegaard-floer p.14 ; hendricks-manolescu-involutive-heegaard-floer p.4
Convention: for any `U`, `δ` and `ι`, with the defaults of `HeegaardFloer.polynomialHomology`; the source's group when `δ² = 0` and `δ`, `ι` commute with each other and with `U`. -/
noncomputable abbrev homology (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    ModuleCat (ZMod 2)[X] :=
  polynomialHomology (coneU U) (differential δ ι)

theorem coneQLinear_mem_stableCycles {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)}
    {v : Module.AEval' (coneU U)} (hv : v ∈ stableCycles (coneU U) (differential δ ι)) :
    coneQLinear U v ∈ stableCycles (coneU U) (differential δ ι) := by
  intro P
  rw [← map_smul]
  change differential δ ι (coneQ B ((Module.AEval'.of (coneU U)).symm (P • v))) = 0
  rw [← Module.End.mul_apply, ← coneQ_mul_differential, Module.End.mul_apply, hv P, map_zero]

theorem coneQLinear_of (U : Module.End (ZMod 2) (B →₀ ZMod 2)) (v : B ⊕ B →₀ ZMod 2) :
    coneQLinear U (Module.AEval'.of (coneU U) v) = Module.AEval'.of (coneU U) (coneQ B v) :=
  rfl

theorem span_range_le_comap (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    Submodule.span (ZMod 2)[X]
        (Module.AEval'.of (coneU U) '' (LinearMap.range (differential δ ι) : Set _)) ≤
      (Submodule.span (ZMod 2)[X]
        (Module.AEval'.of (coneU U) '' (LinearMap.range (differential δ ι) : Set _))).comap
        (coneQLinear U) := by
  rw [Submodule.span_le]
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, coneQLinear_of]
  exact Submodule.subset_span (Set.mem_image_of_mem _ ⟨coneQ B w,
    (LinearMap.congr_fun (coneQ_mul_differential δ ι) w).symm⟩)

/-- Multiplication by `Q` on the involutive homology. -/
noncomputable def qMap (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    homology U δ ι →ₗ[(ZMod 2)[X]] homology U δ ι :=
  Submodule.mapQ _ _ ((coneQLinear U).restrict fun _ => coneQLinear_mem_stableCycles)
    fun _ hv => span_range_le_comap U δ ι hv

/-- The *localisation* `L = U⁻¹ H` *of the involutive homology*, a module over `F[U, U⁻¹]`.  For
complexes given by counts on finitely many generators it is `HFI^∞`:
`HeegaardFloer.InvolutiveCone.exists_localized_equiv_infinity`.

See more: hendricks-manolescu-involutive-heegaard-floer p.28 ; standard
Convention: the source keeps the two towers by images of high powers of `U` in the plus flavour; in the minus flavour they are this localisation. -/
abbrev Localized (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) : Type _ :=
  LocalizedModule (Submonoid.powers (Polynomial.X : (ZMod 2)[X])) (homology U δ ι)

/-- The class of an element of the involutive homology in its localisation at `U`. -/
noncomputable def toLocalized (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    homology U δ ι →ₗ[(ZMod 2)[X]] Localized U δ ι :=
  LocalizedModule.mkLinearMap _ _

/-- The submodule `Q L` of the localisation `L` of the involutive homology: the tower that lies in
the image of multiplication by `Q`.  Where `L` is `HFI^∞` it is the image of `Q` there:
`HeegaardFloer.InvolutiveCone.exists_localized_equiv_infinity`.  A class of the involutive homology
lies in it exactly when a power of `U` times the class is `Q` times a class
(`HeegaardFloer.Involutive.Cone.mem_qLocalized`).

See more: hendricks-manolescu-involutive-heegaard-floer p.28
Convention: the image of the localised map `Q`, a submodule over `F[U, U⁻¹]`. -/
noncomputable def qLocalized (U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)) :
    Submodule (Localization (Submonoid.powers (Polynomial.X : (ZMod 2)[X])))
      (Localized U δ ι) :=
  LinearMap.range (LocalizedModule.map _ (qMap U δ ι))

/-- The number `d` is the *lower involutive correction term* `d̲` of the complex graded by `gr`
shifted by `c` with the map `ι`: the greatest degree of a homogeneous class of the involutive
homology whose image in the localisation `L` at `U` is not in `Q L`.  These are the classes `v` with
no `U ^ n v` in the image of `Q`: `HeegaardFloer.Involutive.isLowerCorrectionTerm_iff_pow`.

The source reads `d̲` from `HFI⁺`, as one less than the least degree of a class that for all large
`n` lies in the image of `U ^ n` and not in that of `U ^ n Q`.  For a rational homology sphere this
is the same number, whatever the diagrams and conjugation maps:
`FloerAnalysis.FloerVertex.isLowerCorrectionTerm_iff_plusFlavour`.  For complexes whose `HF^∞` is
one tower it is `HeegaardFloer.InvolutiveCone.isLowerCorrectionTerm_iff_plus`.

For a rational homology sphere the three correction terms exist, with `d̲ ≤ d ≤ d̄`
(`FurtherProofs.FloerNaturality.exists_correctionTerms`), and agree modulo two
(`FurtherProofs.FloerNaturality.correctionTerms_sub_eq`).

See more: hendricks-manolescu-involutive-heegaard-floer p.28
Convention: minus flavour, `c` as in `HeegaardFloer.IsCorrectionTerm`, the cone graded with `Q` of degree `-1`: the source's lowest element of the first tower of the plus flavour, less one, becomes the highest of that tower. -/
def IsLowerCorrectionTerm (U δ : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ)
    (ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (c d : ℚ) : Prop :=
  IsGreatest {q : ℚ | ∃ (k : ℤ) (v : homology U δ ι),
    v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k ∧
    toLocalized U δ ι v ∉ qLocalized U δ ι ∧ q = k + c} d

/-- The number `d` is the *upper involutive correction term* `d̄` of the complex graded by `gr`
shifted by `c` with the map `ι`: one more than the greatest degree of a homogeneous class of the
involutive homology whose image in the localisation `L` at `U` is not zero and lies in `Q L`.  These
are the classes `v` that no power of `U` kills and with some `U ^ m v` in the image of `Q`:
`HeegaardFloer.Involutive.isUpperCorrectionTerm_iff_pow`.

The source reads `d̄` from `HFI⁺`, as the least degree of a class that is not zero and lies in the
image of `U ^ n Q` for all large `n`.  For a rational homology sphere this is the same number,
whatever the diagrams and conjugation maps:
`FloerAnalysis.FloerVertex.isUpperCorrectionTerm_iff_plusFlavour`.  For complexes whose `HF^∞` is
one tower it is `HeegaardFloer.InvolutiveCone.isUpperCorrectionTerm_iff_plus`.

For a rational homology sphere the three correction terms exist, with `d̲ ≤ d ≤ d̄`
(`FurtherProofs.FloerNaturality.exists_correctionTerms`), and agree modulo two
(`FurtherProofs.FloerNaturality.correctionTerms_sub_eq`).

See more: hendricks-manolescu-involutive-heegaard-floer p.28
Convention: minus flavour, `c` as in `HeegaardFloer.IsCorrectionTerm`, the cone graded with `Q` of degree `-1`, so that the second tower is topped in degree `d̄ - 1`. -/
def IsUpperCorrectionTerm (U δ : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ)
    (ι : Module.End (ZMod 2) (B →₀ ZMod 2)) (c d : ℚ) : Prop :=
  IsGreatest {q : ℚ | ∃ (k : ℤ) (v : homology U δ ι),
    v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k ∧
    toLocalized U δ ι v ≠ 0 ∧ toLocalized U δ ι v ∈ qLocalized U δ ι ∧ q = k + c + 1} d

end Involutive

namespace AnalyticDiagram

open scoped Manifold ContDiff

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)

/-- The property `P` of an endomorphism `U`, a differential and a grading *holds of the minus
complex* `CF⁻(D, s)` of the diagram in the `Spin^c` structure `s`, over the field with two
elements: the diagram is strongly admissible for `s`, for a generic path `J` the generators of
class `s` have a relative grading, and for each one, `M`, the property holds of the span of the
pairs `[x, i]` with `i < 0`, of `U [x, i] = [x, i - 1]`, of the differential that counts the disks
of index one with weight `U ^ n_z`, and of the degree `M x + 2 i` reduced modulo the indeterminacy
`d` of the grading, which is the degree itself for `d = 0`.

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-holomorphic-disks p.34
See more: ozsvath-szabo-holomorphic-disks p.36
Convention: a property is given for all based modules at once; the grading is relative, fixed up to a constant, by residues in `[0, d)` when `d > 0`. It is the complex of `HeegaardFloer.AnalyticDiagram.homology` for the minus flavour, over `F₂`, where p.36 needs no orientation system. -/
def HoldsForMinusComplex (s : Manifold.VectorFieldClass (𝓡 3) Y)
    (P : ∀ {B : Type}, Module.End (ZMod 2) (B →₀ ZMod 2) →
      Module.End (ZMod 2) (B →₀ ZMod 2) → (B → ℤ) → Prop) : Prop :=
  D.IsAdmissibleFor .minus s ∧ D.HoldsForGenericPath fun J =>
    (∃ M, D.IsRelativeGrading (D.spinGenerators s) M) ∧
      ∀ M, D.IsRelativeGrading (D.spinGenerators s) M →
        P (lowerLevel (ZMod 2) (D.spinGenerators s) Flavour.minus.levels)
          (levelDifferential (fun x y : D.spinGenerators s =>
            levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
              D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.minus.levels)
          (levelResidue (D.gradingIndeterminacy (D.spinGenerators s))
            fun x : D.spinGenerators s => M x)

end AnalyticDiagram

end HeegaardFloer
