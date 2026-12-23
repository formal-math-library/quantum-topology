import Canon.FoamCategories.Webster.Functors
import Canon.Lemmas.KhovanovStudies.WebsterDiagramExamples.Unique
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.QuantumGroup.LusztigRepRibbon
import Canon.RootSystem.ReducedWord
import Canon.TensorCat.TangleCalculus
import Mathlib.RingTheory.LaurentSeries

/-!
# The class of an object of `𝒱^λ` in the completed tensor product

The Grothendieck group of the projective modules over `T^λ` is the tensor product `V_λ` of the
irreducible modules: the class of the projective `T^λ e(i, κ)` is the vector made from the highest
weight vectors by applying the operators `F_i` in the order of the strands. An object of `𝒱^λ`
has in each internal degree only finitely many dimensions, so it has a class in the extension of
`V_λ` to Laurent series in `q^(-1/D)`. This class is described here by the Euler characteristics
of the spaces `e(s) H^i(X)`, without a choice of a resolution.

## Main definitions

* `FoamCat.Webster.QSeries`: Laurent series in `q^(-1/D)` with integral coefficients.
* `FoamCat.Webster.STData`: the data of the ribbon element of Snyder and Tingley.
* `FoamCat.Webster.Colouring`: irreducible modules with highest weight vectors, for each colour.
* `FoamCat.Webster.Colouring.IsMinuscule`: the minuscule colours.
* `FoamCat.Webster.projectiveVector`: the vector of a Stendhal triple.
* `FoamCat.Webster.Completion`: the completed module of a row.
* `FoamCat.Webster.IsClass`: an element is the class of an object of `𝒱^λ`.
* `FoamCat.Webster.rtMap`: the extension of the map of a tangle to the completed modules.
* `FoamCat.Webster.linkInvariant`: the invariant of a link.
* `FoamCat.Webster.unitObject`: the object `k` of the category of the empty sequence.
* `FoamCat.Webster.BigradedSpace`: a vector space for each pair of integers.
* `FoamCat.Webster.linkHomology`: the bigraded homology of a link.
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FoamCat.Webster

/-- The Laurent series in `q^(-1/D)` with integral coefficients: the series in which the powers
of `q^(1/D)` are bounded above. They form an algebra over `ℤ[T, T⁻¹]`, the variable `T` standing
for `q^(1/D)`. These are the series in which the objects of `𝒱^λ` have their classes: the source's
own example, the trivial module `k` over `k[y]/(y²)`, has the class `∑ (-1)^n q^(-2n)` times that of
the projective module (`ShortProofs.WebsterClass.isClass_moduleObject_trivialOne`), and no series in
`q^(1/D)` has these powers. The extension of scalars to them completes a module with a finite basis
in the topology in which the powers of `q^(-1/D)` tend to zero
(`FurtherTheory.WebsterCompletion.exists_filtration_series`).

See more: webster-knot-invariants-higher-rep p.6
See more: webster-knot-invariants-higher-rep p.32
Convention: the source writes Z((q)) and adjoins q^(1/D); this clashes with its shift [A(i)] = q^i [A], A(i)_n = A_(n+i), by which the classes of complexes in C↑ (p.33: all q^(-2n), n ≥ 0) have exponents of q bounded above, so it is read as the same ring in the variable q^(-1/D). -/
def QSeries : Type :=
  LaurentSeries ℤ

namespace QSeries

instance instCommRing : CommRing QSeries :=
  inferInstanceAs (CommRing (LaurentSeries ℤ))

/-- The coefficient of `q^(-j/D)` of a Laurent series in `q^(-1/D)`. It is the only additive
function on the series, with values in `ℤ`, that takes each Laurent polynomial in `T = q^(1/D)` to
its coefficient at `T^(-j)` (`FurtherNotions.Webster.eq_coeff_iff`).

See more: standard textbooks
Convention: indexed by the exponent of q^(-1/D). -/
def coeff (f : QSeries) (j : ℤ) : ℤ :=
  HahnSeries.coeff (Γ := ℤ) f j

/-- The series `a q^(-j/D)`. -/
def single (j : ℤ) (a : ℤ) : QSeries :=
  (HahnSeries.single j a : LaurentSeries ℤ)

/-- A Laurent polynomial in `T = q^(1/D)` as a series: `T` is the series `q^(1/D)`, whose only
coefficient is that of the exponent `-1` of `q^(-1/D)`. -/
def ofPolynomial : ℤ[T;T⁻¹] →+* LaurentSeries ℤ :=
  LaurentPolynomial.eval₂ (HahnSeries.C : ℤ →+* LaurentSeries ℤ)
    ⟨HahnSeries.single (-1) 1, HahnSeries.single 1 1,
      by rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one],
      by rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]⟩

instance instAlgebra : Algebra ℤ[T;T⁻¹] QSeries :=
  (ofPolynomial : ℤ[T;T⁻¹] →+* QSeries).toAlgebra

end QSeries

open KLR KLR.CupCap QuantumGroup RibbonDiagramB

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType)
  (hN : C.IsNormalized) {q : ℤ[T;T⁻¹]ˣ} (w : List I)

/-- The data of the ribbon structure given by the ribbon element of Snyder and Tingley, along a
reduced word `w` of the longest element of the Weyl group: an image `q` of the variable of the
quantum group in `ℤ[T, T⁻¹]` and data of a ribbon structure for it, whose form is that of the root
system in units of `1 / D` for the determinant `D` of the Cartan matrix, whose root of `q` is the
variable `T` and whose sign on the highest weight `μ` is `(-1) ^ 2ρ^∨(μ)`.  They are the data for
which the ribbon element acts on the irreducible module of highest weight `μ` by
`(-1) ^ 2ρ^∨(μ) q ^ (⟨μ, μ⟩ + 2 ⟨μ, ρ⟩)`, and no others with this form and this root have these
values: `FloerLinks.Webster.eq_datum_iff_forall_twist`.  Such data exist for every normalised
Cartan datum of finite type and every reduced word of the longest element:
`FloerLinks.Webster.nonempty_stData`.

See more: webster-knot-invariants-higher-rep p.75
Convention: the twist (-1)^(2ρ^∨(μ)) q^(⟨μ,μ⟩+2⟨μ,ρ⟩) of the source, for the coproduct whose first factor is the rightmost strand; the root of q is the variable of ℤ[T, T⁻¹], so q = T^D. -/
structure STData where
  /-- The image of the variable of the quantum group. -/
  q : ℤ[T;T⁻¹]ˣ
  /-- The data of the ribbon structure. -/
  datum : RibbonDatum (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q
  /-- The denominator is the determinant of the Cartan matrix. -/
  denom_eq : datum.denom = C.index
  /-- The form is that of the root system in units of `1 / D`. -/
  form_eq : ∀ x y : I → ℤ, datum.form x y = C.scaledWeightForm x y
  /-- The root of `q` is the variable. -/
  qRoot_eq : (datum.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1
  /-- The sign on a dominant weight `μ` is `(-1) ^ 2ρ^∨(μ)`. -/
  parity_eq : ∀ μ : I → ℕ, datum.parity (fun i => (μ i : ℤ)) = (twoRhoCheck C w μ : ZMod 2)
  /-- The word is a reduced word of the longest element. -/
  longest : C.IsLongestWord w

section Colours

variable {C hC hN}

/-- The vector `F_{i_r}^(m_r) ⋯ F_{i_1}^(m_1) v` for the sequence `i^μ`, in a module. -/
def lowVector (X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q)
    (μ : I → ℕ) (v : X.V) : X.V :=
  (extremalSequence C w fun i => (μ i : ℤ)).foldl
    (fun x e => X.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
      ℤ[T;T⁻¹] q e.1 e.2) x) v

variable (C hC hN q) in
/-- For each dominant weight `μ` the irreducible module `V_μ` over `ℤ[q^(1/D), q^(-1/D)]`, free
of finite rank and generated by a vector of weight `μ` killed by the `E_i` (it is Lusztig's
integral form of `V_μ`: `KhovanovStudies.WebsterClasses.exists_integralForm_equiv`), and the highest
weight vector of its dual module: the linear form that is `1` on the extremal vector
`F_{i_r}^(m_r) ⋯ F_{i_1}^(m_1) v` of the lowest weight and zero on the other weight spaces, for a
reduced word `w = i_1 ⋯ i_r` of the longest element of the Weyl group. The evaluation of the
dual module on `V_μ` is the one invariant pairing of `V_(μ*)` with `V_μ` that is `1` on these two
vectors: `KhovanovStudies.WebsterClasses.existsUnique_invariantPairing`.  Any two colourings differ by
exactly one isomorphism: `KhovanovStudies.WebsterClasses.existsUnique_colouringEquiv`.  For every datum
of finite type and every such word a colouring exists:
`FloerLinks.Webster.exists_stData_colouring`.

See more: webster-knot-invariants-higher-rep p.6
See more: webster-knot-invariants-higher-rep p.70
See more: webster-knot-invariants-higher-rep p.72
Convention: the dual of V_μ is identified with V_(μ*) by this vector, as L_μ does, so the vector alone is a datum; obj is any free cyclic highest weight module: for q = T^D of STData, the integral form, iso keeping vectors unique; w a reduced word of w₀; other q or words: defaults outside the domain. -/
structure Colouring where
  /-- The module of a colour. -/
  obj : (I → ℕ) → FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q
  /-- The highest weight vector. -/
  vec : ∀ μ, (obj μ).obj.V
  /-- The vector is not zero. -/
  vec_ne_zero : ∀ μ, vec μ ≠ 0
  /-- The vector has the weight `μ`. -/
  vec_mem : ∀ μ : I → ℕ, vec μ ∈ (obj μ).obj.weight fun i => (μ i : ℤ)
  /-- The divided powers of the `E_i` kill the vector. -/
  E_vec : ∀ (μ : I → ℕ) (i : I) (n : ℕ), n ≠ 0 →
    (obj μ).obj.ρ (RestrictedUq.E (ReductiveDatum.simplyConnected C hC hN).latticeDatum
      ℤ[T;T⁻¹] q i n) (vec μ) = 0
  /-- The vector generates the module. -/
  generated : ∀ μ, Function.Surjective fun a => (obj μ).obj.ρ a (vec μ)
  /-- The highest weight vector of the dual module. -/
  dualVec : ∀ μ, Module.Dual ℤ[T;T⁻¹] (obj μ).obj.V
  /-- It is `1` on the extremal vector of the lowest weight. -/
  dualVec_lowVector : ∀ μ, dualVec μ (lowVector w (obj μ).obj μ (vec μ)) = 1
  /-- It vanishes on the weight spaces other than that of the lowest weight. -/
  dualVec_eq_zero : ∀ (μ : I → ℕ) (x : I → ℤ), (x ≠ fun i => -(dualWeight C w μ i : ℤ)) →
    ∀ v ∈ (obj μ).obj.weight x, dualVec μ v = 0

variable {w} (col : Colouring C hC hN q w)

/-- The colour `μ` is minuscule: every weight of `V_μ` whose weight space is not zero lies in the
orbit of `μ` under the Weyl group. This holds exactly when the weights of this orbit take only the
values `-1`, `0` and `1` on the simple coroots (`FurtherNotions.Webster.isMinuscule_iff`).

See more: webster-knot-invariants-higher-rep p.84
Convention: the weights of V_μ are read off the integral module of the colouring, whose weight spaces vanish only where those of V_μ do. -/
def Colouring.IsMinuscule (μ : I → ℕ) : Prop :=
  ∀ x : I → ℤ, (col.obj μ).obj.weight x ≠ ⊥ → ∃ g ∈ C.weylGroup, g (fun i => (μ i : ℤ)) = x

/-- The highest weight vector at an end: that of the colour where the strand runs upward and that
of the dual module where it runs downward. -/
def Colouring.signedVec : (e : (I → ℕ) × Bool) →
    (RibbonDiagramB.signedObj (signed col.obj e)).obj.V
  | (μ, true) => col.vec μ
  | (μ, false) => col.dualVec μ

/-- The operators `F_i` of a list of labels applied in turn, the first label first. -/
def applyF (X : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q) (L : List I)
    (v : X.V) : X.V :=
  L.foldl (fun x i => X.ρ (RestrictedUq.F (ReductiveDatum.simplyConnected C hC hN).latticeDatum
    ℤ[T;T⁻¹] q i 1) x) v

/-- The vector of a list of ends, listed from the right, each with the labels of the black
strands on its right up to the next end: the highest weight vector of the first end tensored
with the vector of the others, to which the `F_i` of its labels are applied. -/
def listVec : (L : List (((I → ℕ) × Bool) × List I)) →
    (RibbonDiagramB.obj (listRow (L.map fun e : ((I → ℕ) × Bool) × List I => signed col.obj e.1))).obj.V
  | [] => (1 : ℤ[T;T⁻¹])
  | [a] => applyF (RibbonDiagramB.obj (FreeMonoidalCategory.of (signed col.obj a.1))).obj a.2
      (col.signedVec a.1)
  | a :: b :: L =>
    applyF (RibbonDiagramB.obj ((FreeMonoidalCategory.of (signed col.obj a.1)).tensor
        (listRow ((b :: L).map fun e : ((I → ℕ) × Bool) × List I => signed col.obj e.1)))).obj a.2
      (col.signedVec a.1 ⊗ₜ[ℤ[T;T⁻¹]] (listVec (b :: L) :
        (RibbonDiagramB.obj (listRow ((b :: L).map fun e : ((I → ℕ) × Bool) × List I => signed col.obj e.1))).obj.V))

/-- The number of black strands on the left of the `m`-th red strand, and all of them past the
last red strand. -/
def kappaOrCard {n : ℕ} {ls : Fin n → I → ℕ} {ν : Multiset I} (t : StendhalTriple ls ν)
    (m : ℕ) : ℕ :=
  if h : m < n then t.kappa ⟨m, h⟩ else Multiset.card ν

/-- The labels of the black strands between the `m`-th red strand and the next, from left to
right. -/
def blacksAfter {n : ℕ} {ls : Fin n → I → ℕ} {ν : Multiset I} (t : StendhalTriple ls ν)
    (m : ℕ) : List I :=
  ((List.ofFn t.seq.1).drop (kappaOrCard t m)).take (kappaOrCard t (m + 1) - kappaOrCard t m)

variable {n : ℕ} (r : Fin n → (I → ℕ) × Bool)

/-- The ends of a row from right to left, each with the labels of the black strands on its
right. -/
def endsOf {ν : Multiset I} (t : StendhalTriple (labels C w r) ν) :
    List (((I → ℕ) × Bool) × List I) :=
  List.ofFn fun a : Fin n => (r a.rev, blacksAfter t a.rev)

omit [DecidableEq I] in
/-- The ends of a row are those of the triple. -/
theorem map_endsOf {ν : Multiset I} (t : StendhalTriple (labels C w r) ν) :
    (endsOf r t).map (fun e : ((I → ℕ) × Bool) × List I => signed col.obj e.1) = rowList col.obj r := by
  rw [endsOf, List.map_ofFn]
  rfl

/-- The vector in the tensor product of a row that is the class of the projective module of a
Stendhal triple: the highest weight vectors of the ends are tensored from the left end on, and
after each of them the operators `F_i` of the black strands up to the next end are applied to
the product so far; it is zero when a black strand is on the left of all the red ones. The vectors
are the one family with the source's rules for one more red strand and for one more black strand
(`FoamCat.Webster.eq_projectiveVector_iff`). With the last end as the last factor the quantum group
acts through the coproduct of the source, and the rule for a red strand is that of the source to the
letter (`FoamCat.Webster.exists_lastFactor_projectiveVector`).

See more: webster-knot-invariants-higher-rep p.47
Convention: the module of the rightmost end is the first tensor factor, as in the category of ribbon graphs, whose coproduct is the opposite of the source's. -/
def projectiveVector {ν : Multiset I} (t : StendhalTriple (labels C w r) ν) :
    (RibbonDiagramB.obj (rowObj col.obj r)).obj.V :=
  if kappaOrCard t 0 = 0 then
    (eqToHom (congrArg (fun L => RibbonDiagramB.obj (listRow L)) (map_endsOf col r t))).hom.1
      (listVec col (endsOf r t))
  else 0

end Colours

section Invariants

variable {C hC hN w} {S : STData C hC hN w} (col : Colouring C hC hN S.q w) {n m : ℕ}
  {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}

/-- The completed module of a row: the tensor product of the modules of its ends, with scalars
extended from the Laurent polynomials in `T` to the Laurent series in `T⁻¹`, among which the objects
of `𝒱` have their classes. These are the classes of the source
(`FurtherNotions.WebsterClass.isClass_iff_eq_classOf`). It is the Grothendieck group of the graded
projective modules over the blocks of `T^λ`, with scalars extended to the series
(`FurtherNotions.WebsterClass.existsUnique_lift`).

See more: webster-knot-invariants-higher-rep p.6
See more: webster-knot-invariants-higher-rep p.33
See more: webster-knot-invariants-higher-rep p.84
See more: webster-knot-invariants-higher-rep p.47
Convention: with q = T^(-D) this is p.6's V_λ ⊗ Z((q)), q^(1/D) adjoined, for the row read from the right: the quantum group at T^D with LusztigRep's coproduct is p.6's at T^(-D), up to isomorphism. In p.6's shift (A(i)) = q^i (A), used for classes, q is T^D: by p.33 the two uses of q are inverse. -/
def Completion {n : ℕ} (r : Fin n → (I → ℕ) × Bool) : ModuleCat.{0} QSeries :=
  ModuleCat.of QSeries (QSeries ⊗[ℤ[T;T⁻¹]] (RibbonDiagramB.obj (rowObj col.obj r)).obj.V)

/-- The linear map that the graphical calculus of the ribbon category of the quantum group, for
the ribbon element of Snyder and Tingley, gives to a diagram. -/
def rtHom (T : Diagram r s) :
    (RibbonDiagramB.obj (rowObj col.obj r)).obj.V →ₗ[ℤ[T;T⁻¹]]
      (RibbonDiagramB.obj (rowObj col.obj s)).obj.V :=
  let L := S.datum.laurentRibbon S.qRoot_eq
  letI : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :=
    L.braided
  ((TensorCat.RibbonStructure.mk L.twist L.isRibbon).tangleCalculus.map
    (T.tangleClass col.obj)).hom.1

/-- The Reshetikhin–Turaev map of the tangle that a diagram draws, for the ribbon element of
Snyder and Tingley, with scalars extended to the Laurent series. A stack gives the composite of the
maps (`FloerLinks.Webster.rtMap_append`), a crossing the braiding
(`FloerLinks.Webster.rtHom_positive_eq`), and cups and caps the maps of the duality
(`FloerLinks.Webster.rtHom_cup`, `FloerLinks.Webster.rtHom_cap`). No choice is involved: every
braiding with the values of the `R`-matrix on highest weight vectors and every ribbon twist with the
values of the ribbon element give this map (`FurtherNotions.Webster.eq_rtMap_iff`).

See more: webster-knot-invariants-higher-rep p.83
Convention: the map of the graphical calculus of coloured ribbon graphs on the class of the diagram, whose rows are turned by half a turn about the vertical axis; the completion is in q^(-1/D), as QSeries, where the classes of complexes in C↑ lie. -/
def rtMap (T : Diagram r s) : Completion col r →ₗ[QSeries] Completion col s :=
  LinearMap.baseChange QSeries (rtHom col T)

/-- The quantum-invariant side of Webster's Proposition 8.1: the invariant of the link that a
diagram between empty rows draws, for the ribbon element of Snyder and Tingley, as a Laurent
series, the scalar by which its Reshetikhin–Turaev map multiplies. No other series multiplies in
this way (`FurtherNotions.Webster.eq_linkInvariant_iff`). For a circle whose left end runs upward it is
the trace of the inverse of the pivotal operator (`FurtherTheory.Webster.linkInvariant_circle`). It
belongs to the coloured framed link alone: diagrams of isotopic ones have the same invariant,
whatever the modules of the colours, the data of the ribbon element and the reduced word are
(`FoamCat.Webster.linkInvariant_eq_of_isotopic`).

See more: webster-knot-invariants-higher-rep p.84
Convention: a Laurent polynomial in q^(1/D), read as a series in q^(-1/D). -/
def linkInvariant {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s) : QSeries :=
  algebraMap ℤ[T;T⁻¹] QSeries (rtHom col L (1 : ℤ[T;T⁻¹]))

end Invariants


section Unit

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ)
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} (ls : Fin l → I → ℕ)

instance instHasZeroObjectMod (ν : Multiset I) : Limits.HasZeroObject (Mod C Q D ls ν) :=
  ⟨⟨⟨GradedModuleCatB.zeroObj (grading C Q D ls ν),
      haveI : Finite (RestrictScalars k (TensorProductAlgebra Q ls ν)
          (GradedModuleCatB.zeroObj (grading C Q D ls ν))) := inferInstanceAs (Finite PUnit)
      Module.Finite.of_finite⟩,
    Limits.IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
      GradedModuleCatB.isZero_zeroObj⟩⟩

omit [Fintype I] [DecidableEq I] in
/-- The blocks are finite-dimensional, so their regular modules are in the category. -/
theorem isFiniteDimensional_regular (ν : Multiset I) :
    GradedModuleCatB.isFiniteDimensional k (grading C Q D ls ν)
      (GradedModuleCatB.regular (grading C Q D ls ν)) := by
  have : Module.Finite k (TensorProductAlgebra Q ls ν) :=
    TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  exact Module.Finite.equiv (
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun (r : k) (x : TensorProductAlgebra Q ls ν) => Algebra.smul_def r x } :
      TensorProductAlgebra Q ls ν ≃ₗ[k] RestrictScalars k (TensorProductAlgebra Q ls ν)
        (GradedModuleCatB.regular (grading C Q D ls ν)))

/-- The object `k` of the category of the empty sequence of red strands: the regular module of
each block in cohomological degree `0`. The algebra of the block without black strands is `k`,
those of the other blocks are zero.

Convention: for the empty sequence only; k in internal degree 0 and cohomological degree 0. -/
def unitObject (ls : Fin 0 → I → ℕ) : Cat C Q D ls := fun ν =>
  (scaledQuasiIso C Q D ls ν).Q.obj
    ⟨(HomologicalComplex.single (Mod C Q D ls ν) (ComplexShape.up ℤ) 0).obj
      ⟨GradedModuleCatB.regular (grading C Q D ls ν), isFiniteDimensional_regular C Q D ls ν⟩,
      by
        obtain ⟨S, hS⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _
          (GradedModuleCatB.regular (grading C Q D ls ν))
          (isFiniteDimensional_regular C Q D ls ν)
        obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ n ∈ S, B ≤ n := S.bddBelow
        refine ⟨B - 1, 1, fun i j hij => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_⟩
        by_cases hi : i = 0
        · subst hi
          have hj : j ≤ B - 1 := by omega
          let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
            (⟨GradedModuleCatB.regular (grading C Q D ls ν), isFiniteDimensional_regular C Q D ls ν⟩ :
              Mod C Q D ls ν)
          have hy := e.hom.hom.2 j x hx
          have h0 : e.hom.hom.1 x = 0 := by
            rw [← hS (e.hom.hom.1 x)]
            refine Finset.sum_eq_zero fun n hn => GradedModule.component_of_mem_ne _ hy ?_
            have := hB n hn
            omega
          have h1 : (e.hom ≫ e.inv).hom.1 x = 0 :=
            (congrArg e.inv.hom.1 h0).trans (map_zero _)
          rw [e.hom_inv_id] at h1
          exact h1
        · have hz : 𝟙 (((HomologicalComplex.single (Mod C Q D ls ν) (ComplexShape.up ℤ) 0).obj
              ⟨GradedModuleCatB.regular (grading C Q D ls ν),
                isFiniteDimensional_regular C Q D ls ν⟩).X i) = 0 :=
            (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _
          have h1 := congrArg (fun f => f.hom.1 x) hz
          exact h1⟩

/-- The triple without black strands of the empty sequence of red strands. -/
def emptyTriple (ls : Fin 0 → I → ℕ) : StendhalTriple ls 0 where
  seq := seqOfList [] rfl
  kappa := ⟨fun a => a.elim0, fun a => a.elim0⟩

/-- The part of internal degree `j` of the cohomology in degree `i` of the image of `k` under a
functor to the category of the empty sequence, read in the block without black strands, whose
algebra is `k`. -/
def cohomologyOfUnit {ls ls' : Fin 0 → I → ℕ} (Φ : Cat C Q D ls ⥤ Cat C Q D ls') (i j : ℤ) :
    ModuleCat.{max u v} k :=
  (cohomology C Q D ls' (emptyTriple ls') i j).obj (Φ.obj (unitObject C Q D ls) 0)

/-- A vector space for each pair of integers, as a functor from the discrete category of these
pairs. -/
def BigradedSpace (k : Type v) [Field k] : Type _ :=
  Discrete (ℤ × ℤ) ⥤ ModuleCat.{u} k

/-- A bigraded space is applied to a proof and two degrees. The proof is not used: for the homology
of a link it is the evidence that the diagram has a functor. -/
instance BigradedSpace.instCoeFun : CoeFun (BigradedSpace.{u} k)
    fun _ => ∀ {P : Prop}, P → ℤ → ℤ → ModuleCat.{u} k where
  coe H := fun {_} _ i j => H.obj ⟨i, j⟩

/-- The bigraded homology of a link, for a diagram `L` of it between empty rows: the spaces
`H^(i,j)` that are, for every functor `Φ(L)` of the diagram, the part of internal degree `j` of the
cohomology in degree `i` of the complex `Φ(L)(k)`. They depend on `L` alone. Such spaces exist
because the functors of a diagram are isomorphic. For a simple Lie algebra every diagram has a
functor, by the first claim of `FoamCat.Webster.webster_categorification_proved`, so the spaces
exist and are unique up to isomorphism (`FoamCat.Webster.exists_linkHomology_iso`), and isotopic
links have the same ones (`FoamCat.Webster.nonempty_linkHomology_iso_of_isotopic`). Every functor of
the diagram gives these spaces, by `FoamCat.Webster.nonempty_linkHomology_iso`.

See more: webster-knot-invariants-higher-rep p.84
See more: webster-knot-invariants-higher-rep p.83
See more: webster-knot-invariants-higher-rep p.70
Convention: Φ(L) is any functor that p.83's recipe makes from L; one exists in finite type and all are isomorphic, so L gives the spaces; only H^i(Φ(L)(k))_j of Theorem 8.2, its claims left to statements; degrees in units of 1/D, D = det C; infinite type, other D, w: defaults, L may lack a functor. -/
def linkHomology [NeZero D] {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s) :
    BigradedSpace.{max u v} k :=
  have h : ∃ H : Discrete (ℤ × ℤ) ⥤ ModuleCat.{max u v} k, ∀ Φ, IsDiagramFunctor C D Q w L Φ →
      ∀ i j, Nonempty (H.obj ⟨i, j⟩ ≅ cohomologyOfUnit C Q D Φ i j) := by
    by_cases hL : ∃ Φ, IsDiagramFunctor C D Q w L Φ
    · obtain ⟨Φ, hΦ⟩ := hL
      exact ⟨Discrete.functor fun p => cohomologyOfUnit C Q D Φ p.1 p.2, fun Ψ hΨ i j =>
        (KhovanovStudies.WebsterDiagram.nonempty_iso_of_isDiagramFunctor hΦ hΨ).map fun e =>
          (cohomology C Q D _ _ _ _).mapIso ((Pi.eval _ 0).mapIso (e.app _))⟩
    · exact ⟨(Functor.const _).obj (.of k PUnit), fun Φ hΦ => absurd ⟨Φ, hΦ⟩ hL⟩
  h.choose

/-- Every functor of a diagram gives the homology of the link. -/
theorem nonempty_linkHomology_iso [NeZero D] {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s)
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)} (hΦ : IsDiagramFunctor C D Q w L Φ)
    (i j : ℤ) :
    Nonempty ((linkHomology C w Q D L).obj ⟨i, j⟩ ≅ cohomologyOfUnit C Q D Φ i j) :=
  Exists.choose_spec (p := fun H : Discrete (ℤ × ℤ) ⥤ ModuleCat.{max u v} k =>
    ∀ Φ, IsDiagramFunctor C D Q w L Φ →
      ∀ i j, Nonempty (H.obj ⟨i, j⟩ ≅ cohomologyOfUnit C Q D Φ i j)) _ Φ hΦ i j

end Unit

section Euler

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ)
  {l : ℕ} (ls : Fin l → I → ℕ) {ν : Multiset I}

/-- The map `x ↦ e(s) x e(t)`. -/
def cutMap (s t : StendhalTriple ls ν) :
    TensorProductAlgebra Q ls ν →ₗ[k] TensorProductAlgebra Q ls ν where
  toFun x := TensorProductAlgebra.idem Q ls s * x * TensorProductAlgebra.idem Q ls t
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' a x := by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

/-- The graded dimension of `e(s) T^λ e(t)`: its coefficient of `q^(-j/D)` is the dimension of
the degree `j`.

Convention: degrees in units of 1/D; by the shift convention of the source a vector of degree j/D counts as q^(-j/D). -/
def gram (s t : StendhalTriple ls ν) : QSeries :=
  ∑ᶠ j : ℤ, QSeries.single j
    (Module.finrank k ((grading C Q D ls ν j).map (cutMap Q ls s t)) : ℤ)

variable [Fact (IsParameterPolynomials C Q)]

/-- The Euler characteristic of the degree `j` part of `e(s) X`: the sum over `i` of `(-1) ^ i`
times the dimension of `(e(s) H^i(X))_j`.

Convention: internal degrees in units of 1/D; for an object of 𝒱 only finitely many i contribute, and the sum is 0 if infinitely many would. -/
def eulerCoeff (s : StendhalTriple ls ν) (X : ScaledDerivedCategory C Q D ls ν) (j : ℤ) : ℤ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k ((cohomology C Q D ls s i j).obj X) : ℤ)

/-- The numbers `f i`, as coefficients of the powers `q^(-i/N)`, and the numbers `g j`, as
coefficients of the powers `q^(-j/M)`, are those of the same series: they agree at equal exponents,
and each vanishes at the exponents that are no multiples of the other unit. -/
def IsSameSeries (N M : ℤ) (f g : ℤ → ℤ) : Prop :=
  (∀ i j, i * M = j * N → f i = g j) ∧ (∀ i, ¬N ∣ i * M → f i = 0) ∧ ∀ j, ¬M ∣ j * N → g j = 0

variable {C hC hN w} {S : STData C hC hN w} {n : ℕ} {r : Fin n → (I → ℕ) × Bool}
  (col : Colouring C hC hN S.q w)

/-- The element `x` of the completed tensor product is the class of the object `X`: it is a
combination of the vectors of finitely many triples with Laurent series as coefficients, such that
the same combination of the graded dimensions of the projectives `T^λ e(t)` is, cut by each `e(s)`,
the graded Euler characteristic of `X`. The exponents of the series are multiples of `1 / det C`,
the degrees of `X` multiples of `1 / D`; they are compared as rational numbers.

Convention: K₀ is read through Theorem 4.38: the class of the projective of t is projectiveVector t (0 where e(t) is 0) and the e(s) give the Euler form, which determines x; series in q^(-1/det C), as Completion; w as in Colouring; degrees in (1/D)ℤ: D = 1 on p.33, det C on p.84, any D > 0 here. 

The source finds the class by a resolution: `X` is represented by a complex in `C↑` of graded
projective modules, and the classes of its terms in the Grothendieck group, taken in the tensor
product by Theorem 4.38, are added with alternating signs. If `D` divides `det C`, as in the source,
this element and no other is the class of `X`, whatever the complex:
`FurtherNotions.WebsterClass.isClass_iff_eq_complexClass`,
`FurtherNotions.WebsterClass.isClass_iff_eq_classOf`. For other `D` an object has at most one class, and
one exactly when its Euler characteristics have no exponents outside `(1 / det C) ℤ`:
`FurtherNotions.WebsterClass.exists_isClass_iff`.

See more: webster-knot-invariants-higher-rep p.33
See more: webster-knot-invariants-higher-rep p.47
See more: webster-knot-invariants-higher-rep p.84 -/
def IsClass (X : Cat C Q D (labels C w r)) (x : Completion col r) : Prop :=
  ∃ a : ∀ ν : Multiset I, StendhalTriple (labels C w r) ν → QSeries,
    {ν | ∃ t, a ν t ≠ 0}.Finite ∧
    (∀ (ν : Multiset I) (s : StendhalTriple (labels C w r) ν),
      IsSameSeries C.index D
        (QSeries.coeff (∑ᶠ t, a ν t * gram C Q C.index.natAbs (labels C w r) s t))
        (eulerCoeff C Q D (labels C w r) s (X ν))) ∧
    x = ∑ᶠ ν, ∑ᶠ t, (a ν t ⊗ₜ[ℤ[T;T⁻¹]] projectiveVector col r t : Completion col r)

end Euler

end FoamCat.Webster
