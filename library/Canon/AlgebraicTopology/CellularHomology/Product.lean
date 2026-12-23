import Canon.Algebra.Homology.Kunneth
import Canon.AlgebraicTopology.CharacteristicClass.Chern
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.CWComplex.Classical.Basic

open CategoryTheory Opposite Bundle TopPair
open scoped MonoidalCategory TensorProduct

local notation:max "ℂ^" n:max => EuclideanSpace ℂ (Fin n)

universe u

noncomputable section

namespace Cube

/-- An *orientation* of the cube `Iⁿ` (of `ℝⁿ`): an equivalence class of ordered bases of `ℝⁿ`,
two bases being identified when the change-of-basis map has positive determinant (the
relation `b.orientation = b'.orientation`, i.e. `0 < b.det b'`). Topologically a generator of
`Hₙ(Iⁿ, ∂Iⁿ)`, fixed by the vertex order of an embedded `Δⁿ`. For `n = 0` there is exactly one
class (the empty basis): the canonical orientation of a point.
See more: Friedl, Algebraic Topology I–VI, §6.10, first definition and Remark (2).
Catalogue: ht-def-orientation-of-a-cell. -/
def Orientation (n : ℕ) : Type :=
  Quotient (Setoid.ker fun b : Module.Basis (Fin n) ℝ (Fin n → ℝ) => b.orientation)

/-- The *standard orientation* of `Iⁿ`, the class of the ordered basis `e₁, …, eₙ` of the
coordinates `t₁, …, tₙ`; for `n = 0` it is the unique orientation.
See more: Friedl, Algebraic Topology I–VI, §6.10, first definition and Remark (2).
Catalogue: ht-def-orientation-of-a-cell. -/
def Orientation.standard (n : ℕ) : Orientation n :=
  Quotient.mk _ (Pi.basisFun ℝ (Fin n))

/-- The orientation of `Iⁿ` *determined by* an ordered basis `b` of `ℝⁿ`: its class.
See more: Friedl, Algebraic Topology I–VI, §6.10, first definition and Remark (2).
Catalogue: ht-def-orientation-of-a-cell. -/
def Orientation.mk {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) : Orientation n :=
  Quotient.mk _ b

/-- The *opposite orientation* `-o` of `Iⁿ`: the class of a representing basis with its first
vector negated (well defined: both classes are scaled by the same unit). For `n ≥ 1` it is the
other of the two orientations; for `n = 0` there is only one orientation and `-o = o`.
See more: Friedl, Algebraic Topology I–VI, §6.10, Remark (1) (opposite) and Lemma 6.42 (concatenated
bases); Gallier, Notes on Convex Sets, Polytopes, Polyhedra, arXiv:0805.0292.
Catalogue: ht-def-orientation-of-a-cell. -/
instance Orientation.instNeg (n : ℕ) : Neg (Orientation n) where
  neg := Quotient.map (fun b => b.unitsSMul fun k => if (k : ℕ) = 0 then -1 else 1) (by
    intro b₁ b₂ hb
    change b₁.orientation = b₂.orientation at hb
    change (b₁.unitsSMul _).orientation = (b₂.unitsSMul _).orientation
    rw [Module.Basis.orientation_unitsSMul, Module.Basis.orientation_unitsSMul, hb])

/-- The comparison with Mathlib's `Orientation ℝ (Fin n → ℝ) (Fin n)` (rays of top alternating
forms): the class of an ordered basis `b` goes to `b.orientation` (well defined by construction).
See more: Friedl, Algebraic Topology I–VI, §6.10, first definition and Remark (2); Nicolaescu,
Lectures on the Geometry of Manifolds.
Catalogue: ht-def-orientation-of-a-cell. -/
def Orientation.toOrientation {n : ℕ} :
    Orientation n → _root_.Orientation ℝ (Fin n → ℝ) (Fin n) :=
  Quotient.lift (fun b => b.orientation) fun _ _ h => h

/-- The ordered basis of `ℝⁱ⁺ʲ = ℝⁱ × ℝʲ` (the cube `Iⁱ × Iʲ = Iⁱ⁺ʲ`, coordinates of `Iⁱ` first)
consisting of the ordered basis `b` of `ℝⁱ` followed by the ordered basis `c` of `ℝʲ`.
See more: Friedl, Algebraic Topology I–VI, §6.10, Remark (1) (opposite) and Lemma 6.42 (concatenated
bases); Gallier, Notes on Convex Sets, Polytopes, Polyhedra, arXiv:0805.0292.
Catalogue: ht-not-orientation-convention-for-a-product-of-cubes. -/
def basisAppend {i j : ℕ} (b : Module.Basis (Fin i) ℝ (Fin i → ℝ))
    (c : Module.Basis (Fin j) ℝ (Fin j → ℝ)) : Module.Basis (Fin (i + j)) ℝ (Fin (i + j) → ℝ) :=
  ((b.prod c).reindex finSumFinEquiv).map
    ((LinearEquiv.sumArrowLequivProdArrow (Fin i) (Fin j) ℝ ℝ).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm))

/-- The *product orientation* of `Iⁱ × Iʲ = Iⁱ⁺ʲ`: the class of an ordered basis of `Iⁱ` followed
by an ordered basis of `Iʲ` (well defined: `det` of the concatenation is the product of the
`det`s). Reversing either factor reverses the product; only the order of the factors matters.
See more: Friedl, Algebraic Topology I–VI, §6.10, Remark (1) (opposite) and Lemma 6.42 (concatenated
bases); Gallier, Notes on Convex Sets, Polytopes, Polyhedra, arXiv:0805.0292.
Catalogue: ht-not-orientation-convention-for-a-product-of-cubes. -/
def Orientation.prod {i j : ℕ} : Orientation i → Orientation j → Orientation (i + j) :=
  Quotient.map₂ basisAppend (by
    have key : ∀ (b b' : Module.Basis (Fin i) ℝ (Fin i → ℝ))
        (c c' : Module.Basis (Fin j) ℝ (Fin j → ℝ)),
        (basisAppend b c).det (basisAppend b' c') = b.det b' * c.det c' := by
      intro b b' c c'
      have h : ⇑(b'.prod c') = LinearMap.prodMap (b.equiv b' (Equiv.refl _)).toLinearMap
          (c.equiv c' (Equiv.refl _)).toLinearMap ∘ ⇑(b.prod c) := by
        funext k
        cases k <;> simp only [Module.Basis.prod_apply, LinearMap.coe_inl, LinearMap.coe_inr,
          Sum.elim_inl, Sum.elim_inr, Function.comp_apply, LinearMap.prodMap_apply,
          LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, map_zero]
      have h' : ∀ f, f = ⇑(b'.prod c') → (b.prod c).det f = b.det b' * c.det c' := by
        rintro f rfl
        rw [h, Module.Basis.det_comp, Module.Basis.det_self, mul_one, LinearMap.det_prodMap,
          Module.Basis.det_basis, Module.Basis.det_basis]
      rw [basisAppend, basisAppend, Module.Basis.det_map, Module.Basis.det_reindex]
      exact h' _ (funext fun k => by
        simp only [Function.comp_apply, Module.Basis.map_apply, Module.Basis.reindex_apply,
          Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply])
    intro b₁ b₂ hb c₁ c₂ hc
    change b₁.orientation = b₂.orientation at hb
    change c₁.orientation = c₂.orientation at hc
    change (basisAppend b₁ c₁).orientation = (basisAppend b₂ c₂).orientation
    rw [Module.Basis.orientation_eq_iff_det_pos] at hb hc ⊢
    rw [key]
    exact mul_pos hb hc)

/-- The *oriented volume `n`-form* on `Iⁿ` in Milnor–Stasheff's sign convention (a sign
`(-1)^{mn}` whenever objects of dimensions `m`, `n` are permuted):
`(-1)^{n(n+1)/2} dt₁ ∧ ⋯ ∧ dtₙ`, where `dt₁ ∧ ⋯ ∧ dtₙ` is the determinant in the coordinates.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.2.56.
Catalogue: ht-not-sign-convention-for-the-oriented-volume-form-on-the-standard. -/
def orientedVolumeForm (n : ℕ) : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ :=
  ((-1 : ℝ) ^ (n * (n + 1) / 2)) • (Pi.basisFun ℝ (Fin n)).det

end Cube

namespace Topology.CWComplex

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (C : Set X) (D : Set Y)
  [CWComplex C] [CWComplex D]

/-- An *orientation of the cell* `eⁿ_α`: an orientation of the cube domain `[-1, 1]ⁿ` of its
characteristic map `Φ_α`, whose image under `Φ_α*` is the generator of the `ℤ` summand of
`Hₙ(Xⁿ, Xⁿ⁻¹)` for `eⁿ_α`. A `0`-cell has exactly one (canonical) orientation.
See more: Friedl, Algebraic Topology I–VI, §6.10, first definition and Remark (2); Nicolaescu,
Lectures on the Geometry of Manifolds.
Catalogue: ht-def-orientation-of-a-cell. -/
def CellOrientation {n : ℕ} (_e : RelCWComplex.cell C n) : Type := Cube.Orientation n

/-- The `n`-cells `e^p_α × e^q_β` (`p + q = n`) of the product cell structure on `C × D`, oriented
by `Cube.Orientation.prod`.
See more: Friedl, Algebraic Topology I–VI, §58.2, Proposition 58.5 and its proof; May, A Concise
Course in Algebraic Topology; Malkiewich, Spectra and stable homotopy theory, Proposition 1.1.9.
Catalogue: ht-con-cross-product. -/
abbrev ProdCell (n : ℕ) : Type _ :=
  Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, RelCWComplex.cell C pq.1.1 × RelCWComplex.cell D pq.1.2

/-- The *cellular cross product of chains*, `Cᵢ(X; R) × Cⱼ(Y; R) → Cᵢ₊ⱼ(X × Y; R)`, bilinear,
on the bases of oriented cells `e_α × e_β = e_{α×β}` (product orientation), without sign.
See more: Friedl, Algebraic Topology I–VI, §58.2, Proposition 58.5 and its proof; May, A Concise
Course in Algebraic Topology; Malkiewich, Spectra and stable homotopy theory, Proposition 1.1.9.
Catalogue: ht-con-cross-product. -/
def cellularChainCross (R : Type*) [CommRing R] (i j : ℕ) :
    (RelCWComplex.cell C i →₀ R) →ₗ[R] (RelCWComplex.cell D j →₀ R) →ₗ[R]
      (ProdCell C D (i + j) →₀ R) :=
  TensorProduct.curry (Finsupp.lmapDomain R R (fun ab => (⟨⟨(i, j), rfl⟩, ab⟩ : ProdCell C D _))
    ∘ₗ (finsuppTensorFinsupp' R _ _).toLinearMap)

/-- The *cellular cross product of cochains* `φ × ψ ∈ C^{k+ℓ}(X × Y; R)` for `φ ∈ Cᵏ(X; R)`,
`ψ ∈ C^ℓ(Y; R)` (functions on cells): `(φ × ψ)(eᵏ_α × e^ℓ_β) = φ(eᵏ_α) ψ(e^ℓ_β)`, and `0` on the
`(k + ℓ)`-cells `e^m_α × e^n_β` with `(m, n) ≠ (k, ℓ)`.
See more: Rognes, Lecture Notes on Algebraic Topology II.
Catalogue: ht-def-cross-product-cellular-cohomology. -/
def cellularCochainCross {R : Type*} [Ring R] {k l : ℕ} (φ : RelCWComplex.cell C k → R)
    (ψ : RelCWComplex.cell D l → R) : ProdCell C D (k + l) → R := fun e =>
  if h : e.1.1.1 = k ∧ e.1.1.2 = l then
    φ (cast (congrArg (RelCWComplex.cell C) h.1) e.2.1) *
      ψ (cast (congrArg (RelCWComplex.cell D) h.2) e.2.2)
  else 0

/-- The cellular cochain *dual to the cell* `eⁱ`: `1` on `eⁱ`, `0` on every other `i`-cell. With
`R = ℤ/2` and `eⁱ ⊂ Pⁿ⁻¹ ⊂ SO(n)` this is `βᵢ`, a cocycle there since the cellular boundary maps
of `SO(n)` vanish mod `2`.
Original citation: Hatcher, Algebraic Topology, §3.D.
See more: Møller, From singular chains to Alexander Duality, 4.34.
Catalogue: ht-con-dual-cellular-cochain-i-to-the-cell-ei-in-so-n. -/
def cellDualCochain (R : Type*) [Zero R] [One R] {i : ℕ} (e : RelCWComplex.cell C i) :
    RelCWComplex.cell C i → R := by
  classical exact Pi.single e 1

end Topology.CWComplex

namespace Bundle

/-- When `c`
carries Milnor–Stasheff's sign (`c₁` of the tautological bundle on `ℂP¹` is the negative of the
generator dual to the hyperplane), this is *May's convention* `cᵢ^May`, in which `c₁^May(γ¹)` of the
canonical line bundle is the canonical generator of `H²(Pⁿ(ℂ); ℤ)` (as in May's text), and
`chernClass` itself is the algebraic-geometry convention (`c₁` of the dual of `γ¹` the canonical
generator).
See more: May, A Concise Course in Algebraic Topology, §7, Remark, unnumbered (p. 199).
Catalogue: ht-not-sign-convention-inconsistency-for-the-first-chern-class. -/
def ChernClasses.chernClassMay {T : OrdinaryCohomologyWithCup.{0} ℤ} (c : ChernClasses T)
    (i n : ℕ) {B : Type} [TopologicalSpace B] (E : B → Type) [∀ b, AddCommGroup (E b)]
    [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace ℂ^n E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle ℂ^n E] [VectorBundle ℂ ℂ^n E] :
    (incl.op ⋙ T.A ((2 * i : ℕ) : ℤ)).obj (op (TopCat.of B)) :=
  ((-1 : ℤ) ^ i) • c.chernClass i n E

end Bundle
