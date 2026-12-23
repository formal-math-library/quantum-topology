import Canon.AlgebraicTopology.Spectrum.Orthogonal.Inverted
import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration
import Canon.AlgebraicTopology.Spectrum.Symmetric.HomotopyGroups
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation

open CategoryTheory Limits OnePoint
open scoped InnerProductSpace Matrix TensorProduct

noncomputable section

universe u

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

open scoped Classical in
/-- The configuration with the span of `u` at the label `v` and the zero subspace at every other
label. -/
def OrthogonalConfiguration.single {n : ℕ} (u : U) (v : Fin n → ℝ) :
    OrthogonalConfiguration U (OnePoint (Fin n → ℝ)) ∞ where
  space k := if k = v then ℂ ∙ u else ⊥
  space_basepoint := if_neg (infty_ne_coe v)
  pairwise_isOrtho a b hab := by
    dsimp only
    split_ifs with ha hb
    · exact absurd (ha.trans hb.symm) hab
    all_goals first | exact Submodule.isOrtho_bot_left | exact Submodule.isOrtho_bot_right
  finiteDimensional_iSup := Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ u)
    (iSup_le fun k => by split_ifs; exacts [le_rfl, bot_le])

namespace ConnectiveKTheory

/-- The multiplication `Sym(ℂⁿ) ⊗ Sym(ℂᵐ) → Sym(ℂⁿ⁺ᵐ)`. The variables of the first factor become the
first `n` variables, those of the second factor the last `m`. -/
def symAppend (n m : ℕ) :
    SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n)) ⊗[ℂ] SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin m))
      →ₐ[ℂ] SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin (n + m))) :=
  Algebra.TensorProduct.productMap
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ _ ∘ₗ
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.constr ℂ
        fun i => EuclideanSpace.single (Fin.castAdd m i) 1))
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ _ ∘ₗ
      (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.constr ℂ
        fun j => EuclideanSpace.single (Fin.natAdd n j) 1))

/-- The algebra map `Sym(ℂⁿ) → Sym(ℂⁿ)` that a real matrix `A` gives on `ℂⁿ`. -/
def symMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n)) →ₐ[ℂ]
      SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n)) :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ _ ∘ₗ
    Matrix.toEuclideanLin (A.map fun r : ℝ => (r : ℂ)))

end ConnectiveKTheory

/-- Connective complex K-theory as an orthogonal ring spectrum. The points of its `n`-th space are
the configurations of pairwise orthogonal subspaces of `Sym(ℂⁿ)` with labels in the sphere `Sⁿ`. -/
structure ConnectiveKTheory extends OrthogonalRingSpectrum.{0} where
  Sym : ℕ → Type
  [normedAddCommGroup : ∀ n, NormedAddCommGroup (Sym n)]
  [innerProductSpace : ∀ n, InnerProductSpace ℂ (Sym n)]
  symEquiv : ∀ n, SymmetricAlgebra ℂ (EuclideanSpace ℂ (Fin n)) ≃ₗ[ℂ] Sym n
  form : ∀ n, SymmetricAlgebra.HermitianForm (EuclideanSpace ℂ (Fin n))
  inner_symEquiv : ∀ n a b, ⟪symEquiv n a, symEquiv n b⟫_ℂ = (form n).form a b
  level : ∀ n, X n ≃ₜ LabelledConfiguration (Sym n) (OnePoint (Fin n → ℝ)) ∞
  level_base : ∀ n, level n (base n) = OrthogonalConfiguration.empty
  level_unit : ∀ n (v : Fin n → ℝ),
    level n (σ 0 n n (Nat.zero_add n) ι v) = OrthogonalConfiguration.single (symEquiv n 1) v
  level_μ : ∀ n m (x : X n) (y : X m) (k : OnePoint (Fin (n + m) → ℝ)),
    OrthogonalConfiguration.space (level (n + m) (μ n m (n + m) rfl x y)) k =
      (OrthogonalConfiguration.space (LabelledConfiguration.mul ∞
        (fun a b => sphereSmash n m (a, b)) (level n x) (level m y)) k).map
        ((symEquiv (n + m)).toLinearMap ∘ₗ (ConnectiveKTheory.symAppend n m).toLinearMap ∘ₗ
          TensorProduct.map (symEquiv n).symm.toLinearMap (symEquiv m).symm.toLinearMap)
  level_act : ∀ n (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : X n) (k : OnePoint (Fin n → ℝ)),
    OrthogonalConfiguration.space (level n (act n A x)) (OnePoint.map (A.1 *ᵥ ·) k) =
      (OrthogonalConfiguration.space (level n x) k).map ((symEquiv n).toLinearMap ∘ₗ
        (ConnectiveKTheory.symMap A.1).toLinearMap ∘ₗ (symEquiv n).symm.toLinearMap)

attribute [instance] ConnectiveKTheory.normedAddCommGroup ConnectiveKTheory.innerProductSpace

/-- The dimensions of the subspaces of a configuration, as a function of the label with finite
support. -/
def OrthogonalConfiguration.dimension {A : Type*} {a₀ : A} (E : OrthogonalConfiguration U A a₀) :
    A →₀ ℤ :=
  Finsupp.ofSupportFinite (fun a => (Module.finrank ℂ (E.space a) : ℤ)) (by
    have := E.finiteDimensional_iSup
    choose w hwE hw0 using fun a : {a // E.space a ≠ ⊥} =>
      Submodule.exists_mem_ne_zero_of_ne_bot a.2
    have : Finite {a // E.space a ≠ ⊥} := (linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ)
      (v := fun a => (⟨w a, le_iSup E.space a.1 (hwE a)⟩ : ↥(⨆ a, E.space a)))
      (fun a h => hw0 a (congrArg Subtype.val h)) fun a b hab =>
        (E.pairwise_isOrtho fun h => hab (Subtype.ext h)).inner_eq (hwE a) (hwE b))
      |>.finite_of_isNoetherian
    refine ((Set.finite_coe_iff (s := {a | E.space a ≠ ⊥})).1 this).subset fun a ha h => ha ?_
    have : FiniteDimensional ℂ (E.space a) := Submodule.finiteDimensional_of_le (le_iSup E.space a)
    show ((Module.finrank ℂ (E.space a) : ℕ) : ℤ) = 0
    exact_mod_cast (Submodule.finrank_eq_zero (S := E.space a)).2 h)

namespace OrthogonalSpectrum

/-- The sequence of the homotopy groups `π_{k+n} Xₙ` of the levels of an orthogonal spectrum, with
the stabilization maps. -/
def naiveLevels (X : OrthogonalSpectrum.{u}) (k : ℤ) : ℕ ⥤ AddCommGrpCat.{u} :=
  SymmetricSpectrum.naiveLevelsOf X.base (fun n x t => X.σ n 1 (n + 1) rfl x t)
    (fun n => (X.continuous_σ n 1 (n + 1) rfl).continuousGeneratedBy)
    (fun n t => X.σ_base n 1 (n + 1) rfl t) (fun n x => X.σ_infty n 1 (n + 1) rfl x) k

/-- The `k`-th naive homotopy group of an orthogonal spectrum: the colimit of the groups
`π_{k+n} Xₙ`. -/
def naiveHomotopyGroup (X : OrthogonalSpectrum.{u}) (k : ℤ) : AddCommGrpCat.{u} :=
  colimit (X.naiveLevels k)

/-- The element of the `k`-th naive homotopy group given by an element of `π_d Xₑ`, where
`d = k + e`. -/
def naiveClass (X : OrthogonalSpectrum.{u}) (k : ℤ) {d e : ℕ} (hd : (d : ℤ) = k + e)
    (he : (-k).toNat + 2 ≤ e) (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    X.naiveHomotopyGroup k :=
  colimit.ι (X.naiveLevels k) (e - ((-k).toNat + 2)) (Additive.ofMul (cast (by
    obtain ⟨j, rfl⟩ : ∃ j, e = (-k).toNat + 2 + j := ⟨e - ((-k).toNat + 2), by omega⟩
    obtain rfl : d = k.toNat + j + 2 := by omega
    rw [Nat.add_sub_cancel_left, show (-k).toNat + 2 + j = (-k).toNat + j + 2 by omega]
    try rfl) x))

/-- The stabilization `Sᵈ⁺¹ → Xₑ₊₁` of a map `Sᵈ → Xₑ`. -/
def suspendLoop (X : OrthogonalSpectrum.{u}) {d e : ℕ} (p : GenLoop (Fin d) (X.X e) (X.base e)) :
    GenLoop (Fin (d + 1)) (X.X (e + 1)) (X.base (e + 1)) :=
  SymmetricSpectrum.stabilizationLoop X.base (fun n x t => X.σ n 1 (n + 1) rfl x t)
    (fun n => (X.continuous_σ n 1 (n + 1) rfl).continuousGeneratedBy)
    (fun n t => X.σ_base n 1 (n + 1) rfl t) (fun n x => X.σ_infty n 1 (n + 1) rfl x) p

/-- The element of the `k`-th naive homotopy group given by a map `Sᵏ⁺ᵉ → Xₑ`. The map is stabilized
twice, as the sequence of groups starts at level two. -/
def stableClass (X : OrthogonalSpectrum.{u}) (k : ℕ) {e : ℕ}
    (p : GenLoop (Fin (k + e)) (X.X e) (X.base e)) : X.naiveHomotopyGroup k :=
  X.naiveClass k (d := k + e + 1 + 1) (e := e + 1 + 1) (by omega) (by omega)
    ⟦X.suspendLoop (X.suspendLoop p)⟧

end OrthogonalSpectrum

namespace ConnectiveKTheory

/-- The dimensions of the subspaces of a point of the `n`-th space, as a function of the label. -/
def dim (K : ConnectiveKTheory) (n : ℕ) (x : K.X n) : OnePoint (Fin n → ℝ) →₀ ℤ :=
  OrthogonalConfiguration.dimension (K.level n x)

/-- The eigenspace with eigenvalue `s` of the Hermitian matrix with the rows `(-x, z̄)` and
`(z, x)`. -/
def bottSpace (x : ℝ) (z : ℂ) (s : ℝ) : Submodule ℂ (Fin 2 → ℂ) :=
  LinearMap.ker (Matrix.toLin' (!![-(x : ℂ), (starRingEnd ℂ) z; z, (x : ℂ)] - (s : ℂ) • 1))

/-- The linear map `(a, b) ↦ a + b t` from `ℂ²` to the symmetric algebra of `ℂ`, with `t` its
variable. -/
def lowDegree (K : ConnectiveKTheory) : (Fin 2 → ℂ) →ₗ[ℂ] K.Sym 1 :=
  (K.symEquiv 1).toLinearMap ∘ₗ Fintype.linearCombination ℂ
    ![1, SymmetricAlgebra.ι ℂ _ (EuclideanSpace.single 0 1)]

/-- A map `S³ → X₁` that represents the Bott class of connective K-theory. It sends the point
`(x, y₁, y₂)` to the eigenspaces of the Hermitian matrix of `x` and `y₁ + i y₂`, with the
eigenvalues as labels. -/
structure BottRepresentative (K : ConnectiveKTheory) where
  loop : GenLoop (Fin 3) (K.X 1) (K.base 1)
  level_loop : ∀ (t : Fin 3 → unitInterval) (x y₁ y₂ s : ℝ),
    SymmetricSpectrum.circleCoord.1 (t 0) = ↑(fun _ : Fin 1 => x) →
    SymmetricSpectrum.circleCoord.1 (t 1) = ↑(fun _ => y₁ : Fin 1 → ℝ) →
    SymmetricSpectrum.circleCoord.1 (t 2) = ↑(fun _ => y₂ : Fin 1 → ℝ) →
    OrthogonalConfiguration.space (K.level 1 (loop t)) ↑(fun _ => s : Fin 1 → ℝ) =
      (bottSpace x ⟨y₁, y₂⟩ s).map K.lowDegree

/-- The element of `π₃ X₁` that the map represents. -/
def BottRepresentative.bottClass {K : ConnectiveKTheory} (b : K.BottRepresentative) :
    HomotopyGroup (Fin 3) (K.X 1) (K.base 1) := ⟦b.loop⟧

/-- The Bott class, an element of the second naive homotopy group. -/
def BottRepresentative.stableBottClass {K : ConnectiveKTheory} (b : K.BottRepresentative) :
    OrthogonalSpectrum.naiveHomotopyGroup K.toMatrixGroupSpectrum 2 :=
  OrthogonalSpectrum.stableClass K.toMatrixGroupSpectrum 2 (e := 1) b.loop

/-- The polynomials with real coefficients in `Sym n`. -/
def realPart (K : ConnectiveKTheory) (n : ℕ) : Submodule ℝ (K.Sym n) :=
  Submodule.span ℝ (Set.range fun s : Multiset (Fin n) =>
    K.symEquiv n (s.map fun i => SymmetricAlgebra.ι ℂ _ (EuclideanSpace.single i (1 : ℂ))).prod)

/-- A map `ko → ku` of orthogonal ring spectra that identifies `ko` with connective real K-theory.
The points that come from `ko` are the configurations whose subspaces are spanned by polynomials
with real coefficients. -/
structure Complexification (K : ConnectiveKTheory) (ko : OrthogonalRingSpectrum.{0}) where
  toHom : MatrixGroupRingSpectrum.Hom ko K.toMatrixGroupRingSpectrum
  isEmbedding : ∀ n, Topology.IsEmbedding (toHom.f n)
  range_level : ∀ n (E : LabelledConfiguration (K.Sym n) (OnePoint (Fin n → ℝ)) ∞),
    E ∈ Set.range (K.level n ∘ toHom.f n) ↔ ∀ k, OrthogonalConfiguration.space E k =
      Submodule.span ℂ (↑(OrthogonalConfiguration.space E k) ∩ ↑(K.realPart n) : Set (K.Sym n))

end ConnectiveKTheory

/-- The product `Sᵈ⁺ᵉ → Rₙ₊ₘ` of two maps `Sᵈ → Rₙ` and `Sᵉ → Rₘ` to the levels of a ring spectrum.
-/
def OrthogonalRingSpectrum.mulLoop (R : OrthogonalRingSpectrum.{0}) {d e n m : ℕ}
    (p : GenLoop (Fin d) (R.X n) (R.base n)) (q : GenLoop (Fin e) (R.X m) (R.base m)) :
    GenLoop (Fin (d + e)) (R.X (n + m)) (R.base (n + m)) :=
  ⟨⟨fun t => R.μ n m (n + m) rfl (p fun i => t (Fin.castAdd e i)) (q fun j => t (Fin.natAdd d j)),
    (R.continuous_μ n m _ rfl).comp ((p.1.continuous.comp (continuous_pi fun i =>
      continuous_apply (Fin.castAdd e i))).prodMk
        (q.1.continuous.comp (continuous_pi fun j => continuous_apply (Fin.natAdd d j))))⟩,
    fun t ⟨i, hi⟩ => by
      induction i using Fin.addCases with
      | left i =>
        exact (congrArg (R.μ n m _ rfl · _) (p.2 _ ⟨i, hi⟩)).trans
          (R.μ_base n m _ rfl (R.base n) _).1
      | right j =>
        exact (congrArg (R.μ n m _ rfl _ ·) (q.2 _ ⟨j, hi⟩)).trans
          (R.μ_base n m _ rfl _ (R.base m)).2⟩

/-- The `p`-th power of a map `Sᵈ → Rₑ`. -/
def OrthogonalRingSpectrum.powLoop (R : OrthogonalRingSpectrum.{0}) {d e : ℕ}
    (x : GenLoop (Fin d) (R.X e) (R.base e)) :
    ∀ p : ℕ, GenLoop (Fin (d * p)) (R.X (e * p)) (R.base (e * p))
  | 0 => ⟨⟨fun _ => R.ι, continuous_const⟩, fun _ ⟨i, _⟩ => i.elim0⟩
  | p + 1 => R.mulLoop (R.powLoop x p) x

namespace ConnectiveKTheory.Complexification

variable {K : ConnectiveKTheory} {ko : OrthogonalRingSpectrum.{0}}

/-- The complexification of a map from a sphere to a level of `ko`. -/
def mapLoop (c : K.Complexification ko) {d n : ℕ} (p : GenLoop (Fin d) (ko.X n) (ko.base n)) :
    GenLoop (Fin d) (K.X n) (K.base n) :=
  ⟨⟨c.toHom.f n ∘ p, (c.toHom.continuous_f n).comp p.1.continuous⟩,
    fun t ht => (congrArg (c.toHom.f n) (p.2 t ht)).trans (c.toHom.f_base n)⟩

/-- Elements of degrees four and eight in the homotopy of `ko`, given by representatives. Their
complexifications are twice the square and the fourth power of the Bott class `u`. -/
structure RealBottElements (c : K.Complexification ko) (u : K.BottRepresentative) where
  xiLevel : ℕ
  xi : GenLoop (Fin (4 + xiLevel)) (ko.X xiLevel) (ko.base xiLevel)
  betaLevel : ℕ
  beta : GenLoop (Fin (8 + betaLevel)) (ko.X betaLevel) (ko.base betaLevel)
  map_xi : OrthogonalSpectrum.stableClass K.toMatrixGroupSpectrum 4 (c.mapLoop xi) =
    2 • OrthogonalSpectrum.stableClass K.toMatrixGroupSpectrum 4 (e := 2)
      (OrthogonalRingSpectrum.mulLoop _ u.loop u.loop)
  map_beta : OrthogonalSpectrum.stableClass K.toMatrixGroupSpectrum 8 (c.mapLoop beta) =
    OrthogonalSpectrum.stableClass K.toMatrixGroupSpectrum 8 (e := 4)
      (OrthogonalRingSpectrum.mulLoop _ (OrthogonalRingSpectrum.mulLoop _ u.loop u.loop)
        (OrthogonalRingSpectrum.mulLoop _ u.loop u.loop))

variable {c : K.Complexification ko} {u : K.BottRepresentative}

/-- The element of degree four in the homotopy of `ko`. -/
def RealBottElements.xiClass (G : c.RealBottElements u) :
    OrthogonalSpectrum.naiveHomotopyGroup ko.toMatrixGroupSpectrum 4 :=
  OrthogonalSpectrum.stableClass _ 4 G.xi

/-- The element of degree eight in the homotopy of `ko`. -/
def RealBottElements.betaClass (G : c.RealBottElements u) :
    OrthogonalSpectrum.naiveHomotopyGroup ko.toMatrixGroupSpectrum 8 :=
  OrthogonalSpectrum.stableClass _ 8 G.beta

end ConnectiveKTheory.Complexification

/-- Periodic real K-theory `KO`: the symmetric ring spectrum `ko[1/β]` made from connective real
K-theory `ko` by inverting a map `β` that represents the Bott class, with the map `j : ko → KO`. On
level `p`, `j` multiplies with the `p`-fold product of `β`.

See more: standard textbooks
See more: schwede-symmetric-spectra p.140 -/
structure PeriodicRealKTheory {K : ConnectiveKTheory} {ko : OrthogonalRingSpectrum.{0}}
    {c : K.Complexification ko} {u : K.BottRepresentative} (G : c.RealBottElements u)
    extends ComplementaryLemmas.InvertedRingSpectrum ko G.beta where
  j : ∀ p, ko.X p → R p
  level_j : ∀ p (y : ko.X p) s,
    level p (j p y) s = ko.μ (G.betaLevel * p) p _ rfl (ko.powLoop G.beta p s) y

namespace CoordinateFreeThomSpectrum

/-- The isometric embeddings of `ℝⁿ` into the direct sum of countably many copies of `ℝⁿ`. -/
def Embedding (n : ℕ) : Type :=
  {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n × ℕ →₀ ℝ) // ∀ v, (φ v).sum (fun _ a => a ^ 2) = ∑ i, v i ^ 2}

instance Embedding.instTopologicalSpace (n : ℕ) : TopologicalSpace (Embedding n) :=
  ⨆ k : ℕ, TopologicalSpace.coinduced (Subtype.val : {φ : Embedding n //
    ∀ i, ∀ p ∈ (φ.1 (Pi.single i 1)).support, p.2 < k} → Embedding n)
      (TopologicalSpace.induced (fun φ i => ⇑(φ.1.1 (Pi.single i 1)))
        (inferInstance : TopologicalSpace (Fin n → Fin n × ℕ → ℝ)))

/-- The embedding of `ℝⁿ` as the first of the copies. -/
def Embedding.standard (n : ℕ) : Embedding n :=
  ⟨Finsupp.lmapDomain ℝ ℝ (fun i : Fin n => (i, 0)) ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin n)).symm.toLinearMap, fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index_inj fun a b h => congrArg Prod.fst h,
      Finsupp.sum_fintype _ _ fun _ => zero_pow two_ne_zero]
    rfl⟩

/-- The direct sum of an embedding of `ℝⁿ` and one of `ℝᵐ`. -/
def Embedding.sum {n m : ℕ} (φ : Embedding n) (ψ : Embedding m) : Embedding (n + m) :=
  ⟨Finsupp.lmapDomain ℝ ℝ (Prod.map (Fin.castAdd m) id) ∘ₗ φ.1 ∘ₗ
      LinearMap.funLeft ℝ ℝ (Fin.castAdd m) +
    Finsupp.lmapDomain ℝ ℝ (Prod.map (Fin.natAdd n) id) ∘ₗ ψ.1 ∘ₗ
      LinearMap.funLeft ℝ ℝ (Fin.natAdd n), fun v => by
    classical
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_add_index_of_disjoint, Finsupp.sum_mapDomain_index_inj
      ((Fin.castAdd_injective n m).prodMap Function.injective_id),
      Finsupp.sum_mapDomain_index_inj ((Fin.natAdd_injective m n).prodMap Function.injective_id),
      φ.2, ψ.2, Fin.sum_univ_add]
    · rfl
    refine Finset.disjoint_left.2 fun p hp hq => ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
    have h := congrArg (fun p : Fin (n + m) × ℕ => (p.1 : ℕ)) hb
    simp only [Prod.map_fst, Fin.val_castAdd, Fin.val_natAdd] at h
    have := a.1.isLt
    omega⟩

end CoordinateFreeThomSpectrum

open CoordinateFreeThomSpectrum in
/-- The Thom spectrum of the orthogonal groups as an orthogonal ring spectrum. A point of its `n`-th
space is the class of an isometric embedding of `ℝⁿ` into countably many copies of `ℝⁿ` together
with a point of `Sⁿ`, up to the orthogonal group. -/
structure CoordinateFreeThomSpectrum extends OrthogonalRingSpectrum.{0} where
  cls : ∀ n, Embedding n → OnePoint (Fin n → ℝ) → X n
  isQuotientMap_cls : ∀ n, Topology.IsQuotientMap fun p : Embedding n × OnePoint (Fin n → ℝ) =>
    cls n p.1 p.2
  cls_infty : ∀ n φ, cls n φ ∞ = base n
  cls_ne_base : ∀ n φ (v : Fin n → ℝ), cls n φ v ≠ base n
  cls_eq_iff : ∀ n φ ψ (v w : Fin n → ℝ), cls n φ v = cls n ψ w ↔
    ∃ A ∈ Matrix.orthogonalGroup (Fin n) ℝ, (∀ y, ψ.1 y = φ.1 (A *ᵥ y)) ∧ v = A *ᵥ w
  cls_unit : ∀ n (v : Fin n → ℝ), σ 0 n n (Nat.zero_add n) ι v = cls n (Embedding.standard n) v
  cls_μ : ∀ n m (φ : Embedding n) (ψ : Embedding m) v w,
    μ n m (n + m) rfl (cls n φ v) (cls m ψ w) = cls (n + m) (φ.sum ψ) (sphereSmash n m (v, w))
  cls_act : ∀ n (A : Matrix.orthogonalGroup (Fin n) ℝ) (φ ψ : Embedding n),
    (∀ y l j, ψ.1 y (l, j) = ∑ i, A.1 l i * φ.1 y (i, j)) → ∀ v,
    act n A (cls n φ v) = cls n ψ v

open CoordinateFreeThomSpectrum in
/-- The Thom spectrum of the special orthogonal groups as an orthogonal ring spectrum. A point of
its `n`-th space is the class of an isometric embedding of `ℝⁿ` into countably many copies of `ℝⁿ`
together with a point of `Sⁿ`, up to the special orthogonal group. -/
structure CoordinateFreeSpecialThomSpectrum extends OrthogonalRingSpectrum.{0} where
  cls : ∀ n, Embedding n → OnePoint (Fin n → ℝ) → X n
  isQuotientMap_cls : ∀ n, Topology.IsQuotientMap fun p : Embedding n × OnePoint (Fin n → ℝ) =>
    cls n p.1 p.2
  cls_infty : ∀ n φ, cls n φ ∞ = base n
  cls_ne_base : ∀ n φ (v : Fin n → ℝ), cls n φ v ≠ base n
  cls_eq_iff : ∀ n φ ψ (v w : Fin n → ℝ), cls n φ v = cls n ψ w ↔
    ∃ A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, (∀ y, ψ.1 y = φ.1 (A *ᵥ y)) ∧ v = A *ᵥ w
  cls_unit : ∀ n (v : Fin n → ℝ), σ 0 n n (Nat.zero_add n) ι v = cls n (Embedding.standard n) v
  cls_μ : ∀ n m (φ : Embedding n) (ψ : Embedding m) v w,
    μ n m (n + m) rfl (cls n φ v) (cls m ψ w) = cls (n + m) (φ.sum ψ) (sphereSmash n m (v, w))
  cls_act : ∀ n (A : Matrix.orthogonalGroup (Fin n) ℝ) (φ ψ : Embedding n),
    (∀ y l j, ψ.1 y (l, j) = ∑ i, A.1 l i * φ.1 ((A⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 *ᵥ y)
      (i, j)) → ∀ v,
    act n A (cls n φ v) = cls n ψ (OnePoint.map (A.1 *ᵥ ·) v)
