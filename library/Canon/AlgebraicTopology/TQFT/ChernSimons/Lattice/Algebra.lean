import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Exchange
import Canon.RingTheory.HopfAlgebra.Ribbon.Star
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.PiTensorProduct


noncomputable section

open TensorProduct Coalgebra HopfAlgebra
open scoped Kronecker

namespace HopfAlgebra.StarTwistEquiv

variable {k H H' : Type*} [CommRing k] [StarRing k] [Ring H] [HopfAlgebra k H] [StarRing H]
  [StarModule k H] [Ring H'] [HopfAlgebra k H'] [StarRing H'] [StarModule k H'] {R : H ⊗[k] H}
  {v : H} {R' : H' ⊗[k] H'} {v' : H'} (e : StarTwistEquiv R v R' v') {V W U : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

def transportRep (τ : H' →ₐ[k] Module.End k V) : H →ₐ[k] Module.End k V :=
  τ.comp e.toAlgEquiv.toAlgHom

def transportCG (τ₁ : H' →ₐ[k] Module.End k V) (τ₂ : H' →ₐ[k] Module.End k W)
    (C : V ⊗[k] W →ₗ[k] U) : V ⊗[k] W →ₗ[k] U :=
  C ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map τ₁ τ₂ e.twist)

def transportCentral (c : H') : H := e.toAlgEquiv.symm c

end HopfAlgebra.StarTwistEquiv

namespace ChernSimons

variable {k : Type*} [CommRing k] {V : Type*} (G : V → Type*) [∀ x, Ring (G x)]
  [∀ x, HopfAlgebra k (G x)]

variable (k) in
abbrev GaugeAlgebra := ⨂[k] x, G x

variable {G}

def gaugeRibbon (v : ∀ x, G x) : GaugeAlgebra k G := PiTensorProduct.tprod k v

def gaugeRep {W : V → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module k (W x)]
    (τ : ∀ x, G x →ₐ[k] Module.End k (W x)) : GaugeAlgebra k G →ₐ[k] Module.End k (⨂[k] x, W x) :=
  PiTensorProduct.liftAlgHom
    ((PiTensorProduct.mapMultilinear k W W).compLinearMap fun x => (τ x).toLinearMap)
    (by simp only [MultilinearMap.compLinearMap_apply, PiTensorProduct.mapMultilinear_apply,
      AlgHom.toLinearMap_apply, Pi.one_apply, map_one]; exact PiTensorProduct.map_one)
    (fun a b => by simp only [MultilinearMap.compLinearMap_apply,
      PiTensorProduct.mapMultilinear_apply, AlgHom.toLinearMap_apply, Pi.mul_apply, map_mul,
      PiTensorProduct.map_mul])

def gaugeKappa [StarRing k] [∀ x, StarRing (G x)] [∀ x, StarModule k (G x)] {H' : Type*} [Ring H']
    [HopfAlgebra k H'] [StarRing H'] [StarModule k H'] {R : ∀ x, G x ⊗[k] G x} {v : ∀ x, G x}
    {R' : H' ⊗[k] H'} {v' : H'} (e : ∀ x, StarTwistEquiv (R x) (v x) R' v') (c : H') :
    GaugeAlgebra k G :=
  PiTensorProduct.tprod k fun x => (e x).transportCentral c

def linkIntertwiner {𝕜 E F U : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]
    (Cy Cx : E ⊗[𝕜] F →ₗ[𝕜] U) :
    (E ⊗[𝕜] F) ⊗[𝕜] (Module.Dual 𝕜 E ⊗[𝕜] Module.Dual 𝕜 F) →ₗ[𝕜] U ⊗[𝕜] Module.Dual 𝕜 U :=
  TensorProduct.map Cy ((LinearMap.adjoint Cx).dualMap ∘ₗ TensorProduct.dualDistrib 𝕜 E F)

end ChernSimons

namespace Bialgebra

variable {k H B n : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring B] [Algebra k B]
  [Fintype n] [DecidableEq n] {M : Type*} [AddCommGroup M] [Module k M]

def condRep (p : Prop) [Decidable p] (σ : H →ₐ[k] Module.End k M) :
    H →ₐ[k] Module.End k (⨂[k] _ : PLift p, M) :=
  if h : p then
    haveI : Subsingleton (PLift p) := ⟨fun a b => by cases a; cases b; rfl⟩
    ((PiTensorProduct.subsingletonEquiv (⟨h⟩ : PLift p)).symm.conjAlgEquiv k).toAlgHom.comp σ
  else
    haveI : IsEmpty (PLift p) := ⟨fun a => h a.down⟩
    ((PiTensorProduct.isEmptyEquiv (PLift p)).symm.conjAlgEquiv k).toAlgHom.comp (unitRep k H)

def repCoeffComul (τ : H →ₐ[k] Matrix n n k) (β α : n) : H →ₗ[k] H :=
  _root_.TensorProduct.lid k H ∘ₗ
    LinearMap.rTensor H (Matrix.entryLinearMap k k β α ∘ₗ τ.toLinearMap) ∘ₗ comul

def IsCovariant (φ : H →ₐ[k] B) (τ : H →ₐ[k] Matrix n n k) (F : n → B) : Prop :=
  ∀ ξ α, φ ξ * F α = ∑ β, F β * φ (repCoeffComul τ β α ξ)

def IsInvariant (φ : H →ₐ[k] B) (F : B) : Prop :=
  IsCovariant φ ((Algebra.ofId k (Matrix Unit Unit k)).comp (counitAlgHom k H)) fun _ => F

def IsCovariantFamily (π : H →ₐ[k] Module.End k M) (τ : H →ₐ[k] Matrix n n k) (ψ : n → M) :
    Prop :=
  ∀ ξ α, π ξ (ψ α) = ∑ β, τ ξ β α • ψ β

end Bialgebra

namespace PiTensorProduct

variable {R ι : Type*} [CommSemiring R] [DecidableEq ι] (s : ι → Type*)
  [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)]

def splitOffEquiv (y : ι) :
    (⨂[R] z, s z) ≃ₗ[R] s y ⊗[R] (⨂[R] z : {z // z ≠ y}, s z) :=
  haveI : Subsingleton {z // z = y} := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  reindex R s (Equiv.sumCompl (· = y)).symm ≪≫ₗ (tmulEquivDep R _).symm ≪≫ₗ
    TensorProduct.congr (subsingletonEquiv (⟨y, rfl⟩ : {z // z = y})) (LinearEquiv.refl R _)

end PiTensorProduct

namespace LinkGraph

variable {k : Type*} [CommRing k] {V L : Type*} [DecidableEq V] (Γ : LinkGraph V L)
  {G : V → Type*} [∀ x, Ring (G x)] [∀ x, HopfAlgebra k (G x)] {M : Type*} [AddCommGroup M]
  [Module k M]

def linkLocalRep (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L) (z : V) :
    G z →ₐ[k] Module.End k ((⨂[k] _ : PLift (Γ.target i = z), M) ⊗[k]
      (⨂[k] _ : PLift (Γ.source i = z), Module.Dual k M)) :=
  Bialgebra.tensorRep (Bialgebra.condRep _ (τ z)) (Bialgebra.condRep _ (dualRep (τ z)))

def linkRep (τ : ∀ x, G x →ₐ[k] Module.End k M) (i : L) :
    ChernSimons.GaugeAlgebra k G →ₐ[k] Module.End k (⨂[k] z, ((⨂[k] _ : PLift (Γ.target i = z), M)
      ⊗[k] (⨂[k] _ : PLift (Γ.source i = z), Module.Dual k M))) :=
  ChernSimons.gaugeRep (Γ.linkLocalRep τ i)

variable (M) in
def linkCarrierEquiv [Fintype V] (i : L) (h : Γ.source i ≠ Γ.target i) :
    (⨂[k] z, ((⨂[k] _ : PLift (Γ.target i = z), M) ⊗[k]
      (⨂[k] _ : PLift (Γ.source i = z), Module.Dual k M))) ≃ₗ[k] M ⊗[k] Module.Dual k M :=
  haveI : Subsingleton (PLift (Γ.target i = Γ.target i)) := ⟨fun a b => by cases a; cases b; rfl⟩
  haveI : Subsingleton (PLift (Γ.source i = Γ.source i)) := ⟨fun a b => by cases a; cases b; rfl⟩
  haveI : IsEmpty (PLift (Γ.source i = Γ.target i)) := ⟨fun a => h a.down⟩
  haveI : IsEmpty (PLift (Γ.target i = Γ.source i)) := ⟨fun a => h a.down.symm⟩
  let W := fun z => (⨂[k] _ : PLift (Γ.target i = z), M) ⊗[k]
    (⨂[k] _ : PLift (Γ.source i = z), Module.Dual k M)
  PiTensorProduct.splitOffEquiv W (Γ.target i) ≪≫ₗ TensorProduct.congr
    (TensorProduct.congr (PiTensorProduct.subsingletonEquiv ⟨rfl⟩)
      (PiTensorProduct.isEmptyEquiv _) ≪≫ₗ TensorProduct.rid k M)
    (PiTensorProduct.splitOffEquiv (fun z : {z // z ≠ Γ.target i} => W z) ⟨Γ.source i, h⟩ ≪≫ₗ
      TensorProduct.congr
        (TensorProduct.congr (PiTensorProduct.isEmptyEquiv _)
          (PiTensorProduct.subsingletonEquiv ⟨rfl⟩) ≪≫ₗ TensorProduct.lid k _)
        (PiTensorProduct.congr
          (fun w : {w : {z // z ≠ Γ.target i} // w ≠ ⟨Γ.source i, h⟩} =>
            haveI : IsEmpty (PLift (Γ.target i = w.1.1)) := ⟨fun a => w.1.2 a.down.symm⟩
            haveI : IsEmpty (PLift (Γ.source i = w.1.1)) :=
              ⟨fun a => w.2 (Subtype.ext a.down.symm)⟩
            TensorProduct.congr (PiTensorProduct.isEmptyEquiv _)
              (PiTensorProduct.isEmptyEquiv _) ≪≫ₗ TensorProduct.lid k k) ≪≫ₗ
          (PiTensorProduct.constantBaseRingEquiv _ k).toLinearEquiv) ≪≫ₗ
      TensorProduct.rid k _)

end LinkGraph

namespace ComplementaryLemmas

/-- The pairs of links that have a braid relation in the lattice algebra: either `i` and `j` point
to one vertex, which is their only common end, and `i` comes before `j` there, or they have no
common end. -/
def BraidPair {V L : Type*} (Γ : CiliatedGraph V L) (i j : L) : Prop :=
  let t := Γ.target; let s := Γ.toLinkGraph.source
  (Γ.linkLE i j ∧ t i ≠ s j ∧ s i ≠ t j ∧ s i ≠ s j) ∨
    t i ≠ t j ∧ t i ≠ s j ∧ s i ≠ t j ∧ s i ≠ s j

/-- If two links of a braid relation have a common end, they point to one vertex and the first of
them comes first there. -/
theorem BraidPair.resolve_right {V L : Type*} {Γ : CiliatedGraph V L} {i j : L}
    (h : BraidPair Γ i j)
    (h' : ¬(Γ.target i ≠ Γ.target j ∧ Γ.target i ≠ Γ.toLinkGraph.source j ∧
      Γ.toLinkGraph.source i ≠ Γ.target j ∧
      Γ.toLinkGraph.source i ≠ Γ.toLinkGraph.source j)) : Γ.linkLE i j :=
  (Or.resolve_right h h').1

end ComplementaryLemmas

namespace CiliatedGraph

variable {V L : Type*} (Γ : CiliatedGraph V L) (k : Type*) [CommRing k] [StarRing k] {G : Type*}
  [Ring G] [HopfAlgebra k G] {ι : Type*} (n : ι → Type*) [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] (R : G ⊗[k] G) (τ : L → ∀ I, G →ₐ[k] Matrix (n I × n I) (n I × n I) k)
  (N : ι → ι → ι →₀ ℕ) (C : V → ∀ I J K, Fin (N I J K) → Matrix (n K) (n I × n J) k)

/-- The defining relations of the lattice algebra of a ciliated graph with a gauge algebra `G`,
between words in the elements `ξ` of `G` and the entries of the matrices `U^I(i)` of the links `i`
in the representations `I`. `R` is the R-matrix of `G`, `τ^{I,i}` the representation in which `G`
acts on the index pairs `α` of `U^I(i)`, and `N`, `C` are the multiplicities and the Clebsch–Gordan
maps of the vertices. In this order:

* the unit, the sums, the multiples and the products of elements of `G` are those of `G`;
* `ξ U^I_α(i) = ∑_β U^I_β(i) (τ^{I,i}_{βα} ⊗ id)(Δ ξ)`;
* the products on one link are `U^I(i) ⊗ U^J(i) = ∑_{K,a} C_x^a(IJ|K)* U^K(i) C_y^a(IJ|K)` for a
  link `i` from `x` to `y`;
* `U^I(i)` and `U^I(-i)` are inverse matrices;
* `U^I_α(i) U^J_β(j) = ∑_{γ,δ} U^J_γ(j) U^I_δ(i) (τ^{I,i}_{δα} ⊗ τ^{J,j}_{γβ})(R)` for the pairs of
  links `ComplementaryLemmas.BraidPair`.

A link and itself, loops and links with the same two ends have no braid relation here: the factor
of their relation is not the value of the R-matrix of `G` alone. -/
def latticeRel (x y : FreeAlgebra k ((L × Σ I, n I × n I) ⊕ G)) : Prop :=
  let f := algebraMap k (FreeAlgebra k ((L × Σ I, n I × n I) ⊕ G))
  let g := fun ξ : G => FreeAlgebra.ι k (Sum.inr ξ : (L × Σ I, n I × n I) ⊕ G)
  let U := fun I i => Matrix.of fun a b : n I =>
    FreeAlgebra.ι k (Sum.inl (i, ⟨I, a, b⟩) : (L × Σ I, n I × n I) ⊕ G)
  let t := Γ.target; let s := Γ.toLinkGraph.source
  (x = g 1 ∧ y = 1) ∨ (∃ a b, x = g (a + b) ∧ y = g a + g b) ∨
  (∃ (r : k) (a : G), x = g (r • a) ∧ y = f r * g a) ∨ (∃ a b, x = g (a * b) ∧ y = g a * g b) ∨
  (∃ i I ξ, ∃ α : n I × n I, x = g ξ * U I i α.1 α.2 ∧
    y = ∑ β : n I × n I, U I i β.1 β.2 * g (Bialgebra.repCoeffComul (τ i I) β α ξ)) ∨
  (∃ i I J p q, x = (U I i ⊗ₖ U J i) p q ∧
    y = (∑ K ∈ (N I J).support, ∑ a, ((C (s i) I J K a).map star).transpose.map f * U K i *
      (C (t i) I J K a).map f) p q) ∨
  (∃ i I a c, (x = ∑ b, U I i a b * U I (Γ.reverse i) b c ∨
    x = ∑ b, U I (Γ.reverse i) a b * U I i b c) ∧ y = (1 : Matrix (n I) (n I) _) a c) ∨
  ∃ i j I J, ∃ α : n I × n I, ∃ β : n J × n J, ComplementaryLemmas.BraidPair Γ i j ∧
    x = U I i α.1 α.2 * U J j β.1 β.2 ∧
    y = ∑ γ : n J × n J, ∑ δ : n I × n I, U J j γ.1 γ.2 * U I i δ.1 δ.2 *
      f (LinearMap.mul' k k
        (TensorProduct.map (Matrix.entryLinearMap k k δ α ∘ₗ (τ i I).toLinearMap)
          (Matrix.entryLinearMap k k γ β ∘ₗ (τ j J).toLinearMap) R))

/-- The lattice algebra of a ciliated graph with a gauge algebra `G`: the algebra over `k` with the
relations `CiliatedGraph.latticeRel`. For a simple graph, the product `G` of Hopf algebras of the
vertices, its R-matrix and its link representations it is `Hopf.LatticeAlgebra`. -/
abbrev LatticeAlgebra := RingQuot (Γ.latticeRel k n R τ N C)

/-- The matrix of the generators `U^I(i)` of the lattice algebra.

See more: standard textbooks
See more: alekseev-grosse-schomerus-i p.21
Convention: the first index of U(i) is at the source, the second at the target, so U(i)U(-i) = 1 is a matrix product as in (2.43) and C^i is conj C_s ⊗ C_t; (4.4) only for links with one common end, the target of both, or none; R, τ, N, C are parameters, in the source's case those of `Hopf.LatticeAlgebra`. -/
def latticeLink (I : ι) (i : L) : Matrix (n I) (n I) (Γ.LatticeAlgebra k n R τ N C) :=
  Matrix.of fun a b => RingQuot.mkAlgHom k _ (FreeAlgebra.ι k (Sum.inl (i, ⟨I, a, b⟩)))

/-- The algebra map of the gauge algebra `G` into the lattice algebra.

See more: standard textbooks
See more: alekseev-grosse-schomerus-i p.21
Convention: the first index of U(i) is at the source, the second at the target, so U(i)U(-i) = 1 is a matrix product as in (2.43) and C^i is conj C_s ⊗ C_t; (4.4) only for links with one common end, the target of both, or none; R, τ, N, C are parameters, in the source's case those of `Hopf.LatticeAlgebra`. -/
def latticeGauge : G →ₐ[k] Γ.LatticeAlgebra k n R τ N C :=
  let m := RingQuot.mkAlgHom k (Γ.latticeRel k n R τ N C)
  let g : G → FreeAlgebra k ((L × Σ I, n I × n I) ⊕ G) := fun ξ => FreeAlgebra.ι k (Sum.inr ξ)
  have hr {x y} (h : Γ.latticeRel k n R τ N C x y) : m x = m y := RingQuot.mkAlgHom_rel k h
  have h1 : m (g 1) = 1 := by rw [← map_one m]; exact hr (Or.inl ⟨rfl, rfl⟩)
  have hadd (a b : G) : m (g (a + b)) = m (g a) + m (g b) := by
    rw [← map_add]; exact hr (Or.inr (Or.inl ⟨a, b, rfl, rfl⟩))
  { toFun := fun ξ => m (g ξ)
    map_one' := h1
    map_mul' := fun a b => by
      show m (g (a * b)) = m (g a) * m (g b)
      rw [← map_mul]; exact hr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl, rfl⟩))))
    map_zero' := by simpa only [add_zero, left_eq_add] using hadd 0 0
    map_add' := hadd
    commutes' := fun r => by
      have h : m (g (r • 1)) = m (algebraMap k _ r) * m (g 1) := by
        rw [← map_mul]; exact hr (Or.inr (Or.inr (Or.inl ⟨r, 1, rfl, rfl⟩)))
      rw [AlgHom.commutes, h1, mul_one] at h
      show m (g (algebraMap k G r)) = _
      rwa [Algebra.algebraMap_eq_smul_one (A := G)] }

def latticeConj (κ : Gˣ) : Γ.LatticeAlgebra k n R τ N C ≃ₐ[k] Γ.LatticeAlgebra k n R τ N C :=
  MulSemiringAction.toAlgEquiv k _
    (ConjAct.toConjAct (Units.map (Γ.latticeGauge k n R τ N C).toMonoidHom κ)⁻¹)

end CiliatedGraph
