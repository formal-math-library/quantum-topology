/-
Tests of the lattice algebra of a ciliated graph.
-/
import Canon.Hopf.LatticeAlgebra
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.CyclicModel
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.Representation
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.SelfExchange
import Canon.Lemmas.Hopf.LatticeAlgebra.Examples
import Canon.Lemmas.Hopf.LatticeAlgebra.GroupData
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Tests of the lattice algebra of a ciliated graph

* The gauge algebra: its coproduct on a vertex, `R Δ = Δ′ R`, the link representations on the
  factors of the vertices and the intertwining law (3.17) of the Clebsch–Gordan maps of a link.
* Uniqueness of homomorphisms given on the generators, and the normal form of Proposition 2 of
  the source: every element is a linear combination of products
  `U^{I₁}_{α₁}(i₁) ⋯ U^{Iₙ}_{αₙ}(iₙ) ξ`.
* The exchange relation (2.46) of the entries on one link, for irreducible labels and symmetric
  phases; for `R = 1` these entries commute.
* Classical lattice gauge theory: for a group `K` with a representation `ρ`, on the graph with one
  edge, the lattice algebra acts on the functions of a connection `h` in `K`; the generators
  `U^I_{ab}(i)` are the matrix elements of `ρ^{⊗I}(h_i)` and a gauge transformation translates
  the connection at its vertex.
* Gauge group `ℤ/2 × ℤ/2` with an R-matrix that is not symmetric, on the path `0 — 1 — 2`: the
  two links `a`, `b` that point to the middle vertex, `a` counted before `b` from the cilium,
  satisfy `U^{(1,0)}(a) U^{(0,1)}(b) = - U^{(0,1)}(b) U^{(1,0)}(a)`, and these two products are
  different, while `U^{(0,1)}(a)` and `U^{(1,0)}(b)` commute; the gauge algebra is embedded.
* Characters as labels: for every simple graph with finitely many links and every R-matrix the
  gauge algebra is embedded and the generators of one link with different labels are linearly
  independent, for instance on one edge for the R-matrix of `ℤ/3`. For the R-matrix of `ℤ/N`,
  `N ≠ 1`, two links that point to one vertex do not commute.
-/

noncomputable section

namespace LatticeAlgebraSanity

open TensorProduct Coalgebra Hopf Hopf.LatticeAlgebra Combinatorics
open scoped Kronecker

section General

variable {S L ι : Type*} [Fintype S] [DecidableEq S] {G : S → Type*} [∀ x, Ring (G x)]
  [∀ x, HopfAlgebra ℂ (G x)] {n : ι → Type*} [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)]
  (Γ : CiliatedLinkGraph S L)
  (hΓ : (∀ i, Γ.target (Γ.reverse i) ≠ Γ.target i) ∧
    Function.Injective fun i => (Γ.target (Γ.reverse i), Γ.target i)) (D : GaugeData G n)

/-- The coproduct of the gauge algebra on the factor of a vertex is the coproduct of that
vertex, `Δ(ξ) = ∑ ξ¹ ⊗ ξ²`. -/
theorem gaugeComul_on_vertex {κ : Type*} (x : S) (a : G x) (t : Finset κ) (l r : κ → G x)
    (h : comul (R := ℂ) a = ∑ u ∈ t, l u ⊗ₜ[ℂ] r u) :
    gaugeComul G (PiTensorProduct.singleAlgHom x a) =
      ∑ u ∈ t, PiTensorProduct.singleAlgHom x (l u) ⊗ₜ[ℂ] PiTensorProduct.singleAlgHom x (r u) := by
  rw [gaugeComul_single, h]
  simp only [map_sum, Algebra.TensorProduct.map_tmul]

/-- The R-matrix of the gauge algebra intertwines the coproduct with the opposite coproduct. -/
theorem univR_intertwines (ξ : ⨂[ℂ] x, G x) :
    D.univR * gaugeComul G ξ = Algebra.TensorProduct.comm ℂ _ _ (gaugeComul G ξ) * D.univR :=
  D.univR_mul_gaugeComul ξ

/-- For a link from `x` to `y`, `τ^{I,i}` is `ᵗτ_x^I(S ξ)` on the first index for `ξ` at `x`. -/
theorem edgeRep_at_source (i : L) (I : ι) (a : G (Γ.target (Γ.reverse i))) :
    D.edgeRep Γ i I (PiTensorProduct.singleAlgHom (Γ.target (Γ.reverse i)) a) =
      (D.rep _ I (HopfAlgebra.antipode ℂ a)).transpose ⊗ₖ (1 : Matrix (n I) (n I) ℂ) :=
  D.edgeRep_single_source Γ i I a

include hΓ in
/-- For a link from `x` to `y`, `τ^{I,i}` is `τ_y^I(ξ)` on the second index for `ξ` at `y`. -/
theorem edgeRep_at_target (i : L) (I : ι) (a : G (Γ.target i)) :
    D.edgeRep Γ i I (PiTensorProduct.singleAlgHom (Γ.target i) a) =
      (1 : Matrix (n I) (n I) ℂ) ⊗ₖ D.rep _ I a :=
  D.edgeRep_single_target Γ i I (hΓ.1 i) a

/-- Away from the ends of a link `τ^{I,i}` is the counit. -/
theorem edgeRep_elsewhere (i : L) (I : ι) {z : S} (hs : z ≠ Γ.target (Γ.reverse i))
    (ht : z ≠ Γ.target i) (a : G z) :
    D.edgeRep Γ i I (PiTensorProduct.singleAlgHom z a) =
      counit (R := ℂ) a • (1 : Matrix (n I × n I) (n I × n I) ℂ) :=
  D.edgeRep_single_of_ne Γ i I hs ht a

include hΓ in
/-- The Clebsch–Gordan map of a link intertwines `τ^{I,i} ⊠ τ^{J,i}` with `τ^{K,i}`. -/
theorem edgeCg_intertwines (i : L) (I J K : ι) (a : Fin (D.mult I J K)) (ξ : ⨂[ℂ] x, G x) :
    D.edgeRep Γ i K ξ * D.edgeCg Γ i I J K a =
      D.edgeCg Γ i I J K a *
        tensorMatrix (D.edgeRep Γ i I) (D.edgeRep Γ i J) (gaugeComul G ξ) :=
  D.edgeCg_intertwine Γ hΓ.1 i a ξ

/-- A homomorphism out of the lattice algebra is determined by its values on the generators. -/
theorem algHom_eq_of_generators {A : Type*} [Ring A] [Algebra ℂ A]
    (f g : LatticeAlgebra Γ hΓ D →ₐ[ℂ] A) (hg : ∀ ξ, f (gauge Γ hΓ D ξ) = g (gauge Γ hΓ D ξ))
    (hl : ∀ i I α, f (link Γ hΓ D i I α) = g (link Γ hΓ D i I α)) : f = g :=
  LatticeAlgebra.algHom_ext Γ hΓ D hg hl

/-- Proposition 2 of the source: the products of link generators followed by a gauge
transformation span the lattice algebra. -/
theorem normal_form :
    Submodule.span ℂ {x : LatticeAlgebra Γ hΓ D |
      ∃ (w : List (L × Σ I, n I × n I)) (ξ : ⨂[ℂ] x, G x),
        x = (w.map fun e => link Γ hΓ D e.1 e.2.1 e.2.2).prod * gauge Γ hΓ D ξ} = ⊤ :=
  span_wordProd_mul_gauge Γ hΓ D

/-- Covariance with the coproduct written out on the factor of a vertex `x`:
`ξ U^I_α(i) = ∑ U^I_β(i) τ^{I,i}_{βα}(ξ¹) ξ²` for `Δ ξ = ∑ ξ¹ ⊗ ξ²`. -/
theorem gauge_mul_link_sweedler {κ : Type*} (x : S) (a : G x) (t : Finset κ) (l r : κ → G x)
    (h : comul (R := ℂ) a = ∑ u ∈ t, l u ⊗ₜ[ℂ] r u) (i : L) (I : ι) (α : n I × n I) :
    gauge Γ hΓ D (PiTensorProduct.singleAlgHom x a) * link Γ hΓ D i I α =
      ∑ β, link Γ hΓ D i I β *
        ∑ u ∈ t, D.edgeRep Γ i I (PiTensorProduct.singleAlgHom x (l u)) β α •
          gauge Γ hΓ D (PiTensorProduct.singleAlgHom x (r u)) := by
  rw [gauge_mul_link]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [coeffComul_single Γ D i I β α x a h, map_sum]
  simp only [map_smul]

/-- The relations are all relations: elements of an algebra that satisfy them are the values of
a homomorphism on the generators. -/
theorem exists_algHom_of_relations {A : Type*} [Ring A] [Algebra ℂ A]
    (φ : (⨂[ℂ] x, G x) →ₐ[ℂ] A) (u : ∀ (_ : L) (I : ι), n I × n I → A)
    (hcov : ∀ ξ i I α, φ ξ * u i I α = ∑ β, u i I β * φ (coeffComul Γ D i I β α ξ))
    (hfus : ∀ i I J α β, u i I α * u i J β = ∑ K ∈ (D.mult I J).support,
      ∑ a : Fin (D.mult I J K), ∑ γ, D.edgeCg Γ i I J K a γ (α, β) • u i K γ)
    (hrev : ∀ i I a c, ∑ b, u i I (a, b) * u (Γ.reverse i) I (b, c) = if a = c then 1 else 0)
    (hbraid : ∀ i j,
      ((∃ h : Γ.target i = Γ.target j, (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩) ∨
        Γ.target i ≠ Γ.target j ∧ Γ.target i ≠ Γ.target (Γ.reverse j) ∧
          Γ.target (Γ.reverse i) ≠ Γ.target j ∧
            Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j)) →
      ∀ I J α β, u i I α * u j J β =
        ∑ γ, ∑ δ, braidCoeff Γ D i j I J δ α γ β • (u j J γ * u i I δ)) :
    ∃ f : LatticeAlgebra Γ hΓ D →ₐ[ℂ] A, (∀ ξ, f (gauge Γ hΓ D ξ) = φ ξ) ∧
      ∀ i I α, f (link Γ hΓ D i I α) = u i I α :=
  ⟨lift Γ hΓ D φ u hcov hfus hrev
    (fun i I a c => by
      have h := hrev (Γ.reverse i) I a c
      rwa [Γ.reverse_reverse] at h)
    (fun i j h hij => hbraid i j (.inl ⟨h, hij⟩))
    (fun i j htt hts hst hss => hbraid i j (.inr ⟨htt, hts, hst, hss⟩)),
    fun ξ => lift_gauge ξ, fun i I α => lift_link i I α⟩

/-- Two links without a common end are exchanged through the R-matrix. -/
theorem link_mul_link_apart (i j : L) (htt : Γ.target i ≠ Γ.target j)
    (hts : Γ.target i ≠ Γ.target (Γ.reverse j)) (hst : Γ.target (Γ.reverse i) ≠ Γ.target j)
    (hss : Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j)) (I J : ι) (α : n I × n I)
    (β : n J × n J) :
    link Γ hΓ D i I α * link Γ hΓ D j J β =
      ∑ γ, ∑ δ, tensorMatrix (D.edgeRep Γ i I) (D.edgeRep Γ j J) D.univR (δ, γ) (α, β) •
        (link Γ hΓ D j J γ * link Γ hΓ D i I δ) :=
  link_mul_link_of_apart Γ hΓ D i j htt hts hst hss I J α β

/-- If every local R-matrix is `1`, two different links that point to one vertex commute. -/
theorem link_commute_of_rMatrix_one (hR : ∀ x, D.rMatrix x = 1) (i j : L)
    (h : Γ.target i = Γ.target j) (hij : (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩) (I J : ι)
    (α : n I × n I) (β : n J × n J) :
    link Γ hΓ D i I α * link Γ hΓ D j J β = link Γ hΓ D j J β * link Γ hΓ D i I α := by
  rw [link_mul_link_of_lt Γ hΓ D i j h hij]
  simp only [braidCoeff_of_rMatrix_one Γ D hR, ite_smul, one_smul, zero_smul, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The exchange relation (2.46) of the entries on one link from `x` to `y`,
`U₁^I(i) U₂^J(i) = R_x U₂^J(i) U₁^I(i) (R_y')⁻¹` with the flipped R-matrix `R_y'`: it holds if the
labels are irreducible and pairwise inequivalent and the phases are symmetric. -/
theorem link_exchange_self {z : S} (hz : ComplementaryLemmas.LatticeGauge.IsSimpleAt D z)
    (hD : ∀ I J K, D.phase I J K = D.phase J I K) (i : L) (I J : ι)
    (α : n I × n I) (β : n J × n J) :
    link Γ hΓ D i I α * link Γ hΓ D i J β = ∑ γ : n J × n J, ∑ δ : n I × n I,
      (tensorMatrix (D.rep (Γ.target (Γ.reverse i)) I) (D.rep _ J) (D.rMatrix _)
          (α.1, β.1) (δ.1, γ.1) *
        (tensorMatrix (D.rep (Γ.target i) I) (D.rep _ J)
          (TensorProduct.comm ℂ _ _ (D.rMatrix _)))⁻¹ (δ.2, γ.2) (α.2, β.2)) •
        (link Γ hΓ D i J γ * link Γ hΓ D i I δ) :=
  ComplementaryLemmas.LatticeGauge.self_exchange (link_mul_link_self Γ hΓ D i) hz
    (fun I J K _ _ _ => hD I J K) I J α β

/-- If every local R-matrix is `1` and the labels are irreducible, the entries on one link
commute. -/
theorem link_commute_self_of_rMatrix_one {z : S} (hz : ComplementaryLemmas.LatticeGauge.IsSimpleAt D z)
    (hR : ∀ x, D.rMatrix x = 1) (i : L) (I J : ι) (α : n I × n I) (β : n J × n J) :
    link Γ hΓ D i I α * link Γ hΓ D i J β = link Γ hΓ D i J β * link Γ hΓ D i I α :=
  ComplementaryLemmas.LatticeGauge.mul_comm_of_rMatrix_eq_one (link_mul_link_self Γ hΓ D i) hz (hR _)
    (hR _) I J α β

end General

section Group

/-- Classical lattice gauge theory on one edge: the lattice algebra of a group `K` with a
representation `ρ` acts on the functions of a connection `h`, the value on the link `true`.
`U^I_{ab}` of this link multiplies by `ρ^{⊗I}(h)_{ab}`, that of the reversed link by
`ρ^{⊗I}(h⁻¹)_{ab}`, and a gauge transformation `g` at the target turns `h` into `h g`, one at
the source turns it into `g⁻¹ h`. -/
theorem exists_algHom_group (d : ℕ) (K : Type) [Group K] (ρ : K →* Matrix (Fin d) (Fin d) ℂ) :
    ∃ f : LatticeAlgebra segmentGraph segmentGraph_simple (groupData ρ Bool) →ₐ[ℂ]
        Module.End ℂ (K → ℂ),
      (∀ (i : Bool) (I : ℕ) (α : (Fin I → Fin d) × (Fin I → Fin d)) (φ : K → ℂ) (h : K),
        f (link segmentGraph segmentGraph_simple (groupData ρ Bool) i I α) φ h =
          (∏ m, ρ (if i then h else h⁻¹) (α.1 m) (α.2 m)) * φ h) ∧
      ∀ (z : Bool) (g : K) (φ : K → ℂ) (h : K),
        f (gauge segmentGraph segmentGraph_simple (groupData ρ Bool)
          (PiTensorProduct.singleAlgHom z (MonoidAlgebra.single g 1))) φ h =
          φ (if z then h * g else g⁻¹ * h) :=
  ⟨segmentModel ρ, fun i I α φ h => by
    rw [segmentModel_link, segmentLink_apply]
    rfl, fun z g φ h => by
    rw [segmentModel_gauge, segmentGauge_single, translateOp_single, one_mul]
    rfl⟩

/-- For `GL₂(ℂ)` in its fundamental representation the generators `U_{01}` and `U_{10}` of a link
are different. -/
theorem link_ne_transpose :
    link segmentGraph segmentGraph_simple
        (groupData (Units.coeHom (Matrix (Fin 2) (Fin 2) ℂ)) Bool) true 1 (fun _ => 0, fun _ => 1) ≠
      link segmentGraph segmentGraph_simple
        (groupData (Units.coeHom (Matrix (Fin 2) (Fin 2) ℂ)) Bool) true 1
        (fun _ => 1, fun _ => 0) := by
  intro h
  let g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [← Matrix.ext_iff, Fin.forall_fin_two],
      by simp [← Matrix.ext_iff, Fin.forall_fin_two]⟩
  have h' := congrFun (LinearMap.congr_fun
    (congrArg (segmentModel (Units.coeHom (Matrix (Fin 2) (Fin 2) ℂ))) h) 1) g
  rw [segmentModel_link, segmentModel_link, segmentLink_apply, segmentLink_apply] at h'
  simp [holonomy, g] at h'

/-- For a group the coproduct of the gauge algebra doubles a group element at a vertex. -/
theorem gaugeComul_group (K : Type) [Group K] (z : Bool) (g : K) :
    gaugeComul (fun _ : Bool => MonoidAlgebra ℂ K)
        (PiTensorProduct.singleAlgHom z (MonoidAlgebra.single g 1)) =
      PiTensorProduct.singleAlgHom z (MonoidAlgebra.single g 1) ⊗ₜ[ℂ]
        PiTensorProduct.singleAlgHom z (MonoidAlgebra.single g 1) := by
  rw [gaugeComul_single, comul_single_one, Algebra.TensorProduct.map_tmul]

/-- A gauge transformation at the target is not one at the source. -/
theorem gauge_ends_ne :
    gauge segmentGraph segmentGraph_simple (groupData ((Matrix.scalar (Fin 1)).toMonoidHom.comp
        (Units.coeHom ℂ)) Bool)
        (PiTensorProduct.singleAlgHom true (MonoidAlgebra.single (Units.mk0 (2 : ℂ) two_ne_zero) 1)) ≠
      gauge segmentGraph segmentGraph_simple (groupData ((Matrix.scalar (Fin 1)).toMonoidHom.comp
        (Units.coeHom ℂ)) Bool)
        (PiTensorProduct.singleAlgHom false
          (MonoidAlgebra.single (Units.mk0 (2 : ℂ) two_ne_zero) 1)) := by
  intro h
  have h' := congrFun (LinearMap.congr_fun (congrArg (segmentModel _) h)
    (fun x : ℂˣ => (x : ℂ))) 1
  rw [segmentModel_gauge, segmentModel_gauge, segmentGauge_single, segmentGauge_single,
    translateOp_single, translateOp_single] at h'
  norm_num [LatticeAlgebra.translate] at h'

/-- A link is not its reverse. -/
theorem link_ne_reverse :
    link segmentGraph segmentGraph_simple
        (groupData ((Matrix.scalar (Fin 1)).toMonoidHom.comp (Units.coeHom ℂ)) Bool) true 1
        (0, 0) ≠
      link segmentGraph segmentGraph_simple
        (groupData ((Matrix.scalar (Fin 1)).toMonoidHom.comp (Units.coeHom ℂ)) Bool)
        (segmentGraph.reverse true) 1 (0, 0) := by
  intro h
  have h' := congrFun (LinearMap.congr_fun (congrArg (segmentModel _) h) 1)
    (Units.mk0 (2 : ℂ) two_ne_zero)
  rw [segmentModel_link, segmentModel_link, segmentLink_apply, segmentLink_apply] at h'
  norm_num [holonomy, segmentGraph, CiliatedLinkGraph.ofRank] at h'

end Group

section Characters

open ComplementaryLemmas.LatticeGauge

variable {A ι S L : Type*} [Ring A] [HopfAlgebra ℂ A] [AddCommGroup ι] [LinearOrder L] [Fintype L]
  [Fintype S] [DecidableEq S] (Γ : CiliatedLinkGraph S L)
  (hΓ : (∀ i, Γ.target (Γ.reverse i) ≠ Γ.target i) ∧
    Function.Injective fun i => (Γ.target (Γ.reverse i), Γ.target i))
  (R : {R : A ⊗[ℂ] A // IsUniversalRMatrix ℂ R}) (χ : ι → A →ₐ[ℂ] ℂ)
  (hχ : ∀ I J, χ (I + J) = charMul (χ I) (χ J)) (hR : ∀ I J, ‖charPair (χ I) (χ J) R.1‖ = 1)

/-- If the representations are characters, the gauge algebra is a subalgebra of the lattice
algebra, for every R-matrix and every simple graph with finitely many links. -/
theorem gauge_injective_characters :
    Function.Injective (gauge Γ hΓ (charData S R χ hχ hR)) :=
  gauge_injective Γ hΓ R χ hχ hR

/-- The generators of one link that belong to different characters are linearly independent. -/
theorem linearIndependent_link_characters (i : L) :
    LinearIndependent ℂ fun I => link Γ hΓ (charData S R χ hχ hR) i I ((), ()) :=
  linearIndependent_link Γ hΓ R χ hχ hR i

/-- On one edge the lattice algebra of `ℤ/3` with its R-matrix `3⁻¹ ∑ ψ(a b) [a] ⊗ [b]` is not
zero. -/
theorem one_ne_zero_segment_zmodThree :
    (1 : LatticeAlgebra segmentGraph segmentGraph_simple
      (cyclicData (ZMod.isPrimitive_stdAddChar 3) Bool)) ≠ 0 := fun h =>
  have hi : LinearIndependent ℂ fun I => link segmentGraph segmentGraph_simple
      (cyclicData (ZMod.isPrimitive_stdAddChar 3) Bool) true I ((), ()) :=
    linearIndependent_link segmentGraph segmentGraph_simple _ _ _ _ true
  hi.ne_zero 0 ((mul_one _).symm.trans ((congrArg _ h).trans (mul_zero _)))

/-- In the lattice algebra of `ℤ/N` with `N ≠ 1` two links that point to one vertex do not
commute. -/
theorem link_mul_link_cyclic_ne {N : ℕ} [NeZero N] (hN : N ≠ 1) {ψ : AddChar (ZMod N) ℂ}
    (hψ : ψ.IsPrimitive) {i j : L} (h : Γ.target i = Γ.target j)
    (hij : (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩) :
    link Γ hΓ (cyclicData hψ S) i 1 ((), ()) * link Γ hΓ (cyclicData hψ S) j 1 ((), ()) ≠
      link Γ hΓ (cyclicData hψ S) j 1 ((), ()) * link Γ hΓ (cyclicData hψ S) i 1 ((), ()) := by
  have hne : i ≠ j := by
    rintro rfl
    exact @lt_irrefl _ (Γ.order (Γ.target i)).toPreorder _ hij
  have hop := cyclicOp_mul_ne hψ ⟨h, hij⟩ (fun hs => hne (hΓ.2 (Prod.ext hs h)))
    (fun hs => hΓ.1 i (hs.trans h.symm)) (fun hs => hΓ.1 j (hs.symm.trans h)) hN
  intro h'
  have hm := congrArg (charModel Γ hΓ _ _ _ _) h'
  simp only [map_mul] at hm
  exact hop (by simpa only [charModel, liftChar_link] using hm)

end Characters

section Path

/-- The path `0 — 1 — 2`: the link `(e, o)` lies on the edge between `1` and `0` (for
`e = false`) or between `1` and `2` (for `e = true`), it points to `1` exactly when `o = true`,
its reverse is `(e, !o)`, and at the vertex `1` the link from `0` is counted from the cilium
before the link from `2`. -/
theorem pathGraph_apply (i : Bool × Bool) :
    pathGraph.target i = (if i.2 then 1 else if i.1 then 2 else 0) ∧
      pathGraph.reverse i = (i.1, !i.2) ∧
        (pathGraph.order 1).lt ⟨(false, true), rfl⟩ ⟨(true, true), rfl⟩ :=
  ⟨rfl, rfl, show (2 : ℕ) < 3 by decide⟩

/-- The generators of one link multiply as the labels add, and those of the two orientations of
a link are inverse to each other. -/
theorem link_mul_link_sign (i : Bool × Bool) (I J : ZMod 2 × ZMod 2) (α β γ : Unit × Unit) :
    link pathGraph pathGraph_simple (signData (Fin 3)) i I α *
        link pathGraph pathGraph_simple (signData (Fin 3)) i J β =
      link pathGraph pathGraph_simple (signData (Fin 3)) i (I + J) γ ∧
    link pathGraph pathGraph_simple (signData (Fin 3)) i I α *
        link pathGraph pathGraph_simple (signData (Fin 3)) (pathGraph.reverse i) I β = 1 :=
  ⟨link_mul_link_self_charData pathGraph pathGraph_simple (A := AddMonoidAlgebra ℂ _)
      i I J α β,
    link_mul_link_reverse_charData pathGraph pathGraph_simple (A := AddMonoidAlgebra ℂ _)
      i I α β⟩

/-- On the path the generators with the labels `(1, 0)` and `(0, 1)` of the two links that point
to the middle vertex anticommute. -/
theorem link_mul_link_pathGraph_eq_neg :
    link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) (1, 0) ((), ()) *
        link pathGraph pathGraph_simple (signData (Fin 3)) (true, true) (0, 1) ((), ()) =
      -(link pathGraph pathGraph_simple (signData (Fin 3)) (true, true) (0, 1) ((), ()) *
        link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) (1, 0) ((), ())) := by
  rw [link_mul_link_pathGraph, mul_one, zsign_one]
  exact neg_one_smul ℂ
    (link pathGraph pathGraph_simple (signData (Fin 3)) (true, true) (0, 1) ((), ()) *
      link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) (1, 0) ((), ()))

/-- These two generators do not commute: the sign of the R-matrix is seen in the lattice
algebra. -/
theorem link_mul_link_pathGraph_ne :
    link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) (1, 0) ((), ()) *
        link pathGraph pathGraph_simple (signData (Fin 3)) (true, true) (0, 1) ((), ()) ≠
      link pathGraph pathGraph_simple (signData (Fin 3)) (true, true) (0, 1) ((), ()) *
        link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) (1, 0) ((), ()) :=
  LatticeAlgebra.link_mul_link_pathGraph_ne _ _

/-- With the two labels exchanged the generators of the same two links commute: the R-matrix
is not symmetric, and the relation depends on which link is counted first from the cilium. -/
theorem link_mul_link_pathGraph_eq :
    link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) (0, 1) ((), ()) *
        link pathGraph pathGraph_simple (signData (Fin 3)) (true, true) (1, 0) ((), ()) =
      link pathGraph pathGraph_simple (signData (Fin 3)) (true, true) (1, 0) ((), ()) *
        link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) (0, 1) ((), ()) := by
  rw [link_mul_link_pathGraph, zero_mul, zsign_zero, one_smul]

/-- On the path the gauge algebra sits in the lattice algebra as a subalgebra. -/
theorem gauge_injective_pathGraph :
    Function.Injective (gauge pathGraph pathGraph_simple (signData (Fin 3))) :=
  LatticeAlgebra.gauge_injective_pathGraph

/-- The generator of the trivial label is the unit. -/
theorem link_zero_pathGraph (i : Bool × Bool) :
    link pathGraph pathGraph_simple (signData (Fin 3)) i 0 ((), ()) = 1 := by
  obtain ⟨h₁, h₂⟩ := link_mul_link_sign i 0 0 ((), ()) ((), ()) ((), ())
  rw [add_zero] at h₁
  have h := congrArg
    (· * link pathGraph pathGraph_simple (signData (Fin 3)) (pathGraph.reverse i) 0 ((), ()))
    h₁
  simp only [mul_assoc, h₂, mul_one] at h
  exact h

/-- On the path a gauge transformation `g` at the middle vertex passes `U^I(a)` with the sign
`(-1)^{⟨I, g⟩}`, one at the vertex `2`, which is no end of `a`, commutes with it. -/
theorem gauge_mul_link_pathGraph (g I : ZMod 2 × ZMod 2) :
    gauge pathGraph pathGraph_simple (signData (Fin 3))
        (PiTensorProduct.singleAlgHom 1 (AddMonoidAlgebra.single g 1)) *
      link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) I ((), ()) =
      zsign (I.1 * g.1 + I.2 * g.2) •
        (link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) I ((), ()) *
          gauge pathGraph pathGraph_simple (signData (Fin 3))
            (PiTensorProduct.singleAlgHom 1 (AddMonoidAlgebra.single g 1))) ∧
    gauge pathGraph pathGraph_simple (signData (Fin 3))
        (PiTensorProduct.singleAlgHom 2 (AddMonoidAlgebra.single g 1)) *
      link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) I ((), ()) =
        link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) I ((), ()) *
          gauge pathGraph pathGraph_simple (signData (Fin 3))
            (PiTensorProduct.singleAlgHom 2 (AddMonoidAlgebra.single g 1)) := by
  have h : ∀ z : Fin 3,
      gauge pathGraph pathGraph_simple (signData (Fin 3))
          (PiTensorProduct.singleAlgHom z (AddMonoidAlgebra.single g 1)) *
        link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) I ((), ()) =
        link pathGraph pathGraph_simple (signData (Fin 3)) (false, true) I ((), ()) *
          gauge pathGraph pathGraph_simple (signData (Fin 3))
            (zsign (localCharge pathGraph (false, true) I z g) •
              PiTensorProduct.singleAlgHom z (AddMonoidAlgebra.single g 1)) := by
    intro z
    refine (gauge_mul_link_charData pathGraph pathGraph_simple
      (A := AddMonoidAlgebra ℂ (ZMod 2 × ZMod 2)) _ _ I ((), ())).trans ?_
    rw [twistAll_single, localChar_signData, charTwist_zsignChar_single, map_smul]
    rfl
  refine ⟨?_, ?_⟩
  · rw [h 1, map_smul, mul_smul_comm]
    simp [localCharge, pairingHom, pathGraph_target, pathGraph_reverse]
  · rw [h 2]
    simp [localCharge, pathGraph_target, pathGraph_reverse]

end Path

end LatticeAlgebraSanity

end
