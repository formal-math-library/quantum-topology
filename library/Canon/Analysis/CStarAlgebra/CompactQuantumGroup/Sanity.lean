import Canon.Analysis.CStarAlgebra.CompactQuantumGroup
import Canon.Lemmas.ComplementaryLemmas.GradedLines
import Canon.Lemmas.ComplementaryLemmas.MatrixCategory
import Canon.Lemmas.SharedLemmasB.ConjugateLinearDaggers
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SignedLine
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.Unitary.CStarTensor
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section

namespace CategoryTheory.CompactQuantumGroupSanity

open MonoidalCategory
open scoped TensorProduct CStarAlgebra

universe v u

section Abstract

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- Agreement (Müger's ∗-category, qt-def-c-tensor-category-2): the conjugation of a C*-category
is a positive ∗-operation, `S* S = 0 → S = 0`. -/
theorem isPositiveStar_of_cStarCategory [CStarCategory C] : IsPositiveStar C where
  toIsStarCategory := inferInstance
  eq_zero_of_comp_dagger_eq_zero f h := by
    have h2 : CStarCategory.norm f ^ 2 = 0 := by
      rw [← CStarCategory.norm_comp_dagger, h, map_zero]
    exact (map_eq_zero_iff_eq_zero CStarCategory.norm).1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- Characterisation (`End(V)` is a C*-algebra): the conjugation is isometric, `‖S*‖ = ‖S‖`. -/
theorem norm_dagger [CStarCategory C] {X Y : C} (f : X ⟶ Y) :
    CStarCategory.norm f† = CStarCategory.norm f := by
  have key : ∀ {X Y : C} (g : X ⟶ Y), CStarCategory.norm g ≤ CStarCategory.norm g† := by
    intro X Y g
    have h := CStarCategory.norm_comp_le g g†
    rw [CStarCategory.norm_comp_dagger, sq] at h
    rcases (apply_nonneg (CStarCategory.norm : AddGroupNorm (X ⟶ Y)) g).eq_or_lt with h0 | h0
    · rw [← h0]; exact apply_nonneg _ _
    · exact le_of_mul_le_mul_left h h0
  exact le_antisymm (by simpa using key f†) (key f)

/-- Degenerate case (`End(𝟙) = ℂ`): the identity of the unit object has norm `1`. -/
theorem norm_id_unit [MonoidalCategory C] [CStarTensorCategory C] :
    CStarCategory.norm (𝟙 (𝟙_ C)) = 1 := by
  have h := CStarCategory.norm_comp_dagger (𝟙 (𝟙_ C))
  rw [DaggerCategory.dagger_id, Category.comp_id] at h
  have hne : 𝟙 (𝟙_ C) ≠ 0 := fun h0 => one_ne_zero
    ((TensorCat.IsTensor.unit_end (k := ℂ) (C := C)).1
      (show algebraMap ℂ (End (𝟙_ C)) 1 = algebraMap ℂ (End (𝟙_ C)) 0 by
        rw [map_one, map_zero]; exact h0))
  have hpos : CStarCategory.norm (𝟙 (𝟙_ C)) ≠ 0 :=
    fun h' => hne ((map_eq_zero_iff_eq_zero CStarCategory.norm).1 h')
  exact mul_left_cancel₀ hpos (by rw [mul_one, ← sq]; exact h.symm)

end Abstract

/-- `S* ∘ S = |z|²` for a morphism `S` with the scalar `z`, as for the endomorphism of its
source with this scalar. -/
instance ZL.hasPositiveSquares : ComplementaryLemmas.HasPositiveSquares ZL where
  exists_comp_dagger_eq f := ⟨⟨ZL.v f, eq_mem rfl _⟩, ZL.hom_ext rfl⟩

open ZL in
/-- Test (model): the `ℤ`-graded complex lines (the one-dimensional objects of graded `Hilb`),
with the modulus as norm and complex conjugation as `*`, form a C*-category. -/
theorem nonempty_cStarCategory_zl : Nonempty (CStarCategory ZL) :=
  ⟨{ dagger_add := fun f g => hom_ext (star_add (v f) (v g))
     dagger_smul := fun c f => hom_ext (by simp)
     norm := hnorm _ _
     norm_smul := fun c f => by simp
     completeSpace := fun X Y => by
       let _ : NormedAddCommGroup (X ⟶ Y) := (hnorm X Y).toNormedAddCommGroup
       have hiso : Isometry (v : (X ⟶ Y) → ℂ) := Isometry.of_dist_eq fun f g => by
         rw [dist_eq_norm, dist_eq_norm]
         exact congrArg norm (v_sub f g)
       rw [completeSpace_iff_isComplete_range hiso.isUniformInducing]
       have hr : Set.range (v : (X ⟶ Y) → ℂ) = (homSpace X.as Y.as : Set ℂ) := by
         ext z
         exact ⟨fun ⟨f, hf⟩ => hf ▸ Subtype.property (p := fun z => z ∈ homSpace X.as Y.as) f,
           fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
       rw [hr]
       exact (Submodule.closed_of_finiteDimensional _).isComplete
     norm_comp_le := fun f g => by simp
     norm_comp_dagger := fun f => by simp [sq] }⟩

/-- A C*-tensor category has direct sums. -/
theorem hasFiniteBiproducts {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] [MonoidalCategory C] (_ : CStarTensorCategory C) :
    Limits.HasFiniteBiproducts C :=
  TensorCat.IsLocallyFinite.hasFiniteBiproducts ℂ C

/-- Non-instance (no direct sums): the graded lines are a C*-category with a compatible bilinear
tensor product and `End(𝟙) = ℂ`, and they are no C*-tensor category. -/
theorem isEmpty_cStarTensorCategory_zl :
    Function.Bijective (fun c : ℂ => c • 𝟙 (𝟙_ ZL)) ∧ IsEmpty (CStarTensorCategory ZL) := by
  refine ⟨⟨fun a b h => by simpa using congrArg ZL.v h, fun f => ⟨ZL.v f, ZL.hom_ext (by simp)⟩⟩,
    ⟨fun h => ?_⟩⟩
  have := hasFiniteBiproducts h
  obtain ⟨Z, hZ⟩ := Limits.HasZeroObject.zero (C := ZL)
  exact one_ne_zero (α := ℂ) (congrArg ZL.v (hZ.eq_of_src (𝟙 Z) 0))

section Official

open Filter Topology

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- Agreement: the dagger categories with the norms of a C*-category are the C*-categories of
`TensorCat.IsCStarCategory`, where the norms are asked to exist. -/
theorem nonempty_cStarCategory_iff (D : TensorCat.DaggerCategory C) :
    letI := (SharedLemmasB.daggerEquiv C D).1
    Nonempty (CStarCategory C) ↔ TensorCat.IsCStarCategory C := by
  let _ : DaggerCategory C := (SharedLemmasB.daggerEquiv C D).1
  constructor
  · rintro ⟨h⟩
    refine ⟨fun X Y f => h.exists_comp_dagger_eq f, fun X Y =>
      Seminorm.of h.norm (map_add_le_add h.norm) h.norm_smul, fun X Y f hf =>
      (map_eq_zero_iff_eq_zero h.norm).1 hf, fun X Y w hw => ?_, fun X Y Z => h.norm_comp_le,
      fun X Y => h.norm_comp_dagger⟩
    let _ : NormedAddCommGroup (X ⟶ Y) := h.norm.toNormedAddCommGroup
    have : CompleteSpace (X ⟶ Y) := h.completeSpace X Y
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨n, hn⟩ := hw ε hε
      exact ⟨n, fun p hp q hq => (dist_eq_norm (w p) (w q)).trans_lt (hn p hp q hq)⟩
    exact ⟨f, tendsto_iff_norm_sub_tendsto_zero.1 hf⟩
  · rintro ⟨hpos, N, hdef, hcomplete, hmul, hstar⟩
    let n (X Y : C) : AddGroupNorm (X ⟶ Y) :=
      { (N X Y).toAddGroupSeminorm with eq_zero_of_map_eq_zero' := hdef X Y }
    refine ⟨{ toIsStarCategory := (SharedLemmasB.daggerEquiv C D).2
              exists_comp_dagger_eq := fun f => hpos f
              norm := n _ _
              norm_smul := fun {X Y} => map_smul_eq_mul (N X Y)
              completeSpace := fun X Y => ?_
              norm_comp_le := fun {X Y Z} => hmul X Y Z
              norm_comp_dagger := fun {X Y} => hstar X Y }⟩
    let _ : NormedAddCommGroup (X ⟶ Y) := (n X Y).toNormedAddCommGroup
    refine Metric.complete_of_cauchySeq_tendsto fun w hw => ?_
    obtain ⟨f, hf⟩ := hcomplete X Y w fun ε hε => by
      obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.1 hw ε hε
      exact ⟨m, fun p hp q hq => (dist_eq_norm (w p) (w q)).symm.trans_lt (hm p hp q hq)⟩
    exact ⟨f, tendsto_iff_norm_sub_tendsto_zero.2 hf⟩

/-- Agreement: the C*-tensor categories are the tensor categories over `ℂ` that satisfy
`TensorCat.IsCStarTensorCategory`. -/
theorem nonempty_cStarTensorCategory_iff [MonoidalCategory C] (D : TensorCat.DaggerCategory C) :
    letI := (SharedLemmasB.daggerEquiv C D).1
    Nonempty (CStarTensorCategory C) ↔
      TensorCat.IsTensor ℂ C ∧ TensorCat.IsCStarTensorCategory C := by
  let _ : DaggerCategory C := (SharedLemmasB.daggerEquiv C D).1
  have key {X Y : C} (e : X ≅ Y) : IsUnitary e.hom ↔ D.dagger e.hom = e.inv := by
    refine ⟨fun he => (cancel_epi e.hom).1 (he.hom_dagger_id.trans e.hom_inv_id.symm),
      fun he => ⟨?_, ?_⟩⟩
    · exact (congrArg (e.hom ≫ ·) he).trans e.hom_inv_id
    · exact (congrArg (· ≫ e.hom) he).trans e.inv_hom_id
  constructor
  · rintro ⟨h⟩
    have hC := (nonempty_cStarCategory_iff D).1 ⟨h.toCStarCategory⟩
    exact ⟨h.toIsTensor,
      { toIsCStarCategory := hC
        monoidalPreadditive := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ)
        monoidalLinear := TensorCat.IsMultitensor.monoidalLinear
        dagger_tensorHom := h.dagger_tensorHom
        dagger_associator := fun X Y Z => (key _).1 (h.isUnitary_associator X Y Z)
        dagger_leftUnitor := fun X => (key _).1 (h.isUnitary_leftUnitor X)
        dagger_rightUnitor := fun X => (key _).1 (h.isUnitary_rightUnitor X) }⟩
  · rintro ⟨ht, hC⟩
    obtain ⟨h⟩ := (nonempty_cStarCategory_iff D).2 hC.toIsCStarCategory
    exact ⟨{ toCStarCategory := h
             toIsTensor := ht
             dagger_tensorHom := hC.dagger_tensorHom
             isUnitary_associator := fun X Y Z => (key _).2 (hC.dagger_associator X Y Z)
             isUnitary_leftUnitor := fun X => (key _).2 (hC.dagger_leftUnitor X)
             isUnitary_rightUnitor := fun X => (key _).2 (hC.dagger_rightUnitor X) }⟩

/-- Non-instance (positivity fails): two lines with the signed conjugation, for which
`S* ∘ S = -1` if `S` is the number `1` as a morphism from the positive to the negative line. -/
theorem isEmpty_cStarCategory_signedLine :
    letI := (SharedLemmasB.daggerEquiv TensorCat.SignedLine inferInstance).1
    IsEmpty (CStarCategory TensorCat.SignedLine) := by
  let _ : DaggerCategory TensorCat.SignedLine :=
    (SharedLemmasB.daggerEquiv TensorCat.SignedLine inferInstance).1
  refine ⟨fun h => ?_⟩
  obtain ⟨g, hg⟩ := h.exists_comp_dagger_eq (TensorCat.SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1)
  have e := congrArg Complex.re (((TensorCat.SignedLine.comp_dagger_self _).symm.trans
    (congrArg TensorCat.SignedLine.toComplex hg)).trans (TensorCat.SignedLine.comp_dagger_self g))
  have h1 : TensorCat.SignedLine.toComplex (TensorCat.SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1) = 1 :=
    rfl
  simp only [TensorCat.SignedLine.sign, h1] at e
  norm_num at e
  linarith [Complex.normSq_nonneg (TensorCat.SignedLine.toComplex g)]

end Official

section CQG

/-- An element of a `ℂ`-algebra isomorphic to `ℂ` is a scalar. -/
theorem eq_algebraMap {S : Type*} [Ring S] [Algebra ℂ S] (e : S ≃ₐ[ℂ] ℂ) (x : S) :
    x = algebraMap ℂ S (e x) := by
  conv_lhs => rw [← e.symm_apply_apply x]
  exact e.symm.commutes (e x)

/-- An algebra isomorphism onto `ℂ` preserves `*`. -/
def starOfEquiv {S : Type*} [Ring S] [Algebra ℂ S] [StarRing S] [StarModule ℂ S]
    (e : S ≃ₐ[ℂ] ℂ) : S →⋆ₐ[ℂ] ℂ where
  toAlgHom := e.toAlgHom
  map_star' x := by
    show e (star x) = star (e x)
    obtain ⟨c, rfl⟩ : ∃ c : ℂ, algebraMap ℂ S c = x := ⟨e x, (eq_algebraMap e x).symm⟩
    rw [← algebraMap_star_comm, AlgEquiv.commutes, AlgEquiv.commutes]
    rfl

/-- A `*`-algebra isomorphic to `ℂ` is its own minimal C*-completion. -/
abbrev trivialCompletion (S : Type) [Ring S] [Algebra ℂ S] [StarRing S] [StarModule ℂ S]
    (e : S ≃ₐ[ℂ] ℂ) : MinCStarCompletion S where
  carrier := ℂ
  embed := starOfEquiv e
  injective_embed := e.injective
  denseRange_embed := e.surjective.denseRange
  norm_embed_le D _ j hj x := by
    have : Nontrivial S := e.symm.injective.nontrivial
    have : Nontrivial D := hj.nontrivial
    conv_rhs => rw [eq_algebraMap e x]
    rw [AlgHomClass.commutes j, Algebra.algebraMap_eq_smul_one, norm_smul, CStarRing.norm_one,
      mul_one]
    rfl

/-- `ℂ ⊗ ℂ ≅ ℂ`. -/
abbrev e₂ : ℂ ⊗[ℂ] ℂ ≃ₐ[ℂ] ℂ := Algebra.TensorProduct.lid ℂ ℂ

/-- `(ℂ ⊗ ℂ) ⊗ ℂ ≅ ℂ`. -/
abbrev e₃ : (ℂ ⊗[ℂ] ℂ) ⊗[ℂ] ℂ ≃ₐ[ℂ] ℂ :=
  (Algebra.TensorProduct.congr e₂ AlgEquiv.refl).trans e₂

@[simp] theorem e₂_tmul (a b : ℂ) : e₂ (a ⊗ₜ b) = a * b := rfl
@[simp] theorem e₃_tmul (a b c : ℂ) : e₃ ((a ⊗ₜ b) ⊗ₜ c) = a * b * c := by
  simp [e₃, Algebra.TensorProduct.congr_apply]

/-- A span in `ℂ` containing `1` is dense. -/
theorem dense_span_of_eq_one {α : Type*} (f : α → ℂ) (p : α) (hp : f p = 1) :
    Dense (Submodule.span ℂ (Set.range f) : Set ℂ) := by
  have htop : Submodule.span ℂ (Set.range f) = ⊤ := Submodule.eq_top_iff'.2 fun z => by
    simpa [hp] using Submodule.smul_mem (Submodule.span ℂ (Set.range f)) z
      (Submodule.subset_span (Set.mem_range_self p))
  rw [htop, Submodule.top_coe]
  exact dense_univ

/-- The trivial compact quantum group `ℂ`, with `Δ` the identification `ℂ ≅ ℂ ⊗ ℂ`. -/
def trivialCQG : CompactQuantumGroup ℂ :=
   { nontrivial := inferInstance
     tensor₂ := trivialCompletion _ e₂
     tensor₃ := trivialCompletion _ e₃
     comul := StarAlgHom.id ℂ ℂ
     inl := StarAlgHom.id ℂ ℂ
     inr := StarAlgHom.id ℂ ℂ
     comulTensorId := StarAlgHom.id ℂ ℂ
     idTensorComul := StarAlgHom.id ℂ ℂ
     inl_embed := fun a b => by
       show e₂ (a ⊗ₜ b) = e₃ ((a ⊗ₜ b) ⊗ₜ 1); simp
     inr_embed := fun a b => by
       show e₂ (a ⊗ₜ b) = e₃ ((1 ⊗ₜ a) ⊗ₜ b); simp
     comulTensorId_embed := fun a b => by
       show e₂ (a ⊗ₜ b) = a * e₃ ((1 ⊗ₜ 1) ⊗ₜ b); simp
     idTensorComul_embed := fun a b => by
       show e₂ (a ⊗ₜ b) = e₃ ((a ⊗ₜ 1) ⊗ₜ 1) * b; simp
     coassoc := fun _ => rfl
     dense_left := dense_span_of_eq_one _ (1, 1) (by show e₂ (1 ⊗ₜ 1) * 1 = 1; simp)
     dense_right := dense_span_of_eq_one _ (1, 1) (by show e₂ (1 ⊗ₜ 1) * 1 = 1; simp) }

/-- Degenerate case (the trivial group): `ℂ`, with `Δ` the identification `ℂ ≅ ℂ ⊗ ℂ`, is a
compact quantum group. -/
theorem nonempty_compactQuantumGroup_complex : Nonempty (CompactQuantumGroup ℂ) :=
  ⟨trivialCQG⟩

/-- Degenerate case (the empty space): the zero C*-algebra `C(∅, ℂ)` is not a compact quantum
group. -/
theorem isEmpty_compactQuantumGroup_empty : IsEmpty (CompactQuantumGroup C(Empty, ℂ)) :=
  ⟨fun G => by
    obtain ⟨x, y, hxy⟩ := G.nontrivial.exists_pair_ne
    exact hxy (ContinuousMap.ext fun e => e.elim)⟩

/-- Characterisation (the minimal tensor product is well defined): any two minimal
C*-completions of a `*`-algebra induce the same norm on it. -/
theorem norm_embed_eq {S : Type u} [Ring S] [Algebra ℂ S] [Star S]
    (c₁ c₂ : MinCStarCompletion S) (x : S) : ‖c₁.embed x‖ = ‖c₂.embed x‖ :=
  le_antisymm (c₁.norm_embed_le _ c₂.embed c₂.injective_embed x)
    (c₂.norm_embed_le _ c₁.embed c₁.injective_embed x)

/-- A `*`-algebra `*`-isomorphic to a C*-algebra `B` has `B` as its minimal
C*-completion (an injective `*`-homomorphism of C*-algebras is isometric). -/
def completionOfStarAlgEquiv {S : Type u} [Ring S] [Algebra ℂ S] [Star S] (B : Type u)
    [CStarAlgebra B] (e : S ≃⋆ₐ[ℂ] B) : MinCStarCompletion S where
  carrier := B
  embed := e.toStarAlgHom
  injective_embed := e.injective
  denseRange_embed := e.surjective.denseRange
  norm_embed_le D _ j hj x := by
    have hψ : Function.Injective (j.comp e.symm.toStarAlgHom) := hj.comp e.symm.injective
    have h := NonUnitalStarAlgHom.norm_map (j.comp e.symm.toStarAlgHom) hψ (e x)
    simp only [StarAlgHom.comp_apply, StarAlgEquiv.toStarAlgHom_apply,
      StarAlgEquiv.symm_apply_apply] at h
    exact h.ge

/-- `C(2 points) ⊗ C(3 points) ≅ C(2 × 3 points)` as `*`-algebras,
`(f ⊗ g)(j, i) = f i g j`. -/
def piTensorPiEquiv : (Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ) ≃⋆ₐ[ℂ] (Fin 3 → Fin 2 → ℂ) :=
  StarAlgEquiv.ofAlgEquiv (Algebra.TensorProduct.piScalarRight ℂ ℂ (Fin 2 → ℂ) (Fin 3))
    fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        funext j i
        simp [TensorProduct.star_tmul, Algebra.TensorProduct.piScalarRight_tmul_apply]
      | add x y hx hy => simp only [star_add, map_add, hx, hy]

/-- Test (the minimal tensor product of commutative C*-algebras is `C(X) ⊗ C(Y) = C(X × Y)`):
the minimal C*-completion of `C(2 points) ⊗[ℂ] C(3 points)` is `C(3 × 2 points)`. -/
def minCStarCompletion_piTensorPi : MinCStarCompletion ((Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) :=
  completionOfStarAlgEquiv (Fin 3 → Fin 2 → ℂ) piTensorPiEquiv

/-- The spatial norm on `C(2 points) ⊗ C(3 points)` is the sup norm,
`‖f ⊗ g‖ = ‖f‖ ‖g‖` on the elementary tensor of two indicator functions. -/
theorem norm_embed_single_tmul_single (i : Fin 2) (j : Fin 3) :
    ‖minCStarCompletion_piTensorPi.embed
      (Pi.single i (1 : ℂ) ⊗ₜ Pi.single j (1 : ℂ))‖ = 1 := by
  show ‖piTensorPiEquiv (Pi.single i (1 : ℂ) ⊗ₜ Pi.single j (1 : ℂ))‖ = 1
  have h : piTensorPiEquiv (Pi.single i (1 : ℂ) ⊗ₜ Pi.single j (1 : ℂ)) =
      Pi.single j (Pi.single i (1 : ℂ)) := by
    funext j' i'
    show (Pi.single j (1 : ℂ) : Fin 3 → ℂ) j' • (Pi.single i (1 : ℂ) : Fin 2 → ℂ) i' = _
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  rw [h, Pi.norm_single, Pi.norm_single, norm_one]

/-- `B ⊗ C(ι) ≅ C(ι, B)` as `*`-algebras, `(x ⊗ y) i = y i • x`. -/
def piScalarRightStar (B ι : Type) [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    [Fintype ι] [DecidableEq ι] : B ⊗[ℂ] (ι → ℂ) ≃⋆ₐ[ℂ] (ι → B) :=
  StarAlgEquiv.ofAlgEquiv (Algebra.TensorProduct.piScalarRight ℂ ℂ B ι)
    fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        funext i
        simp [TensorProduct.star_tmul, Algebra.TensorProduct.piScalarRight_tmul_apply]
      | add x y hx hy => simp only [star_add, map_add, hx, hy]

/-- Uncurrying `C(β, C(α)) ≅ C(α × β)`, `w (a, b) = v b a`. -/
def uncurrySwap (α β : Type) : (β → α → ℂ) ≃⋆ₐ[ℂ] (α × β → ℂ) where
  toFun v p := v p.2 p.1
  invFun w b a := w (a, b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Precomposition `v ↦ v ∘ σ` as a `*`-homomorphism. -/
def precomp {α β : Type} (σ : α → β) : (β → ℂ) →⋆ₐ[ℂ] (α → ℂ) where
  toFun v := v ∘ σ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp] theorem precomp_apply {α β : Type} (σ : α → β) (v : β → ℂ) (a : α) :
    precomp σ v a = v (σ a) := rfl

/-- A `*`-isomorphism applied pointwise, `C(ι, B) ≅ C(ι, D)`. -/
def piMap (ι : Type) {B D : Type*} [Ring B] [Algebra ℂ B] [Star B] [Ring D] [Algebra ℂ D]
    [Star D] (e : B ≃⋆ₐ[ℂ] D) : (ι → B) ≃⋆ₐ[ℂ] (ι → D) where
  toFun v i := e (v i)
  invFun w i := e.symm (w i)
  left_inv v := funext fun i => e.symm_apply_apply (v i)
  right_inv w := funext fun i => e.apply_symm_apply (w i)
  map_mul' v w := funext fun i => map_mul e (v i) (w i)
  map_add' v w := funext fun i => map_add e (v i) (w i)
  map_smul' c v := funext fun i => map_smul e c (v i)
  map_star' v := funext fun i => map_star e (v i)

/-- The algebra of functions on two points. -/
abbrev A2 := Fin 2 → ℂ

/-- `C(2) ⊗ C(2) ≅ C(2 × 2)`, `(f ⊗ g)(x, y) = f x g y`. -/
def pairEquiv : A2 ⊗[ℂ] A2 ≃⋆ₐ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
  (piScalarRightStar A2 (Fin 2)).trans (uncurrySwap (Fin 2) (Fin 2))

theorem pairEquiv_tmul (f g : A2) (p : Fin 2 × Fin 2) : pairEquiv (f ⊗ₜ g) p = f p.1 * g p.2 := by
  show (g p.2 • f) p.1 = _
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `(C(2) ⊗ C(2)) ⊗ C(2) ≅ C((2 × 2) × 2)`, `((f ⊗ g) ⊗ h)((x, y), z) = f x g y h z`. -/
def tripleEquiv : (A2 ⊗[ℂ] A2) ⊗[ℂ] A2 ≃⋆ₐ[ℂ] ((Fin 2 × Fin 2) × Fin 2 → ℂ) :=
  ((piScalarRightStar (A2 ⊗[ℂ] A2) (Fin 2)).trans (piMap (Fin 2) pairEquiv)).trans
    (uncurrySwap (Fin 2 × Fin 2) (Fin 2))

theorem tripleEquiv_tmul (f g h : A2) (p : (Fin 2 × Fin 2) × Fin 2) :
    tripleEquiv ((f ⊗ₜ g) ⊗ₜ h) p = f p.1.1 * g p.1.2 * h p.2 := by
  change pairEquiv (Algebra.TensorProduct.piScalarRight ℂ ℂ (A2 ⊗[ℂ] A2) (Fin 2)
    ((f ⊗ₜ g) ⊗ₜ h) p.2) p.1 = _
  rw [Algebra.TensorProduct.piScalarRight_tmul_apply, map_smul, Pi.smul_apply, pairEquiv_tmul,
    smul_eq_mul, mul_comm]

/-- `C(2 × 2)` is the minimal tensor product `C(2) ⊗ C(2)`. -/
abbrev pairCompletion : MinCStarCompletion (A2 ⊗[ℂ] A2) := completionOfStarAlgEquiv _ pairEquiv

/-- `C((2 × 2) × 2)` is the minimal tensor product `C(2) ⊗ C(2) ⊗ C(2)`. -/
abbrev tripleCompletion : MinCStarCompletion ((A2 ⊗[ℂ] A2) ⊗[ℂ] A2) :=
  completionOfStarAlgEquiv _ tripleEquiv

theorem pairCompletion_embed (x : A2 ⊗[ℂ] A2) : pairCompletion.embed x = pairEquiv x := rfl
theorem tripleCompletion_embed (x : (A2 ⊗[ℂ] A2) ⊗[ℂ] A2) :
    tripleCompletion.embed x = tripleEquiv x := rfl

/-- A span in `C(α)` containing every indicator function is everything, so dense. -/
theorem dense_span_of_single {α ι : Type} [Fintype α] [DecidableEq α] (v : ι → α → ℂ)
    (h : ∀ a, ∃ i, v i = Pi.single a 1) :
    Dense (Submodule.span ℂ (Set.range v) : Set (α → ℂ)) := by
  have htop : Submodule.span ℂ (Set.range v) = ⊤ := Submodule.eq_top_iff'.2 fun w => by
    rw [pi_eq_sum_univ w]
    refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    obtain ⟨i, hi⟩ := h a
    refine ⟨i, hi.trans (funext fun b => ?_)⟩
    rcases eq_or_ne a b with rfl | hb
    · simp
    · simp [hb, hb.symm]
  rw [htop, Submodule.top_coe]
  exact dense_univ

/-- The compact quantum group of functions on `ℤ/2`, `Δf(x, y) = f(x + y)`. -/
def zmodTwoCQG : CompactQuantumGroup A2 where
  nontrivial := inferInstance
  tensor₂ := pairCompletion
  tensor₃ := tripleCompletion
  comul := precomp fun p => p.1 + p.2
  inl := precomp fun p => p.1
  inr := precomp fun p => (p.1.2, p.2)
  comulTensorId := precomp fun p => (p.1.1 + p.1.2, p.2)
  idTensorComul := precomp fun p => (p.1.1, p.1.2 + p.2)
  inl_embed a b := funext fun p => by
    show pairEquiv (a ⊗ₜ b) p.1 = tripleEquiv ((a ⊗ₜ b) ⊗ₜ 1) p
    rw [pairEquiv_tmul, tripleEquiv_tmul, Pi.one_apply, mul_one]
  inr_embed a b := funext fun p => by
    show pairEquiv (a ⊗ₜ b) (p.1.2, p.2) = tripleEquiv ((1 ⊗ₜ a) ⊗ₜ b) p
    rw [pairEquiv_tmul, tripleEquiv_tmul, Pi.one_apply, one_mul]
  comulTensorId_embed a b := funext fun p => by
    show pairEquiv (a ⊗ₜ b) (p.1.1 + p.1.2, p.2) = a (p.1.1 + p.1.2) * tripleEquiv ((1 ⊗ₜ 1) ⊗ₜ b) p
    rw [pairEquiv_tmul, tripleEquiv_tmul, Pi.one_apply, Pi.one_apply, one_mul, one_mul]
  idTensorComul_embed a b := funext fun p => by
    show pairEquiv (a ⊗ₜ b) (p.1.1, p.1.2 + p.2) = tripleEquiv ((a ⊗ₜ 1) ⊗ₜ 1) p * b (p.1.2 + p.2)
    rw [pairEquiv_tmul, tripleEquiv_tmul, Pi.one_apply, Pi.one_apply, mul_one, mul_one]
  coassoc a := funext fun p => by
    show a (p.1.1 + p.1.2 + p.2) = a (p.1.1 + (p.1.2 + p.2))
    rw [add_assoc]
  dense_left := dense_span_of_single _ fun p => ⟨(Pi.single p.1 1, Pi.single (p.1 + p.2) 1),
    funext fun q => by
      show pairEquiv (Pi.single p.1 1 ⊗ₜ 1) q * (Pi.single (p.1 + p.2) 1 : A2) (q.1 + q.2) = _
      obtain ⟨x, y⟩ := p; obtain ⟨u, w⟩ := q
      rw [pairEquiv_tmul]
      fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases w <;> simp⟩
  dense_right := dense_span_of_single _ fun p => ⟨(Pi.single p.2 1, Pi.single (p.1 + p.2) 1),
    funext fun q => by
      show pairEquiv (1 ⊗ₜ Pi.single p.2 1) q * (Pi.single (p.1 + p.2) 1 : A2) (q.1 + q.2) = _
      obtain ⟨x, y⟩ := p; obtain ⟨u, w⟩ := q
      rw [pairEquiv_tmul]
      fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases w <;> simp⟩

/-- The element of `C(2) ⊗ C(2)` with coordinates `g`, `∑ g(x, y) δ_x ⊗ δ_y`. -/
def ofCoord (g : Fin 2 × Fin 2 → ℂ) : A2 ⊗[ℂ] A2 :=
  ∑ x : Fin 2, ∑ y : Fin 2, g (x, y) • (Pi.single x 1 ⊗ₜ Pi.single y 1)

theorem pairEquiv_ofCoord (g : Fin 2 × Fin 2 → ℂ) : pairEquiv (ofCoord g) = g := by
  funext p
  obtain ⟨x, y⟩ := p
  simp only [ofCoord, Fin.sum_univ_two]
  fin_cases x <;> fin_cases y <;> simp [pairEquiv_tmul]

/-- The algebraic comultiplication of `C(ℤ/2)`, the lift of `Δ` to `A ⊗[ℂ] A`. -/
def comulAlg : A2 →ₐ[ℂ] A2 ⊗[ℂ] A2 :=
  (pairEquiv.symm.toStarAlgHom.comp (precomp fun p : Fin 2 × Fin 2 => p.1 + p.2)).toAlgHom

theorem comulAlg_apply (f : A2) : comulAlg f = ofCoord fun p => f (p.1 + p.2) := by
  refine EquivLike.injective pairEquiv ?_
  rw [pairEquiv_ofCoord]
  exact pairEquiv.apply_symm_apply _

/-- Test (finite-dimensional case, instance): functions on the group `ℤ/2`, with
`Δf(x, y) = f(x + y)`, form a compact quantum group; the algebraic lift
`Δ₀ f = ∑ f(x + y) δ_x ⊗ δ_y` of `Δ` has the counit `ε f = f 0`,
`(ε ⊗ id) Δ₀ = id = (id ⊗ ε) Δ₀` (through `lid` and `rid`), and the antipode `Sf(x) = f(−x)`:
`m (S ⊗ id) Δ₀ = m (id ⊗ S) Δ₀ = ε(·) 1`. -/
theorem exists_compactQuantumGroup_zmodTwo :
    ∃ (G : CompactQuantumGroup (Fin 2 → ℂ)) (Δ₀ : (Fin 2 → ℂ) →ₐ[ℂ] (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)),
      (∀ f, G.comul f = G.tensor₂.embed (Δ₀ f)) ∧
      (∀ f, Δ₀ f = ∑ x : Fin 2, ∑ y : Fin 2, f (x + y) • (Pi.single x 1 ⊗ₜ Pi.single y 1)) ∧
      (Algebra.TensorProduct.lid ℂ (Fin 2 → ℂ)).toAlgHom.comp
          ((Algebra.TensorProduct.map (Pi.evalAlgHom ℂ (fun _ => ℂ) 0)
            (AlgHom.id ℂ (Fin 2 → ℂ))).comp Δ₀) = AlgHom.id ℂ (Fin 2 → ℂ) ∧
      (Algebra.TensorProduct.rid ℂ ℂ (Fin 2 → ℂ)).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id ℂ (Fin 2 → ℂ))
            (Pi.evalAlgHom ℂ (fun _ => ℂ) 0)).comp Δ₀) = AlgHom.id ℂ (Fin 2 → ℂ) ∧
      LinearMap.mul' ℂ (Fin 2 → ℂ) ∘ₗ
          LinearMap.rTensor (Fin 2 → ℂ) (LinearMap.funLeft ℂ ℂ fun x : Fin 2 => -x) ∘ₗ
          Δ₀.toLinearMap =
        Algebra.linearMap ℂ (Fin 2 → ℂ) ∘ₗ (Pi.evalAlgHom ℂ (fun _ => ℂ) 0).toLinearMap ∧
      LinearMap.mul' ℂ (Fin 2 → ℂ) ∘ₗ
          LinearMap.lTensor (Fin 2 → ℂ) (LinearMap.funLeft ℂ ℂ fun x : Fin 2 => -x) ∘ₗ
          Δ₀.toLinearMap =
        Algebra.linearMap ℂ (Fin 2 → ℂ) ∘ₗ (Pi.evalAlgHom ℂ (fun _ => ℂ) 0).toLinearMap := by
  refine ⟨zmodTwoCQG, comulAlg, fun f => (pairEquiv.apply_symm_apply _).symm, comulAlg_apply,
    ?_, ?_, ?_, ?_⟩
  iterate 2
    refine AlgHom.toLinearMap_injective (LinearMap.pi_ext fun i c => ?_)
    simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      comulAlg_apply, ofCoord, Fin.sum_univ_two, map_add, map_smul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    fin_cases i <;> funext z <;> fin_cases z <;> simp
  all_goals
    refine LinearMap.ext fun f => funext fun z => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, comulAlg_apply, ofCoord,
      Fin.sum_univ_two]
    fin_cases z <;> simp [show (-1 : Fin 2) = 1 from rfl]

/-- Non-instance (cancellation fails): on the multiplicative monoid `{0, 1}`,
`Δf(x, y) = f(xy)` is coassociative and unital, but no compact quantum group on `C({0, 1})` has
this comultiplication: the span of `(a ⊗ 1) Δ(b)` lies in `{v | v(0, 0) = v(0, 1)}`. -/
theorem not_exists_compactQuantumGroup_comul_mul :
    ¬ ∃ G : CompactQuantumGroup (Fin 2 → ℂ), ∀ f, G.comul f = G.tensor₂.embed
      (∑ x : Fin 2, ∑ y : Fin 2, f (x * y) • (Pi.single x 1 ⊗ₜ Pi.single y 1)) := by
  rintro ⟨G, hG⟩
  let φ : A2 ⊗[ℂ] A2 →ₗ[ℂ] ℂ :=
    { toFun := fun v => pairEquiv v (0, 0) - pairEquiv v (0, 1)
      map_add' := fun v w => by simp only [map_add, Pi.add_apply]; ring
      map_smul' := fun c v => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let W := Submodule.map G.tensor₂.embed.toAlgHom.toLinearMap (LinearMap.ker φ)
  have hW : IsClosed (W : Set G.tensor₂.carrier) := Submodule.closed_of_finiteDimensional W
  have hspan : Submodule.span ℂ (Set.range fun p : A2 × A2 =>
      G.tensor₂.embed (p.1 ⊗ₜ (1 : A2)) * G.comul p.2) ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨(a ⊗ₜ 1) * ofCoord (fun p => b (p.1 * p.2)), ?_, ?_⟩
    · show pairEquiv _ (0, 0) - pairEquiv _ (0, 1) = 0
      simp only [map_mul, Pi.mul_apply, pairEquiv_tmul, pairEquiv_ofCoord, Pi.one_apply, zero_mul,
        sub_self]
    · show _ = G.tensor₂.embed (a ⊗ₜ 1) * G.comul b
      rw [hG, ← map_mul]
      rfl
  have hmem : G.tensor₂.embed (Pi.single 0 1 ⊗ₜ Pi.single 0 1) ∈ W :=
    hW.closure_subset_iff.2 hspan (G.dense_left.closure_eq ▸ Set.mem_univ _)
  obtain ⟨v, hv, hve⟩ := hmem
  have : v = Pi.single 0 1 ⊗ₜ Pi.single 0 1 := G.tensor₂.injective_embed hve
  subst this
  have h0 : φ (Pi.single 0 1 ⊗ₜ Pi.single 0 1) = 0 := hv
  simp [φ, pairEquiv_tmul] at h0

end CQG

section Mat

open scoped Matrix Matrix.Norms.L2Operator

namespace FH

/-- The L2 operator norm on `Hom(X, Y)`. -/
def opNorm (X Y : FH) : AddGroupNorm (X ⟶ Y) where
  toFun f := ‖m f‖
  map_zero' := norm_zero (E := Matrix Y.ι X.ι ℂ)
  add_le' f g := norm_add_le (m f) (m g)
  neg' f := norm_neg (m f)
  eq_zero_of_map_eq_zero' _ h := hom_ext (norm_eq_zero.1 h)

@[simp] theorem opNorm_apply {X Y : FH} (f : X ⟶ Y) : opNorm X Y f = ‖m f‖ := rfl

open scoped ComplexOrder MatrixOrder in
/-- A positive semidefinite matrix has a square root. -/
instance hasPositiveSquares : ComplementaryLemmas.HasPositiveSquares FH where
  exists_comp_dagger_eq f :=
    (CStarAlgebra.nonneg_iff_eq_star_mul_self.1
      (Matrix.posSemidef_conjTranspose_mul_self (m f)).nonneg).imp fun _ h => hom_ext h

end FH

open FH in
/-- Inhabitant: `Mat`, the category of finite-dimensional Hilbert spaces `ℂ^ι` (EGNO §9.18.4:
`Hilb` with the Hermitian adjoint), with matrices as morphisms, the conjugate transpose as `*` and
the L2 operator norm, is a C*-category. It is not degenerate: `End(ℂ²)` is the noncommutative
C*-algebra `M₂(ℂ)` (`exists_comp_ne_comp_fh`), and `Hom(ℂ^m, ℂ^n)` has dimension `nm`.
Catalogue: qt-def-c-tensor-category. -/
def cStarCatMat : CStarCategory FH where
  dagger_add f g := hom_ext (Matrix.conjTranspose_add (m f) (m g))
  dagger_smul c f := hom_ext (Matrix.conjTranspose_smul c (m f))
  norm := opNorm _ _
  norm_smul c f := by simpa using norm_smul c (m f)
  completeSpace X Y := by
    have hs : ∀ (c : ℂ) (f : X ⟶ Y), ‖c • m f‖ ≤ ‖c‖ * ‖m f‖ := fun c f => (norm_smul c (m f)).le
    let _ : NormedAddCommGroup (X ⟶ Y) := (opNorm X Y).toNormedAddCommGroup
    let _ : NormedSpace ℂ (X ⟶ Y) := { norm_smul_le := hs }
    have : FiniteDimensional ℂ (X ⟶ Y) :=
      inferInstanceAs (FiniteDimensional ℂ (Matrix Y.ι X.ι ℂ))
    exact FiniteDimensional.complete ℂ (X ⟶ Y)
  norm_comp_le f g := by
    simpa [mul_comm] using Matrix.l2_opNorm_mul (m g) (m f)
  norm_comp_dagger f := by
    simp [Matrix.l2_opNorm_conjTranspose_mul_self, sq]

/-- The finite-dimensional Hilbert spaces form a C*-category. -/
theorem nonempty_cStarCategory_fh : Nonempty (CStarCategory FH) :=
  ⟨cStarCatMat⟩

open FH in
/-- Nondegeneracy of `cStarCatMat`: the C*-algebra `End(ℂ²)` is noncommutative. -/
theorem exists_comp_ne_comp_fh : ∃ f g : FH.mk (Fin 2) ⟶ FH.mk (Fin 2), f ≫ g ≠ g ≫ f :=
  ⟨ofM !![0, 1; 0, 0], ofM !![0, 0; 1, 0], fun h => by
    have := congrFun (congrFun (congrArg m h) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this⟩

namespace FH

open MonoidalCategory
open scoped Kronecker

/-- The permutation matrix of a bijection of bases. -/
def pm {α β : Type} [DecidableEq α] (e : α ≃ β) : Matrix β α ℂ :=
  fun b a => if a = e.symm b then 1 else 0

theorem pm_mul {α β γ : Type} [Fintype α] [DecidableEq α] (e : α ≃ β) (A : Matrix α γ ℂ) :
    pm e * A = A.submatrix e.symm id := by
  ext b c
  simp [pm, Matrix.mul_apply]

theorem mul_pm {α β γ : Type} [Fintype β] [DecidableEq α] (A : Matrix γ β ℂ) (e : α ≃ β) :
    A * pm e = A.submatrix id e := by
  ext c a
  simp only [pm, Matrix.mul_apply, Matrix.submatrix_apply, id, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (e a)]
  · simp
  · intro b _ hb
    rw [if_neg]
    rintro rfl
    simp at hb
  · simp

theorem pm_mul_pm {α β γ : Type} [Fintype β] [DecidableEq α] [DecidableEq β] (e : β ≃ γ)
    (f : α ≃ β) : pm e * pm f = pm (f.trans e) := by
  rw [pm_mul]
  ext c a
  rfl

theorem pm_refl {α : Type} [DecidableEq α] : pm (Equiv.refl α) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [pm]
  · simp [pm, Matrix.one_apply, h, Ne.symm h]

theorem pm_symm_mul_pm {α β : Type} [Fintype β] [Fintype α] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : pm e.symm * pm e = 1 := by
  rw [pm_mul_pm, Equiv.self_trans_symm, pm_refl]

theorem pm_mul_pm_symm {α β : Type} [Fintype β] [Fintype α] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) : pm e * pm e.symm = 1 := by
  rw [pm_mul_pm, Equiv.symm_trans_self, pm_refl]

theorem pm_conjTranspose {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (pm e)ᴴ = pm e.symm := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pm, Equiv.symm_symm]
  split_ifs <;> simp_all [Equiv.eq_symm_apply]

theorem one_kronecker_pm {α β γ : Type} [DecidableEq α] [DecidableEq γ] (e : α ≃ β) :
    (1 : Matrix γ γ ℂ) ⊗ₖ pm e = pm ((Equiv.refl γ).prodCongr e) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.kroneckerMap_apply, pm, Matrix.one_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem pm_kronecker_one {α β γ : Type} [DecidableEq α] [DecidableEq γ] (e : α ≃ β) :
    pm e ⊗ₖ (1 : Matrix γ γ ℂ) = pm (e.prodCongr (Equiv.refl γ)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.kroneckerMap_apply, pm, Matrix.one_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The unitary isomorphism of a bijection of bases. -/
def isoOfEquiv {X Y : FH} (e : X.ι ≃ Y.ι) : X ≅ Y where
  hom := ofM (pm e)
  inv := ofM (pm e.symm)
  hom_inv_id := hom_ext (pm_symm_mul_pm e)
  inv_hom_id := hom_ext (pm_mul_pm_symm e)

section Coherence

variable {w x y z x' y' z' : Type} [Fintype w] [Fintype x] [Fintype y] [Fintype z]
  [DecidableEq w] [DecidableEq x] [DecidableEq y] [DecidableEq z]
  [Fintype x'] [Fintype y'] [Fintype z'] [DecidableEq x'] [DecidableEq y'] [DecidableEq z']

theorem kronecker_eq_mul (A : Matrix x' x ℂ) (B : Matrix y' y ℂ) :
    A ⊗ₖ B = ((1 : Matrix x' x' ℂ) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix y y ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem pm_assoc_naturality (A : Matrix x' x ℂ) (B : Matrix y' y ℂ) (C : Matrix z' z ℂ) :
    pm (Equiv.prodAssoc x' y' z') * ((A ⊗ₖ B) ⊗ₖ C) =
      (A ⊗ₖ (B ⊗ₖ C)) * pm (Equiv.prodAssoc x y z) := by
  rw [pm_mul, mul_pm]
  ext ⟨a, b, c⟩ ⟨⟨d, e⟩, f⟩
  simp [Matrix.kroneckerMap_apply, mul_assoc]

theorem pm_punitProd_naturality (A : Matrix x' x ℂ) :
    pm (Equiv.punitProd x') * ((1 : Matrix Unit Unit ℂ) ⊗ₖ A) = A * pm (Equiv.punitProd x) := by
  rw [pm_mul, mul_pm]
  ext b ⟨⟨⟩, a⟩
  simp [Matrix.kroneckerMap_apply]

theorem pm_prodPUnit_naturality (A : Matrix x' x ℂ) :
    pm (Equiv.prodPUnit x') * (A ⊗ₖ (1 : Matrix Unit Unit ℂ)) = A * pm (Equiv.prodPUnit x) := by
  rw [pm_mul, mul_pm]
  ext b ⟨a, ⟨⟩⟩
  simp [Matrix.kroneckerMap_apply]

theorem pm_pentagon :
    (1 : Matrix w w ℂ) ⊗ₖ pm (Equiv.prodAssoc x y z) * pm (Equiv.prodAssoc w (x × y) z) *
        (pm (Equiv.prodAssoc w x y) ⊗ₖ (1 : Matrix z z ℂ)) =
      pm (Equiv.prodAssoc w x (y × z)) * pm (Equiv.prodAssoc (w × x) y z) := by
  rw [one_kronecker_pm, pm_kronecker_one, pm_mul_pm, pm_mul_pm, pm_mul_pm]
  ext b a
  rfl

theorem pm_triangle :
    (1 : Matrix x x ℂ) ⊗ₖ pm (Equiv.punitProd y) * pm (Equiv.prodAssoc x Unit y) =
      pm (Equiv.prodPUnit x) ⊗ₖ (1 : Matrix y y ℂ) := by
  rw [one_kronecker_pm, pm_kronecker_one, pm_mul_pm]
  ext b a
  rfl

theorem pm_conj_mul (e : x ≃ y) : (pm e)ᴴ * pm e = 1 := by
  rw [pm_conjTranspose, pm_symm_mul_pm]

theorem pm_mul_conj (e : x ≃ y) : pm e * (pm e)ᴴ = 1 := by
  rw [pm_conjTranspose, pm_mul_pm_symm]

end Coherence

/-- The tensor product is the Kronecker product. -/
instance monoidalStruct : MonoidalCategoryStruct FH where
  tensorObj X Y := ⟨X.ι × Y.ι⟩
  whiskerLeft X _ _ f := ofM ((1 : Matrix X.ι X.ι ℂ) ⊗ₖ m f)
  whiskerRight f Y := ofM (m f ⊗ₖ (1 : Matrix Y.ι Y.ι ℂ))
  tensorHom f g := ofM (m f ⊗ₖ m g)
  tensorUnit := ⟨Unit⟩
  associator X Y Z := isoOfEquiv (Equiv.prodAssoc X.ι Y.ι Z.ι)
  leftUnitor X := isoOfEquiv (Equiv.punitProd X.ι)
  rightUnitor X := isoOfEquiv (Equiv.prodPUnit X.ι)

@[simp] theorem m_whiskerLeft (X : FH) {Y Z : FH} (f : Y ⟶ Z) :
    m (X ◁ f) = (1 : Matrix X.ι X.ι ℂ) ⊗ₖ m f := rfl
@[simp] theorem m_whiskerRight {X Y : FH} (f : X ⟶ Y) (Z : FH) :
    m (f ▷ Z) = m f ⊗ₖ (1 : Matrix Z.ι Z.ι ℂ) := rfl
@[simp] theorem m_tensorHom {X₁ Y₁ X₂ Y₂ : FH} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    m (f ⊗ₘ g) = m f ⊗ₖ m g := rfl

/-- `Mat` is monoidal. -/
instance monoidal : MonoidalCategory FH where
  tensorHom_def f g := hom_ext (kronecker_eq_mul (m f) (m g))
  id_tensorHom_id _ _ := hom_ext Matrix.one_kronecker_one
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    hom_ext (Matrix.mul_kronecker_mul (m g₁) (m f₁) (m g₂) (m f₂)).symm
  whiskerLeft_id _ _ := hom_ext Matrix.one_kronecker_one
  id_whiskerRight _ _ := hom_ext Matrix.one_kronecker_one
  associator_naturality f₁ f₂ f₃ := hom_ext (pm_assoc_naturality (m f₁) (m f₂) (m f₃))
  leftUnitor_naturality f := hom_ext (pm_punitProd_naturality (m f))
  rightUnitor_naturality f := hom_ext (pm_prodPUnit_naturality (m f))
  pentagon _ _ _ _ := hom_ext pm_pentagon
  triangle _ _ := hom_ext pm_triangle

/-- `⊗` is bilinear. -/
instance monoidalPreadditive : MonoidalPreadditive FH where
  whiskerLeft_zero := hom_ext (Matrix.kronecker_zero _)
  zero_whiskerRight := hom_ext (Matrix.zero_kronecker _)
  whiskerLeft_add f g := hom_ext (Matrix.kronecker_add _ (m f) (m g))
  add_whiskerRight f g := hom_ext (Matrix.add_kronecker (m f) (m g) _)

/-- `⊗` is `ℂ`-bilinear. -/
instance monoidalLinear : MonoidalLinear ℂ FH where
  whiskerLeft_smul _ _ _ r f := hom_ext (Matrix.kronecker_smul r _ (m f))
  smul_whiskerRight r _ _ f _ := hom_ext (Matrix.smul_kronecker r (m f) _)

/-- `Mat` is dagger monoidal: `(f ⊗ g)* = f* ⊗ g*`, and the coherence isomorphisms are
permutation matrices, hence unitary. -/
instance isDaggerMonoidal : IsDaggerMonoidal FH where
  dagger_tensorHom f g := hom_ext (Matrix.conjTranspose_kronecker (m f) (m g))
  isUnitary_associator _ _ _ := ⟨hom_ext (pm_conj_mul _), hom_ext (pm_mul_conj _)⟩
  isUnitary_leftUnitor _ := ⟨hom_ext (pm_conj_mul _), hom_ext (pm_mul_conj _)⟩
  isUnitary_rightUnitor _ := ⟨hom_ext (pm_conj_mul _), hom_ext (pm_mul_conj _)⟩

/-- The functor `ℂ^ι ↦ (ι → ℂ)` to vector spaces. -/
def toVec : FH ⥤ FGModuleCat.{0} ℂ where
  obj X := FGModuleCat.of ℂ (X.ι → ℂ)
  map f := FGModuleCat.ofHom (m f).mulVecLin
  map_id _ := FGModuleCat.hom_ext Matrix.mulVecLin_one
  map_comp f g := FGModuleCat.hom_ext (Matrix.mulVecLin_mul (m g) (m f))

instance : toVec.Faithful where
  map_injective {X Y _ _} h := hom_ext ((Matrix.toLin' (R := ℂ) (m := Y.ι) (n := X.ι)).injective
    (congrArg (fun f => f.hom.hom) h))

instance : toVec.Full where
  map_surjective f := ⟨ofM (LinearMap.toMatrix' f.hom.hom),
    FGModuleCat.hom_ext (Matrix.toLin'_toMatrix' f.hom.hom)⟩

instance : toVec.EssSurj where
  mem_essImage V := ⟨⟨Fin (Module.finrank ℂ V)⟩,
    ⟨(Module.finBasis ℂ V).equivFun.symm.toFGModuleCatIso⟩⟩

instance : toVec.IsEquivalence where

instance : toVec.Additive where
  map_add {_ _ f g} := FGModuleCat.hom_ext (Matrix.mulVecLin_add (m f) (m g))

instance : toVec.Linear ℂ where
  map_smul f c := FGModuleCat.hom_ext (map_smul Matrix.toLin' c (m f))

/-- `Mat` is equivalent to the category of finite-dimensional vector spaces. -/
theorem isLocallyFinite : TensorCat.IsLocallyFinite ℂ FH := by
  have : toVec.asEquivalence.functor.Additive := inferInstanceAs toVec.Additive
  have : toVec.asEquivalence.functor.Linear ℂ := inferInstanceAs (toVec.Linear ℂ)
  exact (TensorCat.isLocallyFinite_congr ℂ toVec.asEquivalence).2
    TensorCat.fgModuleCat_isLocallyFinite

/-- `∑ eᵢ ⊗ eᵢ` as a column. -/
def diag (α : Type) [DecidableEq α] : Matrix (α × α) Unit ℂ :=
  fun p _ => if p.1 = p.2 then 1 else 0

section Dual

variable {α : Type} [Fintype α] [DecidableEq α]

theorem diag_zigzag_left :
    ((diag α).transpose ⊗ₖ (1 : Matrix α α ℂ)) * pm (Equiv.prodAssoc α α α).symm *
      ((1 : Matrix α α ℂ) ⊗ₖ diag α) = pm (Equiv.punitProd α).symm * pm (Equiv.prodPUnit α) := by
  rw [mul_pm, pm_mul]
  ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩
  simp [Matrix.mul_apply, diag, pm, Fintype.sum_prod_type, Matrix.one_apply, eq_comm]

theorem diag_zigzag_right :
    ((1 : Matrix α α ℂ) ⊗ₖ (diag α).transpose) * pm (Equiv.prodAssoc α α α) *
      (diag α ⊗ₖ (1 : Matrix α α ℂ)) = pm (Equiv.prodPUnit α).symm * pm (Equiv.punitProd α) := by
  rw [mul_pm, pm_mul]
  ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩
  simp [Matrix.mul_apply, diag, pm, Fintype.sum_prod_type, Matrix.one_apply, eq_comm]

end Dual

/-- `ℂ^ι` is its own dual, by `∑ eᵢ ⊗ eᵢ` and `eᵢ ⊗ eⱼ ↦ δᵢⱼ`. -/
@[instance_reducible]
def pairing (X : FH) : ExactPairing X X where
  coevaluation' := ofM (diag X.ι)
  evaluation' := ofM (diag X.ι).transpose
  coevaluation_evaluation' := hom_ext diag_zigzag_left
  evaluation_coevaluation' := hom_ext diag_zigzag_right

end FH

open FH in
/-- Inhabitant: `Mat` (finite-dimensional Hilbert spaces `ℂ^ι`, EGNO §9.18.4) with the Kronecker
product `ℂ^X ⊗ ℂ^Y = ℂ^(X × Y)`, unit `ℂ = ℂ^1`, permutation matrices as associator and unitors,
the conjugate transpose and the L2 operator norm (`cStarCatMat`) is a C*-tensor category, with
`End(𝟙) = M₁(ℂ) = ℂ`. It is not degenerate: `End(ℂ²) = M₂(ℂ)` is noncommutative
(`exists_comp_ne_comp_fh`), unlike the graded lines `ZL`, whose hom spaces are at most lines.
Catalogue: qt-def-c-tensor-category. -/
def cStarTMat : CStarTensorCategory FH where
  toCStarCategory := cStarCatMat
  toIsDaggerMonoidal := isDaggerMonoidal
  toIsLocallyFinite := isLocallyFinite
  rigid := ⟨{ rightDual := fun X => { rightDual := X, exact := pairing X }
              leftDual := fun X => { leftDual := X, exact := pairing X } }⟩
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  unit_end := by
    have h : ∀ a : ℂ, m (algebraMap ℂ (End (𝟙_ FH)) a) () () = a := fun a => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact mul_one a
    exact ⟨fun a b hab => by rw [← h a, hab, h b], fun f => ⟨m f () (), hom_ext (by
      ext ⟨⟩ ⟨⟩; exact h _)⟩⟩

end Mat

end CategoryTheory.CompactQuantumGroupSanity
