/-
The state sum of a triangulated bordism between the comparisons of colourings.
-/
import Canon.DefectTQFT.Proofs.PL.FullBordism
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Colours
import Canon.Lemmas.StateSum.Bridge
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.BordismStateSum

/-!
# The Turaev–Viro state sum between the comparisons of colourings

Between the comparisons of colourings the state sum of a triangulated bordism is a sum over the
colourings of the bordism in which `φ` enters to twice the number of vertices less those in the
ends and `ψ` once at an edge in an end and twice at an edge inside: the weights at the two ends
are moved back to half at each.

Everything here is a helper for the comparison of the orbifold with the Turaev–Viro theory.

## Main results

* `DefectTQFT.Comparison.ofColourings_stateSum_toColourings`: the composite as such a sum.
-/

open CategoryTheory MonoidalCategory Finset PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT.Comparison

open Diagonal DualCells

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The trace of an identity is the scalar of the dimension. -/
theorem sphericalTrace_id_of_dim_eq {X : C} {r : k}
    (h : PivotalCategoryB.dim X = r • 𝟙 (𝟙_ C)) : StateSum.sphericalTrace k X (𝟙 X) = r := by
  have hu := IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)
  rw [StateSum.sphericalTrace_apply]
  refine hu.injective ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact (TensorCat.endScalar_smul_id_eq hu _).trans h

variable {n : ℕ} {S : Fin n → C} {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ} {φ : kˣ}

/-- The inverse dimension of the category is the square of `φ`. -/
theorem categoryDim_inv_eq (hφ : (φ : k) ^ 2 * IsAdditiveSpherical.categoryDim k C = 1)
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i)) :
    (PivotalCategoryB.categoryDim k fun i => (simples hS i : C))⁻¹ = (φ : k) ^ 2 := by
  rw [show (fun i => (simples hS i : C)) = S from rfl,
    ← IsAdditiveSpherical.categoryDim_eq_of_complete hS hS_ne hS_all]
  exact inv_eq_of_mul_eq_one_left hφ

section Restricts

variable {V U : Type} [LinearOrder V] [Fintype V] [LinearOrder U] [Fintype U]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex U} {ι : U → V}

/-- The image of an edge. -/
def edgeImage (hι : StrictMono ι) (hmem : ∀ s ∈ L.faces, s.image ι ∈ K.faces) (e : L.OrdEdge) :
    K.OrdEdge :=
  ⟨(ι e.1.1, ι e.1.2), hι e.2.1,
    by simpa [image_insert, image_singleton] using hmem _ e.2.2⟩

omit [Fintype V] [Fintype U] in
/-- A colouring has one restriction along a map that keeps the order and the simplices. -/
theorem restricts_unique (hι : StrictMono ι) (hmem : ∀ s ∈ L.faces, s.image ι ∈ K.faces)
    {c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n))}
    {a b : Colouring k (simples hS) L fun _ => (univ : Finset (Fin n))}
    (ha : Restricts ι c a) (hb : Restricts ι c b) : a = b := by
  obtain ⟨ℓ, i⟩ := a
  obtain ⟨ℓ', i'⟩ := b
  obtain rfl : ℓ = ℓ' := funext fun e =>
    Subtype.ext ((ha.1 e (edgeImage hι hmem e) rfl).symm.trans
      (hb.1 e (edgeImage hι hmem e) rfl))
  refine congrArg (Sigma.mk ℓ) (funext fun t => Fin.ext ?_)
  let t' : K.OrdTriangle := ⟨(ι t.1.1, ι t.1.2.1, ι t.1.2.2), hι t.2.1, hι t.2.2.1,
    by simpa [image_insert, image_singleton] using hmem _ t.2.2.2⟩
  exact (ha.2 t t' rfl).symm.trans (hb.2 t t' rfl)

omit [Fintype V] in
open Classical in
/-- The product over the edges of a restriction is that over the images of the edges. -/
theorem prod_restricts (hι : StrictMono ι) (hmem : ∀ s ∈ L.faces, s.image ι ∈ K.faces)
    [Fintype K.OrdEdge] {c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n))}
    {a : Colouring k (simples hS) L fun _ => (univ : Finset (Fin n))} (ha : Restricts ι c a) :
    ∏ᶠ e : L.OrdEdge, ψ (a.1 e).1 =
      ∏ e : K.OrdEdge, if ∃ e₀ : L.OrdEdge, e.1 = (ι e₀.1.1, ι e₀.1.2) then ψ (c.1 e).1
        else 1 := by
  have : Finite L.OrdEdge := Subtype.finite
  let := Fintype.ofFinite L.OrdEdge
  have hinj : Function.Injective (edgeImage hι hmem) := fun e e' h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (hι.injective h₁) (hι.injective h₂))
  rw [finprod_eq_prod_of_fintype]
  refine Fintype.prod_of_injective _ hinj _ _ (fun e he => if_neg ?_) fun e => ?_
  · exact fun ⟨e₀, h⟩ => he ⟨e₀, Subtype.ext h.symm⟩
  · rw [if_pos ⟨e, rfl⟩]
    exact congrArg ψ (ha.1 e _ rfl).symm

end Restricts

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- An edge lies in an end just if it is the image of an edge of one. -/
theorem mem_endFaces_iff_exists_ordEdge (t : BordismTriangulation W τ₁ τ₂)
    (e : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    {e.1.1, e.1.2} ∈ t.endFaces ↔
      (∃ e₀ : τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
        e.1 = (t.inVertex e₀.1.1, t.inVertex e₀.1.2)) ∨
      ∃ e₀ : τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
        e.1 = (t.outVertex e₀.1.1, t.outVertex e₀.1.2) := by
  classical
  have key : ∀ {N : ℕ} {L : PreAbstractSimplicialComplex (Fin N)}
      {ι : Fin N → Fin t.toTriangulation.numVertices} (hι : StrictMono ι)
      (hmem : ∀ s ∈ L.faces,
        s.image ι ∈ t.toTriangulation.complex.toPreAbstractSimplicialComplex.faces),
      (∃ r ∈ L.faces, r.image ι = {e.1.1, e.1.2}) ↔
        ∃ e₀ : L.OrdEdge, e.1 = (ι e₀.1.1, ι e₀.1.2) := by
    intro N L ι hι hmem
    refine ⟨fun ⟨r, hr, he⟩ => ?_, fun ⟨e₀, he⟩ => ⟨{e₀.1.1, e₀.1.2}, e₀.2.2, by simp [he]⟩⟩
    have hc : r.card = 2 := by
      rw [← card_image_of_injective r hι.injective, he, card_pair e.2.1.ne]
    obtain ⟨e₀, rfl⟩ := exists_ordEdge hc hr
    refine ⟨e₀, congrArg Subtype.val (ordEdge_ext (e' := edgeImage hι hmem e₀) ?_)⟩
    simpa [edgeImage, image_insert] using he.symm
  rw [← key t.strictMono_inVertex t.inVertex_mem, ← key t.strictMono_outVertex t.outVertex_mem]
  rfl

open Classical in
/-- **The Turaev–Viro state sum between the comparisons**: a sum over the colourings of the
bordism with the insertions split evenly between the two ends. -/
theorem ofColourings_stateSum_toColourings (hC : IsSemisimpleSpherical k C)
    (hψ : ∀ i, PivotalCategoryB.dim (S i) = ((ψ i : k) ^ 2) • 𝟙 (𝟙_ C))
    (hφ : (φ : k) ^ 2 * IsAdditiveSpherical.categoryDim k C = 1)
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (t : BordismTriangulation W τ₁ τ₂) (O₁ O₂ : StratifiedComplex (trivialRTLabel k) 1)
    (r₁ : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => (univ : Finset (Fin n))) → τ₁.Colouring k (simples hS))
    (r₂ : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => (univ : Finset (Fin n))) → τ₂.Colouring k (simples hS))
    (h₁ : ∀ c, Restricts t.inVertex c (r₁ c)) (h₂ : ∀ c, Restricts t.outVertex c (r₂ c))
    (g : ObjectColouring O₁ → k) (y : ObjectColouring O₂) :
    ofColourings hS ψ φ τ₂ O₂ (Matrix.mulVecLin (t.stateSum (simples hS))
        (toColourings hS ψ φ τ₁ O₁ g)) y =
      ∑ᶠ x : ObjectColouring O₁,
        (((φ ^ (2 * (t.toTriangulation.numVertices : ℤ) - τ₁.toTriangulation.numVertices -
            τ₂.toTriangulation.numVertices) : kˣ) : k) *
          ∑ c : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
              (fun _ => (univ : Finset (Fin n))),
            ((∏ᶠ e : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
              ψ (c.1 e).1 ^ (if {e.1.1, e.1.2} ∈ t.endFaces then (1 : ℤ) else 2) : kˣ) : k) *
            (∏ᶠ σ : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
              (StateSum.categoryModel k C).tetrahedronWeight
                (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d))
                (t.toTriangulation.signedOrderings fun s => -t.sign s)
                (fun e => simples hS (c.1 e).1) c.2 σ) *
            (inKernel ψ φ τ₁ x (r₁ c) * outKernel ψ φ τ₂ y (r₂ c))) * g x := by
  have : Finite t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    Subtype.finite
  let := Fintype.ofFinite t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge
  let := Fintype.ofFinite (ObjectColouring O₁)
  set T : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => (univ : Finset (Fin n))) → k := fun c =>
    ∏ᶠ σ : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      (StateSum.categoryModel k C).tetrahedronWeight
        (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d))
        (t.toTriangulation.signedOrderings fun s => -t.sign s)
        (fun e => simples hS (c.1 e).1) c.2 σ
  set N := t.toTriangulation.numVertices
  set N₂ := τ₂.toTriangulation.numVertices
  -- the weight of an edge outside the outgoing end
  set E : Colouring k (simples hS) t.toTriangulation.complex.toPreAbstractSimplicialComplex
      (fun _ => (univ : Finset (Fin n))) → kˣ := fun c => φ ^ (2 * (N - N₂)) *
    ∏ e : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
      if ∃ e₀ : τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
        e.1 = (t.outVertex e₀.1.1, t.outVertex e₀.1.2) then 1 else ψ (c.1 e).1 ^ 2 with hE
  have hS_unique : ∀ X : C, IsSimpleObject k X → ∃! i, Nonempty (X ≅ (simples hS i : C)) :=
    fun X hX => by
      obtain ⟨i, ⟨e⟩⟩ := hS_all X hX
      exact ⟨i, ⟨e⟩, fun j ⟨e'⟩ => hS_ne j i ⟨e'.symm ≪≫ e⟩⟩
  have hfin : IsFiniteSemisimpleSpherical k C := ⟨hC, (Set.finite_range fun i =>
    (⟦(simples hS i : C)⟧ : Quotient (isIsomorphicSetoid C))).subset fun _ ⟨X, hX, hq⟩ =>
      (hS_unique X hX).exists.imp fun _ h => (Quotient.sound h).symm.trans hq⟩
  have hM : ∀ c₂ c₁, t.stateSum (simples hS) c₂ c₁ =
      ∑ c, if r₁ c = c₁ ∧ r₂ c = c₂ then T c * (E c : k) else 0 := fun c₂ c₁ => by
    rw [FurtherTheory.BordismStateSum.stateSum_eq_relativeStateSum t hfin hS_unique
      fun h0 => by simp [h0] at hφ]
    unfold relativeStateSum
    rw [colourDim_univ, categoryDim_inv_eq hφ hS_ne hS_all, Fintype.card_fin, Fintype.card_fin,
      mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_ite, mul_zero]
    refine if_congr ⟨fun ⟨ha, hb⟩ => ?_, ?_⟩ ?_ rfl
    · exact ⟨restricts_unique t.strictMono_inVertex t.inVertex_mem (h₁ c) ha,
        restricts_unique t.strictMono_outVertex t.outVertex_mem (h₂ c) hb⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨h₁ c, h₂ c⟩
    · refine (mul_left_comm _ _ _).trans (congrArg₂ (· * ·) rfl ?_)
      simp only [hE]
      rw [finprod_eq_prod_of_fintype, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_prod,
        pow_mul]
      refine congrArg _ (prod_congr rfl fun e _ => ?_)
      split_ifs
      · rfl
      · rw [Units.val_pow_eq_pow_val, sphericalTrace_id_of_dim_eq (hψ _)]
  -- the weights at the two ends even out
  have key : ∀ (p q r s : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge → kˣ)
      (a b d : kˣ), (∀ e, p e * q e * (r e)⁻¹ = s e) →
      a * (∏ e, p e) * (b * ∏ e, q e) * (d * ∏ e, r e)⁻¹ = a * b * d⁻¹ * ∏ e, s e := by
    intro p q r s a b d h
    rw [← prod_congr rfl fun e _ => h e, prod_mul_distrib, prod_mul_distrib, prod_inv_distrib,
      mul_inv]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hweight : ∀ c, E c * surfaceWeight ψ φ τ₂ (r₂ c) * (surfaceWeight ψ φ τ₁ (r₁ c))⁻¹ =
      φ ^ (2 * (N : ℤ) - τ₁.toTriangulation.numVertices - N₂) *
        ∏ᶠ e : t.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
          ψ (c.1 e).1 ^ (if {e.1.1, e.1.2} ∈ t.endFaces then (1 : ℤ) else 2) := fun c => by
    have hN : N₂ ≤ N := by
      simpa using Fintype.card_le_of_injective _ t.strictMono_outVertex.injective
    have hφpow : φ ^ (2 * (N : ℤ) - τ₁.toTriangulation.numVertices - N₂) =
        φ ^ (2 * (N - N₂)) * φ ^ N₂ * (φ ^ τ₁.toTriangulation.numVertices)⁻¹ := by
      simp only [← zpow_natCast, ← zpow_neg, ← zpow_add]
      push_cast [hN]
      ring_nf
    rw [hE, surfaceWeight, surfaceWeight,
      prod_restricts t.strictMono_outVertex t.outVertex_mem (h₂ c),
      prod_restricts t.strictMono_inVertex t.inVertex_mem (h₁ c), finprod_eq_prod_of_fintype,
      hφpow]
    refine key _ _ _ _ _ _ _ fun e => ?_
    rw [mem_endFaces_iff_exists_ordEdge]
    by_cases hin : ∃ e₀ : τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
        e.1 = (t.inVertex e₀.1.1, t.inVertex e₀.1.2)
    · have hout : ¬ ∃ e₀ : τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
          e.1 = (t.outVertex e₀.1.1, t.outVertex e₀.1.2) := fun ⟨e₀, he⟩ => by
        obtain ⟨e₁, he₁⟩ := hin
        exact t.inVertex_ne_outVertex _ _ (congrArg Prod.fst (he₁.symm.trans he))
      rw [if_pos hin, if_neg hout, if_neg hout, if_pos (Or.inl hin), zpow_one, mul_one, sq,
        mul_inv_cancel_right]
    · rw [if_neg hin, inv_one, mul_one]
      by_cases hout : ∃ e₀ : τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
          e.1 = (t.outVertex e₀.1.1, t.outVertex e₀.1.2)
      · rw [if_pos hout, if_pos hout, if_pos (Or.inr hout), zpow_one, one_mul]
      · rw [if_neg hout, if_neg hout, if_neg (not_or_intro hin hout), mul_one]
        exact (zpow_natCast _ 2).symm
  -- the sums
  simp only [ofColourings, toColourings, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hM, finsum_eq_sum_of_fintype, sum_mul,
    mul_sum, ite_mul, mul_ite, zero_mul, mul_zero, ite_and]
  refine ((sum_congr rfl fun c₂ _ => sum_comm).trans sum_comm).trans
    (sum_congr rfl fun x _ => ?_)
  refine ((sum_congr rfl fun c₂ _ => sum_comm).trans sum_comm).trans
    (sum_congr rfl fun c _ => ?_)
  simp only [sum_ite_eq, mem_univ, if_true]
  have h := congrArg (Units.val : kˣ → k) (hweight c)
  rw [finprod_eq_prod_of_fintype] at h ⊢
  simp only [hE, Units.val_mul, N, N₂] at h ⊢
  linear_combination (T c * inKernel ψ φ τ₁ x (r₁ c) * outKernel ψ φ τ₂ y (r₂ c) * g x) * h

end DefectTQFT.Comparison

end
