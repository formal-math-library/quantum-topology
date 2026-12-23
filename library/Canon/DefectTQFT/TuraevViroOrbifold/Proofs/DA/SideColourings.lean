import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Gauge
import Canon.Lemmas.DefectTQFT.TrivialRT.DA.MoveSum
import Canon.Lemmas.DefectTQFT.TuraevViro.Uniqueness

/-!
# The sum over the colourings of a side of a move

The weights of the colours of a side of a Pachner move are those of the relative state sum of
the side to its seam, once the square roots on the seam are taken out.

## Main results

* `DefectTQFT.sum_colourings_side`: the sum over the colourings of a side, sorted by their
  restrictions to the seam, is made of relative state sums.
-/

open CategoryTheory MonoidalCategory Finset PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT

open Comparison

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)} {ψ : Fin n → kˣ} {φ : kˣ}

/-- A colouring has one restriction to a subcomplex. -/
theorem restricts_id_unique {N : ℕ} {K L : PreAbstractSimplicialComplex (Fin N)}
    (hLK : ∀ s ∈ L.faces, s ∈ K.faces)
    {c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n))}
    {a b : Colouring k (simples hS) L fun _ => (univ : Finset (Fin n))}
    (ha : Restricts id c a) (hb : Restricts id c b) : a = b := by
  obtain ⟨la, sa⟩ := a
  obtain ⟨lb, sb⟩ := b
  obtain rfl : la = lb := funext fun e => Subtype.ext
    ((ha.1 e ⟨e.1, e.2.1, hLK _ e.2.2⟩ rfl).symm.trans (hb.1 e ⟨e.1, e.2.1, hLK _ e.2.2⟩ rfl))
  obtain rfl : sa = sb := funext fun t => Fin.ext
    ((ha.2 t ⟨t.1, t.2.1, t.2.2.1, hLK _ t.2.2.2⟩ rfl).symm.trans
      (hb.2 t ⟨t.1, t.2.1, t.2.2.1, hLK _ t.2.2.2⟩ rfl))
  rfl

open Classical in
/-- Weight two on all edges is weight one on those of a subcomplex and two on the others, times
weight one on the subcomplex. -/
theorem prod_edgeWeight_mul {N : ℕ} {K L : PreAbstractSimplicialComplex (Fin N)}
    (hLK : ∀ s ∈ L.faces, s ∈ K.faces)
    {c : Colouring k (simples hS) K fun _ => (univ : Finset (Fin n))}
    {a : Colouring k (simples hS) L fun _ => (univ : Finset (Fin n))} (ha : Restricts id c a) :
    (∏ᶠ e : K.OrdEdge, ψ (c.1 e).1 ^ (if {e.1.1, e.1.2} ∈ L.faces then (1 : ℤ) else 2)) *
        ∏ᶠ e : L.OrdEdge, ψ (a.1 e).1 = ∏ᶠ e : K.OrdEdge, ψ (c.1 e).1 ^ (2 : ℤ) := by
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite L.OrdEdge := Subtype.finite
  let := Fintype.ofFinite K.OrdEdge
  let := Fintype.ofFinite L.OrdEdge
  simp only [finprod_eq_prod_of_fintype]
  rw [show (∏ e : L.OrdEdge, ψ (a.1 e).1) =
      ∏ e ∈ univ.filter fun e : K.OrdEdge => {e.1.1, e.1.2} ∈ L.faces, ψ (c.1 e).1 from
    prod_bij (fun e _ => ⟨e.1, e.2.1, hLK _ e.2.2⟩) (fun e _ => mem_filter.2 ⟨mem_univ _, e.2.2⟩)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : K.OrdEdge => x.1) h))
      (fun e he => ⟨⟨e.1, e.2.1, (mem_filter.1 he).2⟩, mem_univ _, rfl⟩)
      (fun e _ => congrArg ψ (ha.1 e _ rfl).symm),
    prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  split_ifs
  · rw [zpow_one, ← sq, ← zpow_natCast]; rfl
  · rw [mul_one]

open Classical in
/-- **The sum over the colourings of a side**, sorted by their restrictions to the seam, is made
of relative state sums, with half of the weights left on the seam. -/
theorem sum_colourings_side
    (hψ : ∀ i, PivotalCategoryB.dim (S i) = ((ψ i : k) ^ 2) • 𝟙 (𝟙_ C))
    (hφ : (φ : k) ^ 2 * IsAdditiveSpherical.categoryDim k C = 1)
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    {T : Finset (Fin 5)} (hT : T.Nonempty) (L : PreAbstractSimplicialComplex (Fin 5))
    (hL : L = simplexBoundarySeam 3 T) (P : Set (Fin 4 → Fin 5))
    (G : Colouring k (simples hS) (simplexBoundaryBall 3 T) (fun _ => (univ : Finset (Fin n))) → k)
    (F : Colouring k (simples hS) L (fun _ => (univ : Finset (Fin n))) → k)
    (hGF : ∀ c c₀, Restricts id c c₀ → G c = F c₀) :
    ((φ ^ (2 * ((univ.filter fun v : Fin 5 => {v} ∈ (simplexBoundaryBall 3 T).faces).card : ℤ) -
        (univ.filter fun v : Fin 5 => {v} ∈ L.faces).card) : kˣ) : k) *
      ∑ c : Colouring k (simples hS) (simplexBoundaryBall 3 T)
          (fun _ => (univ : Finset (Fin n))),
        ((∏ᶠ e : (simplexBoundaryBall 3 T).OrdEdge,
          ψ (c.1 e).1 ^ (if {e.1.1, e.1.2} ∈ L.faces then (1 : ℤ) else 2) : kˣ) : k) *
        (∏ᶠ σ : (simplexBoundaryBall 3 T).OrdTetrahedron,
          (StateSum.categoryModel k C).tetrahedronWeight
            (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P
            (fun e => simples hS (c.1 e).1) c.2 σ) * G c =
    ∑ c₀ : Colouring k (simples hS) L (fun _ => (univ : Finset (Fin n))),
      ((φ ^ (-((univ.filter fun v : Fin 5 => {v} ∈ L.faces).card : ℤ)) *
          (∏ᶠ e : L.OrdEdge, ψ (c₀.1 e).1)⁻¹ : kˣ) : k) * F c₀ *
        ∑ c₁ : Colouring k (simples hS) (⊥ : PreAbstractSimplicialComplex (Fin 0))
            (fun _ => (univ : Finset (Fin n))),
          PivotalCategoryB.categoryDim k S ^ (if T.card = 1 then 1 else 0) *
            relativeStateSum k (simples hS) univ
              (simplexBoundaryBall 3 T) (fun _ => univ) P
              L (fun _ => univ) id
              (⊥ : PreAbstractSimplicialComplex (Fin 0)) (fun _ => univ) Fin.elim0 c₁ c₀ := by
  subst hL
  have hLK : ∀ s ∈ (simplexBoundarySeam 3 T).faces, s ∈ (simplexBoundaryBall 3 T).faces :=
    fun s hs => hs.1
  rw [IsAdditiveSpherical.categoryDim_eq_of_complete hS hS_ne hS_all] at hφ
  set D := PivotalCategoryB.categoryDim k S
  have hD0 : D ≠ 0 := fun h => by simp [h] at hφ
  have hD : D⁻¹ = (φ : k) ^ 2 := inv_eq_of_mul_eq_one_left hφ
  set v := (univ.filter fun v : Fin 5 => {v} ∈ (simplexBoundaryBall 3 T).faces).card with hv
  have hv5 : 5 = (if T.card = 1 then 1 else 0) + v := by
    have hn : (simplexBoundaryBall 3 T).vertices.ncard = v := by
      rw [hv, ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [coe_filter, mem_univ, true_and]
      rfl
    have := five_sub_ncard_vertices hT
    have : v ≤ 5 := (card_filter_le _ _).trans (by simp)
    omega
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun h => one_ne_zero (α := k)
    ((IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)).1
      ((map_one _).trans (h.trans (map_zero _).symm)))
  have hd : ∀ i, StateSum.sphericalTrace k (S i) (𝟙 _) = ((ψ i ^ (2 : ℤ) : kˣ) : k) := fun i => by
    rw [StateSum.sphericalTrace_id, PivotalCategoryB.scalarDim, hψ,
      TensorCat.endScalar_smul_id k h1, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    rfl
  have hDv : ∀ m : ℕ, m = (if T.card = 1 then 1 else 0) + v →
      D ^ (if T.card = 1 then 1 else 0) * D⁻¹ ^ m = ((φ ^ (2 * (v : ℤ)) : kˣ) : k) := fun m hm => by
    rw [hm, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hD0, one_pow, one_mul, hD,
      ← pow_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    push_cast
    rfl
  let c₁ : Colouring k (simples hS) (⊥ : PreAbstractSimplicialComplex (Fin 0))
      (fun _ => (univ : Finset (Fin n))) := ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩
  have : Finite (simplexBoundaryBall 3 T).OrdEdge := Subtype.finite
  let := Fintype.ofFinite (simplexBoundaryBall 3 T).OrdEdge
  have key : ∀ c₀, ∑ c₁ : Colouring k (simples hS) (⊥ : PreAbstractSimplicialComplex (Fin 0))
        (fun _ => (univ : Finset (Fin n))), D ^ (if T.card = 1 then 1 else 0) *
          relativeStateSum k (simples hS) univ (simplexBoundaryBall 3 T) (fun _ => univ) P
            (simplexBoundarySeam 3 T) (fun _ => univ) id
            (⊥ : PreAbstractSimplicialComplex (Fin 0)) (fun _ => univ) Fin.elim0 c₁ c₀ =
      ((φ ^ (2 * (v : ℤ)) : kˣ) : k) *
        ∑ c : Colouring k (simples hS) (simplexBoundaryBall 3 T) (fun _ => (univ : Finset (Fin n))),
          if Restricts id c c₀ then
            (∏ᶠ σ : (simplexBoundaryBall 3 T).OrdTetrahedron,
              (StateSum.categoryModel k C).tetrahedronWeight
                (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P
                (fun e => simples hS (c.1 e).1) c.2 σ) *
            ((∏ᶠ e : (simplexBoundaryBall 3 T).OrdEdge, ψ (c.1 e).1 ^ (2 : ℤ) : kˣ) : k)
          else 0 := by
    intro c₀
    rw [Fintype.sum_eq_single c₁ fun c h => absurd (by
      obtain ⟨l, s⟩ := c
      obtain rfl : l = c₁.1 := funext fun e => e.1.1.elim0
      obtain rfl : s = c₁.2 := funext fun t => t.1.1.elim0
      rfl) h, relativeStateSum, colourDim_univ, Fintype.card_fin, Fintype.card_fin, Nat.sub_zero, ← mul_assoc]
    congr 1
    · exact hDv _ hv5
    · refine sum_congr rfl fun c _ => ?_
      refine if_congr ⟨fun h => h.1, fun h => ⟨h, ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩⟩⟩
        ?_ rfl
      congr 1
      rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Units.coe_prod]
      exact prod_congr rfl fun e _ => by rw [if_neg fun ⟨e₀, _⟩ => e₀.1.1.elim0, hd]
  simp only [key, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨r, hr⟩ := exists_restricts (ι := id) strictMono_id
    (L := simplexBoundarySeam 3 T) (fun s hs => by rw [image_id]; exact hLK s hs) c
  rw [Fintype.sum_eq_single r fun a h => by
    rw [if_neg fun ha => h (restricts_id_unique hLK ha hr), mul_zero, mul_zero], if_pos hr,
    hGF c r hr, ← prod_edgeWeight_mul hLK hr, sub_eq_add_neg, zpow_add]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

end DefectTQFT

end
