/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Congr
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Expansion

/-!
# Moving insertions between triangles

A power of the insertion `ψ` of a surface passes through the copairing on an edge: it may be
moved from a triangle to the one on the other side of an interior edge.

## Main definitions

* `DefectTQFT.GraphChoices.surfaceFactorWith`: the surface factor with given exponents at the
  triangles.

## Main results

* `DefectTQFT.GraphChoices.sum_surfaceFactorWith_moved`: moving a power across one edge.
-/

universe u

open Finset
open scoped TensorProduct

noncomputable section

namespace DefectTQFT

/-- A sum over families that agrees after summing two of the indices agrees. -/
theorem sum_eq_of_two {ι : Type*} [DecidableEq ι] {α : ι → Type*} [Fintype (∀ i, α i)] {i j : ι}
    [Fintype (α i)] [Fintype (α j)] (hij : i ≠ j) {R : Type*} [AddCommMonoid R]
    [Fintype (∀ l : {l : ι // l ≠ i ∧ l ≠ j}, α l)] (F F' : (∀ l, α l) → R)
    (h : ∀ a, ∑ x : α i, ∑ y : α j, F (Function.update (Function.update a i x) j y) =
      ∑ x : α i, ∑ y : α j, F' (Function.update (Function.update a i x) j y)) :
    ∑ a, F a = ∑ a, F' a := by
  let e : (∀ l, α l) ≃ (∀ l : {l : ι // l ≠ i ∧ l ≠ j}, α l) × α i × α j :=
    { toFun := fun a => (fun l => a l, a i, a j)
      invFun := fun p l => if hi : l = i then hi ▸ p.2.1 else
        if hj : l = j then hj ▸ p.2.2 else p.1 ⟨l, hi, hj⟩
      left_inv := fun a => funext fun l => by
        simp only
        split_ifs with hi hj
        · subst hi; rfl
        · subst hj; rfl
        · rfl
      right_inv := fun p => Prod.ext (funext fun l => by simp [l.2.1, l.2.2])
        (Prod.ext (by simp) (by simp [hij.symm])) }
  have hfib : ∀ (G : (∀ l, α l) → R) (p : ∀ l : {l : ι // l ≠ i ∧ l ≠ j}, α l) (x₀ : α i)
      (y₀ : α j), (∑ q : α i × α j, G (e.symm (p, q))) =
        ∑ x : α i, ∑ y : α j,
          G (Function.update (Function.update (e.symm (p, x₀, y₀)) i x) j y) := by
    intro G p x₀ y₀
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg G (funext fun l => ?_)
    simp only [e, Equiv.coe_fn_symm_mk]
    by_cases hi : l = i
    · subst hi; simp [hij]
    · by_cases hj : l = j
      · subst hj; simp [hij.symm]
      · simp [hi, hj]
  rw [← e.symm.sum_comp, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rcases isEmpty_or_nonempty (α i × α j) with h0 | ⟨⟨x₀, y₀⟩⟩
  · rw [univ_eq_empty, sum_empty, sum_empty]
  · rw [hfib F p x₀ y₀, hfib F' p x₀ y₀, h]

namespace SurfaceAlgebra

variable {k : Type u} [Field k] (A : SurfaceAlgebra k)

/-- A central element passes through the contraction with the copairing, also with a factor at
the second leg. -/
theorem lift_copairing_mul_comm (α β : A.carrier →ₗ[k] k) {z : A.carrier}
    (hz : ∀ a, z * a = a * z) (c : A.carrier) :
    ∑ i ∈ range A.rank, α (z * A.vec i) * β (c * A.copairingVec i) =
      ∑ i ∈ range A.rank, α (A.vec i) * β (c * (z * A.copairingVec i)) := by
  have h₁ := A.sum_range_copairing ((LinearMap.mul k k).compl₁₂
    (α ∘ₗ LinearMap.mulLeft k z) (β ∘ₗ LinearMap.mulLeft k c))
  have h₂ := A.sum_range_copairing ((LinearMap.mul k k).compl₁₂ α
    (β ∘ₗ LinearMap.mulLeft k c ∘ₗ LinearMap.mulLeft k z))
  simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.comp_apply,
    LinearMap.mulLeft_apply] at h₁ h₂
  have hl : ∀ e : A.carrier ⊗[k] A.carrier,
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂
        (α ∘ₗ LinearMap.mulLeft k z) (β ∘ₗ LinearMap.mulLeft k c)) e =
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ α (β ∘ₗ LinearMap.mulLeft k c))
        ((z ⊗ₜ[k] 1) * e) := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => rw [map_add, hp, hq, mul_add, map_add]
  have hr : ∀ e : A.carrier ⊗[k] A.carrier,
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ α
        (β ∘ₗ LinearMap.mulLeft k c ∘ₗ LinearMap.mulLeft k z)) e =
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ α (β ∘ₗ LinearMap.mulLeft k c))
        (e * (1 ⊗ₜ[k] z)) := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hz]
    | add p q hp hq => rw [map_add, hp, hq, add_mul, map_add]
  rw [h₁, h₂, hl, hr, A.frobenius.isBimoduleCentral z]

end SurfaceAlgebra

namespace GraphChoices

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}
  (M N : StratifiedComplex (trivialRTLabel k) 1) (fi fo : ℕ → ℕ)

/-- Powers of the insertion multiply. -/
theorem eulerPow_add (σ : SurfaceLabel k) (m n : ℤ) :
    eulerPow σ (m + n) = eulerPow σ m * eulerPow σ n := by
  rw [eulerPow, zpow_add]
  rfl

/-- The weight of a triangle with the exponent `n` of the insertion. -/
def triangleWeightWith (a : ∀ f : Flag K, Fin f.1.label.rank) (t : SurfaceCell K) (n : ℤ) : k :=
  let u (i : Fin 3) : t.label.carrier :=
    t.label.vec (flagIndex a t (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i)))
  t.label.frobenius.counit (eulerPow t.label n *
    if K.orient t.cell = 1 then u 0 * u 1 * u 2 else u 0 * u 2 * u 1)

/-- The surface factor with given exponents at the triangles. -/
def surfaceFactorWith (n : SurfaceCell K → ℤ) (cin : ObjectColouring M)
    (cout : ObjectColouring N) (a : ∀ f : Flag K, Fin f.1.label.rank) : k :=
  (∏ᶠ t : SurfaceCell K, triangleWeightWith a t (n t)) *
    (∏ᶠ q : SameStrata.EdgePair K, edgeWeight M N fi fo a q.1.1 q.1.2.1 q.1.2.2) *
    surfaceEndWeight a fi True cin * surfaceEndWeight a fo False cout

/-- The surface factor is the one with the exponents of the triangles. -/
theorem surfaceFactor_eq (c : GraphChoices K) (cin : ObjectColouring M) (cout : ObjectColouring N)
    (a : ∀ f : Flag K, Fin f.1.label.rank) :
    c.surfaceFactor fi fo cin cout a =
      surfaceFactorWith M N fi fo (c.triangleExponent M N fi fo) cin cout a :=
  rfl

open Classical in
/-- The weight of a triangle is linear in the entry on each of its edges, a power of the
insertion being multiplied into it. -/
theorem exists_linear_triangleWeightWith {t : SurfaceCell K} {e : Finset ℕ} (he : e ⊆ t.cell)
    (hc : e.card = 2) (n : ℤ) (a : ∀ f : Flag K, Fin f.1.label.rank) :
    ∃ φ : t.label.carrier →ₗ[k] k, ∀ (m : ℤ) (x : Fin t.label.rank),
      triangleWeightWith (Function.update a ⟨t, e, he, hc⟩ x) t (n + m) =
        φ (eulerPow t.label m * t.label.vec x) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v, t.cell \ e = {v} := card_eq_one.1 (by
    rw [card_sdiff_of_subset he, hc, show t.cell.card = 3 from t.card_eq])
  obtain ⟨i₀, hi₀⟩ : ∃ i, t.cell.orderEmbOfFin t.card_eq i = v := Set.mem_range.1 (by
    rw [range_orderEmbOfFin]
    exact (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1)
  have hei : t.cell.erase (t.cell.orderEmbOfFin t.card_eq i₀) = e := by
    rw [hi₀, erase_eq, ← hv, Finset.sdiff_sdiff_eq_self he]
  let u (x : Fin t.label.rank) (i : Fin 3) : t.label.carrier :=
    t.label.vec (flagIndex (Function.update a ⟨t, e, he, hc⟩ x) t
      (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i)))
  have hself : ∀ x, u x i₀ = t.label.vec x := fun x => by
    simp only [u, hei]
    rw [flagIndex, dif_pos ⟨he, hc⟩, Function.update_self]
  let w : Fin 3 → t.label.carrier := fun i =>
    t.label.vec (flagIndex a t (t.cell.erase (t.cell.orderEmbOfFin t.card_eq i)))
  have hother : ∀ x, ∀ i ≠ i₀, u x i = w i := fun x i hi => by
    have hne : t.cell.erase (t.cell.orderEmbOfFin t.card_eq i) ≠ e := fun h =>
      hi ((t.cell.orderEmbOfFin t.card_eq).injective
        (erase_injOn t.cell (orderEmbOfFin_mem _ _ i) (orderEmbOfFin_mem _ _ i₀)
          (h.trans hei.symm)))
    simp only [u, w, flagIndex]
    split_ifs with h
    · rw [Function.update_of_ne fun hh => hne (congrArg (fun f : Flag K => f.2.1) hh)]
    · rfl
  have hu : ∀ x, u x = Function.update w i₀ (t.label.vec x) := fun x => funext fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [Function.update_self, hself]
    · rw [Function.update_of_ne hi, hother x i hi]
  set ε := t.label.frobenius.counit with hε
  set C := eulerPow t.label n with hC
  have hcomm : ∀ m a, a * eulerPow t.label m = eulerPow t.label m * a :=
    fun m a => (SameStrata.eulerPow_comm _ m a).symm
  -- the word with the entry on the edge replaced
  let L : t.label.carrier → k := fun X => ε (C *
    if K.orient t.cell = 1 then Function.update w i₀ X 0 * Function.update w i₀ X 1 *
        Function.update w i₀ X 2
      else Function.update w i₀ X 0 * Function.update w i₀ X 2 * Function.update w i₀ X 1)
  refine ⟨{ toFun := L, map_add' := fun X Y => ?_, map_smul' := fun r X => ?_ }, fun m x => ?_⟩
  · simp only [L]
    fin_cases i₀ <;> split_ifs <;> simp [mul_add, add_mul]
  · simp only [L]
    fin_cases i₀ <;> split_ifs <;> simp
  · change _ = L _
    change ε (eulerPow t.label (n + m) *
      if K.orient t.cell = 1 then u x 0 * u x 1 * u x 2 else u x 0 * u x 2 * u x 1) = _
    rw [hu, eulerPow_add]
    simp only [L]
    refine congrArg ε ?_
    fin_cases i₀ <;> split_ifs <;> simp [mul_assoc, hC] <;>
      first
        | rfl
        | (simp only [← mul_assoc, hcomm m])

instance finite_edgePair : Finite (SameStrata.EdgePair K) :=
  Finite.of_injective (fun q : SameStrata.EdgePair K =>
      ((⟨q.1.1, q.1.2.2, q.2.2.1, q.2.1⟩ : Flag K), q.1.2.1))
    fun q q' h => by
      obtain ⟨⟨t, t', e⟩, hq⟩ := q
      obtain ⟨⟨s, s', g⟩, hq'⟩ := q'
      simp only [Prod.mk.injEq] at h
      obtain ⟨h, rfl⟩ := h
      obtain rfl : t = s := congrArg Sigma.fst h
      obtain rfl : e = g := congrArg (fun f : Flag K => f.2.1) h
      rfl

/-- The index on another flag does not see a change at the flags of an edge `e`. -/
theorem flagIndex_eq_of_off {a a' : ∀ f : Flag K, Fin f.1.label.rank} {t t' : SurfaceCell K}
    {e : Finset ℕ} (hoff : ∀ f : Flag K, (f.2.1 = e → f.1 ≠ t ∧ f.1 ≠ t') → a f = a' f)
    (s : SurfaceCell K) {g : Finset ℕ} (hg : g = e → s ≠ t ∧ s ≠ t') :
    flagIndex a s g = flagIndex a' s g := by
  unfold flagIndex
  split_ifs with h
  · rw [hoff ⟨s, g, h⟩ hg]
  · rfl

/-- The weight of a triangle sees only the indices on its flags. -/
theorem triangleWeightWith_congr {a a' : ∀ f : Flag K, Fin f.1.label.rank} {t : SurfaceCell K}
    (h : ∀ g, flagIndex a t g = flagIndex a' t g) (n : ℤ) :
    triangleWeightWith a t n = triangleWeightWith a' t n := by
  simp only [triangleWeightWith, h]

open Classical in
/-- A power of the insertion may be moved from a triangle to the one on the other side of an
interior edge of its surface. -/
theorem sum_surfaceFactorWith_moved [Fintype (∀ f : Flag K, Fin f.1.label.rank)]
    {t t' : SurfaceCell K} (htt' : t ≠ t') {e : Finset ℕ} (hc : e.card = 2) (he : e ⊆ t.cell)
    (he' : e ⊆ t'.cell) {σ : SurfaceLabel k} (hσ : K.label e = some ⟨2, σ⟩)
    (hl : t'.label = t.label) (honly : ∀ s : SurfaceCell K, e ⊆ s.cell → s = t ∨ s = t')
    (hi : ∀ s ∈ M.faces, s.image fi ≠ e) (ho : ∀ s ∈ N.faces, s.image fo ≠ e)
    (F : (∀ f : Flag K, Fin f.1.label.rank) → k)
    (hF : ∀ a a', (∀ f : Flag K, (f.2.1 = e → f.1 ≠ t ∧ f.1 ≠ t') → a f = a' f) → F a = F a')
    (n : SurfaceCell K → ℤ) (m : ℤ) (cin : ObjectColouring M) (cout : ObjectColouring N) :
    ∑ a, F a * surfaceFactorWith M N fi fo (Function.update n t (n t + m)) cin cout a =
      ∑ a, F a * surfaceFactorWith M N fi fo (Function.update n t' (n t' + m)) cin cout a := by
  have := Fintype.ofFinite (SurfaceCell K)
  have := Fintype.ofFinite (SameStrata.EdgePair K)
  set i : Flag K := ⟨t, e, he, hc⟩ with hi'
  set j : Flag K := ⟨t', e, he', hc⟩ with hj'
  have hij : i ≠ j := fun h => htt' (congrArg Sigma.fst h)
  have := Fintype.ofFinite {l : Flag K // l ≠ i ∧ l ≠ j}
  refine sum_eq_of_two hij _ _ fun a => ?_
  -- the pair of triangles at the edge
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : SameStrata.EdgePair K,
      q₀.1 = (t, t', e) ∨ q₀.1 = (t', t, e) := by
    rcases lt_trichotomy ((t.cell \ e).sum id) ((t'.cell \ e).sum id) with h | h | h
    · exact ⟨⟨(t, t', e), hc, he, he', ⟨σ, hσ⟩, h⟩, .inl rfl⟩
    · exact absurd (SameStrata.cell_eq_of_sum_sdiff_eq hc he he' h) htt'
    · exact ⟨⟨(t', t, e), hc, he', he, ⟨σ, hσ⟩, h⟩, .inr rfl⟩
  have hq : ∀ q : SameStrata.EdgePair K, q ≠ q₀ → q.1.2.2 ≠ e := by
    intro q hne hqe
    have h₁ := honly q.1.1 (hqe ▸ q.2.2.1)
    have h₂ := honly q.1.2.1 (hqe ▸ q.2.2.2.1)
    have hlt := q.2.2.2.2.2
    have hlt₀ := q₀.2.2.2.2.2
    rw [hqe] at hlt
    refine hne (Subtype.ext ?_)
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁, h₂] at hlt <;>
      rcases hq₀ with h₀ | h₀ <;> simp only [h₀] at hlt₀ <;>
      first
        | exact absurd hlt (lt_irrefl _)
        | exact absurd hlt hlt₀.asymm
        | exact (Prod.ext h₁ (Prod.ext h₂ hqe)).trans h₀.symm
  -- what does not see the two flags
  let upd := fun (x : Fin i.1.label.rank) (y : Fin j.1.label.rank) =>
    Function.update (Function.update a i x) j y
  have hoff : ∀ x y, ∀ f : Flag K, (f.2.1 = e → f.1 ≠ t ∧ f.1 ≠ t') → upd x y f = a f := by
    intro x y f hf
    simp only [upd]
    rw [Function.update_of_ne, Function.update_of_ne]
    · exact fun h => (hf (congrArg (fun g : Flag K => g.2.1) h)).1 (congrArg Sigma.fst h)
    · exact fun h => (hf (congrArg (fun g : Flag K => g.2.1) h)).2 (congrArg Sigma.fst h)
  obtain ⟨φ, hφ⟩ := exists_linear_triangleWeightWith he hc (n t) a
  obtain ⟨φ', hφ'⟩ := exists_linear_triangleWeightWith he' hc (n t') a
  set rest := F a * ((∏ s ∈ univ.erase t |>.erase t', triangleWeightWith a s (n s)) *
    (∏ q ∈ univ.erase q₀, edgeWeight M N fi fo a q.1.1 q.1.2.1 q.1.2.2) *
      surfaceEndWeight a fi True cin * surfaceEndWeight a fo False cout) with hrest
  have hkey : ∀ (m₁ m₂ : ℤ) (x : Fin i.1.label.rank) (y : Fin j.1.label.rank),
      F (upd x y) * surfaceFactorWith M N fi fo
        (Function.update (Function.update n t (n t + m₁)) t' (n t' + m₂)) cin cout (upd x y) =
      rest * (φ (eulerPow t.label m₁ * t.label.vec x) *
        φ' (eulerPow t'.label m₂ * t'.label.vec y) *
        edgeWeight M N fi fo (upd x y) q₀.1.1 q₀.1.2.1 q₀.1.2.2) := by
    intro m₁ m₂ x y
    have ht : triangleWeightWith (upd x y) t (n t + m₁) =
        φ (eulerPow t.label m₁ * t.label.vec x) := by
      rw [← hφ]
      exact triangleWeightWith_congr (fun g => flagIndex_eq_of_off (t := t') (t' := t') (e := e)
        (fun f hf => Function.update_of_ne (fun h => (hf (congrArg (fun g : Flag K => g.2.1) h)).1
          (congrArg Sigma.fst h)) _ _) t fun _ => ⟨htt', htt'⟩) _
    have ht' : triangleWeightWith (upd x y) t' (n t' + m₂) =
        φ' (eulerPow t'.label m₂ * t'.label.vec y) := by
      rw [← hφ']
      exact triangleWeightWith_congr (fun g => flagIndex_eq_of_off (t := t) (t' := t) (e := e)
        (fun f hf => by
          simp only [upd]
          rcases eq_or_ne f j with rfl | hfj
          · rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hfj, Function.update_of_ne hfj,
              Function.update_of_ne fun h => (hf (congrArg (fun g : Flag K => g.2.1) h)).1
                (congrArg Sigma.fst h)]) t' fun _ => ⟨htt'.symm, htt'.symm⟩) _
    have hend : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} (g : ℕ → ℕ),
        (∀ s ∈ O.faces, s.image g ≠ e) → ∀ (p : Prop) [Decidable p] (col : ObjectColouring O),
        surfaceEndWeight (upd x y) g p col = surfaceEndWeight a g p col := by
      intro O g hg p _ col
      refine finprod_congr fun q => ?_
      rw [flagIndex_eq_of_off (hoff x y) q.1.2
        fun h => absurd h (hg _ (SurfaceCell.mem_faces q.1.1))]
    simp only [surfaceFactorWith, finprod_eq_prod_of_fintype]
    rw [← mul_prod_erase univ (fun s => triangleWeightWith (upd x y) s _) (mem_univ t),
      ← mul_prod_erase (univ.erase t) (fun s => triangleWeightWith (upd x y) s _)
        (mem_erase.2 ⟨htt'.symm, mem_univ t'⟩),
      ← mul_prod_erase univ (fun q : SameStrata.EdgePair K =>
        edgeWeight M N fi fo (upd x y) q.1.1 q.1.2.1 q.1.2.2) (mem_univ q₀),
      hend fi hi True cin, hend fo ho False cout, hF (upd x y) a (hoff x y),
      Function.update_of_ne htt', Function.update_self, Function.update_self, ht, ht', hrest,
      prod_congr rfl (s₂ := (univ.erase t).erase t') fun s hs => (show _ =
        triangleWeightWith a s (n s) from ?_),
      prod_congr rfl (s₂ := univ.erase q₀) fun q hq' => (show _ =
        edgeWeight M N fi fo a q.1.1 q.1.2.1 q.1.2.2 from ?_)]
    · ring
    · unfold edgeWeight
      rw [flagIndex_eq_of_off (hoff x y) q.1.1 fun h => absurd h (hq q (ne_of_mem_erase hq')),
        flagIndex_eq_of_off (hoff x y) q.1.2.1 fun h => absurd h (hq q (ne_of_mem_erase hq'))]
    · obtain ⟨hs', hs, -⟩ := mem_erase.1 hs |>.imp_right mem_erase.1
      rw [Function.update_of_ne hs', Function.update_of_ne hs]
      exact triangleWeightWith_congr
        (fun g => flagIndex_eq_of_off (hoff x y) s fun _ => ⟨hs, hs'⟩) _
  have hn₁ : Function.update n t (n t + m) =
      Function.update (Function.update n t (n t + m)) t' (n t' + 0) := by
    rw [add_zero, show n t' = Function.update n t (n t + m) t' from
      (Function.update_of_ne htt'.symm _ _).symm, Function.update_eq_self]
  have hn₂ : Function.update n t' (n t' + m) =
      Function.update (Function.update n t (n t + 0)) t' (n t' + m) := by
    rw [add_zero, Function.update_eq_self]
  rw [hn₁, hn₂]
  simp only [upd] at hkey
  simp only [hkey, ← mul_sum]
  refine congrArg (rest * ·) ?_
  -- the two triangles as one contraction with the copairing
  obtain ⟨s', l, hs', hs'', rfl⟩ := t'.exists_eq_mk
  obtain rfl : l = t.label := hl
  set c := eulerPow t.label (-simplexWeight M N fi fo e)
  have hcw : ∀ x y, edgeWeight M N fi fo (upd x y) q₀.1.1 q₀.1.2.1 q₀.1.2.2 =
      t.label.coord y (c * t.label.copairingVec x) := by
    intro x y
    have hx : flagIndex (upd x y) t e = x := by
      rw [flagIndex, dif_pos ⟨he, hc⟩]
      simp only [upd]
      rw [Function.update_of_ne hij, Function.update_self]
    have hy : flagIndex (upd x y) (SurfaceCell.mk s' t.label hs' hs'') e = y := by
      rw [flagIndex, dif_pos ⟨he', hc⟩]
      simp only [upd]
      rw [Function.update_self]
    obtain ⟨⟨s₁, s₂, g⟩, hh⟩ := q₀
    rcases hq₀ with h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> simp only [edgeWeight, hx, hy]
    · rfl
    · exact SurfaceAlgebra.coord_mul_copairingVec_comm _ (SameStrata.eulerPow_comm _ _) _ _
  have hsum : ∀ (ψ : t.label.carrier →ₗ[k] k) (z X : t.label.carrier), ∑ y : Fin t.label.rank,
      ψ (z * t.label.vec y) * t.label.coord y X = ψ (z * X) := by
    intro ψ z X
    conv_rhs => rw [← t.label.toSurfaceAlgebra.sum_coord_smul_vec X,
      ← Fin.sum_univ_eq_sum_range fun y => t.label.coord y X • t.label.vec y, mul_sum, map_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  have hval : ∀ m₁ m₂ : ℤ, ∑ x : Fin t.label.rank, ∑ y : Fin t.label.rank,
      φ (eulerPow t.label m₁ * t.label.vec x) * φ' (eulerPow t.label m₂ * t.label.vec y) *
        t.label.coord y (c * t.label.copairingVec x) =
      ∑ x ∈ range t.label.rank, φ (eulerPow t.label m₁ * t.label.vec x) *
        φ' (eulerPow t.label m₂ * (c * t.label.copairingVec x)) := by
    intro m₁ m₂
    rw [← Fin.sum_univ_eq_sum_range fun x => φ (eulerPow t.label m₁ * t.label.vec x) *
        φ' (eulerPow t.label m₂ * (c * t.label.copairingVec x))]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    exact congrArg _ (hsum φ' _ _)
  simp only [upd] at hcw
  simp only [hcw]
  refine (hval m 0).trans (Eq.trans ?_ (hval 0 m).symm)
  have h0 : eulerPow t.label 0 = 1 := by rw [eulerPow, zpow_zero]; rfl
  simp only [h0, one_mul]
  refine (t.label.toSurfaceAlgebra.lift_copairing_mul_comm φ φ' (SameStrata.eulerPow_comm _ m)
    c).trans ?_
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc c, ← SameStrata.eulerPow_comm, mul_assoc]
  rfl

end GraphChoices

end DefectTQFT
