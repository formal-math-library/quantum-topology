/-
The translates of a placed pattern under a periodic simplicial permutation.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.EquivariantFilling
import Canon.Bridge.Proofs.SmithConjecture.Core.Union

/-!
# Translates of a placed pattern

When the translates of a placed pattern by the powers of a periodic simplicial permutation are
separated, their union is numbered equivariantly: the places on an edge and on its image are the
same, so the permutation carries the surface of one part to that of another.

## Main definitions

* `SmithConjecture.Engine.translatePattern`, `SmithConjecture.Engine.translatePlaces`: the
  translates.

## Main results

* `SmithConjecture.Engine.exists_translates_union`: the parts and their surfaces.
-/

open Finset

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {σ τ : Equiv.Perm V}

/-- Simplicial permutations compose. -/
theorem IsSimplicial.mul (hσ : IsSimplicial K σ) (hτ : IsSimplicial K τ) :
    IsSimplicial K (σ * τ) where
  map_mem s hs := by
    rw [Equiv.Perm.coe_mul, ← Finset.image_image]
    exact hσ.map_mem _ (hτ.map_mem s hs)
  strictMonoOn s hs := by
    rw [Equiv.Perm.coe_mul]
    exact (hσ.strictMonoOn _ (hτ.map_mem s hs)).comp (hτ.strictMonoOn s hs) fun _ hv => by
      rw [Finset.coe_image]
      exact Set.mem_image_of_mem _ hv

/-- The powers of a simplicial permutation are simplicial. -/
theorem IsSimplicial.pow (hσ : IsSimplicial K σ) : ∀ i, IsSimplicial K (σ ^ i)
  | 0 => pow_zero σ ▸ isSimplicial_one
  | i + 1 => pow_succ' σ i ▸ hσ.mul (hσ.pow i)

/-- Pattern maps compose. -/
theorem IsPatternMap.trans {φ ψ : Finset V × ℤ → Finset V × ℤ} {P Q R : K.Pattern}
    (h₁ : IsPatternMap σ φ P Q) (h₂ : IsPatternMap τ ψ Q R) :
    IsPatternMap (τ * σ) (ψ ∘ φ) P R where
  simplicial := h₂.simplicial.mul h₁.simplicial
  bijOn := h₂.bijOn.comp h₁.bijOn
  fst_eq x hx := by
    rw [Function.comp_apply, h₂.fst_eq _ (h₁.bijOn.mapsTo hx), h₁.fst_eq x hx, Finset.image_image,
      Equiv.Perm.coe_mul]
  map_partner F x hi := by
    rw [Function.comp_apply, h₁.map_partner F x hi, h₂.map_partner _ _ (h₁.isIncidence hi),
      Finset.image_image, Equiv.Perm.coe_mul, Function.comp_apply]

omit [LinearOrder V] in
/-- Iterates of the permutation of coordinates. -/
theorem iterate_permCoord (σ : Equiv.Perm V) : ∀ i, (permCoord σ)^[i] = permCoord (σ ^ i)
  | 0 => rfl
  | i + 1 => by
    funext z v
    rw [Function.iterate_succ_apply', iterate_permCoord σ i, pow_succ']
    rfl

variable {m : ℕ}

/-- The translates of a pattern. -/
def translatePattern (hσ : IsSimplicial K σ) (P : K.Pattern) (i : Fin (m + 1)) : K.Pattern :=
  mapPattern (hσ.pow i) P

/-- The places of the translates. -/
def translatePlaces (σ : Equiv.Perm V) (u : Finset V × ℤ → ℝ) (i : Fin (m + 1)) :
    Finset V × ℤ → ℝ :=
  mapPlaces (σ ^ (i : ℕ)) u

/-- The places of all translates on an edge are those of the points with a translate there. -/
theorem mem_placesOn_translate (hσ : IsSimplicial K σ) (hper : σ ^ (m + 1) = 1) (P : K.Pattern)
    (u : Finset V × ℤ → ℝ) {e : Finset V} {r : ℝ} :
    r ∈ placesOn (translatePattern (m := m) hσ P) (translatePlaces σ u) e ↔
      ∃ x ∈ P.pts, u x = r ∧ ∃ n : ℕ, x.1.image ⇑(σ ^ n) = e := by
  simp only [placesOn, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨i, y, ⟨hy, rfl⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, hx, by rw [translatePlaces, mapPlaces, mapPoint_symm_mapPoint], i, rfl⟩
  · rintro ⟨x, hx, rfl, n, rfl⟩
    refine ⟨⟨n % (m + 1), Nat.mod_lt n m.succ_pos⟩, mapPoint (σ ^ (n % (m + 1))) x,
      ⟨Finset.mem_image_of_mem _ hx, ?_⟩, ?_⟩
    · show x.1.image _ = _
      rw [pow_eq_pow_mod n hper]
    · rw [translatePlaces, mapPlaces, mapPoint_symm_mapPoint]

/-- An edge and its translate carry the same places. -/
theorem placesOn_translate (hσ : IsSimplicial K σ) (hper : σ ^ (m + 1) = 1) (P : K.Pattern)
    (u : Finset V × ℤ → ℝ) (i : Fin (m + 1)) (e : Finset V) :
    placesOn (translatePattern (m := m) hσ P) (translatePlaces σ u) (e.image ⇑(σ ^ (i : ℕ))) =
      placesOn (translatePattern (m := m) hσ P) (translatePlaces σ u) e := by
  ext r
  simp only [mem_placesOn_translate hσ hper]
  refine exists_congr fun x => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨n, hn⟩ => ⟨m + 1 - i + n, ?_⟩, fun ⟨n, hn⟩ => ⟨i + n, ?_⟩⟩
  · rw [pow_add, Equiv.Perm.coe_mul, ← Finset.image_image, hn, Finset.image_image,
      ← Equiv.Perm.coe_mul, ← pow_add, Nat.sub_add_cancel i.isLt.le, hper, Equiv.Perm.coe_one,
      Finset.image_id]
  · rw [pow_add, Equiv.Perm.coe_mul, ← Finset.image_image, hn]

open Classical in
/-- **The parts of the translates** in their union, and their surfaces. -/
theorem exists_translates_union [Nonempty V] (hσ : IsSimplicial K σ) (hper : σ ^ (m + 1) = 1)
    {P : K.Pattern} {u : Finset V × ℤ → ℝ}
    (h : IsSeparatedFamily (translatePattern (m := m) hσ P) (translatePlaces σ u)) :
    ∃ (U : K.Pattern) (Q : Fin (m + 1) → K.Pattern), U.IsReduced ∧
      (∀ i, (Q i).pts ⊆ U.pts ∧ (Q i).partner = U.partner ∧
        ∃ φ, IsPatternMap (σ ^ (i : ℕ)) φ P (Q i)) ∧
      ∀ i : Fin (m + 1), permCoord (σ ^ (i : ℕ)) '' (Q 0).discSpace = (Q i).discSpace := by
  obtain ⟨U, Q, hU, -, hQ⟩ := h.exists_union
  let N : Fin (m + 1) → Finset V × ℤ → Finset V × ℤ := fun i =>
    placeNumber (translatePattern (m := m) hσ P) (translatePlaces σ u) i ∘ mapPoint (σ ^ (i : ℕ))
  have hN : ∀ i : Fin (m + 1), IsPatternMap (σ ^ (i : ℕ)) (N i) P (Q i) := fun i => by
    simpa using (isPatternMap_mapPattern (hσ.pow i) P).trans (hQ i).1
  refine ⟨U, Q, hU, fun i => ⟨(hQ i).2.1, (hQ i).2.2, _, hN i⟩, fun i => ?_⟩
  have hstep : ∀ x, mapPoint (σ ^ (i : ℕ)) (N 0 x) = N i x := fun x => by
    refine Prod.ext (by simp [N, placeNumber, mapPoint]) ?_
    simp only [N, Function.comp_apply, placeNumber, mapPoint, translatePlaces, mapPlaces,
      Fin.val_zero, pow_zero, Equiv.Perm.coe_one, Finset.image_id,
      placesOn_translate hσ hper P u i]
    simp [Finset.image_image, Equiv.Perm.one_def]
  have hmap : IsPatternMap (σ ^ (i : ℕ)) (mapPoint (σ ^ (i : ℕ))) (Q 0) (Q i) := by
    have h0 := (hN 0).bijOn
    refine ⟨hσ.pow i, ⟨fun y hy => ?_,
      (Function.LeftInverse.injective (mapPoint_symm_mapPoint _)).injOn, fun y hy => ?_⟩,
      fun y _ => rfl, fun F y hi => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := h0.surjOn hy
      exact hstep x ▸ (hN i).bijOn.mapsTo hx
    · obtain ⟨x, hx, rfl⟩ := (hN i).bijOn.surjOn hy
      exact ⟨N 0 x, h0.mapsTo hx, hstep x⟩
    · obtain ⟨x, hx, rfl⟩ := h0.surjOn hi.2.1
      have hxi : P.IsIncidence F x := ⟨hi.1, hx, by simpa [N, placeNumber, mapPoint] using hi.2.2⟩
      have e := (hN 0).map_partner F x hxi
      rw [show F.image ⇑(σ ^ ((0 : Fin (m + 1)) : ℕ)) = F by simp] at e
      rw [← e, hstep, hstep, (hN i).map_partner F x hxi]
  have hR : (Q 0).IsReduced := by
    rw [eq_ofClosed (hQ 0).2.1 (hQ 0).2.2]
    exact hU.ofClosed
  exact hmap.image_discSpace (fun _ _ => rfl) hR

end SmithConjecture.Engine
