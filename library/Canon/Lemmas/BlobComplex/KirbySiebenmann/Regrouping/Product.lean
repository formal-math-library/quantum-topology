/-
The product structure on a manifold over a torus, from an isotopy of the regrouped homeomorphism.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Basic
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusGroup
import Canon.Lemmas.PL.SelectionAlgebra
import Canon.Lemmas.FurtherProofs.PLTopology.HalfBicollar

/-!
# The product structure

The regrouped homeomorphism `F` of `ℝ⁵` carries the region below a level onto the part of a manifold
`W` that lies below its flat upper part.  A homeomorphism of `ℝ⁵` that agrees with `F` from some
height on and is the identity far down makes `W` flat.

## Main results

* `KirbySiebenmann.IsStretching.exists_homeo`.
-/

open Set Topology PLBlob

namespace KirbySiebenmann

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Set ((Fin 5 → ℝ) × V)}

theorem continuous_level : Continuous level := by
  unfold level
  fun_prop

theorem neg_one_le_level (x : Fin 5 → ℝ) : -1 ≤ level x := le_max_left _ _

theorem level_le_two (x : Fin 5 → ℝ) : level x ≤ 2 := max_le (by norm_num) (min_le_left _ _)

theorem level_eq {x y : Fin 5 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : level x = level y := by
  rw [level, level, h0, h1]

/-- Points outside the region between the level and its negative lie far out. -/
theorem isFar_one {x : Fin 5 → ℝ} (h : level x ≤ |x 4|) : IsFar 1 x := by
  by_contra hx
  simp only [IsFar, not_or, not_le] at hx
  have h2 : 2 ≤ level x := le_max_of_le_right (le_min le_rfl (by linarith [max_lt hx.1 hx.2.1]))
  linarith [hx.2.2]

theorem IsFar.mono {r s : ℝ} (h : s ≤ r) {x : Fin 5 → ℝ} (hx : IsFar r x) : IsFar s x :=
  hx.imp h.trans (Or.imp h.trans h.trans)

/-- **The product structure.**  A homeomorphism `G` of `ℝ⁵` that is the regrouped homeomorphism `F`
from the level `-2` on and the identity far down gives a homeomorphism from `W` to `ℝ⁵`. -/
theorem IsStretching.exists_homeo (hW : IsFlatOutside W) {φ : PLHomeo W W} {R : ℝ}
    (hφ : IsStretching φ R) {F G : (Fin 5 → ℝ) ≃ₜ (Fin 5 → ℝ)}
    (hlevel : ∀ p : W, p.1.1 4 = level p.1.1 → F p.1.1 = (φ.symm p).1.1)
    (hbelow : ∀ x, x 4 ≤ level x ↔ ∃ p : W, p.1.1 4 ≤ level p.1.1 ∧ (φ.symm p).1.1 = F x)
    (hG : ∀ x, PL.IsAffineSelectionAt id G x) (hGF : ∀ x, -2 ≤ x 4 → G x = F x)
    {L : ℕ} (hper : ∀ x (i : Fin 5) (n : ℤ), i = 2 ∨ i = 3 →
      G (x + Pi.single i (n * L : ℝ)) = G x + Pi.single i (n * L : ℝ))
    {C : ℝ} (hfar : ∀ x, C ≤ |x 0| ∨ C ≤ |x 1| ∨ x 4 ≤ -C → G x = x) :
    ∃ h : PLHomeo W (univ : Set (Fin 5 → ℝ)),
      (∀ (p q : W) (i : Fin 5) (n : ℤ), i = 2 ∨ i = 3 →
        q.1 = p.1 + (Pi.single i (n * L : ℝ), 0) → (h q).1 = (h p).1 + Pi.single i (n * L : ℝ)) ∧
      ∃ C' : ℝ, ∀ p : W, IsFar C' p.1.1 → (h p).1 = p.1.1 := by
  have hup {p : W} (h : level p.1.1 ≤ |p.1.1 4|) : p.1.2 = 0 :=
    (hW.mem_iff p.1.1 p.1.2 (isFar_one h)).1 p.2
  have hlow {p : W} (h : p.1.1 4 ≤ level p.1.1) : (φ.symm p).1.2 = 0 := by
    have := (hφ.cover (φ.symm p)).resolve_left (by simpa using h)
    exact hup (by linarith [neg_le_abs ((φ.symm p).1.1 4)])
  have hk {x : Fin 5 → ℝ} : x 4 ≤ level x ↔
      ∃ p : W, p.1.1 4 ≤ level p.1.1 ∧ (φ.symm p).1.1 = G x := by
    by_cases h : -2 ≤ x 4
    · rw [hGF x h, hbelow]
    · have h' : F.symm (G x) 4 < -2 := lt_of_not_ge fun h' => h (by
        rwa [← G.injective ((hGF _ h').trans (F.apply_symm_apply _))])
      have := (hbelow (F.symm (G x))).1 (by linarith [neg_one_le_level (F.symm (G x))])
      rw [F.apply_symm_apply] at this
      exact iff_of_true (by linarith [neg_one_le_level x]) this
  -- the map from `W` to `ℝ⁵`
  let f (p : W) : Fin 5 → ℝ := if level p.1.1 ≤ p.1.1 4 then p.1.1 else G.symm (φ.symm p).1.1
  have hseam (p : W) (h : level p.1.1 = p.1.1 4) : p.1.1 = G.symm (φ.symm p).1.1 := by
    rw [← hlevel p h.symm, ← hGF _ (by linarith [neg_one_le_level p.1.1]), G.symm_apply_apply]
  have hf {p : W} (h : p.1.1 4 ≤ level p.1.1) : f p = G.symm (φ.symm p).1.1 :=
    ite_eq_right_iff.2 fun h' => hseam p (h'.antisymm h)
  have hfPL : IsPL fun p => (⟨f p, mem_univ _⟩ : (univ : Set (Fin 5 → ℝ))) := by
    have h1 : Continuous fun p : W => p.1.1 := continuous_fst.comp continuous_subtype_val
    have h2 := h1.comp φ.symm.isPL.continuous
    refine isPL_iff.2 ⟨(Continuous.if_le h1 (G.symm.continuous.comp h2) (continuous_level.comp h1)
      ((continuous_apply 4).comp h1) hseam).subtype_mk _, fun p => .ite ?_ ?_ _⟩
    · exact PL.isAffineSelectionAt_affine (LinearMap.fst ℝ (Fin 5 → ℝ) V).toAffineMap
    · exact (isAffineSelectionAt_symm hG _).comp (((isPL_iff.1 φ.symm.isPL).2 p).linear
        (LinearMap.fst ℝ (Fin 5 → ℝ) V)) h2.continuousAt
  have hf' (p : W) : f p 4 ≤ level (f p) ↔ p.1.1 4 ≤ level p.1.1 := by
    refine ⟨fun h => le_of_not_gt fun h' => h.not_gt ?_, fun h => ?_⟩
    · rwa [show f p = p.1.1 from if_pos h'.le]
    · rw [hf h, hk, G.apply_symm_apply]
      exact ⟨p, h, rfl⟩
  have hinj {p q : W} (h : f p = f q) : p = q := by
    by_cases hp : p.1.1 4 ≤ level p.1.1
    · have hq := (hf' q).1 (h ▸ (hf' p).2 hp)
      rw [hf hp, hf hq] at h
      exact φ.symm.injective (Subtype.ext (Prod.ext (G.symm.injective h)
        ((hlow hp).trans (hlow hq).symm)))
    · have hq := mt (hf' q).2 (h ▸ mt (hf' p).1 hp)
      rw [not_le] at hp hq
      exact Subtype.ext (Prod.ext (((if_pos hp.le).symm.trans h).trans (if_pos hq.le))
        ((hup (hp.le.trans (le_abs_self _))).trans (hup (hq.le.trans (le_abs_self _))).symm))
  -- the inverse on the two closed pieces
  have hA {x : Fin 5 → ℝ} (h : level x ≤ x 4) : (x, 0) ∈ W :=
    (hW.mem_iff x 0 (isFar_one (h.trans (le_abs_self _)))).2 rfl
  have hB {x : Fin 5 → ℝ} (h : x 4 ≤ level x) : ∃ hx : (G x, 0) ∈ W, f (φ ⟨_, hx⟩) = x := by
    obtain ⟨p, hp, e⟩ := hk.1 h
    have e' : (G x, 0) = (φ.symm p).1 := Prod.ext e.symm (hlow hp).symm
    refine ⟨e' ▸ (φ.symm p).2, ?_⟩
    rw [show φ ⟨_, _⟩ = p from φ.toEquiv.eq_symm_apply.1 (Subtype.ext e'), hf hp, e,
      G.symm_apply_apply]
  let e : W ≃ (univ : Set (Fin 5 → ℝ)) := .ofBijective (fun p => ⟨f p, mem_univ _⟩)
    ⟨fun p q h => hinj congr($h.1), fun x => (le_total (level x.1) (x.1 4)).elim
      (fun h => ⟨⟨_, hA h⟩, Subtype.ext (if_pos h)⟩) fun h => ⟨_, Subtype.ext (hB h).2⟩⟩
  have he : IsPL e.symm := by
    refine PLTopology.isPL_of_isClosed_union (A := {x | level x ≤ x 4}) (B := {x | x 4 ≤ level x})
      (isClosed_le continuous_level (continuous_apply 4))
      (isClosed_le (continuous_apply 4) continuous_level) (subset_univ _) (subset_univ _)
      (fun x _ => le_total (level x) (x 4)) ?_ ?_
    · have h : e.symm ∘ inclusion (subset_univ {x | level x ≤ x 4}) =
          fun x => ⟨(x.1, 0), hA x.2⟩ :=
        funext fun x => e.symm_apply_eq.2 (Subtype.ext (if_pos x.2).symm)
      rw [h]
      exact isPL_of_affine ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
        (LinearMap.inl ℝ (Fin 5 → ℝ) V).toAffineMap fun _ => rfl
    · have h : e.symm ∘ inclusion (subset_univ {x | x 4 ≤ level x}) =
          φ ∘ fun x => ⟨(G x.1, 0), (hB x.2).1⟩ :=
        funext fun x => e.symm_apply_eq.2 (Subtype.ext (hB x.2).2.symm)
      rw [h]
      refine φ.isPL.comp (isPL_iff.2 ⟨((G.continuous.comp continuous_subtype_val).prodMk
        continuous_const).subtype_mk _, fun x => ?_⟩)
      have h' := (hG x.1).comp (f' := Subtype.val) (PL.isAffineSelectionAt_affine
        (ι := Subtype.val) (AffineMap.id ℝ _)) continuous_subtype_val.continuousAt
      exact h'.linear (LinearMap.inl ℝ (Fin 5 → ℝ) V)
  refine ⟨⟨⟨e, hfPL.continuous, he.continuous⟩, hfPL, he⟩, fun p q i n hi hq => ?_,
    max (max C R) 2, fun p hp => ?_⟩
  · have hq1 : q.1.1 = p.1.1 + Pi.single i (n * L : ℝ) := congrArg Prod.fst hq
    have hc (j : Fin 5) (hj : j ≠ 2 ∧ j ≠ 3) : q.1.1 j = p.1.1 j := by
      have : j ≠ i := fun h => hi.elim (h ▸ hj.1) (h ▸ hj.2)
      simp [hq1, this]
    have hs : (φ.symm q).1.1 = (φ.symm p).1.1 + Pi.single i (n * L : ℝ) := by
      have h := hW.add_mem _ (φ.symm p).2 i (n * L) hi
      have h' : φ ⟨_, h⟩ = q := Subtype.ext (by
        rw [hφ.map_add (φ.symm p) ⟨_, h⟩ i (n * L) hi rfl, hq, φ.apply_symm_apply]
        push_cast
        rfl)
      rw [← h', φ.symm_apply_apply]
      push_cast
      rfl
    show f q = f p + Pi.single i (n * L : ℝ)
    simp only [f, level_eq (hc 0 (by decide)) (hc 1 (by decide)), hc 4 (by decide), hs]
    split_ifs
    · exact hq1
    · rw [G.symm_apply_eq, hper _ i n hi, G.apply_symm_apply]
  · by_cases h : level p.1.1 ≤ p.1.1 4
    · exact if_pos h
    · have hs : φ.symm p = p := by
        conv_lhs => rw [← hφ.eq_self p (hp.mono (le_max_of_le_left (le_max_right C R))),
          φ.symm_apply_apply]
      refine (if_neg h).trans ?_
      rw [hs, G.symm_apply_eq, hfar]
      have hC : C ≤ max (max C R) 2 := le_max_of_le_left (le_max_left C R)
      refine hp.imp hC.trans (.imp hC.trans fun h4 => ?_)
      linarith [(le_abs.1 h4).resolve_left fun h4 => h ((level_le_two _).trans
        ((le_max_right _ _).trans h4))]

end KirbySiebenmann
