/-
Milnor's numbers without repeated indices when one component moves through itself.
-/
import Canon.Knot.MilnorMu.Proofs.TorusRelation
import Canon.Knot.MilnorMu.Proofs.WellDefined
import Canon.Lemmas.GroupTheory.MilnorCongruence.Deletion
import Canon.Lemmas.Knot.MilnorSublink

/-!
# A homotopy of one component

Let two links differ in the component `k` only and let the two components be homotopic in the
complement of the others. In that complement the meridian `k` dies and the two longitudes `k`
become conjugate, so the words killed at `k` correspond. Rotating the entry `k` to the end, the
numbers without repeated indices agree modulo their indeterminacy.

## Main result

* `Knot.IsMilnorWords.congruence_of_homotopic_component`: the congruences.
-/

open Metric Set FundamentalGroup
open scoped List

noncomputable section

namespace Knot

variable {m : ℕ}

/-- The numbers of the words of a link are invariant under rotation modulo the indeterminacy. -/
theorem IsMilnorWords.isRotationSymmetric
    {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {q n : ℕ}
    {w : Fin m → FreeGroup (Fin m)} (hw : IsMilnorWords L q w) (hn : n ≤ q - 1) :
    FreeGroup.IsRotationSymmetric w n := by
  obtain ⟨x, mer, lon, hsys, hcond⟩ := hw
  exact fun d u a j hu H => FreeGroup.dvd_magnusCoeff_rotate_sub hsys.bijective_abelianization
    hsys.hasTorusLifting hsys.hasTorusRelation
    (fun i => Subgroup.lowerCentralSeries_antitone _ hn
      (inv_mul_mem_of_milnorWord mer lon (hcond i))) u a j hu H

/-- The image of the condition on the words under a homomorphism. -/
theorem map_inv_mul_mem {G H : Type*} [Group G] [Group H] (φ : G →* H) (mer lon : Fin m → G)
    {w : FreeGroup (Fin m)} {j : Fin m} {q n : ℕ} (hn : n ≤ q - 1)
    (h : (FreeGroup.lift (fun i => MulOpposite.op (mer i)) w).unop⁻¹ * lon j ∈
      (⊤ : Subgroup G).lowerCentralSeries (q - 1)) :
    (φ.comp (FreeGroup.lift fun i => (mer i)⁻¹) w)⁻¹ * φ (lon j)⁻¹ ∈
      (⊤ : Subgroup H).lowerCentralSeries n := by
  have h1 := Subgroup.mem_map_of_mem φ (Subgroup.lowerCentralSeries_antitone _ hn
    (inv_mul_mem_of_milnorWord mer lon h))
  rw [Subgroup.map_lowerCentralSeries, map_mul, map_inv] at h1
  exact Subgroup.lowerCentralSeries_mono _ le_top h1

/-- **A component moves through itself.** The links agree off the component `k`, and the two
`k`-th components are homotopic as closed curves in the complement of the others. -/
theorem IsMilnorWords.congruence_of_homotopic_component
    {L L' : Fin (m + 1) → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {k : Fin (m + 1)}
    (hLL' : ∀ j, j ≠ k → L' j = L j) (F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hFc : Continuous F) (hFp : ∀ t u, F (t + 2 * Real.pi, u) = F (t, u))
    (hF0 : ∀ t, F (t, 0) = L k t) (hF1 : ∀ t, F (t, 1) = L' k t)
    (hFd : ∀ t u j s, j ≠ k → F (t, u) ≠ L j s) {q q' : ℕ}
    {w w' : Fin (m + 1) → FreeGroup (Fin (m + 1))} (hw : IsMilnorWords L q w)
    (hw' : IsMilnorWords L' q' w') (d : ℤ) (u : List (Fin (m + 1))) (j : Fin (m + 1))
    (hq : u.length ≤ q - 1) (hq' : u.length ≤ q' - 1) (hnd : (u ++ [j]).Nodup) :
    (FreeGroup.DvdSubindices d w (u ++ [j]) ↔ FreeGroup.DvdSubindices d w' (u ++ [j])) ∧
      (FreeGroup.DvdSubindices d w (u ++ [j]) →
        d ∣ FreeGroup.magnusSubwordCoeff u (w' j) - FreeGroup.magnusSubwordCoeff u (w j)) := by
  let n := u.length
  have hsym := hw.isRotationSymmetric hq
  have hsym' := hw'.isRotationSymmetric hq'
  obtain ⟨x, mer, lon, hsys, hcond⟩ := hw
  obtain ⟨x', mer', lon', hsys', hcond'⟩ := hw'
  let S : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun b => L (k.succAbove b)
  have hS' : ∀ b, S b = L' (k.succAbove b) := fun b => (hLL' _ (k.succAbove_ne b)).symm
  have hmem : ∀ y, (∀ i, i ≠ k → y ∉ range (L i)) → y ∈ (⋃ b, range (S b))ᶜ := fun y hy hy' => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy'
    exact hy _ (k.succAbove_ne b) hb
  have hmem' : ∀ y, (∀ i, i ≠ k → y ∉ range (L' i)) → y ∈ (⋃ b, range (S b))ᶜ := fun y hy =>
    hmem y fun i hi => hLL' i hi ▸ hy i hi
  let i₀ : C(↥(⋃ i, range (L i))ᶜ, ↥(⋃ b, range (S b))ᶜ) :=
    ⟨fun y => ⟨y.1, hmem _ fun i _ hy => y.2 (mem_iUnion.2 ⟨i, hy⟩)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let i₁ : C(↥(⋃ i, range (L' i))ᶜ, ↥(⋃ b, range (S b))ᶜ) :=
    ⟨fun y => ⟨y.1, hmem' _ fun i _ hy => y.2 (mem_iUnion.2 ⟨i, hy⟩)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hsub := hsys.sublink (Fin.succAbove_right_injective (p := k)) (fun _ => rfl) i₀ fun _ => rfl
  have hsub' := hsys'.sublink (Fin.succAbove_right_injective (p := k)) hS' i₁ fun _ => rfl
  have := isPathConnected_iff_pathConnectedSpace.1 hsub.isPathConnected_compl
  let P : Path (i₁ x') (i₀ x) := PathConnectedSpace.somePath _ _
  let e := fundamentalGroupMulEquivOfPath P
  obtain ⟨g₀, hg₀⟩ := hsub.exists_conj hsub' P
  let φ := FundamentalGroup.map i₀ x
  let φ' := e.toMonoidHom.comp (FundamentalGroup.map i₁ x')
  have hk1 : φ (mer k) = 1 := hsys.map_mer_eq_one i₀ (fun _ => rfl) k hmem
  have hk1' : φ' (mer' k) = 1 := by
    simp only [φ', MonoidHom.comp_apply, hsys'.map_mer_eq_one i₁ (fun _ => rfl) k hmem', map_one]
  -- the two longitudes
  obtain ⟨gk, hgk⟩ : ∃ gk, φ' (lon' k) = gk * φ (lon k) * gk⁻¹ := by
    have hFY : ∀ p, F p ∈ (⋃ b, range (S b))ᶜ := fun p => hmem _ fun i hi ⟨s, hs⟩ =>
      hFd p.1 p.2 i s hi hs.symm
    let c : ℝ → ↥(⋃ b, range (S b))ᶜ := fun t => ⟨F (t, 0), hFY _⟩
    let c' : ℝ → ↥(⋃ b, range (S b))ᶜ := fun t => ⟨F (t, 1), hFY _⟩
    have hc : Continuous c := (hFc.comp (by fun_prop)).subtype_mk _
    have hc' : Continuous c' := (hFc.comp (by fun_prop)).subtype_mk _
    have hp : Function.Periodic c (2 * Real.pi) := fun t => Subtype.ext (hFp t 0)
    have hp' : Function.Periodic c' (2 * Real.pi) := fun t => Subtype.ext (hFp t 1)
    have h1 := hsys.representsLoop_map_lon i₀ (fun _ => rfl) k hmem c hc hp hF0
    have h2 := hsys'.representsLoop_map_lon i₁ (fun _ => rfl) k hmem' c' hc' hp' hF1
    have hH : (circleCurve c hc hp).Homotopic (circleCurve c' hc' hp') :=
      circleCurve_homotopic (fun p => ⟨F p, hFY p⟩) (hFc.subtype_mk _)
        (fun t s => Subtype.ext (hFp t s)) (fun _ => rfl) fun _ => rfl
    obtain ⟨a, ha⟩ := isConj_iff.1 ((h1.of_homotopic hH).isConj
      ((representsLoop_mulEquivOfPath_iff P).2 h2))
    exact ⟨a, ha.symm⟩
  let g := Fin.insertNth (α := fun _ => FundamentalGroup ↥(⋃ b, range (S b))ᶜ (i₀ x)) k gk g₀
  let f := φ.comp (FreeGroup.lift fun i => (mer i)⁻¹)
  let f' := φ'.comp (FreeGroup.lift fun i => (mer' i)⁻¹)
  let p : FreeGroup (Fin (m + 1)) →* FreeGroup (Fin m) :=
    FreeGroup.lift (Fin.insertNth (α := fun _ => FreeGroup (Fin m)) k 1 FreeGroup.of)
  have hf : f.comp (FreeGroup.map k.succAbove) =
      FreeGroup.lift fun b => (φ (mer (k.succAbove b)))⁻¹ :=
    FreeGroup.ext_hom _ _ fun b => by simp [f]
  obtain ⟨h, hh⟩ := FreeGroup.exists_conj_mul_mem_milnorRelations_kill (k := k)
    (ι := k.succAbove) (p := p) (f := f) (f' := f') (l := fun i => φ (lon i)⁻¹)
    (l' := fun i => φ' (lon' i)⁻¹) (g := g) (w := w) (w' := w') (n := n)
    (fun b => by simp [p]) (by simp [p]) (fun i hi => Fin.exists_succAbove_eq hi)
    k.succAbove_ne
    (by simp only [f, MonoidHom.comp_apply, FreeGroup.lift_apply_of, map_inv, hk1, inv_one])
    (hf ▸ hsub.bijective_abelianization)
    (by
      have hl : (fun i => φ (lon i)⁻¹) ∘ k.succAbove =
          fun b => (FundamentalGroup.map i₀ x (lon (k.succAbove b)))⁻¹ :=
        funext fun b => map_inv φ _
      rw [hf, hl]
      exact hsub.hasTorusLifting)
    (fun i => by
      rcases eq_or_ne i k with rfl | hi
      · simp only [g, Fin.insertNth_apply_same, f, f', MonoidHom.comp_apply,
          FreeGroup.lift_apply_of, map_inv, hk1, hk1', hgk]
        exact ⟨by group, by group⟩
      · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hi
        have h1 : φ' (mer' (k.succAbove b)) = g₀ b * φ (mer (k.succAbove b)) * (g₀ b)⁻¹ :=
          (hg₀ b).1
        have h2 : φ' (lon' (k.succAbove b)) = g₀ b * φ (lon (k.succAbove b)) * (g₀ b)⁻¹ :=
          (hg₀ b).2
        simp only [g, Fin.insertNth_apply_succAbove, f, f', MonoidHom.comp_apply,
          FreeGroup.lift_apply_of, map_inv, h1, h2]
        exact ⟨by group, by group⟩)
    (fun i => map_inv_mul_mem φ mer lon hq (hcond i))
    (fun i => map_inv_mul_mem φ' mer' lon' hq' (hcond' i))
  exact FreeGroup.milnor_congruence_of_kill hsym hsym' hh d u j le_rfl hnd

end Knot
