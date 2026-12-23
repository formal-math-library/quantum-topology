import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.RestrictBoxes
import Canon.Lemmas.Checks.PointedMorita.FlagConstructible

/-!
# Flag grids with larger boxes

A morphism of flag grids that keeps the shape only enlarges the boxes.  The box of a cell meets the
subspaces of the flag that the cell crosses, however large it is, so a factorization algebra that is
constructible for the flag inverts such a morphism.

## Main results

* `FactorizationHomology.FlagGrid.forall_zero_mem_iff`: the subspaces that a box meets.
* `FactorizationHomology.FlagGrid.isInvertibleEdge_toFam`
-/

universe u

open CategoryTheory Opposite SSet Simplicial TopologicalSpace InfinityCat

namespace FactorizationHomology.FlagGrid

variable {n k : ℕ} {J : DeltaN.{u} n}

/-- The subspaces of the flag that an open box meets. -/
theorem nonempty_inter_flagSubspace_iff {lo hi : Fin n → ℝ} (h : ∀ d, lo d < hi d) (r : ℕ) :
    (ULift.down ⁻¹' (Set.univ.pi fun d => Set.Ioo (lo d) (hi d)) ∩ flagSubspace.{u} n r).Nonempty ↔
      ∀ d : Fin n, (d : ℕ) < r → lo d < 0 ∧ 0 < hi d := by
  constructor
  · rintro ⟨x, hx, hx'⟩ d hd
    have := hx d trivial
    rwa [hx' d hd] at this
  · refine fun hr => ⟨⟨fun d => if (d : ℕ) < r then 0 else (lo d + hi d) / 2⟩, fun d _ => ?_,
      fun d hd => if_pos hd⟩
    by_cases hd : (d : ℕ) < r
    · simpa [hd] using hr d hd
    · have := h d
      simp only [hd, if_false]
      constructor <;> linarith

/-- A morphism that jumps somewhere is not constant. -/
theorem not_isConstantAt {K : Fin n → SimplexCategory} {f : J ⟶ DeltaN.of.{u} K} {d : Fin n}
    {l : Fin (J.shape d).len} (h : (f d).toOrderHom l.castSucc ≠ (f d).toOrderHom l.succ) :
    ¬IsConstantAt f d := by
  rintro ⟨v, hv⟩
  exact h (by rw [hv]; rfl)

/-- **A box meets a subspace of the flag** if and only if the morphism of its grid jumps at its cell
in all directions that vanish there. -/
theorem forall_zero_mem_iff {lo hi : ∀ d, Fin (J.shape d).len → ℝ}
    {f : J ⟶ DeltaN.of.{u} (flagIndex n k)}
    (hf : FitsFlag (fun _ j => (j : ℝ) - 1) (flagUpper n k) lo hi f) {r : ℕ} (hr : r ≤ k)
    (c : DeltaN.Cell J.shape) :
    (∀ d : Fin n, (d : ℕ) < r → lo d (c d) < 0 ∧ 0 < hi d (c d)) ↔
      ∀ d : Fin n, (d : ℕ) < r →
        (f d).toOrderHom (c d).castSucc ≠ (f d).toOrderHom (c d).succ := by
  have step : ∀ d : Fin n, (d : ℕ) < r → (∀ e < d, ¬IsConstantAt f e) →
      (lo d (c d) < 0 ∧ 0 < hi d (c d) ↔
        (f d).toOrderHom (c d).castSucc ≠ (f d).toOrderHom (c d).succ) := by
    intro d hd he
    have hdk : (d : ℕ) < k := hd.trans_le hr
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hf d he (c d)
    have hmono := (f d).toOrderHom.monotone (Fin.castSucc_lt_succ (i := c d)).le
    generalize (f d).toOrderHom (c d).castSucc = v at *
    generalize (f d).toOrderHom (c d).succ = v' at *
    have hle : (v' : ℕ) ≤ 1 := by
      have := v'.is_lt
      simp only [flagIndex, if_pos hdk, SimplexCategory.len_mk] at this
      omega
    simp only [flagUpper, if_pos hdk] at h₂ h₄
    beta_reduce at h₁ h₃
    rw [Fin.le_def] at hmono
    rw [ne_eq, Fin.ext_iff]
    constructor
    · rintro ⟨hlo, hhi⟩ e
      have h₀ : (v : ℕ) < 1 := by exact_mod_cast (by linarith : (v : ℝ) < 1)
      have h₀' : 0 < (v' : ℕ) := by exact_mod_cast hhi.trans h₄
      omega
    · intro hne
      obtain ⟨hv, hv'⟩ : (v : ℕ) = 0 ∧ (v' : ℕ) = 1 := by omega
      rw [hv] at h₂
      rw [hv'] at h₃
      exact ⟨by simpa using h₂, by simpa using h₃⟩
  constructor
  · intro h d
    induction d using WellFoundedLT.induction with | _ d ih =>
    exact fun hd => (step d hd fun e he =>
      not_isConstantAt (ih e he ((Fin.lt_def.1 he).trans hd))).1 (h d hd)
  · exact fun h d hd => (step d hd fun e he =>
      not_isConstantAt (h e ((Fin.lt_def.1 he).trans hd))).2 (h d hd)

/-- The jumps of a morphism at a cell, in the directions that vanish on a subspace of the flag,
depend on its globular morphism only. -/
theorem forall_ne_iff {K : Fin n → SimplexCategory} {f f' : J ⟶ DeltaN.of.{u} K}
    (h : (globularSetoid K J) f f') (r : ℕ) (c : DeltaN.Cell J.shape) :
    (∀ d : Fin n, (d : ℕ) < r → (f d).toOrderHom (c d).castSucc ≠ (f d).toOrderHom (c d).succ) ↔
      ∀ d : Fin n, (d : ℕ) < r →
        (f' d).toOrderHom (c d).castSucc ≠ (f' d).toOrderHom (c d).succ := by
  obtain rfl | ⟨d, h, hd⟩ := h
  · rfl
  by_cases hdr : (d : ℕ) < r
  · refine iff_of_false (fun e => not_isConstantAt (e d hdr) hd) fun e => ?_
    have := e d hdr
    rw [← h d le_rfl] at this
    exact not_isConstantAt this hd
  · refine forall₂_congr fun e he => ?_
    rw [h e (Fin.le_def.2 (by omega))]

/-- **A factorization algebra that is constructible for the flag inverts the morphisms of flag grids
that only enlarge the boxes.** -/
theorem isInvertibleEdge_toFam {k : ℕ} {C : SymmetricMonoidalInfinityCategory.{u}}
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total} (hF : IsFlagConstructible k C F)
    {g g' : CubeFlagGrid.{u} n k} (f : g ⟶ g') (h : g.base = g'.base) (hf : f.1 = eqToHom h) :
    IsInvertibleEdge (Edge.mk' (F.app _ (ComposableArrows.mk₁ (toFam.map f)))) := by
  obtain ⟨B, lo, hi, hlt, hsep, φ, hφ, hfit⟩ := g
  obtain ⟨B', lo', hi', hlt', hsep', φ', hφ', hfit'⟩ := g'
  obtain rfl : B = B' := h
  obtain ⟨f, hfU⟩ := f
  obtain rfl : f = 𝟙 B := hf
  refine isInvertibleEdge_app_of_members hF.1.1 _ (Equiv.refl _)
    (fun a => congrFun ((DeltaN.cut n).map_id B.1) a) fun a => ?_
  let c := (DeltaN.cellEquiv B.1.unop.shape).symm a
  refine hF.2 _ _ _ ⟨_, _, fun d => hlt d (c d), rfl⟩ ⟨_, _, fun d => hlt' d (c d), rfl⟩
    fun r hr => ?_
  exact (nonempty_inter_flagSubspace_iff (fun d => hlt d (c d)) r).trans
    ((forall_zero_mem_iff hfit hr c).trans ((forall_ne_iff (Quotient.exact (hφ.trans hφ'.symm)) r
      c).trans ((forall_zero_mem_iff hfit' hr c).symm.trans
        (nonempty_inter_flagSubspace_iff (fun d => hlt' d (c d)) r).symm)))

end FactorizationHomology.FlagGrid
