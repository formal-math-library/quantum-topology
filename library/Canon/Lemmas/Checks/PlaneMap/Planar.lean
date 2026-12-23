import Canon.Lemmas.Checks.PlaneGraph.Planar
import Canon.Lemmas.Checks.PlaneMap.Curves
import Canon.Lemmas.Checks.PlaneMap.Drawing
import Canon.Lemmas.Graph.PlanarPotentials

/-!
# Planar multigraphs are those with a drawing in the plane

A finite multigraph has a rotation system with Euler characteristic two on every component exactly
when it can be drawn in the plane without crossings.

## Main results

* `Checks.PlaneMap.exists_isDrawing`: a planar multigraph has a drawing.
* `Checks.PlaneMap.isPlanar_iff`: the equivalence.
-/

open Set Graph CombinatorialMapB

namespace Checks.PlaneMap

variable {α β : Type*} {G : Graph α β}

/-- A planar multigraph has a drawing in the plane without crossings. -/
theorem exists_isDrawing (h : G.IsPlanar) : ∃ p γ, IsDrawing G p γ := by
  classical
  have hE : Finite E(G) := h.2.1
  have hV : Finite V(G) := h.1
  cases nonempty_fintype (E(G) × Bool)
  obtain ⟨base, σ, hσ, hpot⟩ := h.exists_hasFacePotentials
  have h0 : IsGenusZero σ G.dartFlip := by
    rw [isGenusZero_iff_euler _ _ G.dartFlip_apply_dartFlip G.dartFlip_apply_ne]
    exact (hasFacePotentials_iff_euler σ _ G.dartFlip_apply_dartFlip G.dartFlip_apply_ne).1 hpot
  obtain ⟨η, hη⟩ := exists_isPlaneMap G.dartFlip_apply_dartFlip G.dartFlip_apply_ne h0
  obtain ⟨r, hr, hηr⟩ := exists_norm_lt hη.continuousOn
  obtain ⟨k, hk⟩ := Countable.exists_injective_nat V(G)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the darts at a vertex begin at one point
  have hbase : ∀ d e, base d = base e ↔ η d 0 = η e 0 := by
    intro d e
    rw [hη.vertex]
    refine ⟨hσ.2.2 d e, fun hde => ?_⟩
    exact Equiv.Perm.SameCycle.rel_of_forall_rel_apply (r := fun d e => base d = base e)
      ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ (fun d => (hσ.2.1 d).symm) hde
  -- isolated vertices lie away from the edges
  set p : α → ℂ := fun x => if hx : ∃ d, base d = x then η hx.choose 0 else
    if hx : x ∈ V(G) then ((r + k ⟨x, hx⟩ : ℝ) : ℂ) else 0 with hp
  have hp1 : ∀ d, p (base d) = η d 0 := by
    intro d
    have hd : ∃ e, base e = base d := ⟨d, rfl⟩
    rw [hp]
    simp only [hd, dif_pos]
    exact (hbase _ _).1 hd.choose_spec
  have hp2 : ∀ x (hx : x ∈ V(G)), (∃ d, base d = x) ∨ p x = ((r + k ⟨x, hx⟩ : ℝ) : ℂ) := by
    intro x hx
    by_cases h1 : ∃ d, base d = x
    · exact Or.inl h1
    · exact Or.inr (by simp only [hp, h1, hx, dif_pos, dif_neg, not_false_iff])
  have hp3 : ∀ (k : ℕ) d, ∀ t ∈ Icc (0 : ℝ) 1, η d t ≠ ((r + k : ℝ) : ℂ) := by
    intro k d t ht h1
    have h2 := hηr d t ht
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨p, fun e => if he : e ∈ E(G) then η (⟨e, he⟩, false) else 0, ?_, fun e he => ?_,
    fun e he => ?_, fun e he t ht x hx => ?_, fun e he f hf s hs t ht hst => ?_⟩
  · intro x hx y hy hxy
    rcases hp2 x hx with ⟨d, rfl⟩ | h1 <;> rcases hp2 y hy with ⟨e, rfl⟩ | h2
    · rwa [hp1, hp1, ← hbase] at hxy
    · rw [hp1, h2] at hxy
      exact absurd hxy (hp3 _ d 0 h01)
    · rw [hp1, h1] at hxy
      exact absurd hxy.symm (hp3 _ e 0 h01)
    · rw [h1, h2] at hxy
      have h3 : (k ⟨x, hx⟩ : ℝ) = k ⟨y, hy⟩ := by
        have h4 := Complex.ofReal_injective hxy
        linarith
      exact congrArg Subtype.val (hk (Nat.cast_injective h3))
  · simp only [he, dif_pos]
    exact hη.continuousOn _
  · simp only [he, dif_pos]
    refine ⟨base (⟨e, he⟩, false), base (⟨e, he⟩, true), hσ.1 ⟨e, he⟩, (hp1 _).symm, ?_⟩
    have h1 := hη.flip (⟨e, he⟩, false) 0
    rw [sub_zero] at h1
    exact h1.symm.trans (hp1 _).symm
  · simp only [he, dif_pos]
    rcases hp2 x hx with ⟨d, rfl⟩ | h1
    · rw [hp1]
      intro h2
      rcases hη.inj _ d t ht 0 h01 h2 with ⟨-, h3⟩ | ⟨-, h3⟩
      · exact ht.1.ne h3
      · linarith [ht.2]
    · rw [h1]
      exact hp3 _ _ t (Ioo_subset_Icc_self ht)
  · simp only [he, hf, dif_pos] at hst
    rcases hη.inj _ _ s hs t (Ioo_subset_Icc_self ht) hst with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨(congrArg (fun d => (d.1 : β)) h1).symm, h2.symm⟩
    · exact absurd (congrArg Prod.snd h1) (by simp [Graph.dartFlip])

/-- **Planarity is drawability.**  A multigraph is planar, in terms of rotation systems, exactly
when it is finite and has a drawing in the plane without crossings. -/
theorem isPlanar_iff : G.IsPlanar ↔ V(G).Finite ∧ E(G).Finite ∧ ∃ p γ, IsDrawing G p γ :=
  ⟨fun h => ⟨h.1, h.2.1, exists_isDrawing h⟩, fun ⟨hV, hE, _, _, h⟩ => h.isPlanar hV hE⟩

end Checks.PlaneMap
