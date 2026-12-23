import Canon.CobordismSingularities.Structured.Proofs.Excision.Walls

/-!
# The values of products with links

A representative over a point and one of a point of its link give one value over the offset of
this point: the offset determines the point of the link, and rotating the representative of that
point rotates the value.  So where the representatives over each point of a link differ by
rotations, a point of a product has one value in each codimension.

## Main results

* `CobordismSingularities.Structured.Excision.IsWalls.exists_offset_isOver`: every point gives
  a value.
* `CobordismSingularities.Structured.Excision.IsWalls.eq_of_isOver`: offsets determine points.
* `CobordismSingularities.Structured.Excision.value_eq_of_mem_productSet`: one value.
-/

open Set Canon Canon.Bordism

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l : ℕ} {X : ConfigShape n k} {i : Fin k} {β : StratumRep X i.succ}

/-- The walls of no vector are no vector. -/
theorem IsWalls.snd_eq_zero (hβ : IsWalls i β) {j : ℕ} {e pt V : ℕ → ℝ}
    (h : ((e, 0), (pt, V)) ∈ β.walls j) : V = 0 := by
  have h' := hβ.smul_mem j e 0 pt V (0 : ℝ) h
  rw [smul_zero, zero_smul] at h'
  exact congrArg Prod.snd (hβ.unique j _ h _ h' rfl)

/-- **Every point of a link gives a value.** -/
theorem IsWalls.exists_offset_isOver (hβ : IsWalls i β) {j : Fin ((i : ℕ) + 1)} {e : ℕ → ℝ}
    {r : StratumRep X (j.castLE (Nat.succ_le_succ i.isLt.le))} (hr : (e, r) ∈ X.link i β.frame j) :
    ∃ pt r', IsOver β e r pt r' := by
  obtain ⟨⟨pt, V₀⟩, h₀⟩ := (hβ.domain j e 0).2 ⟨r, hr, Submodule.zero_mem _⟩
  obtain rfl := hβ.snd_eq_zero h₀
  have hvec : ∀ d, ∃ V, ((e, r.vec d), (pt, V)) ∈ β.walls j := fun d ↦ by
    obtain ⟨⟨pt', V⟩, h⟩ := (hβ.domain j e _).2 ⟨r, hr, Submodule.subset_span ⟨d, rfl⟩⟩
    obtain rfl := hβ.point_eq j e _ _ pt' pt _ _ h h₀
    exact ⟨V, h⟩
  choose V hV using hvec
  exact ⟨pt, ⟨r.frame, fun d ↦ (V d, 0) + boxComb i.succ β.vec (r.vec d).2,
    compWalls β.walls e r⟩, h₀, rfl, fun d ↦ ⟨V d, hV d, rfl⟩, rfl⟩

/-- **Offsets determine the points of links.** -/
theorem IsWalls.eq_of_isOver (hβ : IsWalls i β) {Q : Type} {j : ℕ} {e e' pt : ℕ → ℝ}
    {r r' r₁ r₁' : Rep Q n j} (h : IsOver β e r pt r₁) (h' : IsOver β e' r' pt r₁') : e = e' :=
  congrArg Prod.fst (hβ.injective j _ h.offset _ h'.offset rfl rfl :)

/-- A representative of a point of a link gives one representative over an offset. -/
theorem IsWalls.isOver_unique (hβ : IsWalls i β) {Q : Type} {j : ℕ} {e pt : ℕ → ℝ}
    {r r₁ r₂ : Rep Q n j} (h : IsOver β e r pt r₁) (h' : IsOver β e r pt r₂) : r₁ = r₂ := by
  refine Rep.ext (h.frame.trans h'.frame.symm) (funext fun d ↦ ?_)
    (h.walls.trans h'.walls.symm)
  obtain ⟨V, hV, he⟩ := h.vec d
  obtain ⟨V', hV', he'⟩ := h'.vec d
  obtain rfl : V = V' := (congrArg Prod.snd (hβ.unique j _ hV _ hV' rfl) :)
  exact he.trans he'.symm

/-- **One value in each codimension over a point of a product.** -/
theorem value_eq_of_mem_productSet (hβ : IsWalls i β)
    (hsmul : ∀ (j : Fin ((i : ℕ) + 1)) e (r r' : StratumRep X (j.castLE
      (Nat.succ_le_succ i.isLt.le))), (e, r) ∈ X.link i β.frame j → (e, r') ∈ X.link i β.frame j →
        ∃ g : Matrix.orthogonalGroup
          (Fin (n - (j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)))) ℝ, g • r = r')
    {w : Point n l} {z z' : Point n l × ConfigValue X} (hz : z ∈ productSet i {(w, β)})
    (hz' : z' ∈ productSet i {(w, β)}) (h₁ : z.1 = z'.1) (hc : codim z.2 = codim z'.2) :
    z = z' := by
  obtain ⟨_, rfl, j, e, r, hr, pt, r₁, hover, hp, hv⟩ := hz
  obtain ⟨_, rfl, j', e', r', hr', pt', r₁', hover', hp', hv'⟩ := hz'
  obtain rfl : j = j' := Fin.ext (by rw [hv, hv'] at hc; exact hc)
  obtain rfl : pt = pt' := add_right_cancel
    (congrArg (fun q : Point n l ↦ q.1.1) (hp.symm.trans (h₁.trans hp')) :)
  obtain rfl := hβ.eq_of_isOver hover hover'
  obtain ⟨g, rfl⟩ := hsmul j e r r' hr hr'
  obtain rfl := hβ.isOver_unique (IsOver.smul
    (j := ((j.castLE (Nat.succ_le_succ i.isLt.le) : Fin (k + 1)) : ℕ)) hβ hover g) hover'
  exact Prod.ext h₁ (hv.trans ((mkValue_eq_iff.2 ⟨g, rfl⟩).symm.trans hv'.symm))

end CobordismSingularities.Structured.Excision
