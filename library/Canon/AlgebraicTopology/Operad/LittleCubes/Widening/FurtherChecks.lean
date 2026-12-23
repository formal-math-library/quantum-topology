import Canon.AlgebraicTopology.Operad.LittleCubes

namespace Operad.LittleCube

variable {n : ℕ}

/-- The map of a little cube sends the open unit cube `Jⁿ = (0, 1)ⁿ` into itself: `f(Jⁿ) ⊆ Jⁿ`.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem toFun_mapsTo_openCube (c : LittleCube n) :
    Set.MapsTo c.toFun (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)
      (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) := fun t ht ↦
  Set.mem_univ_pi.2 fun i ↦ by
    have h := Set.mem_univ_pi.1 ht i
    have hw := sub_pos.2 (c.lo_lt_hi i)
    simp only [Set.mem_Ioo] at h ⊢
    simp only [toFun]
    constructor <;> nlinarith [c.zero_le_lo i, c.hi_le_one i, mul_pos hw h.1,
      mul_pos hw (sub_pos.2 h.2)]

/-- A little cube is determined by its map on the open unit cube `(0, 1)ⁿ`: the assignment
`c ↦ toFun c` restricted to `(0, 1)ⁿ` is injective.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem injective_restrict_toFun :
    Function.Injective fun c : LittleCube n ↦
      (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1).domRestrict c.toFun := by
  intro c d h
  have hα : (fun _ ↦ 1 / 4 : Fin n → ℝ) ∈ Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1 :=
    Set.mem_univ_pi.2 fun _ ↦ by norm_num
  have hβ : (fun _ ↦ 3 / 4 : Fin n → ℝ) ∈ Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1 :=
    Set.mem_univ_pi.2 fun _ ↦ by norm_num
  have hlh : ∀ i, c.lo i = d.lo i ∧ c.hi i = d.hi i := fun i ↦ by
    have a1 : (c.hi i - c.lo i) * (1 / 4) + c.lo i = (d.hi i - d.lo i) * (1 / 4) + d.lo i :=
      congrFun (congrFun h ⟨_, hα⟩) i
    have a2 : (c.hi i - c.lo i) * (3 / 4) + c.lo i = (d.hi i - d.lo i) * (3 / 4) + d.lo i :=
      congrFun (congrFun h ⟨_, hβ⟩) i
    constructor <;> linarith
  exact LittleCube.ext (funext fun i ↦ (hlh i).1) (funext fun i ↦ (hlh i).2)

/-- The maps of the little cubes on the open unit cube `Jⁿ = (0, 1)ⁿ` are exactly May's linear
embeddings of `Jⁿ` in `Jⁿ` with parallel axes: the maps `g` on `Jⁿ` that land in `Jⁿ` and have
the form `g(t)ᵢ = aᵢ tᵢ + bᵢ` with every `aᵢ > 0`.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem range_restrict_toFun :
    Set.range (fun c : LittleCube n ↦
      (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1).domRestrict c.toFun) =
    {g : (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) → Fin n → ℝ |
      (∀ t, g t ∈ Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ∧
      ∃ a b : Fin n → ℝ, (∀ i, 0 < a i) ∧ ∀ t, g t = fun i ↦ a i * t.1 i + b i} := by
  ext g
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun t ↦ toFun_mapsTo_openCube c t.2, fun i ↦ c.hi i - c.lo i, c.lo,
      fun i ↦ sub_pos.2 (c.lo_lt_hi i), fun _ ↦ rfl⟩
  · rintro ⟨hJ, a, b, ha, hg⟩
    have key : ∀ i, 0 ≤ b i ∧ a i + b i ≤ 1 := fun i ↦ by
      have hs : ∀ s ∈ Set.Ioo (0 : ℝ) 1, a i * s + b i ∈ Set.Ioo (0 : ℝ) 1 := fun s hs ↦ by
        have hu : Function.update (fun _ ↦ (1 / 2 : ℝ)) i s ∈
            Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1 :=
          Set.mem_univ_pi.2 fun v ↦ by
            rcases eq_or_ne v i with rfl | hv
            · simpa using hs
            · rw [Function.update_of_ne hv]; norm_num
        have h := Set.mem_univ_pi.1 (hJ ⟨_, hu⟩) i
        rw [hg] at h
        simpa using h
      have hw := ha i
      refine (Set.Ioo_subset_Ioo_iff (by linarith : b i < a i + b i)).1 fun y hy ↦ ?_
      have hm : (y - b i) / a i ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith [hy.1]) hw, by rw [div_lt_iff₀ hw]; linarith [hy.2]⟩
      have e : a i * ((y - b i) / a i) + b i = y := by
        rw [mul_div_cancel₀ _ hw.ne']; ring
      rw [← e]
      exact hs _ hm
    refine ⟨⟨b, a + b, fun i ↦ (key i).1, fun i ↦ ?_, fun i ↦ (key i).2⟩, ?_⟩
    · show b i < a i + b i
      linarith [ha i]
    · funext t
      rw [hg t]
      funext i
      show ((a + b) i - b i) * t.1 i + b i = a i * t.1 i + b i
      simp only [Pi.add_apply]
      ring

/-- The map of the unit cube is the identity: May's `1 ∈ 𝒞ₙ(1)` is the identity embedding.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem toFun_unit : (unit : LittleCube n).toFun = id := by
  funext t i
  simp only [toFun, unit, Pi.one_apply, Pi.zero_apply, sub_zero, one_mul, add_zero, id]

/-- The map of the composite cube `c.comp d` is the map of `c` after the map of `d`, as in May's
`γ(c; d₁, …, dₖ) = c ∘ (d₁ + ⋯ + dₖ)`.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem toFun_comp (c d : LittleCube n) : (c.comp d).toFun = c.toFun ∘ d.toFun := by
  funext t i
  simp only [toFun, comp, Function.comp_apply]
  ring

end Operad.LittleCube
