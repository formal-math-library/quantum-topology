import Canon.AlgebraicTopology.Operad.LittleCubes

namespace Operad.LittleCube

variable {n : ℕ}

/-- A little cube's embedding `toFun` sends the open unit cube `Jⁿ = (0, 1)ⁿ` into itself.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem mapsTo_toFun (c : LittleCube n) :
    Set.MapsTo c.toFun (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)
      (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) := fun t ht ↦
  Set.mem_univ_pi.2 fun i ↦ by
    have h := Set.mem_univ_pi.1 ht i
    have hw := sub_pos.2 (c.lo_lt_hi i)
    simp only [toFun, Set.mem_Ioo] at h ⊢
    constructor <;> nlinarith [c.zero_le_lo i, c.hi_le_one i, mul_pos hw h.1,
      mul_pos hw (sub_pos.2 h.2)]

/-- A little cube is determined by its embedding on the open unit cube: `c ↦ toFun c`, restricted
to `Jⁿ = (0, 1)ⁿ` as a map `Jⁿ → Jⁿ`, is injective.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem injective_restrict_toFun_d9 :
    Function.Injective fun c : LittleCube n ↦
      Set.MapsTo.restrict c.toFun _ _ (mapsTo_toFun c) := by
  intro c d h
  have e : ∀ s : ℝ, 0 < s → s < 1 → ∀ i,
      (c.hi i - c.lo i) * s + c.lo i = (d.hi i - d.lo i) * s + d.lo i := fun s hs0 hs1 i ↦ by
    have hs : (fun _ : Fin n ↦ s) ∈ Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1 :=
      Set.mem_univ_pi.2 fun _ ↦ ⟨hs0, hs1⟩
    have := congrFun (congrArg Subtype.val (congrFun h ⟨_, hs⟩)) i
    simpa only [Set.MapsTo.val_restrict_apply, toFun] using this
  have e1 := e (1 / 4) (by norm_num) (by norm_num)
  have e3 := e (3 / 4) (by norm_num) (by norm_num)
  ext i
  · linarith [e1 i, e3 i]
  · linarith [e1 i, e3 i]

/-- The embeddings `Jⁿ → Jⁿ` of the little cubes are exactly May's printed maps: the linear
embeddings of the open unit cube `Jⁿ = (0, 1)ⁿ` in itself with parallel axes,
`t ↦ (a₁t₁ + b₁, …, aₙtₙ + bₙ)` with every `aᵢ > 0`.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem range_restrict_toFun_d9 :
    Set.range (fun c : LittleCube n ↦ Set.MapsTo.restrict c.toFun _ _ (mapsTo_toFun c)) =
      {f | ∃ a b : Fin n → ℝ, (∀ i, 0 < a i) ∧
        ∀ t : Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1,
          (f t : Fin n → ℝ) = fun i ↦ a i * (t : Fin n → ℝ) i + b i} := by
  ext f
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i ↦ c.hi i - c.lo i, c.lo, fun i ↦ sub_pos.2 (c.lo_lt_hi i), fun _ ↦ rfl⟩
  · rintro ⟨a, b, ha, hf⟩
    have pt : ∀ (i : Fin n) (s : ℝ), 0 < s → s < 1 →
        0 < a i * s + b i ∧ a i * s + b i < 1 := fun i s hs0 hs1 ↦ by
      have hs : Function.update (fun _ : Fin n ↦ (1 / 2 : ℝ)) i s ∈
          Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1 :=
        Set.mem_univ_pi.2 fun k ↦ by
          rcases eq_or_ne k i with rfl | hk
          · simpa only [Function.update_self] using ⟨hs0, hs1⟩
          · rw [Function.update_of_ne hk]; norm_num
      have hm := Set.mem_univ_pi.1 (f ⟨_, hs⟩).2 i
      rw [hf] at hm
      simpa only [Function.update_self, Set.mem_Ioo] using hm
    have hb : ∀ i, 0 ≤ b i := fun i ↦ by
      by_contra hneg'
      have hneg := not_le.1 hneg'
      have hai := ha i
      set s := min (1 / 2) (-b i / a i) with hsdef
      have hs0 : 0 < s := lt_min (by norm_num) (div_pos (by linarith) hai)
      have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hle : a i * s ≤ a i * (-b i / a i) := mul_le_mul_of_nonneg_left (min_le_right _ _)
        hai.le
      have hq : a i * (-b i / a i) = -b i := by field_simp
      linarith [(pt i s hs0 hs1).1]
    have hab : ∀ i, a i + b i ≤ 1 := fun i ↦ by
      by_contra hbig'
      have hbig := not_le.1 hbig'
      have hai := ha i
      set s := max (1 / 2) ((1 - b i) / a i) with hsdef
      have hs0 : 0 < s := lt_max_of_lt_left (by norm_num)
      have hs1 : s < 1 := max_lt (by norm_num) (by rw [div_lt_one hai]; linarith)
      have hle : a i * ((1 - b i) / a i) ≤ a i * s := mul_le_mul_of_nonneg_left
        (le_max_right _ _) hai.le
      have hq : a i * ((1 - b i) / a i) = 1 - b i := by field_simp
      linarith [(pt i s hs0 hs1).2]
    refine ⟨⟨b, fun i ↦ a i + b i, hb, fun i ↦ by linarith [ha i], hab⟩, ?_⟩
    funext t
    apply Subtype.ext
    rw [hf, Set.MapsTo.val_restrict_apply]
    funext i
    simp only [toFun]
    ring

/-- The module's `unit` is May's `1 ∈ 𝒞ₙ(1)`, the identity embedding: its `toFun` is `id`.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem toFun_unit_d9 : (unit : LittleCube n).toFun = id := by
  funext t i
  simp only [toFun, unit, Pi.one_apply, Pi.zero_apply, sub_zero, one_mul, add_zero, id_eq]

/-- The module's `comp c d` is the little cube of the composite embedding, `c` after `d`:
`toFun (c.comp d) = toFun c ∘ toFun d`.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem toFun_comp_d9 (c d : LittleCube n) : (c.comp d).toFun = c.toFun ∘ d.toFun := by
  funext t i
  simp only [toFun, comp, Function.comp_apply]
  ring

end Operad.LittleCube
