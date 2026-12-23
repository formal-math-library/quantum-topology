import Canon.Geometry.Manifold.FlatConnection.Moduli

namespace FlatConnection.GoldmanAbelian

/-- The instance: for `Multiplicative ℤ` acting trivially on `ℤ`, the product form and the
torus tuple `a ↦ 1`, `b ↦ 0` (written additively), the cochain `e_a` lies in
`tangentCocycles` and `goldmanForm` takes the value `1` at `(e_a, e_b)`, the intersection number.
See more: teleman-five-lectures-tft, §2, unnumbered, pdf p. 7.
Catalogue: qt-con-atiyah-bott-goldman-symplectic-form-on-the-moduli-space-of-f. -/
theorem goldmanForm_int_torus :
    (Pi.single (0, 0) 1 : Fin 1 × Fin 2 → ℤ) ∈
        tangentCocycles (Representation.trivial ℤ (Multiplicative ℤ) ℤ)
          (fun x : Fin 1 × Fin 2 => if x.2 = 0 then Multiplicative.ofAdd 1 else 1) ∧
      goldmanForm (Representation.trivial ℤ (Multiplicative ℤ) ℤ) (LinearMap.mul ℤ ℤ)
          (fun x : Fin 1 × Fin 2 => if x.2 = 0 then Multiplicative.ofAdd 1 else 1)
          (Pi.single (0, 0) 1) (Pi.single (0, 1) 1) = 1 :=
  ⟨LinearMap.mem_ker.2 (by decide +kernel), by decide +kernel⟩

/-- The dropped assumption fails at the same instance: `Multiplicative ℤ` is abelian (a simple
Lie group is not), and it is not a simple group (the even integers are a normal subgroup that is
neither trivial nor everything).
See more: teleman-five-lectures-tft, §2, unnumbered, pdf p. 7.
Catalogue: qt-con-atiyah-bott-goldman-symplectic-form-on-the-moduli-space-of-f. -/
theorem abelian_not_simple_int :
    (∀ a b : Multiplicative ℤ, a * b = b * a) ∧ ¬ IsSimpleGroup (Multiplicative ℤ) := by
  refine ⟨mul_comm, fun hs => ?_⟩
  have hn : (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))).Normal :=
    Subgroup.normal_of_isMulCommutative _
  rcases hs.eq_bot_or_eq_top_of_normal _ hn with h | h
  · have h2 : Multiplicative.ofAdd (2 : ℤ) ∈ (⊥ : Subgroup (Multiplicative ℤ)) :=
      h ▸ Subgroup.mem_zpowers _
    rw [Subgroup.mem_bot, ofAdd_eq_one] at h2
    exact absurd h2 (by decide)
  · have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)) :=
      h ▸ Subgroup.mem_top _
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h1
    have h' := congrArg Multiplicative.toAdd hn
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at h'
    omega

end FlatConnection.GoldmanAbelian
