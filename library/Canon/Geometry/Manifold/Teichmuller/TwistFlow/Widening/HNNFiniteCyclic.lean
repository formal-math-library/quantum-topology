import Canon.Geometry.Manifold.Teichmuller.TwistFlow

namespace TwistFlowWidening.HNNFiniteCyclic

open HNNExtension

/-- The symmetric group `S₃`. -/
abbrev P3 : Type := Equiv.Perm (Fin 3)

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
def c3 : P3 := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The cyclic subgroup `⟨c3⟩` of order 3. -/
abbrev A3 : Subgroup P3 := Subgroup.zpowers c3

/-- The HNN extension of `S₃` over `⟨c3⟩` with the identity identification: `t c3 t⁻¹ = c3`. -/
abbrev HA3 : Type := HNNExtension P3 A3 A3 (MulEquiv.refl _)

/-- The representation `HA3 → S₃`: the identity on `S₃` and `t ↦ c3` (which commutes with `A3`). -/
def φA : HA3 →* P3 :=
  lift (MonoidHom.id P3) c3 fun a => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 a.2
    simp only [MonoidHom.id_apply, MulEquiv.refl_apply]
    rw [← hk]
    exact (Commute.self_zpow c3 k).eq

/-- `c3` centralizes `φ(A3) = ⟨c3⟩`. -/
theorem c3_mem_centralizer :
    c3 ∈ Subgroup.centralizer ((A3.map (φA.comp of) : Subgroup P3) : Set P3) := by
  refine Subgroup.mem_centralizer_iff.2 fun h hh => ?_
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.1 hh
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
  simp only [MonoidHom.comp_apply, φA, lift_of, MonoidHom.id_apply]
  exact (Commute.zpow_self c3 k).eq

/-- The centralizer clause is not idle here: the transposition `(0 1)` does not commute with
`c3 ∈ φ(A3)`, so it is no admissible `ζ`. -/
theorem swap_mul_c3_ne : (Equiv.swap 0 1 : P3) * c3 ≠ c3 * Equiv.swap 0 1 := by
  decide

/-- The definition at the instance: the twist by `ζ = c3` sends the stable letter to
`φ(t) ζ = c3² = c3⁻¹`, which is not `φ(t) = c3`. -/
theorem twistHom_φA_t :
    twistHom φA ⟨c3, c3_mem_centralizer⟩ t = c3⁻¹ ∧
      twistHom φA ⟨c3, c3_mem_centralizer⟩ t ≠ φA t := by
  simp only [twistHom, lift_t, φA]
  decide

/-- The twist by `ζ = c3` fixes `φ` on the base group `S₃`. -/
theorem twistHom_φA_of (g : P3) : twistHom φA ⟨c3, c3_mem_centralizer⟩ (of g) = g := by
  simp [twistHom, φA]

/-- The assumption that the source makes and the definition drops, negated at the instance: the
associated subgroup `A3 = ⟨c3⟩` is not infinite cyclic (in the source `A = ⟨α₊⟩ ≅ ℤ`). -/
theorem isEmpty_A3_mulEquiv_int : IsEmpty (A3 ≃* Multiplicative ℤ) := by
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  refine ⟨fun e => ?_⟩
  have : Finite (Multiplicative ℤ) := Finite.of_equiv A3 e.toEquiv
  exact not_finite (Multiplicative ℤ)

/-- The HNN extension of `S₃` over the trivial subgroup (the free product `S₃ * ⟨t⟩`). -/
abbrev HB3 : Type := HNNExtension P3 (⊥ : Subgroup P3) ⊥ (MulEquiv.refl _)

/-- The representation `HB3 → S₃`: the identity on `S₃` and `t ↦ c3`. -/
def φB : HB3 →* P3 :=
  lift (MonoidHom.id P3) c3 fun a => by simp [Subgroup.mem_bot.1 a.2]

/-- Every element centralizes `φ(⊥) = 1`. -/
theorem mem_centralizer_φB (g : P3) :
    g ∈ Subgroup.centralizer (((⊥ : Subgroup P3).map (φB.comp of) : Subgroup P3) : Set P3) := by
  rw [Subgroup.map_bot]
  refine Subgroup.mem_centralizer_iff.2 fun h hh => ?_
  rw [SetLike.mem_coe, Subgroup.mem_bot] at hh
  simp [hh]

/-- A degenerate witness (the associated subgroup is trivial): the twist by `ζ = c3` sends the
stable letter to `c3⁻¹`. -/
theorem twistHom_φB_t : twistHom φB ⟨c3, mem_centralizer_φB c3⟩ t = c3⁻¹ := by
  simp only [twistHom, lift_t, φB]
  decide

/-- At the degenerate witness the associated subgroup `⊥` is not infinite cyclic. -/
theorem isEmpty_bot_mulEquiv_int : IsEmpty ((⊥ : Subgroup P3) ≃* Multiplicative ℤ) := by
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  refine ⟨fun e => ?_⟩
  have : Finite (Multiplicative ℤ) := Finite.of_equiv _ e.toEquiv
  exact not_finite (Multiplicative ℤ)

/-- The printed case back, for every HNN extension: `twistHom φ ζ` is `φ` on the base group and
sends the stable letter to `φ(t) ζ`, formula (4.6). -/
theorem twistHom_of_and_t {K : Type*} [Group K] {A B : Subgroup K} {e : A ≃* B} {G : Type*}
    [Group G] (φ : HNNExtension K A B e →* G)
    (ζ : Subgroup.centralizer ((A.map (φ.comp of) : Subgroup G) : Set G)) (k : K) :
    twistHom φ ζ (of k) = φ (of k) ∧ twistHom φ ζ t = φ t * ζ := by
  simp [twistHom]

end TwistFlowWidening.HNNFiniteCyclic
