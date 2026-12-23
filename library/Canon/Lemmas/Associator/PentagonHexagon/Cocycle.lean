import Canon.Lemmas.Associator.PentagonHexagon.LowDegree

/-!
# The hexagon defect of a pentagon solution is a two-cocycle

Moving a strand `a` past three strands `b`, `c`, `d` can be done by the hexagons for `a | b, cd`
and `a | c, d`, or by those for `a | bc, d` and `a | b, c`. Four pentagons, at the four positions
of `a`, show that the two products differ exactly by conjugation with the associator of `b`, `c`,
`d`, which commutes with the braiding of `a` past the three strands. In the lowest degree in
which the hexagon fails, its defect `G` therefore satisfies
`G(x + y, z) + G(x, y) = G(x, y + z) + G(y, z)`.

## Main results

* `Associator.coeff_hexagonSide_cocycle`: the cocycle equation.
-/

open PowerSeries ChordDiagram

namespace Associator

/-- The four pentagons and three commutations that compare the two ways of moving a strand past
three strands. -/
theorem two_paths_eq {G : Type*} [Group G]
    {A₁ A₂ A₃ A₄ β B₁ B₂ B₄ B₅ C₁ C₂ C₃ C₅ D₂ D₃ D₄ R₁ R₂ R₃ : G}
    (hA : A₁ * A₃ = β * A₂ * A₄) (hB : B₁ * A₃ = B₂ * B₄ * B₅) (hC : C₁ * C₃ = C₂ * B₄ * C₅)
    (hD : C₁ * D₃ = D₂ * D₄ * β) (h₁ : Commute A₃ R₁) (h₂ : Commute B₄ R₂)
    (h₃ : Commute C₁ R₃) :
    D₄⁻¹ * D₂⁻¹ * R₃ * C₂ * R₂ * B₂⁻¹ * B₁ * R₁ * A₁⁻¹ * β =
      β * (D₃⁻¹ * R₃ * C₃ * C₅⁻¹ * R₂ * B₅ * R₁ * A₄⁻¹ * A₂⁻¹) := by
  have eA : A₄⁻¹ * A₂⁻¹ = A₃⁻¹ * A₁⁻¹ * β := by
    rw [← mul_inv_rev A₁ A₃, hA]; group
  have eB : B₅ * A₃⁻¹ = B₄⁻¹ * B₂⁻¹ * B₁ := by
    rw [show B₁ = B₂ * B₄ * B₅ * A₃⁻¹ by rw [← hB]; group]; group
  have eC : C₃ * C₅⁻¹ * B₄⁻¹ = C₁⁻¹ * C₂ := by
    rw [show C₂ = C₁ * C₃ * C₅⁻¹ * B₄⁻¹ by rw [hC]; group]; group
  have eD : D₄⁻¹ * D₂⁻¹ = β * D₃⁻¹ * C₁⁻¹ := by
    rw [show C₁ = D₂ * D₄ * β * D₃⁻¹ by rw [← hD]; group]; group
  have s₁ := h₁.inv_left.eq
  have s₂ := h₂.inv_left.eq
  have s₃ := h₃.inv_left.eq
  calc D₄⁻¹ * D₂⁻¹ * R₃ * C₂ * R₂ * B₂⁻¹ * B₁ * R₁ * A₁⁻¹ * β
      = β * D₃⁻¹ * (C₁⁻¹ * R₃) * C₂ * R₂ * B₂⁻¹ * B₁ * R₁ * A₁⁻¹ * β := by rw [eD]; group
    _ = β * D₃⁻¹ * R₃ * (C₁⁻¹ * C₂) * R₂ * B₂⁻¹ * B₁ * R₁ * A₁⁻¹ * β := by rw [s₃]; group
    _ = β * D₃⁻¹ * R₃ * C₃ * C₅⁻¹ * (B₄⁻¹ * R₂) * B₂⁻¹ * B₁ * R₁ * A₁⁻¹ * β := by
      rw [← eC]; group
    _ = β * D₃⁻¹ * R₃ * C₃ * C₅⁻¹ * R₂ * (B₄⁻¹ * B₂⁻¹ * B₁) * R₁ * A₁⁻¹ * β := by rw [s₂]; group
    _ = β * D₃⁻¹ * R₃ * C₃ * C₅⁻¹ * R₂ * B₅ * (A₃⁻¹ * R₁) * A₁⁻¹ * β := by rw [← eB]; group
    _ = β * D₃⁻¹ * R₃ * C₃ * C₅⁻¹ * R₂ * B₅ * R₁ * (A₃⁻¹ * A₁⁻¹ * β) := by rw [s₁]; group
    _ = β * (D₃⁻¹ * R₃ * C₃ * C₅⁻¹ * R₂ * B₅ * R₁ * A₄⁻¹ * A₂⁻¹) := by rw [← eA]; group

variable {K : Type*} [Field K] [Algebra ℚ K] {S : Type*} [Ring S] [Algebra K S]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}

/-- **The cocycle equation for the hexagon defect.** Let `t` be a family with the infinitesimal
braid relations on four strands, the moving strand being `3`. If the hexagon defect, at every
triple of elements whose sum is central for them, vanishes below degree `n` and is given by `G`
in degree `n`, then `G(x + y, z) + G(x, y) = G(x, y + z) + G(y, z)` at `x = t 0 3`, `y = t 1 3`,
`z = t 2 3`. -/
theorem coeff_hexagonSide_cocycle
    (hP : eval Φ (HorizontalAlgebra.chord K (0 : Fin 4) 1 (by decide))
        (HorizontalAlgebra.chord K (1 : Fin 4) 2 (by decide) +
          HorizontalAlgebra.chord K (1 : Fin 4) 3 (by decide)) *
      eval Φ (HorizontalAlgebra.chord K (0 : Fin 4) 2 (by decide) +
          HorizontalAlgebra.chord K (1 : Fin 4) 2 (by decide))
        (HorizontalAlgebra.chord K (2 : Fin 4) 3 (by decide)) =
    eval Φ (HorizontalAlgebra.chord K (1 : Fin 4) 2 (by decide))
        (HorizontalAlgebra.chord K (2 : Fin 4) 3 (by decide)) *
      eval Φ (HorizontalAlgebra.chord K (0 : Fin 4) 1 (by decide) +
          HorizontalAlgebra.chord K (0 : Fin 4) 2 (by decide))
        (HorizontalAlgebra.chord K (1 : Fin 4) 3 (by decide) +
          HorizontalAlgebra.chord K (2 : Fin 4) 3 (by decide)) *
      eval Φ (HorizontalAlgebra.chord K (0 : Fin 4) 1 (by decide))
        (HorizontalAlgebra.chord K (1 : Fin 4) 2 (by decide)))
    (hG : IsGroupLike Φ) (c : K) {n : ℕ} (G : FreeAlgebra K (Fin 2))
    (hD : ∀ P Q U : S, Commute (P + Q + U) P → Commute (P + Q + U) Q →
      VanishesBelow n (hexagonSide Φ c P Q U - expSeries c (P + Q)) ∧
      coeff n (hexagonSide Φ c P Q U - expSeries c (P + Q)) = FreeAlgebra.lift K ![P, Q] G)
    (t : Fin 4 → Fin 4 → S) (hsymm : ∀ i j, t i j = t j i)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → t i j * (t i l + t j l) = (t i l + t j l) * t i j)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      t i j * t l m = t l m * t i j) :
    FreeAlgebra.lift K ![t 0 3 + t 1 3, t 2 3] G + FreeAlgebra.lift K ![t 0 3, t 1 3] G =
      FreeAlgebra.lift K ![t 0 3, t 1 3 + t 2 3] G + FreeAlgebra.lift K ![t 1 3, t 2 3] G := by
  -- the strands: `a = 3` and `b, c, d = 0, 1, 2`
  set ab := t 0 3
  set ac := t 1 3
  set ad := t 2 3
  set bc := t 0 1
  set bd := t 0 2
  set cd := t 1 2
  have r : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → Commute (t i j) (t i l + t j l) := h4T
  have q : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      Commute (t i j) (t l m) := hcomm
  have q₁ : Commute ab cd := q 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have q₂ : Commute ac bd := q 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have q₃ : Commute ad bc := q 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have abc₁ : Commute ab (bc + ac) := by
    simpa [ab, bc, ac, hsymm 3 1] using r 0 3 1 (by decide) (by decide) (by decide)
  have abc₂ : Commute ac (ab + bc) := by
    simpa [ab, bc, ac, hsymm 3 0, hsymm 1 0, add_comm] using
      r 1 3 0 (by decide) (by decide) (by decide)
  have abc₃ : Commute bc (ab + ac) := r 0 1 3 (by decide) (by decide) (by decide)
  have abd₁ : Commute ab (bd + ad) := by
    simpa [ab, bd, ad, hsymm 3 2] using r 0 3 2 (by decide) (by decide) (by decide)
  have abd₂ : Commute ad (ab + bd) := by
    simpa [ab, bd, ad, hsymm 3 0, hsymm 2 0, add_comm] using
      r 2 3 0 (by decide) (by decide) (by decide)
  have abd₃ : Commute bd (ab + ad) := r 0 2 3 (by decide) (by decide) (by decide)
  have acd₁ : Commute ac (cd + ad) := by
    simpa [ac, cd, ad, hsymm 3 2] using r 1 3 2 (by decide) (by decide) (by decide)
  have acd₂ : Commute ad (ac + cd) := by
    simpa [ac, cd, ad, hsymm 3 1, hsymm 2 1, add_comm] using
      r 2 3 1 (by decide) (by decide) (by decide)
  have acd₃ : Commute cd (ac + ad) := r 1 2 3 (by decide) (by decide) (by decide)
  -- units: associators and exponentials
  let F (a b : S) : (PowerSeries S)ˣ :=
    ⟨eval Φ a b, eval Φ b a, eval_mul_eval_swap hP hG b a, eval_mul_eval_swap hP hG a b⟩
  let E (a : S) : (PowerSeries S)ˣ := ⟨expSeries c a, expSeries c (-a),
    by rw [← KV.expSeries_add_of_commute c (Commute.refl a).neg_right, add_neg_cancel,
      KV.expSeries_zero], KV.expSeries_neg_mul_expSeries c a⟩
  have pent := pentagon_of_perm hP t hsymm h4T hcomm
  have p1 := pent ![3, 0, 1, 2] (by decide)
  have p2 := pent ![0, 3, 1, 2] (by decide)
  have p3 := pent ![0, 1, 3, 2] (by decide)
  have p4 := pent ![0, 1, 2, 3] (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at p1 p2 p3 p4
  simp only [hsymm 3 0, hsymm 3 1, hsymm 3 2] at p1 p2 p3
  have comm_unit : ∀ a b z : S, Commute z a → Commute z b → Commute (F a b) (E z) :=
    fun a b z ha hb => Units.ext (KV.commute_expSeries_eval c ha hb Φ).eq.symm
  have key := two_paths_eq (G := (PowerSeries S)ˣ)
    (A₁ := F ab (bc + bd)) (A₃ := F (ac + bc) cd) (β := F bc cd) (A₂ := F (ab + ac) (bd + cd))
    (A₄ := F ab bc) (B₁ := F ab (ac + ad)) (B₂ := F ac cd) (B₄ := F (ab + bc) (ad + cd))
    (B₅ := F ab ac) (C₁ := F bc (ac + cd)) (C₃ := F (ab + ac) ad) (C₂ := F ac ad)
    (C₅ := F bc ac) (D₃ := F (bd + cd) ad) (D₂ := F cd ad) (D₄ := F (bc + bd) (ac + ad))
    (R₁ := E ab) (R₂ := E ac) (R₃ := E ad)
    (Units.ext (by simpa [F, ab, ac, ad, bc, bd, cd, add_comm] using p1))
    (Units.ext (by simpa [F, ab, ac, ad, bc, bd, cd, add_comm] using p2))
    (Units.ext (by simpa [F, ab, ac, ad, bc, bd, cd, hsymm 1 0, add_comm] using p3))
    (Units.ext (by simpa [F, ab, ac, ad, bc, bd, cd, add_comm] using p4))
    (comm_unit _ _ _ (by simpa [add_comm] using abc₁) q₁)
    (comm_unit _ _ _ abc₂ (by simpa [add_comm] using acd₁))
    (comm_unit _ _ _ q₃ acd₂)
  have key' := congrArg Units.val key
  -- the hexagons of the two paths
  have C0 : ∀ a b : S, coeff 0 (eval Φ a b) = 1 := fun a b => by
    rw [coeff_eval, hG.component_zero, map_one]
  have C0e : ∀ a : S, coeff 0 (expSeries c a) = 1 := fun a => by simp [KV.coeff_expSeries]
  have c₁ : Commute (ab + (ac + ad) + (bc + bd)) ab := by
    have h : Commute ab (ab + (bc + ac) + (bd + ad)) :=
      ((Commute.refl ab).add_right abc₁).add_right abd₁
    convert h.symm using 1; abel
  have c₁' : Commute (ab + (ac + ad) + (bc + bd)) (ac + ad) := by
    have h : Commute (ac + ad) (ab + (bc + bd)) := by
      refine Commute.add_left ?_ ?_
      · convert abc₂.add_right q₂ using 1; abel
      · convert abd₂.add_right q₃ using 1; abel
    convert (h.add_right (Commute.refl (ac + ad))).symm using 1; abel
  have c₂ : Commute (ab + ac + ad + (bd + cd)) (ab + ac) := by
    have h : Commute (ab + ac) (ad + (bd + cd)) := by
      refine Commute.add_left ?_ ?_
      · convert abd₁.add_right q₁ using 1; abel
      · convert acd₁.add_right q₂ using 1; abel
    convert (h.add_right (Commute.refl (ab + ac))).symm using 1; abel
  have c₂' : Commute (ab + ac + ad + (bd + cd)) ad := by
    have h : Commute ad (ad + (ab + bd) + (ac + cd)) :=
      ((Commute.refl ad).add_right abd₂).add_right acd₂
    convert h.symm using 1; abel
  have c₃ : Commute (ab + ac + bc) ab := by
    convert ((Commute.refl ab).add_right abc₁).symm using 1; abel
  have c₃' : Commute (ab + ac + bc) ac := by
    convert ((Commute.refl ac).add_right abc₂).symm using 1; abel
  have c₄ : Commute (ac + ad + cd) ac := by
    convert ((Commute.refl ac).add_right acd₁).symm using 1; abel
  have c₄' : Commute (ac + ad + cd) ad := by
    convert ((Commute.refl ad).add_right acd₂).symm using 1; abel
  obtain ⟨v₁, g₁⟩ := hD ab (ac + ad) (bc + bd) c₁ c₁'
  obtain ⟨v₂, g₂⟩ := hD (ab + ac) ad (bd + cd) c₂ c₂'
  obtain ⟨v₃, g₃⟩ := hD ab ac bc c₃ c₃'
  obtain ⟨v₄, g₄⟩ := hD ac ad cd c₄ c₄'
  set R := expSeries c (ab + ac + ad) with hR
  have hR' : expSeries c (ab + (ac + ad)) = R := by rw [hR, add_assoc]
  -- the path through `a | b, cd` and `a | c, d`, minus the braiding past all three strands
  have w₁ := v₄.sandwich (C0 (ac + ad) (bc + bd))
    (show coeff 0 (eval Φ ab (ac + ad) * expSeries c ab * eval Φ (bc + bd) ab) = 1 by
      simp only [coeff_zero_mul', C0, C0e, one_mul])
  set Δ₁ := eval Φ (ac + ad) (bc + bd) * (hexagonSide Φ c ac ad cd - expSeries c (ac + ad)) *
    (eval Φ ab (ac + ad) * expSeries c ab * eval Φ (bc + bd) ab) +
    (hexagonSide Φ c ab (ac + ad) (bc + bd) - R) with hΔ₁
  -- the path through `a | bc, d` and `a | b, c`
  have w₂ := v₃.sandwich
    (show coeff 0 (eval Φ ad (bd + cd) * expSeries c ad * eval Φ (ab + ac) ad) = 1 by
      simp only [coeff_zero_mul', C0, C0e, one_mul])
    (C0 (bd + cd) (ab + ac))
  set Δ₂ := eval Φ ad (bd + cd) * expSeries c ad * eval Φ (ab + ac) ad *
    (hexagonSide Φ c ab ac bc - expSeries c (ab + ac)) * eval Φ (bd + cd) (ab + ac) +
    (hexagonSide Φ c (ab + ac) ad (bd + cd) - R) with hΔ₂
  have hcommR : Commute R (eval Φ bc cd) :=
    KV.commute_expSeries_eval c (abc₃.add_right q₃.symm).symm
      (by
        have h : Commute cd (ab + (ac + ad)) := q₁.symm.add_right acd₃
        convert h.symm using 1; abel) Φ
  have hΔ : Δ₁ * eval Φ bc cd = eval Φ bc cd * Δ₂ := by
    simp only [F, E, Units.val_mul, Units.inv_mk] at key'
    rw [hΔ₁, hΔ₂]
    simp only [hexagonSide, mul_assoc, mul_sub, sub_mul, mul_add, add_mul] at key' ⊢
    rw [← key']
    linear_combination (norm := noncomm_ring) -hcommR.eq
  have hv₁ : VanishesBelow n Δ₁ ∧ coeff n Δ₁ = FreeAlgebra.lift K ![ac, ad] G +
      FreeAlgebra.lift K ![ab, ac + ad] G := by
    rw [hR'] at v₁ g₁
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hΔ₁, map_add, w₁.1 j hj, v₁ j hj, add_zero]
    · rw [hΔ₁, map_add, w₁.2, g₁, g₄]
  have hv₂ : VanishesBelow n Δ₂ ∧ coeff n Δ₂ = FreeAlgebra.lift K ![ab, ac] G +
      FreeAlgebra.lift K ![ab + ac, ad] G := by
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hΔ₂, map_add, w₂.1 j hj, v₂ j hj, add_zero]
    · rw [hΔ₂, map_add, w₂.2, g₂, g₃]
  have h := congrArg (coeff n) hΔ
  rw [(hv₁.1.mul_right _).2, (hv₂.1.mul_left _).2, C0, one_mul, mul_one, hv₁.2, hv₂.2] at h
  rw [add_comm, ← h, add_comm]

end Associator
