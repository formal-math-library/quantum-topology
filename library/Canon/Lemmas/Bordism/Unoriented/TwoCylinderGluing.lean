/-
The cylinders over two bordisms glued along an end, inside the cylinder over their gluing.
-/
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Bordism.Unoriented.Gluing
import Canon.Lemmas.Bordism.CylinderStack
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.ProdHalfSpace

/-!
# Cylinders over a gluing of bordisms

Let the bordism `A` from `M` to `P`, with the maps `a₁ : S → A` and `a₂ : S' → A`, be a gluing
of the bordisms `S` from `M` to `N` and `S'` from `N` to `P` along `N`, in the sense of
`Unoriented.BordismB.IsGluing`.  The maps `(u, p) ↦ (u, a₁ p)` and `(u, p') ↦ (u, a₂ p')` then
present the cylinder `[0, 1] × A` as the union of the cylinders `[0, 1] × S` and `[0, 1] × S'`,
which meet along the side `[0, 1] × N`.  This file proves the properties of these two maps, one
at a time, in terms of the collars of the three cylinders
`Unoriented.BordismB.TwoBordism.cylinder`.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function Manifold _root_.BordismB

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P : ClosedManifold m} {S : BordismB M N} {S' : BordismB N P}
  {A : BordismB M P} {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier}

/-- The images of the cylinders over two bordisms cover the cylinder over their gluing. -/
theorem range_prodMap_union_of_isGluing (h : IsGluing S S' A a₁ a₂) :
    range (Prod.map id a₁ : (cylinder S).carrier → (cylinder A).carrier) ∪
      range (Prod.map id a₂ : (cylinder S').carrier → (cylinder A).carrier) = univ := by
  ext w
  simp only [mem_union, mem_univ, iff_true]
  have hw : w.2 ∈ range a₁ ∪ range a₂ := by rw [h.range_union]; exact mem_univ _
  rcases hw with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact Or.inl ⟨(w.1, p), Prod.ext rfl hp⟩
  · exact Or.inr ⟨(w.1, p), Prod.ext rfl hp⟩

/-- The cylinders over two bordisms meet, in the cylinder over their gluing, exactly along the
side `[0, 1] × N`. -/
theorem prodMap_eq_prodMap_iff_of_isGluing (h : IsGluing S S' A a₁ a₂)
    (w : (cylinder S).carrier) (w' : (cylinder S').carrier) :
    (Prod.map id a₁ w : (cylinder A).carrier) = Prod.map id a₂ w' ↔
      ∃ c : (BordismB.cylinder N).carrier, w = (cylinder S).outCollar (halfLineMk 0, c) ∧
        w' = (cylinder S').inCollar (halfLineMk 0, c) := by
  constructor
  · intro hw
    obtain ⟨h1, h2⟩ := Prod.mk.inj hw
    obtain ⟨y, hy, hy'⟩ := (h.eq_iff w.2 w'.2).1 h2
    refine ⟨(cylinderDiffeomorph N).symm (w.1, y), Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · show w.1 = (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (w.1, y))).1
      rw [(cylinderDiffeomorph N).apply_symm_apply]
    · show w.2 = S.outCollar (halfLineMk 0,
        (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (w.1, y))).2)
      rw [(cylinderDiffeomorph N).apply_symm_apply]
      exact hy
    · show w'.1 = (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (w.1, y))).1
      rw [(cylinderDiffeomorph N).apply_symm_apply]
      exact h1.symm
    · show w'.2 = S'.inCollar (halfLineMk 0,
        (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (w.1, y))).2)
      rw [(cylinderDiffeomorph N).apply_symm_apply]
      exact hy'
  · rintro ⟨c, rfl, rfl⟩
    exact Prod.ext rfl ((h.eq_iff _ _).2 ⟨(cylinderDiffeomorph N c).2, rfl, rfl⟩)

/-- Off the side over `N`, the map from the cylinder over the first bordism to the cylinder
over a gluing is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prodMap_left_of_isGluing (h : IsGluing S S' A a₁ a₂)
    (w : (cylinder S).carrier) (hw : w ∉ (cylinder S).outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (Prod.map id a₁ : (cylinder S).carrier → (cylinder A).carrier) w := by
  have hw2 : w.2 ∉ S.outCollar '' {p | p.1.1 0 = 0} := by
    rintro ⟨p, hp, hpw⟩
    exact hw ⟨(p.1, (cylinderDiffeomorph N).symm (w.1, p.2)), hp, Prod.ext
      (by show (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (w.1, p.2))).1 = w.1
          rw [(cylinderDiffeomorph N).apply_symm_apply])
      (by show S.outCollar (p.1,
            (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (w.1, p.2))).2) = w.2
          rw [(cylinderDiffeomorph N).apply_symm_apply]
          exact hpw)⟩
  exact IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph w.1)
    (h.isLocalDiffeomorphAt_left w.2 hw2)

/-- Off the side over `N`, the map from the cylinder over the second bordism to the cylinder
over a gluing is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prodMap_right_of_isGluing (h : IsGluing S S' A a₁ a₂)
    (w : (cylinder S').carrier) (hw : w ∉ (cylinder S').inCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (Prod.map id a₂ : (cylinder S').carrier → (cylinder A).carrier) w := by
  have hw2 : w.2 ∉ S'.inCollar '' {p | p.1.1 0 = 0} := by
    rintro ⟨p, hp, hpw⟩
    exact hw ⟨(p.1, (cylinderDiffeomorph N).symm (w.1, p.2)), hp, Prod.ext
      (by show (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (w.1, p.2))).1 = w.1
          rw [(cylinderDiffeomorph N).apply_symm_apply])
      (by show S'.inCollar (p.1,
            (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (w.1, p.2))).2) = w.2
          rw [(cylinderDiffeomorph N).apply_symm_apply]
          exact hpw)⟩
  exact IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph w.1)
    (h.isLocalDiffeomorphAt_right w.2 hw2)

/-- The bicollar of the side `[0, 1] × N` in the cylinder over a gluing, made of the collars of
that side in the cylinders over the two bordisms, is a local diffeomorphism at the points of the
side. -/
theorem isLocalDiffeomorphAt_bicollar_prodMap_of_isGluing (h : IsGluing S S' A a₁ a₂)
    (c : (BordismB.cylinder N).carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
      (fun p : ℝ × (BordismB.cylinder N).carrier =>
        if p.1 ≤ 0 then
          (Prod.map id a₁ ((cylinder S).outCollar (halfLineMk (-p.1), p.2)) :
            (cylinder A).carrier)
        else Prod.map id a₂ ((cylinder S').inCollar (halfLineMk p.1, p.2))) (0, c) := by
  let Ψ : (ℝ × (BordismB.cylinder N).carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡∂ (m + 1)),
      (𝓡∂ 1).prod (𝓘(ℝ, ℝ).prod (𝓡 m))⟯ (Icc (0 : ℝ) 1 × (ℝ × N.carrier)) :=
    (prodCongrDiffeomorph (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) (cylinderDiffeomorph N)).trans
      (prodLeftComm 𝓘(ℝ, ℝ) ℝ (𝓡∂ 1) (Icc (0 : ℝ) 1) (𝓡 m) N.carrier)
  have hΨ : (fun p : ℝ × (BordismB.cylinder N).carrier =>
      if p.1 ≤ 0 then
        (Prod.map id a₁ ((cylinder S).outCollar (halfLineMk (-p.1), p.2)) :
          (cylinder A).carrier)
      else Prod.map id a₂ ((cylinder S').inCollar (halfLineMk p.1, p.2))) =
      (Prod.map id (bicollar S S' a₁ a₂) : Icc (0 : ℝ) 1 × (ℝ × N.carrier) →
        (cylinder A).carrier) ∘ Ψ := by
    funext p
    by_cases hp : p.1 ≤ 0
    · rw [if_pos hp]
      refine Prod.ext rfl ?_
      show a₁ (S.outCollar (halfLineMk (-p.1), (cylinderDiffeomorph N p.2).2)) =
        bicollar S S' a₁ a₂ (p.1, (cylinderDiffeomorph N p.2).2)
      unfold bicollar
      rw [if_pos hp]
    · rw [if_neg hp]
      refine Prod.ext rfl ?_
      show a₂ (S'.inCollar (halfLineMk p.1, (cylinderDiffeomorph N p.2).2)) =
        bicollar S S' a₁ a₂ (p.1, (cylinderDiffeomorph N p.2).2)
      unfold bicollar
      rw [if_neg hp]
  rw [hΨ, Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff]
  exact IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph _)
    (h.isLocalDiffeomorphAt_bicollar _)

/-- Near the side over `M`, the collar of that side in the cylinder over a gluing is the collar
of that side in the cylinder over the first bordism, followed by the map of cylinders. -/
theorem exists_prodMap_inCollar_of_isGluing (h : IsGluing S S' A a₁ a₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier, p.1.1 0 < ε →
      (Prod.map id a₁ ((cylinder S).inCollar p) : (cylinder A).carrier) =
        (cylinder A).inCollar p := by
  obtain ⟨ε, hε, hin⟩ := h.exists_inCollar
  exact ⟨ε, hε, fun p hp => Prod.ext rfl (hin (p.1, (cylinderDiffeomorph M p.2).2) hp)⟩

/-- Near the side over `P`, the collar of that side in the cylinder over a gluing is the collar
of that side in the cylinder over the second bordism, followed by the map of cylinders. -/
theorem exists_prodMap_outCollar_of_isGluing (h : IsGluing S S' A a₁ a₂) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder P).carrier, p.1.1 0 < ε →
      (Prod.map id a₂ ((cylinder S').outCollar p) : (cylinder A).carrier) =
        (cylinder A).outCollar p := by
  obtain ⟨ε, hε, hout⟩ := h.exists_outCollar
  exact ⟨ε, hε, fun p hp => Prod.ext rfl (hout (p.1, (cylinderDiffeomorph P p.2).2) hp)⟩

/-- The map `(u, p) ↦ (k u, p)` of the cylinder over a bordism carries the collar of the side over
`M` at `(t, (u, x))` to the collar at `(t, (k u, x))`. -/
theorem prodMap_cylinder_inCollar (S : BordismB M N) (k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (p : EuclideanHalfSpace 1 × (BordismB.cylinder M).carrier) :
    (Prod.map k id ((cylinder S).inCollar p) : (cylinder S).carrier) =
      (cylinder S).inCollar (p.1, (cylinderDiffeomorph M).symm
        (k (cylinderDiffeomorph M p.2).1, (cylinderDiffeomorph M p.2).2)) := by
  show _ = sideCollar S.inCollar (p.1, cylinderDiffeomorph M ((cylinderDiffeomorph M).symm
    (k (cylinderDiffeomorph M p.2).1, (cylinderDiffeomorph M p.2).2)))
  rw [(cylinderDiffeomorph M).apply_symm_apply]
  rfl

/-- The map `(u, p) ↦ (k u, p)` of the cylinder over a bordism carries the collar of the side over
`N` at `(t, (u, y))` to the collar at `(t, (k u, y))`. -/
theorem prodMap_cylinder_outCollar (S : BordismB M N) (k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
    (p : EuclideanHalfSpace 1 × (BordismB.cylinder N).carrier) :
    (Prod.map k id ((cylinder S).outCollar p) : (cylinder S).carrier) =
      (cylinder S).outCollar (p.1, (cylinderDiffeomorph N).symm
        (k (cylinderDiffeomorph N p.2).1, (cylinderDiffeomorph N p.2).2)) := by
  show _ = sideCollar S.outCollar (p.1, cylinderDiffeomorph N ((cylinderDiffeomorph N).symm
    (k (cylinderDiffeomorph N p.2).1, (cylinderDiffeomorph N p.2).2)))
  rw [(cylinderDiffeomorph N).apply_symm_apply]
  rfl

end TwoBordism

section Stack

variable {m : ℕ} {σ β : ℝ → ℝ}

/-- The cylinder over a closed manifold `M` is a gluing of two copies of itself: the maps
`(u, x) ↦ (stackLower σ u, x)` and `(u, x) ↦ (stackUpper β u, x)`, for a collar shift `σ` and a
cylinder reparametrisation `β`, present it as the first copy followed by the second. -/
theorem isGluing_cylinder_stack (M : ClosedManifold m) (hσ : IsCollarShift σ)
    (hβ : IsCylinderReparam β) :
    IsGluing (cylinder M) (cylinder M) (cylinder M)
      (fun c => (cylinderDiffeomorph M).symm
        (stackLower σ (cylinderDiffeomorph M c).1, (cylinderDiffeomorph M c).2))
      (fun c => (cylinderDiffeomorph M).symm
        (stackUpper β (cylinderDiffeomorph M c).1, (cylinderDiffeomorph M c).2)) := by
  let e := cylinderDiffeomorph M
  have h₁ : (fun c : (cylinder M).carrier => e.symm (stackLower σ (e c).1, (e c).2)) =
      e.symm ∘ (Prod.map (stackLower σ) id : Icc (0 : ℝ) 1 × M.carrier →
        Icc (0 : ℝ) 1 × M.carrier) ∘ e := rfl
  have h₂ : (fun c : (cylinder M).carrier => e.symm (stackUpper β (e c).1, (e c).2)) =
      e.symm ∘ (Prod.map (stackUpper β) id : Icc (0 : ℝ) 1 × M.carrier →
        Icc (0 : ℝ) 1 × M.carrier) ∘ e := rfl
  show IsGluing (cylinder M) (cylinder M) (cylinder M)
    (fun c => e.symm (stackLower σ (e c).1, (e c).2))
    (fun c => e.symm (stackUpper β (e c).1, (e c).2))
  rw [h₁, h₂]
  refine IsGluing.mk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨1, one_pos, fun p _ => ?_⟩
    ⟨1 / 14, by norm_num, fun p hp => ?_⟩
  · exact e.symm.continuous.comp ((continuous_prodMap_stackLower (𝓡 m) hσ).comp e.continuous)
  · exact e.symm.continuous.comp ((continuous_prodMap_stackUpper hβ).comp e.continuous)
  · exact e.symm.injective.comp ((injective_prodMap_stackLower hσ).comp e.injective)
  · exact e.symm.injective.comp ((injective_prodMap_stackUpper hβ).comp e.injective)
  · ext w
    simp only [mem_union, mem_univ, iff_true]
    have hw : e w ∈ range (Prod.map (stackLower σ) id : Icc (0 : ℝ) 1 × M.carrier →
        Icc (0 : ℝ) 1 × M.carrier) ∪ range (Prod.map (stackUpper β) id :
        Icc (0 : ℝ) 1 × M.carrier → Icc (0 : ℝ) 1 × M.carrier) := by
      rw [range_prodMap_stackLower_union hσ hβ]
      exact mem_univ _
    rcases hw with ⟨v, hv⟩ | ⟨v, hv⟩
    · refine Or.inl ⟨e.symm v, ?_⟩
      show e.symm (Prod.map (stackLower σ) id (e (e.symm v))) = w
      rw [e.apply_symm_apply, hv, e.symm_apply_apply]
    · refine Or.inr ⟨e.symm v, ?_⟩
      show e.symm (Prod.map (stackUpper β) id (e (e.symm v))) = w
      rw [e.apply_symm_apply, hv, e.symm_apply_apply]
  · intro w₁ w₂
    show e.symm (Prod.map (stackLower σ) id (e w₁)) =
      e.symm (Prod.map (stackUpper β) id (e w₂)) ↔ _
    constructor
    · intro h
      obtain ⟨x, h1, h2⟩ :=
        (prodMap_stackLower_eq_prodMap_stackUpper_iff hσ hβ _ _).1 (e.symm.injective h)
      exact ⟨x, e.injective h1, e.injective h2⟩
    · rintro ⟨x, rfl, rfl⟩
      exact congrArg e.symm
        ((prodMap_stackLower_eq_prodMap_stackUpper_iff hσ hβ _ _).2 ⟨x, rfl, rfl⟩)
  · intro w hw
    rw [Diffeomorph.isLocalDiffeomorphAt_diffeomorph_comp_iff,
      Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff]
    refine isLocalDiffeomorphAt_prodMap_stackLower (𝓡 m) hσ ?_
    rintro ⟨p, hp, hpw⟩
    exact hw ⟨p, hp, e.injective hpw⟩
  · intro w hw
    rw [Diffeomorph.isLocalDiffeomorphAt_diffeomorph_comp_iff,
      Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff]
    refine isLocalDiffeomorphAt_prodMap_stackUpper (𝓡 m) hβ ?_
    rintro ⟨p, hp, hpw⟩
    exact hw ⟨p, hp, e.injective hpw⟩
  · intro y
    have hb : bicollar (cylinder M) (cylinder M)
        (e.symm ∘ (Prod.map (stackLower σ) id : Icc (0 : ℝ) 1 × M.carrier →
          Icc (0 : ℝ) 1 × M.carrier) ∘ e)
        (e.symm ∘ (Prod.map (stackUpper β) id : Icc (0 : ℝ) 1 × M.carrier →
          Icc (0 : ℝ) 1 × M.carrier) ∘ e) =
        e.symm ∘ fun p : ℝ × M.carrier => if p.1 ≤ 0 then
          (Prod.map (stackLower σ) id (cylinderOutCollar M.carrier (halfLineMk (-p.1), p.2)) :
            Icc (0 : ℝ) 1 × M.carrier)
        else Prod.map (stackUpper β) id (cylinderInCollar M.carrier (halfLineMk p.1, p.2)) := by
      funext p
      unfold bicollar
      by_cases hp : p.1 ≤ 0
      · simp only [comp_apply, if_pos hp]
        rfl
      · simp only [comp_apply, if_neg hp]
        rfl
    rw [hb, Diffeomorph.isLocalDiffeomorphAt_diffeomorph_comp_iff]
    exact isLocalDiffeomorphAt_stackBicollar (𝓡 m) hσ hβ y
  · show e.symm (Prod.map (stackLower σ) id (cylinderInCollar M.carrier p)) = _
    rw [prodMap_stackLower_cylinderInCollar]
    rfl
  · show e.symm (Prod.map (stackUpper β) id (cylinderOutCollar M.carrier p)) = _
    rw [prodMap_stackUpper_cylinderOutCollar hβ p (le_of_lt hp)]
    rfl

end Stack

end BordismB

end

end Unoriented
