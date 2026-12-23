/-
The values of the two balls in standard values of the generators are balls.
-/
import Canon.BordismPresentation.Generators
import Canon.Lemmas.Bordism.GluingFields
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Zero
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherNotions.CirclePseudomonoid.Cells

/-!
# The folded products of the disc are balls

A product of a disc with a segment which folds, so that just the segments over the rim are
collapsed, is a closed ball.  So for standard values every representative of `ν` and of `ν†` is
a closed ball.

## Main results

* `BordismPresentation.GeneratorsWitnesses.eq_iff_of_isFoldMap`: the points which a fold of a
  surface without incoming end identifies.
* `BordismPresentation.GeneratorsWitnesses.homeomorph_ball_of_isStandard`: the two balls.
-/

open CategoryTheory Bicategory BordismB
open Set Metric

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace BordismPresentation.GeneratorsWitnesses

variable {X Y : ClosedOrientedManifold 1} {P : BordismB X Y} {Q : BordismB Y X}
  {R : Q.carrier → P.carrier} {Ω : Type} [TopologicalSpace Ω] {Ω₀ : Set Ω}
  {double : (glue P Q).carrier → Ω} {k : ℝ × P.carrier → Ω} [IsEmpty X.carrier]

/-- A fold of a surface without incoming end, onto a space in which the glued surface is embedded
outside the inside, identifies exactly the points of each segment over the outgoing end. -/
theorem eq_iff_of_isFoldMap (h : IsFoldMap P Q R Ω₀ double k) (hdb : ∀ z, double z ∉ Ω₀)
    (hinj : Function.Injective double) (hR : Function.Surjective R)
    (hin : ∀ y, R (Q.inCollar (0, y)) = P.outCollar (0, y)) {a b : ℝ × P.carrier}
    (ha : a.1 ∈ Icc (-1 : ℝ) 2) (hb : b.1 ∈ Icc (-1 : ℝ) 2) :
    k a = k b ↔ a = b ∨ a.2 = b.2 ∧ ∃ y, a.2 = P.outCollar (0, y) := by
  obtain ⟨-, hbij, hl, hr, hc⟩ := h
  have hg := isGluing_glue P Q
  have h0 : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = 0 :=
    fun t ht => Manifold.halfLine_ext ht
  have hz : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
    Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  have split : ∀ c : ℝ × P.carrier, c.1 ∈ Icc (-1 : ℝ) 2 →
      c ∈ Ioo (-1 : ℝ) 2 ×ˢ (𝓡∂ (1 + 1)).interior P.carrier ∨
        (∃ y, c.2 = P.outCollar (0, y) ∧
          k c = double (glueInl P Q (P.outCollar (0, y)))) ∨
        (c.1 = -1 ∧ k c = double (glueInl P Q c.2)) ∨
        ∃ q, c = (2, R q) ∧ k c = double (glueInr P Q q) := by
    rintro ⟨u, p⟩ hu
    by_cases hp : p ∈ (𝓡∂ (1 + 1)).interior P.carrier
    · rcases eq_or_ne u (-1) with rfl | h₁
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hl p⟩))
      rcases eq_or_ne u 2 with rfl | h₂
      · obtain ⟨q, rfl⟩ := hR p
        exact Or.inr (Or.inr (Or.inr ⟨q, rfl, hr q⟩))
      exact Or.inl ⟨⟨lt_of_le_of_ne hu.1 h₁.symm, lt_of_le_of_ne hu.2 h₂⟩, hp⟩
    · rw [← ModelWithCorners.compl_boundary, notMem_compl_iff, P.boundary_eq] at hp
      rcases hp with ⟨⟨t, x⟩, -, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩
      · exact isEmptyElim x
      obtain rfl := h0 t ht
      exact Or.inr (Or.inl ⟨y, rfl, hc u hu y⟩)
  have outside : ∀ c : ℝ × P.carrier,
      c ∈ Ioo (-1 : ℝ) 2 ×ˢ (𝓡∂ (1 + 1)).interior P.carrier →
      ∀ z, k c ≠ double z :=
    fun c hc' z e => hdb z (e ▸ hbij.mapsTo hc')
  have meet : ∀ p q, glueInl P Q p = glueInr P Q q →
      ∃ y, p = P.outCollar (0, y) ∧ R q = P.outCollar (0, y) := fun p q e => by
    obtain ⟨y, hp, hq⟩ := (hg.eq_iff p q).1 e
    rw [hz] at hp hq
    exact ⟨y, hp, hq ▸ hin y⟩
  constructor
  · intro e
    rcases split a ha with hA | ⟨y, hay, eA⟩ | ⟨ha₁, eA⟩ | ⟨q, rfl, eA⟩ <;>
      rcases split b hb with hB | ⟨y', hby, eB⟩ | ⟨hb₁, eB⟩ | ⟨q', rfl, eB⟩
    · exact Or.inl (hbij.injOn hA hB e)
    · exact absurd (e.trans eB) (outside a hA _)
    · exact absurd (e.trans eB) (outside a hA _)
    · exact absurd (e.trans eB) (outside a hA _)
    · exact absurd (e.symm.trans eA) (outside b hB _)
    · exact Or.inr ⟨hay.trans ((hg.injective_left (hinj (eA.symm.trans (e.trans eB)))).trans
        hby.symm), y, hay⟩
    · exact Or.inr ⟨hay.trans (hg.injective_left (hinj (eA.symm.trans (e.trans eB)))), y, hay⟩
    · obtain ⟨z, h₁, h₂⟩ := meet _ _ (hinj (eA.symm.trans (e.trans eB)))
      exact Or.inr ⟨(hay.trans h₁).trans h₂.symm, y, hay⟩
    · exact absurd (e.symm.trans eA) (outside b hB _)
    · have h₁ := hg.injective_left (hinj (eA.symm.trans (e.trans eB)))
      exact Or.inr ⟨h₁.trans hby.symm, y', h₁⟩
    · exact Or.inl (Prod.ext (ha₁.trans hb₁.symm)
        (hg.injective_left (hinj (eA.symm.trans (e.trans eB)))))
    · obtain ⟨z, h₁, h₂⟩ := meet _ _ (hinj (eA.symm.trans (e.trans eB)))
      exact Or.inr ⟨h₁.trans h₂.symm, z, h₁⟩
    · exact absurd (e.symm.trans eA) (outside b hB _)
    · obtain ⟨z, h₁, h₂⟩ := meet _ _ (hinj (eB.symm.trans (e.symm.trans eA)))
      exact Or.inr ⟨(h₂.trans h₁.symm).trans hby.symm, z, h₂⟩
    · obtain ⟨z, h₁, h₂⟩ := meet _ _ (hinj (eB.symm.trans (e.symm.trans eA)))
      exact Or.inr ⟨h₂.trans h₁.symm, z, h₂⟩
    · exact Or.inl (Prod.ext rfl
        (congrArg R (hg.injective_right (hinj (eA.symm.trans (e.trans eB))))))
  · rintro (rfl | ⟨hab, y, hay⟩)
    · rfl
    obtain ⟨u, p⟩ := a
    obtain ⟨v, q⟩ := b
    obtain rfl : p = q := hab
    obtain rfl : p = P.outCollar (0, y) := hay
    exact (hc u ha y).trans (hc v hb y).symm

/-- A fold of a disc, with the inside dense, is a closed ball. -/
theorem nonempty_homeomorph_ball_of_isFoldMap [T2Space Ω] (h : IsFoldMap P Q R Ω₀ double k)
    (hd : Dense Ω₀) (hdb : ∀ z, double z ∉ Ω₀) (hinj : Function.Injective double)
    (hR : Function.Surjective R) (hin : ∀ y, R (Q.inCollar (0, y)) = P.outCollar (0, y))
    (κ : P.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (hκ : ∀ p, ‖(κ p : ℂ)‖ = 1 ↔ ∃ y, p = P.outCollar (0, y)) :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ Ω) := by
  obtain ⟨Φ, hΦ, hΦf⟩ := Generation.exists_pinched_ball
  have : CompactSpace (I × closedBall (0 : ℂ) 1) :=
    have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1); inferInstance
  have hmem : ∀ u : I, (3 * (u : ℝ) - 1) ∈ Icc (-1 : ℝ) 2 := fun u =>
    ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  obtain ⟨hk, hbij, -⟩ := id h
  let g : I × closedBall (0 : ℂ) 1 → Ω := fun x => k (3 * (x.1 : ℝ) - 1, κ.symm x.2)
  have hg : Continuous g := hk.comp_continuous
    ((by fun_prop : Continuous fun x : I × closedBall (0 : ℂ) 1 => 3 * (x.1 : ℝ) - 1).prodMk
      (κ.symm.continuous.comp continuous_snd)) fun x => ⟨hmem _, trivial⟩
  have hfib : ∀ x x', Φ x = Φ x' ↔ g x = g x' := fun x x' => by
    rw [hΦf, eq_iff_of_isFoldMap h hdb hinj hR hin (hmem x.1) (hmem x'.1)]
    refine or_congr ⟨fun e => e ▸ rfl, fun e => ?_⟩ ?_
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      exact Prod.ext (Subtype.ext (by linarith)) (κ.symm.injective e₂)
    · refine and_congr κ.symm.injective.eq_iff.symm ?_
      rw [← hκ, κ.apply_symm_apply]
  obtain ⟨e, hei, -, her⟩ := Generation.exists_descend Φ.continuous hΦ hg hfib
  have hsurj : Function.Surjective e := by
    rw [← range_eq_univ, her]
    refine eq_univ_of_forall fun w => (isCompact_range hg).isClosed.closure_subset_iff.2 ?_ (hd w)
    rw [← hbij.image_eq]
    rintro _ ⟨⟨u, p⟩, ⟨hu, -⟩, rfl⟩
    refine ⟨(⟨(u + 1) / 3, by constructor <;> linarith [hu.1, hu.2]⟩, κ p), ?_⟩
    show k _ = k _
    rw [κ.symm_apply_apply]
    congr 1
    exact Prod.ext (by show 3 * ((u + 1) / 3) - 1 = u; ring) rfl
  exact ⟨(e.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hei, hsurj⟩))⟩

/-- Standard values give `ν` and `ν†` classes of which every representative is a closed ball. -/
theorem homeomorph_ball_of_isStandard {D : ModularObjectData (BordismBicat 1)}
    (h : IsStandard D) :
    (∀ W : TwoBordism (cylinder (ClosedOrientedManifold.empty 1)) (glue D.unit D.counit),
        TwoBordism.Class.mk W = D.nu →
        Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ W.carrier)) ∧
      ∀ W : TwoBordism (M := ClosedOrientedManifold.empty 1) (N := ClosedOrientedManifold.empty 1)
          (glue D.unit D.counit) (cylinder (ClosedOrientedManifold.empty 1)),
        TwoBordism.Class.mk W = D.nuDagger →
        Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ W.carrier) := by
  obtain ⟨hobj, ⟨P, h, -, -, hu, -⟩, -, hU⟩ := h
  obtain ⟨-, ι, κ, -, hκ, -⟩ := BordismBicat.isCirclePseudomonoid_iff_isCircleCells.1 h
  obtain ⟨-, -, V, κ₀, hV, hV', -⟩ := hκ
  obtain ⟨φ, hφ⟩ := Generation.exists_homeomorph_of_isStandardDisc hV
  obtain ⟨obj, mul, comul, unit, counit⟩ := D
  simp only at hobj hu
  subst hobj
  obtain rfl := eq_of_heq (hu.symm.trans hV')
  obtain ⟨R, ⟨-, ⟨r, hr, hin⟩, -⟩, hν, -, hν', -⟩ := hU
  have hz : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
    Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  rw [hz] at hφ
  have hi : ∀ y, R (counit.inCollar (0, y)) = unit.outCollar (0, y) := fun y => hin _ hr
  constructor
  · intro W hW
    obtain ⟨W', k, hW', hk, -⟩ := hν
    obtain ⟨e⟩ := nonempty_homeomorph_ball_of_isFoldMap (X := ClosedOrientedManifold.empty 1) hk
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).dense_interior (fun z hz' => by
        refine (ModelWithCorners.disjoint_interior_boundary.le_bot ⟨hz', ?_⟩).elim
        rw [W'.boundary_eq]
        exact Or.inl (Or.inr ⟨(0, z), rfl, rfl⟩))
      (fun z z' e => congrArg Prod.snd (W'.injective_targetCollar e)) R.surjective hi φ hφ
    obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 (hW'.trans hW.symm)
    exact ⟨e.trans ψ.toHomeomorph⟩
  · intro W hW
    obtain ⟨W', k, hW', hk, -⟩ := hν'
    obtain ⟨e⟩ := nonempty_homeomorph_ball_of_isFoldMap (X := ClosedOrientedManifold.empty 1) hk
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).dense_interior (fun z hz' => by
        refine (ModelWithCorners.disjoint_interior_boundary.le_bot ⟨hz', ?_⟩).elim
        rw [W'.boundary_eq]
        exact Or.inl (Or.inl ⟨(0, z), rfl, rfl⟩))
      (fun z z' e => congrArg Prod.snd (W'.injective_sourceCollar e)) R.surjective hi φ hφ
    obtain ⟨ψ, -⟩ := TwoBordism.Class.mk_eq_mk_iff.1 (hW'.trans hW.symm)
    exact ⟨e.trans ψ.toHomeomorph⟩

end BordismPresentation.GeneratorsWitnesses
