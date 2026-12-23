/-
Uniqueness of vertical and horizontal gluings of bordisms between bordisms.
-/
import Canon.Bordism.Unoriented.TwoGluing
import Canon.Lemmas.Bordism.GluingOrientation
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Uniqueness of gluings of bordisms between bordisms

Two vertical gluings `X`, `Y` of equivalent pairs of bordisms between bordisms, for the same
identification of two stacked segments with one, are equivalent
(`Unoriented.BordismB.TwoBordism.IsVGluing.equiv_of_equiv`), and so are two horizontal gluings
of equivalent pairs, for the same presentations of the composite bordisms
(`Unoriented.BordismB.TwoBordism.IsHGluing.equiv_of_equiv`).  Hence the vertical and the
horizontal composition of classes are single valued
(`Unoriented.BordismB.TwoBordism.Class.IsVComp.unique`,
`Unoriented.BordismB.TwoBordism.Class.IsHComp.unique`).

The comparison map `ψ : X → Y` sends the image of a point `w` of a piece of `X` to the image, in
`Y`, of the point which corresponds to `w` under the equivalence of the pieces.  It is a
bijection.  Away from the seam it is a local diffeomorphism because the maps from the pieces
are; at the seam because it intertwines the two bicollars near the seam.  Finally it respects
the four collars of `X` and `Y`, which are those of the pieces.
-/

namespace Unoriented

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N P : ClosedManifold m}

/-- A map out of a set covered by two injective images is given by maps on the two pieces which
agree wherever the images meet. -/
theorem exists_comparison_of_range_union {A₁ A₂ X Y : Type*} {j₁ : A₁ → X} {j₂ : A₂ → X}
    {f₁ : A₁ → Y} {f₂ : A₂ → Y} (hcover : range j₁ ∪ range j₂ = univ) (h₁ : Injective j₁)
    (h₂ : Injective j₂) (h₁₂ : ∀ a b, j₁ a = j₂ b → f₁ a = f₂ b) :
    ∃ ψ : X → Y, (∀ a, ψ (j₁ a) = f₁ a) ∧ ∀ b, ψ (j₂ b) = f₂ b := by
  have hq : Surjective (Sum.elim j₁ j₂) := by
    intro x
    have hx : x ∈ range j₁ ∪ range j₂ := hcover ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨Sum.inl w, rfl⟩
    · exact ⟨Sum.inr w, rfl⟩
  have key : ∀ a b : A₁ ⊕ A₂, Sum.elim j₁ j₂ a = Sum.elim j₁ j₂ b →
      Sum.elim f₁ f₂ a = Sum.elim f₁ f₂ b := by
    rintro (a | a) (b | b) hab
    · simp only [Sum.elim_inl] at hab ⊢
      rw [h₁ hab]
    · simp only [Sum.elim_inl, Sum.elim_inr] at hab ⊢
      exact h₁₂ a b hab
    · simp only [Sum.elim_inl, Sum.elim_inr] at hab ⊢
      exact (h₁₂ b a hab.symm).symm
    · simp only [Sum.elim_inr] at hab ⊢
      rw [h₂ hab]
  refine ⟨fun x => Sum.elim f₁ f₂ (surjInv hq x), fun w => ?_, fun w => ?_⟩
  · exact key _ (Sum.inl w) (surjInv_eq hq (j₁ w))
  · exact key _ (Sum.inr w) (surjInv_eq hq (j₂ w))

/-- Two maps with the comparison property in both directions are inverse bijections. -/
theorem bijective_of_comparison {A₁ A₂ B₁ B₂ X Y : Type*} {j₁ : A₁ → X} {j₂ : A₂ → X}
    {i₁ : B₁ → Y} {i₂ : B₂ → Y} (e₁ : A₁ ≃ B₁) (e₂ : A₂ ≃ B₂)
    (hcover : range j₁ ∪ range j₂ = univ) (hcover' : range i₁ ∪ range i₂ = univ)
    {ψ : X → Y} {ψ' : Y → X} (hψ₁ : ∀ a, ψ (j₁ a) = i₁ (e₁ a)) (hψ₂ : ∀ a, ψ (j₂ a) = i₂ (e₂ a))
    (hψ'₁ : ∀ b, ψ' (i₁ b) = j₁ (e₁.symm b)) (hψ'₂ : ∀ b, ψ' (i₂ b) = j₂ (e₂.symm b)) :
    Bijective ψ := by
  have hl : LeftInverse ψ' ψ := by
    intro x
    have hx : x ∈ range j₁ ∪ range j₂ := hcover ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hψ₁, hψ'₁, e₁.symm_apply_apply]
    · rw [hψ₂, hψ'₂, e₂.symm_apply_apply]
  have hr : RightInverse ψ' ψ := by
    intro y
    have hy : y ∈ range i₁ ∪ range i₂ := hcover' ▸ mem_univ y
    rcases hy with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [hψ'₁, hψ₁, e₁.apply_symm_apply]
    · rw [hψ'₂, hψ₂, e₂.apply_symm_apply]
  exact ⟨hl.injective, hr.surjective⟩

/-- A point of a collar at half-line coordinate `0` has small half-line coordinate. -/
theorem halfLineMk_zero_lt {Z : Type*} {ε : ℝ} (hε : 0 < ε) (q : Z) :
    ((Manifold.halfLineMk 0, q) : EuclideanHalfSpace 1 × Z).1.1 0 < ε := by
  simpa [Manifold.halfLineMk] using hε

/-- The half-line coordinate of the point of the half line made from a real number `t`. -/
theorem halfLineMk_coord_eq (t : ℝ) : (Manifold.halfLineMk t).1 0 = max t 0 :=
  Manifold.halfLineCoord_mk t

section Vertical

variable {S T U : BordismB M N} {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1}
  {W₁ V₁ : TwoBordism S T} {W₂ V₂ : TwoBordism T U} {X Y : TwoBordism S U}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {i₁ : V₁.carrier → Y.carrier} {i₂ : V₂.carrier → Y.carrier}

/-- Vertical gluings of equivalent pairs of bordisms, for the same identification `k₁`, `k₂` of
two stacked segments with one, are equivalent. -/
theorem IsVGluing.equiv_of_equiv (h : IsVGluing k₁ k₂ W₁ W₂ X j₁ j₂)
    (h' : IsVGluing k₁ k₂ V₁ V₂ Y i₁ i₂) (e₁ : W₁.Equiv V₁) (e₂ : W₂.Equiv V₂) : X.Equiv Y := by
  obtain ⟨-, ⟨hj₁i, hj₂i⟩, ⟨hcov, hiff⟩, hloc₁, hloc₂, hbi, ⟨εs, hεs, hsrc⟩, ⟨εt, hεt, htgt⟩,
    hkM, hkN, εc, hεc, hin₁, hin₂, hout₁, hout₂⟩ := h
  obtain ⟨-, ⟨hi₁i, hi₂i⟩, ⟨hcov', hiff'⟩, hloc₁', hloc₂', hbi', ⟨εs', hεs', hsrc'⟩,
    ⟨εt', hεt', htgt'⟩, -, -, εc', hεc', hin₁', hin₂', hout₁', hout₂'⟩ := h'
  obtain ⟨φ₁, δ₁, hδ₁, hφ₁s, hφ₁t, hφ₁in, hφ₁out⟩ := e₁
  obtain ⟨φ₂, δ₂, hδ₂, hφ₂s, hφ₂t, hφ₂in, hφ₂out⟩ := e₂
  -- the comparison map and its inverse
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_comparison_of_range_union (f₁ := fun w => i₁ (φ₁ w))
    (f₂ := fun w => i₂ (φ₂ w)) hcov hj₁i hj₂i (by
      intro a b hab
      obtain ⟨q, rfl, rfl⟩ := (hiff a b).1 hab
      show i₁ (φ₁ _) = i₂ (φ₂ _)
      rw [hφ₁t _ (halfLineMk_zero_lt hδ₁ q), hφ₂s _ (halfLineMk_zero_lt hδ₂ q)]
      exact (hiff' _ _).2 ⟨q, rfl, rfl⟩)
  obtain ⟨ψ', hψ'₁, hψ'₂⟩ := exists_comparison_of_range_union (f₁ := fun v => j₁ (φ₁.symm v))
    (f₂ := fun v => j₂ (φ₂.symm v)) hcov' hi₁i hi₂i (by
      intro a b hab
      obtain ⟨q, rfl, rfl⟩ := (hiff' a b).1 hab
      show j₁ (φ₁.symm _) = j₂ (φ₂.symm _)
      rw [← hφ₁t _ (halfLineMk_zero_lt hδ₁ q), ← hφ₂s _ (halfLineMk_zero_lt hδ₂ q),
        φ₁.symm_apply_apply, φ₂.symm_apply_apply]
      exact (hiff _ _).2 ⟨q, rfl, rfl⟩)
  have hbij : Bijective ψ :=
    bijective_of_comparison φ₁.toEquiv φ₂.toEquiv hcov hcov' hψ₁ hψ₂ hψ'₁ hψ'₂
  -- the comparison map is a local diffeomorphism at the seam
  have hseam : ∀ q : T.carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ ψ
        (j₁ (W₁.targetCollar (Manifold.halfLineMk 0, q))) := by
    intro q
    have hb0 : verticalBicollar W₁ W₂ j₁ j₂ (0, q) =
        j₁ (W₁.targetCollar (Manifold.halfLineMk 0, q)) := by
      simp [verticalBicollar]
    rw [← hb0]
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hbi q) (hbi' q) ?_
    have hev : ∀ᶠ p : ℝ × T.carrier in 𝓝 ((0 : ℝ), q), p.1 ∈ Ioo (-δ₁) δ₂ :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simpa using hδ₁) hδ₂)
    filter_upwards [hev] with p hp
    simp only [verticalBicollar]
    split_ifs with hp0
    · rw [hψ₁, hφ₁t]
      show (Manifold.halfLineMk (-p.1)).1 0 < δ₁
      rw [halfLineMk_coord_eq, max_eq_left (by linarith)]
      linarith [hp.1]
    · rw [hψ₂, hφ₂s]
      show (Manifold.halfLineMk p.1).1 0 < δ₂
      rw [halfLineMk_coord_eq, max_eq_left (by linarith)]
      exact hp.2
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ ψ := by
    intro x
    have hx : x ∈ range j₁ ∪ range j₂ := hcov ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W₁.targetCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W₁.targetCollar w).1 hw
        exact hseam q
      · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hloc₁ w hw)
          (j' := fun w => i₁ (φ₁ w)) ?_ (Eventually.of_forall hψ₁)
        refine IsLocalDiffeomorphAt.comp _ _ (φ₁.isLocalDiffeomorph w) (hloc₁' (φ₁ w) ?_)
        rintro ⟨p, hp, hpw⟩
        exact hw ⟨p, hp, φ₁.injective
          ((hφ₁t p (by rw [show p.1.1 0 = 0 from hp]; exact hδ₁)).trans hpw)⟩
    · by_cases hw : w ∈ W₂.sourceCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨q, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W₂.sourceCollar w).1 hw
        rw [← (hiff _ _).2 ⟨q, rfl, rfl⟩]
        exact hseam q
      · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hloc₂ w hw)
          (j' := fun w => i₂ (φ₂ w)) ?_ (Eventually.of_forall hψ₂)
        refine IsLocalDiffeomorphAt.comp _ _ (φ₂.isLocalDiffeomorph w) (hloc₂' (φ₂ w) ?_)
        rintro ⟨p, hp, hpw⟩
        exact hw ⟨p, hp, φ₂.injective
          ((hφ₂s p (by rw [show p.1.1 0 = 0 from hp]; exact hδ₂)).trans hpw)⟩
  -- it respects the four collars
  refine ⟨hloc.diffeomorphOfBijective hbij,
    min (min (min εs εs') (min εt εt')) (min (min εc εc') (min δ₁ δ₂)),
    lt_min (lt_min (lt_min hεs hεs') (lt_min hεt hεt')) (lt_min (lt_min hεc hεc') (lt_min hδ₁ hδ₂)),
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hp1 : p.1.1 0 < εs := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εs' := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < δ₁ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    show ψ (X.sourceCollar p) = Y.sourceCollar p
    rw [← hsrc p hp1, hψ₁, hφ₁s p hp3, hsrc' p hp2]
  · have hp1 : p.1.1 0 < εt := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εt' := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < δ₂ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    show ψ (X.targetCollar p) = Y.targetCollar p
    rw [← htgt p hp1, hψ₂, hφ₂t p hp3, htgt' p hp2]
  · have hp1 : p.1.1 0 < εc := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εc' := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < δ₁ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp4 : p.1.1 0 < δ₂ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    show ψ (X.inCollar p) = Y.inCollar p
    have hc : p.2 ∈ range (cylinderMap M k₁) ∪ range (cylinderMap M k₂) :=
      hkM.range_union ▸ mem_univ p.2
    rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩
    · have e := hin₁ (p.1, c) hp1
      have e' := hin₁' (p.1, c) hp2
      simp only [hc] at e e'
      rw [← e, hψ₁, hφ₁in (p.1, c) hp3, e']
    · have e := hin₂ (p.1, c) hp1
      have e' := hin₂' (p.1, c) hp2
      simp only [hc] at e e'
      rw [← e, hψ₂, hφ₂in (p.1, c) hp4, e']
  · have hp1 : p.1.1 0 < εc := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εc' := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < δ₁ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp4 : p.1.1 0 < δ₂ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    show ψ (X.outCollar p) = Y.outCollar p
    have hc : p.2 ∈ range (cylinderMap N k₁) ∪ range (cylinderMap N k₂) :=
      hkN.range_union ▸ mem_univ p.2
    rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩
    · have e := hout₁ (p.1, c) hp1
      have e' := hout₁' (p.1, c) hp2
      simp only [hc] at e e'
      rw [← e, hψ₁, hφ₁out (p.1, c) hp3, e']
    · have e := hout₂ (p.1, c) hp1
      have e' := hout₂' (p.1, c) hp2
      simp only [hc] at e e'
      rw [← e, hψ₂, hφ₂out (p.1, c) hp4, e']

/-- Vertical composition of classes is single valued: for a given identification `k₁`, `k₂` of
two stacked segments with one, two vertical composites of the same classes are equal. -/
theorem Class.IsVComp.unique {f : Class S T} {g : Class T U} {h h' : Class S U}
    (H : Class.IsVComp k₁ k₂ f g h) (H' : Class.IsVComp k₁ k₂ f g h') : h = h' := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, hg⟩ := H
  obtain ⟨V₁, V₂, Y, i₁, i₂, hf, hg', rfl, hg''⟩ := H'
  exact Class.mk_eq_mk_iff.2 (hg.equiv_of_equiv hg'' (Class.mk_eq_mk_iff.1 hf.symm)
    (Class.mk_eq_mk_iff.1 hg'.symm))

end Vertical

section Horizontal

variable {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
  {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
  {b₂ : T'.carrier → B.carrier} {W V : TwoBordism S T} {W' V' : TwoBordism S' T'}
  {X Y : TwoBordism A B} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
  {i : V.carrier → Y.carrier} {i' : V'.carrier → Y.carrier}

/-- Horizontal gluings of equivalent pairs of bordisms, for the same presentations `a₁`, `a₂`
and `b₁`, `b₂` of the composite bordisms, are equivalent. -/
theorem IsHGluing.equiv_of_equiv (h : IsHGluing W W' X a₁ a₂ b₁ b₂ j j')
    (h' : IsHGluing V V' Y a₁ a₂ b₁ b₂ i i') (e : W.Equiv V) (e' : W'.Equiv V') :
    X.Equiv Y := by
  obtain ⟨⟨hA, hB⟩, -, ⟨hji, hj'i⟩, ⟨hcov, hiff⟩, hloc₁, hloc₂, hbi,
    ⟨εs, hεs, hsrc₁, hsrc₂, htgt₁, htgt₂⟩, ⟨εi, hεi, hin⟩, εo, hεo, hout⟩ := h
  obtain ⟨-, -, ⟨hii, hi'i⟩, ⟨hcov', hiff'⟩, hloc₁', hloc₂', hbi',
    ⟨εs', hεs', hsrc₁', hsrc₂', htgt₁', htgt₂'⟩, ⟨εi', hεi', hin'⟩, εo', hεo', hout'⟩ := h'
  obtain ⟨φ₁, δ₁, hδ₁, hφ₁s, hφ₁t, hφ₁in, hφ₁out⟩ := e
  obtain ⟨φ₂, δ₂, hδ₂, hφ₂s, hφ₂t, hφ₂in, hφ₂out⟩ := e'
  -- the comparison map and its inverse
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_comparison_of_range_union (f₁ := fun w => i (φ₁ w))
    (f₂ := fun w => i' (φ₂ w)) hcov hji hj'i (by
      intro a b hab
      obtain ⟨c, rfl, rfl⟩ := (hiff a b).1 hab
      show i (φ₁ _) = i' (φ₂ _)
      rw [hφ₁out _ (halfLineMk_zero_lt hδ₁ c), hφ₂in _ (halfLineMk_zero_lt hδ₂ c)]
      exact (hiff' _ _).2 ⟨c, rfl, rfl⟩)
  obtain ⟨ψ', hψ'₁, hψ'₂⟩ := exists_comparison_of_range_union (f₁ := fun v => j (φ₁.symm v))
    (f₂ := fun v => j' (φ₂.symm v)) hcov' hii hi'i (by
      intro a b hab
      obtain ⟨c, rfl, rfl⟩ := (hiff' a b).1 hab
      show j (φ₁.symm _) = j' (φ₂.symm _)
      rw [← hφ₁out _ (halfLineMk_zero_lt hδ₁ c), ← hφ₂in _ (halfLineMk_zero_lt hδ₂ c),
        φ₁.symm_apply_apply, φ₂.symm_apply_apply]
      exact (hiff _ _).2 ⟨c, rfl, rfl⟩)
  have hbij : Bijective ψ :=
    bijective_of_comparison φ₁.toEquiv φ₂.toEquiv hcov hcov' hψ₁ hψ₂ hψ'₁ hψ'₂
  -- the comparison map is a local diffeomorphism at the seam
  have hseam : ∀ c : (BordismB.cylinder N).carrier,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ ψ
        (j (W.outCollar (Manifold.halfLineMk 0, c))) := by
    intro c
    have hb0 : horizontalBicollar W W' j j' (0, c) =
        j (W.outCollar (Manifold.halfLineMk 0, c)) := by
      simp [horizontalBicollar]
    rw [← hb0]
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hbi c) (hbi' c) ?_
    have hev : ∀ᶠ p : ℝ × (BordismB.cylinder N).carrier in 𝓝 ((0 : ℝ), c),
        p.1 ∈ Ioo (-δ₁) δ₂ :=
      continuous_fst.continuousAt.eventually (Ioo_mem_nhds (by simpa using hδ₁) hδ₂)
    filter_upwards [hev] with p hp
    simp only [horizontalBicollar]
    split_ifs with hp0
    · rw [hψ₁, hφ₁out]
      show (Manifold.halfLineMk (-p.1)).1 0 < δ₁
      rw [halfLineMk_coord_eq, max_eq_left (by linarith)]
      linarith [hp.1]
    · rw [hψ₂, hφ₂in]
      show (Manifold.halfLineMk p.1).1 0 < δ₂
      rw [halfLineMk_coord_eq, max_eq_left (by linarith)]
      exact hp.2
  have hloc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ ψ := by
    intro x
    have hx : x ∈ range j ∪ range j' := hcov ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨c, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W.outCollar w).1 hw
        exact hseam c
      · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hloc₁ w hw)
          (j' := fun w => i (φ₁ w)) ?_ (Eventually.of_forall hψ₁)
        refine IsLocalDiffeomorphAt.comp _ _ (φ₁.isLocalDiffeomorph w) (hloc₁' (φ₁ w) ?_)
        rintro ⟨p, hp, hpw⟩
        exact hw ⟨p, hp, φ₁.injective
          ((hφ₁out p (by rw [show p.1.1 0 = 0 from hp]; exact hδ₁)).trans hpw)⟩
    · by_cases hw : w ∈ W'.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨c, rfl⟩ := (Manifold.mem_image_halfLine_zero_iff W'.inCollar w).1 hw
        rw [← (hiff _ _).2 ⟨c, rfl, rfl⟩]
        exact hseam c
      · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hloc₂ w hw)
          (j' := fun w => i' (φ₂ w)) ?_ (Eventually.of_forall hψ₂)
        refine IsLocalDiffeomorphAt.comp _ _ (φ₂.isLocalDiffeomorph w) (hloc₂' (φ₂ w) ?_)
        rintro ⟨p, hp, hpw⟩
        exact hw ⟨p, hp, φ₂.injective
          ((hφ₂in p (by rw [show p.1.1 0 = 0 from hp]; exact hδ₂)).trans hpw)⟩
  -- it respects the four collars
  refine ⟨hloc.diffeomorphOfBijective hbij,
    min (min (min εs εs') (min εi εi')) (min (min εo εo') (min δ₁ δ₂)),
    lt_min (lt_min (lt_min hεs hεs') (lt_min hεi hεi')) (lt_min (lt_min hεo hεo') (lt_min hδ₁ hδ₂)),
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hp1 : p.1.1 0 < εs := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εs' := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < δ₁ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp4 : p.1.1 0 < δ₂ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    show ψ (X.sourceCollar p) = Y.sourceCollar p
    have hc : p.2 ∈ range a₁ ∪ range a₂ := hA.range_union ▸ mem_univ p.2
    rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩
    · have e := hsrc₁ (p.1, c) hp1
      have e' := hsrc₁' (p.1, c) hp2
      simp only [hc] at e e'
      rw [← e, hψ₁, hφ₁s (p.1, c) hp3, e']
    · have e := hsrc₂ (p.1, c) hp1
      have e' := hsrc₂' (p.1, c) hp2
      simp only [hc] at e e'
      rw [← e, hψ₂, hφ₂s (p.1, c) hp4, e']
  · have hp1 : p.1.1 0 < εs := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εs' := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < δ₁ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp4 : p.1.1 0 < δ₂ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    show ψ (X.targetCollar p) = Y.targetCollar p
    have hc : p.2 ∈ range b₁ ∪ range b₂ := hB.range_union ▸ mem_univ p.2
    rcases hc with ⟨c, hc⟩ | ⟨c, hc⟩
    · have e := htgt₁ (p.1, c) hp1
      have e' := htgt₁' (p.1, c) hp2
      simp only [hc] at e e'
      rw [← e, hψ₁, hφ₁t (p.1, c) hp3, e']
    · have e := htgt₂ (p.1, c) hp1
      have e' := htgt₂' (p.1, c) hp2
      simp only [hc] at e e'
      rw [← e, hψ₂, hφ₂t (p.1, c) hp4, e']
  · have hp1 : p.1.1 0 < εi := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εi' := lt_of_lt_of_le hp
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < δ₁ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    show ψ (X.inCollar p) = Y.inCollar p
    rw [← hin p hp1, hψ₁, hφ₁in p hp3, hin' p hp2]
  · have hp1 : p.1.1 0 < εo := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hp2 : p.1.1 0 < εo' := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hp3 : p.1.1 0 < δ₂ := lt_of_lt_of_le hp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    show ψ (X.outCollar p) = Y.outCollar p
    rw [← hout p hp1, hψ₂, hφ₂out p hp3, hout' p hp2]

/-- Horizontal composition of classes is single valued: for given presentations of the composite
bordisms, two horizontal composites of the same classes are equal. -/
theorem Class.IsHComp.unique {f : Class S T} {g : Class S' T'} {h h' : Class A B}
    (H : Class.IsHComp a₁ a₂ b₁ b₂ f g h) (H' : Class.IsHComp a₁ a₂ b₁ b₂ f g h') : h = h' := by
  obtain ⟨W, W', X, j, j', rfl, rfl, rfl, hg⟩ := H
  obtain ⟨V, V', Y, i, i', hf, hg', rfl, hg''⟩ := H'
  exact Class.mk_eq_mk_iff.2 (hg.equiv_of_equiv hg'' (Class.mk_eq_mk_iff.1 hf.symm)
    (Class.mk_eq_mk_iff.1 hg'.symm))

end Horizontal

end TwoBordism

end BordismB

end

end Unoriented
