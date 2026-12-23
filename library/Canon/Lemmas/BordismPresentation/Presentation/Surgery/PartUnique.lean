/-
Uniqueness of the part of a bordism between two levels.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Part
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Bordism.Monoidal

/-!
# Uniqueness of parts

Two parts between the same levels are diffeomorphic over the bordism.  The diffeomorphism carries
ends to ends by orientation-preserving diffeomorphisms of the ends, so the classes of the two
parts agree up to the classes of these diffeomorphisms.

## Main results

* `Manifold.contMDiff_of_collar_eq`: smoothness of a map read in a collar.
* `BordismB.exists_endDiffeo`: a diffeomorphism which maps one end onto another restricts to an
  orientation-preserving diffeomorphism of the ends.
* `BordismPresentation.IsPart.exists_eq`: uniqueness of parts.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB

noncomputable section

namespace Manifold

/-- A map into the base of a collar is smooth when the collar carries it to a smooth map. -/
theorem contMDiff_of_collar_eq {m : ℕ} {A A' : Type*} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) A] [TopologicalSpace A']
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) A'] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] {c : EuclideanHalfSpace 1 × A' → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hinj : Injective c)
    {g : A → A'} {F : A → X} (hF : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ F)
    (hg : ∀ x, F x = c (halfLineMk 0, g x)) : ContMDiff (𝓡 m) (𝓡 m) ∞ g := by
  intro x
  have hl : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c (halfLineMk 0, g x) :=
    hc (halfLineMk 0, g x)
  have hsm : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (fun x' => (hl.localInverse (F x')).2) x := by
    refine (contMDiff_snd (I := 𝓡∂ 1) (J := 𝓡 m)).contMDiffAt.comp x (ContMDiffAt.comp x ?_ (hF x))
    rw [hg x]
    exact hl.localInverse_contMDiffAt
  refine hsm.congr_of_eventuallyEq ?_
  have hev := hl.localInverse_eventuallyEq_right
  rw [← hg x] at hev
  filter_upwards [(hF.continuous.continuousAt (x := x)).eventually hev] with x' hx'
  have h1 : c (hl.localInverse (F x')) = c (halfLineMk 0, g x') :=
    (show c (hl.localInverse (F x')) = F x' from hx').trans (hg x')
  exact (congrArg Prod.snd (hinj h1)).symm

end Manifold

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {A A' : ClosedOrientedManifold m}

/-- A diffeomorphism which maps the end of one collar onto the end of another restricts to a
diffeomorphism of the ends, and this preserves orientation when the diffeomorphism and the two
collars do. -/
theorem exists_endDiffeo {W : BordismB M N} {W' : BordismB M' N'}
    {c : EuclideanHalfSpace 1 × A.carrier → W.carrier}
    {c' : EuclideanHalfSpace 1 × A'.carrier → W'.carrier}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hinj : Injective c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c') (hinj' : Injective c')
    {oW : Manifold.Orientation (𝓡∂ (m + 1)) W.carrier}
    {oW' : Manifold.Orientation (𝓡∂ (m + 1)) W'.carrier}
    (hco : (halfLine.prod A.orientation).Preserves oW c)
    (hco' : (halfLine.prod A'.orientation).Preserves oW' c')
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier) (hψ : oW.Preserves oW' ψ)
    (hmap : ∀ x, ∃ x', ψ (c (Manifold.halfLineMk 0, x)) = c' (Manifold.halfLineMk 0, x'))
    (hmap' : ∀ x', ∃ x, ψ (c (Manifold.halfLineMk 0, x)) = c' (Manifold.halfLineMk 0, x')) :
    ∃ g : A.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ A'.carrier, A.orientation.Preserves A'.orientation g ∧
      ∀ x, ψ (c (Manifold.halfLineMk 0, x)) = c' (Manifold.halfLineMk 0, g x) := by
  choose g hg using hmap
  choose k hk using hmap'
  have hgk : ∀ x', g (k x') = x' := fun x' =>
    congrArg Prod.snd (hinj' ((hg (k x')).symm.trans (hk x')))
  have hkg : ∀ x, k (g x) = x := fun x =>
    congrArg Prod.snd (hinj (EquivLike.injective ψ ((hk (g x)).trans (hg x).symm)))
  let G : A.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ A'.carrier :=
    { toFun := g
      invFun := k
      left_inv := hkg
      right_inv := hgk
      contMDiff_toFun := Manifold.contMDiff_of_collar_eq hc' hinj'
        (F := fun x => ψ (c (Manifold.halfLineMk 0, x)))
        (ψ.contMDiff.comp (hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))) hg
      contMDiff_invFun := Manifold.contMDiff_of_collar_eq hc hinj
        (F := fun x' => ψ.symm (c' (Manifold.halfLineMk 0, x')))
        (ψ.symm.contMDiff.comp (hc'.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)))
        fun x' => by
          rw [← hk x', ψ.symm_apply_apply]
          rfl }
  refine ⟨G, fun x => ?_, hg⟩
  let C : EuclideanHalfSpace 1 × A'.carrier → W'.carrier := fun p => ψ (c (p.1, G.symm p.2))
  have hC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ C := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W'.carrier
      (isLocalDiffeomorph_comp_prodMap_id G.symm hc p) (ψ.isLocalDiffeomorph _)
  have hCinj : Injective C := (EquivLike.injective ψ).comp (injective_comp_prodMap_id G.symm hinj)
  obtain ⟨Φ, ε, hε, hΦ, -, hΦo⟩ := Manifold.exists_diffeomorph_comp_collar_eq hC hCinj hc' hinj'
    fun x' => hk x'
  have hΦ' : oW'.Preserves oW' Φ := hΦo _ _ hco'
  have hbij : Bijective (mfderiv (𝓡 m) (𝓡 m) G x) :=
    (G.mfderivToContinuousLinearEquiv (by simp) x).bijective
  rcases Manifold.Orientation.preservesAt_or_neg A.orientation A'.orientation hbij with h | h
  · exact h
  exfalso
  have hGd : MDifferentiableAt (𝓡 m) (𝓡 m) G x := G.mdifferentiable (by simp) x
  have h1 : (halfLine.prod A.orientation).PreservesAt oW' (Φ ∘ ψ ∘ c)
      (Manifold.halfLineMk 0, x) :=
    Manifold.Orientation.PreservesAt.comp (hΦ' _)
      (Manifold.Orientation.PreservesAt.comp (hψ _) (hco _) (ψ.mdifferentiable (by simp) _)
        ((hc _).mdifferentiableAt (by simp)))
      (Φ.mdifferentiable (by simp) _)
      ((ψ.mdifferentiable (by simp) _).comp _ ((hc _).mdifferentiableAt (by simp)))
  have h2 : (halfLine.prod A.orientation).PreservesAt (-(halfLine.prod A'.orientation))
      (Prod.map id G) (Manifold.halfLineMk 0, x) := by
    have h2' := Manifold.Orientation.PreservesAt.prodMap (p := (Manifold.halfLineMk 0, x))
      (halfLine.preservesAt_id _) h mdifferentiableAt_id hGd
    rwa [Manifold.Orientation.prod_neg] at h2'
  have h3 : (halfLine.prod A.orientation).PreservesAt (-oW') (c' ∘ Prod.map id G)
      (Manifold.halfLineMk 0, x) :=
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hco' _)) h2
      ((hc' _).mdifferentiableAt (by simp)) (mdifferentiableAt_id.prodMap' hGd)
  refine h1.not_neg (h3.congr_of_eventuallyEq ?_)
  filter_upwards [setOf_coord_lt_mem_nhds hε x] with p hp
  show c' (p.1, G p.2) = Φ (ψ (c p))
  have h4 := hΦ (p.1, G p.2) hp
  simp only [C, G.symm_apply_apply] at h4
  exact h4.symm

end BordismB

namespace BordismPresentation.IsPart

variable {m : ℕ} {M N A B A' B' : ClosedOrientedManifold m} {W : BordismB M N} {f : W.carrier → ℝ}
  {c d : ℝ} {V : BordismB A B} {j : V.carrier → W.carrier} {V' : BordismB A' B'}
  {j' : V'.carrier → W.carrier}

/-- Two parts between the same levels are diffeomorphic over the bordism. -/
theorem exists_diffeomorph (h : IsPart W f c d V j) (h' : IsPart W f c d V' j') :
    ∃ ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V'.carrier,
      V.orientation.Preserves V'.orientation ψ ∧ ∀ v, j' (ψ v) = j v := by
  have hr : range j = range j' := h.range_eq.trans h'.range_eq.symm
  have key : ∀ {A₁ B₁ A₂ B₂ : ClosedOrientedManifold m} {V₁ : BordismB A₁ B₁}
      {V₂ : BordismB A₂ B₂} {j₁ : V₁.carrier → W.carrier} {j₂ : V₂.carrier → W.carrier},
      IsPart W f c d V₁ j₁ → IsPart W f c d V₂ j₂ → ∀ e : V₁.carrier → V₂.carrier,
      (∀ v, j₂ (e v) = j₁ v) → ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ e := by
    intro A₁ B₁ A₂ B₂ V₁ V₂ j₁ j₂ h₁ h₂ e he v
    have : Nonempty V₂.carrier := ⟨e v⟩
    have heq : e = invFun j₂ ∘ j₁ := funext fun w => by
      rw [comp_apply, ← he w, leftInverse_invFun h₂.injective]
    rw [heq]
    exact (h₂.contMDiffOn_invFun.comp_contMDiff h₁.contMDiff fun w => ⟨e w, he w⟩) v
  let e : V.carrier ≃ V'.carrier := ((Equiv.ofInjective j h.injective).trans
    (Equiv.setCongr hr)).trans (Equiv.ofInjective j' h'.injective).symm
  have he : ∀ v, j' (e v) = j v := fun v =>
    Equiv.apply_ofInjective_symm h'.injective _
  have he' : ∀ v, j (e.symm v) = j' v := fun v => by rw [← he (e.symm v), e.apply_symm_apply]
  let ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V'.carrier :=
    { toEquiv := e
      contMDiff_toFun := key h h' e he
      contMDiff_invFun := key h' h e.symm he' }
  have hint : ∀ v, v ∉ (𝓡∂ (m + 1)).boundary V.carrier →
      V.orientation.PreservesAt V'.orientation ψ v := fun v hv => by
    have hv' : ψ v ∉ (𝓡∂ (m + 1)).boundary V'.carrier := fun hb => hv <| by
      rw [h.mem_boundary_iff, ← he v]
      exact (h'.mem_boundary_iff _).1 hb
    rcases Manifold.Orientation.preservesAt_or_neg V.orientation V'.orientation
      (ψ.mfderivToContinuousLinearEquiv (by simp) v).bijective with ho | ho
    · exact ho
    · exfalso
      have h1 : V.orientation.PreservesAt (-W.orientation) (j' ∘ ψ) v :=
        Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h'.preservesAt _ hv')) ho
          ((h'.contMDiff _).mdifferentiableAt (by simp)) (ψ.mdifferentiable (by simp) v)
      exact (h.preservesAt v hv).not_neg
        (h1.congr_of_eventuallyEq (Eventually.of_forall fun w => he w))
  refine ⟨ψ, fun v => ?_, he⟩
  by_cases hv : v ∈ (𝓡∂ (m + 1)).boundary V.carrier
  · have hU : IsPreconnected (univ : Set (EuclideanHalfSpace 1)) := by
      have h0 : {p : EuclideanHalfSpace 1 | (-1 : ℝ) < Manifold.halfLineCoord p} = univ :=
        eq_univ_of_forall fun p =>
          show (-1 : ℝ) < Manifold.halfLineCoord p by linarith [Manifold.halfLineCoord_nonneg p]
      exact h0 ▸ Manifold.isPreconnected_setOf_lt_halfLineCoord (-1)
    have hone : (Manifold.halfLineMk 1).1 0 = 1 :=
      Manifold.halfLineCoord_mk_of_nonneg zero_le_one
    have hpos : ∀ x, V.inCollar (Manifold.halfLineMk 1, x) ∉
        (𝓡∂ (m + 1)).boundary V.carrier := fun x hb => by
      rw [V.boundary_eq] at hb
      rcases hb with ⟨p, hp, he⟩ | ⟨p, -, he⟩
      · rw [V.injective_inCollar he] at hp
        exact one_ne_zero (hone.symm.trans hp)
      · exact V.disjoint_range.le_bot ⟨mem_range_self _, p, he⟩
    have hpos' : ∀ x, V.outCollar (Manifold.halfLineMk 1, x) ∉
        (𝓡∂ (m + 1)).boundary V.carrier := fun x hb => by
      rw [V.boundary_eq] at hb
      rcases hb with ⟨p, -, he⟩ | ⟨p, hp, he⟩
      · exact V.disjoint_range.le_bot ⟨⟨p, he⟩, mem_range_self _⟩
      · rw [V.injective_outCollar he] at hp
        exact one_ne_zero (hone.symm.trans hp)
    rw [V.boundary_eq] at hv
    rcases hv with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩
    · exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (n := ∞) (by simp)
        (hU.image (fun t => V.inCollar (t, p.2))
          (V.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
            (continuous_id.prodMk continuous_const)).continuousOn)
        (fun w _ => ψ.isLocalDiffeomorph w) ⟨_, mem_univ (Manifold.halfLineMk 1), rfl⟩
        (hint _ (hpos p.2)) ⟨p.1, mem_univ _, rfl⟩
    · exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (n := ∞) (by simp)
        (hU.image (fun t => V.outCollar (t, p.2))
          (V.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
            (continuous_id.prodMk continuous_const)).continuousOn)
        (fun w _ => ψ.isLocalDiffeomorph w) ⟨_, mem_univ (Manifold.halfLineMk 1), rfl⟩
        (hint _ (hpos' p.2)) ⟨p.1, mem_univ _, rfl⟩
  · exact hint v hv

/-- **Uniqueness of parts.**  Two parts between the same levels are diffeomorphic over the
bordism by a diffeomorphism which induces orientation-preserving diffeomorphisms of the ends, and
their classes agree up to the classes of these. -/
theorem exists_eq (h : IsPart W f c d V j) (h' : IsPart W f c d V' j') :
    ∃ (ψ : V.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V'.carrier)
      (gA : A.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ A'.carrier)
      (hA : A.orientation.Preserves A'.orientation gA)
      (gB : B.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ B'.carrier)
      (hB : B.orientation.Preserves B'.orientation gB),
      V.orientation.Preserves V'.orientation ψ ∧ (∀ v, j' (ψ v) = j v) ∧
      (∀ x, ψ (V.inEnd x) = V'.inEnd (gA x)) ∧ (∀ y, ψ (V.outEnd y) = V'.outEnd (gB y)) ∧
      (Hom.mk V).comp (Hom.ofDiffeo gB hB) = (Hom.ofDiffeo gA hA).comp (Hom.mk V') := by
  obtain ⟨ψ, hψ, hj⟩ := h.exists_diffeomorph h'
  have hsymm : ∀ v, j (ψ.symm v) = j' v := fun v => by
    rw [← hj (ψ.symm v), ψ.apply_symm_apply]
  obtain ⟨gA, hA, hgA⟩ := exists_endDiffeo V.isLocalDiffeomorph_inCollar V.injective_inCollar
    V'.isLocalDiffeomorph_inCollar V'.injective_inCollar V.preserves_inCollar
    V'.preserves_inCollar ψ hψ
    (fun x => (h'.exists_inEnd_eq ((congrArg f (hj _)).trans (h.apply_inEnd x))).imp
      fun _ e => e.symm)
    fun x' => by
      obtain ⟨x, hx⟩ := h.exists_inEnd_eq
        ((congrArg f (hsymm _)).trans (h'.apply_inEnd x'))
      exact ⟨x, (congrArg ψ hx).trans (ψ.apply_symm_apply _)⟩
  obtain ⟨gB, hB, hgB⟩ := exists_endDiffeo V.isLocalDiffeomorph_outCollar V.injective_outCollar
    V'.isLocalDiffeomorph_outCollar V'.injective_outCollar V.reverses_outCollar
    V'.reverses_outCollar ψ (fun v => Manifold.Orientation.preservesAt_neg_neg_iff.2 (hψ v))
    (fun y => (h'.exists_outEnd_eq ((congrArg f (hj _)).trans (h.apply_outEnd y))).imp
      fun _ e => e.symm)
    fun y' => by
      obtain ⟨y, hy⟩ := h.exists_outEnd_eq
        ((congrArg f (hsymm _)).trans (h'.apply_outEnd y'))
      exact ⟨y, (congrArg ψ hy).trans (ψ.apply_symm_apply _)⟩
  refine ⟨ψ, gA, hA, gB, hB, hψ, hj, hgA, hgB,
    Hom.mk_comp_ofDiffeo_eq (equiv_of_boundary ψ hψ hgA fun y => ?_)⟩
  show ψ (V.outCollar (Manifold.halfLineMk 0, gB.symm y)) =
    V'.outCollar (Manifold.halfLineMk 0, y)
  rw [hgB, gB.apply_symm_apply]

end BordismPresentation.IsPart
