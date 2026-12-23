/-
A spanning band with a returning chord is parallel into `P`.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSameEdge.Nesting

/-!
# The parallel region

If the chords of a spanning band return to their edges, the half discs thickened in the slabs and
the cubes beside the squares make a product of the annulus with an interval whose other sides are
in `P`.  An essential annulus thus has no returning chord.

## Main results

* `SkeinStructure.Guts.SpanningBand.chord_notMem_component`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.SpanningBand

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {c : C(Circle × I, X)} (K : SpanningBand D c)

/-- **No chord of an essential spanning band returns to its edge.** -/
theorem chord_notMem_component (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (hD : D.IsPrime) (hA : Manifold3.IsEssentialAnnulus P (range c)) (w₀ : K.times) :
    K.chord w₀ 1 ∉ connectedComponentIn (D.edges (K.disc w₀)) (K.chord w₀ 0) := by
  intro h₀
  have := hX.t2Space
  have := K.finite.to_subtype
  classical
  obtain ⟨H⟩ := K.exists_halves hD h₀
  obtain ⟨G, hGi, hGb, hG0, hG1, hGs, hGP, hGc, hGd⟩ := H.exists_disjoint_cubes hX hP hD hA
  obtain ⟨e, he, her, hends, -, hno⟩ := id hA
  let A := K.times × (I × (I × I))
  let πs : A → (Circle × I) × I := fun q =>
    (((q.1 : Circle) * Circle.exp (K.width * (2 * (q.2.1 : ℝ) - 1)), q.2.2.1), q.2.2.2)
  let πg : A → (Circle × I) × I := fun q =>
    (((q.1 : Circle) * Circle.exp (K.angle q.1 q.2.1), q.2.2.1), q.2.2.2)
  let Ψs : A → X := fun q =>
    D.slab (K.disc q.1) (H.half q.1 q.2.2, K.sign q.1 * (2 * (q.2.1 : ℝ) - 1))
  let Ψg : A → X := fun q => G q.1 q.2
  let π : A ⊕ A → (Circle × I) × I := Sum.elim πs πg
  let Ψ : A ⊕ A → X := Sum.elim Ψs Ψg
  have hπc : Continuous π := by
    refine continuous_sum_dom.2 ⟨continuous_prod_of_discrete_left.2 fun w => ?_,
      continuous_prod_of_discrete_left.2 fun w => ?_⟩
    · show Continuous fun q : I × (I × I) => (((w : Circle) *
        Circle.exp (K.width * (2 * (q.1 : ℝ) - 1)), q.2.1), q.2.2)
      fun_prop
    · show Continuous fun q : I × (I × I) => (((w : Circle) *
        Circle.exp (K.angle w q.1), q.2.1), q.2.2)
      unfold angle
      fun_prop
  have hΨc : Continuous Ψ := by
    refine continuous_sum_dom.2 ⟨continuous_prod_of_discrete_left.2 fun w => ?_,
      continuous_prod_of_discrete_left.2 fun w => (G w).continuous⟩
    exact (D.isOpenEmbedding_slab (K.disc w)).continuous.comp
      (((H.half w).continuous.comp continuous_snd).prodMk
        (by fun_prop : Continuous fun q : I × (I × I) => K.sign w * (2 * (q.1 : ℝ) - 1)))
  have hsurj : Function.Surjective π := by
    rintro ⟨⟨z, u⟩, s⟩
    by_cases h : ∃ (w : K.times) (t : ℝ), |t| < 1 ∧ z = w * Circle.exp (K.width * t)
    · obtain ⟨w, t, ht, rfl⟩ := h
      obtain ⟨h1, h2⟩ := abs_lt.1 ht
      refine ⟨Sum.inl (w, ⟨(t + 1) / 2, by linarith, by linarith⟩, u, s), ?_⟩
      simp only [π, πs, Sum.elim_inl]
      congr 5
      ring
    · push Not at h
      obtain ⟨w, v, hv, rfl⟩ := K.exists_between z fun w t ht => h w t ht
      have hd : 0 < K.gap w - 2 * K.width := sub_pos.2 (K.two_width_lt w)
      refine ⟨Sum.inr (w, ⟨(v - K.width) / (K.gap w - 2 * K.width),
        div_nonneg (by linarith [hv.1]) hd.le, (div_le_one hd).2 (by linarith [hv.2])⟩, u, s), ?_⟩
      simp only [π, πg, Sum.elim_inr, angle, div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  have habs : ∀ x : I, |2 * (x : ℝ) - 1| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
  have hhalf : ∀ {w v : K.times} {y y' : I × I}, K.disc w = K.disc v →
      H.half w y = H.half v y' → w = v ∧ y = y' := by
    intro w v y y' hd h
    obtain rfl : w = v := by
      by_contra hne
      exact disjoint_left.1 (H.disjoint_half hX hP hD hA hne hd)
        (mem_range_self y) (h ▸ mem_range_self y')
    exact ⟨rfl, H.injective_half w h⟩
  -- each chart is one-to-one in both ways
  have hss : ∀ q q', (πs q = πs q' ∨ Ψs q = Ψs q') → q = q' := by
    rintro ⟨w, x, y⟩ ⟨v, x', y'⟩ (h | h)
    · simp only [πs, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨rfl, e'⟩ := K.strip_unique (habs x) (habs x') h1
      rw [show x = x' from Subtype.ext (by linarith), Prod.ext h2 h3]
    · have hi : K.disc w = K.disc v := by
        by_contra hne
        exact disjoint_left.1 (D.disjoint_range hne) (mem_range_self _) ⟨_, h.symm⟩
      simp only [Ψs] at h
      rw [← hi] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj ((D.isOpenEmbedding_slab _).injective h)
      obtain ⟨rfl, rfl⟩ := hhalf hi h1
      have hs : K.sign w ≠ 0 := by rcases K.sign_eq w with e' | e' <;> simp [e']
      rw [show x = x' from Subtype.ext (by linarith [mul_left_cancel₀ hs h2])]
  have hgg : ∀ q q', (πg q = πg q' ∨ Ψg q = Ψg q') → q = q' := by
    rintro ⟨w, x, y⟩ ⟨v, x', y'⟩ (h | h)
    · simp only [πg, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨rfl, e'⟩ := K.gap_unique (K.angle_mem_Ioo w x) (K.angle_mem_Ioo v x') h1
      rw [K.angle_injective w e', Prod.ext h2 h3]
    · obtain rfl : w = v := by
        by_contra hne
        exact disjoint_left.1 (hGd hne) (mem_range_self (x, y)) ⟨_, h.symm⟩
      exact Prod.ext rfl (hGi w h)
  have hsg : ∀ q q', (πs q = πg q' ↔ Ψs q = Ψg q') := by
    rintro ⟨w, x, y⟩ ⟨v, x', y'⟩
    constructor
    · intro h
      simp only [πs, πg, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain rfl : y = y' := Prod.ext h2 h3
      rcases K.strip_gap (habs x) (K.angle_mem v x') h1 with ⟨rfl, e', e''⟩ | ⟨rfl, e', e''⟩
      · obtain rfl : x' = 0 := K.angle_injective w (e''.trans (by simp [angle]))
        show D.slab _ _ = G w (0, y)
        rw [hG0, e', mul_one, DiscSystem.side, height_post]
      · obtain rfl : x' = 1 := K.angle_injective v (e''.trans (by simp [angle]; ring))
        show D.slab _ _ = G v (1, y)
        rw [hG1, e', mul_neg_one, DiscSystem.side, height_pre]
    · intro h
      change D.slab (K.disc w) (H.half w y, K.sign w * (2 * (x : ℝ) - 1)) = G v (x', y') at h
      have hcut := hGc v (mem_range_self (x', y'))
      rw [← h, DiscSystem.slab_mem_cut_iff] at hcut
      have hside : ∃ b, K.sign w * (2 * (x : ℝ) - 1) = DiscSystem.height b := by
        have h1 : |K.sign w * (2 * (x : ℝ) - 1)| ≤ 1 := by
          rcases K.sign_eq w with e' | e' <;> rw [abs_mul, e'] <;> simpa using habs x
        obtain ⟨h2, h3⟩ := abs_le.1 h1
        rcases h3.eq_or_lt with e' | e'
        · exact ⟨true, e'⟩
        · exact ⟨false, le_antisymm (not_lt.1 fun e'' => hcut ⟨e'', e'⟩) h2⟩
      obtain ⟨b, hb⟩ := hside
      have hq := hGs v (x', y') (K.disc w) b (H.half w y) (by rw [← h, hb]; rfl)
      rw [hb] at h
      change D.side (K.disc w) b (H.half w y) = G v (x', y') at h
      rcases hq with hx | hx <;> dsimp only at hx <;> subst hx
      · rw [hG0] at h
        obtain ⟨h1, h2⟩ := DiscSystem.side_inj h
        obtain ⟨rfl, rfl⟩ := hhalf (congrArg Prod.fst h1) h2
        rw [show b = K.post w from congrArg Prod.snd h1, height_post] at hb
        have hs : K.sign w ≠ 0 := by rcases K.sign_eq w with e' | e' <;> simp [e']
        have ht : 2 * (x : ℝ) - 1 = 1 :=
          mul_left_cancel₀ hs (hb.trans (mul_one _).symm)
        simp [πs, πg, angle, ht]
      · rw [hG1] at h
        obtain ⟨h1, h2⟩ := DiscSystem.side_inj h
        obtain ⟨rfl, rfl⟩ := hhalf (congrArg Prod.fst h1) h2
        rw [show b = !K.post (K.next v) from congrArg Prod.snd h1, height_pre] at hb
        have hs : K.sign (K.next v) ≠ 0 := by
          rcases K.sign_eq (K.next v) with e' | e' <;> simp [e']
        have ht : 2 * (x : ℝ) - 1 = -1 :=
          mul_left_cancel₀ hs (hb.trans (mul_neg_one _).symm)
        simp only [πs, πg, angle, ht, K.coe_next, mul_assoc, ← Circle.exp_add, Icc.coe_one]
        congr 4
        ring
  have hker : ∀ q q', π q = π q' ↔ Ψ q = Ψ q' := by
    rintro (q | q) (q' | q') <;> simp only [π, Ψ, Sum.elim_inl, Sum.elim_inr]
    · exact ⟨fun h => by rw [hss q q' (Or.inl h)], fun h => by rw [hss q q' (Or.inr h)]⟩
    · exact hsg q q'
    · exact eq_comm.trans ((hsg q' q).trans eq_comm)
    · exact ⟨fun h => by rw [hgg q q' (Or.inl h)], fun h => by rw [hgg q q' (Or.inr h)]⟩
  choose sec hsec using hsurj
  let F : (Circle × I) × I → X := fun p => Ψ (sec p)
  have hFπ : ∀ q, F (π q) = Ψ q := fun q => (hker _ q).1 (hsec _)
  have hFc : Continuous F := by
    rw [(hπc.isClosedMap.isQuotientMap hπc fun p => ⟨_, hsec p⟩).continuous_iff,
      show F ∘ π = Ψ from funext hFπ]
    exact hΨc
  have hFi : Function.Injective F := fun p p' h => by
    rw [← hsec p, ← hsec p', (hker _ _).2 h]
  -- it starts on the annulus and has its other sides in `P`
  have hF0 : ∀ p, F (p, 0) = c p := fun p => by
    have hq := hsec (p, 0)
    show Ψ (sec (p, 0)) = c p
    generalize sec (p, 0) = q at hq ⊢
    obtain ⟨w, x, u, s⟩ | ⟨w, x, u, s⟩ := q <;>
      simp only [π, πs, πg, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hq <;>
      obtain ⟨rfl, rfl⟩ := hq <;> simp only [Ψ, Ψs, Ψg, Sum.elim_inl, Sum.elim_inr]
    · rw [H.half_bottom, K.eq_slab w _ ((habs x).trans one_le_two) u]
    · exact hGb w x u
  have hFP : ∀ p s, (p.2 = 0 ∨ p.2 = 1 ∨ s = 1) → F (p, s) ∈ P := fun p s hps => by
    have hq := hsec (p, s)
    show Ψ (sec (p, s)) ∈ P
    generalize sec (p, s) = q at hq ⊢
    obtain ⟨w, x, u, s'⟩ | ⟨w, x, u, s'⟩ := q <;>
      simp only [π, πs, πg, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at hq <;>
      obtain ⟨rfl, rfl⟩ := hq <;> simp only [Ψ, Ψs, Ψg, Sum.elim_inl, Sum.elim_inr]
    · exact (D.slab_mem_iff _ _).2 (H.half_mem_edges w (y := (u, s')) hps)
    · exact hGP w x (u, s') hps
  -- in the parameters of the product neighbourhood
  have hc0 : IsEmbedding fun p : Circle × I => e (p, 0) :=
    he.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let ψ : Circle × I ≃ₜ Circle × I := hc0.toHomeomorph.trans
    ((Homeomorph.setCongr her).trans K.isEmbedding.toHomeomorph.symm)
  have hψ : ∀ p, c (ψ p) = e (p, 0) := fun p => congrArg Subtype.val
    (K.isEmbedding.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr her) (hc0.toHomeomorph p)))
  have hψe : ∀ p, (p.2 = 0 ∨ p.2 = 1) → (ψ p).2 = 0 ∨ (ψ p).2 = 1 := by
    rintro ⟨z, s⟩ (h | h) <;> dsimp only at h <;> subst h <;>
      refine (K.mem_iff _).1 ?_ <;> rw [hψ]
    exacts [(hends z).1.1, (hends z).2.1]
  exact hno ⟨F ∘ Prod.map ψ id, (hFc.isClosedEmbedding hFi).isEmbedding.comp
    (ψ.isEmbedding.prodMap IsEmbedding.id), fun p => (hF0 _).trans (hψ p),
    fun p s hp => hFP _ _ ((hψe p hp).imp id Or.inl), fun p => hFP _ _ (Or.inr (Or.inr rfl))⟩

end SkeinStructure.Guts.SpanningBand

end
