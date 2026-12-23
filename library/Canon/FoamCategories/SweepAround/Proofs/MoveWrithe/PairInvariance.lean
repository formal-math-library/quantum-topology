/-
The linking turn of two pieces of a moving link is kept.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.Alexander
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.PairTurn
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.SpaceDiff
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.Track

/-!
# The linking turn along a motion

Two moving paths in space that stay apart, and whose ends stay off the other path seen from above,
have one linking turn at the first and at the last time, also when the plane below is read through
two homeomorphisms that agree off a convex disc: after the motion the heights rest and the points
below follow the Alexander family from one reading to the other.  In particular two tracks of a
moving link have this property, however their pieces are parametrised.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.exists_linkTurn_eq_of_family`: two moving paths.
* `FloerLinks.OnePigment.MoveWrithe.exists_linkTurn_eq_of_tracks`: two tracks.

## Main definitions

* `FloerLinks.OnePigment.MoveWrithe.RunsTrack`: the paths that run through a track.
-/

noncomputable section

open Set Complex FoamCat
open scoped Manifold Real

namespace FloerLinks.OnePigment.MoveWrithe

/-- Space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Lifts pass to functions with the same values. -/
theorem IsLiftOn.congr {X : Type*} [TopologicalSpace X] {H H' : X → ℝ × ℂ} {V : X → ℂ × ℂ}
    {s : Set X} (h : IsLiftOn H V s) (he : EqOn H' H s) : IsLiftOn H' V s :=
  ⟨h.continuousOn.congr he, fun x hx => by rw [he hx]; exact h.ne_zero x hx, h.continuousOn_lift,
    fun x hx => by rw [he hx]; exact h.lift x hx⟩

/-- The linking turn depends on the values on the sides only. -/
theorem linkTurn_congr {H H' : ℝ × ℝ → ℝ × ℂ} {V : ℝ × ℝ → ℂ × ℂ} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (h : IsLiftOn H V (boxSides a b c d))
    (h0 : ∀ p ∈ boxSides a b c d, (H p).2 ≠ 0) (he : EqOn H' H (boxSides a b c d)) :
    linkTurn H' V a b c d = linkTurn H V a b c d := by
  simp only [linkTurn]
  rw [boxTurn_congr hab hcd (h.isUnitOn h0).1 fun p hp => congrArg Prod.snd (he hp)]

/-- **Two moving paths keep their linking turn.** -/
theorem exists_linkTurn_eq_of_family {T T' : ℝ → ℝ → E₃}
    (hT : ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hT' : ContinuousOn (fun p : ℝ × ℝ => T' p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, T t s ≠ T' t u)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ ({0, 1} : Set ℝ),
      planeProj (T t s) ≠ planeProj (T' t u) ∧ planeProj (T t u) ≠ planeProj (T' t s))
    {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) (hUc : IsCompact U) (hUi : (interior U).Nonempty)
    {A B : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hAB : EqOn A B (interior U)ᶜ) :
    ∃ V₀ V₁ : ℝ × ℝ → ℂ × ℂ,
      IsLiftOn (fun p => spaceDiff A.symm (T 0 p.1) (T' 0 p.2)) V₀ (Icc 0 1 ×ˢ Icc 0 1) ∧
      IsLiftOn (fun p => spaceDiff B.symm (T 1 p.1) (T' 1 p.2)) V₁ (Icc 0 1 ×ˢ Icc 0 1) ∧
      linkTurn (fun p => spaceDiff A.symm (T 0 p.1) (T' 0 p.2)) V₀ 0 1 0 1 =
        linkTurn (fun p => spaceDiff B.symm (T 1 p.1) (T' 1 p.2)) V₁ 0 1 0 1 := by
  obtain ⟨G, hG, hG0, hG1, hGinj, -⟩ := exists_alexanderFamily hU hUc hUi (A.trans B.symm)
    fun x hx => by rw [Homeomorph.trans_apply, hAB hx, Homeomorph.symm_apply_apply]
  -- the heights rest and the points below follow the family in the second unit of time
  set k : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x => G (max (t - 1) 0) (A.symm x)
  have hk : ∀ t ≤ 2, Function.Injective (k t) := fun t ht =>
    (hGinj _ (max_le (by linarith) zero_le_one)).comp A.symm.injective
  set H : ℝ × ℝ × ℝ → ℝ × ℂ := fun q =>
    spaceDiff (k q.1) (T (min q.1 1) q.2.1) (T' (min q.1 1) q.2.2)
  set S : Set (ℝ × ℝ × ℝ) := Icc 0 2 ×ˢ Icc 0 1 ×ˢ Icc 0 1
  have hclamp : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → min t 1 ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨le_min ht.1 zero_le_one, min_le_right _ _⟩
  have hH : ContinuousOn H S := by
    have hmin : ContinuousOn (fun q : ℝ × ℝ × ℝ => min q.1 1) S := by fun_prop
    have h₁ : ContinuousOn (fun q : ℝ × ℝ × ℝ => T (min q.1 1) q.2.1) S :=
      hT.comp (hmin.prodMk (by fun_prop)) fun q hq => ⟨hclamp hq.1, hq.2.1⟩
    have h₂ : ContinuousOn (fun q : ℝ × ℝ × ℝ => T' (min q.1 1) q.2.2) S :=
      hT'.comp (hmin.prodMk (by fun_prop)) fun q hq => ⟨hclamp hq.1, hq.2.2⟩
    have hp : Continuous planeProj := by unfold planeProj; fun_prop
    have hz : Continuous fun x : E₃ => x 2 := by fun_prop
    have hread : ∀ {F : ℝ × ℝ × ℝ → E₃}, ContinuousOn F S →
        ContinuousOn (fun q => k q.1 (planeProj (F q))) S := fun hF =>
      hG.comp_continuousOn ((by fun_prop : ContinuousOn (fun q : ℝ × ℝ × ℝ => max (q.1 - 1) 0) S)
        |>.prodMk (A.symm.continuous.comp_continuousOn (hp.comp_continuousOn hF)))
    exact ((hz.comp_continuousOn h₁).sub (hz.comp_continuousOn h₂)).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn ((hread h₁).sub (hread h₂)))
  have hH0 : ∀ q ∈ S, H q ≠ 0 := fun q hq =>
    spaceDiff_ne_zero (hk _ hq.1.2) (hne _ (hclamp hq.1) _ hq.2.1 _ hq.2.2)
  obtain ⟨V, hV, hlift⟩ := exists_poleLift (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    ((convex_Icc 0 2).prod ((convex_Icc 0 1).prod (convex_Icc 0 1))) hH hH0
  have hall : IsLiftOn H V S := ⟨hH, hH0, hV, hlift⟩
  have hbox := boxSides_subset (zero_le_one' ℝ) (zero_le_one' ℝ)
  have h0 : ∀ q ∈ Icc (0 : ℝ) 2 ×ˢ boxSides 0 1 0 1, (H q).2 ≠ 0 := by
    rintro ⟨t, s, u⟩ ⟨ht, hsu⟩
    rw [ne_eq, spaceDiff_snd_eq_zero_iff (hk t ht.2)]
    rcases hsu with ((⟨hs, rfl⟩ | ⟨rfl, hu⟩) | ⟨hs, rfl⟩) | ⟨rfl, hu⟩
    · exact (hside _ (hclamp ht) _ hs 0 (Or.inl rfl)).1
    · exact (hside _ (hclamp ht) _ hu 1 (Or.inr rfl)).2
    · exact (hside _ (hclamp ht) _ hs 1 (Or.inr rfl)).1
    · exact (hside _ (hclamp ht) _ hu 0 (Or.inl rfl)).2
  have e0 : (fun p : ℝ × ℝ => spaceDiff A.symm (T 0 p.1) (T' 0 p.2)) = fun p => H (0, p) :=
    funext fun p => by
      have : k 0 = A.symm := funext fun x => hG0 _ (by norm_num) _
      simp only [H, this, min_eq_left (zero_le_one' ℝ)]
  have e1 : (fun p : ℝ × ℝ => spaceDiff B.symm (T 1 p.1) (T' 1 p.2)) = fun p => H (2, p) :=
    funext fun p => by
      have : k 2 = B.symm := funext fun x => by
        have h : max ((2 : ℝ) - 1) 0 = 1 := by norm_num
        show G (max (2 - 1) 0) (A.symm x) = B.symm x
        rw [h, hG1, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
      simp only [H, this, min_eq_right (one_le_two (α := ℝ))]
  have hcut : ∀ t ∈ Icc (0 : ℝ) 2,
      IsLiftOn (fun p => H (t, p)) (fun p => V (t, p)) (Icc 0 1 ×ˢ Icc 0 1) := fun t ht =>
    hall.comp (by fun_prop) fun p hp => ⟨ht, hp⟩
  rw [e0, e1]
  exact ⟨_, _, hcut 0 (left_mem_Icc.2 zero_le_two), hcut 2 (right_mem_Icc.2 zero_le_two),
    linkTurn_eq_of_homotopy zero_le_two zero_le_one zero_le_one
      (hall.mono (prod_mono le_rfl hbox)) h0⟩

variable {n : ℕ} {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {i j : Fin n} {α β α' β' : ℝ → ℝ} {P Q P' Q' : EuclideanSpace ℝ (Fin 3)}

/-- The path runs through the track at the time `t`. -/
def RunsTrack (Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (α β : ℝ → ℝ) (t : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, trackPoint Φ i α β t (φ s) = c s

/-- **Two tracks keep their linking turn.**  The ends are seen from above only at their own
points, and each track is off the ends of the other. -/
theorem exists_linkTurn_eq_of_tracks (hΦ : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2)
    (hi : IsTrack Φ i α β P Q) (hj : IsTrack Φ j α' β' P' Q')
    (hover : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (Φ t).carrier, ∀ R,
      R = P ∨ R = Q ∨ R = P' ∨ R = Q' → planeProj x = planeProj R → x = R)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1,
      trackPoint Φ j α' β' 0 s ≠ P ∧ trackPoint Φ j α' β' 0 s ≠ Q)
    (hoff' : ∀ s ∈ Icc (0 : ℝ) 1,
      trackPoint Φ i α β 0 s ≠ P' ∧ trackPoint Φ i α β 0 s ≠ Q')
    {c c' d d' : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : RunsTrack Φ i α β 0 c)
    (hc' : RunsTrack Φ j α' β' 0 c') (hd : RunsTrack Φ i α β 1 d)
    (hd' : RunsTrack Φ j α' β' 1 d') {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) (hUc : IsCompact U)
    (hUi : (interior U).Nonempty) {A B : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hAB : EqOn A B (interior U)ᶜ) :
    ∃ V₀ V₁ : ℝ × ℝ → ℂ × ℂ,
      IsLiftOn (fun p => spaceDiff A.symm (c p.1) (c' p.2)) V₀ (Icc 0 1 ×ˢ Icc 0 1) ∧
      IsLiftOn (fun p => spaceDiff B.symm (d p.1) (d' p.2)) V₁ (Icc 0 1 ×ˢ Icc 0 1) ∧
      linkTurn (fun p => spaceDiff A.symm (c p.1) (c' p.2)) V₀ 0 1 0 1 =
        linkTurn (fun p => spaceDiff B.symm (d p.1) (d' p.2)) V₁ 0 1 0 1 := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      trackPoint Φ i α β t s ≠ trackPoint Φ j α' β' t u := fun t ht s hs u hu =>
    hi.apply_ne hj hoff hoff' ht hs hu
  have hmem : ∀ (l : Fin n) (γ δ : ℝ → ℝ) (t r : ℝ), trackPoint Φ l γ δ t r ∈ (Φ t).carrier :=
    fun l γ δ t r => mem_iUnion.2 ⟨_, _, rfl⟩
  have hside : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ ({0, 1} : Set ℝ),
      planeProj (trackPoint Φ i α β t s) ≠ planeProj (trackPoint Φ j α' β' t u) ∧
        planeProj (trackPoint Φ i α β t u) ≠ planeProj (trackPoint Φ j α' β' t s) := by
    intro t ht s hs u hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := by rcases hu with rfl | rfl <;> simp
    refine ⟨fun e => hne t ht s hs u hu' (hover t ht _ (hmem ..) _ ?_ e),
      fun e => hne t ht u hu' s hs (hover t ht _ (hmem ..) _ ?_ e.symm).symm⟩
    · rcases hu with rfl | rfl
      exacts [Or.inr (Or.inr (Or.inl (hj.apply_zero ht))),
        Or.inr (Or.inr (Or.inr (hj.apply_one ht)))]
    · rcases hu with rfl | rfl
      exacts [Or.inl (hi.apply_zero ht), Or.inr (Or.inl (hi.apply_one ht))]
  obtain ⟨V₀, V₁, h₀, h₁, he⟩ := exists_linkTurn_eq_of_family
    (T := trackPoint Φ i α β) (T' := trackPoint Φ j α' β')
    ((hi.continuousOn hΦ).mono (prod_mono le_rfl (subset_univ _)))
    ((hj.continuousOn hΦ).mono (prod_mono le_rfl (subset_univ _))) hne hside hU hUc hUi hAB
  have hbox := boxSides_subset (zero_le_one' ℝ) (zero_le_one' ℝ)
  -- a change of parameters
  have key : ∀ (K : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (t : ℝ) (e e' : ℝ → E₃) (V : ℝ × ℝ → ℂ × ℂ),
      t ∈ Icc (0 : ℝ) 1 → RunsTrack Φ i α β t e → RunsTrack Φ j α' β' t e' →
      IsLiftOn (fun p => spaceDiff K.symm (trackPoint Φ i α β t p.1)
          (trackPoint Φ j α' β' t p.2)) V (Icc 0 1 ×ˢ Icc 0 1) →
      ∃ W, IsLiftOn (fun p => spaceDiff K.symm (e p.1) (e' p.2)) W (Icc 0 1 ×ˢ Icc 0 1) ∧
        linkTurn (fun p => spaceDiff K.symm (e p.1) (e' p.2)) W 0 1 0 1 =
          linkTurn (fun p => spaceDiff K.symm (trackPoint Φ i α β t p.1)
            (trackPoint Φ j α' β' t p.2)) V 0 1 0 1 := by
    rintro K t e e' V ht ⟨φ, hφ, hφm, hφ0, hφ1, hφe⟩ ⟨ψ, hψ, hψm, hψ0, hψ1, hψe⟩ hV
    have hf : ContinuousOn (fun p : ℝ × ℝ => (φ p.1, ψ p.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
      (hφ.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hψ.comp continuousOn_snd fun p hp => hp.2)
    have hm : MapsTo (fun p : ℝ × ℝ => (φ p.1, ψ p.2)) (Icc 0 1 ×ˢ Icc 0 1)
        (Icc 0 1 ×ˢ Icc 0 1) := fun p hp => ⟨hφm hp.1, hψm hp.2⟩
    have heq : EqOn (fun p : ℝ × ℝ => spaceDiff K.symm (e p.1) (e' p.2))
        (fun p => spaceDiff K.symm (trackPoint Φ i α β t (φ p.1))
          (trackPoint Φ j α' β' t (ψ p.2))) (Icc 0 1 ×ˢ Icc 0 1) := fun p hp => by
      simp only [hφe _ hp.1, hψe _ hp.2]
    have h0 : ∀ p ∈ boxSides (0 : ℝ) 1 0 1,
        (spaceDiff K.symm (trackPoint Φ i α β t p.1) (trackPoint Φ j α' β' t p.2)).2 ≠ 0 := by
      rintro ⟨s, u⟩ hsu
      rw [ne_eq, spaceDiff_snd_eq_zero_iff K.symm.injective]
      rcases hsu with ((⟨hs, rfl⟩ | ⟨rfl, hu⟩) | ⟨hs, rfl⟩) | ⟨rfl, hu⟩
      exacts [(hside t ht _ hs 0 (Or.inl rfl)).1, (hside t ht _ hu 1 (Or.inr rfl)).2,
        (hside t ht _ hs 1 (Or.inr rfl)).1, (hside t ht _ hu 0 (Or.inl rfl)).2]
    have hW := hV.comp hf hm
    refine ⟨_, hW.congr heq, ?_⟩
    have hsides : MapsTo (fun p : ℝ × ℝ => (φ p.1, ψ p.2)) (boxSides 0 1 0 1)
        (boxSides 0 1 0 1) := by
      rintro ⟨s, u⟩ (((⟨hs, rfl⟩ | ⟨rfl, hu⟩) | ⟨hs, rfl⟩) | ⟨rfl, hu⟩)
      exacts [.inl (.inl (.inl ⟨hφm hs, hψ0⟩)), .inl (.inl (.inr ⟨hφ1, hψm hu⟩)),
        .inl (.inr ⟨hφm hs, hψ1⟩), .inr ⟨hφ0, hψm hu⟩]
    rw [linkTurn_congr zero_le_one zero_le_one (hW.mono hbox) (fun p hp => h0 _ (hsides hp))
      (heq.mono hbox)]
    exact linkTurn_comp
      (H := fun p => spaceDiff K.symm (trackPoint Φ i α β t p.1) (trackPoint Φ j α' β' t p.2))
      zero_le_one zero_le_one zero_le_one zero_le_one (hV.mono hbox) h0
      hφ hφm hφ0 hφ1 hψ hψm hψ0 hψ1
  obtain ⟨W₀, hW₀, eW₀⟩ := key A 0 c c' V₀ (left_mem_Icc.2 zero_le_one) hc hc' h₀
  obtain ⟨W₁, hW₁, eW₁⟩ := key B 1 d d' V₁ (right_mem_Icc.2 zero_le_one) hd hd' h₁
  exact ⟨W₀, W₁, hW₀, hW₁, by rw [eW₀, eW₁, he]⟩

end FloerLinks.OnePigment.MoveWrithe

end
