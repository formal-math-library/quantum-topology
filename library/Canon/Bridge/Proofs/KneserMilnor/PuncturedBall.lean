/-
A compact planar piece bounded by collared spheres is a ball with round holes.
-/
import Canon.Bridge.Proofs.KneserMilnor.BallCoordinates
import Canon.Bridge.Proofs.KneserMilnor.PlanarPieces

/-!
# The shape of a planar piece

In space each boundary sphere of a compact connected piece bounds a ball by Brown's theorem, and
the piece lies inside exactly one of them and outside the others.  These are disjoint and lie
inside the first, which is taken to the unit ball, and there the others are moved to round balls.

* `KneserMilnor.isPreconnected_diff_middles`: the piece is connected without its spheres.
* `KneserMilnor.subset_closure_diff_middles`: and it is the closure of what is left.
* `KneserMilnor.exists_homeomorph_roundHoles`: the shape of the piece.
-/

open Set Metric Filter Function Topology

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set E3 := sphere 0 1

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {c : ι → S2 × Ioo (-1 : ℝ) 1 → X}
  {P : Set X}

omit [TopologicalSpace X] in
/-- The middle sphere of a collar meets no point of another disjoint collar. -/
private theorem notMem_middle_of_ne (hd : Pairwise fun e e' =>
    Disjoint (range (c e)) (range (c e')))
    {e e' : ι} (h : e ≠ e') (p : S2 × Ioo (-1 : ℝ) 1) : c e p ∉ middle (c e') := fun hm =>
  disjoint_left.1 (hd h) (mem_range_self p) (range_subset_iff.2 (fun _ => mem_range_self _) hm)

omit [TopologicalSpace X] in
/-- The middle sphere of an injective collar meets only its level zero. -/
private theorem notMem_middle_self {d : S2 × Ioo (-1 : ℝ) 1 → X} (hc : Injective d) (v : S2)
    {s : Ioo (-1 : ℝ) 1} (hs : (s : ℝ) ≠ 0) : d (v, s) ∉ middle d := by
  rintro ⟨w, hw⟩
  exact hs (congrArg (fun p : S2 × Ioo (-1 : ℝ) 1 => (p.2 : ℝ)) (hc hw)).symm

/-- A connected set entered by finitely many disjoint collars in their nonpositive halves stays
connected without their middle spheres. -/
theorem isPreconnected_diff_middles [T2Space X] [Finite ι] (hc : ∀ e, IsOpenEmbedding (c e))
    (hd : Pairwise fun e e' => Disjoint (range (c e)) (range (c e'))) (hP : IsPreconnected P)
    (hs : ∀ e v (s : Ioo (-1 : ℝ) 1), c e (v, s) ∈ P ↔ (s : ℝ) ≤ 0) :
    IsPreconnected (P \ ⋃ e, middle (c e)) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ t : Finset ι, IsPreconnected (P \ ⋃ e ∈ t, middle (c e)) by
    simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using hP
  | @insert e t he ih =>
    rw [Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff]
    refine isPreconnected_diff_middle (hc e) ih fun v s => ⟨fun h => (hs e v s).1 h.1, fun h => ?_⟩
    refine ⟨(hs e v s).2 h, ?_⟩
    simp only [mem_iUnion, not_exists]
    exact fun e' he' => notMem_middle_of_ne hd (fun hee : e = e' => he (hee.symm ▸ he')) _

/-- The middle spheres are limits of the rest of the set. -/
theorem subset_closure_diff_middles (hc : ∀ e, IsOpenEmbedding (c e))
    (hd : Pairwise fun e e' => Disjoint (range (c e)) (range (c e')))
    (hs : ∀ e v (s : Ioo (-1 : ℝ) 1), c e (v, s) ∈ P ↔ (s : ℝ) ≤ 0) :
    P ⊆ closure (P \ ⋃ e, middle (c e)) := by
  intro x hx
  by_cases h : x ∈ ⋃ e, middle (c e)
  swap
  · exact subset_closure ⟨hx, h⟩
  obtain ⟨e, v, rfl⟩ := mem_iUnion.1 h
  refine mem_closure_iff.2 fun O hO hxO => ?_
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hO.preimage
    ((hc e).continuous.comp (Continuous.prodMk_right v))) ⟨0, by simp⟩ hxO
  have hm : -(min ε 1 / 2) ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> linarith [min_le_right ε 1, lt_min hε one_pos]
  have hlt : -(min ε 1 / 2) < (0 : ℝ) := by linarith [lt_min hε one_pos]
  refine ⟨c e (v, ⟨_, hm⟩), hεO ?_, (hs e v _).2 hlt.le, ?_⟩
  · rw [mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (by linarith [lt_min hε one_pos])]
    linarith [min_le_left ε 1, lt_min hε one_pos]
  · simp only [mem_iUnion, not_exists]
    intro e'
    rcases eq_or_ne e e' with rfl | hne
    · exact notMem_middle_self (hc e).injective v hlt.ne
    · exact notMem_middle_of_ne hd hne _

/-- A collar can be thinned into an open set that contains its middle sphere. -/
private theorem exists_thin_collar {d : S2 × Ioo (-1 : ℝ) 1 → X} (hc : IsOpenEmbedding d)
    {U : Set X} (hU : IsOpen U) (hmid : middle d ⊆ U) :
    ∃ σ : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1, IsOpenEmbedding σ ∧
      σ ⟨0, by simp⟩ = ⟨0, by simp⟩ ∧ (∀ s : Ioo (-1 : ℝ) 1, (s : ℝ) < 0 ↔ (σ s : ℝ) < 0) ∧
      ∀ p : S2 × Ioo (-1 : ℝ) 1, d (p.1, σ p.2) ∈ U := by
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (s := univ (α := S2))
    isCompact_univ (t := {(⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)}) isCompact_singleton
    (hU.preimage hc.continuous) (by
      rintro ⟨w, s⟩ ⟨-, rfl⟩
      exact hmid ⟨w, rfl⟩)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv _ (h0v rfl)
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hmem : ∀ s : Ioo (-1 : ℝ) 1, δ * (s : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun s => by
    constructor <;> nlinarith [s.2.1, s.2.2, min_le_right ε 1]
  refine ⟨fun s => ⟨δ * (s : ℝ), hmem s⟩, isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp _
    ((Homeomorph.mulLeft₀ _ hδ.ne').isOpenEmbedding.comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal :), Subtype.ext (mul_zero δ),
    fun s => ⟨fun h => mul_neg_of_pos_of_neg hδ h, fun h => ?_⟩,
    fun p => huv ⟨hu (mem_univ _), hεv ?_⟩⟩
  · exact neg_of_mul_neg_right h hδ.le
  · rw [mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ]
    calc δ * |(p.2 : ℝ)| < δ * 1 := mul_lt_mul_of_pos_left (abs_lt.2 p.2.2) hδ
      _ ≤ ε := by rw [mul_one]; exact min_le_left _ _

/-- **The shape of a planar piece.**  A compact connected planar set which finitely many disjoint
collars enter in their nonpositive halves, and which is open away from their middle spheres, is
the closed ball less finitely many open round balls with disjoint closures inside the open ball. -/
theorem exists_homeomorph_roundHoles [T2Space X] [Finite ι] (hc : ∀ e, IsOpenEmbedding (c e))
    (hd : Pairwise fun e e' => Disjoint (range (c e)) (range (c e'))) (hPne : P.Nonempty)
    (hPK : IsCompact P) (hP : IsPreconnected P) (hPl : IsPlanar P)
    (hs : ∀ e v (s : Ioo (-1 : ℝ) 1), c e (v, s) ∈ P ↔ (s : ℝ) ≤ 0)
    (hopen : IsOpen (P \ ⋃ e, middle (c e))) :
    ∃ (n : ℕ) (a : Fin n → E3) (r : Fin n → ℝ), (∀ j, 0 < r j) ∧
      (∀ j, closedBall (a j) (r j) ⊆ ball 0 1) ∧
      Pairwise (fun j j' => Disjoint (closedBall (a j) (r j)) (closedBall (a j') (r j'))) ∧
      Nonempty (P ≃ₜ (closedBall (0 : E3) 1 \ ⋃ j, ball (a j) (r j) : Set E3)) := by
  classical
  obtain ⟨U, hU, hPU, f, hf⟩ := hPl
  have hfc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  have hfi : InjOn f U := injOn_iff_injective.2 hf.injective
  have hmid : ∀ e, middle (c e) ⊆ P := fun e => range_subset_iff.2 fun v => (hs e v _).2 le_rfl
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isConnected_sphere one_lt_rank_space (0 : E3) zero_le_one).isPreconnected
  let v₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set R := f '' (P \ ⋃ e, middle (c e)) with hR
  have hRo : IsOpen R := isOpen_image_of_domRestrict hf (sdiff_subset.trans hPU) hopen
  have hRc : IsPreconnected R :=
    (isPreconnected_diff_middles hc hd hP hs).image f (hfc.mono (sdiff_subset.trans hPU))
  set Q := f '' P
  have hQc : IsCompact Q := hPK.image_of_continuousOn (hfc.mono hPU)
  have hQ : Q = R ∪ ⋃ e, f '' middle (c e) := by
    rw [hR, ← image_iUnion, ← image_union, sdiff_union_self,
      union_eq_self_of_subset_right (iUnion_subset hmid)]
  have hRQ : R ⊆ Q := image_mono sdiff_subset
  have hQR : Q ⊆ closure R := by
    rintro _ ⟨x, hx, rfl⟩
    exact ContinuousWithinAt.mem_closure_image
      ((hfc x (hPU hx)).mono (sdiff_subset.trans hPU)) (subset_closure_diff_middles hc hd hs hx)
  -- the collars in space and the balls of their spheres
  choose σ hσ hσ0 hσneg hσU using fun e => exists_thin_collar (hc e) hU ((hmid e).trans hPU)
  let d : ι → S2 × Ioo (-1 : ℝ) 1 → E3 := fun e p => f (c e (p.1, σ e p.2))
  have hdo : ∀ e, IsOpenEmbedding (d e) := fun e => hf.comp (IsOpenEmbedding.of_comp
    (f := codRestrict _ U (hσU e)) hU.isOpenEmbedding_subtypeVal
    ((hc e).comp (IsOpenEmbedding.id.prodMap (hσ e))) :)
  choose K hKc hKfr' hKi hKo hKcl φ hφ using fun e =>
    Canon.exists_ball_of_collar one_lt_rank_space (hdo e)
  have hKfr : ∀ e, frontier (K e) = f '' middle (c e) := fun e => by
    rw [hKfr' e, middle, ← range_comp]
    congr 1
    funext w
    simp [d, hσ0 e]
  have hsep : ∀ e, ∀ S : Set E3, IsPreconnected S → Disjoint S (frontier (K e)) →
      S ⊆ interior (K e) ∨ S ⊆ (K e)ᶜ := fun e S hS hdS => by
    refine hS.subset_or_subset isOpen_interior (hKc e).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) fun x hx => ?_
    by_cases h : x ∈ K e
    · exact Or.inl (not_not.1 fun hi => disjoint_left.1 hdS hx ⟨subset_closure h, hi⟩)
    · exact Or.inr h
  have hRd : ∀ e, Disjoint R (frontier (K e)) := fun e => by
    rw [hKfr e, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact hx.2 (mem_iUnion.2 ⟨e, hfi (hPU (hmid e hy)) (hPU hx.1) hyx ▸ hy⟩)
  have hside := fun e => hsep e R hRc (hRd e)
  have hdR : ∀ e v (s : Ioo (-1 : ℝ) 1), (s : ℝ) < 0 → d e (v, s) ∈ R := fun e v s h => by
    refine mem_image_of_mem f ⟨(hs e v _).2 ((hσneg e s).1 h).le, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro e'
    rcases eq_or_ne e e' with rfl | hne
    · exact notMem_middle_self (hc e).injective v ((hσneg e s).1 h).ne
    · exact notMem_middle_of_ne hd hne _
  -- the piece outside the ball of a sphere: that ball is on the other half of the collar
  have hpos : ∀ e, R ⊆ (K e)ᶜ → ∀ v (s : Ioo (-1 : ℝ) 1), 0 < (s : ℝ) →
      d e (v, s) ∈ interior (K e) := by
    intro e hout v s hs0
    have hpre : IsPreconnected (d e '' (univ ×ˢ (Subtype.val ⁻¹' Ioi 0))) :=
      isPreconnected_image_collar (hdo e).continuous ordConnected_Ioi
    have hdis : Disjoint (d e '' (univ ×ˢ (Subtype.val ⁻¹' Ioi 0))) (frontier (K e)) := by
      rw [hKfr' e, disjoint_left]
      rintro _ ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩ ⟨u, hu⟩
      exact (ne_of_gt (show (0 : ℝ) < (t : ℝ) from ht))
        (congrArg (fun p : S2 × Ioo (-1 : ℝ) 1 => (p.2 : ℝ)) ((hdo e).injective hu)).symm
    refine ((hsep e _ hpre hdis).resolve_right fun hsub => ?_)
      (mem_image_of_mem _ (mk_mem_prod (mem_univ v) hs0))
    -- otherwise a neighbourhood of the sphere would miss the inside of the ball
    obtain ⟨_, ⟨⟨w, t⟩, rfl⟩, hzi⟩ := mem_closure_iff.1
      ((hKcl e).superset ((hKc e).isClosed.frontier_subset
        ((hKfr' e).symm.subset (mem_range_self v₀))))
      _ (hdo e).isOpen_range (mem_range_self _)
    rcases lt_trichotomy (t : ℝ) 0 with h | h | h
    · exact hout (hdR e w t h) (interior_subset hzi)
    · refine ((hKfr' e).symm.subset ⟨w, ?_⟩ : d e (w, t) ∈ frontier (K e)).2 hzi
      simp only [show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = t from Subtype.ext h.symm]
    · exact hsub (mem_image_of_mem _ (mk_mem_prod (mem_univ w) h)) (interior_subset hzi)
  have hnbhd : ∀ e, R ⊆ (K e)ᶜ → f '' middle (c e) ⊆ interior (K e ∪ Q) := fun e hout => by
    refine (?_ : f '' middle (c e) ⊆ range (d e)).trans
      (interior_maximal (range_subset_iff.2 ?_) (hdo e).isOpen_range)
    · rw [← hKfr e, hKfr' e]
      exact range_subset_iff.2 fun v => mem_range_self _
    · rintro ⟨v, s⟩
      rcases lt_trichotomy (s : ℝ) 0 with h | h | h
      · exact Or.inr (hRQ (hdR e v s h))
      · refine Or.inl ((hKc e).isClosed.frontier_subset ((hKfr' e).symm.subset ⟨v, ?_⟩))
        simp only [show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = s from Subtype.ext h.symm]
      · exact Or.inl (interior_subset (hpos e hout v s h))
  -- one sphere has the piece inside
  obtain ⟨e₀, hin⟩ : ∃ e, R ⊆ interior (K e) := by
    by_contra! hno
    have hout := fun e => (hside e).resolve_left (hno e)
    set W := Q ∪ ⋃ e, K e
    have hWo : IsOpen W := by
      have : W = R ∪ ⋃ e, (interior (K e) ∪ interior (K e ∪ Q)) := by
        refine Subset.antisymm ?_ (union_subset (hRQ.trans subset_union_left)
          (iUnion_subset fun e => union_subset
            ((interior_subset.trans (subset_iUnion K e)).trans subset_union_right)
            (interior_subset.trans (union_subset ((subset_iUnion K e).trans subset_union_right)
              subset_union_left))))
        rintro x (hx | hx)
        · rcases hQ.subset hx with h | h
          · exact Or.inl h
          · obtain ⟨e, he⟩ := mem_iUnion.1 h
            exact Or.inr (mem_iUnion.2 ⟨e, Or.inr (hnbhd e (hout e) he)⟩)
        · obtain ⟨e, he⟩ := mem_iUnion.1 hx
          refine Or.inr (mem_iUnion.2 ⟨e, ?_⟩)
          by_cases hi : x ∈ interior (K e)
          · exact Or.inl hi
          · exact Or.inr (hnbhd e (hout e) ((hKfr e).subset ⟨subset_closure he, hi⟩))
      rw [this]
      exact hRo.union (isOpen_iUnion fun e => isOpen_interior.union isOpen_interior)
    have hWc : IsCompact W := hQc.union (isCompact_iUnion hKc)
    exact noncompact_univ E3
      (IsClopen.eq_univ ⟨hWc.isClosed, hWo⟩ ((hPne.image f).mono subset_union_left) ▸ hWc)
  have hQK : Q ⊆ K e₀ :=
    hQR.trans (closure_minimal (hin.trans interior_subset) (hKc e₀).isClosed)
  have hσd : ∀ e e', e ≠ e' → Disjoint (f '' middle (c e)) (f '' middle (c e')) := by
    intro e e' hne
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain ⟨v, rfl⟩ := hx
    exact notMem_middle_of_ne hd hne _ (hfi (hPU (hmid e' hy)) (hPU (hmid e ⟨v, rfl⟩)) hyx ▸ hy)
  have hσQ : ∀ e, f '' middle (c e) ⊆ Q := fun e => image_mono (hmid e)
  have hσint : ∀ e, e ≠ e₀ → f '' middle (c e) ⊆ interior (K e₀) := fun e he x hx => by
    by_contra h
    exact disjoint_left.1 (hσd e e₀ he) hx
      ((hKfr e₀).subset ⟨subset_closure (hQK (hσQ e hx)), h⟩)
  have hσne : ∀ e, (f '' middle (c e)).Nonempty := fun e => ⟨_, mem_image_of_mem f ⟨v₀, rfl⟩⟩
  have hKinner : ∀ e, e ≠ e₀ → R ⊆ (K e)ᶜ := by
    intro e he
    refine (hside e).resolve_left fun hin' => ?_
    -- two balls with the piece inside would be equal
    have key : ∀ {a b}, R ⊆ interior (K a) → a ≠ b → R ⊆ interior (K b) → K b ⊆ K a := by
      intro a b ha hab hb
      have hba : f '' middle (c b) ⊆ K a :=
        (hσQ b).trans (hQR.trans (closure_minimal (ha.trans interior_subset) (hKc a).isClosed))
      rcases hsep b (K a)ᶜ (hKo a)
        (disjoint_compl_left.mono_right ((hKfr b).trans_subset hba)) with h | h
      · exact absurd (IsCompact.of_isClosed_subset ((hKc a).union (hKc b)) isClosed_univ
          fun x _ => (em (x ∈ K a)).imp id fun hx => interior_subset (h hx)) (noncompact_univ E3)
      · exact compl_subset_compl.1 h
    have h1 : K e = K e₀ := (key hin (Ne.symm he) hin').antisymm (key hin' he hin)
    obtain ⟨x, hx⟩ := hσne e
    exact disjoint_left.1 (hσd e e₀ he) hx (by rw [← hKfr, ← h1, hKfr]; exact hx)
  have hKsub : ∀ e, e ≠ e₀ → K e ⊆ interior (K e₀) := by
    intro e he
    have hout : (K e₀)ᶜ ⊆ (K e)ᶜ := by
      refine (hsep e _ (hKo e₀) (disjoint_compl_left.mono_right
        ((hKfr e).trans_subset ((hσint e he).trans interior_subset)))).resolve_left fun h => ?_
      exact noncompact_univ E3 (IsCompact.of_isClosed_subset ((hKc e₀).union (hKc e)) isClosed_univ
        fun x _ => (em (x ∈ K e₀)).imp id fun hx => interior_subset (h hx))
    intro x hx
    by_contra h
    have hx0 : x ∈ f '' middle (c e₀) :=
      (hKfr e₀).subset ⟨subset_closure (compl_subset_compl.1 hout hx), h⟩
    have : x ∉ interior (K e) := fun hi =>
      mem_closure_iff.1 (hQR (hσQ e₀ hx0)) _ isOpen_interior hi |>.elim fun y hy =>
        hKinner e he hy.2 (interior_subset hy.1)
    exact disjoint_left.1 (hσd e e₀ he) ((hKfr e).subset ⟨subset_closure hx, this⟩) hx0
  have hKQ : ∀ e, e ≠ e₀ → Disjoint Q (interior (K e)) := fun e he => disjoint_left.2 fun x hx hi =>
    (mem_closure_iff.1 (hQR hx) _ isOpen_interior hi).elim fun y hy =>
      hKinner e he hy.2 (interior_subset hy.1)
  have hKd : ∀ e e', e ≠ e₀ → e' ≠ e₀ → e ≠ e' → Disjoint (K e) (K e') := by
    intro e e' he he' hne
    -- neither sphere is in the other ball
    have hoff : ∀ a b, a ≠ e₀ → b ≠ e₀ → a ≠ b → Disjoint (f '' middle (c b)) (K a) := by
      intro a b ha _ hab
      refine disjoint_left.2 fun x hx hxa => disjoint_left.1 (hσd b a hab.symm) hx
        ((hKfr a).subset ⟨subset_closure hxa, fun hi => disjoint_left.1 (hKQ a ha) (hσQ b hx) hi⟩)
    have hKp : IsPreconnected (K e) := by
      rw [← hKcl e]
      exact (hKi e).closure
    rcases hsep e' (K e) hKp ((hoff e e' he he' hne).symm.mono_right (hKfr e').subset) with h | h
    · obtain ⟨x, hx⟩ := hσne e
      exact absurd (interior_subset
        (h ((hKc e).isClosed.frontier_subset ((hKfr e).symm.subset hx))))
        (disjoint_left.1 (hoff e' e he' he hne.symm) hx)
    · exact disjoint_compl_left.mono_left h
  have hQeq : Q = K e₀ \ ⋃ e ∈ {e | e ≠ e₀}, interior (K e) := by
    refine Subset.antisymm (subset_sdiff.2 ⟨hQK, Set.disjoint_iUnion₂_right.2 hKQ⟩) ?_
    set W := Q ∪ ⋃ e ∈ {e | e ≠ e₀}, K e
    have hWc : IsClosed W :=
      (hQc.union ((Set.toFinite _).isCompact_biUnion fun e _ => hKc e)).isClosed
    set O := R ∪ ⋃ e ∈ {e | e ≠ e₀}, (interior (K e) ∪ interior (K e ∪ Q))
    have hcov : interior (K e₀) ⊆ O := by
      refine (hKi e₀).subset_left_of_subset_union (hRo.union (isOpen_biUnion fun e _ =>
        isOpen_interior.union isOpen_interior)) hWc.isOpen_compl ?_ ?_ ?_
      · refine disjoint_compl_right.mono_left (union_subset (hRQ.trans subset_union_left) ?_)
        refine iUnion₂_subset fun e he => union_subset
          ((interior_subset.trans (subset_biUnion_of_mem (u := K) he)).trans subset_union_right)
          (interior_subset.trans (union_subset
            ((subset_biUnion_of_mem (u := K) he).trans subset_union_right) subset_union_left))
      · intro x hx
        by_cases hxW : x ∈ W
        swap
        · exact Or.inr hxW
        refine Or.inl ?_
        rcases hxW with h | h
        · rcases hQ.subset h with h | h
          · exact Or.inl h
          · obtain ⟨e, he⟩ := mem_iUnion.1 h
            have hne : e ≠ e₀ := fun h => ((hKfr e₀).symm.subset (h ▸ he)).2 hx
            exact Or.inr (mem_biUnion (x := e) hne (Or.inr (hnbhd e (hKinner e hne) he)))
        · obtain ⟨e, hne, he⟩ := mem_iUnion₂.1 h
          refine Or.inr (mem_biUnion (x := e) hne ?_)
          by_cases hi : x ∈ interior (K e)
          · exact Or.inl hi
          · exact Or.inr (hnbhd e (hKinner e hne) ((hKfr e).subset ⟨subset_closure he, hi⟩))
      · obtain ⟨x, hx⟩ := (hPne.image f).mono hQR |> closure_nonempty_iff.1
        exact ⟨x, hin hx, Or.inl hx⟩
    rintro x ⟨hx, hxn⟩
    simp only [mem_iUnion, not_exists] at hxn
    have hKQ' : ∀ e, e ≠ e₀ → x ∈ K e → x ∈ Q := fun e he h =>
      hσQ e ((hKfr e).subset ⟨subset_closure h, hxn e he⟩)
    by_cases hi : x ∈ interior (K e₀)
    swap
    · exact hσQ e₀ ((hKfr e₀).subset ⟨subset_closure hx, hi⟩)
    rcases hcov hi with h | h
    · exact hRQ h
    · obtain ⟨e, he, h | h⟩ := mem_iUnion₂.1 h
      · exact absurd h (hxn e he)
      · exact (interior_subset h).elim (hKQ' e he) id
  -- into the unit ball
  set Ψ : E3 → E3 := fun x => if h : x ∈ K e₀ then (φ e₀ ⟨x, h⟩ : E3) else 0 with hΨ
  have hΨv : ∀ x (h : x ∈ K e₀), Ψ x = φ e₀ ⟨x, h⟩ := fun x h => dif_pos h
  have hΨc : ContinuousOn Ψ (K e₀) := continuousOn_iff_continuous_domRestrict.2 (by
    have : (K e₀).domRestrict Ψ = fun x => (φ e₀ x : E3) := funext fun x => hΨv x x.2
    rw [this]
    fun_prop)
  have hΨi : InjOn Ψ (K e₀) := fun x hx y hy h => by
    rw [hΨv x hx, hΨv y hy] at h
    exact congrArg Subtype.val ((φ e₀).injective (Subtype.ext h))
  have hΨball : MapsTo Ψ (interior (K e₀)) (ball 0 1) := fun x hx => by
    rw [hΨv x (interior_subset hx), mem_ball_zero_iff]
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (φ e₀ _).2) fun h => ((hφ e₀ _).1 h).2 hx
  have hΨo : IsOpenEmbedding ((interior (K e₀)).domRestrict Ψ) :=
    isOpenEmbedding_domRestrict isOpen_interior (hΨc.mono interior_subset)
      (hΨi.mono interior_subset) fun V hV hVo => Canon.isOpen_image_of_continuousOn_injOn hVo
        (hΨc.mono (hV.trans interior_subset)) (hΨi.mono (hV.trans interior_subset))
  choose i hi hir hiK using fun e : {e // e ≠ e₀} =>
    exists_coordinates_ball (hdo e) (hKc e) isOpen_interior (hKsub e e.2) (hKfr' e)
      (fun v s h => hKinner e e.2 (hdR e v s h)) (hpos e (hKinner e e.2))
  let i' : {e // e ≠ e₀} → E3 → E3 := fun e z => Ψ (i e z)
  have hi' : ∀ e, IsOpenEmbedding (i' e) := fun e => hΨo.comp (IsOpenEmbedding.of_comp
    (f := codRestrict _ _ fun z => hir e (mem_range_self z))
    isOpen_interior.isOpenEmbedding_subtypeVal (hi e) :)
  have hi'K : ∀ e, i' e '' closedBall 0 1 = Ψ '' K e := fun e => by
    rw [← hiK e, ← image_comp]
    rfl
  obtain ⟨g, hg, hgr⟩ := exists_round_balls i' hi' (fun e => (hi'K e).subset.trans
      (image_subset_iff.2 fun x hx => hΨball (hKsub e e.2 hx))) (fun e e' hne => by
    show Disjoint _ _
    rw [hi'K, hi'K]
    exact Set.disjoint_image_image fun x hx y hy h => disjoint_left.1
      (hKd e e' e.2 e'.2 (Subtype.coe_injective.ne hne)) hx
      ((hΨi (interior_subset (hKsub e e.2 hx)) (interior_subset (hKsub e' e'.2 hy)) h) ▸ hy))
  choose p ρ hρ hp using hgr
  have hpK : ∀ e, closedBall (p e) (ρ e) = g '' (Ψ '' K e) := fun e => by rw [← hp, hi'K]
  have hgball : ∀ x, g x ∈ ball (0 : E3) 1 ↔ x ∈ ball (0 : E3) 1 := fun x => by
    constructor <;> intro h <;> by_contra hn
    · exact hn (by rwa [hg x hn] at h)
    · exact hn ((g.injective (hg _ hn)).symm ▸ h)
  have hgcb : g '' closedBall 0 1 = closedBall 0 1 := by
    have hmem : ∀ x, g x ∈ closedBall (0 : E3) 1 ↔ x ∈ closedBall (0 : E3) 1 := fun x => by
      by_cases h : x ∈ ball (0 : E3) 1
      · exact ⟨fun _ => ball_subset_closedBall h, fun _ => ball_subset_closedBall ((hgball x).2 h)⟩
      · rw [hg x h]
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ (hmem x).2 hx,
      fun hy => ⟨g.symm y, (hmem _).1 (by simpa using hy), g.apply_symm_apply y⟩⟩
  have hopenball : ∀ e, ball (p e) (ρ e) = g '' (Ψ '' interior (K e)) := fun e => by
    rw [← interior_closedBall (p e) (hρ e).ne', hpK, ← g.image_interior]
    congr 1
    refine Subset.antisymm ?_ (interior_maximal (image_mono interior_subset) ?_)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := interior_subset hy
      refine mem_image_of_mem Ψ (mem_interior.2 ⟨interior (K e₀) ∩ Ψ ⁻¹' interior (Ψ '' K e),
        fun z hz => ?_, (hΨc.mono interior_subset).isOpen_inter_preimage isOpen_interior
          isOpen_interior, hKsub e e.2 hx, hy⟩)
      obtain ⟨w, hw, hwz⟩ := interior_subset hz.2
      exact hΨi (interior_subset (hKsub e e.2 hw)) (interior_subset hz.1) hwz ▸ hw
    · exact isOpen_image_of_domRestrict hΨo (interior_subset.trans (hKsub e e.2)) isOpen_interior
  set F : X → E3 := fun x => g (Ψ (f x))
  have hFc : ContinuousOn F P := g.continuous.comp_continuousOn
    (hΨc.comp (hfc.mono hPU) fun x hx => hQK (mem_image_of_mem f hx))
  have hFi : InjOn F P := g.injective.comp_injOn
    (hΨi.comp (hfi.mono hPU) fun x hx => hQK (mem_image_of_mem f hx))
  have hΨK : Ψ '' K e₀ = closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hΨv x hx]
      exact (φ e₀ _).2
    · exact fun hy => ⟨(φ e₀).symm ⟨y, hy⟩, Subtype.coe_prop _, by
        rw [hΨv _ (Subtype.coe_prop _), Subtype.coe_eta, Homeomorph.apply_symm_apply]⟩
  have hFP : F '' P = closedBall 0 1 \ ⋃ e, ball (p e) (ρ e) := by
    have h0 : F '' P = g '' (Ψ '' Q) := by rw [← image_comp, ← image_comp]; rfl
    have hsub : (⋃ e ∈ {e | e ≠ e₀}, interior (K e)) ⊆ K e₀ :=
      iUnion₂_subset fun e he => (interior_subset.trans (hKsub e he)).trans interior_subset
    rw [h0, hQeq, hΨi.image_sdiff_subset hsub, hΨK, image_sdiff g.injective, hgcb,
      image_iUnion₂, image_iUnion₂, biUnion_eq_iUnion]
    exact congrArg _ (iUnion_congr fun e => (hopenball e).symm)
  have hfin : Finite {e // e ≠ e₀} := inferInstance
  obtain ⟨n, ⟨num⟩⟩ := Finite.exists_equiv_fin {e // e ≠ e₀}
  refine ⟨n, p ∘ num.symm, ρ ∘ num.symm, fun j => hρ _, fun j => ?_, fun j j' hne => ?_, ?_⟩
  · rw [comp_apply, comp_apply, hpK]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hgball _).2 (hΨball (hKsub _ (num.symm j).2 hx))
  · show Disjoint (closedBall (p _) (ρ _)) (closedBall (p _) (ρ _))
    rw [hpK, hpK, disjoint_image_iff g.injective]
    exact Set.disjoint_image_image fun x hx y hy h => disjoint_left.1
      (hKd _ _ (num.symm j).2 (num.symm j').2
        (Subtype.coe_injective.ne (num.symm.injective.ne hne))) hx
      ((hΨi (interior_subset (hKsub _ (num.symm j).2 hx))
        (interior_subset (hKsub _ (num.symm j').2 hy)) h) ▸ hy)
  · have hmodel : (⋃ j, ball ((p ∘ num.symm) j) ((ρ ∘ num.symm) j)) = ⋃ e, ball (p e) (ρ e) :=
      num.symm.surjective.iUnion_comp fun e => ball (p e) (ρ e)
    rw [hmodel, ← hFP]
    have : CompactSpace P := isCompact_iff_compactSpace.1 hPK
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn F P hFi)
      (hFc.domRestrict.subtype_mk _)⟩

end KneserMilnor

end
