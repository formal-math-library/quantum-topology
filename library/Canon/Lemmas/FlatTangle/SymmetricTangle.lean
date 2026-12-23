/-
Flat tangles that are symmetric under the flip.
-/
import Canon.Lemmas.FlatTangle.MovedTangle
import Canon.Lemmas.Jordan.StripCrossing

/-!
# Flat tangles symmetric under the flip

The strands of a flat tangle that join the bottom line to the top line do not cross, so they keep
the order of their ends.  When a flat tangle without circles joins the same marked points as its
flip, its strands from bottom to top therefore join points above each other.  Then the tangle joins
the same marked points as its composition with its flip, without the circles, which is symmetric
under the flip.

## Main results

* `FlatTangleEmbedding.lt_of_lt`: strands from bottom to top keep the order of their ends.
* `FlatTangle.exists_flip_eq`: a component that contains a flat tangle without circles and its flip
  contains a flat tangle that equals its flip.
-/

open Set Filter Topology

namespace FlatTangleEmbedding

open FlatTangle

variable {m n : ℕ} (p : FlatTangleEmbedding m n)

/-- A point of an arc on a boundary line is one of its ends. -/
theorem eq_of_mem_arc {i : Fin p.nA} {x : ℝ × ℝ} (hx : x ∈ p.arc i '' Icc 0 1)
    (h : x.2 ∉ Ioo (0 : ℝ) 1) : x = p.arc i 0 ∨ x = p.arc i 1 := by
  obtain ⟨s, hs, rfl⟩ := hx
  rcases hs.1.eq_or_lt with rfl | h₀
  · exact Or.inl rfl
  rcases hs.2.eq_or_lt with rfl | h₁
  · exact Or.inr rfl
  · exact absurd (p.arc_mem i s ⟨h₀, h₁⟩) h

/-- **Strands from bottom to top keep the order of their ends.** -/
theorem lt_of_lt {i j : Fin p.nA} {x y x' y' : ℝ} (hx : (x, (0 : ℝ)) ∈ p.arc i '' Icc 0 1)
    (hy : (y, (1 : ℝ)) ∈ p.arc i '' Icc 0 1) (hx' : (x', (0 : ℝ)) ∈ p.arc j '' Icc 0 1)
    (hy' : (y', (1 : ℝ)) ∈ p.arc j '' Icc 0 1) (h : x < x') : y < y' := by
  -- the other points of the two arcs on the boundary lines
  have hend {i : Fin p.nA} {x y : ℝ} (hx : (x, (0 : ℝ)) ∈ p.arc i '' Icc 0 1)
      (hy : (y, (1 : ℝ)) ∈ p.arc i '' Icc 0 1) {z : ℝ × ℝ} (hz : z ∈ p.arc i '' Icc 0 1)
      (h : z.2 ∉ Ioo (0 : ℝ) 1) : z = (x, 0) ∨ z = (y, 1) := by
    have h₀ : (x, (0 : ℝ)) ≠ (y, 1) := fun h => zero_ne_one (congrArg Prod.snd h)
    rcases p.eq_of_mem_arc hx (by simp) with h₁ | h₁ <;>
      rcases p.eq_of_mem_arc hy (by simp) with h₂ | h₂ <;>
        rcases p.eq_of_mem_arc hz h with h₃ | h₃
    all_goals first
      | exact Or.inl (h₃.trans h₁.symm)
      | exact Or.inr (h₃.trans h₂.symm)
      | exact absurd (h₁.trans h₂.symm) h₀
  have hij : i ≠ j := by
    rintro rfl
    rcases hend hx hy hx' (by simp) with h₁ | h₁
    · exact h.ne' (Prod.mk.inj h₁).1
    · exact zero_ne_one (Prod.mk.inj h₁).2
  by_contra hyy
  rw [not_lt] at hyy
  let e : ℝ × ℝ → ℂ := Complex.equivRealProdCLM.symm
  have he : Continuous e := Complex.equivRealProdCLM.symm.continuous
  have hc (i) : Continuous fun s => e (p.arc i s) := he.comp (p.smooth_arc i).continuous
  -- the first arc, and the second one with a ray at each end
  let K : Set ℂ := (fun s => e (p.arc i s)) '' Icc 0 1
  let J : Set ℂ := (fun s => e (p.arc j s)) '' Icc 0 1
  let f (u t : ℝ) : ℂ := e (t, u)
  have hf (u : ℝ) : Continuous (f u) := he.comp (continuous_id.prodMk continuous_const)
  let G : Set ℂ := f 1 '' Iic y' ∪ J ∪ f 0 '' Ici x'
  have hK : IsCompact K := isCompact_Icc.image (hc i)
  obtain ⟨R, hR⟩ : ∃ R, (∀ z ∈ K, |z.re| < R) ∧ |x'| < R ∧ |y'| < R := by
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn Complex.continuous_re.continuousOn
    exact ⟨max R (max |x'| |y'|) + 1, fun z hz => lt_add_of_le_of_pos
      ((hR z hz).trans (le_max_left _ _)) one_pos, lt_add_of_le_of_pos
      ((le_max_left _ _).trans (le_max_right _ _)) one_pos, lt_add_of_le_of_pos
      ((le_max_right _ _).trans (le_max_right _ _)) one_pos⟩
  have hmem {i : Fin p.nA} {x : ℝ × ℝ} (hx : x ∈ p.arc i '' Icc 0 1) :
      e x ∈ (fun s => e (p.arc i s)) '' Icc 0 1 := by
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨s, hs, rfl⟩
  have hG : JoinedIn G (f 1 (-R)) (f 0 R) := by
    have h₁ := (((convex_Iic y').isPathConnected nonempty_Iic).image (hf 1)).joinedIn (f 1 (-R))
      ⟨-R, mem_Iic.2 (by linarith [neg_abs_le y', hR.2.2]), rfl⟩ (f 1 y')
      ⟨y', mem_Iic.2 le_rfl, rfl⟩
    have h₂ := (((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image
      (hc j)).joinedIn (f 1 y') (hmem hy') (f 0 x') (hmem hx')
    have h₃ := (((convex_Ici x').isPathConnected nonempty_Ici).image (hf 0)).joinedIn (f 0 x')
      ⟨x', mem_Ici.2 le_rfl, rfl⟩ (f 0 R)
      ⟨R, mem_Ici.2 (by linarith [le_abs_self x', hR.2.1]), rfl⟩
    exact ((h₁.mono fun z hz => Or.inl (Or.inl hz)).trans
      (h₂.mono fun z hz => Or.inl (Or.inr hz))).trans (h₃.mono fun z hz => Or.inr hz)
  obtain ⟨γ, hγ⟩ := hG
  have hγ' (s : ℝ) : γ.extend s ∈ G := hγ _
  obtain ⟨z, ⟨s, hs, hsz⟩, u, hu, rfl⟩ := Jordan.inter_nonempty_of_crossing hK
    (isPreconnected_Icc.image _ (hc i).continuousOn) (γ := γ.extend) (b := 0) (t := 1)
    γ.continuous_extend.continuousOn (hmem hx) rfl (hmem hy) rfl
    (fun s _ => by
      rcases hγ' s with (⟨t, -, h₁⟩ | ⟨t, ht, h₁⟩) | ⟨t, -, h₁⟩
      · rw [← h₁]
        exact ⟨zero_le_one, le_rfl⟩
      · rw [← h₁]
        exact p.arc_snd_mem_Icc j ht
      · rw [← h₁]
        exact ⟨le_rfl, zero_le_one⟩)
    (fun z hz => by
      rw [γ.extend_zero]
      exact (abs_lt.1 (hR.1 z hz)).1)
    (fun z hz => by
      rw [γ.extend_one]
      exact (abs_lt.1 (hR.1 z hz)).2)
  have heq : e.Injective := Complex.equivRealProdCLM.symm.injective
  rcases hsz ▸ hγ' s with (⟨t, ht, h₁⟩ | ⟨t, ht, h₁⟩) | ⟨t, ht, h₁⟩
  · have h₂ : (t, (1 : ℝ)) = p.arc i u := heq h₁
    rcases hend hx hy (z := (t, 1)) ⟨u, hu, h₂.symm⟩ (by simp) with h₃ | h₃
    · exact one_ne_zero (congrArg Prod.snd h₃)
    obtain rfl : t = y := congrArg Prod.fst h₃
    obtain rfl : t = y' := le_antisymm ht hyy
    obtain ⟨s', hs', h₄⟩ := hy'
    exact hij (p.arc_inj i j u hu s' hs' (h₂.symm.trans h₄.symm)).1
  · exact hij (p.arc_inj i j u hu t ht (heq h₁.symm)).1
  · have h₂ : (t, (0 : ℝ)) = p.arc i u := heq h₁
    rcases hend hx hy (z := (t, 0)) ⟨u, hu, h₂.symm⟩ (by simp) with h₃ | h₃
    · have h₄ : t = x := congrArg Prod.fst h₃
      exact (h₄ ▸ mem_Ici.1 ht).not_gt h
    · exact zero_ne_one (congrArg Prod.snd h₃)

/-- Every marked point is joined to another one. -/
theorem exists_joined {P : ℝ × ℝ} (hP : P ∈ markedPoints m n) :
    ∃ Q ∈ markedPoints m n, P ≠ Q ∧ Q ∈ connectedComponentIn p.image P := by
  have h (i : Fin p.nA) : p.arc i 0 ≠ p.arc i 1 := fun h => zero_ne_one
    (p.arc_inj i i 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) h).2
  have h₀ := snd_eq_of_mem_markedPoints hP
  obtain ⟨i, rfl | rfl⟩ := (p.ends P).1 hP
  · exact ⟨p.arc i 1, p.arc_one_mem i, h i, (p.mem_connectedComponentIn_image_iff (h i) h₀
      (snd_eq_of_mem_markedPoints (p.arc_one_mem i))).2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
  · exact ⟨p.arc i 0, p.arc_zero_mem i, (h i).symm, (p.mem_connectedComponentIn_image_iff (h i).symm
      h₀ (snd_eq_of_mem_markedPoints (p.arc_zero_mem i))).2 ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- A marked point is joined to one other marked point only. -/
theorem eq_of_joined {P Q R : ℝ × ℝ} (hP : P ∈ markedPoints m n) (hQ : Q ∈ markedPoints m n)
    (hR : R ∈ markedPoints m n) (hPQ : P ≠ Q) (hPR : P ≠ R)
    (hQ' : Q ∈ connectedComponentIn p.image P) (hR' : R ∈ connectedComponentIn p.image P) :
    Q = R := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [p.mem_connectedComponentIn_image_iff hPQ (snd_eq_of_mem_markedPoints hP)
    (snd_eq_of_mem_markedPoints hQ)] at hQ'
  rw [p.mem_connectedComponentIn_image_iff hPR (snd_eq_of_mem_markedPoints hP)
    (snd_eq_of_mem_markedPoints hR)] at hR'
  obtain ⟨i, ⟨h₂, rfl⟩ | ⟨rfl, h₂⟩⟩ := hQ' <;> obtain ⟨j, ⟨h₃, rfl⟩ | ⟨rfl, h₃⟩⟩ := hR'
  · rw [(p.arc_inj i j 0 h₀ 0 h₀ (h₂.trans h₃.symm)).1]
  · exact absurd (p.arc_inj i j 0 h₀ 1 h₁ (h₂.trans h₃.symm)).2 zero_ne_one
  · exact absurd (p.arc_inj i j 1 h₁ 0 h₀ (h₂.trans h₃.symm)).2 one_ne_zero
  · rw [(p.arc_inj i j 1 h₁ 1 h₁ (h₂.trans h₃.symm)).1]

end FlatTangleEmbedding

namespace FlatTangle

variable {m n : ℕ}

/-- Two flat tangles join the same marked points when one joins all the points that the other
joins. -/
theorem joins_iff_of_imp {T S : FlatTangle m n} (h : ∀ P ∈ markedPoints m n, ∀ Q ∈ markedPoints m n,
      P ≠ Q → Q ∈ connectedComponentIn T.carrier P → Q ∈ connectedComponentIn S.carrier P)
    {P Q : ℝ × ℝ} (hP : P ∈ markedPoints m n) (hQ : Q ∈ markedPoints m n) (hPQ : P ≠ Q) :
    Q ∈ connectedComponentIn S.carrier P ↔ Q ∈ connectedComponentIn T.carrier P := by
  refine ⟨fun hS => ?_, h P hP Q hQ hPQ⟩
  obtain ⟨p, hp⟩ := T.isFlatTangle
  obtain ⟨q, hq⟩ := S.isFlatTangle
  obtain ⟨R, hR, hPR, hR'⟩ := p.exists_joined hP
  rw [hp] at hR'
  have h₁ := h P hP R hR hPR hR'
  rw [← hq] at h₁ hS
  rwa [q.eq_of_joined hP hQ hR hPQ hPR hS h₁]

/-- Points joined in a set are joined in every set that contains its image. -/
theorem map_mem_connectedComponentIn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {A : Set X} {B : Set Y} (h : f '' A ⊆ B) {x y : X}
    (hxy : y ∈ connectedComponentIn A x) : f y ∈ connectedComponentIn B (f x) :=
  connectedComponentIn_mono _ h (hf.continuousOn.image_connectedComponentIn_subset
    (connectedComponentIn_nonempty_iff.1 ⟨y, hxy⟩) ⟨y, hxy, rfl⟩)

/-- What is left of a picture symmetric under the flip, when its circles are dropped, is symmetric
under the flip. -/
theorem flip_discardCircles {C : Set (ℝ × ℝ)} (h : flip C = C) :
    flip (discardCircles C) = discardCircles C := by
  have hc : Continuous fun x : ℝ × ℝ => (x.1, 1 - x.2) := by fun_prop
  have key : flip (discardCircles C) ⊆ discardCircles C := by
    rintro _ ⟨x, ⟨hx, y, hy, hy'⟩, rfl⟩
    refine ⟨h.subset ⟨x, hx, rfl⟩, _, map_mem_connectedComponentIn hc h.subset hy, ?_⟩
    rcases hy' with h₁ | h₁ <;> simp [h₁]
  refine key.antisymm fun x hx => ⟨(x.1, 1 - x.2), key ⟨x, hx, rfl⟩, by simp⟩

/-- When a flat tangle joins the same marked points as its flip, its strands from bottom to top join
points above each other. -/
theorem eq_of_joins_flip {T T' : FlatTangle n n} (hflip : T'.carrier = flip T.carrier)
    (h : ∀ P ∈ markedPoints n n, ∀ Q ∈ markedPoints n n, P ≠ Q →
      (Q ∈ connectedComponentIn T'.carrier P ↔ Q ∈ connectedComponentIn T.carrier P)) {x y : ℝ}
    (hx : (x, (0 : ℝ)) ∈ markedPoints n n) (hy : (y, (1 : ℝ)) ∈ markedPoints n n)
    (hxy : (y, (1 : ℝ)) ∈ connectedComponentIn T.carrier (x, 0)) : x = y := by
  obtain ⟨p, hp⟩ := T.isFlatTangle
  have hne : (x, (0 : ℝ)) ≠ (y, 1) := fun h => zero_ne_one (congrArg Prod.snd h)
  -- the flip joins the points above the one and below the other
  have h₁ : (y, (0 : ℝ)) ∈ connectedComponentIn T.carrier (x, 1) := by
    have h₂ : flip T'.carrier = T.carrier := by simp [hflip, flip, image_image]
    have hc : Continuous fun x : ℝ × ℝ => (x.1, 1 - x.2) := by fun_prop
    simpa using map_mem_connectedComponentIn hc h₂.subset ((h _ hx _ hy hne).2 hxy)
  have hx' : (x, (1 : ℝ)) ∈ markedPoints n n := by
    obtain ⟨k, ⟨hk, h₂⟩ | ⟨-, h₂⟩⟩ := hx
    · exact ⟨k, Or.inr ⟨hk, Prod.ext (show x = k + 1 from congrArg Prod.fst h₂) rfl⟩⟩
    · exact absurd (congrArg Prod.snd h₂) zero_ne_one
  rw [← hp] at hxy h₁
  obtain ⟨i, hi, hi'⟩ := (p.exists_mem_arc_iff hx).2 hxy
  obtain ⟨j, hj, hj'⟩ := (p.exists_mem_arc_iff hx').2 h₁
  rcases lt_trichotomy x y with h₂ | h₂ | h₂
  · exact absurd (p.lt_of_lt hi hi' hj' hj h₂) h₂.not_gt
  · exact h₂
  · exact absurd (p.lt_of_lt hj' hj hi hi' h₂) h₂.not_gt

/-- **A symmetric representative**: when a flat tangle without circles lies in one component with
its flip, this component contains a flat tangle that is symmetric under the flip. -/
theorem exists_flip_eq {T T' : FlatTangle n n} (hT : HasNoCircles T.carrier)
    (h : T' ∈ connectedComponent T) (hflip : T'.carrier = flip T.carrier) :
    ∃ S ∈ connectedComponent T, S.carrier = flip S.carrier := by
  have hjoin {P : ℝ × ℝ} (hP : P ∈ markedPoints n n) {Q : ℝ × ℝ} (hQ : Q ∈ markedPoints n n)
      (hPQ : P ≠ Q) := mem_connectedComponentIn_iff_of_mem_connectedComponent hP hQ hPQ h
  -- the composition with the flip, without its circles
  let C := comp T'.carrier T.carrier
  let S : FlatTangle n n := ⟨discardCircles C,
    isFlatTangle_sep_boundary (isFlatTangle_comp T'.isFlatTangle T.isFlatTangle)⟩
  have hC : flip C = C := by
    simp only [C, comp, flip, hflip, image_union, image_image]
    rw [union_comm]
    congr 2 <;> funext x <;> exact Prod.ext rfl (by ring)
  refine ⟨S, mem_connectedComponent_of_joins hT (sep_sep_boundary C) fun P hP Q hQ hPQ =>
    joins_iff_of_imp (fun P hP Q hQ hPQ h₁ => ?_) hP hQ hPQ, (flip_discardCircles hC).symm⟩
  -- the two halves of the composition
  have hlow {P Q : ℝ × ℝ} (h : Q ∈ connectedComponentIn T.carrier P) :
      (Q.1, Q.2 / 2) ∈ connectedComponentIn C (P.1, P.2 / 2) :=
    map_mem_connectedComponentIn (f := fun x : ℝ × ℝ => (x.1, x.2 / 2)) (by fun_prop)
      subset_union_left h
  have hup {P Q : ℝ × ℝ} (h : Q ∈ connectedComponentIn T'.carrier P) :
      (Q.1, (Q.2 + 1) / 2) ∈ connectedComponentIn C (P.1, (P.2 + 1) / 2) :=
    map_mem_connectedComponentIn (f := fun x : ℝ × ℝ => (x.1, (x.2 + 1) / 2)) (by fun_prop)
      subset_union_right h
  have hthrough {x y : ℝ} (hx : (x, (0 : ℝ)) ∈ markedPoints n n)
      (hy : (y, (1 : ℝ)) ∈ markedPoints n n)
      (h₁ : (y, (1 : ℝ)) ∈ connectedComponentIn T.carrier (x, 0)) :
      (y, (1 : ℝ)) ∈ connectedComponentIn C (x, 0) := by
    obtain rfl := eq_of_joins_flip hflip (fun P hP Q hQ => hjoin hP hQ) hx hy h₁
    have h₂ := hlow h₁
    have h₃ := hup ((hjoin hx hy fun h => zero_ne_one (congrArg Prod.snd h)).2 h₁)
    norm_num at h₂ h₃
    rwa [connectedComponentIn_eq h₂]
  have h₂ : Q ∈ connectedComponentIn C P := by
    rcases P with ⟨x, u⟩
    rcases Q with ⟨y, v⟩
    obtain rfl | rfl : u = 0 ∨ u = 1 := snd_eq_of_mem_markedPoints hP <;>
      obtain rfl | rfl : v = 0 ∨ v = 1 := snd_eq_of_mem_markedPoints hQ
    · simpa using hlow h₁
    · exact hthrough hP hQ h₁
    · have h₂ := hthrough hQ hP (connectedComponentIn_eq h₁ ▸ mem_connectedComponentIn
        (connectedComponentIn_nonempty_iff.1 ⟨_, h₁⟩))
      rw [← connectedComponentIn_eq h₂]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h₂⟩)
    · simpa using hup ((hjoin hP hQ hPQ).2 h₁)
  show Q ∈ connectedComponentIn (discardCircles C) P
  have h₃ : P ∈ C := connectedComponentIn_nonempty_iff.1 ⟨_, h₂⟩
  exact (connectedComponentIn_sep_boundary C ⟨h₃, P, mem_connectedComponentIn h₃,
    snd_eq_of_mem_markedPoints hP⟩).symm.subset h₂

end FlatTangle
