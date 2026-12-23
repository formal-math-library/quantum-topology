/-
A fibred submanifold and squares inside it are made normal against a disc system together.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Normal
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Crossings
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Stretch
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Normal fibred position

When bands can be made normal, so can a fibred submanifold with product discs inside it: the
annuli of the frontier and the discs are made normal, which makes the submanifold a product in
thin slabs, and a stretch along the lines of the slabs makes it one in the whole closed slabs.
Between two consecutive crossings each annulus then gives a square between two different sides.

## Main results

* `SkeinStructure.Guts.exists_keepsSet_isNormalFibred_of_normalisation`.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The stretch keeps normal squares normal. -/
theorem IsNormalSquare.stretch_comp {η : ℝ} (hη : 0 < η) (hη1 : η < 1) (e : X ≃ₜ X)
    (he : ∀ i z t, e (D.slab i (z, t)) = D.slab i (z, stretch η 1 t))
    (hout : ∀ x, (∀ i, x ∉ range (D.slab i)) → e x = x) {c : C(I × I, X)}
    (hc : IsNormalSquare D c) : IsNormalSquare D ((e : C(X, X)).comp c) := by
  obtain ⟨T, hT, h0, h1, ⟨hmid, hcross⟩, hword⟩ := hc
  obtain ⟨hr, hm, hh⟩ := DiscSystem.mem_iff_of_stretch hη hη1 e he hout
  refine ⟨T, hT, h0, h1, ⟨fun p => (hm _).trans (hmid p), fun z hz => ?_⟩, fun u v δ hδ => ?_⟩
  · obtain ⟨i, q, sgn, ε, hsgn, hε, hne, hq⟩ := hcross z hz
    refine ⟨i, q, sgn, min ε (η / 2), hsgn, lt_min hε (half_pos hη), hne, fun t ht s => ?_⟩
    show e (c _) = _
    rw [hq t (ht.trans (min_le_left _ _)) s, he, stretch_eq_self hη ?_]
    rw [abs_mul, show |sgn| = 1 by rcases hsgn with e | e <;> simp [e], one_mul]
    exact ht.trans (min_le_right _ _)
  · let δ₀ : Path (e.symm u) (e.symm v) := δ.map e.symm.continuous
    have h := hword _ _ δ₀ fun t => by simp [δ₀, hδ]
    rw [← DiscSystem.word_map e hr hm hh] at h
    convert h using 3
    have key : ∀ {u' v' : X} (δ' : Path u' v'), u' = u → v' = v → (∀ t, δ' t = δ t) →
        D.word δ' = D.word δ := by
      rintro u' v' δ' rfl rfl h'
      exact congrArg _ (Path.ext (funext h'))
    exact (key _ (e.apply_symm_apply u) (e.apply_symm_apply v) fun t => by simp [δ₀]).symm

/-- **Normal fibred position from normal position of bands.**  If every family of bands whose
vertical sides run across the annuli can be made normal, then a fibred submanifold and product
discs inside it can be made normal together. -/
theorem exists_keepsSet_isNormalFibred_of_normalisation (hX : IsPared P) (D : DiscSystem P m)
    (hB : ∀ {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)},
      IsBandFamily P a q →
      (∀ j, ∀ e : I, e = 0 ∨ e = 1 →
        ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1))) →
      ∃ (h : I → X ≃ₜ X) (a' : Fin k → C(Circle × I, X)) (q' : Fin l → C(I × I, X)),
        KeepsSet P h ∧ IsBandFamily P a' q' ∧
        (∀ i, range (a' i) = h 1 '' range (a i) ∧ IsNormalAnnulus D (a' i)) ∧
        ∀ j, range (q' j) = h 1 '' range (q j) ∧ IsNormalSquare D (q' j))
    {C : Set X} (hC : Manifold3.IsFibredSubmanifold P C) {l : ℕ} (q : Fin l → C(I × I, X))
    (hq : IsBandFamily P (fun i : Fin 0 => i.elim0) q)
    (hqA : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1)))
    (hqC : ∀ j, range (q j) ⊆ interior C) :
    ∃ (h : I → X ≃ₜ X) (q' : Fin l → C(I × I, X)), KeepsSet P h ∧
      IsBandFamily P (fun i : Fin 0 => i.elim0) q' ∧ D.IsNormalFibred (h 1 '' C) ∧
      ∀ j, range (q' j) = h 1 '' range (q j) ∧ IsNormalSquare D (q' j) := by
  classical
  have := hX.compactSpace
  obtain ⟨k, a, H, hfr⟩ := exists_isBandFamily_frontier hX.subset_boundary hC hq hqC
  obtain ⟨h₁, a₁, q₁, hh₁, H₁, ha₁, hq₁⟩ := hB H hqA
  have hfr₁ : frontier (h₁ 1 '' C) = ⋃ i, range (a₁ i) := by
    simp [← (h₁ 1).image_frontier, ← hfr, image_iUnion, fun i => (ha₁ i).1]
  set C₁ := h₁ 1 '' C with hC₁
  have hC₁f : Manifold3.IsFibredSubmanifold P C₁ :=
    isFibredSubmanifold_image (h₁ 1) (hh₁.2.2 1) hC
  -- a common width
  choose η₀ hK₀ using fun i => (ha₁ i).2.exists_crossingData
  obtain ⟨η, ⟨hη1, hηle⟩, hη⟩ : ∃ η, ((η : ℝ) < 1 ∧ ∀ i, η ≤ η₀ i) ∧ 0 < η := by
    refine ((Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    refine (eventually_lt_nhds one_pos).and (Filter.eventually_all.2 fun i => ?_)
    exact eventually_le_nhds (hK₀ i).some.width_pos
  let K := fun i => (hK₀ i).some.shrink hη (hηle i)
  let Idx : Type := Σ i, (K i).times
  have : ∀ i, Finite (K i).times := fun i => (K i).finite.to_subtype
  let disc : Idx → Fin m := fun v => (K v.1).disc v.2
  let chord : Idx → C(I, closedBall (0 : ℂ) 1) := fun v => (K v.1).chord v.2
  have hF : ∀ i z (t : ℝ), |t| ≤ η →
      (D.slab i (z, t) ∈ frontier C₁ ↔ ∃ v : Idx, disc v = i ∧ z ∈ range (chord v)) := by
    intro i z t ht
    rw [hfr₁, mem_iUnion]
    refine ⟨fun ⟨j, p, hp⟩ => ?_, ?_⟩
    · obtain ⟨w, hw, hz, -⟩ := (K j).eq_of_slab i z t ht p hp
      exact ⟨⟨j, w⟩, hw, p.2, hz⟩
    · rintro ⟨⟨j, w⟩, rfl, s, rfl⟩
      refine ⟨j, (w * Circle.exp ((K j).sign w * t), s), ?_⟩
      rw [(K j).eq_slab w _ ?_ s, ← mul_assoc]
      · rcases (K j).sign_eq w with e | e <;> simp [e, disc, chord]
      · rcases (K j).sign_eq w with e | e <;> simp [e, ht]
  have hseg : ∀ i z (t : ℝ), |t| ≤ η → (D.slab i (z, t) ∈ C₁ ↔ D.slab i (z, 0) ∈ C₁) := by
    intro i z t ht
    by_cases hz : ∃ v : Idx, disc v = i ∧ z ∈ range (chord v)
    · exact iff_of_true (hC₁f.1.frontier_subset ((hF i z t ht).2 hz))
        (hC₁f.1.frontier_subset ((hF i z 0 (by simpa using hη.le)).2 hz))
    let S : Set X := (fun u => D.slab i (z, u)) '' Icc (-η) η
    have hS : IsPreconnected S := isPreconnected_Icc.image _
      ((D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)).continuousOn
    have hsub : S ⊆ interior C₁ ∪ C₁ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      by_cases hm : D.slab i (z, u) ∈ C₁
      · refine Or.inl (by_contra fun hi => hz ?_)
        exact (hF i z u (abs_le.2 hu)).1 ⟨subset_closure hm, hi⟩
      · exact Or.inr hm
    have hmem : ∀ u, |u| ≤ η → D.slab i (z, u) ∈ S := fun u hu => ⟨u, abs_le.1 hu, rfl⟩
    rcases hS.subset_or_subset isOpen_interior hC₁f.1.isOpen_compl
      (disjoint_left.2 fun x hx hx' => hx' (interior_subset hx)) hsub with h | h
    · exact iff_of_true (interior_subset (h (hmem t ht)))
        (interior_subset (h (hmem 0 (by simpa using hη.le))))
    · exact iff_of_false (h (hmem t ht)) (h (hmem 0 (by simpa using hη.le)))
  -- the stretch
  obtain ⟨h₂, hh₂, he, hout⟩ := D.exists_stretch hη hη1
  set e := h₂ 1 with he'
  have hφ : StrictMono (stretch η 1) := strictMono_stretch hη hη1 (by simp)
  have hφ0 : stretch η 1 0 = 0 := stretch_eq_self hη (by simp; linarith)
  have hfix : ∀ i z, e (D.slab i (z, 0)) = D.slab i (z, 0) := fun i z => by rw [he, hφ0]
  have heP : ∀ x, e x ∈ P ↔ x ∈ P := fun x => by
    conv_lhs => rw [← hh₂.2.2 1]
    exact e.injective.mem_set_image
  have htr : ∀ i, D.middleTrace (frontier (e '' C₁)) i =
      ⋃ v : {v : Idx // disc v = i}, range (chord v) := fun i => by
    ext z
    rw [DiscSystem.middleTrace, mem_ofPred_eq, ← e.image_frontier, ← hfix i z,
      e.injective.mem_set_image, hF i z 0 (by simpa using hη.le), mem_iUnion]
    exact ⟨fun ⟨v, hv, hz⟩ => ⟨⟨v, hv⟩, hz⟩, fun ⟨⟨v, hv⟩, hz⟩ => ⟨v, hv, hz⟩⟩
  have hcomp : ∀ i (v : {v : Idx // disc v = i}), ∀ z ∈ range (chord v),
      connectedComponentIn (D.middleTrace (frontier (e '' C₁)) i) z = range (chord v) := by
    intro i v z hz
    rw [htr i]
    refine connectedComponentIn_iUnion_eq_of_pairwise_disjoint
      (K := fun v : {v : Idx // disc v = i} => range (chord v))
      (fun v => isConnected_range (chord v).continuous)
      (fun v => (isCompact_range (chord v).continuous).isClosed) ?_ hz
    rintro ⟨⟨j, w⟩, hv⟩ ⟨⟨j', w'⟩, hv'⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
    have h : a₁ j' (w', s') = a₁ j (w, s) := by
      rw [← (K j).slab_chord w s, ← (K j').slab_chord w' s',
        show (K j).disc w = i from hv, show (K j').disc w' = i from hv']
      exact congrArg (fun z => D.slab i (z, (0 : ℝ))) hs'
    obtain rfl : j' = j := by
      by_contra hjj
      exact disjoint_left.1 (H₁.disjoint (i := Sum.inl j') (j := Sum.inl j) (by simpa using hjj))
        ⟨_, h⟩ (mem_range_self _)
    obtain rfl : w' = w := Subtype.ext (congrArg Prod.fst ((H₁.annulus j').1.injective h))
    exact hne rfl
  -- the squares of the annuli
  have hne : ∀ j, (K j).times.Nonempty := by
    intro j
    by_contra! hT
    have hcut : range ((e : C(X, X)).comp (a₁ j)) ⊆ D.cut := by
      rintro _ ⟨p, rfl⟩ i ⟨⟨z, t⟩, ht, hp⟩
      obtain ⟨u, rfl⟩ := surjective_stretch hη hη1 1 t
      obtain ⟨w, -⟩ := (K j).eq_of_slab i z u ((abs_stretch_lt_one_iff hη hη1).1 (abs_lt.2 ht)).le p
        (e.injective ((he i z u).trans hp).symm)
      exact absurd w.2 (by simp [hT])
    set x₀ := (e : C(X, X)).comp (a₁ j) (1, 0)
    obtain ⟨φ⟩ := D.nonempty_homeomorph_ball x₀ (hcut (mem_range_self _))
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    have : ContractibleSpace ↥(connectedComponentIn D.cut x₀) :=
      φ.toHomotopyEquiv.contractibleSpace
    refine not_range_subset_of_simplyConnected (B := connectedComponentIn D.cut x₀)
      (e.isEmbedding.comp (H₁.annulus j).1) ?_ ((isPreconnected_range
        ((e : C(X, X)).comp (a₁ j)).continuous).subset_connectedComponentIn (mem_range_self _) hcut)
    obtain ⟨-, -, -, -, hinj, -⟩ := isEssentialAnnulus_image e (hh₂.2.2 1) (H₁.annulus j).2.1
    rw [← range_comp] at hinj
    exact hinj
  choose θ hθ hθT hθn using fun v : Idx =>
    (K v.1).exists_first ⟨v.2, v.2.2⟩ (v.2 : Circle) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)
  simp only [one_mul] at hθT hθn
  have hθ0 : ∀ v, 0 < θ v := fun v => (hθ v).1
  have hθ2 : ∀ v, θ v ≤ 2 * π := fun v => (hθ v).2
  have hgap : ∀ v : Idx, 2 * η < θ v := fun v =>
    (K v.1).two_mul_width_lt (H₁.annulus v.1).1 v.2 (hθT v) (hθ0 v)
  let sq : Idx → C(I × I, X) := fun v => (e : C(X, X)).comp ((a₁ v.1).comp
    ⟨fun p => ((v.2 : Circle) * Circle.exp (η + (p.1 : ℝ) * (θ v - 2 * η)), p.2), by fun_prop⟩)
  -- an open thin slab beside a crossing is exactly what leaves the cut
  have hout' : ∀ j p, e (a₁ j p) ∈ D.cut ↔
      ∀ (w : (K j).times) (t : ℝ), |t| < η → p.1 ≠ (w : Circle) * Circle.exp t := by
    intro j p
    refine ⟨fun h w t ht hp => ?_, fun h => ?_⟩
    · refine h ((K j).disc w) ⟨((K j).chord w p.2, stretch η 1 ((K j).sign w * t)), ?_, ?_⟩
      · refine abs_lt.1 ((abs_stretch_lt_one_iff hη hη1).2 ?_)
        rcases (K j).sign_eq w with e | e <;> simp [e, ht]
      · rw [← he, ← (K j).eq_slab w t ht.le, ← hp, Prod.mk.eta]
    · rintro i ⟨⟨z, t⟩, ht, hp⟩
      obtain ⟨u, rfl⟩ := surjective_stretch hη hη1 1 t
      have hu : |u| < η := (abs_stretch_lt_one_iff hη hη1).1 (abs_lt.2 ht)
      obtain ⟨w, -, -, hw⟩ := (K j).eq_of_slab i z u hu.le p
        (e.injective ((he i z u).trans hp).symm)
      refine h w _ ?_ hw
      rcases (K j).sign_eq w with e | e <;> simp [e, hu]
  -- a point well inside the gap after one crossing is so after no other
  have huniq : ∀ {j} (w w' : (K j).times) (u u' : ℝ), u ∈ Ioo 0 (θ ⟨j, w⟩) →
      u' ∈ Ioo 0 (θ ⟨j, w'⟩) → (w : Circle) * Circle.exp u = w' * Circle.exp u' → u ≤ u' →
      w = w' ∧ u = u' := by
    intro j w w' u u' hu hu' h huu
    have h' : (w : Circle) = w' * Circle.exp (u' - u) := by
      rw [sub_eq_add_neg, Circle.exp_add, ← mul_assoc, ← h, mul_assoc, ← Circle.exp_add]
      simp
    rcases huu.eq_or_lt with rfl | hlt
    · exact ⟨Subtype.ext (mul_right_cancel h), rfl⟩
    · exact absurd (h' ▸ w.2 : (w' : Circle) * Circle.exp (u' - u) ∈ (K j).times)
        (hθn ⟨j, w'⟩ _ ⟨by linarith, by linarith [hu.1, hu'.2]⟩)
  have hin : ∀ (v : Idx) (r : I), η + (r : ℝ) * (θ v - 2 * η) ∈ Icc η (θ v - η) := fun v r => by
    constructor <;> nlinarith [r.2.1, r.2.2, hgap v]
  have hin' : ∀ (v : Idx) (r : I), η + (r : ℝ) * (θ v - 2 * η) ∈ Ioo 0 (θ v) := fun v r =>
    ⟨by linarith [(hin v r).1], by linarith [(hin v r).2]⟩
  have hsqinj : ∀ v, Function.Injective (sq v) := by
    intro v p p' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((H₁.annulus v.1).1.injective (e.injective h))
    refine Prod.ext (Subtype.ext ?_) h2
    have hne' : θ v - 2 * η ≠ 0 := by linarith [hgap v]
    rcases le_total (η + (p.1 : ℝ) * (θ v - 2 * η)) (η + (p'.1 : ℝ) * (θ v - 2 * η)) with hle | hle
    · exact mul_right_cancel₀ hne' (by linarith [(huniq v.2 v.2 _ _ (hin' v _) (hin' v _) h1 hle).2])
    · exact mul_right_cancel₀ hne'
        (by linarith [(huniq v.2 v.2 _ _ (hin' v _) (hin' v _) h1.symm hle).2])
  have hcov : frontier (e '' C₁) ∩ D.cut = ⋃ v, range (sq v) := by
    rw [← e.image_frontier, hfr₁]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨w, θ', u, hθ', hθ'2, hw', hnone, hu, hu', hp⟩ :=
        (K j).exists_between (hne j) ((hout' j p).1 hx)
      have hθ'' : θ' = θ ⟨j, w⟩ := by
        rcases lt_trichotomy θ' (θ ⟨j, w⟩) with h | h | h
        · exact absurd hw' (hθn ⟨j, w⟩ _ ⟨hθ', h⟩)
        · exact h
        · exact absurd (hθT ⟨j, w⟩) (hnone _ ⟨hθ0 _, h⟩)
      subst hθ''
      have hd : 0 < θ ⟨j, w⟩ - 2 * η := by linarith [hgap ⟨j, w⟩]
      refine mem_iUnion.2 ⟨⟨j, w⟩, (⟨(u - η) / (θ ⟨j, w⟩ - 2 * η),
        div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, p.2), ?_⟩
      simp [sq, div_mul_cancel₀ _ hd.ne', ← hp]
    · intro hx
      obtain ⟨⟨j, w⟩, p, rfl⟩ := mem_iUnion.1 hx
      refine ⟨mem_image_of_mem _ (mem_iUnion.2 ⟨j, mem_range_self _⟩), (hout' j _).2 ?_⟩
      intro w' t ht h
      change (w : Circle) * Circle.exp (η + (p.1 : ℝ) * (θ ⟨j, w⟩ - 2 * η)) = _ at h
      set u := η + (p.1 : ℝ) * (θ ⟨j, w⟩ - 2 * η)
      obtain ⟨hu₁, hu₂⟩ := hin ⟨j, w⟩ p.1
      obtain ⟨ht₁, ht₂⟩ := abs_lt.1 ht
      refine hθn ⟨j, w⟩ (u - t) ⟨by linarith, by linarith⟩ ?_
      rw [sub_eq_add_neg, Circle.exp_add, ← mul_assoc, h, mul_assoc, ← Circle.exp_add]
      simp
  refine ⟨fun t => (h₁ t).trans (h₂ t), fun j => (e : C(X, X)).comp (q₁ j), hh₁.trans hh₂,
    ⟨fun i => i.elim0, (H₁.map hh₂ 1).square, (H₁.map hh₂ 1).corner, fun i j hne => by
      rcases i with i | i <;> rcases j with j | j
      exacts [i.elim0, i.elim0, j.elim0,
        (H₁.map hh₂ 1).disjoint (i := Sum.inr i) (j := Sum.inr j) fun h => hne (by simpa using h)]⟩, ?_,
    fun j => ⟨?_, (hq₁ j).2.stretch_comp hη hη1 e he hout⟩⟩
  swap
  · rw [ContinuousMap.coe_comp, range_comp, (hq₁ j).1, ← image_comp]
    rfl
  rw [show ((h₁ 1).trans (h₂ 1)) '' C = e '' C₁ by rw [hC₁, ← image_comp]; rfl]
  refine ⟨isFibredSubmanifold_image e (hh₂.2.2 1) hC₁f, fun i z t ht => ?_, fun i => ?_,
    fun i z hz => ?_, fun x hx => ?_⟩
  · obtain ⟨u, rfl⟩ := surjective_stretch hη hη1 1 t
    rw [← he, e.injective.mem_set_image, hseg i z u ((abs_stretch_le_one_iff hη hη1).1 ht)]
    conv_rhs => rw [← hfix, e.injective.mem_set_image]
  · refine (Set.finite_range fun v : {v : Idx // disc v = i} => range (chord v)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' := hz
    rw [htr i] at hz'
    obtain ⟨v, hv⟩ := mem_iUnion.1 hz'
    exact ⟨v, (hcomp i v z hv).symm⟩
  · have hz' := hz
    rw [htr i] at hz'
    obtain ⟨⟨⟨j, w⟩, hdj⟩, hv⟩ := mem_iUnion.1 hz'
    change (K j).disc w = i at hdj
    subst hdj
    have hb : ∀ s, ‖((K j).chord w s : ℂ)‖ = 1 → s = 0 ∨ s = 1 := fun s hs => by
      have h := (D.slab_mem_boundary_iff ((K j).disc w) ((K j).chord w s, 0)).2 hs
      rw [(K j).slab_chord] at h
      exact ((H₁.annulus j).2.2 (_, s)).1
        (inter_boundary_subset_of_isEssentialAnnulus (H₁.annulus j).2.1 ⟨mem_range_self _, h⟩)
    have hedge : ∀ s, s = 0 ∨ s = 1 → (K j).chord w s ∈ D.edges ((K j).disc w) := fun s hs =>
      (D.slab_mem_iff ((K j).disc w) ((K j).chord w s, 0)).1
        ((K j).slab_chord w s ▸ ((H₁.annulus j).2.2 (_, s)).2 hs)
    exact ⟨(K j).chord w, (K j).isEmbedding_chord (H₁.annulus j).1 w,
      (hcomp _ ⟨⟨j, w⟩, rfl⟩ z hv).symm, hedge 0 (Or.inl rfl), hedge 1 (Or.inr rfl),
      (K j).notMem_component w, hb⟩
  · rw [hcov] at hx ⊢
    obtain ⟨⟨j, w⟩, hv⟩ := mem_iUnion.1 hx
    set w' : (K j).times := ⟨_, hθT ⟨j, w⟩⟩
    have hσ : ∀ v : (K j).times, stretch η 1 ((K j).sign v * η) = (K j).sign v ∧
        stretch η 1 ((K j).sign v * -η) = -(K j).sign v ∧
        DiscSystem.height (decide ((K j).sign v = 1)) = (K j).sign v ∧
        DiscSystem.height (!decide ((K j).sign v = 1)) = -(K j).sign v := fun v => by
      obtain ⟨hp, hn⟩ := stretch_width hη hη1
      rcases (K j).sign_eq v with e | e <;> norm_num [e, DiscSystem.height, hp, hn]
    refine ⟨sq ⟨j, w⟩, ((K j).disc w, decide ((K j).sign w = 1)),
      ((K j).disc w', !decide ((K j).sign w' = 1)),
      (K j).side_ne w (hθT ⟨j, w⟩) (hθ0 _) (hθ2 _) (hθn _),
      ((sq ⟨j, w⟩).continuous.isClosedEmbedding (hsqinj _)).isEmbedding, ?_,
      fun s => ⟨(K j).chord w s, ?_⟩, fun s => ⟨(K j).chord w' s, ?_⟩,
      fun p => (heP _).trans ((H₁.annulus j).2.2 _)⟩
    · refine (connectedComponentIn_iUnion_eq_of_pairwise_disjoint (K := fun v => range (sq v))
        (fun v => isConnected_range (sq v).continuous)
        (fun v => (isCompact_range (sq v).continuous).isClosed) ?_ hv).symm
      rintro ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ hne'
      refine disjoint_left.2 ?_
      rintro _ ⟨p₁, rfl⟩ ⟨p₂, hp⟩
      have h := e.injective hp
      obtain rfl : i₂ = i₁ := by
        by_contra hii
        exact disjoint_left.1 (H₁.disjoint (i := Sum.inl i₂) (j := Sum.inl i₁) (by simpa using hii))
          ⟨_, h⟩ (mem_range_self _)
      have h' := congrArg Prod.fst ((H₁.annulus i₂).1.injective h)
      refine hne' ?_
      rcases le_total (η + (p₁.1 : ℝ) * (θ ⟨i₂, w₁⟩ - 2 * η))
        (η + (p₂.1 : ℝ) * (θ ⟨i₂, w₂⟩ - 2 * η)) with hle | hle
      · rw [(huniq w₁ w₂ _ _ (hin' _ _) (hin' _ _) h'.symm hle).1]
      · rw [(huniq w₂ w₁ _ _ (hin' _ _) (hin' _ _) h' hle).1]
    · show D.side ((K j).disc w) (decide ((K j).sign w = 1)) _ = sq ⟨j, w⟩ (0, s)
      simp only [sq, DiscSystem.side, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, Icc.coe_zero, zero_mul, add_zero]
      rw [(K j).eq_slab w η (abs_of_pos hη).le s, he, (hσ w).1, (hσ w).2.2.1]
    · show D.side ((K j).disc w') (!decide ((K j).sign w' = 1)) _ = sq ⟨j, w⟩ (1, s)
      simp only [sq, DiscSystem.side, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, Icc.coe_one, one_mul]
      rw [show (w : Circle) * Circle.exp (η + (θ ⟨j, w⟩ - 2 * η)) =
          w' * Circle.exp (-η) by simp only [w', mul_assoc, ← Circle.exp_add]; ring_nf,
        (K j).eq_slab w' (-η) (by rw [abs_neg, abs_of_pos hη]) s, he, (hσ w').2.1,
        (hσ w').2.2.2]

end SkeinStructure.Guts

end
