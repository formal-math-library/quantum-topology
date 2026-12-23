/-
The strips in which a straight band crosses the slabs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Basic
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalReparam.Fibres
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# The strips of a straight band

A band of a straight set all whose meetings with the middle discs reach both its horizontal
sides meets them in spanning arcs, and in thin slabs about them in disjoint rectangles across it.
Their widths can be chosen so that in the middle they have any given speed.

## Main results

* `SkeinStructure.Guts.DiscSystem.IsStraight.exists_strips`.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- A point of a slab lies on the middle discs at height zero only. -/
theorem slab_mem_middle_iff {i : Fin m} {z : closedBall (0 : ℂ) 1} {t : ℝ} :
    D.slab i (z, t) ∈ D.middle ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, _, h, rfl⟩⟩
  obtain ⟨j, ⟨w, r⟩, hr, hw⟩ := mem_iUnion.1 h
  obtain rfl : j = i := by_contra fun hne =>
    disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, hw.symm⟩
  obtain rfl : r = 0 := hr
  exact (congrArg Prod.snd ((D.isOpenEmbedding_slab j).injective hw)).symm

/-- Points of slabs are equal only in one slab with one pair of coordinates. -/
theorem eq_of_slab_eq {i j : Fin m} {p q : closedBall (0 : ℂ) 1 × ℝ}
    (h : D.slab i p = D.slab j q) : i = j ∧ p = q := by
  obtain rfl : i = j := by_contra fun hne =>
    disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
  exact ⟨rfl, (D.isOpenEmbedding_slab i).injective h⟩

/-- A connected part of a union of a compact set and a closed one apart from it that meets the
first lies in it. -/
private theorem subset_range_of_meets [T2Space X] {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {f : C(Y, X)} {R T S : Set X} (hR : IsClosed R) (hd : Disjoint (range f) R)
    (hcov : T ⊆ range f ∪ R) (hS : IsPreconnected S) (hST : S ⊆ T)
    (hne : (S ∩ range f).Nonempty) : S ⊆ range f := by
  intro x hx
  by_contra hxf
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hS _ _
    (isCompact_range f.continuous).isClosed hR (hST.trans hcov) hne
    ⟨x, hx, (hcov (hST hx)).resolve_left hxf⟩
  exact disjoint_left.1 hd hy hy'

variable [T2Space X] {T : Set X} {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

omit [T2Space Z] in
/-- The arcs in which a band of a straight set meets the middle discs, oriented from its lower
side. -/
private theorem IsStraight.exists_spanning (hS : D.IsStraight T) (f : C(Z × I, X))
    (hf : IsEmbedding f) {R : Set X} (hR : IsClosed R) (hd : Disjoint (range f) R)
    (hsub : range f ⊆ T) (hcov : T ⊆ range f ∪ R) (hP : ∀ p, f p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hbd : ∀ p, f p ∈ D.middle → f p ∈ TopManifold.boundary 3 X → p.2 = 0 ∨ p.2 = 1)
    (hspan : ∀ p, f p ∈ D.middle → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p' ∈ connectedComponentIn (f ⁻¹' D.middle) p, p'.2 = e) :
    ∃ (n : ℕ) (d : Fin n → Fin m) (c : Fin n → C(I, closedBall (0 : ℂ) 1))
      (v : Fin n → I → Z × I),
      (∀ w, IsEmbedding (c w) ∧ (∀ u, ‖(c w u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1) ∧
        c w 0 ∈ D.edges (d w) ∧ c w 1 ∈ D.edges (d w)) ∧
      (∀ w u, f (v w u) = D.slab (d w) (c w u, 0)) ∧
      (∀ w, (v w 0).2 = 0 ∧ (v w 1).2 = 1) ∧
      (∀ w w' u u', d w = d w' → c w u = c w' u' → w = w' ∧ u = u') ∧
      ∀ p, f p ∈ D.middle → ∃ w u, v w u = p := by
  classical
  choose a b α γ hαe hγe hαd hγd hαγ hαr hγr hset using hS.arcs
  -- the pieces of the meetings
  let Idx : Type := Σ i : Fin m, Fin (a i) ⊕ Fin (b i)
  let K : Idx → Set X := fun j => D.slab j.1 '' ((fun z => (z, (0 : ℝ))) ''
    Sum.elim (fun k => range (α j.1 k)) (fun k => range (γ j.1 k)) j.2)
  have hKc : ∀ j, IsClosed (K j) := by
    rintro ⟨i, k | k⟩ <;>
      exact (((isCompact_range (map_continuous _)).image (by fun_prop)).image
        (D.isOpenEmbedding_slab i).continuous).isClosed
  have hmemK : ∀ {i z} {j : Idx}, D.slab i (z, 0) ∈ K j → ∃ k, j = ⟨i, k⟩ ∧
      z ∈ Sum.elim (fun k => range (α i k)) (fun k => range (γ i k)) k := by
    rintro i z ⟨i', k⟩ ⟨_, ⟨z', hz', rfl⟩, he⟩
    obtain ⟨rfl, he'⟩ := eq_of_slab_eq he
    obtain rfl : z' = z := congrArg Prod.fst he'
    exact ⟨k, rfl, hz'⟩
  have hKd : Pairwise (Function.onFun Disjoint K) := by
    intro j j' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ h'
    obtain ⟨k', rfl, hz'⟩ := hmemK h'
    obtain ⟨i, k⟩ := j
    dsimp only at hz
    cases k <;> cases k' <;> simp only [Sum.elim_inl, Sum.elim_inr] at hz hz'
    · exact disjoint_left.1 (hαd i fun e => hne (by rw [e])) hz hz'
    · exact disjoint_left.1 (hαγ i _ _) hz hz'
    · exact disjoint_left.1 (hαγ i _ _) hz' hz
    · exact disjoint_left.1 (hγd i fun e => hne (by rw [e])) hz hz'
  have hpiece : ∀ x ∈ T ∩ D.middle, ∃ j, x ∈ K j := by
    rintro x ⟨hx, hm⟩
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hm
    obtain rfl : t = 0 := ht
    have hz : z ∈ {z | D.slab i (z, 0) ∈ T} := hx
    rw [hset i] at hz
    rcases hz with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exacts [⟨⟨i, .inl k⟩, _, ⟨z, hk, rfl⟩, rfl⟩, ⟨⟨i, .inr k⟩, _, ⟨z, hk, rfl⟩, rfl⟩]
  -- the meetings of the band reach both sides within one piece
  have hreach : ∀ p j, f p ∈ D.middle → f p ∈ K j → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p', f p' ∈ K j ∧ p'.2 = e := by
    intro p j hp hpj e he
    obtain ⟨p', hp', hpe⟩ := hspan p hp e he
    refine ⟨p', ?_, hpe⟩
    have hsub' : f '' connectedComponentIn (f ⁻¹' D.middle) p ⊆ ⋃ j, K j := by
      rintro _ ⟨q, hq, rfl⟩
      exact mem_iUnion.2 (hpiece _ ⟨hsub (mem_range_self q),
        mem_preimage.1 (connectedComponentIn_subset (f ⁻¹' D.middle) p hq)⟩)
    exact (isPreconnected_connectedComponentIn.image f f.continuous.continuousOn
      ).subset_of_subset_iUnion_of_pairwise_disjoint hKc hKd hsub'
        ⟨_, mem_image_of_mem f (mem_connectedComponentIn hp), hpj⟩ (mem_image_of_mem f hp')
  have hin : ∀ S : Set X, IsPreconnected S → S ⊆ T → (S ∩ range f).Nonempty → S ⊆ range f :=
    fun S => subset_range_of_meets hR hd hcov
  let A : Type := {j : Σ i : Fin m, Fin (a i) // D.slab j.1 (α j.1 j.2 0, 0) ∈ range f}
  have harc : ∀ (i : Fin m) (k : Fin (a i)) (s : I), D.slab i (α i k s, 0) ∈ T := fun i k s =>
    (hset i).ge (Or.inl (mem_iUnion.2 ⟨k, mem_range_self s⟩))
  have hA : ∀ (j : A) (s : I), D.slab j.1.1 (α j.1.1 j.1.2 s, 0) ∈ range f := fun (j : A) s =>
    hin (range fun s => D.slab j.1.1 (α j.1.1 j.1.2 s, 0))
      (isPreconnected_range ((D.isOpenEmbedding_slab _).continuous.comp
        ((map_continuous _).prodMk continuous_const)))
      (by rintro _ ⟨s, rfl⟩; exact harc _ _ s) ⟨_, mem_range_self 0, j.2⟩ (mem_range_self s)
  choose v hv using hA
  have hmid : ∀ j s, f (v j s) ∈ D.middle := fun j s => by
    rw [hv]
    exact slab_mem_middle_iff.2 rfl
  have hside : ∀ j s, (s = 0 ∨ s = 1) ↔ ((v j s).2 = 0 ∨ (v j s).2 = 1) := fun j s => by
    constructor
    · intro hs
      refine hbd _ (hmid j s) ?_
      rw [hv]
      exact (D.slab_mem_boundary_iff _ _).2 ((hαr _ _ s).2 hs)
    · intro h
      have hPm := (hP _).2 h
      rw [hv] at hPm
      exact (hαr _ _ s).1 ((D.slab_mem_iff _ _).1 hPm).1
  have hedge : ∀ (j : A) (s : I), (s = 0 ∨ s = 1) →
      α j.1.1 j.1.2 s ∈ D.edges j.1.1 := fun j s hs => by
    have hPm := (hP _).2 ((hside j s).1 hs)
    rw [hv] at hPm
    exact (D.slab_mem_iff _ _).1 hPm
  have hboth : ∀ j, ((v j 0).2 = 0 ∧ (v j 1).2 = 1) ∨ ((v j 0).2 = 1 ∧ (v j 1).2 = 0) := by
    intro j
    have h : ∀ e : I, (e = 0 ∨ e = 1) → (v j 0).2 = e ∨ (v j 1).2 = e := by
      intro e he
      obtain ⟨p, hp, hpe⟩ := hreach (v j 0) ⟨j.1.1, .inl j.1.2⟩ (hmid j 0)
        ⟨_, ⟨_, mem_range_self 0, rfl⟩, (hv j 0).symm⟩ e he
      obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs⟩ := hp
      obtain rfl : v j s = p := hf.injective ((hv j s).trans hs)
      rcases (hside j s).2 (hpe ▸ he) with rfl | rfl
      exacts [Or.inl hpe, Or.inr hpe]
    rcases h 0 (Or.inl rfl) with h0 | h0 <;> rcases h 1 (Or.inr rfl) with h1 | h1
    · exact absurd (h0.symm.trans h1) zero_ne_one
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h0⟩
    · exact absurd (h0.symm.trans h1) zero_ne_one
  let o : A → C(I, I) := fun j =>
    if (v j 0).2 = 0 then ContinuousMap.id I else ⟨σ, unitInterval.continuous_symm⟩
  have ho : ∀ j, Function.Bijective (o j) ∧ (v j (o j 0)).2 = 0 ∧ (v j (o j 1)).2 = 1 ∧
      ∀ u, (o j u = 0 ∨ o j u = 1) ↔ (u = 0 ∨ u = 1) := fun j => by
    rcases hboth j with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp only [o, if_pos h0]
      exact ⟨Function.bijective_id, h0, h1, fun u => Iff.rfl⟩
    · simp only [o, if_neg (show (v j 0).2 ≠ 0 by rw [h0]; exact one_ne_zero)]
      refine ⟨unitInterval.symm_bijective, by simpa using h1, by simpa using h0, fun u => ?_⟩
      simp [or_comm]
  have : Finite A := Subtype.finite
  have := Fintype.ofFinite A
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨_, fun w => (e w).1.1, fun w => (α (e w).1.1 (e w).1.2).comp (o (e w)),
    fun w u => v (e w) (o (e w) u), fun w => ⟨?_, fun u => ?_, ?_, ?_⟩, fun w u => hv _ _,
    fun w => ⟨(ho _).2.1, (ho _).2.2.1⟩, fun w w' u u' hd' hc' => ?_, fun p hp => ?_⟩
  · exact (hαe _ _).comp ((o (e w)).continuous.isClosedEmbedding (ho _).1.1).isEmbedding
  · exact (hαr _ _ _).trans ((ho _).2.2.2 u)
  · exact hedge _ _ (((ho _).2.2.2 0).2 (Or.inl rfl))
  · exact hedge _ _ (((ho _).2.2.2 1).2 (Or.inr rfl))
  · have key : ∀ (j j' : A) s s', j.1.1 = j'.1.1 →
        (α j.1.1 j.1.2 s : closedBall (0 : ℂ) 1) = α j'.1.1 j'.1.2 s' → j = j' := by
      rintro ⟨⟨i, k⟩, hk⟩ ⟨⟨i', k'⟩, hk'⟩ s s' hi he
      dsimp only at hi he
      subst hi
      obtain rfl : k = k' := by_contra fun hne =>
        disjoint_left.1 (hαd i hne) ⟨s, rfl⟩ ⟨s', he.symm⟩
      rfl
    have hj : e w = e w' := key _ _ _ _ hd' hc'
    obtain rfl := e.injective hj
    exact ⟨rfl, (ho _).1.1 ((hαe _ _).injective hc')⟩
  · obtain ⟨⟨i, k⟩, hj⟩ := hpiece _ ⟨hsub (mem_range_self p), hp⟩
    obtain ⟨p₀, hp₀, hp₀'⟩ := hreach p ⟨i, k⟩ hp hj 0 (Or.inl rfl)
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hp₀
    have hn : ‖(z : ℂ)‖ = 1 := ((D.slab_mem_iff i (z, 0)).1 (hz' ▸ (hP p₀).2 (Or.inl hp₀'))).1
    obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ := hj
    rcases k with k | k
    · obtain ⟨s, rfl⟩ := hy
      have hstart : D.slab i (α i k 0, 0) ∈ range f :=
        hin (range fun s => D.slab i (α i k s, 0))
          (isPreconnected_range ((D.isOpenEmbedding_slab _).continuous.comp
            ((map_continuous _).prodMk continuous_const)))
          (by rintro _ ⟨s, rfl⟩; exact harc _ _ s) ⟨_, mem_range_self s, p, hy'.symm⟩
          (mem_range_self 0)
      let j : A := ⟨⟨i, k⟩, hstart⟩
      obtain ⟨u, hu⟩ := (ho j).1.2 s
      refine ⟨e.symm j, u, hf.injective ?_⟩
      rw [hv, e.apply_symm_apply, hu]
      exact hy'
    · obtain ⟨s, rfl⟩ := hz
      exact absurd hn (hγr i k s).ne

/-- **The strips of a band in thin slabs**, with any given speed in the middle. -/
theorem IsStraight.exists_strips (hS : D.IsStraight T) (f : C(Z × I, X)) (hf : IsEmbedding f)
    {R : Set X} (hR : IsClosed R) (hd : Disjoint (range f) R) (hsub : range f ⊆ T)
    (hcov : T ⊆ range f ∪ R) (hP : ∀ p, f p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (hbd : ∀ p, f p ∈ D.middle → f p ∈ TopManifold.boundary 3 X → p.2 = 0 ∨ p.2 = 1)
    (hspan : ∀ p, f p ∈ D.middle → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p' ∈ connectedComponentIn (f ⁻¹' D.middle) p, p'.2 = e) :
    ∃ (n : ℕ) (d : Fin n → Fin m) (c : Fin n → C(I, closedBall (0 : ℂ) 1)),
      (∀ w, IsEmbedding (c w) ∧ (∀ u, ‖(c w u : ℂ)‖ = 1 ↔ u = 0 ∨ u = 1) ∧
        c w 0 ∈ D.edges (d w) ∧ c w 1 ∈ D.edges (d w) ∧ ∀ u, D.slab (d w) (c w u, 0) ∈ T) ∧
      ∀ Λ : ℝ, 0 < Λ → ∃ (S : Fin n → C(I × I, Z × I)) (δ : ℝ), 0 < δ ∧
        (∀ w, IsEmbedding (S w)) ∧
        Pairwise (fun w w' => Disjoint (range (S w)) (range (S w'))) ∧
        (∀ w p, ((S w p).2 = 0 ↔ p.2 = 0) ∧ ((S w p).2 = 1 ↔ p.2 = 1)) ∧
        (∀ w, IsOpen (S w '' (Ioo 0 1 ×ˢ univ))) ∧
        (∀ w p, ∃ t, f (S w p) = D.slab (d w) (c w p.2, t)) ∧
        (∀ w (x u : I), |(x : ℝ) - 1 / 2| ≤ δ →
          f (S w (x, u)) = D.slab (d w) (c w u, ((x : ℝ) - 1 / 2) / Λ)) ∧
        ∀ p, f p ∈ D.middle ↔ ∃ w, ∃ x u : I, (x : ℝ) = 1 / 2 ∧ S w (x, u) = p := by
  classical
  obtain ⟨n, d, c, v, hc, hv, hv01, hsep, hcover⟩ :=
    hS.exists_spanning f hf hR hd hsub hcov hP hbd hspan
  refine ⟨n, d, c, fun w => ⟨(hc w).1, (hc w).2.1, (hc w).2.2.1, (hc w).2.2.2,
    fun u => hv w u ▸ hsub (mem_range_self _)⟩, fun Λ hΛ => ?_⟩
  obtain ⟨ε, hε, hwidth⟩ := hS.exists_width
  obtain ⟨w₀, hw₀, hw₀ε, hw₀Λ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ r ≤ 1 / (2 * Λ) :=
    ⟨min ε (1 / (2 * Λ)), lt_min hε (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨g, hg, hg0, hg1, hglin⟩ := exists_profile (κ := 1 / (2 * Λ * w₀)) (by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hw₀Λ
    linarith)
  let h : I → ℝ := fun x => w₀ * (2 * (g x : ℝ) - 1)
  have hh : Continuous h := continuous_const.mul
    ((continuous_const.mul (continuous_subtype_val.comp g.continuous)).sub continuous_const)
  have hhb : ∀ x, |h x| ≤ w₀ := fun x => abs_le.2 ⟨by nlinarith [(g x).2.1, (g x).2.2],
    by nlinarith [(g x).2.1, (g x).2.2]⟩
  have hhi : Function.Injective h := fun x y e =>
    hg (Subtype.ext (by linarith [mul_left_cancel₀ hw₀.ne' e]))
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : ∀ x : I, h x = 0 ↔ (x : ℝ) = 1 / 2 := fun x => by
    have h0 : h half = 0 := by
      have := hglin half (by simp [half])
      have e : (g half : ℝ) = 1 / 2 := by rw [this]; simp [half]
      simp [h, e]
    exact ⟨fun e => congrArg Subtype.val (hhi (e.trans h0.symm)),
      fun e => (show x = half from Subtype.ext e) ▸ h0⟩
  have hin : ∀ S : Set X, IsPreconnected S → S ⊆ T → (S ∩ range f).Nonempty → S ⊆ range f :=
    fun S => subset_range_of_meets hR hd hcov
  have hmap : ∀ w, Continuous fun p : I × I => D.slab (d w) (c w p.2, h p.1) := fun w =>
    (D.isOpenEmbedding_slab _).continuous.comp
      (((c w).continuous.comp continuous_snd).prodMk (hh.comp continuous_fst))
  have hr : ∀ w (p : I × I), D.slab (d w) (c w p.2, h p.1) ∈ range f := fun w p => by
    refine hin (range fun p : I × I => D.slab (d w) (c w p.2, h p.1))
      (isPreconnected_range (hmap w)) ?_ ⟨_, mem_range_self (half, 0), v w 0, ?_⟩ (mem_range_self p)
    · rintro _ ⟨p, rfl⟩
      exact (hwidth _ _ _ ((hhb p.1).trans hw₀ε)).2 (hv w p.2 ▸ hsub (mem_range_self _))
    · rw [hv, (hhalf half).2 rfl]
  choose S hS' using hr
  have hSc : ∀ w, Continuous (S w) := fun w =>
    hf.continuous_iff.2 ((hmap w).congr fun p => (hS' w p).symm)
  have hSd : ∀ w w' p p', S w p = S w' p' → w = w' ∧ p = p' := fun w w' p p' e => by
    have he := congrArg f e
    rw [hS', hS'] at he
    obtain ⟨hd', he'⟩ := eq_of_slab_eq he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he'
    obtain ⟨rfl, hu⟩ := hsep w w' _ _ hd' h1
    exact ⟨rfl, Prod.ext (hhi h2) hu⟩
  have hlev : ∀ w p, ((S w p).2 = 0 ∨ (S w p).2 = 1) ↔ (p.2 = 0 ∨ p.2 = 1) := fun w p => by
    rw [← hP, hS', D.slab_mem_iff]
    refine ⟨fun h' => ((hc w).2.1 _).1 h'.1, fun h' => ?_⟩
    rcases h' with e | e <;> rw [e]
    exacts [(hc w).2.2.1, (hc w).2.2.2]
  have hconst : ∀ w (e : I), (e = 0 ∨ e = 1) → ∀ x, (S w (x, e)).2 = (v w e).2 := by
    intro w e he x
    have h0 : S w (half, e) = v w e :=
      hf.injective (by rw [hS', hv, (hhalf half).2 rfl])
    have hpre : IsPreconnected (range fun x => (S w (x, e)).2) :=
      isPreconnected_range (continuous_snd.comp ((hSc w).comp (Continuous.prodMk_left e)))
    have hsub' : (range fun x => (S w (x, e)).2) ⊆ {0} ∪ {1} := by
      rintro _ ⟨x, rfl⟩
      exact (hlev w (x, e)).2 he
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hpre {0} {1} isClosed_singleton
      isClosed_singleton hsub' (by simp)) with hz | hz <;>
      rw [← h0] <;> exact (hz (mem_range_self x)).trans (hz (mem_range_self half)).symm
  have hlev' : ∀ w p, ((S w p).2 = 0 ↔ p.2 = 0) ∧ ((S w p).2 = 1 ↔ p.2 = 1) := by
    rintro w ⟨x, u⟩
    by_cases hu : u = 0 ∨ u = 1
    · rw [hconst w u hu x]
      rcases hu with rfl | rfl
      · simp [(hv01 w).1]
      · simp [(hv01 w).2]
    · have := fun h' => hu ((hlev w (x, u)).1 h')
      rw [not_or] at hu
      simp only [hu.1, hu.2, iff_false]
      exact ⟨fun h' => this (Or.inl h'), fun h' => this (Or.inr h')⟩
  refine ⟨fun w => ⟨S w, hSc w⟩, min (1 / 4) (2 * Λ * w₀ / 4), lt_min (by norm_num) (by positivity),
    fun w => ((hSc w).isClosedEmbedding fun p p' e => (hSd w w p p' e).2).isEmbedding,
    fun w w' hne => disjoint_left.2 ?_, hlev', fun w => ?_, fun w p => ⟨_, hS' w p⟩,
    fun w x u hx => ?_, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · rintro _ ⟨p, rfl⟩ ⟨p', e⟩
    exact hne (hSd _ _ _ _ e).1.symm
  · have key : S w '' (Ioo 0 1 ×ˢ univ) =
        f ⁻¹' (D.slab (d w) '' (univ ×ˢ Ioo (-w₀) w₀)) \ ⋃ w' : {w' // w' ≠ w}, range (S w') := by
      have hopen : ∀ x : I, |h x| < w₀ ↔ x ∈ Ioo (0 : I) 1 := fun x => by
        rw [mem_Ioo, unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one,
          (hhb x).lt_iff_ne]
        refine ⟨fun hne => ⟨?_, ?_⟩, fun hx e => ?_⟩
        · rintro rfl; exact hne (by simp [h, hg0, abs_of_pos hw₀])
        · rintro rfl; exact hne (by simp [h, hg1, abs_of_pos hw₀]; norm_num)
        · rcases (abs_eq hw₀.le).1 e with e' | e'
          · exact hx.2 (hg (Subtype.ext (by
              simp only [hg1, Icc.coe_one]; nlinarith [e'] : (g x : ℝ) = g 1)))
          · exact hx.1 (hg (Subtype.ext (by
              simp only [hg0, Icc.coe_zero]; nlinarith [e'] : (g x : ℝ) = g 0)))
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, u⟩, ⟨hx, -⟩, rfl⟩
        refine ⟨⟨(c w u, h x), ⟨mem_univ _, abs_lt.1 ((hopen x).2 hx)⟩, (hS' w (x, u)).symm⟩,
          fun hm => ?_⟩
        obtain ⟨w', p', e⟩ := mem_iUnion.1 hm
        exact w'.2 (hSd _ _ _ _ e).1
      · rintro p ⟨⟨⟨z, t⟩, ⟨-, ht⟩, e⟩, hnot⟩
        have hz : D.slab (d w) (z, 0) ∈ range f := by
          refine hin ((fun r => D.slab (d w) (z, r)) '' Icc (-|t|) |t|)
            (isPreconnected_Icc.image _ ((D.isOpenEmbedding_slab _).continuous.comp
              (continuous_const.prodMk continuous_id)).continuousOn) ?_
            ⟨_, mem_image_of_mem _ ⟨neg_abs_le t, le_abs_self t⟩, p, e.symm⟩
            ⟨0, ⟨neg_nonpos.2 (abs_nonneg t), abs_nonneg t⟩, rfl⟩
          rintro _ ⟨r, hr, rfl⟩
          have hw : ∀ r : ℝ, |r| ≤ |t| → |r| ≤ ε := fun r hr =>
            hr.trans ((abs_lt.2 ht).le.trans hw₀ε)
          exact (hwidth _ _ _ (hw r (abs_le.2 hr))).2
            ((hwidth _ _ _ (hw t le_rfl)).1 (e ▸ hsub (mem_range_self p)))
        obtain ⟨q, hq⟩ := hz
        obtain ⟨w', u, hu⟩ := hcover q (hq ▸ slab_mem_middle_iff.2 rfl)
        rw [← hu, hv] at hq
        obtain ⟨hd', he'⟩ := eq_of_slab_eq hq
        obtain ⟨x, hx⟩ : ∃ x, h x = t := by
          have h0 : h 0 = -w₀ := by simp [h, hg0]
          have h1 : h 1 = w₀ := by simp [h, hg1]; ring
          exact intermediate_value_univ (0 : I) 1 hh (h0.symm ▸ h1.symm ▸ ⟨ht.1.le, ht.2.le⟩)
        have hp : S w' (x, u) = p := hf.injective (by
          rw [hS', hx, ← e, show c w' u = z from congrArg Prod.fst he', hd'])
        obtain rfl : w' = w := by_contra fun hne => hnot (mem_iUnion.2 ⟨⟨w', hne⟩, _, hp⟩)
        exact ⟨(x, u), ⟨(hopen x).1 (hx ▸ abs_lt.2 ht), mem_univ _⟩, hp⟩
    show IsOpen (S w '' _)
    rw [key]
    exact (((D.isOpenEmbedding_slab _).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage
      f.continuous).sdiff (isClosed_iUnion_of_finite fun w' : {w' // w' ≠ w} =>
        (isCompact_range (hSc w'.1)).isClosed)
  · show f (S w (x, u)) = _
    rw [hS']
    congr 2
    have hb : 1 / (2 * Λ * w₀) * |(x : ℝ) - 1 / 2| ≤ 1 / 4 := by
      have := hx.trans (min_le_right _ _)
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    simp only [h, hglin x hb]
    field_simp
    ring
  · obtain ⟨w, u, rfl⟩ := hcover p hp
    exact ⟨w, half, u, rfl, hf.injective (by
      show f (S w (half, u)) = _
      rw [hS', hv, (hhalf half).2 rfl])⟩
  · rintro ⟨w, x, u, hx, rfl⟩
    show f (S w (x, u)) ∈ D.middle
    rw [hS', (hhalf x).2 hx]
    exact slab_mem_middle_iff.2 rfl

end SkeinStructure.Guts.DiscSystem

end
