/-
Heegaard diagrams compatible with a link, through arcs between the basepoints.
-/
import Canon.Lemmas.HandleCalculus.DiagramMoves
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.UnknotTwoBridge
import Canon.Manifold3.LinkDiagram

/-!
# The link of a Heegaard diagram as a sum of pushed arcs

Manolescu, Ozsváth and Sarkar build the oriented link of a Heegaard diagram with basepoints `w`
and `z` from arcs: after a relabelling of the points `z`, an arc of the surface off the lower
circles leads from `z i` to `w i`, an arc off the upper circles leads from `w i` to `z (ν i)` for
a permutation `ν`, and the link is the sum of these arcs, with the interiors of the first pushed
into the lower and those of the second into the upper handlebody.

## Main definitions and results

* `Checks.LinkArcs.ArePushedArcs L A B C p q s`: the sets `s i` are oriented arcs of the link from
  `p i` to `q i`, pushed into the handlebody `A` from arcs of its surface off `C`.
* `Checks.LinkArcs.isLinkDiagram_iff`: a diagram is compatible with an oriented link exactly when
  the link is such a sum.
* `Checks.LinkArcs.ArePushedArcs.mem_connectedComponentIn`: the two ends of a pushed arc lie in
  the same piece of the surface cut along the circles.
-/

open Set Metric Topology Function

open scoped Manifold

noncomputable section

namespace Checks.LinkArcs

open Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {g k l : ℕ} {L : Knot.Link I M l} {A B C : Set M} {p q : Fin k → M} {s : Fin k → Set M}
  {c : Fin l}

/-- The sets `s i` are *arcs of the oriented link `L` from `p i` to `q i`, pushed into `A`* from
arcs of the surface `A ∩ B` off `C`.  A component of the link runs once through the arc, from
`p i` to `q i`.  The pushing takes place along pairwise disjoint discs embedded in `A` off `C`:
the upper half of the unit circle is the arc of the surface, the lower half is the pushed arc, and
no other point of the disc is on the surface. -/
structure ArePushedArcs (L : Knot.Link I M l) (A B C : Set M) (p q : Fin k → M)
    (s : Fin k → Set M) : Prop where
  /-- The link runs once through each arc, from its first to its second end. -/
  oriented : ∀ i, ∃ (c : Fin l) (a b : ℝ), a < b ∧ b < a + 2 * Real.pi ∧ L c a = p i ∧
    L c b = q i ∧ s i = L c '' Icc a b
  /-- The arcs are pushed in from the surface along pairwise disjoint discs. -/
  pushed : ∃ D : Fin k → closedBall (0 : ℂ) 1 → M,
    (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ A \ C) ∧
    (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
    (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ B ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
    ∀ i, s i = D i '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0}

/-- Two parameters of a component at distance less than a period with the same value agree. -/
theorem eq_of_apply_eq {a t : ℝ} (h : L c a = L c t) (h₁ : a ≤ t)
    (h₂ : t < a + 2 * Real.pi) : a = t := by
  obtain ⟨-, n, hn⟩ := L.injective h
  have hpi := Real.two_pi_pos
  have hn1 : n ≤ 0 := by
    by_contra hcon
    have : (1 : ℝ) ≤ n := by exact_mod_cast (not_le.1 hcon)
    nlinarith
  have hn2 : 0 ≤ n := by
    by_contra hcon
    have h3 : n ≤ -1 := by omega
    have : (n : ℝ) ≤ -1 := by exact_mod_cast h3
    nlinarith
  have hn0 : n = 0 := le_antisymm hn1 hn2
  rw [hn0] at hn
  push_cast at hn
  linarith

/-- A point of the unit circle on the real line is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one {x : ℂ} (hx : ‖x‖ = 1) (h₁ : x.im ≤ 0) (h₂ : 0 ≤ x.im) :
    x = 1 ∨ x = -1 := by
  have h := le_antisymm h₁ h₂
  have h3 : x.re * x.re = 1 := by
    have := Complex.sq_norm x
    rw [hx, Complex.normSq_apply, h] at this
    linarith
  rcases mul_self_eq_one_iff.1 h3 with h4 | h4
  · exact .inl (Complex.ext (by simpa using h4) (by simpa using h))
  · exact .inr (Complex.ext (by simpa using h4) (by simpa using h))

/-- Two points of the lower half of the unit circle with the same real part agree. -/
theorem eq_of_re_eq {x y : ℂ} (hx : ‖x‖ = 1) (hx' : x.im ≤ 0) (hy : ‖y‖ = 1) (hy' : y.im ≤ 0)
    (h : x.re = y.re) : x = y := by
  rw [UnknotTwoBridge.eq_arcPt_of_im_nonpos hx hx', h,
    ← UnknotTwoBridge.eq_arcPt_of_im_nonpos hy hy']

/-- A component of a link that leaves a closed set at a point comes back to it for a first time,
after at most one period. -/
theorem exists_first_return (hB : IsClosed B) (hL : Continuous (L c)) {a ε : ℝ} (hε : 0 < ε)
    (ha : L c a ∈ B) (h : ∀ u ∈ Ioo 0 ε, L c (a + u) ∉ B) :
    ∃ b, a < b ∧ b ≤ a + 2 * Real.pi ∧ L c b ∈ B ∧ ∀ t ∈ Ioo a b, L c t ∉ B := by
  have hpi := Real.two_pi_pos
  have hper : L c (a + 2 * Real.pi) ∈ B := by rwa [L.periodic c a]
  have hε' : ε ≤ 2 * Real.pi := by
    by_contra hcon
    exact h _ ⟨hpi, not_le.1 hcon⟩ hper
  have hT : IsClosed (Ici (a + ε / 2) ∩ L c ⁻¹' B) := isClosed_Ici.inter (hB.preimage hL)
  have hne : (Ici (a + ε / 2) ∩ L c ⁻¹' B).Nonempty :=
    ⟨a + 2 * Real.pi, mem_Ici.2 (by linarith), hper⟩
  have hbdd : BddBelow (Ici (a + ε / 2) ∩ L c ⁻¹' B) := ⟨a + ε / 2, fun x hx => hx.1⟩
  have hmem := hT.csInf_mem hne hbdd
  have h1 : a + ε / 2 ≤ sInf (Ici (a + ε / 2) ∩ L c ⁻¹' B) := hmem.1
  refine ⟨_, by linarith, csInf_le hbdd ⟨mem_Ici.2 (by linarith), hper⟩, hmem.2, ?_⟩
  intro t ht htB
  rcases lt_or_ge t (a + ε / 2) with h2 | h2
  · exact h (t - a) ⟨by linarith [ht.1], by linarith⟩ (by rwa [add_sub_cancel])
  · exact absurd (csInf_le hbdd ⟨mem_Ici.2 h2, htB⟩) (not_le.2 ht.2)

/-- The conditions on the discs of a handlebody `A` that a diagram compatible with the link `L`
imposes. -/
def IsDiscFamily (L : Knot.Link I M l) (A B C : Set M)
    (D : Fin k → closedBall (0 : ℂ) 1 → M) : Prop :=
  (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ A \ C) ∧
    (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
    (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ B ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
    (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
    L.carrier ∩ A ⊆ ⋃ i, range (D i)

/-- A connected part of the link on a disc of the family that contains two different points of the
surface is the whole arc of the link on the disc. -/
theorem image_Icc_eq {D : Fin k → closedBall (0 : ℂ) 1 → M}
    (hD : IsDiscFamily L A B C D) (hL : Continuous (L c)) {a b : ℝ} (hab : a ≤ b) {m : Fin k}
    (hm : L c '' Icc a b ⊆ range (D m)) (ha : L c a ∈ B) (hb : L c b ∈ B) (hne : L c a ≠ L c b) :
    L c '' Icc a b = D m '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0} := by
  obtain ⟨hDe, -, hDB, hDL, -⟩ := hD
  have hmem : ∀ t : Icc a b, L c t ∈ range (D m) := fun t => hm ⟨t, t.2, rfl⟩
  let f : Icc a b → closedBall (0 : ℂ) 1 := fun t => (hDe m).1.toHomeomorph.symm ⟨L c t, hmem t⟩
  have hf : Continuous f := (hDe m).1.toHomeomorph.symm.continuous.comp
    ((hL.comp continuous_subtype_val).subtype_mk _)
  have hfD : ∀ t, D m (f t) = L c t := fun t =>
    congrArg Subtype.val ((hDe m).1.toHomeomorph.apply_symm_apply ⟨L c t, hmem t⟩)
  have hlow : ∀ t, ‖(f t : ℂ)‖ = 1 ∧ (f t : ℂ).im ≤ 0 := fun t =>
    (hDL m (f t)).1 (by rw [hfD]; exact L.apply_mem_carrier c t)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨f ⟨t, ht⟩, hlow _, hfD _⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hend : ∀ t : Icc a b, L c t ∈ B → (f t : ℂ) = 1 ∨ (f t : ℂ) = -1 := fun t ht =>
      eq_one_or_eq_neg_one (hlow t).1 (hlow t).2 ((hDB m (f t)).1 (by rwa [hfD])).2
    have hfne : (f ⟨a, left_mem_Icc.2 hab⟩ : ℂ) ≠ f ⟨b, right_mem_Icc.2 hab⟩ := fun h =>
      hne (by rw [← hfD ⟨a, left_mem_Icc.2 hab⟩, ← hfD ⟨b, right_mem_Icc.2 hab⟩, Subtype.ext h])
    have hre := abs_le.1 ((Complex.abs_re_le_norm (x : ℂ)).trans_eq hx.1)
    have hfc : Continuous fun t => (f t : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp hf)
    have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
    obtain ⟨t, ht⟩ : (x : ℂ).re ∈ range fun t => (f t : ℂ).re := by
      rcases hend ⟨a, left_mem_Icc.2 hab⟩ ha with h1 | h1 <;>
        rcases hend ⟨b, right_mem_Icc.2 hab⟩ hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hfne
      · exact mem_range_of_exists_le_of_exists_ge hfc ⟨_, by rw [h2]; simpa using hre.1⟩
          ⟨_, by rw [h1]; simpa using hre.2⟩
      · exact mem_range_of_exists_le_of_exists_ge hfc ⟨_, by rw [h1]; simpa using hre.1⟩
          ⟨_, by rw [h2]; simpa using hre.2⟩
      · exact absurd (h1.trans h2.symm) hfne
    exact ⟨t, t.2, by rw [← hfD, Subtype.ext (eq_of_re_eq (hlow t).1 (hlow t).2 hx.1 hx.2 ht)]⟩

/-- From every point `p i` at which the link enters the handlebody `A` it runs through the whole
arc on one of the discs to a point `q j` at which it leaves `A`. -/
theorem exists_arc [T2Space M] (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    {D : Fin k → closedBall (0 : ℂ) 1 → M} (hD : IsDiscFamily L A B C D) (hpq : ∀ i j, p i ≠ q j)
    (hcross : ∀ i, ∃ (c : Fin l) (t ε : ℝ), 0 < ε ∧ L c t = p i ∧
      ∀ u ∈ Ioo 0 ε, L c (t - u) ∉ A ∧ L c (t + u) ∉ B)
    (hinter : L.carrier ∩ (A ∩ B) = range p ∪ range q) (i : Fin k) :
    ∃ (j m : Fin k) (c : Fin l) (a b : ℝ), a < b ∧ b < a + 2 * Real.pi ∧ L c a = p i ∧
      L c b = q j ∧ L c '' Icc a b = D m '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0} := by
  obtain ⟨c, a, ε, hε, ha, hu⟩ := hcross i
  have hL : Continuous (L c) := (L.contMDiff c).continuous
  have hpB : p i ∈ A ∩ B := (hinter.ge (.inl ⟨i, rfl⟩)).2
  obtain ⟨b, hab, hb, hbB, hout⟩ := exists_first_return hB hL hε (ha ▸ hpB.2)
    fun u h => (hu u h).2
  have hAio : Ioo a b ⊆ L c ⁻¹' A := fun t ht =>
    (hAB.ge (mem_univ (L c t))).resolve_right (hout t ht)
  have hAcc : Icc a b ⊆ L c ⁻¹' A := by
    rw [← closure_Ioo hab.ne]
    exact (hA.preimage hL).closure_subset_iff.2 hAio
  have hbq : ∃ j, q j = L c b := by
    rcases hinter.le ⟨L.apply_mem_carrier c b, hAcc (right_mem_Icc.2 hab.le), hbB⟩ with h | h
    · obtain ⟨j, hj⟩ := h
      obtain ⟨c', t, δ, hδ, ht, hv⟩ := hcross j
      obtain ⟨rfl, n, hn⟩ := L.injective (ht.trans hj)
      have h1 : 0 < min δ (b - a) / 2 := half_pos (lt_min hδ (sub_pos.2 hab))
      have h2 : min δ (b - a) ≤ δ := min_le_left _ _
      have h3 : min δ (b - a) ≤ b - a := min_le_right _ _
      have h4 := (hv _ ⟨h1, by linarith⟩).1
      rw [show t - min δ (b - a) / 2 = b - min δ (b - a) / 2 + n * (2 * Real.pi) by
        rw [← hn]; ring, (L.periodic c').int_mul n _] at h4
      exact absurd (hAcc ⟨by linarith, by linarith⟩) h4
    · exact h
  obtain ⟨j, hj⟩ := hbq
  have hb' : b < a + 2 * Real.pi := by
    refine lt_of_le_of_ne hb fun h => hpq i j ?_
    rw [hj, h, L.periodic c a, ha]
  have hcl : ∀ m, IsClosed (range (D m)) := fun m =>
    (isCompact_range (hD.1 m).1.continuous).isClosed
  obtain ⟨m, hm⟩ := HandleCalculus.DiagramMoves.exists_subset_of_subset_iUnion hcl hD.2.1
    ((isConnected_Icc hab.le).image (L c) hL.continuousOn)
    (fun x hx => hD.2.2.2.2 ⟨by obtain ⟨t, -, rfl⟩ := hx; exact L.apply_mem_carrier c t,
      by obtain ⟨t, ht, rfl⟩ := hx; exact hAcc ht⟩)
  refine ⟨j, m, c, a, b, hab, hb', ha, hj.symm, image_Icc_eq hD hL hab.le hm (ha ▸ hpB.2) hbB ?_⟩
  rw [ha, ← hj]
  exact hpq i j

/-- The link in a handlebody is a family of pushed arcs from the points at which it enters the
handlebody to the points at which it leaves it. -/
theorem exists_arePushedArcs [T2Space M] (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    (hD : ∃ D : Fin k → closedBall (0 : ℂ) 1 → M, IsDiscFamily L A B C D)
    (hpq : ∀ i j, p i ≠ q j) (hp : Injective p)
    (hcross : ∀ i, ∃ (c : Fin l) (t ε : ℝ), 0 < ε ∧ L c t = p i ∧
      ∀ u ∈ Ioo 0 ε, L c (t - u) ∉ A ∧ L c (t + u) ∉ B)
    (hinter : L.carrier ∩ (A ∩ B) = range p ∪ range q) :
    ∃ (τ : Equiv.Perm (Fin k)) (s : Fin k → Set M),
      ArePushedArcs L A B C p (q ∘ τ) s ∧ L.carrier ∩ A = ⋃ i, s i := by
  obtain ⟨D, hD⟩ := hD
  choose τ κ c a b hab hb ha hq hs using exists_arc hA hB hAB hD hpq hcross hinter
  have hpi : ∀ i, p i ∈ D (κ i) '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0} := fun i =>
    hs i ▸ ⟨a i, left_mem_Icc.2 (hab i).le, ha i⟩
  have hqi : ∀ i, q (τ i) ∈ D (κ i) '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0} := fun i =>
    hs i ▸ ⟨b i, right_mem_Icc.2 (hab i).le, hq i⟩
  have hend : ∀ (m : Fin k) (y : M), y ∈ D m '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0} → y ∈ B →
      ∃ x : closedBall (0 : ℂ) 1, D m x = y ∧ ((x : ℂ) = 1 ∨ (x : ℂ) = -1) := by
    rintro m _ ⟨x, hx, rfl⟩ hy
    exact ⟨x, rfl, eq_one_or_eq_neg_one hx.1 hx.2 ((hD.2.2.1 m x).1 hy).2⟩
  have hpB : ∀ i, p i ∈ B := fun i => (hinter.ge (.inl ⟨i, rfl⟩)).2.2
  have hqB : ∀ i, q i ∈ B := fun i => (hinter.ge (.inr ⟨i, rfl⟩)).2.2
  have hκ : Injective κ := fun i i' h => by
    obtain ⟨x, hx, hx'⟩ := hend _ _ (hpi i) (hpB i)
    obtain ⟨y, hy, hy'⟩ := hend _ _ (hqi i) (hqB _)
    obtain ⟨z, hz, hz'⟩ := hend _ _ (hpi i') (hpB i')
    rw [← h] at hz
    have h1 : x ≠ y := fun e => hpq i (τ i) (by rw [← hx, ← hy, e])
    have h2 : z ≠ y := fun e => hpq i' (τ i) (by rw [← hz, ← hy, e])
    have h3 : x = z := by
      rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;> rcases hz' with hz' | hz' <;>
        first
          | exact Subtype.ext (hx'.trans hz'.symm)
          | exact absurd (Subtype.ext (hx'.trans hy'.symm)) h1
          | exact absurd (Subtype.ext (hz'.trans hy'.symm)) h2
    exact hp (by rw [← hx, ← hz, h3])
  have hτ : Injective τ := fun i i' h => by
    by_contra hne
    obtain ⟨x, -, hx⟩ := hqi i
    obtain ⟨y, -, hy⟩ := hqi i'
    exact disjoint_left.1 (hD.2.1 (hκ.ne hne)) ⟨x, hx⟩ (by rw [h]; exact ⟨y, hy⟩)
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ),
    fun i => L (c i) '' Icc (a i) (b i),
    ⟨fun i => ⟨c i, a i, b i, hab i, hb i, ha i, hq i, rfl⟩, fun i => D (κ i), fun i => hD.1 _,
      fun i j hij => hD.2.1 (hκ.ne hij), fun i => hD.2.2.1 _, hs⟩, ?_⟩
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
  · obtain ⟨m, y, rfl⟩ := mem_iUnion.1 (hD.2.2.2.2 hx)
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_bijective.1 hκ).2 m
    exact mem_iUnion.2 ⟨i, by rw [hs i]; exact ⟨y, (hD.2.2.2.1 _ y).1 hx.1, rfl⟩⟩
  · rw [hs i]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hD.2.2.2.1 _ x).2 hx, ((hD.1 _).2 ⟨x, rfl⟩).1⟩

/-! ### From the arcs to the diagram -/

namespace ArePushedArcs

variable {C' : Set M} {p' q' : Fin k → M} {s' : Fin k → Set M}

/-- Pushed arcs can be relabelled. -/
theorem comp (h : ArePushedArcs L A B C p q s) (σ : Equiv.Perm (Fin k)) :
    ArePushedArcs L A B C (p ∘ σ) (q ∘ σ) (s ∘ σ) := by
  obtain ⟨h₁, D, hD, hdisj, hDB, hs⟩ := h
  exact ⟨fun i => h₁ _, D ∘ σ, fun i => hD _, fun i j hij => hdisj (σ.injective.ne hij),
    fun i => hDB _, fun i => hs _⟩

/-- The link runs through a pushed arc with its ends on the surface without touching the surface
in between. -/
theorem exists_param (h : ArePushedArcs L A B C p q s) {i : Fin k} (hp : p i ∈ B) (hq : q i ∈ B) :
    ∃ (c : Fin l) (a b : ℝ), a < b ∧ b < a + 2 * Real.pi ∧ L c a = p i ∧ L c b = q i ∧
      s i = L c '' Icc a b ∧ ∀ t ∈ Ioo a b, L c t ∉ B := by
  obtain ⟨c, a, b, hab, hb, ha, hb', hs⟩ := h.oriented i
  refine ⟨c, a, b, hab, hb, ha, hb', hs, fun t ht htB => ?_⟩
  obtain ⟨D, -, -, hDB, hsD⟩ := h.pushed
  have hend : ∀ r ∈ Icc a b, L c r ∈ B →
      ∃ x : closedBall (0 : ℂ) 1, D i x = L c r ∧ ((x : ℂ) = 1 ∨ (x : ℂ) = -1) := by
    intro r hr hrB
    have hmem : L c r ∈ s i := hs ▸ ⟨r, hr, rfl⟩
    rw [hsD i] at hmem
    obtain ⟨x, hx, hxr⟩ := hmem
    exact ⟨x, hxr, eq_one_or_eq_neg_one hx.1 hx.2 ((hDB i x).1 (hxr ▸ hrB)).2⟩
  obtain ⟨x, hx, hx'⟩ := hend a (left_mem_Icc.2 hab.le) (ha ▸ hp)
  obtain ⟨y, hy, hy'⟩ := hend b (right_mem_Icc.2 hab.le) (hb' ▸ hq)
  obtain ⟨z, hz, hz'⟩ := hend t ⟨ht.1.le, ht.2.le⟩ htB
  have h1 : x ≠ y := fun e => hab.ne (eq_of_apply_eq (by rw [← hx, ← hy, e]) hab.le hb)
  have h2 : x ≠ z := fun e =>
    ht.1.ne (eq_of_apply_eq (by rw [← hx, ← hz, e]) ht.1.le (ht.2.trans hb))
  have h3 : z ≠ y := fun e =>
    ht.2.ne (eq_of_apply_eq (by rw [← hz, ← hy, e]) ht.2.le (by linarith [ht.1]))
  rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy' <;> rcases hz' with hz' | hz' <;>
    first
      | exact h1 (Subtype.ext (hx'.trans hy'.symm))
      | exact h2 (Subtype.ext (hx'.trans hz'.symm))
      | exact h3 (Subtype.ext (hz'.trans hy'.symm))

/-- A pushed arc meets the surface in its two ends only. -/
theorem eq_or_eq_of_mem (h : ArePushedArcs L A B C p q s) {i : Fin k} (hp : p i ∈ B)
    (hq : q i ∈ B) {x : M} (hx : x ∈ s i) (hxB : x ∈ B) : x = p i ∨ x = q i := by
  obtain ⟨c, a, b, hab, -, ha, hb, hs, hout⟩ := h.exists_param hp hq
  rw [hs] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rcases ht.1.eq_or_lt with rfl | h1
  · exact .inl ha
  rcases ht.2.eq_or_lt with rfl | h2
  · exact .inr hb
  exact absurd hxB (hout t ⟨h1, h2⟩)

/-- A pushed arc lies in the handlebody. -/
theorem subset (h : ArePushedArcs L A B C p q s) (i : Fin k) : s i ⊆ A := by
  obtain ⟨D, hD, -, -, hs⟩ := h.pushed
  rw [hs i]
  rintro _ ⟨x, -, rfl⟩
  exact ((hD i).2 ⟨x, rfl⟩).1

/-- The two ends of a pushed arc are on it. -/
theorem mem (h : ArePushedArcs L A B C p q s) (i : Fin k) : p i ∈ s i ∧ q i ∈ s i := by
  obtain ⟨c, a, b, hab, -, ha, hb, hs⟩ := h.oriented i
  rw [hs]
  exact ⟨⟨a, left_mem_Icc.2 hab.le, ha⟩, b, right_mem_Icc.2 hab.le, hb⟩

/-- Where an arc in the handlebody `A` ends and an arc in the handlebody `B` begins, the link
passes from `A` to `B`. -/
theorem crosses (h : ArePushedArcs L A B C p q s) (h' : ArePushedArcs L B A C' p' q' s')
    {i j : Fin k} (hp : p i ∈ B) (hq : q i ∈ B) (hp' : p' j ∈ A) (hq' : q' j ∈ A)
    (hij : q i = p' j) :
    ∃ (c : Fin l) (t ε : ℝ), 0 < ε ∧ L c t = q i ∧
      ∀ u ∈ Ioo 0 ε, L c (t - u) ∉ B ∧ L c (t + u) ∉ A := by
  obtain ⟨c, a, b, hab, -, -, hb, -, hout⟩ := h.exists_param hp hq
  obtain ⟨c', a', b', hab', -, ha', -, -, hout'⟩ := h'.exists_param hp' hq'
  obtain ⟨rfl, n, hn⟩ := L.injective (hb.trans (hij.trans ha'.symm))
  refine ⟨c, b, min (b - a) (b' - a'), lt_min (sub_pos.2 hab) (sub_pos.2 hab'), hb,
    fun u hu => ⟨hout _ ⟨?_, by linarith [hu.1]⟩, ?_⟩⟩
  · linarith [hu.2, min_le_left (b - a) (b' - a')]
  · have h1 := hout' (a' + u) ⟨by linarith [hu.1],
      by linarith [hu.2, min_le_right (b - a) (b' - a')]⟩
    rwa [show b + u = a' + u + n * (2 * Real.pi) by rw [← hn]; ring, (L.periodic c).int_mul n _]

/-- When the link is the sum of pushed arcs in `A` and pushed arcs in `B` whose ends are among
those of the first, the discs of the first satisfy the conditions of a compatible diagram. -/
theorem exists_isDiscFamily (h : ArePushedArcs L A B C p q s) (h' : ArePushedArcs L B A C' p' q' s')
    (hp' : ∀ i, p' i ∈ A ∧ p' i ∈ ⋃ j, s j) (hq' : ∀ i, q' i ∈ A ∧ q' i ∈ ⋃ j, s j)
    (hL : L.carrier = ⋃ i, s i ∪ s' i) :
    ∃ D : Fin k → closedBall (0 : ℂ) 1 → M, IsDiscFamily L A B C D := by
  obtain ⟨D, hD, hdisj, hDB, hs⟩ := h.pushed
  have hcar : ∀ x ∈ L.carrier, x ∈ A → x ∈ ⋃ j, s j := fun x hx hxA => by
    rw [hL] at hx
    obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hx
    · exact mem_iUnion.2 ⟨i, hi⟩
    · rcases h'.eq_or_eq_of_mem (hp' i).1 (hq' i).1 hi hxA with rfl | rfl
      · exact (hp' i).2
      · exact (hq' i).2
  refine ⟨D, hD, hdisj, hDB, fun i x => ⟨fun hx => ?_, fun hx => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcar _ hx ((hD i).2 ⟨x, rfl⟩).1)
    rw [hs j] at hj
    obtain ⟨y, hy, hyx⟩ := hj
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) ⟨y, hyx⟩ ⟨x, rfl⟩
    rwa [← (hD j).1.injective hyx]
  · rw [hL]
    exact mem_iUnion.2 ⟨i, .inl (by rw [hs i]; exact ⟨x, hx, rfl⟩)⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcar _ hx.1 hx.2)
    rw [hs j] at hj
    obtain ⟨y, -, hy⟩ := hj
    exact mem_iUnion.2 ⟨j, y, hy⟩

/-- The two ends of a pushed arc that are on the surface lie in the same piece of the surface cut
along the circles: the arc of the surface joins them. -/
theorem mem_connectedComponentIn (h : ArePushedArcs L A B C p q s) {i : Fin k} (hp : p i ∈ B)
    (hq : q i ∈ B) : q i ∈ connectedComponentIn ((A ∩ B) \ C) (p i) := by
  obtain ⟨D, hD, -, hDB, hs⟩ := h.pushed
  obtain ⟨hpi, hqi⟩ := h.mem i
  rw [hs i] at hpi hqi
  obtain ⟨x, hx, hxp⟩ := hpi
  obtain ⟨y, hy, hyq⟩ := hqi
  have hconn : IsPreconnected (range fun r => D i (UnknotTwoBridge.arcBall 1 (one_pow 2) r)) :=
    isPreconnected_range ((hD i).1.continuous.comp (UnknotTwoBridge.continuous_arcBall 1 _))
  have hsub : (range fun r => D i (UnknotTwoBridge.arcBall 1 (one_pow 2) r)) ⊆ (A ∩ B) \ C := by
    rintro _ ⟨r, rfl⟩
    have h1 := (hD i).2 ⟨UnknotTwoBridge.arcBall 1 (one_pow 2) r, rfl⟩
    refine ⟨⟨h1.1, (hDB i _).2 ⟨UnknotTwoBridge.norm_arcPt (one_pow 2) r, ?_⟩⟩, h1.2⟩
    change 0 ≤ (UnknotTwoBridge.arcPt 1 r).im
    rw [UnknotTwoBridge.arcPt_im, one_mul]
    exact Real.sqrt_nonneg _
  have hend : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0 → D i x ∈ B →
      D i x ∈ range fun r => D i (UnknotTwoBridge.arcBall 1 (one_pow 2) r) := by
    intro x hx hxB
    rcases eq_one_or_eq_neg_one hx.1 hx.2 ((hDB i x).1 hxB).2 with h1 | h1
    · exact ⟨1, congrArg (D i) (Subtype.ext ((UnknotTwoBridge.arcPt_one 1).trans h1.symm))⟩
    · exact ⟨-1, congrArg (D i) (Subtype.ext ((UnknotTwoBridge.arcPt_neg_one 1).trans h1.symm))⟩
  rw [← hxp, ← hyq]
  exact hconn.subset_connectedComponentIn (hend x hx (hxp ▸ hp)) hsub (hend y hy (hyq ▸ hq))

end ArePushedArcs

/-- A Heegaard diagram with basepoints `w` and `z` is compatible with the oriented link `L`
exactly when, after a relabelling `μ` of the points `z` and for a permutation `ν`, the link is the
sum of arcs from `z i` to `w i`, pushed into the lower handlebody from arcs of the surface off the
lower circles, and of arcs from `w i` to `z (ν i)`, pushed into the upper handlebody from arcs of
the surface off the upper circles. -/
theorem isLinkDiagram_iff [T2Space M] {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M}
    {w z : Fin k → M} :
    IsLinkDiagram g k H₁ H₂ α β w z L ↔
      (IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧ IsPointedHeegaardDiagram g k H₁ H₂ α β z) ∧
        ∃ (μ ν : Equiv.Perm (Fin k)) (ξ η : Fin k → Set M),
          ArePushedArcs L H₁ H₂ (circleSet α) (z ∘ μ) w ξ ∧
            ArePushedArcs L H₂ H₁ (circleSet β) w (z ∘ μ ∘ ν) η ∧ L.carrier = ⋃ i, ξ i ∪ η i := by
  constructor
  · intro h
    have hS := h.isPointed.1.isHeegaardSplitting
    have hwz : ∀ i j, w i ≠ z j := fun i j e =>
      disjoint_left.1 h.disjoint_basepoints ⟨i, rfl⟩ ⟨j, e.symm⟩
    obtain ⟨τ, s, hs, hs'⟩ := exists_arePushedArcs (L := L) (p := z) (q := w) hS.isClosed_fst
      hS.isClosed_snd hS.union_eq_univ h.lower_arcs (fun i j => (hwz j i).symm)
      h.isPointed.2.basepoint_injective
      (fun i => by
        obtain ⟨_, d, _, t, ε, hε, _, ht, hu⟩ := h.crosses i
        exact ⟨d, t, ε, hε, ht, fun u h' => (hu u h').2.2⟩)
      (by rw [h.carrier_inter, union_comm])
    obtain ⟨τ', s₂, hs₂, hs₂'⟩ := exists_arePushedArcs (L := L) (p := w) (q := z) hS.isClosed_snd
      hS.isClosed_fst (by rw [union_comm, hS.union_eq_univ]) h.upper_arcs hwz
      h.isPointed.1.basepoint_injective
      (fun i => by
        obtain ⟨c, _, t, _, ε, hε, ht, _, hu⟩ := h.crosses i
        exact ⟨c, t, ε, hε, ht, fun u h' => ⟨(hu u h').1, (hu u h').2.1⟩⟩)
      (by rw [inter_comm H₂, h.carrier_inter])
    have hlow := hs.comp τ.symm
    rw [comp_assoc, τ.self_comp_symm, comp_id] at hlow
    refine ⟨h.isPointed, τ.symm, τ'.trans τ, s ∘ τ.symm, s₂, hlow, ?_, ?_⟩
    · rwa [show z ∘ τ.symm ∘ τ'.trans τ = z ∘ τ' from funext fun i => by simp]
    · rw [iUnion_union_distrib, show ⋃ i, (s ∘ τ.symm) i = ⋃ i, s i from
        τ.symm.surjective.iUnion_comp s, ← hs', ← hs₂', ← inter_union_distrib_left,
        hS.union_eq_univ, inter_univ]
  · rintro ⟨⟨hw, hz⟩, μ, ν, ξ, η, h₁, h₂, hL⟩
    have hS := hw.isHeegaardSplitting
    have hw1 : ∀ i, w i ∈ H₁ := fun i => (hw.basepoint_mem i).1.1
    have hw2 : ∀ i, w i ∈ H₂ := fun i => (hw.basepoint_mem i).1.2
    have hz1 : ∀ i, z i ∈ H₁ := fun i => (hz.basepoint_mem i).1.1
    have hz2 : ∀ i, z i ∈ H₂ := fun i => (hz.basepoint_mem i).1.2
    have hcw : ∀ i, ∃ (c : Fin l) (t ε : ℝ), 0 < ε ∧ L c t = w i ∧
        ∀ u ∈ Ioo 0 ε, L c (t - u) ∉ H₂ ∧ L c (t + u) ∉ H₁ := fun i =>
      h₁.crosses h₂ (hz2 _) (hw2 i) (hw1 i) (hz1 _) rfl
    have hcz : ∀ i, ∃ (c : Fin l) (t ε : ℝ), 0 < ε ∧ L c t = z i ∧
        ∀ u ∈ Ioo 0 ε, L c (t - u) ∉ H₁ ∧ L c (t + u) ∉ H₂ := fun i => by
      have := h₂.crosses h₁ (i := ν.symm (μ.symm i)) (j := μ.symm i) (hw1 _) (hz1 _) (hz2 _)
        (hw2 _) (by simp)
      simpa using this
    refine ⟨⟨hw, hz⟩, fun i => ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨c, t, ε, hε, ht, hu⟩ := hcw i
      obtain ⟨d, t', ε', hε', ht', hu'⟩ := hcz i
      exact ⟨c, d, t, t', min ε ε', lt_min hε hε', ht, ht', fun u h => by
        have h1 := hu u ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
        have h2 := hu' u ⟨h.1, h.2.trans_le (min_le_right _ _)⟩
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩⟩
    · rw [disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      obtain ⟨c, t, ε, hε, ht, hu⟩ := hcw i
      obtain ⟨d, t', ε', hε', ht', hu'⟩ := hcz j
      obtain ⟨rfl, n, hn⟩ := L.injective (ht.trans (hj.symm.trans ht'.symm))
      have h0 : 0 < min ε ε' / 2 := half_pos (lt_min hε hε')
      have h1 := (hu (min ε ε' / 2) ⟨h0, by linarith [min_le_left ε ε']⟩).2
      have h2 := (hu' (min ε ε' / 2) ⟨h0, by linarith [min_le_right ε ε']⟩).2
      rw [show t + min ε ε' / 2 = t' + min ε ε' / 2 + n * (2 * Real.pi) by rw [← hn]; ring,
        (L.periodic c).int_mul n _] at h1
      exact (hS.union_eq_univ.ge (mem_univ _)).elim h1 h2
    · refine Subset.antisymm ?_ ?_
      · rintro x ⟨hx, hx1, hx2⟩
        rw [hL] at hx
        obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hx
        · rcases h₁.eq_or_eq_of_mem (hz2 _) (hw2 i) hi hx2 with rfl | rfl
          · exact .inr ⟨_, rfl⟩
          · exact .inl ⟨_, rfl⟩
        · rcases h₂.eq_or_eq_of_mem (hw1 i) (hz1 _) hi hx1 with rfl | rfl
          · exact .inl ⟨_, rfl⟩
          · exact .inr ⟨_, rfl⟩
      · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨hL ▸ mem_iUnion.2 ⟨i, .inl (h₁.mem i).2⟩, hw1 i, hw2 i⟩
        · refine ⟨hL ▸ mem_iUnion.2 ⟨μ.symm i, .inl ?_⟩, hz1 i, hz2 i⟩
          simpa using (h₁.mem (μ.symm i)).1
    · exact h₁.exists_isDiscFamily h₂ (fun i => ⟨hw1 i, mem_iUnion.2 ⟨i, (h₁.mem i).2⟩⟩)
        (fun i => ⟨hz1 _, mem_iUnion.2 ⟨ν i, (h₁.mem (ν i)).1⟩⟩) hL
    · refine h₂.exists_isDiscFamily h₁ (fun i => ⟨hz2 _, mem_iUnion.2 ⟨ν.symm i, ?_⟩⟩)
        (fun i => ⟨hw2 _, mem_iUnion.2 ⟨i, (h₂.mem i).1⟩⟩) (by simp_rw [union_comm (η _)]; exact hL)
      simpa using (h₂.mem (ν.symm i)).2

end Checks.LinkArcs
