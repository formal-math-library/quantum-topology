/-
The generators of the middle filling are those of the other two.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple

/-!
# The generators of the surgery triangle

Every crossing of a lower circle with the middle family lies in the window of one coarse crossing,
on a core, on the meridian or on the longitude, and every window has one.  A middle generator
takes one crossing over each core and one over an axis, so it comes from a generator of the cores
with the meridian or from one of the third family, in the same windows, and the windows tell the
middle generators apart.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.eq_of_windowCount_middle`: the windows tell middle
  generators apart.
* `FloerAnalysis.Surgery.TriangleFrame.IsSmall.exists_generatorEquiv`: the bijection.
-/

open scoped Manifold
open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery

open HS (windowCount)

/-- An angle that is counted has a turn in the window. -/
theorem exists_turn_of_windowCount_ne_zero {θ₁ θ₂ x : ℝ} (h : θ₁ ≤ θ₂)
    (hx : windowCount θ₁ θ₂ x ≠ 0) : ∃ m : ℤ, x + m * (2 * Real.pi) ∈ Ico θ₁ θ₂ := by
  refine ⟨-toIcoDiv Real.two_pi_pos θ₁ x, ?_⟩
  have hmod := toIcoMod_mem_Ico Real.two_pi_pos θ₁ x
  have e : x + ((-toIcoDiv Real.two_pi_pos θ₁ x : ℤ) : ℝ) * (2 * Real.pi) =
      toIcoMod Real.two_pi_pos θ₁ x := by
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  rw [e]
  refine ⟨hmod.1, ?_⟩
  by_contra hge
  have h0 := HS.windowCount_eq_zero h ⟨le_of_not_gt hge, hmod.2⟩
  rw [← e, HS.windowCount_add_int_mul] at h0
  exact hx h0

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d e : ℕ} {a : Fin d → Circle → S}
  {b : Fin e → Circle → S} {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- Two angles with turns in one window are counted alike by all windows of their circle. -/
theorem windowCount_eq_of_mem_window (hfar : HS.IsFarData a b Q K circ lo hi ch q) {p p' : S}
    (hp : p ∈ circleSet a ∩ circleSet b) (hp' : p' ∈ circleSet a ∩ circleSet b)
    (hck : circ p' = circ p) {x y θ φ : ℝ} (hθ : θ ∈ Ioo (lo p) (hi p))
    (hφ : φ ∈ Ioo (lo p) (hi p)) (hx : Circle.exp x = Circle.exp θ)
    (hy : Circle.exp y = Circle.exp φ) :
    windowCount (lo p') (hi p') x = windowCount (lo p') (hi p') y := by
  rw [HS.windowCount_eq_of_exp_eq hx, HS.windowCount_eq_of_exp_eq hy]
  by_cases hpp : p' = p
  · subst hpp
    rw [HS.windowCount_eq_one (hfar.window _ hp).1 (Ioo_subset_Ico_self hθ),
      HS.windowCount_eq_one (hfar.window _ hp).1 (Ioo_subset_Ico_self hφ)]
  have zero : ∀ z ∈ Ioo (lo p) (hi p), windowCount (lo p') (hi p') z = 0 := fun z hz => by
    by_contra hne
    obtain ⟨-, θ', hθ', -⟩ := hfar.window p' hp'
    obtain ⟨m, hm⟩ := exists_turn_of_windowCount_ne_zero (hθ'.1.trans hθ'.2).le hne
    exact hpp (hfar.separated p' hp' p hp hck _ (Ico_subset_Icc_self hm) z
      (Ioo_subset_Icc_self hz) (Circle.exp_eq_exp.2 ⟨m, rfl⟩))
  rw [zero θ hθ, zero φ hφ]

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}

/-- A point is on one lower circle only. -/
theorem eq_of_lower_eq {k k' : Fin (t + 1)} {u u' : Circle}
    (he : F.lower k u = F.lower k' u') : k = k' := by
  by_contra hne
  exact disjoint_left.1 (F.lower_disjoint hne) ⟨u, rfl⟩ ⟨u', he.symm⟩

variable [RiemannSurface S]

/-- Two angles of one point of a lower circle are equal on the circle. -/
theorem exp_eq_of_lower_eq {k : Fin (t + 1)} {u u' : Circle} (he : F.lower k u = F.lower k u') :
    u = u' :=
  (Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint).injective
    k he

namespace IsSmall

variable {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

omit [RiemannSurface S] in
/-- **The windows tell middle generators apart.** -/
theorem eq_of_windowCount_middle (h : F.IsSmall Q K circ lo hi ch q hε hε')
    {s u : Fin (t + 1) → ℝ}
    (hs : ∀ k, F.lower k (Circle.exp (s k)) ∈ circleSet (F.middleSystem hε hε'))
    (hu : ∀ k, F.lower k (Circle.exp (u k)) ∈ circleSet (F.middleSystem hε hε'))
    (hwin : ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
      windowCount (lo p) (hi p) (s (circ p)) = windowCount (lo p) (hi p) (u (circ p)))
    (k : Fin (t + 1)) : Circle.exp (s k) = Circle.exp (u k) := by
  obtain ⟨p, hp, rfl, θ, hθ, he⟩ := h.isThin.outside k (s k) (Or.inl (hs k))
  have hlen := (h.isFarData.window p hp).1
  have h1 : windowCount (lo p) (hi p) (u (circ p)) = 1 := by
    rw [← hwin p hp, HS.windowCount_eq_of_exp_eq he.symm]
    exact HS.windowCount_eq_one hlen (Ioo_subset_Ico_self hθ)
  obtain ⟨m, hm⟩ := exists_turn_of_windowCount_ne_zero (hθ.1.trans hθ.2).le
    (h1.trans_ne one_ne_zero)
  obtain ⟨φ, -, -, huniq, -⟩ := h.isThin.middle_once p hp
  have em : Circle.exp (u (circ p) + m * (2 * Real.pi)) = Circle.exp (u (circ p)) :=
    Circle.exp_eq_exp.2 ⟨m, rfl⟩
  rw [← he, ← em, huniq θ (Ioo_subset_Icc_self hθ) (by rw [he]; exact hs _),
    huniq _ (Ico_subset_Icc_self hm) (by rw [em]; exact hu _)]

omit [RiemannSurface S] in
/-- Middle generators read by angles with the same windows are equal. -/
theorem mk_eq_of_windowCount_middle (h : F.IsSmall Q K circ lo hi ch q hε hε')
    {v v' : ↥(HeegaardFloer.torus (range ∘ F.lower) ∩
      HeegaardFloer.torus (range ∘ F.middleSystem hε hε'))}
    {s u : Fin (t + 1) → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) = v.1)
    (hu : SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = v'.1)
    (hwin : ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
      windowCount (lo p) (hi p) (s (circ p)) = windowCount (lo p) (hi p) (u (circ p))) :
    v = v' := by
  have hmem : ∀ k, F.lower k (Circle.exp (s k)) ∈ circleSet (F.middleSystem hε hε') := fun k =>
    HS.mem_iUnion_of_mk_mem (hs ▸ v.2.2) k
  have hmem' : ∀ k, F.lower k (Circle.exp (u k)) ∈ circleSet (F.middleSystem hε hε') := fun k =>
    HS.mem_iUnion_of_mk_mem (hu ▸ v'.2.2) k
  refine Subtype.ext (hs.symm.trans (Eq.trans ?_ hu))
  exact congrArg SymmetricProductSpace.mk (funext fun k =>
    congrArg (F.lower k) (h.eq_of_windowCount_middle hmem hmem' hwin k))

/-- The middle crossing in each window is on the circle with the index of the window, and two
windows have different ones. -/
theorem exists_middlePoint (h : F.IsSmall Q K circ lo hi ch q hε hε') :
    ∃ M : S → S, InjOn M (circleSet F.lower ∩ circleSet F.coarseSystem) ∧
      ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
        (∃ θ ∈ Ioo (lo p) (hi p), F.lower (circ p) (Circle.exp θ) = M p) ∧
        M p ∈ circleSet F.lower ∩ circleSet (F.middleSystem hε hε') ∧
        ∀ j, p ∈ range (F.meridianSystem j) ∪ range (F.coreLongitude j) →
          M p ∈ range (F.middleSystem hε hε' j) := by
  choose! θ hθ hmem using fun p hp => (h.isThin.middle_once p hp).imp fun θ hθ =>
    (⟨hθ.1, hθ.2.1⟩ : _ ∧ _)
  refine ⟨fun p => F.lower (circ p) (Circle.exp (θ p)), fun p hp p' hp' he => ?_, fun p hp =>
    ⟨⟨θ p, hθ p hp, rfl⟩, ⟨mem_iUnion.2 ⟨_, _, rfl⟩, hmem p hp⟩, fun j hj =>
      (h.same_index p hp _ (Ioo_subset_Icc_self (hθ p hp)) j hj).1 (hmem p hp)⟩⟩
  have hc := F.eq_of_lower_eq he
  dsimp only at he
  rw [← hc] at he
  exact h.isFarData.separated p hp p' hp' hc _ (Ioo_subset_Icc_self (hθ p hp)) _
    (Ioo_subset_Icc_self (hθ p' hp')) (F.exp_eq_of_lower_eq he)

/-- A family of circles whose crossings with the lower circles lie in different windows with their
index has its generators in bijection with the middle generators in those windows. -/
theorem exists_equiv_of_windows (h : F.IsSmall Q K circ lo hi ch q hε hε') {M : S → S}
    (hMinj : InjOn M (circleSet F.lower ∩ circleSet F.coarseSystem))
    (hM : ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
      (∃ θ ∈ Ioo (lo p) (hi p), F.lower (circ p) (Circle.exp θ) = M p) ∧
      M p ∈ circleSet F.lower ∩ circleSet (F.middleSystem hε hε') ∧
      ∀ j, p ∈ range (F.meridianSystem j) ∪ range (F.coreLongitude j) →
        M p ∈ range (F.middleSystem hε hε' j))
    {B : Fin (t + 1) → Circle → S} (P : S → S)
    (hP : ∀ y ∈ circleSet F.lower ∩ circleSet B,
      P y ∈ circleSet F.lower ∩ circleSet F.coarseSystem ∧
      (∃ θ ∈ Ioo (lo (P y)) (hi (P y)), F.lower (circ (P y)) (Circle.exp θ) = y) ∧
      ∀ j, y ∈ range (B j) → P y ∈ range (F.meridianSystem j) ∪ range (F.coreLongitude j))
    (hinj : InjOn P (circleSet F.lower ∩ circleSet B)) :
    ∃ e : ↥(HeegaardFloer.torus (range ∘ F.lower) ∩ HeegaardFloer.torus (range ∘ B)) ≃
        ↥(HeegaardFloer.torus (range ∘ F.lower) ∩ HeegaardFloer.torus fun j =>
          range (F.middleSystem hε hε' j) ∩ M '' (P '' (circleSet F.lower ∩ circleSet B))),
      ∀ x (s u : Fin (t + 1) → ℝ),
        SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) = x.1 →
        SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = (e x).1 →
        ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
          windowCount (lo p) (hi p) (s (circ p)) = windowCount (lo p) (hi p) (u (circ p)) := by
  have hε1 : ε < 1 := by linarith [h.lt_half]
  set A := range ∘ F.lower with hA
  set C := fun j => range (F.middleSystem hε hε' j) ∩
    M '' (P '' (circleSet F.lower ∩ circleSet B)) with hC
  have hAd : Pairwise (Disjoint on A) := F.lower_disjoint
  have hCd : Pairwise (Disjoint on C) := fun i j hij =>
    (F.disjoint_middleSystem hε hε1 h.le_radius hij).mono inter_subset_left inter_subset_left
  -- the image of a crossing on a circle of either family
  have hTA : ∀ y ∈ circleSet F.lower ∩ circleSet B, ∀ k, y ∈ A k → M (P y) ∈ A k := by
    rintro y hy k ⟨u, hu⟩
    obtain ⟨hPy, ⟨θ, -, hθ⟩, -⟩ := hP y hy
    obtain ⟨θ', -, hθ'⟩ := (hM _ hPy).1
    obtain rfl := F.eq_of_lower_eq (hu.trans hθ.symm)
    exact ⟨_, hθ'⟩
  have hTB : ∀ y ∈ circleSet F.lower ∩ circleSet B, ∀ j, y ∈ range (B j) → M (P y) ∈ C j :=
    fun y hy j hj => ⟨(hM _ (hP y hy).1).2.2 j ((hP y hy).2.2 j hj), _, ⟨y, hy, rfl⟩, rfl⟩
  have hbij : BijOn (M ∘ P) ((⋃ k, A k) ∩ ⋃ k, (range ∘ B) k) ((⋃ k, A k) ∩ ⋃ k, C k) := by
    refine ⟨fun y hy => ?_, hMinj.comp hinj fun y hy => (hP y hy).1, ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy.2
      exact ⟨(hM _ (hP y hy).1).2.1.1, mem_iUnion.2 ⟨j, hTB y hy j hj⟩⟩
    · rintro z ⟨-, hz⟩
      obtain ⟨j, -, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_iUnion.1 hz
      exact ⟨y, hy, rfl⟩
  obtain ⟨e, he⟩ := HS.exists_generatorEquiv hAd hCd hbij
    fun y hy k => ⟨hTA y hy k, hTB y hy k⟩
  refine ⟨e, fun x s u hs hu p hp => ?_⟩
  set y := F.lower (circ p) (Circle.exp (s (circ p))) with hy'
  have hy : y ∈ circleSet F.lower ∩ circleSet B :=
    ⟨mem_iUnion.2 ⟨_, _, rfl⟩, HS.mem_iUnion_of_mk_mem (hs ▸ x.2.2) (circ p)⟩
  obtain ⟨hPy, ⟨θ, hθ, hθy⟩, -⟩ := hP y hy
  obtain ⟨φ, hφ, hφy⟩ := (hM _ hPy).1
  have hck : circ (P y) = circ p := F.eq_of_lower_eq hθy
  have himg := HS.eq_of_mk_eq_of_subordinate hAd
    (p := (M ∘ P) ∘ fun k => F.lower k (Circle.exp (s k)))
    (q := fun k => F.lower k (Circle.exp (u k)))
    (fun k => hTA _ ⟨mem_iUnion.2 ⟨_, _, rfl⟩, HS.mem_iUnion_of_mk_mem (hs ▸ x.2.2) k⟩ k ⟨_, rfl⟩)
    (fun k => ⟨_, rfl⟩) (((he x _ (fun k => ⟨_, rfl⟩) hs).symm).trans hu.symm)
  rw [hck] at hθy hφy
  exact windowCount_eq_of_mem_window h.isFarData hPy hp hck.symm hθ hφ
    (F.exp_eq_of_lower_eq hθy).symm
    (F.exp_eq_of_lower_eq ((congrFun himg (circ p)).symm.trans hφy.symm))

/-- **The generators of the middle filling** are those of the cores with the meridian and those of
the third family, in the same windows. -/
theorem exists_generatorEquiv (h : F.IsSmall Q K circ lo hi ch q hε hε') :
    ∃ e : ↥(HeegaardFloer.torus (range ∘ F.lower) ∩
          HeegaardFloer.torus (range ∘ F.meridianSystem)) ⊕
        ↥(HeegaardFloer.torus (range ∘ F.lower) ∩
          HeegaardFloer.torus (range ∘ F.longitudeSystem ε)) ≃
        ↥(HeegaardFloer.torus (range ∘ F.lower) ∩
          HeegaardFloer.torus (range ∘ F.middleSystem hε hε')),
      ∀ x (s u : Fin (t + 1) → ℝ),
        SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (s k))) =
          Sum.elim Subtype.val Subtype.val x →
        SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (u k))) = (e x).1 →
        ∀ p ∈ circleSet F.lower ∩ circleSet F.coarseSystem,
          windowCount (lo p) (hi p) (s (circ p)) = windowCount (lo p) (hi p) (u (circ p)) := by
  have hε1 : ε < 1 := by linarith [h.lt_half]
  set Z := circleSet F.lower ∩ circleSet F.coarseSystem with hZ
  obtain ⟨M, hMinj, hM⟩ := h.exists_middlePoint
  have hmer : ∀ {y}, y ∈ circleSet F.lower ∩ circleSet F.meridianSystem → y ∈ Z := fun hy =>
    ⟨hy.1, by rw [circleSet_coarseSystem]; exact Or.inl hy.2⟩
  obtain ⟨e₁, he₁⟩ := h.exists_equiv_of_windows hMinj hM (B := F.meridianSystem) id
    (fun y hy => ⟨hmer hy, (h.isFarData.window y (hmer hy)).2, fun j hj => Or.inl hj⟩)
    (injOn_id _)
  have hout : ∀ y ∈ circleSet F.lower ∩ circleSet (F.longitudeSystem ε),
      ∃ p ∈ circleSet F.lower ∩ circleSet F.coreLongitude,
        ∃ θ ∈ Ioo (lo p) (hi p), F.lower (circ p) (Circle.exp θ) = y := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨p, hp, rfl, θ, hθ, he⟩ := h.isThin.outside k φ (Or.inr hy')
    refine ⟨p, ⟨hp.1, ?_⟩, θ, hθ, by rw [he]⟩
    by_contra hn
    exact h.isThin.longitude_never p hp hn θ (Ioo_subset_Icc_self hθ) (by rw [he]; exact hy')
  choose! P hP θ hθ hθy using hout
  have hcore : ∀ {p}, p ∈ circleSet F.lower ∩ circleSet F.coreLongitude → p ∈ Z := fun hp =>
    ⟨hp.1, by rw [circleSet_coarseSystem]; exact Or.inr hp.2⟩
  have hPidx : ∀ y ∈ circleSet F.lower ∩ circleSet (F.longitudeSystem ε), ∀ j,
      y ∈ range (F.longitudeSystem ε j) → P y ∈ range (F.coreLongitude j) := by
    intro y hy j hj
    obtain ⟨j', hj'⟩ := mem_iUnion.1 (hP y hy).2
    have hz := (h.same_index _ (hcore (hP y hy)) _ (Ioo_subset_Icc_self (hθ y hy)) j'
      (Or.inr hj')).2
    rw [hθy y hy] at hz
    obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (F.disjoint_longitudeSystem hε h.lt_half hne) hj (hz hy.2)
    exact hj'
  obtain ⟨e₂, he₂⟩ := h.exists_equiv_of_windows hMinj hM (B := F.longitudeSystem ε) P
    (fun y hy => ⟨hcore (hP y hy), ⟨θ y, hθ y hy, hθy y hy⟩, fun j hj => Or.inr (hPidx y hy j hj)⟩)
    fun y hy y' hy' he => by
      obtain ⟨φ, -, -, huniq, -⟩ := h.isThin.longitude_once _ (hP y hy)
      have h₁ := huniq (θ y) (Ioo_subset_Icc_self (hθ y hy)) (by rw [hθy y hy]; exact hy.2)
      have h₂ := huniq (θ y') (by rw [he]; exact Ioo_subset_Icc_self (hθ y' hy'))
        (by rw [he, hθy y' hy']; exact hy'.2)
      rw [← hθy y hy, ← hθy y' hy', ← he, h₁, h₂]
  -- every crossing over the cores and the longitude is reached
  have hsurj : ∀ p ∈ circleSet F.lower ∩ circleSet F.coreLongitude,
      p ∈ P '' (circleSet F.lower ∩ circleSet (F.longitudeSystem ε)) := by
    intro p hp
    obtain ⟨φ, hφ, hmem, -⟩ := h.isThin.longitude_once p hp
    have hy : F.lower (circ p) (Circle.exp φ) ∈
        circleSet F.lower ∩ circleSet (F.longitudeSystem ε) := ⟨mem_iUnion.2 ⟨_, _, rfl⟩, hmem⟩
    refine ⟨_, hy, ?_⟩
    have e := hθy _ hy
    have hc := F.eq_of_lower_eq e
    rw [hc] at e
    exact h.isFarData.separated _ (hcore (hP _ hy)) p (hcore hp) hc _
      (Ioo_subset_Icc_self (hθ _ hy)) φ (Ioo_subset_Icc_self hφ)
      (F.exp_eq_of_lower_eq e)
  set G := ↥(HeegaardFloer.torus (range ∘ F.lower) ∩
    HeegaardFloer.torus (range ∘ F.middleSystem hε hε'))
  have hsub : ∀ X : Set S, HeegaardFloer.torus (fun j => range (F.middleSystem hε hε' j) ∩ X) ⊆
      HeegaardFloer.torus (range ∘ F.middleSystem hε hε') := by
    rintro X _ ⟨p, hp, rfl⟩
    exact ⟨p, fun j => (hp j).1, rfl⟩
  let f : _ ⊕ _ → G := Sum.elim (fun x => ⟨(e₁ x).1, (e₁ x).2.1, hsub _ (e₁ x).2.2⟩)
    (fun x => ⟨(e₂ x).1, (e₂ x).2.1, hsub _ (e₂ x).2.2⟩)
  -- the crossing over an axis is over one of them only
  have hsep : ∀ x y, (e₁ x).1 ≠ (e₂ y).1 := by
    intro x y he
    obtain ⟨a, ha, hax⟩ := (e₁ x).2.2
    obtain ⟨b, hb, hby⟩ := (e₂ y).2.2
    have hab := HS.eq_of_mk_eq_of_subordinate (F.disjoint_middleSystem hε hε1 h.le_radius)
      (fun j => (ha j).1) (fun j => (hb j).1) (hax.trans (he.trans hby.symm))
    obtain ⟨p, hp, hpa⟩ := (ha (Fin.last t)).2
    simp only [image_id] at hp
    obtain ⟨p', hp', hpb⟩ := (hb (Fin.last t)).2
    obtain ⟨z, hz, rfl⟩ := hp'
    obtain rfl : p = P z := hMinj (hmer hp) (hcore (hP z hz))
      (hpa.trans ((congrFun hab _).trans hpb.symm))
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
    obtain rfl : j = Fin.last t := by
      by_contra hne
      exact disjoint_left.1 (F.disjoint_middleSystem hε hε1 h.le_radius hne)
        ((hM _ (hmer hp)).2.2 j (Or.inl hj)) (hpa ▸ (ha _).1)
    obtain ⟨j', hj'⟩ := mem_iUnion.1 (hP z hz).2
    obtain rfl : j' = Fin.last t := by
      by_contra hne
      exact disjoint_left.1 (F.disjoint_middleSystem hε hε1 h.le_radius hne)
        ((hM _ (hmer hp)).2.2 j' (Or.inr hj')) (hpa ▸ (ha _).1)
    simp only [coreLongitude, Fin.snoc_last] at hj'
    exact F.notMem_longitude hp hj'
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, ?_⟩
  · rintro (x | x) (y | y) he <;> have he' := congrArg Subtype.val he <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr] at he'
    · exact congrArg Sum.inl (e₁.injective (Subtype.ext he'))
    · exact absurd he' (hsep x y)
    · exact absurd he'.symm (hsep y x)
    · exact congrArg Sum.inr (e₂.injective (Subtype.ext he'))
  · rintro ⟨v, hvA, hvC⟩
    obtain ⟨b, hb, rfl⟩ := id hvC
    obtain ⟨a, ha, hav⟩ := id hvA
    have hlow : ∀ j, b j ∈ circleSet F.lower := fun j =>
      HS.mem_iUnion_of_mk_mem (B := range ∘ F.lower) hvA j
    have hpre : ∀ j, ∃ p ∈ Z, M p = b j ∧
        p ∈ range (F.meridianSystem j) ∪ range (F.coreLongitude j) := by
      intro j
      obtain ⟨k, u, hu⟩ := mem_iUnion.1 (hlow j)
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
      have hmid : F.lower k (Circle.exp φ) ∈ circleSet (F.middleSystem hε hε') :=
        hu ▸ mem_iUnion.2 ⟨j, hb j⟩
      obtain ⟨p, hp, rfl, θ', hθ', he⟩ := h.isThin.outside k φ (Or.inl hmid)
      obtain ⟨θ₁, hθ₁, hM₁⟩ := (hM p hp).1
      obtain ⟨φ₀, -, -, huniq, -⟩ := h.isThin.middle_once p hp
      have hpb : M p = b j := by
        rw [← hu, ← he, ← hM₁, huniq θ' (Ioo_subset_Icc_self hθ') (by rw [he]; exact hmid),
          huniq θ₁ (Ioo_subset_Icc_self hθ₁) (by rw [hM₁]; exact (hM p hp).2.1.2)]
      have hpA := hp.2
      rw [circleSet_coarseSystem] at hpA
      obtain ⟨j', hj'⟩ : ∃ j', p ∈ range (F.meridianSystem j') ∪ range (F.coreLongitude j') :=
        hpA.elim (fun h => (mem_iUnion.1 h).imp fun _ => Or.inl)
          fun h => (mem_iUnion.1 h).imp fun _ => Or.inr
      obtain rfl : j' = j := by
        by_contra hne
        exact disjoint_left.1 (F.disjoint_middleSystem hε hε1 h.le_radius hne)
          ((hM p hp).2.2 j' hj') (hpb ▸ hb j)
      exact ⟨p, hp, hpb, hj'⟩
    choose p hp hpb hidx using hpre
    have hcores : ∀ i : Fin t, p i.castSucc ∈ range (F.meridianSystem i.castSucc) ∧
        p i.castSucc ∈ range (F.coreLongitude i.castSucc) := fun i => by
      have := hidx i.castSucc
      simp only [meridianSystem, coreLongitude, Fin.snoc_castSucc, union_self] at this ⊢
      exact ⟨this, this⟩
    rcases hidx (Fin.last t) with hl | hl
    · have hall : ∀ j, p j ∈ range (F.meridianSystem j) :=
        Fin.lastCases hl fun i => (hcores i).1
      obtain ⟨x, hx⟩ := e₁.surjective ⟨SymmetricProductSpace.mk b, hvA, b, fun j => ⟨hb j, p j,
        ⟨p j, ⟨(hp j).1, mem_iUnion.2 ⟨j, hall j⟩⟩, rfl⟩, hpb j⟩, rfl⟩
      exact ⟨Sum.inl x, Subtype.ext (congrArg Subtype.val hx :)⟩
    · have hall : ∀ j, p j ∈ range (F.coreLongitude j) :=
        Fin.lastCases hl fun i => (hcores i).2
      obtain ⟨x, hx⟩ := e₂.surjective ⟨SymmetricProductSpace.mk b, hvA, b, fun j => ⟨hb j, p j,
        hsurj _ ⟨(hp j).1, mem_iUnion.2 ⟨j, hall j⟩⟩, hpb j⟩, rfl⟩
      exact ⟨Sum.inr x, Subtype.ext (congrArg Subtype.val hx :)⟩
  · rintro (x | x) s u hs hu
    exacts [he₁ x s u hs hu, he₂ x s u hs hu]

end IsSmall

end TriangleFrame

end FloerAnalysis.Surgery
