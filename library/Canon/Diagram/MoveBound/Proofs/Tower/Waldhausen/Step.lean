/-
One step between levels from its four parts.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CutRetriangulate
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Bottom
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Ladder
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport

/-!
# The step between levels

A level is first matched in a subdivision of its target.  Then the target is bounded by spheres,
and the pieces are balls, or it has a cut, and the two sides are read in the subdivision of the
cut, the target is cut once and each side is pulled to the cut.  The new target and the old one
are placed in one space.

## Main results

* `LowDimensionalTopology.Tower.exists_step`: a step of a ladder from matching, target cuts, subdividing and
  pulling back.

This file contains auxiliary lemmas only.
-/

open Set Function Diagram NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open Topology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Two towers with ten in between. -/
theorem iteratedExp_add_ten_le {a b : ℕ} {x y : ℕ} (hy : y ≤ iteratedExp b x) :
    iteratedExp a (y + 10) ≤ iteratedExp (a + 4 + b) x := by
  have h : y + 10 ≤ iteratedExp 4 y := by
    rcases Nat.eq_zero_or_pos y with rfl | hy0
    · decide
    · have h1 := iteratedExp_mono_right 3 (show 1 ≤ y from hy0)
      have h2 := self_le_iteratedExp 3 y
      have h3 : 2 * iteratedExp 3 y ≤ iteratedExp 4 y := two_mul_iteratedExp_le 3 hy0
      have : iteratedExp 3 1 = 16 := by decide
      omega
  rw [add_assoc, iteratedExp_add a, iteratedExp_add 4]
  exact iteratedExp_mono_right a (h.trans (iteratedExp_mono_right 4 hy))

/-- The size of a cut retriangulation is six levels higher. -/
theorem retriangulation_size_le (x : ℕ) :
    5600 * (x * (x + 1) ^ 7) ≤ iteratedExp 6 x := by
  have h1 : x * (x + 1) ^ 7 ≤ 2 ^ ((x + 1) * 8) := by
    rw [pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8)
    rw [pow_succ' (x + 1) 7]
    exact Nat.mul_le_mul_right _ x.le_succ
  have h2 : (x + 1) * 8 + 13 ≤ 2 ^ (x + 10) := by
    have := Nat.lt_two_pow_self (n := x)
    rw [pow_add]
    omega
  have h3 : x + 10 ≤ iteratedExp 4 x := by
    simpa using iteratedExp_add_ten_le (a := 0) (b := 0) (x := x) (y := x) le_rfl
  calc 5600 * (x * (x + 1) ^ 7) ≤ 2 ^ 13 * 2 ^ ((x + 1) * 8) :=
        Nat.mul_le_mul (by norm_num) h1
    _ = 2 ^ ((x + 1) * 8 + 13) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ 2 ^ iteratedExp 4 x :=
        Nat.pow_le_pow_right two_pos (h2.trans (Nat.pow_le_pow_right two_pos h3))
    _ = iteratedExp 6 x := by rw [iteratedExp_succ 5, iteratedExp_succ 4]

/-- A space placed linearly, a set placed linearly in it and a further space go into one space
with one more coordinate than the largest. -/
theorem exists_placings {m a b : ℕ} (T : (Fin a → ℝ) →ₗ[ℝ] Fin m → ℝ) {K : Set (Fin a → ℝ)}
    (hT : InjOn T K) :
    ∃ (ι : (Fin m → ℝ) →ₗ[ℝ] Fin (max m (max a b) + 1) → ℝ)
      (κ : (Fin a → ℝ) → Fin (max m (max a b) + 1) → ℝ)
      (ι₁ : (Fin b → ℝ) →ₗ[ℝ] Fin (max m (max a b) + 1) → ℝ),
      Injective ι ∧ Injective κ ∧ Injective ι₁ ∧ EqOn κ (ι ∘ T) K := by
  classical
  set M := max m (max a b)
  have hm : m ≤ M := le_max_left _ _
  have ha : a ≤ M := (le_max_left a b).trans (le_max_right _ _)
  have hb : b ≤ M := (le_max_right a b).trans (le_max_right _ _)
  let place : ∀ {l}, l ≤ M → (Fin l → ℝ) →ₗ[ℝ] Fin (M + 1) → ℝ := fun h =>
    Function.ExtendByZero.linearMap ℝ (Fin.castSucc ∘ Fin.castLE h)
  have hval : ∀ {l} (h : l ≤ M) (x : Fin l → ℝ) (i : Fin (M + 1)),
      place h x i = Function.extend (Fin.castSucc ∘ Fin.castLE h) x 0 i := fun h x i => rfl
  have hinj : ∀ {l} (h : l ≤ M), Injective (place h) := fun h x y hxy => funext fun i => by
    have hi := congrFun hxy ((Fin.castSucc ∘ Fin.castLE h) i)
    have hc := (Fin.castSucc_injective M).comp (Fin.castLE_injective h)
    rwa [hval, hval, hc.extend_apply, hc.extend_apply] at hi
  have hlast : ∀ {l} (h : l ≤ M) (x : Fin l → ℝ), place h x (Fin.last M) = 0 := fun h x => by
    have hne : ¬ ∃ i, (Fin.castSucc ∘ Fin.castLE h) i = Fin.last M := fun ⟨i, hi⟩ =>
      (Fin.castLE h i).castSucc_lt_last.ne hi
    rw [hval, Function.extend_apply' _ _ _ hne, Pi.zero_apply]
  refine ⟨place hm, fun x => if x ∈ K then place hm (T x) else place ha x + Pi.single (Fin.last M) 1,
    place hb, hinj hm, fun x y hxy => ?_, hinj hb, fun x hx => if_pos hx⟩
  have hsep : ∀ (x : Fin m → ℝ) (y : Fin a → ℝ),
      place hm x ≠ place ha y + Pi.single (Fin.last M) 1 := fun x y he => by
    have := congrFun he (Fin.last M)
    simp [hlast] at this
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp only [hx, hy, if_true, if_false] at hxy
  · exact hT hx hy (hinj hm hxy)
  · exact absurd hxy (hsep _ _)
  · exact absurd hxy.symm (hsep _ _)
  · exact hinj ha (add_right_cancel hxy)

/-- A cut only sees the map of the old piece on its frontier. -/
theorem IsCutOver.congr {W : Type*} {L : ℕ} {B : Set W} {p : W → W}
    {X X₁ : Set (EuclideanSpace ℝ (Fin 3))} {g g' g₁ : EuclideanSpace ℝ (Fin 3) → W}
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsCutOver L B p X g X₁ g₁ q) (hg : EqOn g' g (frontier X)) :
    IsCutOver L B p X g' X₁ g₁ q :=
  { h with map_eq := fun x hx hq => (hg hq).trans (h.map_eq x hx hq) }

/-- **A step of a ladder.**  Matching (`hmatch`), cuts of targets (`htarget`), subdividing matched
pieces (`hsub`) and pulling back to a cut (`hpull`) give the step between levels. -/
theorem exists_step {cT c : ℕ} (hc : cT + 2110 ≤ c)
    (hmatch : ∀ (s : ℕ) (dY d d' : ℕ × List (List ℕ)) X X' g g' P P' f f' π π',
      IsTetrahedronList dY → (tetraList dY).length ≤ s → dY.1 ≤ s →
      IsPulledPiece s dY X g d P f π → IsPulledPiece s dY X' g' d' P' f' π' →
      ∃ (dR : ℕ × List (List ℕ)) (R : (Fin (dR.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ)
        (g₀ g₀' : EuclideanSpace ℝ (Fin 3) → Fin (dR.1 + 1) → ℝ),
        IsSubdividedTarget (iteratedExp 20 (s + 10)) dY dR R ∧
        EqOn g (R ∘ g₀) (frontier X) ∧ EqOn g' (R ∘ g₀') (frontier X') ∧
        (∃ e Q φ ω, IsMatchedPiece (iteratedExp 20 (s + 10)) dR X g₀ e Q φ ω) ∧
        ∃ e Q φ ω, IsMatchedPiece (iteratedExp 20 (s + 10)) dR X' g₀' e Q φ ω)
    (htarget : ∀ (k s : ℕ) (dY : ℕ × List (List ℕ)),
      IsTetrahedronList dY → (tetraList dY).length ≤ s → dY.1 ≤ s →
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY) →
      Manifold3.IsIrreducible (tetrahedraSpace dY) →
      (∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e) →
      HasLevelHeight k (tetrahedraSpace dY) →
      (∀ y ∈ edgeSet (tetrahedraSpace dY),
        Nonempty (connectedComponentIn (edgeSet (tetrahedraSpace dY)) y ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∨
      ∃ (d : ℕ × List (List ℕ)) (R : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ),
        IsSubdividedTarget (iteratedExp cT (s + 10)) dY d R ∧
        ∃ j < k, ∃ V y, IsTargetCut (iteratedExp cT (s + 10)) j d V y)
    (hsub : ∀ (s : ℕ) (dY dZ d : ℕ × List (List ℕ)) X g P f π
      (R : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ),
      IsTetrahedronList dY → (tetraList dY).length ≤ s → dY.1 ≤ s →
      IsSubdividedTarget s dY dZ R → IsMatchedPiece s dY X g d P f π →
      ∃ g' : EuclideanSpace ℝ (Fin 3) → Fin (dZ.1 + 1) → ℝ, EqOn g (R ∘ g') (frontier X) ∧
        ∃ d' P' f' π', IsMatchedPiece (iteratedExp 20 (s + 10)) dZ X g' d' P' f' π')
    (hpull : ∀ (s j : ℕ) (dY d : ℕ × List (List ℕ)) X g P f π
      (V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1))
      (y : Fin (tetraList dY).length × Fin 10 → ℕ) (dZ : ℕ × List (List ℕ))
      (Q : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ)
      (φ : tetrahedraSpace dZ ≃ₜ ↥(cutComplement V y))
      (L : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ),
      IsTetrahedronList dY → (tetraList dY).length ≤ s → dY.1 ≤ s →
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY) →
      (∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e) →
      Manifold3.IsIrreducible (tetrahedraSpace dY) →
      IsMatchedPiece s dY X g d P f π → IsTargetCut s j dY V y →
      IsTetrahedronList dZ → (tetraList dZ).length ≤ s → dZ.1 ≤ s →
      (∀ z, (φ z : Fin (dY.1 + 1) → ℝ) = L z) →
      (∀ l ∈ dZ.2, ∃ t, ∀ v : Fin (dZ.1 + 1), (v : ℕ) ∈ l →
        L (Pi.single v 1) ∈ placeMap V t '' stdSimplex ℝ (Fin 4)) →
      MapsTo Q (tetrahedraSpace dZ) (tetrahedraSpace dY) →
      SurjOn Q (tetrahedraSpace dZ) (tetrahedraSpace dY) →
      InjOn Q (tetrahedraSpace dZ \ Q ⁻¹' placedBand V y {0}) →
      (∀ (z : tetrahedraSpace dZ) i, Q z i = 0 ↔ L z i = 0) →
      (∀ w ∈ placedBand V y {0}, (tetrahedraSpace dZ ∩ Q ⁻¹' {w}).ncard = 2) →
      (∀ z : tetrahedraSpace dZ, (Q z ∈ placedBand V y {0} ↔
          (φ z : Fin (dY.1 + 1) → ℝ) ∈ placedBand V y {r | |r| ≤ 1 / 4}) ∧
        (Q z ∈ placedBand V y {0} ↔
          ∀ v, (z : Fin (dZ.1 + 1) → ℝ) v ≠ 0 → Q (Pi.single v 1) ∈ placedBand V y {0})) →
      ∃ (X₁ : Set (EuclideanSpace ℝ (Fin 3)))
        (g₁ : EuclideanSpace ℝ (Fin 3) → Fin (dZ.1 + 1) → ℝ)
        (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        (∀ {m : ℕ} (ι : (Fin (dY.1 + 1) → ℝ) → Fin m → ℝ)
          (ι₁ : (Fin (dZ.1 + 1) → ℝ) → Fin m → ℝ) (p : (Fin m → ℝ) → Fin m → ℝ),
          Injective ι → EqOn (p ∘ ι₁) (ι ∘ Q) (tetrahedraSpace dZ) →
          IsCutOver (iteratedExp 2048 (s + 10)) (ι '' edgeSet (tetrahedraSpace dY)) p X (ι ∘ g)
            X₁ (ι₁ ∘ g₁) q) ∧
        ∃ d₁ P₁ f₁ π₁, IsPulledPiece (iteratedExp 2048 (s + 10)) dZ X₁ g₁ d₁ P₁ f₁ π₁)
    (k s m : ℕ) (X X' : Set (EuclideanSpace ℝ (Fin 3)))
    (g g' : EuclideanSpace ℝ (Fin 3) → Fin m → ℝ) (hm : m ≤ s) (hI : IsLevel k s m X X' g g') :
    (∃ B, IsBallsOver (iteratedExp c s) B X g ∧ IsBallsOver (iteratedExp c s) B X' g') ∨
      ∃ j < k, ∃ m' ≤ iteratedExp c s, ∃ (ι : (Fin m → ℝ) → Fin m' → ℝ)
        (B : Set (Fin m' → ℝ)) (p : (Fin m' → ℝ) → Fin m' → ℝ)
        (X₁ X₁' : Set (EuclideanSpace ℝ (Fin 3)))
        (g₁ g₁' : EuclideanSpace ℝ (Fin 3) → Fin m' → ℝ)
        (q q' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        Injective ι ∧ IsCutOver (iteratedExp c s) B p X (ι ∘ g) X₁ g₁ q ∧
        IsCutOver (iteratedExp c s) B p X' (ι ∘ g') X₁' g₁' q' ∧
        IsLevel j (iteratedExp c s) m' X₁ X₁' g₁ g₁' := by
  obtain ⟨dY, ε, g₀, g₀', hε, hY, hlen, hlab, hman, hirr, hemb, hk, hg, hg',
    ⟨d, P, f, π, hp⟩, ⟨d', P', f', π', hp'⟩⟩ := id hI
  -- matched in a subdivision of the target
  obtain ⟨dR, R, a, a', hR, ha, ha', ⟨_, _, _, _, hq⟩, ⟨_, _, _, _, hq'⟩⟩ :=
    hmatch s dY d d' X X' g₀ g₀' P P' f f' π π' hY hlen hlab hp hp'
  obtain ⟨e⟩ := hR.exists_homeomorph
  obtain ⟨hmanR, hirrR, hembR⟩ := target_facts_of_homeomorph e.symm hman hirr hemb
  set s₁ := iteratedExp 20 (s + 10)
  rcases htarget k s₁ dR hR.isList hR.card_tetraList_le hR.card_label_le hmanR hirrR hembR
    (hk.of_homeomorph e.symm) with hsph | ⟨dC, R', hC, j, hj, V, y, hy⟩
  · obtain ⟨B, hB, hB'⟩ := hI.exists_isBallsOver (hq.toIsPulledPiece.balls_of_spheres hsph)
      (hq'.toIsPulledPiece.balls_of_spheres hsph)
    exact Or.inl ⟨B, hB.mono (self_le_iteratedExp c s), hB'.mono (self_le_iteratedExp c s)⟩
  -- both sides over the subdivision that carries the cut
  set s₂ := iteratedExp cT (s₁ + 10)
  have h₁₂ : s₁ ≤ s₂ := (Nat.le_add_right _ 10).trans (self_le_iteratedExp _ _)
  obtain ⟨b, hb, _, _, _, _, hr⟩ := hsub s₂ dR dC _ X a _ _ _ R' hR.isList
    (hR.card_tetraList_le.trans h₁₂) (hR.card_label_le.trans h₁₂) hC (hq.mono h₁₂)
  obtain ⟨b', hb', _, _, _, _, hr'⟩ := hsub s₂ dR dC _ X' a' _ _ _ R' hR.isList
    (hR.card_tetraList_le.trans h₁₂) (hR.card_label_le.trans h₁₂) hC (hq'.mono h₁₂)
  obtain ⟨e'⟩ := hC.exists_homeomorph
  obtain ⟨hmanC, hirrC, hembC⟩ := target_facts_of_homeomorph e'.symm hmanR hirrR hembR
  set s₃ := iteratedExp 20 (s₂ + 10)
  have h₂₃ : s₂ ≤ s₃ := (Nat.le_add_right _ 10).trans (self_le_iteratedExp _ _)
  -- the cut of the target
  obtain ⟨dZ, φ, L, Q, hZ, hZlen, hZlab, hφ, hmem, -, hQmaps, hQsurj, hQinj, hQtwo, hQsupp,
    -, hQband⟩ := exists_cut_retriangulation hy.label hy.numbers hy.weight_le
  rw [iUnion_placeMap_eq_space hC.isList hy.label] at hQmaps hQsurj
  set s₄ := iteratedExp 6 s₃
  have h₃₄ : s₃ ≤ s₄ := self_le_iteratedExp _ _
  have hsize : ∀ {K : ℕ}, K ≤ 5600 → K * ((tetraList dC).length * (s₂ + 1) ^ 7) ≤ s₄ :=
    fun {K} hK => (Nat.mul_le_mul hK (Nat.mul_le_mul (hC.card_tetraList_le.trans h₂₃)
      (Nat.pow_le_pow_left (Nat.add_le_add_right h₂₃ 1) 7))).trans (retriangulation_size_le s₃)
  have hZlen' := hZlen.trans (hsize (by norm_num))
  have hZlab' := hZlab.trans (hsize le_rfl)
  have h₂₄ := h₂₃.trans h₃₄
  obtain ⟨X₁, c₁, q, hcut, _, _, _, _, hn⟩ := hpull s₄ j dC _ X b _ _ _ V y dZ Q φ L hC.isList
    (hC.card_tetraList_le.trans h₂₄) (hC.card_label_le.trans h₂₄) hmanC hembC hirrC
    (hr.mono h₃₄) (hy.mono h₂₄) hZ hZlen' hZlab' hφ hmem hQmaps hQsurj hQinj hQsupp hQtwo hQband
  obtain ⟨X₁', c₁', q', hcut', _, _, _, _, hn'⟩ := hpull s₄ j dC _ X' b' _ _ _ V y dZ Q φ L
    hC.isList (hC.card_tetraList_le.trans h₂₄) (hC.card_label_le.trans h₂₄) hmanC hembC hirrC
    (hr'.mono h₃₄) (hy.mono h₂₄) hZ hZlen' hZlab' hφ hmem hQmaps hQsurj hQinj hQsupp hQtwo hQband
  -- the old and the new target in one space
  set T := ε ∘ₗ R ∘ₗ R'
  have hTi : InjOn T (tetrahedraSpace dC) := fun u hu v hv he =>
    hC.injOn hu hv (hR.injOn (hC.image_eq ▸ mem_image_of_mem R' hu)
      (hC.image_eq ▸ mem_image_of_mem R' hv) (hε he))
  obtain ⟨ι, κ, ι₁, hι, hκ, hι₁, hκT⟩ := exists_placings (b := dZ.1 + 1) T hTi
  have hp₁ : EqOn ((κ ∘ Q ∘ invFun ι₁) ∘ ι₁) (κ ∘ Q) (tetrahedraSpace dZ) := fun z _ => by
    simp [leftInverse_invFun hι₁ z]
  have hread : EqOn (ι ∘ g) (κ ∘ b) (frontier X) := fun z hz => by
    simp only [comp_apply, hκT (hr.toIsPulledPiece.map_mem_space hz), hg hz, ha hz, hb hz, T,
      LinearMap.comp_apply]
  have hread' : EqOn (ι ∘ g') (κ ∘ b') (frontier X') := fun z hz => by
    simp only [comp_apply, hκT (hr'.toIsPulledPiece.map_mem_space hz), hg' hz, ha' hz, hb' hz, T,
      LinearMap.comp_apply]
  -- the bounds
  set s₅ := iteratedExp 2048 (s₄ + 10)
  have h₄₅ : s₄ ≤ s₅ := (Nat.le_add_right _ 10).trans (self_le_iteratedExp _ _)
  have b₁ : s₁ ≤ iteratedExp 24 s := iteratedExp_add_ten_le (b := 0) (iteratedExp_zero s).ge
  have b₂ : s₂ ≤ iteratedExp (cT + 28) s := (iteratedExp_add_ten_le b₁).trans_eq (by ring_nf)
  have b₃ : s₃ ≤ iteratedExp (cT + 52) s := (iteratedExp_add_ten_le b₂).trans_eq (by ring_nf)
  have b₄ : s₄ ≤ iteratedExp (6 + (cT + 52)) s := by
    rw [iteratedExp_add 6]
    exact iteratedExp_mono_right 6 b₃
  have b₅ : s₅ ≤ iteratedExp c s :=
    (iteratedExp_add_ten_le b₄).trans (iteratedExp_le_iteratedExp (by omega) le_rfl)
  have hM : max m (max (dC.1 + 1) (dZ.1 + 1)) + 1 ≤ iteratedExp c s := by
    refine le_trans ?_ b₅
    have hbig : s₄ + 10 ≤ s₅ := self_le_iteratedExp _ _
    have := hC.card_label_le.trans h₂₄
    have : s ≤ s₄ :=
      (((Nat.le_add_right s 10).trans (self_le_iteratedExp _ _)).trans h₁₂).trans h₂₄
    omega
  refine Or.inr ⟨j, hj, _, hM, ι, κ '' edgeSet (tetrahedraSpace dC), κ ∘ Q ∘ invFun ι₁, X₁, X₁',
    ι₁ ∘ c₁, ι₁ ∘ c₁', q, q', hι, ((hcut κ ι₁ _ hκ hp₁).congr hread).mono b₅,
    ((hcut' κ ι₁ _ hκ hp₁).congr hread').mono b₅, IsLevel.mono ?_ b₅⟩
  obtain ⟨emb, hemb'⟩ := hembC
  obtain ⟨hmanZ, hirrZ, hembZ⟩ := target_facts_of_homeomorph φ.symm hy.isManifold hy.isIrreducible
    ⟨emb ∘ inclusion (cutComplement_subset_space hC.isList hy.label y),
      hemb'.comp (IsEmbedding.inclusion _)⟩
  exact ⟨dZ, ι₁, c₁, c₁', hι₁, hZ, hZlen'.trans h₄₅, hZlab'.trans h₄₅, hmanZ, hirrZ, hembZ,
    hy.height.of_homeomorph φ.symm, fun _ _ => rfl, fun _ _ => rfl, ⟨_, _, _, _, hn⟩,
    _, _, _, _, hn'⟩

end LowDimensionalTopology.Tower
