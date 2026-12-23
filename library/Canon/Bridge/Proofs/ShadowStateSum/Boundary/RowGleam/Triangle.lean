/-
Twice the framing of a triangle and its halves, as turns along its sides.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.Corner
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.Sides

/-!
# The turns of a triangle

Round the rim of a triangle the angle of the turned pictures turns as often as the framing says.
Seen at the pairs of the three corners, moved along the sides by the isotopies of the edges, twice
this number and the halves of the bands of the triangle add up to the turns of the pairs along the
sides, the triangle listed positively.

Route: `two_mul_turns_add` with the corners `IsCornerRim.turnsAlong_pair`, whose edge terms cancel
those of the moving pairs, and `exists_sidePath`.

## Main results

* `Canon.ShadowRow.IsRowCharts.two_mul_add_rowHalves`: the turns of a triangle.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)
open scoped Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- For a sum along the sides that is odd in the direction, any positive listing gives the value
of another turned round. -/
theorem cyclicSum_eq {T : SimplicialComplex ℝ E}
    (ε : T.RegionOrientation) {e : E → E → ℝ} (hanti : ∀ u w, u ≠ w → e w u = -e u w)
    {a b c p q r : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hε : ε.toFun ![a, b, c] = -1)
    (hset : ({p, q, r} : Finset E) = {a, b, c}) (hε' : ε.toFun ![p, q, r] = 1) :
    e p q + e q r + e r p = -(e a b + e b c + e c a) := by
  obtain ⟨hpq, hpr, hqr, -⟩ := isOrderedFace_triple.1 (isOrderedFace_of_eq_one ε hε')
  have hp : p = a ∨ p = b ∨ p = c := by
    simpa using (hset ▸ (by simp) : p ∈ ({a, b, c} : Finset E))
  have hq : q = a ∨ q = b ∨ q = c := by
    simpa using (hset ▸ (by simp) : q ∈ ({a, b, c} : Finset E))
  have hr : r = a ∨ r = b ∨ r = c := by
    simpa using (hset ▸ (by simp) : r ∈ ({a, b, c} : Finset E))
  have c₁ : ε.toFun ![b, c, a] = -1 := by rw [toFun_cyclic ε a b c]; exact hε
  have c₂ : ε.toFun ![c, a, b] = -1 := by rw [toFun_cyclic ε b c a]; exact c₁
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hpq
      | exact absurd rfl hpr
      | exact absurd rfl hqr
      | (rw [hε] at hε'; exact absurd hε' (by decide))
      | (rw [c₁] at hε'; exact absurd hε' (by decide))
      | (rw [c₂] at hε'; exact absurd hε' (by decide))
      | linarith [hanti _ _ hab, hanti _ _ hac, hanti _ _ hbc]

variable {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}
  {A : E → Bool → Set E} {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
  {reg : RowBlock ε F → Set E} {face : RowJoint ε F → Set E}
  {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ} {rim : RowBlock ε F → Fin 10 → Set E}
  {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  {φ : Triangle (restrict K X) → Circle → E} {chart : Triangle (restrict K X) → ℂ × Circle → E}
  {lo hi : RowBlock ε F → Fin 10 → ℝ} {place turn : RowBlock ε F → Fin 10 → ℝ → ℝ}
  {base : RowBlock ε F → Fin 10 → E → Circle}

omit [Nonempty (Triangle (restrict K X))] in
/-- The corners of a rim listed as `a b c` from the corner in the middle. -/
theorem isCornerRim_listing {Δ : Triangle (restrict K X)} {a b c : E} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hΔ : Δ.1 = {a, b, c})
    (hchart : ∀ (s : ℝ) w, chart Δ (Circle.exp (2 * π * s), w) =
      piecePoint K Δ.1 (triangleRim a b c s) (φ Δ w)) :
    IsCornerRim chart φ Δ a b c 0 ∧ IsCornerRim chart φ Δ b c a (1 / 3) ∧
      IsCornerRim chart φ Δ c a b (2 / 3) := by
  refine ⟨⟨hab, hac, hbc, ?_, fun s w => by rw [hchart, add_zero]⟩,
    ⟨hbc, hab.symm, hac.symm, ?_, fun s w => ?_⟩, ⟨hac.symm, hbc.symm, hab, ?_, fun s w => ?_⟩⟩
  · rw [hΔ]; ext; simp; tauto
  · rw [hΔ]; ext; simp; tauto
  · rw [hchart, triangleRim_rotate hab hac]
  · rw [hΔ]; ext; simp; tauto
  · rw [hchart, triangleRim_rotate hbc hab.symm, triangleRim_rotate hab hac, add_assoc]
    norm_num

open Classical in
/-- **Twice the framing and the halves are the turns along the sides.**  Here the base of each band
is the coordinate `ν` of the fibre turned by an angle, and `n` is the number of turns of the angle
of the turned pictures round the rim. -/
theorem IsRowCharts.two_mul_add_rowHalves [FiniteDimensional ℝ E] [Fintype (RowBlock ε F)]
    (hC : IsRowCharts P A φ chart lo hi place turn base)
    (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
    (hK : IsSpineComplex (restrict K X)) (hKfin : K.faces.Finite)
    {H H' : RowBlock ε F → Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ}
    (hiso : ∀ ξ k, IsFaceIsotopy (blockPattern ε F ξ).arcs (blockArcSet ε F ξ) k (H ξ k) (H' ξ k))
    (hsym : ∀ ξ k t, IsSlotSymmetry (trueSlots K X ε F ξ k) (H ξ k t) (H' ξ k t))
    (hid : ∀ ξ k, (∀ v y, k ∈ blockFingers ε F ξ → fingerKey ε F ξ k = .inr (v, y) →
      ¬WellOrderingRel v y) → H ξ k = fun _ => id)
    {Ang : Triangle (restrict K X) → Circle × Circle → Circle}
    (hAng : ∀ ξ, ∀ j ∈ blockArcSet ε F ξ, ∀ t ∈ Icc (lo ξ j) (hi ξ j), ∀ w : Circle,
      (Ang (arcStrand ε F ξ j).1 (Circle.exp (2 * π * t), w) : ℂ) =
        blockTurn (blockPattern ε F ξ).arcs (H ξ) j (place ξ j t)
          ((Circle.exp (2 * π * turn ξ j t) * base ξ j (φ (arcStrand ε F ξ j).1 w) : Circle) : ℂ))
    (hedge : ∀ v w, ({v, w} : Finset E) ∈ (restrict K X).faces → WellOrderingRel v w →
      IsEdgeIsotopy K X A v w (edgePath coord H' v w))
    {Δ : Triangle (restrict K X)} (hφ : Continuous (φ Δ))
    (hφ' : BijOn (φ Δ) univ (levelFibre K X Δ.1))
    (hfull : ∀ u ∈ Δ.1, ∀ b, ∀ x ∈ levelPiece K X Δ.1, fibrePoint K Δ.1 x ∈ A u b ↔ x ∈ A u b)
    (hcont : Continuous (Ang Δ)) {n : ℤ}
    (hturn : ∃ α : ℝ → ℝ, Continuous α ∧
      (∀ t, Circle.exp (2 * π * α t) = Ang Δ (Circle.exp (2 * π * t), 1)) ∧
        ∀ t, α (t + 1) = α t + n)
    {ν : E → Circle} (hν : ContinuousOn ν (levelFibre K X Δ.1))
    (hν' : BijOn ν (levelFibre K X Δ.1) univ)
    (hsense : ∀ ξ, ∀ j ∈ blockArcSet ε F ξ, (arcStrand ε F ξ j).1 = Δ →
      ∃ f : E → ℝ, ContinuousOn f (levelFibre K X Δ.1) ∧
        ∀ z ∈ levelFibre K X Δ.1, base ξ j z = ν z * Circle.exp (f z))
    {p q r : E} (hpqr : Δ.1 = {p, q, r}) (hε : ε.toFun ![p, q, r] = 1) :
    2 * (n : ℝ) + (rowHalves ε F Δ : ℝ) =
      edgeTurns K X A ν (edgePath coord H') p q Δ.1 + edgeTurns K X A ν (edgePath coord H') q r Δ.1 +
        edgeTurns K X A ν (edgePath coord H') r p Δ.1 := by
  obtain ⟨a, b, c, hab, hac, hbc, hΔ, hεabc, hchart⟩ := hC.listing Δ
  obtain ⟨hr₀, hr₁, hr₂⟩ := isCornerRim_listing hab hac hbc hΔ hchart
  -- the coordinate of the circle
  let e : Circle ≃ₜ Circle := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun w => ν (φ Δ w))
      ⟨fun w w' he => hφ'.injOn (mem_univ w) (mem_univ w')
          (hν'.injOn (hφ'.mapsTo (mem_univ w)) (hφ'.mapsTo (mem_univ w')) he),
        fun z => by
          obtain ⟨y, hy, rfl⟩ := hν'.surjOn (mem_univ z)
          obtain ⟨w, -, rfl⟩ := hφ'.surjOn hy
          exact ⟨w, rfl⟩⟩)
    (hν.comp_continuous hφ fun w => hφ'.mapsTo (mem_univ w))
  have he : ∀ w, e w = ν (φ Δ w) := fun w => rfl
  let 𝒜 : ℝ → Circle → Circle := fun s w => Ang Δ (Circle.exp (2 * π * s), e.symm w)
  have h𝒜 : Continuous (uncurry 𝒜) := hcont.comp
    (((show Continuous fun s : ℝ => Circle.exp (2 * π * s) by fun_prop).comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd))
  have hper : ∀ s w, 𝒜 (s + 1) w = 𝒜 s w := fun s w => by
    simp only [𝒜, exp_turns_eq_of_eq_add (x := s + 1) (y := s) 1 (by norm_num)]
  have h𝒜ν : ∀ s, ∀ w, 𝒜 s (ν (φ Δ w)) = Ang Δ (Circle.exp (2 * π * s), w) := fun s w => by
    simp only [𝒜, ← he, e.symm_apply_apply]
  -- a band, and the stage in its middle
  obtain ⟨ξ₀, -, j₀, hj₀, hΔ₀, -, -, -, -⟩ :=
    hr₀.exists_band hK.card_le hφ' hC h (s := 1 / 3) ⟨by norm_num, by norm_num⟩
  obtain ⟨hle₀, -, hpc, hp₀, hp₁⟩ := hC.segment ξ₀ j₀ hj₀
  obtain ⟨s₀, hs₀, hhalf⟩ := intermediate_value_Icc hle₀ hpc
    (show (1 / 2 : ℝ) ∈ Icc (place ξ₀ j₀ (lo ξ₀ j₀)) (place ξ₀ j₀ (hi ξ₀ j₀)) from
      ⟨by linarith, by linarith⟩)
  obtain ⟨f₀, hf₀, hbase⟩ := hsense ξ₀ j₀ hj₀ hΔ₀
  let g : Circle → ℝ := fun w => turn ξ₀ j₀ s₀ + f₀ (φ Δ (e.symm w)) / (2 * π)
  have hg : Continuous g := continuous_const.add ((hf₀.comp_continuous
    (hφ.comp e.symm.continuous) fun w => hφ'.mapsTo (mem_univ _)).div_const _)
  have h₀ : ∀ w, 𝒜 s₀ w = w ^ (1 : ℤ) * Circle.exp (2 * π * g w) := fun w => by
    have hA := hAng ξ₀ j₀ hj₀ s₀ hs₀ (e.symm w)
    rw [hΔ₀] at hA
    simp only [𝒜, eq_circleTurn_of_blockTurn (hiso ξ₀) hj₀ hA, hhalf,
      heightTime_near (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num),
      heightTime_far (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num), circleTurn_zero (hiso ξ₀ _).zero]
    rw [hbase _ (hφ'.mapsTo (mem_univ _)), zpow_one, ← he, e.apply_symm_apply,
      mul_left_comm, ← Circle.exp_add]
    congr 2
    simp only [g]
    field_simp
  obtain ⟨α, hα, hαe, hαp⟩ := hturn
  -- the pair of each corner
  have hpairs : ∀ v ∈ Δ.1, ∃ u₀ u₁ : Circle, u₀ ≠ u₁ ∧
      ∀ w, φ Δ w ∈ A v true ∩ A v false ↔ w = u₀ ∨ w = u₁ := fun v hv => by
    obtain ⟨a', c', τ, hr⟩ : ∃ a' c' τ, IsCornerRim chart φ Δ a' v c' τ := by
      rw [hΔ] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      exacts [⟨_, _, _, hr₂⟩, ⟨_, _, _, hr₀⟩, ⟨_, _, _, hr₁⟩]
    obtain ⟨ξ, hξ, j, hj, hjΔ, -⟩ :=
      hr.exists_band hK.card_le hφ' hC h (s := 1 / 3) ⟨by norm_num, by norm_num⟩
    subst hjΔ
    have hbc := (hC.continuousOn_base ξ j hj).comp_continuous hφ fun w => hφ'.mapsTo (mem_univ w)
    have hbi : Injective fun w => base ξ j (φ (arcStrand ε F ξ j).1 w) := fun w w' he =>
      hφ'.injOn (mem_univ w) (mem_univ w')
        (hC.injOn_base ξ j hj (hφ'.mapsTo (mem_univ w)) (hφ'.mapsTo (mem_univ w')) he)
    have hbs : ∀ z, ∃ w, base ξ j (φ (arcStrand ε F ξ j).1 w) = z :=
      Circle.surjective_of_continuous_of_injective hbc hbi
    obtain ⟨u₀, hu₀⟩ := hbs 1
    obtain ⟨u₁, hu₁⟩ := hbs (-1)
    refine ⟨u₀, u₁, fun e => ?_, fun w => ?_⟩
    · subst e
      have := congrArg (Subtype.val : Circle → ℂ) (hu₀.symm.trans hu₁)
      norm_num at this
    rw [← hξ, ← hC.base_im_iff ξ j hj _ (hφ'.mapsTo (mem_univ w))]
    constructor
    · intro him
      have hn := Complex.normSq_apply ((base ξ j (φ (arcStrand ε F ξ j).1 w) : Circle) : ℂ)
      rw [Circle.normSq_coe, him, mul_zero, add_zero] at hn
      rcases mul_self_eq_one_iff.1 hn.symm with hre | hre
      · exact .inl (hbi ((Subtype.ext (Complex.ext (by simpa using hre) (by simpa using him))).trans
          hu₀.symm))
      · exact .inr (hbi ((Subtype.ext (Complex.ext (by simpa using hre) (by simpa using him))).trans
          hu₁.symm))
    · rintro (rfl | rfl)
      · simp [hu₀]
      · simp [hu₁]
  choose u₀ u₁ hu hpair using hpairs
  have hfib : ∀ v (hv : v ∈ Δ.1), levelFibre K X Δ.1 ∩ (A v true ∩ A v false) =
      {φ Δ (u₀ v hv), φ Δ (u₁ v hv)} := fun v hv => by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz, hzA⟩
      obtain ⟨w, -, rfl⟩ := hφ'.surjOn hz
      rcases (hpair v hv w).1 hzA with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · rintro z (rfl | rfl)
      exacts [⟨hφ'.mapsTo (mem_univ _), (hpair v hv _).2 (.inl rfl)⟩,
        ⟨hφ'.mapsTo (mem_univ _), (hpair v hv _).2 (.inr rfl)⟩]
  have hfibne : ∀ v (hv : v ∈ Δ.1), φ Δ (u₀ v hv) ≠ φ Δ (u₁ v hv) := fun v hv e =>
    hu v hv (hφ'.injOn (mem_univ _) (mem_univ _) e)
  -- the corners in their order and the paths between them
  set V : Fin 3 → E := ![b, c, a] with hV
  have hVmem : ∀ k, V k ∈ Δ.1 := fun k => by rw [hΔ]; fin_cases k <;> simp [hV]
  have hVne : ∀ k, V k ≠ V (k + 1) := fun k => by
    fin_cases k <;> simp [hV, hbc, hac.symm, hab]
  set st : Fin 4 → ℝ := ![1 / 6, 1 / 2, 5 / 6, 7 / 6] with hst
  choose x hx hx0 hx1 hxne hxturn hxB using fun k => exists_sidePath hK.card_le hKfin (hVne k)
    ⟨Δ.2.1, hVmem k, Δ.2.2⟩ (hVmem (k + 1)) hfull hedge hν hν'.injOn
    (hfib _ (hVmem k)) (hfibne _ (hVmem k)) (hfib _ (hVmem (k + 1))) (hfibne _ (hVmem (k + 1)))
  have hnext : ∀ k, ∃ π' : Equiv.Perm (Fin 2), ∀ i, x k i 1 = x (k + 1) (π' i) 0 := fun k => by
    have he : ({x k 0 1, x k 1 1} : Set Circle) = {x (k + 1) 0 0, x (k + 1) 1 0} :=
      (hx1 k).trans (hx0 (k + 1)).symm
    rcases pair_eq_pair_iff.1 he with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
    · exact ⟨1, fun i => by fin_cases i <;> assumption⟩
    · exact ⟨Equiv.swap 0 1, fun i => by fin_cases i <;> simpa using by assumption⟩
  obtain ⟨st0, st1, st2, st3⟩ : st 0 = 1 / 6 ∧ st 1 = 1 / 2 ∧ st 2 = 5 / 6 ∧ st 3 = 7 / 6 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have key := two_mul_turns_add h𝒜 hper hg h₀ (w₀ := e 1) (n := n) hα
    (fun s => by simp only [𝒜, e.symm_apply_apply]; exact hαe s) hαp (a := st)
    (by rw [st3, st0]; norm_num) hx hnext
  -- the corner terms and the moving terms
  set M : ℝ → E → E → ℝ := fun s v w =>
    edgeTurns K X A (fun z => 𝒜 s (ν z)) (edgePath coord H') v w Δ.1
  set HS : E → ℝ := fun v => ∑ ξ with blockVertex ε F ξ = v, ∑ j : BlockBand ε F ξ,
    if bandTriangle ε F ξ j = Δ then ((blockShape ε F ξ).halves j : ℝ) else 0
  have hmove : ∀ k, turnsAlong (fun σ => 𝒜 (st k.succ) (x k 0 σ) * 𝒜 (st k.succ) (x k 1 σ)) 0 1 =
      M (st k.succ) (V k) (V (k + 1)) := fun k =>
    hxB k (𝒜 (st k.succ)) _ (h𝒜.comp (continuous_const.prodMk continuous_id)) fun z _ => rfl
  have hfix : ∀ k (f : ℝ → Circle → Circle),
      ({x k 0 0, x k 1 0} : Set Circle) = {ν (φ Δ (u₀ _ (hVmem k))), ν (φ Δ (u₁ _ (hVmem k)))} →
      ∀ s, f s (x k 0 0) * f s (x k 1 0) =
        f s (ν (φ Δ (u₀ _ (hVmem k)))) * f s (ν (φ Δ (u₁ _ (hVmem k)))) := fun k f he s => by
    rcases pair_eq_pair_iff.1 he with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁]
    exact mul_comm _ _
  have hcorner : ∀ (k : Fin 3) {a' c' : E} {τ : ℝ}, IsCornerRim chart φ Δ a' (V k) c' τ →
      st k.castSucc = 1 / 6 + τ → st k.succ = 1 / 2 + τ →
      turnsAlong (fun s => 𝒜 s (x k 0 0) * 𝒜 s (x k 1 0)) (st k.castSucc) (st k.succ) =
        -HS (V k) - (if WellOrderingRel (V k) c' then M (st k.succ) (V k) c' else 0) +
          (if WellOrderingRel (V k) a' then M (st k.castSucc) (V k) a' else 0) := by
    intro k a' c' τ hr e₀ e₁
    have := hr.turnsAlong_pair hK h hC hφ' hiso hsym hid hAng (hfull _ (hVmem k))
      (hu _ (hVmem k)) (hpair _ (hVmem k)) hcont (νa := fun z => 𝒜 (1 / 6 + τ) (ν z))
      (νc := fun z => 𝒜 (1 / 2 + τ) (ν z)) (fun w => h𝒜ν _ w) fun w => h𝒜ν _ w
    rw [e₀, e₁]
    refine (congrArg (fun f => turnsAlong f _ _) (funext fun s => ?_)).trans (this.trans ?_)
    · rw [hfix k 𝒜 (hx0 k) s, h𝒜ν, h𝒜ν]
    · simp only [HS, M]
      congr 1
      · congr 1
        split_ifs with hlt
        · rw [edgeTurns_of_rel hlt]
        · rfl
      · split_ifs with hlt
        · rw [edgeTurns_of_rel hlt]
        · rfl
  have hM : ∀ s v w, v ≠ w →
      M s v w = (if WellOrderingRel v w then M s v w else 0) -
        (if WellOrderingRel w v then M s w v else 0) := fun s v w hne => by
    rcases trichotomous_of WellOrderingRel v w with hlt | he | hgt
    · rw [if_pos hlt, if_neg (asymm hlt), sub_zero]
    · exact absurd he hne
    · rw [if_neg (asymm hgt), if_pos hgt, zero_sub]
      exact edgeTurns_swap hne.symm
  have hMper : ∀ v w, M (7 / 6) v w = M (1 / 6) v w := fun v w => by
    simp only [M, 𝒜, exp_turns_eq_of_eq_add (x := 7 / 6) (y := 1 / 6) 1 (by norm_num)]
  -- the halves of the three corners
  have hhalves : (rowHalves ε F Δ : ℝ) = HS b + HS c + HS a := by
    have hrest : ∀ ξ, blockVertex ε F ξ ∉ Δ.1 → ∀ j : BlockBand ε F ξ,
        bandTriangle ε F ξ j ≠ Δ := fun ξ hξ j e => by
      obtain ⟨y, hy⟩ := exists_isNode_blockVertex ε F ξ
      obtain ⟨t⟩ := exists_vertexTree ε F hK hy
      exact hξ (e ▸ t.mem_bandTriangle hK ⟨ξ, rfl⟩ j)
    set S : RowBlock ε F → ℝ := fun ξ => ∑ j : BlockBand ε F ξ,
      if bandTriangle ε F ξ j = Δ then ((blockShape ε F ξ).halves j : ℝ) else 0
    have hsum : (rowHalves ε F Δ : ℝ) = ∑ ξ, S ξ := by
      rw [rowHalves_eq_sum]
      push_cast
      rfl
    have h1 : ∑ ξ, S ξ = ∑ v ∈ Δ.1, HS v := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ξ => blockVertex ε F ξ ∈ Δ.1),
        Finset.sum_eq_zero (s := Finset.univ.filter fun ξ => ¬blockVertex ε F ξ ∈ Δ.1)
          fun ξ hξ => Finset.sum_eq_zero fun j _ => if_neg (hrest ξ (Finset.mem_filter.1 hξ).2 j),
        add_zero, ← Finset.sum_fiberwise_of_maps_to (g := fun ξ => blockVertex ε F ξ) (t := Δ.1)
          fun ξ hξ => (Finset.mem_filter.1 hξ).2]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.filter_filter]
      exact Finset.sum_congr (Finset.filter_congr fun ξ _ =>
        ⟨fun h => h.2, fun h => ⟨h.symm ▸ hv, h⟩⟩) fun _ _ => rfl
    rw [hsum, h1, hΔ, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    ring
  simp only [Fin.sum_univ_three, hmove, hxturn] at key
  rw [hcorner 0 hr₀ (show st 0 = _ by rw [st0]; norm_num) (show st 1 = _ by rw [st1]; norm_num),
    hcorner 1 hr₁ (show st 1 = _ by rw [st1]; norm_num) (show st 2 = _ by rw [st2]; norm_num),
    hcorner 2 hr₂ (show st 2 = _ by rw [st2]; norm_num) (show st 3 = _ by rw [st3]; norm_num)]
    at key
  simp only [hV, hst, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
    show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl, show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl, Matrix.cons_val, Int.cast_one, one_mul,
    hMper] at key
  have m1 := hM (1 / 2) b c hbc
  have m2 := hM (5 / 6) c a hac.symm
  have m3 := hM (1 / 6) a b hab
  rw [cyclicSum_eq ε (fun u w hne => edgeTurns_swap hne) hab hac hbc hεabc
    (hpqr.symm.trans hΔ) hε, hhalves]
  linarith

end Canon.ShadowRow

end
