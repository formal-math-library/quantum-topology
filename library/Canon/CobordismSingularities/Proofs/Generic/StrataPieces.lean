import Canon.CobordismSingularities.Proofs.Generic.AdaptedPerturbation
import Canon.CobordismSingularities.Proofs.Generic.MemberPieces

/-!
# Immersed pieces of a doubled member with exact collars

A member with singularities at one parameter is, doubled, a set of submanifolds of positions and
times, one for each level, invariant under negating radials, each a product near the deeper
levels.  Every point has the feature, adapted coordinates of the position and the time, of a point
of a piece on which this feature is immersive: a level off the plateaus, or a level times the
line of its radial inside the band.  Tangent vectors of the piece lift to the point.

## Main definitions

* `CobordismSingularities.Generic.IsStratified k d e A`: the doubled levels with exact collars.
* `CobordismSingularities.Generic.timedFeature k d e N n`: the feature.

## Main results

* `CobordismSingularities.Generic.IsStratified.exists_piece`: each point over an immersed piece.
-/

open Set Canon Filter
open HigherBord (extendZero)
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Generic

variable {k N n : ℕ} {d e : ℕ → ℝ}

/-- A point of positions and times with only the positions of the level `i` kept. -/
def levelProj (k N n i : ℕ) :
    ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (fun p => if InLevel k i p then z.1 p else 0, z.2)
      map_add' := fun z z' => by
        refine Prod.ext (funext fun p => ?_) rfl
        by_cases h : InLevel k i p <;> simp [h]
      map_smul' := fun a z => by
        refine Prod.ext (funext fun p => ?_) rfl
        by_cases h : InLevel k i p <;> simp [h] }

/-- The projection to a level keeps its positions and clears the others. -/
@[simp]
theorem levelProj_fst (i : ℕ) (z : (Fin N → ℝ) × (Fin n → ℝ)) (p : Fin N) :
    (levelProj k N n i z).1 p = if InLevel k i p then z.1 p else 0 := rfl

/-- The projection to a level keeps the times. -/
@[simp]
theorem levelProj_snd (i : ℕ) (z : (Fin N → ℝ) × (Fin n → ℝ)) :
    (levelProj k N n i z).2 = z.2 := rfl

/-- Multiplying the positions by signs. -/
def signFlip (n : ℕ) (s : Fin N → ℝ) :
    ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (fun p => s p * z.1 p, z.2)
      map_add' := fun z z' => Prod.ext (funext fun p => mul_add _ _ _) rfl
      map_smul' := fun a z => Prod.ext (funext fun p => by simp [mul_left_comm]) rfl }

/-- Flipping multiplies each position by its sign. -/
@[simp]
theorem signFlip_fst (s : Fin N → ℝ) (z : (Fin N → ℝ) × (Fin n → ℝ)) (p : Fin N) :
    (signFlip n s z).1 p = s p * z.1 p := rfl

/-- Flipping keeps the times. -/
@[simp]
theorem signFlip_snd (s : Fin N → ℝ) (z : (Fin N → ℝ) × (Fin n → ℝ)) :
    (signFlip n s z).2 = z.2 := rfl

/-- Signs on the radials only. -/
def IsRadialSigns (k : ℕ) (s : Fin N → ℝ) : Prop :=
  ∀ p, (s p = 1 ∨ s p = -1) ∧ (k ≤ (p : ℕ) → s p = 1)

/-- The doubled levels of a member at one parameter: submanifolds of the right dimensions and
supports, invariant under negating radials, and over the levels above where their radials are
within the band, with all tangent vectors there lifting with any radial part. -/
structure IsStratified (k : ℕ) (e : ℕ → ℝ) (A : ℕ → Set ((Fin N → ℝ) × (Fin n → ℝ))) :
    Prop where
  isSubmanifold : ∀ j ≤ k, IsSubmanifold (n - j) (A j)
  support : ∀ j ≤ k, ∀ x ∈ A j, ∀ p : Fin N, ¬ InLevel k j p → x.1 p = 0
  signFlip_mem : ∀ j ≤ k, ∀ x ∈ A j, ∀ s, IsRadialSigns k s → signFlip n s x ∈ A j
  levelProj_mem : ∀ j i, j < i → i ≤ k → ∀ x ∈ A j, ∀ ρ : Fin N, (ρ : ℕ) = k - i →
    x.1 ρ ^ 2 ≤ e i → levelProj k N n i x ∈ A i ∧
      ∀ u ∈ tangentSpan (A i) (levelProj k N n i x), ∀ a : ℝ,
        ∃ w ∈ tangentSpan (A j) x, levelProj k N n i w = u ∧ w.1 ρ = a

/-- The feature: the adapted coordinates of the position, with squared radials, and the time. -/
def timedFeature (k : ℕ) (d e : ℕ → ℝ) (N n : ℕ) (z : (Fin N → ℝ) × (Fin n → ℝ)) :
    (Fin N → ℝ) × (Fin n → ℝ) :=
  (evenCoords k d e N z.1, z.2)

/-- The feature is smooth. -/
theorem contDiff_timedFeature (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (he : ∀ i ∈ Finset.Icc 1 k, 0 < e i) : ContDiff ℝ ∞ (timedFeature k d e N n) :=
  ((contDiff_evenCoords hd he).comp contDiff_fst).prodMk contDiff_snd

/-- The derivative of the feature, part by part. -/
theorem fderiv_timedFeature (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (he : ∀ i ∈ Finset.Icc 1 k, 0 < e i) (z u : (Fin N → ℝ) × (Fin n → ℝ)) :
    fderiv ℝ (timedFeature k d e N n) z u = (fderiv ℝ (evenCoords k d e N) z.1 u.1, u.2) := by
  have h : HasFDerivAt (timedFeature k d e N n)
      (((fderiv ℝ (evenCoords k d e N) z.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _)) z :=
    ((((contDiff_evenCoords hd he).differentiable (by simp)) z.1).hasFDerivAt.comp z
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [h.fderiv]
  rfl

/-- Lines with equal features to one side of the origin have equal derivatives of the feature. -/
theorem fderiv_timedFeature_eq_of_lines (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (he : ∀ i ∈ Finset.Icc 1 k, 0 < e i) {x w y u : (Fin N → ℝ) × (Fin n → ℝ)} {s : Set ℝ}
    (hs : UniqueDiffWithinAt ℝ s 0)
    (h : ∀ᶠ t in 𝓝[s] (0 : ℝ),
      timedFeature k d e N n (x + t • w) = timedFeature k d e N n (y + t • u))
    (h0 : timedFeature k d e N n x = timedFeature k d e N n y) :
    fderiv ℝ (timedFeature k d e N n) x w = fderiv ℝ (timedFeature k d e N n) y u := by
  have hline : ∀ z v : (Fin N → ℝ) × (Fin n → ℝ),
      HasDerivWithinAt (fun t : ℝ => timedFeature k d e N n (z + t • v))
        (fderiv ℝ (timedFeature k d e N n) z v) s 0 := fun z v => by
    have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hF := ((contDiff_timedFeature (n := n) hd he).differentiable (by simp)
      (z + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl
    simpa [Function.comp_def] using (hF.hasDerivWithinAt (s := s))
  exact hs.eq_deriv _ ((hline x w).congr_of_eventuallyEq
    (h.mono fun t ht => ht.symm) (by simpa using h0.symm)) (hline y u)

/-- A linear map killing a set kills its tangent vectors. -/
theorem eq_zero_of_mem_tangentSpan {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set ((Fin N → ℝ) × (Fin n → ℝ))} {z : (Fin N → ℝ) × (Fin n → ℝ)} (hz : z ∈ S)
    (L : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] V) (hL : ∀ y ∈ S, L y = 0)
    {u : (Fin N → ℝ) × (Fin n → ℝ)} (hu : u ∈ tangentSpan S z) : L u = 0 := by
  have h : EqOn L (0 : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] V) (tangentConeAt ℝ S z) :=
    (L.hasFDerivWithinAt (s := S) (x := z)).unique_on
      ((hasFDerivWithinAt_const (0 : V) z S).congr hL (hL z hz))
  refine (Submodule.span_le (p := LinearMap.ker (L : ((Fin N → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] V))).2
    (fun v hv => ?_) hu
  exact h hv

/-- A linear map of one set into another maps tangent vectors to tangent vectors. -/
theorem map_mem_tangentSpan {S T : Set ((Fin N → ℝ) × (Fin n → ℝ))}
    (L : ((Fin N → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ)) (hL : MapsTo L S T)
    {z u : (Fin N → ℝ) × (Fin n → ℝ)} (hu : u ∈ tangentSpan S z) :
    L u ∈ tangentSpan T (L z) := by
  let L' : ((Fin N → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (Fin N → ℝ) × (Fin n → ℝ) := L
  have h : L' u ∈ (tangentSpan S z).map L' :=
    Submodule.mem_map_of_mem hu
  rw [tangentSpan, Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨v, hv, rfl⟩
  exact tangentConeAt_mono hL.image_subset
    ((L.hasFDerivWithinAt (s := S) (x := z)).mapsTo_tangent_cone hv)

/-- A submanifold in the kernel of a coordinate times a line across it is a submanifold of one
dimension more. -/
theorem isSubmanifold_addLine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    {S : Set V} (hS : IsSubmanifold m S) (v : V) (ℓ : V →L[ℝ] ℝ) (hv : ℓ v = 1)
    (h0 : ∀ y ∈ S, ℓ y = 0) : IsSubmanifold (m + 1) {z | z - ℓ z • v ∈ S} := by
  intro p hp
  obtain ⟨c, hc⟩ := hS _ hp
  have hsub : Continuous fun z => z - ℓ z • v := by fun_prop
  have hinit : Continuous (Fin.init : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
    continuous_pi fun j => continuous_apply _
  have hinit' : ContDiff ℝ ∞ (Fin.init : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
    contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _
  have hline : ∀ x : Fin (m + 1) → ℝ, Fin.init x ∈ c.domain →
      ℓ (c.param (Fin.init x) + x (Fin.last m) • v) = x (Fin.last m) ∧
        c.param (Fin.init x) + x (Fin.last m) • v -
          ℓ (c.param (Fin.init x) + x (Fin.last m) • v) • v = c.param (Fin.init x) := by
    intro x hx
    have h : ℓ (c.param (Fin.init x) + x (Fin.last m) • v) = x (Fin.last m) := by
      rw [map_add, map_smul, h0 _ (c.param_mem _ hx).1, hv, zero_add, smul_eq_mul, mul_one]
    exact ⟨h, by rw [h, add_sub_cancel_right]⟩
  refine ⟨
    { domain := {x | Fin.init x ∈ c.domain}
      source := {z | z - ℓ z • v ∈ c.source}
      param := fun x => c.param (Fin.init x) + x (Fin.last m) • v
      coord := fun z => Fin.snoc (c.coord (z - ℓ z • v)) (ℓ z)
      isOpen_domain := c.isOpen_domain.preimage hinit
      isOpen_source := c.isOpen_source.preimage hsub
      contDiffOn_param := (c.contDiffOn_param.comp hinit'.contDiffOn fun x hx => hx).add
        (((contDiff_apply ℝ ℝ (Fin.last m)).smul contDiff_const).contDiffOn)
      contDiffOn_coord := contDiffOn_pi.2 fun j => ?_
      param_mem := fun x hx => ?_
      coord_mem := fun z hz => ?_
      coord_param := fun x hx => ?_
      param_coord := fun z hz => ?_ }, hc⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using ℓ.contDiff.contDiffOn
    · exact ((contDiff_apply ℝ ℝ j).comp_contDiffOn (c.contDiffOn_coord.comp
        (contDiff_id.sub (ℓ.contDiff.smul contDiff_const)).contDiffOn fun z hz => hz)).congr
        fun z _ => by simp [Function.comp_def]
  · show _ - _ • v ∈ S ∧ _ - _ • v ∈ c.source
    rw [(hline x hx).2]
    exact c.param_mem _ hx
  · show Fin.init (Fin.snoc (c.coord (z - ℓ z • v)) (ℓ z) : Fin (m + 1) → ℝ) ∈ c.domain
    rw [Fin.init_snoc]
    exact c.coord_mem _ hz
  · show Fin.snoc (c.coord _) (ℓ _) = x
    rw [(hline x hx).2, (hline x hx).1, c.coord_param _ hx, Fin.snoc_init_self]
  · show c.param (Fin.init (Fin.snoc _ _ : Fin (m + 1) → ℝ)) +
        (Fin.snoc _ _ : Fin (m + 1) → ℝ) (Fin.last m) • v = z
    rw [Fin.init_snoc, Fin.snoc_last, c.param_coord _ hz, sub_add_cancel]

/-- Positions with the levels above out of their bands, and possibly one radial between its two
widths, are off the plateaus. -/
theorem mem_orthantPiece (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (hde : ∀ i ∈ Finset.Icc 1 k, d i ≤ e i) {i : ℕ} (S : Set ℕ) {x : Fin N → ℝ}
    (hS : ∀ p ∈ S, InLevel k i p ∨ (p = k - i ∧ i ∈ Finset.Icc 1 k))
    (hpos : ∀ p : Fin N, (p : ℕ) < k → 0 ≤ x p) (hsupp : ∀ p : Fin N, (p : ℕ) ∉ S → x p = 0)
    (hown : k - i ∈ S → i ∈ Finset.Icc 1 k →
      d i < extendZero N (squareFin k N x) (k - i))
    (habove : ∀ l, i < l → l ≤ k → e l < extendZero N (squareFin k N x) (k - l)) :
    x ∈ orthantPiece k d e N S := by
  refine ⟨hpos, hsupp, fun p hp => ?_, fun p hp l hl => ?_⟩
  · unfold extendZero
    split
    · next h =>
      unfold squareFin
      split <;> simp [hsupp ⟨p, h⟩ hp]
    · rfl
  · obtain ⟨hl₁, hlk⟩ := Finset.mem_Icc.1 hl
    unfold weight
    by_cases hpl : p = k - l
    · rw [if_pos hpl]
      refine switch_pos (hd l hl) ?_
      rcases hS p hp with hin | ⟨hpi, hi⟩
      · rcases hin with ⟨_, hlt⟩ | ⟨hk', -⟩
        · exact lt_of_le_of_lt (hde l hl) (habove l (by omega) hlk)
        · omega
      · obtain ⟨hi₁, hik⟩ := Finset.mem_Icc.1 hi
        obtain rfl : l = i := by omega
        exact hown (hpi ▸ hp) hi
    · rw [if_neg hpl]
      split
      · exact one_pos
      · next hnin =>
        refine switch_pos ((hd l hl).trans_le (hde l hl)) (habove l ?_ hlk)
        by_contra hle
        push Not at hle
        rcases hS p hp with hin | ⟨hpi, hi⟩
        · exact hnin (hin.mono hle)
        · obtain ⟨hi₁, hik⟩ := Finset.mem_Icc.1 hi
          exact hnin (Or.inl ⟨by omega, by omega⟩)

/-- The pieces: each level, and each level above the bottom times the line of its radial. -/
def stratumPiece (k : ℕ) (A : ℕ → Set ((Fin N → ℝ) × (Fin n → ℝ))) :
    Fin (k + 1) × Bool → Set ((Fin N → ℝ) × (Fin n → ℝ))
  | (i, false) => A i
  | (i, true) =>
    if h : 1 ≤ (i : ℕ) ∧ k - i < N then
      {z | z - z.1 ⟨k - i, h.2⟩ • ((Pi.single ⟨k - i, h.2⟩ 1, 0) :
        (Fin N → ℝ) × (Fin n → ℝ)) ∈ A i}
    else A i

/-- The dimensions of the pieces. -/
def stratumDim (k N n : ℕ) : Fin (k + 1) × Bool → ℕ
  | (i, false) => n - i
  | (i, true) => if 1 ≤ (i : ℕ) ∧ k - i < N then n - i + 1 else n - i

/-- The pieces have dimension at most that of the times. -/
theorem stratumDim_le (hkn : k ≤ n) (a : Fin (k + 1) × Bool) : stratumDim k N n a ≤ n := by
  obtain ⟨i, b⟩ := a
  have := i.2
  cases b <;> simp only [stratumDim] <;> (try split) <;> omega

variable {A : ℕ → Set ((Fin N → ℝ) × (Fin n → ℝ))}

/-- The pieces are submanifolds. -/
theorem IsStratified.isSubmanifold_stratumPiece (h : IsStratified k e A) (a : Fin (k + 1) × Bool) :
    IsSubmanifold (stratumDim k N n a) (stratumPiece k A a) := by
  obtain ⟨i, b⟩ := a
  have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.1 i.2
  cases b
  · exact h.isSubmanifold i hi
  · simp only [stratumDim, stratumPiece]
    by_cases hc : 1 ≤ (i : ℕ) ∧ k - i < N
    · rw [dif_pos hc, if_pos hc]
      exact isSubmanifold_addLine (h.isSubmanifold i hi) _
        ((ContinuousLinearMap.proj (⟨k - i, hc.2⟩ : Fin N)).comp (ContinuousLinearMap.fst ℝ _ _))
        (by simp) fun y hy => h.support i hi y hy _ (by
          rintro (⟨_, h2⟩ | ⟨h1, -⟩)
          · simp only at h2; omega
          · simp only at h1; omega)
    · rw [dif_neg hc, if_neg hc]
      exact h.isSubmanifold i hi

/-- The tangent spaces of pieces lie in their supports. -/
theorem IsStratified.tangent_support (h : IsStratified k e A) {i : ℕ} (hi : i ≤ k)
    {y u : (Fin N → ℝ) × (Fin n → ℝ)} (hy : y ∈ A i) (hu : u ∈ tangentSpan (A i) y) (p : Fin N)
    (hp : ¬ InLevel k i p) : u.1 p = 0 :=
  eq_zero_of_mem_tangentSpan hy
    ((ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℝ _ _))
    (fun z hz => h.support i hi z hz p hp) hu

/-- The feature is immersive on a tangent space supported off the plateaus. -/
theorem eq_zero_of_fderiv_timedFeature (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (he : ∀ i ∈ Finset.Icc 1 k, 0 < e i) {S : Set ℕ} {y u : (Fin N → ℝ) × (Fin n → ℝ)}
    (hy : y.1 ∈ orthantPiece k d e N S) (hu : ∀ p : Fin N, (p : ℕ) ∉ S → u.1 p = 0)
    (h : fderiv ℝ (timedFeature k d e N n) y u = 0) : u = 0 := by
  rw [fderiv_timedFeature hd he] at h
  exact Prod.ext (eq_zero_of_fderiv_evenCoords hd he hy hu (congrArg (fun q => q.1) h :))
    (congrArg (fun q => q.2) h :)

/-- Equal levels, and radials of the level within the band with equal switched squares, give
equal features. -/
theorem timedFeature_eq_of_collar {i : ℕ} (hi : i ∈ Finset.Icc 1 k) (he : 0 < e i)
    {z z' : (Fin N → ℝ) × (Fin n → ℝ)} {ρ : Fin N} (hρ : (ρ : ℕ) = k - i)
    (hp : levelProj k N n i z = levelProj k N n i z') (hr : z.1 ρ ^ 2 ≤ e i)
    (hr' : z'.1 ρ ^ 2 ≤ e i)
    (hrad : z.1 ρ ^ 2 * switch (d i) (z.1 ρ ^ 2) = z'.1 ρ ^ 2 * switch (d i) (z'.1 ρ ^ 2)) :
    timedFeature k d e N n z = timedFeature k d e N n z' := by
  have hρk : (ρ : ℕ) < k := by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    omega
  have hsq : ∀ x : Fin N → ℝ, extendZero N (squareFin k N x) (k - i) = x ρ ^ 2 := fun x => by
    rw [← hρ]
    simp [extendZero, squareFin, hρk]
  refine Prod.ext (evenCoords_eq_of_collar hi he (fun p hlev => ?_) ?_ ?_ ?_)
    (congrArg (fun q => q.2) hp :)
  · have h1 := congrFun (congrArg Prod.fst hp) p
    simpa [levelProj_fst, hlev] using h1
  all_goals simp only [hsq]
  exacts [hr, hr', hrad]

/-- Signs on the radials do not change the feature. -/
theorem timedFeature_signFlip {s : Fin N → ℝ} (hs : IsRadialSigns k s)
    (z : (Fin N → ℝ) × (Fin n → ℝ)) :
    timedFeature k d e N n (signFlip n s z) = timedFeature k d e N n z := by
  refine Prod.ext (evenCoords_eq_of_sq fun p => ?_) rfl
  split
  · rcases (hs p).1 with h | h <;> simp [h]
  · next hp => simp [(hs p).2 (not_lt.1 hp)]

/-- A folded point is over an immersed piece, by descent to the deepest level whose band it is
in. -/
theorem IsStratified.exists_piece_of_nonneg (h : IsStratified k e A) (hkN : k ≤ N)
    (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) (hde : ∀ i ∈ Finset.Icc 1 k, d i ≤ e i) {j : ℕ}
    (hj : j ≤ k) {x : (Fin N → ℝ) × (Fin n → ℝ)} (hx : x ∈ A j)
    (hnn : ∀ p : Fin N, (p : ℕ) < k → 0 ≤ x.1 p) :
    ∃ a, ∃ y ∈ stratumPiece k A a,
      (∀ u ∈ tangentSpan (stratumPiece k A a) y,
        fderiv ℝ (timedFeature k d e N n) y u = 0 → u = 0) ∧
      timedFeature k d e N n y = timedFeature k d e N n x ∧
      ∀ u ∈ tangentSpan (stratumPiece k A a) y, ∃ w ∈ tangentSpan (A j) x, w.2 = u.2 ∧
        fderiv ℝ (timedFeature k d e N n) x w = fderiv ℝ (timedFeature k d e N n) y u := by
  classical
  have he : ∀ i ∈ Finset.Icc 1 k, 0 < e i := fun i hi => (hd i hi).trans_le (hde i hi)
  have hsq : ∀ (z : Fin N → ℝ) (l : ℕ) (hl : l ∈ Finset.Icc 1 k) (hlt : k - l < N),
      extendZero N (squareFin k N z) (k - l) = z ⟨k - l, hlt⟩ ^ 2 := fun z l hl hlt => by
    have hlk : l ≤ k := (Finset.mem_Icc.1 hl).2
    have := (Finset.mem_Icc.1 hl).1
    simp [extendZero, squareFin, hlt, show k - l < k by omega]
  let L := (Finset.Icc (j + 1) k).filter fun l => extendZero N (squareFin k N x.1) (k - l) ≤ e l
  by_cases hL : L.Nonempty
  swap
  · refine ⟨(⟨j, by omega⟩, false), x, hx, fun u hu hu0 => ?_, rfl, fun u hu => ⟨u, hu, rfl, rfl⟩⟩
    refine eq_zero_of_fderiv_timedFeature hd he (S := {p | InLevel k j p}) ?_
      (fun p hp => h.tangent_support hj hx hu p hp) hu0
    refine mem_orthantPiece hd hde _ (fun p hp => Or.inl hp) hnn (fun p hp =>
      h.support j hj x hx p hp)
      (fun hm hi => absurd hm ?_) fun l hjl hlk => ?_
    · have := Finset.mem_Icc.1 hi
      rintro (⟨_, _⟩ | ⟨_, _⟩) <;> omega
    · exact lt_of_not_ge fun hle =>
        hL ⟨l, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hjl, hlk⟩, hle⟩⟩
  -- the deepest level whose band contains the point
  set i := L.max' hL with hidef
  obtain ⟨hi, hie⟩ := Finset.mem_filter.1 (L.max'_mem hL)
  obtain ⟨hji, hik⟩ := Finset.mem_Icc.1 hi
  have hi1 : i ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨by omega, hik⟩
  have hlt : k - i < N := by omega
  set ρ : Fin N := ⟨k - i, hlt⟩ with hρdef
  have hρk : (ρ : ℕ) < k := show k - i < k by omega
  have hρ : ¬ InLevel k i ρ := by rintro (⟨_, h2⟩ | ⟨h1, -⟩) <;> simp only [ρ] at * <;> omega
  have hxe : x.1 ρ ^ 2 ≤ e i := by rw [← hsq x.1 i hi1 hlt]; exact hie
  obtain ⟨hmem, hlift⟩ := h.levelProj_mem j i (by omega) hik x hx ρ rfl hxe
  have hidem : ∀ z, levelProj k N n i (levelProj k N n i z) = levelProj k N n i z := fun z => by
    refine Prod.ext (funext fun p => ?_) rfl
    by_cases hp : InLevel k i p <;> simp [hp]
  have habove : ∀ y : Fin N → ℝ, (∀ p : Fin N, InLevel k i p → y p = x.1 p) →
      ∀ l, i < l → l ≤ k → e l < extendZero N (squareFin k N y) (k - l) := fun y hy l hil hlk => by
    have hl : l ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨by omega, hlk⟩
    rw [hsq y l hl (by omega), hy _ (inLevel_radial hil hlk)]
    refine lt_of_not_ge fun hle => ?_
    have hmem : l ∈ L := Finset.mem_filter.2
      ⟨Finset.mem_Icc.2 ⟨by omega, hlk⟩, by rwa [hsq x.1 l hl (by omega)]⟩
    have := L.le_max' l hmem
    omega
  by_cases hxd : x.1 ρ ^ 2 ≤ d i
  · -- on the plateau only the point of the deeper level is seen
    have hzero : (levelProj k N n i x).1 ρ = 0 := by simp [hρ]
    have key : ∀ z : (Fin N → ℝ) × (Fin n → ℝ), z.1 ρ = x.1 ρ →
        timedFeature k d e N n z = timedFeature k d e N n (levelProj k N n i z) := fun z hz => by
      have h0 : (levelProj k N n i z).1 ρ = 0 := by simp [hρ]
      refine timedFeature_eq_of_collar hi1 (he i hi1) rfl (hidem z).symm (hz ▸ hxe) ?_ ?_
      · rw [h0]; simpa using (he i hi1).le
      · rw [hz, h0, switch_of_le (hd i hi1) hxd]; simp
    refine ⟨(⟨i, by omega⟩, false), _, hmem, fun u hu hu0 => ?_, (key x rfl).symm, fun u hu => ?_⟩
    · refine eq_zero_of_fderiv_timedFeature hd he (S := {p | InLevel k i p}) ?_
        (fun p hp => h.tangent_support hik hmem hu p hp) hu0
      refine mem_orthantPiece hd hde _ (fun p hp => Or.inl hp) (fun p hp => ?_)
        (fun p hp => h.support i hik _ hmem p hp) (fun hm _ => absurd hm hρ)
        (habove _ fun p hp => by simp [hp])
      rw [levelProj_fst]
      split
      exacts [hnn p hp, le_rfl]
    · obtain ⟨w, hw, hwu, hwρ⟩ := hlift u hu 0
      refine ⟨w, hw, (congrArg Prod.snd hwu :), ?_⟩
      refine fderiv_timedFeature_eq_of_lines hd he (s := univ) uniqueDiffWithinAt_univ
        (Eventually.of_forall fun t => ?_) (key x rfl)
      rw [key (x + t • w) (by simp [hwρ]), map_add, map_smul, hwu]
  · -- in the band the deeper level and the radial are seen
    let v : (Fin N → ℝ) × (Fin n → ℝ) := (Pi.single ρ 1, 0)
    let y := levelProj k N n i x + x.1 ρ • v
    have hPv : levelProj k N n i v = 0 := by
      refine Prod.ext (funext fun p => ?_) rfl
      rw [levelProj_fst]
      split
      · next hp =>
        have hne : p ≠ ρ := fun e' => hρ (e' ▸ hp)
        simp [v, hne]
      · rfl
    have hPy : levelProj k N n i y = levelProj k N n i x := by
      simp [y, hidem, hPv]
    have hyρ : y.1 ρ = x.1 ρ := by simp [y, v, hρ]
    have hpiece : stratumPiece k A (⟨i, by omega⟩, true) = {z | z - z.1 ρ • v ∈ A i} :=
      dif_pos ⟨show 1 ≤ i by omega, hlt⟩
    refine ⟨(⟨i, by omega⟩, true), y, ?_, ?_⟩
    · rw [hpiece]
      show y - y.1 ρ • v ∈ A i
      rw [hyρ, show y - x.1 ρ • v = levelProj k N n i x from add_sub_cancel_right _ _]
      exact hmem
    rw [hpiece]
    let S : Set ℕ := {p | InLevel k i p ∨ p = k - i}
    have hmemB : y ∈ {z : (Fin N → ℝ) × (Fin n → ℝ) | z - z.1 ρ • v ∈ A i} := by
      show y - y.1 ρ • v ∈ A i
      rw [hyρ, show y - x.1 ρ • v = levelProj k N n i x from add_sub_cancel_right _ _]
      exact hmem
    have hsuppB : ∀ z : (Fin N → ℝ) × (Fin n → ℝ), z - z.1 ρ • v ∈ A i →
        ∀ p : Fin N, (p : ℕ) ∉ S → z.1 p = 0 := fun z hz p hp => by
      have h1 := h.support i hik _ hz p fun hlev => hp (Or.inl hlev)
      have hne : p ≠ ρ := fun e' => hp (Or.inr (congrArg Fin.val e'))
      simpa [v, hne] using h1
    have hmaps : MapsTo (levelProj k N n i) {z | z - z.1 ρ • v ∈ A i} (A i) := fun z hz => by
      have e1 : levelProj k N n i z = levelProj k N n i (z - z.1 ρ • v) := by simp [hPv]
      have e2 : levelProj k N n i (z - z.1 ρ • v) = z - z.1 ρ • v := by
        refine Prod.ext (funext fun p => ?_) rfl
        rw [levelProj_fst]
        split
        · rfl
        · next hp => exact (h.support i hik _ hz p hp).symm
      rw [e1, e2]
      exact hz
    refine ⟨fun u hu hu0 => ?_, ?_, fun u hu => ?_⟩
    · refine eq_zero_of_fderiv_timedFeature hd he (S := S) ?_ (fun p hp =>
        eq_zero_of_mem_tangentSpan hmemB
          ((ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℝ _ _))
          (fun z hz => hsuppB z hz p hp) hu) hu0
      refine mem_orthantPiece hd hde _ (fun p hp => hp.imp id fun e' => ⟨e', hi1⟩) (fun p hp => ?_)
        (hsuppB y hmemB) (fun _ _ => ?_) (habove _ fun p hp => ?_)
      · rcases eq_or_ne p ρ with rfl | hne
        · rw [hyρ]; exact hnn _ hρk
        · simp only [y, v, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
            Pi.single_eq_of_ne hne, smul_zero, add_zero, levelProj_fst]
          split
          exacts [hnn p hp, le_rfl]
      · rw [hsq y.1 i hi1 hlt]
        show d i < y.1 ρ ^ 2
        rw [hyρ]
        exact not_le.1 hxd
      · have hne : p ≠ ρ := fun e' => hρ (e' ▸ hp)
        simp [y, v, hne, hp]
    · exact timedFeature_eq_of_collar hi1 (he i hi1) rfl hPy (hyρ ▸ hxe) hxe (by rw [hyρ])
    · obtain ⟨w, hw, hwu, hwρ⟩ := hlift (levelProj k N n i u)
        (hPy ▸ map_mem_tangentSpan _ hmaps hu) (u.1 ρ)
      refine ⟨w, hw, (congrArg Prod.snd hwu :), ?_⟩
      -- the lines stay in the band to one side
      have h0 : timedFeature k d e N n x = timedFeature k d e N n y :=
        timedFeature_eq_of_collar hi1 (he i hi1) rfl hPy.symm hxe (hyρ ▸ hxe) (by rw [hyρ])
      let r := x.1 ρ
      let a := u.1 ρ
      have hr0 : 0 < r := lt_of_le_of_ne (hnn _ hρk) fun hz => hxd (by
        rw [show x.1 ρ = 0 from hz.symm]; simpa using (hd i hi1).le)
      let s : Set ℝ := if 0 ≤ a then Iic 0 else Ici 0
      have hs : UniqueDiffWithinAt ℝ s 0 := by
        simp only [s]; split
        exacts [uniqueDiffWithinAt_Iic 0, uniqueDiffWithinAt_Ici 0]
      have hband : ∀ᶠ t in 𝓝[s] (0 : ℝ), (r + t * a) ^ 2 ≤ e i := by
        have hc : Tendsto (fun t : ℝ => r + t * a) (𝓝[s] 0) (𝓝 r) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds ?_
          simpa using ((continuous_id.mul continuous_const).const_add r).tendsto (0 : ℝ)
        filter_upwards [hc (eventually_gt_nhds hr0), self_mem_nhdsWithin] with t ht hts
        have ht : 0 < r + t * a := ht
        have hta : t * a ≤ 0 := by
          simp only [s] at hts
          split at hts
          · next ha => exact mul_nonpos_of_nonpos_of_nonneg hts ha
          · next ha => exact mul_nonpos_of_nonneg_of_nonpos hts (not_le.1 ha).le
        exact (pow_le_pow_left₀ ht.le (by linarith) 2).trans hxe
      refine fderiv_timedFeature_eq_of_lines hd he hs (hband.mono fun t ht => ?_) h0
      have hxt : (x + t • w).1 ρ = r + t * a := by simp [r, a, hwρ]
      have hyt : (y + t • u).1 ρ = r + t * a := by simp [r, a, hyρ]
      refine timedFeature_eq_of_collar hi1 (he i hi1) rfl ?_ (hxt ▸ ht) (hyt ▸ ht) (by rw [hxt,
        hyt])
      simp [map_add, map_smul, hwu, hPy]

/-- **Every point is over an immersed piece.** For widths inside the bands of a stratified set
each point has the feature of a point of a piece where this is immersive, and the tangent vectors
of the piece lift to it with the same times and derivative of the feature. -/
theorem IsStratified.exists_piece (h : IsStratified k e A) (hkN : k ≤ N)
    (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) (hde : ∀ i ∈ Finset.Icc 1 k, d i ≤ e i) {j : ℕ}
    (hj : j ≤ k) {x : (Fin N → ℝ) × (Fin n → ℝ)} (hx : x ∈ A j) :
    ∃ a, ∃ y ∈ stratumPiece k A a,
      (∀ u ∈ tangentSpan (stratumPiece k A a) y,
        fderiv ℝ (timedFeature k d e N n) y u = 0 → u = 0) ∧
      timedFeature k d e N n y = timedFeature k d e N n x ∧
      ∀ u ∈ tangentSpan (stratumPiece k A a) y,
        ∃ w ∈ tangentSpan (A j) x, w.2 = u.2 ∧
          fderiv ℝ (timedFeature k d e N n) x w = fderiv ℝ (timedFeature k d e N n) y u := by
  classical
  have he : ∀ i ∈ Finset.Icc 1 k, 0 < e i := fun i hi => (hd i hi).trans_le (hde i hi)
  let s : Fin N → ℝ := fun p => if (p : ℕ) < k ∧ x.1 p < 0 then -1 else 1
  have hs : IsRadialSigns k s := fun p => by
    refine ⟨?_, fun hp => if_neg fun hc => absurd hc.1 (not_lt.2 hp)⟩
    by_cases hc : (p : ℕ) < k ∧ x.1 p < 0 <;> simp [s, hc]
  have hinv : ∀ z, signFlip n s (signFlip n s z) = z := fun z => by
    refine Prod.ext (funext fun p => ?_) rfl
    rcases (hs p).1 with h' | h' <;> simp [h']
  obtain ⟨a, y, hy, himm, hyx, hw⟩ := h.exists_piece_of_nonneg hkN hd hde hj
    (h.signFlip_mem j hj x hx s hs) fun p hp => by
      by_cases hc : x.1 p < 0
      · simp [s, hp, hc, hc.le]
      · simp [s, hc, not_lt.1 hc]
  refine ⟨a, y, hy, himm, hyx.trans (timedFeature_signFlip hs x), fun u hu => ?_⟩
  obtain ⟨w, hw', hw2, hwd⟩ := hw u hu
  refine ⟨signFlip n s w, ?_, hw2, ?_⟩
  · have hm := map_mem_tangentSpan (S := A j) (T := A j) (signFlip n s)
      (fun z hz => h.signFlip_mem j hj z hz s hs) hw'
    rwa [hinv] at hm
  · rw [← hwd]
    refine (fderiv_timedFeature_eq_of_lines hd he (s := univ) uniqueDiffWithinAt_univ
      (Eventually.of_forall fun t => ?_) (timedFeature_signFlip hs x)).symm
    conv_rhs => rw [← timedFeature_signFlip hs, map_add, map_smul, hinv]

end CobordismSingularities.Generic
