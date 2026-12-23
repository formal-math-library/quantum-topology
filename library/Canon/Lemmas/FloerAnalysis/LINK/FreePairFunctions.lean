/-
The product and the twisted sum of the two points of a free pair in a disc of the coordinate.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeNeckModel
import Canon.Lemmas.FloerAnalysis.EN.PreimageCount

/-!
# The two points in the disc

Near a crossing a tuple has two points in a disc of the coordinate, with values `a`, `w`.  The
path of a free neck model keeps their product, is the complex structure on the other points and,
where `a w` is of the order of `t ^ 40` and the others are near a crossing tuple, keeps
`β(‖w‖) a + β(‖a‖) w` too: where this sum is not linear the tuple is in the middle of the zone.

## Main definitions

* `FloerAnalysis.Link.discValues`: the values of the coordinate at the points in a disc.
* `FloerAnalysis.Link.pairSum`: the twisted sum of a multiset of numbers.

## Main results

* `FloerAnalysis.Link.IsFreeNeckModel.apply_pair`: the other points and the product.
* `FloerAnalysis.Link.IsFreeNeckModel.apply_pairSum`: the twisted sum.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d : ℕ}

open Classical in
/-- The values of the coordinate at the points of a tuple in the disc of radius `δ`. -/
def discValues (c : BoundaryCoordinates X 1) (δ : ℝ) (y : SymmetricProductSpace X d) :
    Multiset ℂ :=
  ((points y).filter (· ∈ coordDisc c δ)).map (c.coord 0)

/-- The twisted sum: every number times the cut-offs of the norms of the others. -/
def pairSum (β : ℝ → ℝ) (m : Multiset ℂ) : ℂ :=
  (m.map fun a => ((m.erase a).map fun b => (β ‖b‖ : ℂ)).prod * a).sum

/-- The twisted sum of two numbers. -/
theorem pairSum_pair (β : ℝ → ℝ) (a b : ℂ) :
    pairSum β {a, b} = β ‖b‖ * a + β ‖a‖ * b := by
  rcases eq_or_ne a b with rfl | hab
  · simp [pairSum]
  · simp [pairSum, Multiset.erase_cons_tail, hab]

omit [RiemannSurface X] in
open Classical in
/-- The points outside the disc of a tuple with the two points `i`, `j` in it. -/
theorem filter_notMem_coordDisc {c : BoundaryCoordinates X 1} {δ : ℝ} {p : Fin (d + 1) → X}
    {i j : Fin (d + 1)} (hi : p i ∈ coordDisc c δ) (hj : p j ∈ coordDisc c δ)
    (hout : ∀ n, n ≠ i → n ≠ j → p n ∉ coordDisc c δ) :
    (points (SymmetricProductSpace.mk p)).filter (· ∉ coordDisc c δ) =
      (Finset.univ.filter fun n => n ≠ i ∧ n ≠ j).val.map p := by
  rw [points_mk, ← Fin.univ_val_map, Multiset.filter_map, Finset.filter_val]
  refine congrArg (Multiset.map p) (Multiset.filter_congr fun n _ => ?_)
  exact ⟨fun h => ⟨fun e => h (e ▸ hi), fun e => h (e ▸ hj)⟩, fun h => hout n h.1 h.2⟩

omit [RiemannSurface X] in
open Classical in
/-- The values in the disc of a tuple with the two points `i`, `j` in it. -/
theorem discValues_mk {c : BoundaryCoordinates X 1} {δ : ℝ} {p : Fin (d + 1) → X}
    {i j : Fin (d + 1)} (hij : i ≠ j) (hi : p i ∈ coordDisc c δ) (hj : p j ∈ coordDisc c δ)
    (hout : ∀ n, n ≠ i → n ≠ j → p n ∉ coordDisc c δ) :
    discValues c δ (SymmetricProductSpace.mk p) = {c.coord 0 (p i), c.coord 0 (p j)} := by
  rw [discValues, points_mk, ← Fin.univ_val_map, Multiset.filter_map]
  have : (Finset.univ : Finset (Fin (d + 1))).val.filter ((· ∈ coordDisc c δ) ∘ p) =
      ({i, j} : Finset (Fin (d + 1))).val := by
    rw [← Finset.filter_val]
    refine congrArg Finset.val (Finset.ext fun n => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Function.comp_apply]
    refine ⟨fun h => ?_, fun h => by rcases h with rfl | rfl <;> assumption⟩
    by_contra hn
    push Not at hn
    exact hout n hn.1 hn.2 h
  rw [this, Multiset.map_map, Finset.insert_val_of_notMem (by simpa using hij)]
  rfl

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
  {δ : ℝ} {p : Fin (P.D.d + 1) → P.D.Surface} {i j : Fin (P.D.d + 1)} {s : ℝ}

include hM

/-- The radii of the zone are below `t ^ 6`. -/
theorem IsFreeNeckModel.zone_lt : 2 * t ^ 10 < t ^ 6 := by
  have h0 := hM.pos
  have h1 := hM.lt_half
  rw [show t ^ 10 = t ^ 6 * t ^ 4 by ring]
  nlinarith [pow_le_pow_left₀ h0.le h1.le 4, pow_pos h0 6]

/-- A zone lift of a tuple with the two points `i`, `j` in the disc is made of them. -/
theorem IsFreeNeckModel.isZoneLift_pair (hδ : t ^ 6 ≤ δ)
    (hout : ∀ n, n ≠ i → n ≠ j → p n ∉ coordDisc S.coord δ)
    {O₁ : Set (SymmetricProductSpace P.D.Surface P.D.d)} {i' j' : Fin (P.D.d + 1)}
    (hz : S.IsZoneLift O₁ t p i' j') : i' = i ∧ j' = j ∨ i' = j ∧ j' = i := by
  obtain ⟨hne, hi', hj', ⟨-, hi2⟩, ⟨-, hj2⟩, -⟩ := hz
  have hsmall := hM.zone_lt
  have h28 : t ^ 28 ≤ 2 * t ^ 10 := by
    linarith [pow_le_pow_of_le_one hM.pos.le (by linarith [hM.lt_half] : t ≤ 1)
      (by norm_num : 10 ≤ 28), pow_pos hM.pos 10]
  have mem : ∀ n, p n ∈ (S.coord.coord 0).source → ‖S.coord.coord 0 (p n)‖ ≤ 2 * t ^ 10 →
      n = i ∨ n = j := fun n hn hle => by
    by_contra hc
    push Not at hc
    exact hout n hc.1 hc.2 ⟨hn, mem_ball_zero_iff.2 (by linarith)⟩
  rcases mem i' hi' hi2 with rfl | rfl <;> rcases mem j' hj' (hj2.trans h28) with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

open Classical in
/-- Outside the zone the path is `i` at a tuple with the two points `i`, `j` in the disc. -/
theorem IsFreeNeckModel.apply_eq_I_pair (hs : s ∈ Icc (0 : ℝ) 1) (hδ2 : δ ≤ 2) (hij : i ≠ j)
    (hi : p i ∈ coordDisc S.coord δ) (hj : p j ∈ coordDisc S.coord δ)
    (hno : ∀ i' j', ¬ S.IsZoneLift O' t p i' j') (v : Fin (P.D.d + 1) → ℂ) :
    J' s (SymmetricProductSpace.mk p) v = Complex.I • v := by
  by_cases hin : p i ∈ coordDisc S.coord (t ^ 6) ∧ p j ∈ coordDisc S.coord (t ^ 6)
  · refine hM.eq_I_many s hs p (fun h1 => ?_) hno v
    rw [points_mk, ← Fin.univ_val_map, Multiset.countP_map, ← Finset.filter_val] at h1
    change (Finset.univ.filter fun n => p n ∈ coordDisc S.coord (t ^ 6)).card = 1 at h1
    obtain ⟨n, hn⟩ := Finset.card_eq_one.1 h1
    have hi' : i ∈ ({n} : Finset _) := hn ▸ by simp [hin.1]
    have hj' : j ∈ ({n} : Finset _) := hn ▸ by simp [hin.2]
    exact hij ((Finset.mem_singleton.1 hi').trans (Finset.mem_singleton.1 hj').symm)
  have band : ∀ n, p n ∈ coordDisc S.coord δ → p n ∉ coordDisc S.coord (t ^ 6) →
      J' s (SymmetricProductSpace.mk p) v = Complex.I • v := fun n hn hn6 => by
    refine hM.eq_I_band s hs _ ⟨p n, mem_points_mk.2 ⟨n, rfl⟩, hn.1, ?_,
      (mem_ball_zero_iff.1 hn.2).trans_le hδ2⟩ v
    have h6 : t ^ 6 ≤ ‖S.coord.coord 0 (p n)‖ :=
      not_lt.1 fun hlt => hn6 ⟨hn.1, mem_ball_zero_iff.2 hlt⟩
    exact lt_of_lt_of_le (pow_lt_pow_right_of_lt_one₀ hM.pos (by linarith [hM.lt_half])
      (by norm_num)) h6
  rw [not_and_or] at hin
  rcases hin with hin | hin
  exacts [band i hi hin, band j hj hin]

/-- **The other points and the product.**  At a tuple of distinct points with exactly two in the
disc the path is `i` on the others and keeps the product of the two values. -/
theorem IsFreeNeckModel.apply_pair (hs : s ∈ Icc (0 : ℝ) 1) (hδ : t ^ 6 ≤ δ) (hδ2 : δ ≤ 2)
    (hij : i ≠ j) (hi : p i ∈ coordDisc S.coord δ) (hj : p j ∈ coordDisc S.coord δ)
    (hout : ∀ n, n ≠ i → n ≠ j → p n ∉ coordDisc S.coord δ) (hp : Function.Injective p)
    {a b : Fin (P.D.d + 1) → ℂ}
    (hab : J' s (SymmetricProductSpace.mk p) (mkDeriv p a) = mkDeriv p b) :
    (∀ n, n ≠ i → n ≠ j → b n = Complex.I * a n) ∧
      S.coord.coord 0 (p i) * Stab.planeDeriv (S.coord.coord 0) (p j) (b j) +
          S.coord.coord 0 (p j) * Stab.planeDeriv (S.coord.coord 0) (p i) (b i) =
        Complex.I * (S.coord.coord 0 (p i) * Stab.planeDeriv (S.coord.coord 0) (p j) (a j) +
          S.coord.coord 0 (p j) * Stab.planeDeriv (S.coord.coord 0) (p i) (a i)) := by
  by_cases hz : ∃ i' j', S.IsZoneLift O' t p i' j'
  · obtain ⟨i', j', hz⟩ := hz
    obtain ⟨h1, h2⟩ := hM.zone s hs p i' j' hz a b hab
    rcases hM.isZoneLift_pair hδ hout hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2⟩
    · exact ⟨fun n hni hnj => h1 n hnj hni, by linear_combination h2⟩
  push Not at hz
  have hb : b = Complex.I • a := by
    refine (bijective_mkDeriv hp).1 ?_
    rw [mkDeriv_smul_I, ← hab]
    exact hM.apply_eq_I_pair hs hδ2 hij hi hj hz _
  have hI : ∀ (x : P.D.Surface), x ∈ (S.coord.coord 0).source → ∀ ξ : ℂ,
      Stab.planeDeriv (S.coord.coord 0) x (Complex.I * ξ) =
        Complex.I * Stab.planeDeriv (S.coord.coord 0) x ξ := fun x hx ξ =>
    Stab.mfderiv_mul_I (S.coord.coord 0) (contMDiffOn_of_mem_maximalAtlas (S.coord.coord_mem 0))
      hx ξ
  refine ⟨fun n _ _ => by rw [hb]; rfl, ?_⟩
  rw [hb]
  simp only [Pi.smul_apply, smul_eq_mul, hI _ hi.1, hI _ hj.1]
  ring

open Classical in
/-- **The twisted sum.**  If moreover the product of the two values is between `C₁` and `C₂`
times `t ^ 40` and the others with the centre form a tuple of `O`, the path keeps the twisted
sum. -/
theorem IsFreeNeckModel.apply_pairSum (hs : s ∈ Icc (0 : ℝ) 1) (hδ : t ^ 6 ≤ δ)
    (hδ2 : δ ≤ 2) (hij : i ≠ j) (hi : p i ∈ coordDisc S.coord δ)
    (hj : p j ∈ coordDisc S.coord δ)
    (hout : ∀ n, n ≠ i → n ≠ j → p n ∉ coordDisc S.coord δ) (hp : Function.Injective p)
    (hO : ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
      points x = S.coord.point 0 ::ₘ
        (points (SymmetricProductSpace.mk p)).filter (· ∉ coordDisc S.coord δ) → x ∈ O)
    {C₁ C₂ : ℝ} (hC₁ : 2 * t ≤ C₁) (hC₂ : t * C₂ ≤ 1)
    (hlo : C₁ * t ^ 40 ≤ ‖S.coord.coord 0 (p i) * S.coord.coord 0 (p j)‖)
    (hhi : ‖S.coord.coord 0 (p i) * S.coord.coord 0 (p j)‖ ≤ C₂ * t ^ 40)
    {a b : Fin (P.D.d + 1) → ℂ}
    (hab : J' s (SymmetricProductSpace.mk p) (mkDeriv p a) = mkDeriv p b) :
    fderiv ℝ (fun q : ℂ × ℂ => pairSum β {q.1, q.2})
        (S.coord.coord 0 (p i), S.coord.coord 0 (p j))
        (Stab.planeDeriv (S.coord.coord 0) (p i) (b i),
          Stab.planeDeriv (S.coord.coord 0) (p j) (b j)) =
      Complex.I * fderiv ℝ (fun q : ℂ × ℂ => pairSum β {q.1, q.2})
        (S.coord.coord 0 (p i), S.coord.coord 0 (p j))
        (Stab.planeDeriv (S.coord.coord 0) (p i) (a i),
          Stab.planeDeriv (S.coord.coord 0) (p j) (a j)) := by
  wlog hle : ‖S.coord.coord 0 (p j)‖ ≤ ‖S.coord.coord 0 (p i)‖ generalizing i j
  · have h := this hij.symm hj hi (fun n h1 h2 => hout n h2 h1)
      (by rwa [mul_comm (S.coord.coord 0 (p j))]) (by rwa [mul_comm (S.coord.coord 0 (p j))])
      (le_of_not_ge hle)
    have hsymm : (fun q : ℂ × ℂ => pairSum β {q.1, q.2}) =
        (fun q : ℂ × ℂ => pairSum β {q.1, q.2}) ∘ Prod.swap := funext fun q => by
      rw [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      exact congrArg _ (Multiset.pair_comm _ _)
    have hswap : ∀ (x y u v : ℂ), fderiv ℝ (fun q : ℂ × ℂ => pairSum β {q.1, q.2}) (x, y) (u, v) =
        fderiv ℝ (fun q : ℂ × ℂ => pairSum β {q.1, q.2}) (y, x) (v, u) := fun x y u v => by
      conv_lhs => rw [hsymm]
      rw [show Prod.swap = ⇑(ContinuousLinearEquiv.prodComm ℝ ℂ ℂ) from rfl,
        ContinuousLinearEquiv.comp_right_fderiv]
      rfl
    rw [hswap, hswap _ _ (Stab.planeDeriv (S.coord.coord 0) (p i) (a i))]
    exact h
  set z := S.coord.coord 0 (p i)
  set w := S.coord.coord 0 (p j)
  have ht := hM.pos
  have ht2 := hM.lt_half
  have ht1 : t ≤ 1 := by linarith
  rw [norm_mul] at hlo hhi
  -- the smaller value is inside the first radius
  have hw10 : ‖w‖ < t ^ 10 := by
    refine lt_of_pow_lt_pow_left₀ 2 (pow_nonneg ht.le _) ?_
    calc ‖w‖ ^ 2 ≤ ‖z‖ * ‖w‖ := by rw [sq]; gcongr
      _ ≤ C₂ * t ^ 40 := hhi
      _ ≤ t ^ 39 := by
          rw [show t ^ 40 = t * t ^ 39 by ring, ← mul_assoc]
          exact mul_le_of_le_one_left (pow_nonneg ht.le _) (by linarith)
      _ < (t ^ 10) ^ 2 := by
          rw [← pow_mul]
          exact pow_lt_pow_right_of_lt_one₀ ht (by linarith) (by norm_num)
  have hev : (fun q : ℂ × ℂ => pairSum β {q.1, q.2}) =ᶠ[𝓝 (z, w)]
      fun q => q.1 + β ‖q.1‖ * q.2 := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (show (z, w) ∈ {q : ℂ × ℂ | ‖q.2‖ < t ^ 10} from hw10)] with q hq
    rw [pairSum_pair, hM.beta_one _ (le_of_lt hq), Complex.ofReal_one, one_mul]
  rw [hev.fderiv_eq]
  by_cases hz : ‖z‖ ∈ Icc (t ^ 10) (2 * t ^ 10)
  · -- the middle of the zone
    have hlow : t ^ 31 ≤ ‖w‖ := by
      by_contra hlt
      push Not at hlt
      refine absurd hlo (not_le.2 ?_)
      calc ‖z‖ * ‖w‖ ≤ 2 * t ^ 10 * ‖w‖ := by gcongr; exact hz.2
        _ < 2 * t ^ 10 * t ^ 31 := by gcongr
        _ = 2 * t * t ^ 40 := by ring
        _ ≤ C₁ * t ^ 40 := by gcongr
    have hhigh : ‖w‖ ≤ t ^ 29 := by
      by_contra hlt
      push Not at hlt
      refine absurd hhi (not_le.2 ?_)
      calc C₂ * t ^ 40 = t * C₂ * t ^ 39 := by ring
        _ ≤ t ^ 39 := mul_le_of_le_one_left (pow_nonneg ht.le _) hC₂
        _ = t ^ 10 * t ^ 29 := by ring
        _ < ‖z‖ * ‖w‖ := by
          refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hlt (lt_of_lt_of_le (pow_pos ht 10) hz.1))
          gcongr
          exact hz.1
    have hmem : SymmetricProductSpace.mk
        (fun n => if j.succAbove n = i then S.coord.point 0 else p (j.succAbove n)) ∈ O := by
      refine hO _ ?_
      obtain ⟨n₀, hn₀⟩ := Fin.exists_succAbove_eq hij
      rw [filter_notMem_coordDisc hi hj hout, points_mk, ← Fin.univ_val_map,
        ← Finset.insert_erase (Finset.mem_univ n₀),
        Finset.insert_val_of_notMem (Finset.notMem_erase n₀ _), Multiset.map_cons, if_pos hn₀]
      congr 1
      have himg : (Finset.univ.filter fun n => n ≠ i ∧ n ≠ j) =
          (Finset.univ.erase n₀).map ⟨j.succAbove, Fin.succAbove_right_injective⟩ := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_erase, and_true, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hni, hnj⟩
          obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hnj
          exact ⟨m, fun e => hni (e ▸ hn₀), rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact ⟨fun e => hm (Fin.succAbove_right_injective (e.trans hn₀.symm)),
            Fin.succAbove_ne j m⟩
      rw [himg, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun m hm => if_neg fun e =>
        Finset.ne_of_mem_erase (Finset.mem_def.2 hm)
          (Fin.succAbove_right_injective (e.trans hn₀.symm))
    refine hM.zone_exact s hs p i j ⟨hij, hi.1, hj.1, hz, ⟨?_, ?_⟩, hmem⟩ ⟨hlow, hhigh⟩ a b hab
    · exact le_trans (pow_le_pow_of_le_one ht.le ht1 (by norm_num)) hlow
    · exact hhigh.trans (pow_le_pow_of_le_one ht.le ht1 (by norm_num))
  -- elsewhere the cut-off is locally constant
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, ∀ᶠ q : ℂ × ℂ in 𝓝 (z, w), β ‖q.1‖ = κ := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hz
    rcases hz with hz | hz
    · exact ⟨1, Filter.Eventually.mono ((isOpen_lt continuous_fst.norm continuous_const).mem_nhds
        (show (z, w) ∈ {q : ℂ × ℂ | ‖q.1‖ < t ^ 10} from hz))
          fun q hq => hM.beta_one _ (le_of_lt hq)⟩
    · exact ⟨0, Filter.Eventually.mono ((isOpen_lt continuous_const continuous_fst.norm).mem_nhds
        (show (z, w) ∈ {q : ℂ × ℂ | 2 * t ^ 10 < ‖q.1‖} from hz))
          fun q hq => hM.beta_zero _ (le_of_lt hq)⟩
  have hno : ∀ i' j', ¬ S.IsZoneLift O' t p i' j' := fun i' j' hz' => by
    rcases hM.isZoneLift_pair hδ hout hz' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz hz'.2.2.2.1
    · exact hw10.not_ge hz'.2.2.2.1.1
  have hb : b = Complex.I • a := by
    refine (bijective_mkDeriv hp).1 ?_
    rw [mkDeriv_smul_I, ← hab]
    exact hM.apply_eq_I_pair hs hδ2 hij hi hj hno _
  have hev' : (fun q : ℂ × ℂ => q.1 + (β ‖q.1‖ : ℂ) * q.2) =ᶠ[𝓝 (z, w)]
      fun q => q.1 + (κ : ℂ) * q.2 := hκ.mono fun q hq => by simp only [hq]
  rw [hev'.fderiv_eq]
  set L : ℂ × ℂ →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ ℂ + κ • ContinuousLinearMap.snd ℝ ℂ ℂ
  have hLq : (fun q : ℂ × ℂ => q.1 + (κ : ℂ) * q.2) = L := funext fun q => by
    simp [L, Complex.real_smul]
  rw [hLq, L.fderiv, hb]
  have hI : ∀ (x : P.D.Surface), x ∈ (S.coord.coord 0).source → ∀ ξ : ℂ,
      Stab.planeDeriv (S.coord.coord 0) x (Complex.I * ξ) =
        Complex.I * Stab.planeDeriv (S.coord.coord 0) x ξ := fun x hx ξ =>
    Stab.mfderiv_mul_I (S.coord.coord 0) (contMDiffOn_of_mem_maximalAtlas (S.coord.coord_mem 0))
      hx ξ
  simp only [L, Pi.smul_apply, smul_eq_mul, hI _ hi.1, hI _ hj.1, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply, Complex.real_smul]
  ring

end FloerAnalysis.Link

end
