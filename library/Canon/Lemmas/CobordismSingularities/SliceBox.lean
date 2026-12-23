import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.SimplexTangent
import Canon.Lemmas.Bordism.Higher.Box

/-!
# The slice of a box at the time `1/2` of the first directions

For intervals in `n` directions that leave the time `1/2` of the first `c` directions free, the
slice of their box where these times are `1/2` is an `(n - c)`-dimensional bordism in
`ℝ^0 × ℝ^n`: the point, as a `c`-morphism.  Its tangent spaces are the coordinates of the other
directions.  It is the stratum of an isolated singularity.

## Main definitions

* `CobordismSingularities.sliceBox I hc h`: the slice.
* `CobordismSingularities.sliceCoords I hc x`: its tangent spaces as `ℝ^(n-c)`.
-/

open scoped ContDiff
open Bundle Module

namespace CobordismSingularities

open HigherBord

variable {n c : ℕ} {k : Fin n → ℕ}

/-- The intervals leave the time `1/2` of the first `c` directions free: it lies in none of
them. -/
def SliceFree (c : ℕ) (I : ∀ i, IntSimplex (k i) 0) : Prop :=
  ∀ (d : Fin n), (d : ℕ) < c → ∀ (j : Fin (k d + 1)) (s : ExtSimplex 0),
    1 / 2 < (I d).a j s ∨ (I d).b j s < 1 / 2

/-- The part of the box where the times of the first `c` directions are `1/2`. -/
def sliceSet (c : ℕ) (I : ∀ i, IntSimplex (k i) 0) : Set (Total 0 n 0) :=
  {x | x.2 ∈ boxFamily I ∧ ∀ d : Fin n, (d : ℕ) < c → x.2.1 d = 1 / 2}

/-- The linear part of the equations of the slice: the first `c` times and the coordinate of the
extended `0`-simplex. -/
noncomputable def sliceLinear (hc : c ≤ n) : Ambient 0 n 0 →L[ℝ] (Fin (c + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.lastCases
    (((ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) ((Fin n → ℝ) × (Fin 1 → ℝ))))))
    fun d => (ContinuousLinearMap.proj (d.castLE hc) : (Fin n → ℝ) →L[ℝ] ℝ).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) ((Fin n → ℝ) × (Fin 1 → ℝ)))))

/-- The values of the linear part at the times. -/
theorem sliceLinear_castSucc (hc : c ≤ n) (e : Ambient 0 n 0) (d : Fin c) :
    sliceLinear hc e d.castSucc = e.2.1 (d.castLE hc) := by
  simp [sliceLinear]

/-- The value of the linear part at the coordinate of the simplex. -/
theorem sliceLinear_last (hc : c ≤ n) (e : Ambient 0 n 0) :
    sliceLinear hc e (Fin.last c) = e.2.2 0 := by
  simp [sliceLinear]

/-- A linear value of the equations is a choice of the times and of the simplex coordinate. -/
theorem sliceLinear_eq_iff (hc : c ≤ n) (e : Ambient 0 n 0) (a s : ℝ) :
    sliceLinear hc e = Fin.lastCases s (fun _ => a) ↔
      (∀ d : Fin n, (d : ℕ) < c → e.2.1 d = a) ∧ e.2.2 0 = s := by
  constructor
  · intro h
    refine ⟨fun d hd => ?_, ?_⟩
    · have h' := congrFun h (⟨d, hd⟩ : Fin c).castSucc
      rw [sliceLinear_castSucc, Fin.lastCases_castSucc] at h'
      exact h'
    · simpa [sliceLinear_last] using congrFun h (Fin.last c)
  · rintro ⟨h1, h2⟩
    funext i
    refine Fin.lastCases ?_ (fun d => ?_) i
    · rw [sliceLinear_last, Fin.lastCases_last, h2]
    · rw [sliceLinear_castSucc, Fin.lastCases_castSucc]
      exact h1 _ d.2

/-- The equations of the slice in the ambient vector space. -/
noncomputable def sliceEquation (hc : c ≤ n) (e : Ambient 0 n 0) : Fin (c + 1) → ℝ :=
  sliceLinear hc e - Fin.lastCases 1 fun _ => 1 / 2

/-- A vector is killed by the derivative of the equations exactly when it has no component in the
first `c` directions and none in the simplex. -/
theorem fderiv_sliceEquation_eq_zero_iff (hc : c ≤ n) (x e : Ambient 0 n 0) :
    fderiv ℝ (sliceEquation hc) x e = 0 ↔
      (∀ d : Fin n, (d : ℕ) < c → e.2.1 d = 0) ∧ e.2.2 0 = 0 := by
  have h : fderiv ℝ (sliceEquation hc) x e = sliceLinear hc e :=
    congrArg (fun L : Ambient 0 n 0 →L[ℝ] Fin (c + 1) → ℝ => L e)
      (fderiv_clm_sub_const (sliceLinear hc) _ x)
  have h0 : (Fin.lastCases 0 (fun _ => 0) : Fin (c + 1) → ℝ) = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun d => ?_) i <;> simp
  rw [h, ← h0]
  exact sliceLinear_eq_iff hc e 0 0

/-- The equations are a local equation of the slice at each of its points. -/
theorem isLocalEquation_slice (I : ∀ i, IntSimplex (k i) 0) (hc : c ≤ n) {x : Total 0 n 0}
    (hx : x ∈ sliceSet c I) :
    IsLocalEquation (Total.toAmbient '' sliceSet c I) x.toAmbient (sliceEquation hc) := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 0 I
  refine isLocalEquation_affine (sliceLinear hc) _ (fun y => ?_) hWo ((hW x).2 hx.1) ?_
  · refine ⟨(0, fun d => if hd : (d : ℕ) < c then y (⟨d, hd⟩ : Fin c).castSucc else 0,
      fun _ => y (Fin.last c)), funext fun i => ?_⟩
    refine Fin.lastCases ?_ (fun d => ?_) i
    · rw [sliceLinear_last]
    · rw [sliceLinear_castSucc]
      exact dif_pos d.2
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sliceLinear_eq_iff]
    constructor
    · rintro ⟨⟨z, ⟨-, h1⟩, rfl⟩, hU⟩
      have h3 := z.2.2.2
      rw [Fin.sum_univ_one] at h3
      exact ⟨⟨h1, h3⟩, hU⟩
    · rintro ⟨⟨h1, h2⟩, hU⟩
      let z : Total 0 n 0 := (e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; exact h2⟩)
      exact ⟨⟨z, ⟨(hW z).1 hU, h1⟩, rfl⟩, hU⟩

/-- The slice as a bordism with the intervals `I`. -/
noncomputable def sliceBox (I : ∀ i, IntSimplex (k i) 0) (hc : c ≤ n) (h : SliceFree c I) :
    PBordSimplex 0 (n - c) n k 0 where
  I := I
  M := sliceSet c I
  subset_box _ hx := hx.1
  isBounded := (Metric.isBounded_closedBall (x := (0 : Fin 0 → ℝ)) (r := 0)).subset fun v _ => by
    rw [Subsingleton.elim v 0]
    exact Metric.mem_closedBall_self le_rfl
  isClosed := fun x hx hbox => ⟨hbox, fun d hd => by
    have hcl : IsClosed {y : Total 0 n 0 | y.2.1 d = 1 / 2} :=
      isClosed_eq (by unfold HigherBord.Total; fun_prop) continuous_const
    exact closure_minimal (fun y hy => hy.2 d hd) hcl hx⟩
  proper K hK hKc := by
    refine isCompact_inter_preimage_of_isBounded
      ((Metric.isBounded_closedBall (x := (0 : Fin 0 → ℝ)) (r := 0)).subset fun v _ => by
        rw [Subsingleton.elim v 0]
        exact Metric.mem_closedBall_self le_rfl)
      (fun x hx hbox => ⟨hbox, fun d hd => ?_⟩) hK hKc
    have hcl : IsClosed {y : Total 0 n 0 | y.2.1 d = 1 / 2} :=
      isClosed_eq (by unfold HigherBord.Total; fun_prop) continuous_const
    exact closure_minimal (fun y hy => hy.2 d hd) hcl hx
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, c + 1, sliceEquation hc, ?_, isLocalEquation_slice I hc hx,
      fun e he => (isLocalEquation_slice I hc hx).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
      omega
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx h1 h2 := by
    have hi : c ≤ (i : ℕ) := by
      by_contra hlt
      rcases h i (by omega) j x.2.2 with hh | hh <;> linarith [hx.2 i (by omega)]
    refine ⟨⟨x, hx, rfl⟩, c + 1, sliceEquation hc, ?_, isLocalEquation_slice I hc hx,
      fun e he => ⟨trivial, (isLocalEquation_slice I hc hx).simplexProj_mem hx he⟩,
      fun w hw => ?_⟩
    · rw [finrank_ambient]
      omega
    · have h0 : w.2 = 0 := eq_zero_of_mem_simplexDirection_zero hw.2
      refine ⟨(0, fun j' => if hj : i ≤ j' then w.1 ⟨j', hj⟩ else 0, 0),
        (fderiv_sliceEquation_eq_zero_iff hc _ _).2 ⟨fun d hd => dif_neg fun hle => ?_, rfl⟩,
        Prod.ext (funext fun j' => dif_pos j'.2) h0.symm⟩
      have hle' : (i : ℕ) ≤ (d : ℕ) := hle
      omega

/-- A vector is vertical at a point of the slice exactly when it has no component in the first
`c` directions. -/
theorem mem_verticalSpace_slice (I : ∀ i, IntSimplex (k i) 0) (hc : c ≤ n) {x : Total 0 n 0}
    (hx : x ∈ sliceSet c I) (u : (Fin 0 → ℝ) × (Fin n → ℝ)) :
    u ∈ verticalSpace (sliceSet c I) x ↔ ∀ d : Fin n, (d : ℕ) < c → u.2 d = 0 := by
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' sliceSet c I) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_slice I hc hx) ⟨x, hx, rfl⟩, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_sliceEquation_eq_zero_iff]
  exact and_iff_left rfl

/-- The tangent spaces of the slice are `ℝ^(n-c)` by the coordinates of the later directions. -/
noncomputable def sliceCoords (I : ∀ i, IntSimplex (k i) 0) (hc : c ≤ n) {x : Total 0 n 0}
    (hx : x ∈ sliceSet c I) :
    verticalSpace (sliceSet c I) x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n - c)) where
  toFun u := WithLp.toLp 2 fun q => u.1.2 ⟨c + q, by omega⟩
  map_add' u w := by ext q; simp
  map_smul' a u := by ext q; simp
  invFun v := ⟨(0, fun d => if hd : (d : ℕ) < c then 0 else v ⟨(d : ℕ) - c, by omega⟩),
    (mem_verticalSpace_slice I hc hx _).2 fun _ hd => dif_pos hd⟩
  left_inv u := by
    refine Subtype.ext (Prod.ext (Subsingleton.elim _ _) (funext fun d => ?_))
    dsimp only
    split_ifs with hd
    · exact ((mem_verticalSpace_slice I hc hx u.1).1 u.2 d hd).symm
    · exact congrArg u.1.2 (Fin.ext (by show c + ((d : ℕ) - c) = d; omega))
  right_inv v := by
    ext q
    dsimp only
    rw [dif_neg (by show ¬ c + (q : ℕ) < c; omega)]
    exact congrArg v (Fin.ext (by show c + (q : ℕ) - c = q; omega))

end CobordismSingularities
