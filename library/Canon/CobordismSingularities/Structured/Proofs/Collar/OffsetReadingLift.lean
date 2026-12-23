import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetBlend
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingFrame
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingMaps
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingPointwise

/-!
# The lifts read from an identification

Over a point of the double next to the wall and a point of the double of a link the vectors of
the walls in the directions of the box give, with the signs of the point, a linear map on the
tangent space of the double.  Continued by zero on its orthogonal complement it is unique, so it
commutes with the reflections and varies continuously.

## Main definitions

* `CobordismSingularities.Collar.IsPointLift σ ω Q N j g x η L`: the lift at `η` over `x`.
* `CobordismSingularities.Collar.chartFlip N x`: the reflection of the chart where `x` is negative.

## Main results

* `IsIdentificationOn.exists_offsetLift`: the lifts.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismSingularities.Excision (fold)
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData IsLinkFamily boxComb
  rotBox)
open CobordismSingularities.StrataSmoothing (radialIndex exists_radialCoord_eq radialCoord_lt)
open HigherBord (extendZero extendZero_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m M N r : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)}

variable (σ ω Q) in
/-- A lift at the offset `η` over `x` of the map `g`: on the tangent space the vectors of the
walls with the signs of the point, zero on the orthogonal complement. -/
def IsPointLift (N : ℕ) (j : Fin (k + 1)) (g : (Fin M → ℝ) → (Fin r → ℝ)) (x : Point n a.len)
    (η : Fin r → ℝ) (L : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)) : Prop :=
  (∀ v u, IsLiftOver σ x v u → ∀ e ∈ pointLink σ j M x, g e = η → ∀ b : Fin n → ℝ,
    (∀ d : Fin n, (d : ℕ) < k → b d = 0) → ∀ o,
      ((fold (k - j) (extendZero M e), ((0 : ℕ → ℝ), b)), o) ∈ pointWalls ω x u j →
        L (projLinear n N (boxComb (k + 1) v.2 b)) =
          signVector (k - (j : ℕ)) e (linkRead k r o.2)) ∧
    ∀ w, (∀ W ∈ verticalTangent (doubleOn σ Q) (foldOne x),
      Product.dotForm (Fin N) (Fin n) w (projLinear n N W) = 0) → L w = 0

/-- The chart with the radial coordinate of the wall negated where that of `x` is negative. -/
def chartFlip {l : ℕ} (N : ℕ) (x : Point n l) :
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun q : Fin N ↦
      if (q : ℕ) = 0 ∧ x.1.1 0 < 0 then
        -((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) q).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ)))
      else (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) q).comp
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin n → ℝ))).prod
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin n → ℝ))

/-- The reflected vector. -/
theorem chartFlip_apply {l : ℕ} (x : Point n l) (w : (Fin N → ℝ) × (Fin n → ℝ)) :
    chartFlip N x w = (fun q : Fin N ↦ if (q : ℕ) = 0 ∧ x.1.1 0 < 0 then -w.1 q else w.1 q,
      w.2) :=
  Prod.ext (funext fun q ↦ by by_cases h : (q : ℕ) = 0 ∧ x.1.1 0 < 0 <;> simp [chartFlip, h]) rfl

/-- Signs are linear in the vector. -/
theorem signVector_add (c : ℕ) (e : Fin M → ℝ) (w w' : Fin r → ℝ) :
    signVector c e (w + w') = signVector c e w + signVector c e w' := by
  funext p
  simp only [signVector, Pi.add_apply]
  split_ifs <;> simp [add_comm]

/-- Signs commute with scalars. -/
theorem signVector_smul (c : ℕ) (e : Fin M → ℝ) (t : ℝ) (w : Fin r → ℝ) :
    signVector c e (t • w) = t • signVector c e w := by
  funext p
  simp only [signVector, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The zero vector has no sign. -/
theorem signVector_zero (c : ℕ) (e : Fin M → ℝ) :
    signVector c e (0 : Fin r → ℝ) = 0 := by
  funext p
  simp [signVector]

/-- Points of the orthant change no sign. -/
theorem signVector_of_nonneg {c : ℕ} {e : Fin M → ℝ}
    (he : ∀ p < c, 0 ≤ extendZero M e p) (w : Fin r → ℝ) : signVector c e w = w := by
  funext p
  exact if_neg fun h ↦ (he p h.1).not_gt h.2

variable {x : Point n a.len} {v : Excision.ConfigValue (pointShape n k)}
  {u : X.Frame (Fin.last k).succ}

/-- The vectors of a representative next to the wall: those from `n - k` on are zero. -/
theorem IsLiftOver.frame_eq_zero (hk : k < n) (hσ : IsClassConfig σ) (hl : IsLiftOver σ x v u)
    (d : Fin n) (hd : n - k ≤ (d : ℕ)) : v.2 d = 0 := by
  obtain ⟨hc, β, hz⟩ := hl
  exact (((hσ β).frame_mem_liftStrata hk.le hz hc).2 d).2 hd

/-- The folded point has the same links. -/
theorem pointLink_foldOne (hk : k < n) (hσ : IsClassConfig σ) (hl : IsLiftOver σ x v u)
    (j : Fin (k + 1)) : pointLink σ j M (foldOne x) = pointLink σ j M x := by
  simp only [pointLink, hl.pointClasses_eq hk hσ,
    (isLiftOver_foldOne.2 hl).pointClasses_eq hk hσ]

variable (hk : k < n) (hX : IsLinkData X) (hσ : IsClassConfig σ)
  (hω : IsIdentificationOn σ ω Q)
  (hlinks : ∀ x ∈ doubleOn σ Q, ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b,
    ∀ q, M ≤ q → e q = 0)
  (hvec : ∀ x v u, IsLiftOver σ x v u → ∀ (d : Fin n) q, N ≤ q → (v.2 d).1 q = 0)
  (hslides : ∀ q₀ ∈ σ.family.intervals.box, ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧
    ∀ x v u, IsLiftOver σ x v u → x.2 ∈ Q → timeParam x ∈ O → HasSlides ω x u c)
  {j : Fin (k + 1)} {hM : k ≤ M} {hr : k ≤ r} {g : (Fin M → ℝ) → (Fin r → ℝ)}

include hk hX hσ hω hlinks hslides in
/-- On a corner the vectors of the directions of the box have no radial component. -/
theorem IsIdentificationOn.pointWall_radial_zero (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q)
    {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) {i : Fin k} (hji : j ≤ i.castSucc)
    (h0 : e (radialIndex hM i) = 0) {b : Fin n → ℝ} (hb : ∀ d : Fin n, (d : ℕ) < k → b d = 0)
    {o : (ℕ → ℝ) × (ℕ → ℝ)}
    (hw : ((fold (k - j) (extendZero M e), ((0 : ℕ → ℝ), b)), o) ∈ pointWalls ω x u j) :
    linkBack k o.2 (radialCoord k i) = 0 := by
  have hx := hl.mem_doubleOn hk hσ hQ
  have hu := hl.pointClasses_eq hk hσ
  obtain ⟨β, hβ⟩ := hx.2
  obtain ⟨O, -, hxO, c, hc, hs⟩ := hslides (timeParam x)
    (((hσ β).isBordismFamilyOfDim_classDouble hk.le).mem_box x hβ)
  obtain ⟨e₀, h₀, -, rep, hrep⟩ := exists_fold_eq_extendZero hk hσ hl he
  have h0' : fold (k - j) (extendZero M e) (radialCoord k i) = 0 := by
    simp [fold, radialCoord_lt hji, StrataSmoothing.extendZero_radialCoord hM, h0]
  rw [h₀] at hrep
  have hin := (hs x v u hl hQ hxO).1 i j hji _ rep hrep (by rw [h0']; exact hc)
  obtain ⟨r₀, hr₀, -⟩ := hin.corner
  obtain ⟨e₁, he₁, -, -⟩ := exists_eq_extendZero_of_link hu (hlinks x hx) hX hM hr₀
  obtain ⟨pt₀, V₀, hw₀⟩ := hω.exists_pointWall hl hQ hr₀
    ((mem_span_vec_iff hu (hlinks x hx) hX (he₁ ▸ hr₀) (U := ((0 : ℕ → ℝ), b))).2
      ⟨0, Submodule.zero_mem _, funext fun q ↦ by simp [extendZero], hb⟩)
  exact (hω.corner_pointWall hl hQ hin h0' hb hw hw₀).1

variable (hbound : ∀ x v u, IsLiftOver σ x v u → x.2 ∈ Q →
  ∀ w ∈ pointWalls ω x u j, linkLift k r (linkRead k r w.2.1) = w.2.1)

include hk hX hσ hω hlinks hvec hbound in
/-- **A lift exists.** -/
theorem IsIdentificationOn.exists_pointLift (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q)
    (hg : IsPointOffset σ ω j hM hr x g) {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) :
    ∃ L : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ), IsPointLift σ ω Q N j g x (g e) L := by
  have hx := hl.mem_doubleOn hk hσ hQ
  obtain ⟨hli, hspan⟩ := hl.span_eq hk hσ hQ
  have hzero := hl.frame_eq_zero hk hσ
  choose O hO using fun w : (Fin N → ℝ) × (Fin n → ℝ) ↦
    hω.exists_boxWall hk hX hσ hl hQ (hlinks x hx) he
      (fun d hd ↦ boxCoeff_apply_of_lt v.2 w hd)
  have hW := hω.isWalls_pointWalls hl hQ
  let L : (Fin N → ℝ) × (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun w ↦ signVector (k - (j : ℕ)) e (linkRead k r (O w).2)
      map_add' := fun w w' ↦ by
        have h := hW.add_mem j _ _ _ _ _ _ (hO w)
          (show ((_, ((0 : ℕ → ℝ), boxCoeff N k v.2 w')), ((O w).1, (O w').2)) ∈ _ from by
            rw [hW.point_eq j _ _ _ _ _ _ _ (hO w) (hO w')]
            exact hO w')
        rw [show (((0 : ℕ → ℝ), boxCoeff N k v.2 w) : Ambient n) + ((0 : ℕ → ℝ),
          boxCoeff N k v.2 w') = ((0 : ℕ → ℝ), boxCoeff N k v.2 (w + w')) by simp] at h
        rw [show O (w + w') = _ from hW.unique j _ (hO (w + w')) _ h rfl, ← signVector_add]
        rfl
      map_smul' := fun t w ↦ by
        have h := hW.smul_mem j _ _ _ _ t (hO w)
        rw [show t • (((0 : ℕ → ℝ), boxCoeff N k v.2 w) : Ambient n) =
          ((0 : ℕ → ℝ), boxCoeff N k v.2 (t • w)) by simp] at h
        rw [show O (t • w) = _ from hW.unique j _ (hO (t • w)) _ h rfl, RingHom.id_apply,
          ← signVector_smul]
        rfl }
  refine ⟨LinearMap.toContinuousLinearMap L, fun v' u' hl' e' he' heq b hb o ho ↦ ?_,
    fun w hw ↦ ?_⟩
  · obtain rfl : e' = e :=
      hg.injOn hk hX hσ hω hl hQ (hbound x v u hl hQ) he' he heq
    obtain ⟨g', rfl, rfl⟩ := hl.exists_smul_eq hk hσ hl'
    obtain ⟨β, hβ⟩ := hl.exists_mem_movedLift
    rw [show pointWalls ω x (g' • u) = Structured.Excision.rotWalls g' (pointWalls ω x u) from
      hω.smul β k _ hβ hQ g'] at ho
    change ((_, ((0 : ℕ → ℝ), rotBox g'⁻¹ b)), o) ∈ pointWalls ω x u j at ho
    have hb' : ∀ d : Fin n, (d : ℕ) < k → rotBox g'⁻¹ b d = 0 := fun d hd ↦ by
      rw [rotBox, dif_neg (by omega)]
      exact hb d hd
    have hvec' : (pointRotate g' v).2 = Structured.Excision.padSMul g' v.2 := funext fun q ↦ by
      rw [pointRotate_snd_apply]
      rfl
    show signVector _ e' (linkRead k r (O _).2) = _
    have h := hO (projLinear n N (boxComb (k + 1) (pointRotate g' v).2 b))
    rw [hvec', Structured.Excision.boxComb_padSMul,
      boxCoeff_boxComb hk hzero hli (hvec x v u hl) hb'] at h
    rw [hvec', Structured.Excision.boxComb_padSMul,
      show O _ = o from hW.unique j _ h _ ho rfl]
  · show signVector _ e (linkRead k r (O w).2) = 0
    have h0 : boxCoeff N k v.2 w = 0 := boxCoeff_eq_zero fun b _ ↦
      hw _ (hspan ▸ boxComb_mem_span v.2 b)
    have h := hO w
    rw [h0] at h
    have h' := hW.smul_mem j _ _ _ _ (0 : ℝ) h
    rw [zero_smul, zero_smul] at h'
    rw [show O w = _ from hW.unique j _ h _ h' rfl]
    exact signVector_zero _ _

variable {η : Fin r → ℝ} {L : (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}

include hk hσ hvec in
/-- **A lift is determined by the walls.** -/
theorem IsPointLift.apply_eq (hL : IsPointLift σ ω Q N j g x η L) (hl : IsLiftOver σ x v u)
    (hQ : x.2 ∈ Q) {e : Fin M → ℝ} (he : e ∈ pointLink σ j M x) (heq : g e = η)
    (w : (Fin N → ℝ) × (Fin n → ℝ)) {o : (ℕ → ℝ) × (ℕ → ℝ)}
    (ho : ((fold (k - j) (extendZero M e), ((0 : ℕ → ℝ), boxCoeff N k v.2 w)), o) ∈
      pointWalls ω x u j) :
    L w = signVector (k - (j : ℕ)) e (linkRead k r o.2) := by
  obtain ⟨hli, hspan⟩ := hl.span_eq hk hσ hQ
  have h₁ := hL.1 v u hl e he heq _ (fun d hd ↦ boxCoeff_apply_of_lt v.2 w hd) o ho
  have h₂ := hL.2 (w - projLinear n N (boxComb (k + 1) v.2 (boxCoeff N k v.2 w))) fun W hW ↦
    boxCoeff_normal hk (hl.frame_eq_zero hk hσ) hli (hvec x v u hl) w (hspan ▸ hW)
  rw [map_sub, sub_eq_zero] at h₂
  rw [h₂, h₁]

include hk hX hσ hω hlinks in
/-- **The radial direction at the wall** lifts to zero. -/
theorem IsPointLift.apply_chartFlip (hL : IsPointLift σ ω Q N j g x η L)
    (hl : IsLiftOver σ x v u) (hQ : x.2 ∈ Q) (h0 : x.1.1 0 = 0) {e : Fin M → ℝ}
    (he : e ∈ pointLink σ j M x) (heq : g e = η) (w : (Fin N → ℝ) × (Fin n → ℝ)) :
    L (fun q ↦ if (q : ℕ) = 0 then -w.1 q else w.1 q, w.2) = L w := by
  have hx := hl.mem_doubleOn hk hσ hQ
  obtain ⟨β, hβ⟩ := hx.2
  obtain ⟨O, -, hxO, c, hc, hray⟩ := exists_ray hk hσ
    (((hσ β).isBordismFamilyOfDim_classDouble hk.le).mem_box x hβ)
  obtain ⟨-, β', vW, htop, hcW, hv⟩ := hray x v u hxO (by rw [h0, abs_zero]; exact hc) hl
  rw [show ((Function.update x.1.1 0 0, x.1.2), x.2) = x by
    rw [← h0, Function.update_eq_self]] at htop
  let s : ℝ := if hN : 0 < N then 2 * w.1 ⟨0, hN⟩ else 0
  let b : Fin n → ℝ := Pi.single ⟨k, hk⟩ s
  have hb : ∀ d : Fin n, (d : ℕ) ≠ k → b d = 0 := fun d hd ↦
    Pi.single_eq_of_ne (fun h ↦ hd (congrArg Fin.val h)) _
  have hcomb : boxComb (k + 1) v.2 b = ((Pi.single 0 s, 0) : Ambient n) := by
    rw [boxComb, Finset.sum_eq_single (⟨k, hk⟩ : Fin n) (fun d _ hd ↦ by simp [b, hd]) (by simp)]
    simp [b, Structured.Excision.boxFrame, hv, coneFrame, ← Pi.single_smul]
  obtain ⟨o, ho⟩ := hω.exists_boxWall hk hX hσ hl hQ (hlinks x hx) he
    (fun d hd ↦ hb d hd.ne)
  have hpw : pointWalls ω x u = ω ((collarMove k x.1.1, x.1.2), x.2) u := by
    show ω ((collarMove k (fold 1 x.1.1), x.1.2), x.2) u = _
    rw [show fold 1 x.1.1 = x.1.1 from funext fun p ↦ by
      by_cases hp : p = 0
      · subst hp; simp [fold, h0]
      · simp [fold, hp]]
  have hV : o.2 = 0 := hω.radial β'
    ((((collarMove k x.1.1, x.1.2), x.2) : Point n a.len),
      ⟨u, moveFrame k vW.2, ω ((collarMove k x.1.1, x.1.2), x.2) u⟩)
    ⟨((((collarMove k x.1.1, x.1.2), x.2) : Point n a.len), (moveFrame k vW.2, u)),
      ⟨_, htop, hcW, rfl, rfl⟩, rfl⟩ hQ j _ o.1 o.2 b hb (hpw ▸ ho)
  have hread : L (projLinear n N ((Pi.single 0 s, 0) : Ambient n)) = 0 := by
    rw [← hcomb, hL.1 v u hl e he heq b (fun d hd ↦ hb d hd.ne) o ho, hV]
    exact signVector_zero _ _
  rw [← sub_eq_zero, ← map_sub, ← neg_eq_zero, ← map_neg, neg_sub, ← hread]
  congr 1
  refine Prod.ext (funext fun q ↦ ?_) (by simp [projLinear])
  by_cases hq : (q : ℕ) = 0
  · obtain ⟨q, hqN⟩ := q
    obtain rfl : q = 0 := hq
    simp [projLinear, s, hqN]
    ring
  · simp [projLinear, hq]

omit hk hX hσ hω hlinks hvec hslides hbound in
/-- A continuous family is continuous in the point and the vector. -/
theorem continuousOn_apply_of_isSmoothFamily {A : Type} [TopologicalSpace A] {U : Set A}
    {Ψ : A → (Fin M → ℝ) → (Fin r → ℝ)} (h : IsSmoothFamily U Ψ) :
    ContinuousOn (fun p : A × (Fin M → ℝ) ↦ Ψ p.1 p.2) (U ×ˢ univ) :=
  ((continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ Fin M → ℝ)
    (Fin r → ℝ)) Fin.elim0).comp_continuousOn (h.2 0)).congr fun p _ ↦ by
      simp [iteratedFDeriv_zero_apply]

variable {ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  (hsm : IsSmoothFamily (doubleOn σ Q) (ι j))
  (hofs : ∀ x ∈ doubleOn σ Q, ι j x = ι j (foldOne x) ∧ IsPointOffset σ ω j hM hr x (ι j x))

include hk hX hσ hω hbound hsm hofs in
/-- **The point of an offset varies continuously.** -/
theorem IsIdentificationOn.tendsto_pointPreimage (hF : IsLinkFamily X)
    {S : Set (Point n a.len × (Fin r → ℝ))} {E : Point n a.len × (Fin r → ℝ) → (Fin M → ℝ)}
    (hS : ∀ y ∈ S, y.1 ∈ doubleOn σ Q)
    (hE : ∀ y ∈ S, E y ∈ pointLink σ j M y.1 ∧ ι j y.1 (E y) = y.2)
    {y₀ : Point n a.len × (Fin r → ℝ)} (hy₀ : y₀ ∈ S) :
    Tendsto E (𝓝[S] y₀) (𝓝 (E y₀)) := by
  obtain ⟨v₀, u₀, hl₀⟩ := exists_isLiftOver hσ (hS y₀ hy₀)
  obtain ⟨O, hO, hu₀, C, hC, hpts⟩ := hF.compact (Fin.last k) u₀
  have hfst : Tendsto Prod.fst (𝓝[S] y₀) (𝓝[doubleOn σ Q] y₀.1) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin hS
  have hnear : ∀ W ∈ 𝓝 u₀, ∀ᶠ y in 𝓝[S] y₀, ∃ v u, IsLiftOver σ y.1 v u ∧ u ∈ W ∧
      ∃ rep, (fold (k - j) (extendZero M (E y)), rep) ∈ X.link (Fin.last k) u j := by
    intro W hW
    filter_upwards [hfst.eventually (hl₀.eventually hk hσ (Q := Q)
      (prod_mem_nhds (univ_mem (α := Excision.ConfigValue (pointShape n k))) hW)),
      self_mem_nhdsWithin] with y hlift hy
    obtain ⟨v, u, hl, -, hu⟩ := hlift
    exact ⟨v, u, hl, hu,
      (Collar.mem_pointLink_iff (hl.pointClasses_eq hk hσ)).1 (hE y hy).1⟩
  choose B hB using fun p : Fin M ↦ (hC.image (continuous_apply (p : ℕ)).abs).bddAbove
  refine (isCompact_univ_pi fun p : Fin M ↦ isCompact_Icc (a := -B p) (b := B p))
    |>.tendsto_nhds_of_unique_mapClusterPt ?_ fun c _ hc ↦ ?_
  · filter_upwards [hnear O (hO.mem_nhds hu₀)] with y hy
    obtain ⟨v, u, -, hu, rep, hrep⟩ := hy
    refine mem_univ_pi.2 fun p ↦ abs_le.1 ?_
    refine le_trans (le_of_eq ?_) (hB p ⟨_, hpts u hu j _ hrep, rfl⟩)
    simp only [fold, extendZero, dif_pos p.isLt]
    split_ifs <;> simp
  rw [mapClusterPt_iff_frequently] at hc
  have hmem : c ∈ pointLink σ j M y₀.1 := by
    refine (Collar.mem_pointLink_iff (hl₀.pointClasses_eq hk hσ)).2 ?_
    by_contra hne
    have hclosed := hF.isClosed (Fin.last k) j
    have hnh : {z : X.Frame (Fin.last k).succ × (ℕ → ℝ) | ∃ r, (z.2, r) ∈
        X.link (Fin.last k) z.1 j}ᶜ ∈ 𝓝 (u₀, fold (k - j) (extendZero M c)) :=
      hclosed.isOpen_compl.mem_nhds hne
    obtain ⟨W, hW, V, hV, hWV⟩ := mem_nhds_prod_iff.1 hnh
    have hcont : Continuous fun e : Fin M → ℝ ↦ fold (k - j) (extendZero M e) := by
      refine continuous_pi fun q ↦ ?_
      simp only [fold, extendZero]
      split_ifs <;> fun_prop
    obtain ⟨y, hy, v, u, -, hu, hrep⟩ :=
      ((hc _ (hcont.continuousAt.preimage_mem_nhds hV)).and_eventually (hnear W hW)).exists
    exact hWV (mk_mem_prod hu hy) hrep
  have hval : ι j y₀.1 c = y₀.2 := by
    by_contra hne
    obtain ⟨U, V, hU, hV, hcU, hyV, hUV⟩ := t2_separation hne
    have hev := continuousOn_apply_of_isSmoothFamily hsm (y₀.1, c) ⟨hS y₀ hy₀, trivial⟩
      (hU.mem_nhds hcU)
    rw [mem_map, nhdsWithin_prod_eq, nhdsWithin_univ] at hev
    obtain ⟨pa, hpa, pb, hpb, hprod⟩ := mem_prod_iff.1 hev
    obtain ⟨y, hyb, ⟨hya, hy2⟩, hyS⟩ := ((hc pb hpb).and_eventually
      (((hfst.eventually hpa).and
        ((continuous_snd.continuousAt.eventually (hV.mem_nhds hyV)).filter_mono
          nhdsWithin_le_nhds)).and (eventually_mem_nhdsWithin (a := y₀) (s := S)))).exists
    exact Set.disjoint_left.1 hUV ((hE y hyS).2 ▸ hprod (mk_mem_prod hya hyb)) hy2
  exact (hofs _ (hS y₀ hy₀)).2.injOn hk hX hσ hω hl₀ (hS y₀ hy₀).1
    (hbound _ v₀ u₀ hl₀ (hS y₀ hy₀).1) hmem (hE y₀ hy₀).1 (hval.trans (hE y₀ hy₀).2.symm)

include hk hX hσ hω hlinks hvec hslides hbound hsm hofs in
/-- **Lifts vary continuously** on the folded points. -/
theorem IsIdentificationOn.continuousOn_pointLift (hF : IsLinkFamily X)
    {h : Point n a.len × (Fin r → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}
    (hh : ∀ y ∈ offsetImages σ Q ι j ∩ {y | 0 ≤ y.1.1.1 0},
      IsPointLift σ ω Q N j (ι j y.1) y.1 y.2 (h y)) :
    ContinuousOn h (offsetImages σ Q ι j ∩ {y | 0 ≤ y.1.1.1 0}) := by
  classical
  refine continuousOn_clm_apply.2 fun w y₀ hy₀ ↦ tendsto_pi_nhds.2 fun p ↦ ?_
  set S := offsetImages σ Q ι j ∩ {y : Point n a.len × (Fin r → ℝ) | 0 ≤ y.1.1.1 0}
  choose! E hEmem hEval using fun y (hy : y ∈ S) ↦ hy.1.2
  have hE : ∀ y ∈ S, E y ∈ pointLink σ j M y.1 ∧ ι j y.1 (E y) = y.2 := fun y hy ↦
    ⟨hEmem y hy, (hEval y hy).symm⟩
  have hS : ∀ y ∈ S, y.1 ∈ doubleOn σ Q := fun y hy ↦ hy.1.1
  have hEt := hω.tendsto_pointPreimage hk hX hσ hbound hsm hofs hF hS hE hy₀
  obtain ⟨v₀, u₀, hl₀⟩ := exists_isLiftOver hσ (hS y₀ hy₀)
  obtain ⟨⟨G, hG, hGw⟩, -⟩ := hω.regular j
  let z : Point n a.len → Point n a.len := fun x ↦ ((collarMove k (fold 1 x.1.1), x.1.2), x.2)
  have hz : Continuous z := by
    refine (((continuous_push (wallCoord_injective k)).comp (continuous_pi fun p ↦ ?_)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd
    exact (continuous_apply (bulkCoord k p)).comp
      ((continuous_fst.comp continuous_fst).comp (continuous_foldOne (n := n)))
  let A : (Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)) ×
      (Fin M → ℝ) → (Point n a.len × X.Frame (Fin.last k).succ) × ((ℕ → ℝ) × Ambient n) :=
    fun q ↦ ((z q.1.1, q.1.2.2), (fold (k - j) (extendZero M q.2),
      ((0 : ℕ → ℝ), boxCoeff N k q.1.2.1.2 w)))
  have hwall : ∀ {x v u}, IsLiftOver σ x v u → x.2 ∈ Q → ∀ {e : Fin M → ℝ},
      e ∈ pointLink σ j M x → ∀ L, IsPointLift σ ω Q N j (ι j x) x (ι j x e) L →
      A ((x, (v, u)), e) ∈ Prod.fst '' identifiedWalls σ ω Q j ∧
        L w p = if (p : ℕ) < k - (j : ℕ) ∧ extendZero M e p < 0
          then -(G (A ((x, (v, u)), e))).2 (linkCoord (k + 1) k p)
          else (G (A ((x, (v, u)), e))).2 (linkCoord (k + 1) k p) := by
    intro x v u hl hQ e he L hL
    obtain ⟨o, ho⟩ := hω.exists_boxWall hk hX hσ hl hQ
      (hlinks x (hl.mem_doubleOn hk hσ hQ)) he (fun d hd ↦ boxCoeff_apply_of_lt (N := N) v.2 w hd)
    obtain ⟨β, hβ⟩ := hl.exists_mem_identifiedReps (ω := ω)
    have hmem : (A ((x, (v, u)), e), o) ∈ identifiedWalls σ ω Q j :=
      ⟨β, k, _, hβ, hQ, rfl, rfl, ho⟩
    refine ⟨⟨_, hmem, rfl⟩, ?_⟩
    rw [hL.apply_eq hk hσ hvec hl hQ he rfl w ho, ← show o = G _ from hGw _ hmem]
    rfl
  obtain ⟨hmem₀, hval₀⟩ := hwall hl₀ (hS y₀ hy₀).1 (hE y₀ hy₀).1 (h y₀)
    ((hE y₀ hy₀).2.symm ▸ hh y₀ hy₀)
  have hA : ContinuousAt A ((y₀.1, (v₀, u₀)), E y₀) := by
    obtain ⟨hli, -⟩ := hl₀.span_eq hk hσ (hS y₀ hy₀).1
    have hb : ContinuousAt (fun q : (Point n a.len × (Excision.ConfigValue (pointShape n k) ×
        X.Frame (Fin.last k).succ)) × (Fin M → ℝ) ↦ boxCoeff N k q.1.2.1.2 w)
        ((y₀.1, (v₀, u₀)), E y₀) :=
      ((continuousAt_boxCoeff hk (hl₀.frame_eq_zero hk hσ) hli (hvec _ _ _ hl₀)).comp_of_eq
        (continuous_snd.comp (continuous_fst.comp
          (continuous_snd.comp continuous_fst))).continuousAt
        rfl).clm_apply continuousAt_const
    have hfold : Continuous fun e : Fin M → ℝ ↦ fold (k - j) (extendZero M e) := by
      refine continuous_pi fun q ↦ ?_
      simp only [fold, extendZero]
      split_ifs <;> fun_prop
    exact ((hz.comp (continuous_fst.comp continuous_fst)).continuousAt.prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousAt).prodMk
        ((hfold.comp continuous_snd).continuousAt.prodMk (continuousAt_const.prodMk hb))
  intro U hU
  change U ∈ 𝓝 (h y₀ w p) at hU
  rw [mem_map]
  -- the value there is zero where the sign may change
  have hzero : ((p : ℕ) < k - (j : ℕ) ∧ extendZero M (E y₀) p = 0) →
      (G (A ((y₀.1, (v₀, u₀)), E y₀))).2 (linkCoord (k + 1) k p) = 0 := by
    rintro ⟨hp, h0⟩
    obtain ⟨i, hji, hi⟩ := exists_radialCoord_eq (j := j) hp
    obtain ⟨o, ho⟩ := hω.exists_boxWall hk hX hσ hl₀ (hS y₀ hy₀).1 (hlinks _ (hS y₀ hy₀))
      (hE y₀ hy₀).1 (fun d hd ↦ boxCoeff_apply_of_lt (N := N) v₀.2 w hd)
    obtain ⟨β, hβ⟩ := hl₀.exists_mem_identifiedReps (ω := ω)
    rw [← show o = G (A ((y₀.1, (v₀, u₀)), E y₀)) from
      hGw (A ((y₀.1, (v₀, u₀)), E y₀), o) ⟨β, k, _, hβ, (hS y₀ hy₀).1, rfl, rfl, ho⟩, ← hi]
    refine hω.pointWall_radial_zero hk hX hσ hlinks hslides hl₀ (hS y₀ hy₀).1 (hE y₀ hy₀).1
      hji (hM := hM) ?_ (fun d hd ↦ boxCoeff_apply_of_lt (N := N) v₀.2 w hd) ho
    rw [← hi, StrataSmoothing.extendZero_radialCoord hM] at h0
    exact h0
  set t₀ := (G (A ((y₀.1, (v₀, u₀)), E y₀))).2 (linkCoord (k + 1) k p)
  let s : (Fin M → ℝ) → Prop := fun e ↦ (p : ℕ) < k - (j : ℕ) ∧ extendZero M e p < 0
  -- both signs are allowed there, one elsewhere
  obtain ⟨V, hV, hVU⟩ : ∃ V ∈ 𝓝 t₀, ∀ᶠ y in 𝓝[S] y₀, ∀ t ∈ V,
      (if s (E y) then -t else t) ∈ U := by
    by_cases hcase : (p : ℕ) < k - (j : ℕ) ∧ extendZero M (E y₀) p = 0
    · have hU0 : U ∈ 𝓝 (0 : ℝ) := by
        rw [hval₀, if_neg fun h' ↦ h'.2.ne hcase.2, hzero hcase] at hU
        exact hU
      refine ⟨U ∩ Neg.neg ⁻¹' U, ?_, Eventually.of_forall fun y t ht ↦ ?_⟩
      · rw [hzero hcase]
        exact inter_mem hU0 (continuous_neg.continuousAt.preimage_mem_nhds (by rwa [neg_zero]))
      · split_ifs
        exacts [ht.2, ht.1]
    · have hsign : ∀ᶠ y in 𝓝[S] y₀, (s (E y) ↔ s (E y₀)) := by
        by_cases hp : (p : ℕ) < k - (j : ℕ)
        · have hne : extendZero M (E y₀) p ≠ 0 := fun h' ↦ hcase ⟨hp, h'⟩
          have hcoord : Continuous fun e : Fin M → ℝ ↦ extendZero M e p := by
            unfold extendZero
            split_ifs <;> fun_prop
          have ht := (hcoord.tendsto (E y₀)).comp hEt
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · filter_upwards [ht.eventually (eventually_lt_nhds hlt)] with y hy
            exact iff_of_true ⟨hp, hy⟩ ⟨hp, hlt⟩
          · filter_upwards [ht.eventually (eventually_gt_nhds hgt)] with y hy
            exact iff_of_false (fun h' ↦ h'.2.not_gt hy) fun h' ↦ h'.2.not_gt hgt
        · exact Eventually.of_forall fun y ↦ iff_of_false (fun h' ↦ hp h'.1) fun h' ↦ hp h'.1
      rw [hval₀] at hU
      refine ⟨if s (E y₀) then Neg.neg ⁻¹' U else U, ?_, hsign.mono fun y hy t ht ↦ ?_⟩
      · split_ifs with hs
        · rw [if_pos hs] at hU
          exact continuous_neg.continuousAt.preimage_mem_nhds hU
        · rwa [if_neg hs] at hU
      · by_cases hs : s (E y₀)
        · rw [if_pos hs] at ht
          rwa [if_pos (hy.2 hs)]
        · rw [if_neg hs] at ht
          rwa [if_neg fun h' ↦ hs (hy.1 h')]
  have hK := ((continuous_apply (linkCoord (k + 1) k p)).comp continuous_snd).continuousAt
    |>.comp_continuousWithinAt ((hG _ hmem₀).comp hA.continuousWithinAt
      (mapsTo_preimage A (Prod.fst '' identifiedWalls σ ω Q j)))
  have hev := eventually_nhdsWithin_iff.1 (hK.eventually hV)
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hev
  rw [nhds_prod_eq, eventually_prod_iff] at hpa
  obtain ⟨px, hpx, pv, hpv, hpxv⟩ := hpa
  have hfst : Tendsto Prod.fst (𝓝[S] y₀) (𝓝[doubleOn σ Q] y₀.1) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin hS
  filter_upwards [hVU, hfst.eventually (hpx.filter_mono nhdsWithin_le_nhds),
    hfst.eventually (hl₀.eventually hk hσ (Q := Q) hpv), hEt.eventually hpb,
    self_mem_nhdsWithin] with y hy hyx hlift hye hyS
  obtain ⟨v, u, hl, hvu⟩ := hlift
  obtain ⟨hmem, hval⟩ := hwall hl (hS y hyS).1 (hE y hyS).1 (h y)
    ((hE y hyS).2.symm ▸ hh y hyS)
  show h y w p ∈ U
  rw [hval]
  exact hy _ (hpab (hpxv hyx hvu) hye hmem)

include hk hX hσ hω hlinks hvec hslides hbound hsm hofs in
/-- **The lifts.** -/
theorem IsIdentificationOn.exists_offsetLift (hF : IsLinkFamily X) :
    ∃ h : Point n a.len × (Fin r → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ),
      (∀ x v u, IsLiftOver σ x v u → x.2 ∈ Q → ∀ (e : Fin M → ℝ) b o,
        ((extendZero M e, ((0 : ℕ → ℝ), b)), o) ∈ pointWalls ω x u j →
          h (foldOne x, ι j x e) (projLinear n N (boxComb (k + 1) v.2 b)) = linkRead k r o.2) ∧
      (∀ y ∈ offsetImages σ Q ι j, ∀ v : (Fin N → ℝ) × (Fin n → ℝ),
        h y v = h (foldOne y.1, y.2)
          (fun q ↦ if (q : ℕ) = 0 ∧ y.1.1.1 0 < 0 then -v.1 q else v.1 q, v.2)) ∧
      (∀ i : Fin k, j ≤ i.castSucc → ∀ x ∈ doubleOn σ Q, ∀ e ∈ pointLink σ j M x, ∀ v,
        h (x, (linkStrataCoords hr).flip i (ι j x e)) v =
          (linkStrataCoords hr).flip i (h (x, ι j x e) v)) ∧
      (∀ y ∈ offsetImages σ Q ι j, ∀ v, (∀ w ∈ verticalTangent (doubleOn σ Q) y.1,
        Product.dotForm (Fin N) (Fin n) v (projLinear n N w) = 0) → h y v = 0) ∧
      ContinuousOn h (offsetImages σ Q ι j) := by
  classical
  let L₀ : Point n a.len × (Fin r → ℝ) → (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) := fun y ↦
    if hy : ∃ L, IsPointLift σ ω Q N j (ι j y.1) y.1 y.2 L then hy.choose else 0
  have hfoldmem : ∀ y ∈ offsetImages σ Q ι j,
      (foldOne y.1, y.2) ∈ offsetImages σ Q ι j ∩ {y | 0 ≤ y.1.1.1 0} := by
    rintro ⟨x, η⟩ hy
    obtain ⟨hx, e, he, (rfl : η = ι j x e)⟩ := hy
    obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hx
    refine ⟨⟨(isLiftOver_foldOne.2 hl).mem_doubleOn hk hσ hx.1, e,
      (pointLink_foldOne hk hσ hl j).symm ▸ he, congrFun (hofs x hx).1 e⟩, ?_⟩
    simp [foldOne, fold]
  have hL₀ : ∀ y ∈ offsetImages σ Q ι j,
      IsPointLift σ ω Q N j (ι j y.1) y.1 y.2 (L₀ y) := by
    rintro ⟨x, η⟩ hy
    obtain ⟨hx, e, he, (rfl : η = ι j x e)⟩ := hy
    obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hx
    have hex := hω.exists_pointLift hk hX hσ hlinks hvec hbound hl hx.1 (hofs x hx).2 he
    show IsPointLift σ ω Q N j (ι j x) x (ι j x e) (L₀ (x, ι j x e))
    rw [show L₀ (x, ι j x e) = hex.choose from dif_pos hex]
    exact hex.choose_spec
  have hflip0 : ∀ y : Point n a.len × (Fin r → ℝ), 0 ≤ y.1.1.1 0 →
      ∀ w : (Fin N → ℝ) × (Fin n → ℝ), chartFlip N y.1 w = w := fun y h0 w ↦ by
    simp [chartFlip_apply, h0.not_gt]
  refine ⟨fun y ↦ (L₀ (foldOne y.1, y.2)).comp (chartFlip N y.1), ?_, ?_, ?_, ?_, ?_⟩
  · intro x v u hl hQ e b o ho
    obtain ⟨rep, hrep, hspan⟩ := ((hω.isWalls_pointWalls hl hQ).domain j _ _).1 ⟨_, ho⟩
    have hx := hl.mem_doubleOn hk hσ hQ
    have hu := hl.pointClasses_eq hk hσ
    obtain ⟨e', he', hmem, hpos⟩ := exists_eq_extendZero_of_link hu (hlinks x hx) hX hM hrep
    obtain rfl := extendZero_injective M he'
    obtain ⟨-, -, -, hb⟩ := (mem_span_vec_iff hu (hlinks x hx) hX hrep).1 hspan
    have hx' := (isLiftOver_foldOne.2 hl).mem_doubleOn hk hσ (show (foldOne x).2 ∈ Q from hQ)
    have hmem' : e ∈ pointLink σ j M (foldOne x) := (pointLink_foldOne hk hσ hl j).symm ▸ hmem
    have hfold : fold (k - j) (extendZero M e) = extendZero M e := funext fun p ↦ by
      simp only [fold]
      split_ifs with hp
      · exact abs_of_nonneg (hX.nonneg hrep hp)
      · rfl
    show L₀ (foldOne (foldOne x), ι j x e) (chartFlip N (foldOne x) _) = _
    rw [foldOne_foldOne, hflip0 (foldOne x, ι j x e) (by simp [foldOne, fold]),
      congrFun (hofs x hx).1 e,
      (hL₀ (foldOne x, ι j (foldOne x) e) ⟨hx', e, hmem', rfl⟩).1 v u (isLiftOver_foldOne.2 hl) e
        hmem' rfl b hb o (by rwa [hfold, pointWalls_foldOne]),
      signVector_of_nonneg (c := k - (j : ℕ)) fun p hp ↦ hX.nonneg hrep hp]
  · intro y hy w
    show L₀ (foldOne y.1, y.2) (chartFlip N y.1 w) =
      L₀ (foldOne (foldOne y.1), y.2) (chartFlip N (foldOne y.1) _)
    rw [foldOne_foldOne, hflip0 (foldOne y.1, y.2) (by simp [foldOne, fold]), chartFlip_apply]
  · intro i hji x hx e he w
    obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hx
    have hl' := isLiftOver_foldOne.2 hl
    have hx' := hl'.mem_doubleOn hk hσ (show (foldOne x).2 ∈ Q from hx.1)
    have he' : e ∈ pointLink σ j M (foldOne x) := (pointLink_foldOne hk hσ hl j).symm ▸ he
    have hu' := hl'.pointClasses_eq hk hσ
    have hf := flip_mem_pointLink hu' hM hji he'
    obtain ⟨o, ho⟩ := hω.exists_boxWall hk hX hσ hl' hx'.1 (hlinks _ hx') he'
      (fun d hd ↦ boxCoeff_apply_of_lt (N := N) v.2 (chartFlip N x w) hd)
    show L₀ (foldOne x, (linkStrataCoords hr).flip i (ι j x e)) (chartFlip N x w) =
      (linkStrataCoords hr).flip i (L₀ (foldOne x, ι j x e) (chartFlip N x w))
    rw [congrFun (hofs x hx).1 e, ← (hofs _ hx').2.2.1 i hji e]
    have hsame : fold (k - j) (extendZero M ((linkStrataCoords hM).flip i e)) =
        fold (k - j) (extendZero M e) := funext fun p ↦ by
      rw [StrataSmoothing.extendZero_flip hM]
      by_cases hp : p = radialCoord k i
      · subst hp
        simp [fold, radialCoord_lt hji]
      · simp [fold, hp]
    rw [(hL₀ (foldOne x, ι j (foldOne x) ((linkStrataCoords hM).flip i e))
        ⟨hx', _, hf, rfl⟩).apply_eq hk hσ hvec hl' hx'.1 hf rfl _ (by rwa [hsame]),
      (hL₀ (foldOne x, ι j (foldOne x) e) ⟨hx', e, he', rfl⟩).apply_eq hk hσ hvec hl' hx'.1 he'
        rfl _ ho, signVector_flip hM hr hji]
    exact fun h0 ↦ hω.pointWall_radial_zero hk hX hσ hlinks hslides hl' hx'.1 he' hji h0
      (fun d hd ↦ boxCoeff_apply_of_lt (N := N) v.2 _ hd) ho
  · intro y hy w hw
    refine (hL₀ _ (hfoldmem y hy).1).2 (chartFlip N y.1 w) fun W hW ↦ ?_
    show Product.dotForm (Fin N) (Fin n) (chartFlip N y.1 w) (projLinear n N W) = 0
    have hx := hy.1
    rw [foldOne_foldOne] at hW
    rcases lt_or_ge (y.1.1.1 0) 0 with hneg | hpos
    · have hmem : headFlip n W ∈ verticalTangent (doubleOn σ Q) y.1 :=
        (verticalTangent_doubleOn_of_neg hk hσ (Q := Q) hneg).symm ▸ ⟨W, hW, rfl⟩
      rw [← hw _ hmem, Product.dotForm_apply, Product.dotForm_apply, chartFlip_apply,
        headFlip_apply]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : (q : ℕ) = 0 <;> simp [projLinear, hq, hneg]
    · rw [hflip0 y hpos, ← hw W (foldOne_of_nonneg hpos ▸ hW)]
  · have hcont := hω.continuousOn_pointLift hk hX hσ hlinks hvec hslides hbound hsm hofs hF
      (h := L₀) fun y hy ↦ hL₀ y hy.1
    have hψ : Continuous fun y : Point n a.len × (Fin r → ℝ) ↦ (foldOne y.1, y.2) :=
      ((continuous_foldOne (n := n)).comp continuous_fst).prodMk continuous_snd
    have hhead : Continuous fun y : Point n a.len × (Fin r → ℝ) ↦ y.1.1.1 0 :=
      (continuous_apply 0).comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
    have hcomp : ∀ w' : (Fin N → ℝ) × (Fin n → ℝ),
        ContinuousOn (fun y : Point n a.len × (Fin r → ℝ) ↦ L₀ (foldOne y.1, y.2) w')
          (offsetImages σ Q ι j) :=
      fun w' ↦ (hcont.comp hψ.continuousOn fun y hy ↦ hfoldmem y hy).clm_apply continuousOn_const
    refine continuousOn_clm_apply.2 fun w ↦ continuousOn_of_closed_two
      (A := {y : Point n a.len × (Fin r → ℝ) | 0 ≤ y.1.1.1 0})
      (B := {y : Point n a.len × (Fin r → ℝ) | y.1.1.1 0 ≤ 0})
      (isClosed_le continuous_const hhead) (isClosed_le hhead continuous_const)
      (fun y _ ↦ le_total (0 : ℝ) (y.1.1.1 0)) ?_ ?_
    · exact ((hcomp w).mono inter_subset_left).congr fun y hy ↦
        congrArg (L₀ (foldOne y.1, y.2)) (hflip0 y hy.2 w)
    · refine ((hcomp (fun q ↦ if (q : ℕ) = 0 then -w.1 q else w.1 q, w.2)).mono
        inter_subset_left).congr fun y hy ↦ ?_
      show L₀ (foldOne y.1, y.2) (chartFlip N y.1 w) = _
      obtain ⟨hyi, (hle : y.1.1.1 0 ≤ 0)⟩ := hy
      rcases hle.lt_or_eq with hneg | h0
      · simp [chartFlip_apply, hneg]
      · obtain ⟨v, u, hl⟩ := exists_isLiftOver hσ hyi.1
        obtain ⟨⟨hx', e, he, heq⟩, -⟩ := hfoldmem y hyi
        rw [hflip0 y h0.ge]
        exact ((hL₀ _ ⟨hx', e, he, heq⟩).apply_chartFlip hk hX hσ hω hlinks
          (isLiftOver_foldOne.2 hl) hx'.1 (by simp [foldOne, fold, h0]) he heq.symm w).symm

end CobordismSingularities.Collar
