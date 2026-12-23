import Canon.Lemmas.Bordism.Torus.BaseHyperbolicCircle
import Canon.Lemmas.Bordism.Torus.BaseObject

/-!
# A closed 1-morphism from one slice

A structure on `B × S¹ × ℝ` gives at every point of the circle one on `B × ℝ²`, its slice.  Over a
half of the circle the structure is, up to a path, the one that the slice gives.  So the closed
1-morphism is a composite of two halves of circles in the plane, and it is invertible when the
circle of one slice is, if `B` has a circle factor.

## Main definitions

* `FurtherTheorems.TorusCircles.sliceStr`: the slice at a point of the circle.

## Main results

* `FurtherTheorems.TorusCircles.piZero_mk_cell_eq_ringStr_sliceStr`: a half of the circle.
* `FurtherTheorems.TorusCircles.axisInvertible_of_slice`: the closed 1-morphism.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
  HigherBord HigherBord.Torus
open scoped ContDiff Matrix

namespace FurtherTheorems.TorusCircles

variable {κ : Type} {b : κ → ℕ}

/-- The point of the product with a circle over a point of the circle. -/
def slicePoint (θ : Fin (1 + 1) → ℝ) (x : (i : κ) → Fin (b i + 1) → ℝ) :
    (o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ := fun o =>
  match o with
  | none => θ
  | some i => x i

/-- The point depends continuously on both. -/
theorem continuous_slicePoint : Continuous
    fun z : (Fin (1 + 1) → ℝ) × ((i : κ) → Fin (b i + 1) → ℝ) => slicePoint z.1 z.2 :=
  continuous_pi fun o => by
    rcases o with _ | i
    exacts [continuous_fst, (continuous_apply i).comp continuous_snd]

variable [Fintype κ]

/-- The linear map that takes the plane to the tangent line of the circle at `θ` and the line. -/
def sliceMap (θ : Fin (1 + 1) → ℝ) : PlaneSpace b →L[ℝ] LineSpace (sphereDims b 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (slicePoint (u.2 - (u.2 ⬝ᵥ θ) • θ) u.1, u.2 ⬝ᵥ θ)
      map_add' := fun u v => by
        refine Prod.ext (funext fun o => ?_) (add_dotProduct u.2 v.2 θ)
        rcases o with _ | i
        · show u.2 + v.2 - ((u.2 + v.2) ⬝ᵥ θ) • θ = _
          rw [add_dotProduct]
          show _ = u.2 - (u.2 ⬝ᵥ θ) • θ + (v.2 - (v.2 ⬝ᵥ θ) • θ)
          module
        · rfl
      map_smul' := fun c u => by
        refine Prod.ext (funext fun o => ?_) (smul_dotProduct c u.2 θ)
        rcases o with _ | i
        · show c • u.2 - ((c • u.2) ⬝ᵥ θ) • θ = c • (u.2 - (u.2 ⬝ᵥ θ) • θ)
          rw [smul_dotProduct, smul_sub, smul_assoc]
        · rfl }

/-- The linear map in coordinates. -/
theorem sliceMap_apply (θ : Fin (1 + 1) → ℝ) (u : PlaneSpace b) :
    sliceMap θ u = (slicePoint (u.2 - (u.2 ⬝ᵥ θ) • θ) u.1, u.2 ⬝ᵥ θ) := rfl

/-- The linear maps depend continuously on the point of the circle. -/
theorem continuous_sliceMap : Continuous (sliceMap (b := b)) :=
  continuous_clm_apply.2 fun u => by
    simp only [sliceMap_apply]
    have h : Continuous fun θ : Fin (1 + 1) → ℝ => u.2 ⬝ᵥ θ :=
      continuous_const.dotProduct continuous_id
    exact (continuous_slicePoint.comp ((continuous_const.sub (h.smul continuous_id)).prodMk
      continuous_const)).prodMk h

omit [Fintype κ] in
/-- The points over a point of the circle lie in the product. -/
theorem slicePoint_mem {θ : Fin (1 + 1) → ℝ} (hθ : sumSq θ = 1) {x : (i : κ) → Fin (b i + 1) → ℝ}
    (hx : x ∈ sphereProd b) : slicePoint θ x ∈ sphereProd (sphereDims b 1) := by
  rintro (_ | i)
  exacts [hθ, hx i]

/-- The linear maps keep tangent vectors. -/
theorem sliceMap_mem {θ : Fin (1 + 1) → ℝ} (hθ : sumSq θ = 1) {x : (i : κ) → Fin (b i + 1) → ℝ}
    (hx : x ∈ sphereProd b) {w : Fin (1 + 1) → ℝ} {u : PlaneSpace b}
    (hu : u ∈ tangentSpace (sphereProd b ×ˢ (univ : Set (Fin (1 + 1) → ℝ))) (x, w)) (t : ℝ) :
    sliceMap θ u ∈ tangentSpace (sphereProd (sphereDims b 1) ×ˢ univ) (slicePoint θ x, t) := by
  refine (mem_tangentSpace_sphereProd (z := (slicePoint θ x, t)) (slicePoint_mem hθ hx)).2 ?_
  rintro (_ | i)
  · have h₁ : θ ⬝ᵥ θ = 1 := (Finset.sum_congr rfl fun i _ => (sq (θ i)).symm).trans hθ
    show θ ⬝ᵥ (u.2 - (u.2 ⬝ᵥ θ) • θ) = 0
    rw [dotProduct_sub, dotProduct_smul, h₁, dotProduct_comm, smul_eq_mul, mul_one, sub_self]
  · exact (mem_tangentSpace_sphereProd (z := (x, w)) hx).1 hu i

/-- The linear maps are injective. -/
theorem sliceMap_eq_zero {θ : Fin (1 + 1) → ℝ} {u : PlaneSpace b} (h : sliceMap θ u = 0) :
    u = 0 := by
  have h₂ : u.2 ⬝ᵥ θ = 0 := congrArg Prod.snd h
  have h₁ := congrFun (congrArg Prod.fst h)
  refine Prod.ext (funext fun i => h₁ (some i)) ?_
  have h₀ : u.2 - (u.2 ⬝ᵥ θ) • θ = 0 := h₁ none
  rwa [h₂, zero_smul, sub_zero] at h₀

/-- The linear map takes back the directions of a round circle and its normal. -/
theorem sliceMap_ringMap {x : (o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ} {t : ℝ}
    (hx : x ∈ sphereProd (sphereDims b 1)) {u : LineSpace (sphereDims b 1)}
    (hu : u ∈ tangentSpace (sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ)) (x, t)) :
    sliceMap (loopPart x) (ringMap 1 1 (loopPart x) u) = u := by
  have h₁ : loopPart x ⬝ᵥ loopPart x = 1 :=
    (Finset.sum_congr rfl fun i _ => (sq (loopPart x i)).symm).trans (hx none)
  have h₂ : loopPart u.1 ⬝ᵥ loopPart x = 0 :=
    (dotProduct_comm _ _).trans ((mem_tangentSpace_sphereProd (z := (x, t)) hx).1 hu none)
  rw [sliceMap_apply, ringMap_apply, one_smul, one_mul]
  have h₃ : (loopPart u.1 + u.2 • loopPart x) ⬝ᵥ loopPart x = u.2 := by
    rw [add_dotProduct, smul_dotProduct, h₁, h₂, zero_add, smul_eq_mul, mul_one]
  refine Prod.ext (funext fun o => ?_) h₃
  rcases o with _ | i
  · show loopPart u.1 + u.2 • loopPart x -
      ((loopPart u.1 + u.2 • loopPart x) ⬝ᵥ loopPart x) • loopPart x = _
    rw [h₃, add_sub_cancel_right]
  · rfl

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- **The slice at a point of the circle**: the structure on the product with a plane. -/
def sliceStr (hn : n = ∑ i, b i + 2) (P : StructuredSubset F E n (LineSpace (sphereDims b 1)))
    (hP : P.carrier = sphereProd (sphereDims b 1) ×ˢ univ) {θ : Fin (1 + 1) → ℝ}
    (hθ : sumSq θ = 1) : StructuredSubset F E n (PlaneSpace b) :=
  P.comap (M := sphereProd b ×ˢ univ)
    (by simpa [hn] using isSubmanifold_sphereProd (W := Fin (1 + 1) → ℝ) b)
    (g := fun v => (slicePoint θ v.1, 0)) (L := fun _ => sliceMap θ)
    (fun v hv => hP ▸ ⟨slicePoint_mem hθ hv.1, mem_univ _⟩)
    (fun v hv u hu => hP ▸ sliceMap_mem hθ hv.1 hu 0) (fun _ _ _ _ h => sliceMap_eq_zero h)
    ((continuous_slicePoint.comp (continuous_const.prodMk continuous_fst)).prodMk
      continuous_const).continuousOn continuousOn_const

/-- The points of the segment from `θ` to `q`, moved to the circle. -/
def arcPoint (q : Fin (1 + 1) → ℝ) (p : ℝ) (θ : Fin (1 + 1) → ℝ) : Fin (1 + 1) → ℝ :=
  (√(sumSq ((1 - p) • θ + p • q)))⁻¹ • ((1 - p) • θ + p • q)

/-- The segment between points that are not opposite does not meet the origin. -/
theorem sumSq_segment_pos {q θ : Fin (1 + 1) → ℝ} (hq : sumSq q = 1) (hθ : sumSq θ = 1)
    (h : -1 < θ ⬝ᵥ q) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 < sumSq ((1 - p) • θ + p • q) := by
  have hd : θ ⬝ᵥ q = θ 0 * q 0 + θ 1 * q 1 := Fin.sum_univ_two _
  have e : sumSq ((1 - p) • θ + p • q) =
      (1 - p) ^ 2 * sumSq θ + 2 * (p * (1 - p)) * (θ ⬝ᵥ q) + p ^ 2 * sumSq q := by
    rw [hd, sumSq_two, sumSq_two, sumSq_two]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, hq, hθ]
  rcases eq_or_ne p (1 / 2) with rfl | hne
  · linarith
  · have h₁ : 0 < (1 - 2 * p) ^ 2 := by
      have : 1 - 2 * p ≠ 0 := fun h0 => hne (by linarith)
      positivity
    nlinarith [mul_nonneg (mul_nonneg hp.1 (sub_nonneg.2 hp.2)) (show 0 ≤ 1 + θ ⬝ᵥ q by linarith)]

/-- The moved points lie on the circle. -/
theorem sumSq_arcPoint {q θ : Fin (1 + 1) → ℝ} (hq : sumSq q = 1) (hθ : sumSq θ = 1)
    (h : -1 < θ ⬝ᵥ q) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : sumSq (arcPoint q p θ) = 1 := by
  have h₀ := sumSq_segment_pos hq hθ h hp
  rw [arcPoint, sumSq_smul, inv_pow, Real.sq_sqrt h₀.le, inv_mul_cancel₀ h₀.ne']

/-- At time `0` nothing moves. -/
theorem arcPoint_zero (q : Fin (1 + 1) → ℝ) {θ : Fin (1 + 1) → ℝ} (hθ : sumSq θ = 1) :
    arcPoint q 0 θ = θ := by
  simp [arcPoint, hθ]

/-- At time `1` all points are `q`. -/
theorem arcPoint_one {q : Fin (1 + 1) → ℝ} (hq : sumSq q = 1) (θ : Fin (1 + 1) → ℝ) :
    arcPoint q 1 θ = q := by
  simp [arcPoint, hq]

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- **Over a half of the circle a structure is the one that its slice gives**, up to homotopy. -/
theorem piZero_mk_cell_eq_ringStr_sliceStr (hn : n = ∑ i, b i + 2)
    (P : StructuredSubset F E n (LineSpace (sphereDims b 1)))
    (hP : P.carrier = sphereProd (sphereDims b 1) ×ˢ univ) {q : Fin (1 + 1) → ℝ}
    (hq : sumSq q = 1) {f : LineSpace (sphereDims b 1) → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    {k m : ℕ} {I : Cuts k m} (h : P.Fits f I)
    (h' : (ringStr hn (sliceStr hn P hP hq) rfl).Fits f I)
    (hbox : ∀ v ∈ P.carrier, I.InBox (f v) → -(1 / 2) ≤ loopPart v.1 ⬝ᵥ q) :
    SSet.π₀.mk (P.cell f hf I h) =
      SSet.π₀.mk ((ringStr hn (sliceStr hn P hP hq) rfl).cell f hf I h') := by
  have hc : Continuous fun v : LineSpace (sphereDims b 1) => loopPart v.1 ⬝ᵥ q :=
    ((continuous_apply none).comp continuous_fst).dotProduct continuous_const
  have hO : IsOpen {v : LineSpace (sphereDims b 1) | -1 < loopPart v.1 ⬝ᵥ q} :=
    isOpen_lt continuous_const hc
  have hK : IsClosed {v : LineSpace (sphereDims b 1) | -(1 / 2) ≤ loopPart v.1 ⬝ᵥ q} :=
    isClosed_le continuous_const hc
  have hKO : {v : LineSpace (sphereDims b 1) | -(1 / 2) ≤ loopPart v.1 ⬝ᵥ q} ⊆
      {v | -1 < loopPart v.1 ⬝ᵥ q} := fun v (hv : -(1 / 2) ≤ loopPart v.1 ⬝ᵥ q) =>
    show -1 < loopPart v.1 ⬝ᵥ q by linarith
  have hbox' : ∀ v ∈ (ringStr hn (sliceStr hn P hP hq) rfl).carrier, I.InBox (f v) →
      -(1 / 2) ≤ loopPart v.1 ⬝ᵥ q := fun v hv => hbox v (hP ▸ hv)
  have hR := h.restrict hO hK hKO hbox
  have hR' := h'.restrict hO hK hKO hbox'
  rw [← P.cell_restrict hf hO h hR fun v hv hb => hKO (hbox v hv hb),
    ← StructuredSubset.cell_restrict _ hf hO h' hR' fun v hv hb => hKO (hbox' v hv hb)]
  have hc₀ : ∀ {v}, v ∈ (P.restrict _ hO).carrier → v.1 ∈ sphereProd (sphereDims b 1) :=
    fun hv => (hP ▸ hv.1 : _ ∈ sphereProd (sphereDims b 1) ×ˢ univ).1
  have ht : ∀ {v u}, v ∈ (P.restrict _ hO).carrier → u ∈ tangentSpace (P.restrict _ hO).carrier v →
      u ∈ tangentSpace (sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ)) v := fun {v u} hv hu =>
    hP ▸ (tangentSpace_inter_of_isOpen hO hv.2 : tangentSpace (P.carrier ∩ _) v = _) ▸ hu
  have hθ : ∀ {p v}, p ∈ Icc (0 : ℝ) 1 → v ∈ (P.restrict _ hO).carrier →
      sumSq (arcPoint q p (loopPart v.1)) = 1 := fun hp hv =>
    sumSq_arcPoint hq (hc₀ hv none) hv.2 hp
  have ha : Continuous fun z : (P.restrict _ hO).carrier × Icc (0 : ℝ) 1 =>
      arcPoint q z.2 (loopPart z.1.1.1) := by
    have hy : Continuous fun z : (P.restrict _ hO).carrier × Icc (0 : ℝ) 1 =>
        (1 - z.2.1) • loopPart z.1.1.1 + z.2.1 • q := by fun_prop
    exact ((Real.continuous_sqrt.comp (contDiff_sumSq.continuous.comp hy)).inv₀ fun z =>
      (Real.sqrt_pos.2 (sumSq_segment_pos hq (hc₀ z.1.2 none) z.1.2.2 z.2.2)).ne').smul hy
  refine P.piZero_mk_cell_eq_of_pullbacks (P.restrict _ hO)
    ((ringStr hn (sliceStr hn P hP hq) rfl).restrict _ hO) (congrArg (· ∩ _) hP.symm)
    (g := fun p v => (slicePoint (arcPoint q p (loopPart v.1)) (restPart v.1), (1 - p) * v.2))
    (L := fun p v => (sliceMap (arcPoint q p (loopPart v.1))).comp (ringMap 1 1 (loopPart v.1)))
    ?_ (fun p hp v hv => hP ▸ ⟨slicePoint_mem (hθ hp hv) fun i => hc₀ hv (some i), mem_univ _⟩) ?_
    (fun p hp v hv u hu => hP ▸ sliceMap_mem (hθ hp hv) (fun i => hc₀ hv (some i))
      (ringMap_mem (hc₀ hv) (ht hv hu) 1 1 _ 0) _)
    (fun p hp v hv u hu h => ringMap_eq_zero (hc₀ hv) (ht hv hu) one_ne_zero one_ne_zero
      (sliceMap_eq_zero h)) ?_ ?_ hf hR hR'
  · exact (continuous_slicePoint.comp (ha.prodMk (by fun_prop))).prodMk (by fun_prop)
  · exact (continuous_sliceMap.comp ha).clm_comp (continuous_ringMap.comp
      (f := fun z : (P.restrict _ hO).carrier × Icc (0 : ℝ) 1 =>
        ((1 : ℝ), (1 : ℝ), loopPart z.1.1.1)) (by fun_prop))
  · intro v u hv hu hv' hu'
    have hu₀ : u ∈ tangentSpace P.carrier v := by
      rw [hP]
      exact ht hv hu
    refine (P.total_restrict_mk hO hv hv.1 ⟨u, hu⟩ hu₀ rfl).trans (P.total_congr ?_ ?_)
    · show v = (slicePoint (arcPoint q 0 (loopPart v.1)) (restPart v.1), (1 - 0) * v.2)
      rw [arcPoint_zero q (hc₀ hv none), sub_zero, one_mul]
      refine Prod.ext (funext fun o => ?_) rfl
      rcases o with _ | i <;> rfl
    · show u = sliceMap (arcPoint q 0 (loopPart v.1)) (ringMap 1 1 (loopPart v.1) u)
      rw [arcPoint_zero q (hc₀ hv none), sliceMap_ringMap (hc₀ hv) (ht hv hu)]
  · intro v u hv hu hv' hu'
    have hx : v.1 ∈ sphereProd (sphereDims b 1) := hv.1.1
    have hu₀ : u ∈ tangentSpace (sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ)) v :=
      (tangentSpace_inter_of_isOpen hO hv.2 : tangentSpace (_ ∩ _) v = _) ▸ hu
    have hx₂ : (restPart v.1, 0) ∈ sphereProd b ×ˢ (univ : Set (Fin (1 + 1) → ℝ)) :=
      ⟨fun i => hx (some i), mem_univ _⟩
    refine ((ringStr hn (sliceStr hn P hP hq) rfl).total_restrict_mk hO hv hv.1 ⟨u, hu⟩ hu₀
      rfl).trans (((sliceStr hn P hP hq).total_comap _ _ _ _ _ _ hv.1 hu₀ hx₂
        (ringMap_mem hx hu₀ 1 1 _ 0) rfl rfl).trans (P.total_comap _ _ _ _ _ _ _ _ hv' hu' ?_ ?_))
    · rw [arcPoint_one hq, sub_self, zero_mul]
    · rw [ContinuousLinearMap.comp_apply, arcPoint_one hq]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj} {hn : n = ∑ i, b i + 2}

/-- **Both halves of the circle in the plane are invertible** when the circle is, `B` having a
circle factor. -/
theorem CircleInvertible.invHor_horFace_loopMap [DecidableEq κ]
    (hC : IsSymmetricMonoidalComplete C) (hb : ∃ i, b i = 1)
    {N : StructuredSubset F E n (PlaneSpace b)} {hN : N.carrier = sphereProd b ×ˢ univ}
    (hP : CircleInvertible Z hn N hN) {i : Fin 3} (hi : i = 2 ∨ i = 0) :
    InvHor C Z (((ringStr hn N hN).cell loopMap contDiff_loopMap _ (fits_loopMap _ rfl)).horFace
      i) := by
  have hc : N.Fits (planeMap (fun x _ => x) circleFun ∘ Prod.snd) Cuts.circleCuts :=
    fits_cupFun N hN fun h => Cuts.planeFits_circleCuts h
  have h₂ : InvHor C Z (((ringStr hn N hN).cell loopMap contDiff_loopMap _
      (fits_loopMap _ rfl)).horFace 2) := by
    have hK : N.Fits (planeMap (fun x _ => x) circleFun ∘ Prod.snd) Cuts.cupCuts :=
      fits_cupFun N hN fun h => Cuts.planeFits_cupCuts h 1
    have e : Cuts.circleCuts.select (SimplexCategory.δ 2) (𝟙 _) = Cuts.cupCuts :=
      Cuts.ext_ends (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
        Fin.forall_fin_one.2 rfl⟩) (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩,
          Fin.forall_fin_one.2 rfl⟩)
    refine (invHor_congr hC (Cell.cls_reindex _ _ (piZero_mk_cell_ringStr hn N hN hc))).2 ?_
    rw [N.reindex_cell _ hc, N.cell_congr
      (hf' := (contDiff_planeMap_cupFun_apply 1).comp contDiff_snd) (hc.select _ _) hK rfl e]
    exact invHor_cell_cup_of_circleInvertible hC hP (hP.invVert_saddle hC hb) hK
  rcases hi with rfl | rfl
  · exact h₂
  · refine HigherCat.TwoFold.invHor_horFace_zero hC _ h₂ ?_
    exact (congrArg (InvHor C Z) (horFace_cell_loopMap (ringStr hn N hN) rfl)).mpr
      (hP _ contDiff_loopHeight (-1) 0 _ _ (neg_ne_zero.2 one_ne_zero) between_loopHeight)

/-- **The slices at opposite points of the circle** have invertible circles together. -/
theorem circleInvertible_sliceStr_neg (hC : IsSymmetricMonoidalComplete C)
    {P : StructuredSubset F E n (LineSpace (sphereDims b 1))}
    {hP : P.carrier = sphereProd (sphereDims b 1) ×ˢ univ} {q : Fin (1 + 1) → ℝ}
    (hq : sumSq q = 1) (hq' : sumSq (-q) = 1)
    (h : CircleInvertible Z hn (sliceStr hn P hP hq) rfl) :
    CircleInvertible Z hn (sliceStr hn P hP hq') rfl := by
  obtain ⟨r, hr₀, hr₁⟩ : ∃ r : Fin (1 + 1) → ℝ, r 0 = -q 1 ∧ r 1 = q 0 :=
    ⟨![-q 1, q 0], rfl, rfl⟩
  let θ : ℝ → Fin (1 + 1) → ℝ := fun p => Real.cos (p * Real.pi) • q + Real.sin (p * Real.pi) • r
  have hθ : Continuous θ := by fun_prop
  have hθ₁ : ∀ p, sumSq (θ p) = 1 := fun p => by
    have e := Real.sin_sq_add_cos_sq (p * Real.pi)
    have e' := hq
    rw [sumSq_two] at e' ⊢
    simp only [θ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr₀, hr₁]
    linear_combination e' + (q 0 ^ 2 + q 1 ^ 2) * e
  have H : IsCentrePath P (sliceStr hn P hP hq) (sliceStr hn P hP hq')
      (fun p x => (slicePoint (θ p) x, 0)) fun p _ => sliceMap (θ p) := by
    refine ⟨rfl, rfl, (continuous_slicePoint.comp ((hθ.comp continuous_fst).prodMk
      continuous_snd)).prodMk continuous_const, continuous_sliceMap.comp (hθ.comp continuous_fst),
      fun p _ x hx => hP ▸ ⟨slicePoint_mem (hθ₁ p) hx, mem_univ _⟩,
      fun p _ x hx u hu => hP ▸ sliceMap_mem (hθ₁ p) hx hu 0,
      fun _ _ _ _ _ _ h => sliceMap_eq_zero h,
      fun x u hv hu hv' hu' => P.total_comap _ _ _ _ _ _ hv hu hv' hu' ?_ ?_,
      fun x u hv hu hv' hu' => P.total_comap _ _ _ _ _ _ hv hu hv' hu' ?_ ?_⟩
    all_goals simp [θ]
  exact (H.circleInvertible hC).1 h

/-- The closed 1-morphism, cut in two and read in one direction of the line, is invertible when the
circle of a slice is. -/
theorem invHor_horFace_one_loopMap (hC : IsSymmetricMonoidalComplete C) (hb : ∃ i, b i = 1)
    {P : StructuredSubset F E n (LineSpace (sphereDims b 1))}
    {hP : P.carrier = sphereProd (sphereDims b 1) ×ˢ univ} {q : Fin (1 + 1) → ℝ}
    (hq : q = ![1, 0]) {hq₁ : sumSq q = 1} (h : CircleInvertible Z hn (sliceStr hn P hP hq₁) rfl) :
    InvHor C Z ((P.cell loopMap contDiff_loopMap _ (fits_loopMap P hP)).horFace 1) := by
  classical
  have hq₂ : sumSq (-q) = 1 := by
    rw [sumSq_two] at hq₁ ⊢
    simpa using hq₁
  have key : ∀ {r : Fin (1 + 1) → ℝ} (hr : sumSq r = 1) {i : Fin 3}, i = 2 ∨ i = 0 →
      (∀ v ∈ P.carrier, (Cuts.circleCuts.select (SimplexCategory.δ i) (𝟙 _)).InBox (loopMap v) →
        -(1 / 2) ≤ loopPart v.1 ⬝ᵥ r) → CircleInvertible Z hn (sliceStr hn P hP hr) rfl →
      InvHor C Z ((P.cell loopMap contDiff_loopMap _ (fits_loopMap P hP)).horFace i) :=
    fun {r} hr {i} hi hbox h => by
      have h₁ := h.invHor_horFace_loopMap hC hb hi
      rw [Cell.horFace, StructuredSubset.reindex_cell] at h₁ ⊢
      exact (invHor_congr hC (piZero_mk_cell_eq_ringStr_sliceStr hn P hP hr contDiff_loopMap _ _
        hbox)).2 h₁
  have hR : ∀ {v : LineSpace (sphereDims b 1)}, -1 / 16 < -1 * v.2 + 0 → -1 * v.2 + 0 < 1 / 16 →
      1 / 4 < polarRadius 2 (v.2 + 1 / 4) := fun {v} h₁ h₂ =>
    lt_of_pow_lt_pow_left₀ 2 (polarRadius_pos two_pos _).le (by
      rw [polarRadius_sq two_pos (by linarith)]
      linarith)
  have hd : ∀ v : LineSpace (sphereDims b 1), loopPart v.1 ⬝ᵥ q = loopPart v.1 0 := fun v => by
    subst hq
    exact (Fin.sum_univ_two _).trans (by simp)
  refine HigherCat.TwoFold.invHor_horFace_one hC _ (key hq₂ (Or.inl rfl) (fun v hv hb => ?_)
    (circleInvertible_sliceStr_neg hC hq₁ hq₂ h)) (key hq₁ (Or.inr rfl) (fun v hv hb => ?_) h)
  · have h₁ : 1 + polarRadius 2 (v.2 + 1 / 4) * loopPart v.1 0 < 9 / 8 := (hb 0).2
    have h₂ := hR (hb 1).1 (hb 1).2
    rw [dotProduct_neg, hd, neg_le_neg_iff]
    by_contra! h₃
    nlinarith
  · have h₁ : 7 / 8 < 1 + polarRadius 2 (v.2 + 1 / 4) * loopPart v.1 0 := (hb 0).1
    have h₂ := hR (hb 1).1 (hb 1).2
    rw [hd]
    by_contra! h₃
    nlinarith

section Reverse

variable {ι : Type} [Fintype ι] {a : ι → ℕ}

/-- The reversal of the line. -/
def lineRev : LineSpace a →L[ℝ] LineSpace a :=
  (ContinuousLinearMap.id ℝ _).prodMap (-ContinuousLinearMap.id ℝ ℝ)

omit [Fintype ι] in
/-- The reversal in coordinates. -/
theorem lineRev_apply (v : LineSpace a) : lineRev v = (v.1, -v.2) := rfl

omit [Fintype ι] in
/-- The reversal is an involution. -/
theorem lineRev_lineRev (v : LineSpace a) : lineRev (lineRev v) = v :=
  Prod.ext rfl (neg_neg v.2)

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- A structure with the line reversed. -/
def revStr (P : StructuredSubset F E n (LineSpace a)) (hP : P.carrier = sphereProd a ×ˢ univ) :
    StructuredSubset F E n (LineSpace a) :=
  P.comap P.isSubmanifold (g := lineRev) (L := fun _ => lineRev)
    (fun v hv => by rw [hP] at hv ⊢; exact ⟨hv.1, mem_univ _⟩)
    (fun v hv u hu => by
      rw [hP] at hv hu ⊢
      exact (mem_tangentSpace_sphereProd (z := lineRev v) hv.1).2
        ((mem_tangentSpace_sphereProd (u := u) hv.1).1 hu))
    (fun v _ u _ h => by rw [← lineRev_lineRev u, h, map_zero]) lineRev.continuous.continuousOn
    continuousOn_const

/-- The closed 1-morphism with the line reversed. -/
theorem piZero_mk_cell_revStr (P : StructuredSubset F E n (LineSpace a))
    (hP : P.carrier = sphereProd a ×ˢ univ) {f f' : LineSpace a → Fin (1 + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (hff' : ∀ v, f' (lineRev v) = f v) {I : Cuts 1 0}
    (h : P.Fits f I) (h' : (revStr P hP).Fits f' I) :
    SSet.π₀.mk (P.cell f hf I h) = SSet.π₀.mk ((revStr P hP).cell f' hf' I h') := by
  have hrM : MapsTo (lineRev (a := a)) P.carrier P.carrier := fun v hv => by
    rw [hP] at hv ⊢
    exact ⟨hv.1, mem_univ _⟩
  have hr : ContDiff ℝ ∞ (lineRev (a := a)) := (lineRev (a := a)).contDiff (𝕜 := ℝ)
  refine P.piZero_mk_cell_eq_of_transport (revStr P hP) hr hr hrM hrM (fun v _ => lineRev_lineRev v)
    (fun v _ => lineRev_lineRev v) (fun v u u' hu => ?_) hf hf' (fun v _ => hff' v) h
  refine P.total_comap _ _ _ _ _ _ (hrM v.2) u'.2 v.2 u.2 (lineRev_lineRev v.1) ?_
  rw [hu, (lineRev (a := a)).fderiv, lineRev_lineRev]

end Reverse

/-- The slice of the reversed structure is the slice composed with a reflection of the plane. -/
theorem circleInvertible_sliceStr_revStr (hC : IsSymmetricMonoidalComplete C)
    {P : StructuredSubset F E n (LineSpace (sphereDims b 1))}
    {hP : P.carrier = sphereProd (sphereDims b 1) ×ˢ univ} {q : Fin (1 + 1) → ℝ}
    (hq : q = ![1, 0]) {hq₁ : sumSq q = 1} (h : CircleInvertible Z hn (sliceStr hn P hP hq₁) rfl) :
    CircleInvertible Z hn (sliceStr hn (revStr P hP) hP hq₁) rfl := by
  have hA : IsTurn fun _ : (i : κ) → Fin (b i + 1) → ℝ => -flipMap (-1) :=
    (isTurn_flipMap (by norm_num)).neg
  have H : IsCentrePath P (turnStr (sliceStr hn P hP hq₁) rfl hA)
      (sliceStr hn (revStr P hP) hP hq₁) (fun _ x => (slicePoint q x, 0))
      fun _ _ => lineRev.comp (sliceMap q) := by
    have ht : ∀ x ∈ sphereProd b, ∀ u ∈ tangentSpace (sphereProd b ×ˢ univ) (x, 0),
        lineRev (sliceMap q u) ∈ tangentSpace P.carrier (slicePoint q x, 0) := fun x hx u hu => by
      have hm := slicePoint_mem hq₁ hx
      rw [hP]
      exact (mem_tangentSpace_sphereProd (z := (slicePoint q x, 0)) hm).2
        ((mem_tangentSpace_sphereProd (z := (slicePoint q x, 0)) (u := sliceMap q u) hm).1
          (sliceMap_mem hq₁ hx hu 0))
    refine ⟨rfl, rfl, (continuous_slicePoint.comp (continuous_const.prodMk continuous_snd)).prodMk
      continuous_const, continuous_const, fun _ _ x hx => hP ▸ ⟨slicePoint_mem hq₁ hx, mem_univ _⟩,
      fun _ _ => ht, fun _ _ _ _ u _ h => sliceMap_eq_zero (θ := q) ?_, fun x u hv hu hv' hu' => ?_,
      fun x u hv hu hv' hu' => ?_⟩
    · rw [← lineRev_lineRev (sliceMap q u), show lineRev (sliceMap q u) = 0 from h, map_zero]
    · have hu₂ : (ContinuousLinearMap.id ℝ _).prodMap (-flipMap (-1)) u ∈
          tangentSpace (sphereProd b ×ˢ (univ : Set (Fin (1 + 1) → ℝ))) (x, 0) :=
        (mem_tangentSpace_sphereProd (z := (x, 0)) hv.1).2
          ((mem_tangentSpace_sphereProd (z := (x, 0)) (u := u) hv.1).1 hu)
      refine ((sliceStr hn P hP hq₁).total_comap _ _ _ _ _ _ hv hu hv hu₂ rfl rfl).trans
        (P.total_comap _ _ _ _ _ _ _ _ hv' hu' rfl ?_)
      have hd : ∀ w : Fin (1 + 1) → ℝ, w ⬝ᵥ q = w 0 := fun w => by
        subst hq
        exact (Fin.sum_univ_two _).trans (by simp)
      show sliceMap q (u.1, -flipMap (-1) u.2) = lineRev (sliceMap q u)
      rw [lineRev_apply, sliceMap_apply, sliceMap_apply, hd, hd, flipMap_apply, hq]
      refine Prod.ext (funext fun o => ?_) rfl
      rcases o with _ | i
      · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> simp [slicePoint]
      · rfl
    · refine ((revStr P hP).total_comap _ _ _ _ _ _ hv hu (hP ▸ ⟨slicePoint_mem hq₁ hv.1,
        mem_univ _⟩) ?_ rfl rfl).trans (P.total_comap _ _ _ _ _ _ _ _ hv' hu' ?_ rfl)
      · rw [show (revStr P hP).carrier = _ from hP]
        exact sliceMap_mem hq₁ hv.1 hu 0
      · exact Prod.ext rfl neg_zero
  exact (H.circleInvertible hC).1 (h.turn hC hA)

/-- **A closed 1-morphism is invertible when the circle of a slice is**, `B` having a circle
factor. -/
theorem axisInvertible_of_slice (hC : IsSymmetricMonoidalComplete C) (hb : ∃ i, b i = 1)
    {P : StructuredSubset F E n (LineSpace (sphereDims b 1))}
    {hP : P.carrier = sphereProd (sphereDims b 1) ×ˢ univ} {q : Fin (1 + 1) → ℝ}
    (hq : q = ![1, 0]) {hq₁ : sumSq q = 1} (h : CircleInvertible Z hn (sliceStr hn P hP hq₁) rfl) :
    AxisInvertible Z P := by
  refine axisInvertible_of_exists hC P hP fun σ hσ => ?_
  rcases hσ.lt_or_gt with hσ | hσ
  · exact ⟨_, contDiff_loopHeight, -1, 0, _, _, by linarith, between_loopHeight,
      (congrArg (InvHor C Z) (horFace_cell_loopMap P hP)).mp
        (invHor_horFace_one_loopMap hC hb hq h)⟩
  · have hr : ContDiff ℝ ∞ fun v : LineSpace (sphereDims b 1) => loopHeight (lineRev v) :=
      contDiff_loopHeight.comp ((lineRev (a := sphereDims b 1)).contDiff (𝕜 := ℝ))
    have hbt : Between (fun v : LineSpace (sphereDims b 1) => loopHeight (lineRev v))
        (Cuts.circleCuts.select (SimplexCategory.δ 1) (𝟙 _)) := fun v hv =>
      between_loopHeight _ ⟨hv.1, mem_univ _⟩
    refine ⟨_, hr, 1, 0, _, fits_affine P hP hr one_ne_zero hbt, by linarith, hbt, ?_⟩
    exact (invHor_congr hC (piZero_mk_cell_revStr P hP _ _ (fun v => by
      simp [lineRev_apply, affineFun]) _ _)).2 ((congrArg (InvHor C Z)
        (horFace_cell_loopMap (revStr P hP) hP)).mp (invHor_horFace_one_loopMap hC hb hq
          (circleInvertible_sliceStr_revStr hC hq h)))

end FurtherTheorems.TorusCircles
