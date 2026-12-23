import Canon.Lemmas.Bordism.Torus.ProductHalf
import Canon.Lemmas.Bordism.Torus.ProductJoin
import Canon.Lemmas.Bordism.Torus.ProductPullback

/-!
# Splitting a factor of a product of spheres

An orthogonal splitting `ℝ^(q+1) = ℝ^(α+1) × ℝ^m` of the ambient space of one factor `S^q`
identifies the part of `S^q` away from `0 × S^(m-1)` with `S^α × D^m`.  So the part of the product
over a side of a cut is the disc half of a product with one smaller sphere and a torus.

## Main definitions

* `HigherBord.Torus.splitDims`: the dimensions of the new product.
* `HigherBord.Torus.splitChart`, `HigherBord.Torus.splitParam`: the identification.
* `HigherBord.Torus.MiddleInvertible Z a m`: the objects in the middle of the cuts have
  invertible values.

## Main results

* `HigherBord.Torus.invHor_cell_split_side`: a side of a cut is invertible.
-/

noncomputable section

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

variable {ι : Type} {a : ι → ℕ} {i₀ : ι} {α m : ℕ}
  (L : (Fin (a i₀ + 1) → ℝ) ≃L[ℝ] (Fin (α + 1) → ℝ) × (Fin m → ℝ))

/-- The dimensions of the spheres after the factor `i₀` is replaced by a sphere of dimension
`α`. -/
abbrev splitDims (a : ι → ℕ) (i₀ : ι) (α : ℕ) : Option {i : ι // i ≠ i₀} → ℕ := fun o =>
  o.elim α fun k => a k

/-- The coordinates on the product with the split factor. -/
def splitChart (x : LineSpace a) : DiscSpace (splitDims a i₀ α) m :=
  (fun o => match o with
    | none => (joinChart (L (x.1 i₀))).1
    | some k => x.1 k, (joinChart (L (x.1 i₀))).2, x.2)

variable [DecidableEq ι]

/-- The point with given coordinates. -/
def splitParam (z : DiscSpace (splitDims a i₀ α) m) : LineSpace a :=
  ((Equiv.piSplitAt i₀ fun i => Fin (a i + 1) → ℝ).symm
    (L.symm (joinParam (z.1 none, z.2.1)), fun k => z.1 (some k)), z.2.2)

/-- The new factor of the point with given coordinates. -/
theorem splitParam_self (z : DiscSpace (splitDims a i₀ α) m) :
    (splitParam L z).1 i₀ = L.symm (joinParam (z.1 none, z.2.1)) := by
  simp [splitParam]

/-- The other factors of the point with given coordinates. -/
theorem splitParam_ne (z : DiscSpace (splitDims a i₀ α) m) {i : ι} (h : i ≠ i₀) :
    (splitParam L z).1 i = z.1 (some ⟨i, h⟩) := by
  simp [splitParam, h]
  rfl

/-- The map that moves a point into the unit disc bundle, fixing radius at most `√(3/4)`. -/
def discRetract {κ : Type} {b : κ → ℕ} (z : DiscSpace b m) : DiscSpace b m :=
  (z.1, (1 - Real.smoothTransition (8 * sumSq z.2.1 - 6)) • z.2.1, z.2.2)

variable [Fintype ι]

/-- The coordinates are smooth. -/
theorem contDiff_splitChart : ContDiff ℝ ∞ (splitChart (i₀ := i₀) L) := by
  have h : ContDiff ℝ ∞ fun x : LineSpace a => joinChart (L (x.1 i₀)) :=
    contDiff_joinChart.comp (L.contDiff.comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : ι => Fin (a i + 1) → ℝ) i₀).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)).contDiff (𝕜 := ℝ)))
  refine (contDiff_pi.2 fun o => ?_).prodMk (h.snd.prodMk contDiff_snd)
  rcases o with _ | k
  · exact h.fst
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : ι => Fin (a i + 1) → ℝ) k.1).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).contDiff (𝕜 := ℝ)

/-- The point depends smoothly on its coordinates. -/
theorem contDiff_splitParam : ContDiff ℝ ∞ (splitParam (i₀ := i₀) L) := by
  refine (contDiff_pi.2 fun i => ?_).prodMk (contDiff_snd.comp contDiff_snd)
  by_cases h : i = i₀
  · subst h
    show ContDiff ℝ ∞ fun z => (splitParam L z).1 i
    rw [funext fun z => splitParam_self L z]
    exact L.symm.contDiff.comp (contDiff_joinParam.comp
      (((contDiff_pi.1 contDiff_fst none)).prodMk (contDiff_fst.comp contDiff_snd)))
  · show ContDiff ℝ ∞ fun z => (splitParam L z).1 i
    rw [funext fun z => splitParam_ne L z h]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (splitDims a i₀ α o + 1) → ℝ)
      (some (⟨i, h⟩ : {i : ι // i ≠ i₀}))).comp
        (ContinuousLinearMap.fst ℝ _ ((Fin m → ℝ) × ℝ))).contDiff (𝕜 := ℝ)

variable {L}

omit [DecidableEq ι] [Fintype ι] in
/-- The retraction is continuous. -/
theorem continuous_discRetract {κ : Type} {b : κ → ℕ} :
    Continuous (discRetract (m := m) (b := b)) :=
  continuous_fst.prodMk (((continuous_const.sub (Real.smoothTransition.continuous.comp
    ((continuous_const.mul (contDiff_sumSq.continuous.comp
      (continuous_fst.comp continuous_snd))).sub continuous_const))).smul
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))

omit [DecidableEq ι] [Fintype ι] in
/-- The retraction has image in the disc bundle of radius less than `√(7/8)`. -/
theorem sumSq_discRetract_lt {κ : Type} {b : κ → ℕ} (z : DiscSpace b m) :
    sumSq (discRetract z).2.1 < 7 / 8 := by
  show sumSq ((1 - Real.smoothTransition (8 * sumSq z.2.1 - 6)) • z.2.1) < 7 / 8
  rw [sumSq_smul]
  have h0 := Real.smoothTransition.nonneg (8 * sumSq z.2.1 - 6)
  have h1 := Real.smoothTransition.le_one (8 * sumSq z.2.1 - 6)
  have hs := sumSq_nonneg z.2.1
  rcases lt_or_ge (sumSq z.2.1) (7 / 8) with h | h
  · have : (1 - Real.smoothTransition (8 * sumSq z.2.1 - 6)) ^ 2 ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    nlinarith
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * sumSq z.2.1 - 6 by linarith)]
    norm_num

omit [DecidableEq ι] [Fintype ι] in
/-- The retraction fixes the points of radius less than `√(3/4)`. -/
theorem discRetract_of_lt {κ : Type} {b : κ → ℕ} {z : DiscSpace b m}
    (h : sumSq z.2.1 < 3 / 4) : discRetract z = z := by
  simp [discRetract, Real.smoothTransition.zero_of_nonpos
    (show 8 * sumSq z.2.1 - 6 ≤ 0 by linarith)]

omit [Fintype ι] in
/-- The point with given coordinates in the disc lies on the product of spheres. -/
theorem splitParam_mem (hL : ∀ x, sumSq (L x).1 + sumSq (L x).2 = sumSq x)
    {z : DiscSpace (splitDims a i₀ α) m} (hz : z.1 ∈ sphereProd (splitDims a i₀ α))
    (h : sumSq z.2.1 ≤ 7 / 8) : (splitParam L z).1 ∈ sphereProd a := by
  intro i
  by_cases hi : i = i₀
  · subst hi
    rw [splitParam_self]
    show sumSq (L.symm _) = 1
    rw [← hL, ContinuousLinearEquiv.apply_symm_apply]
    exact (joinParam_mem (q := (z.1 none, z.2.1)) (hz none) h).2
  · rw [splitParam_ne L z hi]
    exact hz (some ⟨i, hi⟩)

omit [Fintype ι] in
/-- The coordinates invert the parametrisation on the disc. -/
theorem splitChart_splitParam {z : DiscSpace (splitDims a i₀ α) m}
    (hz : z.1 ∈ sphereProd (splitDims a i₀ α)) (h : sumSq z.2.1 ≤ 7 / 8) :
    splitChart L (splitParam L z) = z := by
  have e : joinChart (L ((splitParam L z).1 i₀)) = (z.1 none, z.2.1) := by
    rw [splitParam_self, ContinuousLinearEquiv.apply_symm_apply]
    exact joinChart_joinParam (q := (z.1 none, z.2.1)) (hz none) h
  refine Prod.ext (funext fun o => ?_) (Prod.ext (congrArg Prod.snd e :) rfl)
  rcases o with _ | k
  · exact (congrArg Prod.fst e :)
  · exact splitParam_ne L z k.2

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinates of a point away from the removed sphere lie on the new product. -/
theorem splitChart_mem (hL : ∀ x, sumSq (L x).1 + sumSq (L x).2 = sumSq x) {x : LineSpace a}
    (hx : x.1 ∈ sphereProd a) (h : 1 / 8 ≤ sumSq (L (x.1 i₀)).1) :
    (splitChart L x).1 ∈ sphereProd (splitDims a i₀ α) := by
  rintro (_ | k)
  · exact (joinChart_mem ((hL _).trans (hx i₀)) h).1
  · exact hx k

omit [Fintype ι] in
/-- The parametrisation inverts the coordinates away from the removed sphere. -/
theorem splitParam_splitChart (hL : ∀ x, sumSq (L x).1 + sumSq (L x).2 = sumSq x) {x : LineSpace a}
    (hx : x.1 ∈ sphereProd a) (h : 1 / 8 ≤ sumSq (L (x.1 i₀)).1) :
    splitParam L (splitChart L x) = x := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i = i₀
  · subst hi
    rw [splitParam_self]
    show L.symm (joinParam (joinChart (L (x.1 i)))) = x.1 i
    rw [joinParam_joinChart ((hL _).trans (hx i)) h, ContinuousLinearEquiv.symm_apply_apply]
  · exact splitParam_ne L (splitChart L x) hi

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- The objects cut out of `Q × ℝ^m × ℝ` by levels `c + σ |y|²` with `|y|²` between `1/4` and
`3/4` have invertible values. -/
def MiddleInvertible {κ : Type} [Fintype κ]
    (Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj) (b : κ → ℕ) (m : ℕ) : Prop :=
  ∀ (N : StructuredSubset F E n (DiscSpace b m)), N.carrier = sphereProd b ×ˢ univ →
    ∀ (c σ : ℝ), σ ≠ 0 → ∀ (J : Cuts 0 0),
      (∀ h, J.left 0 0 ≤ c + σ * h → c + σ * h ≤ J.right 0 0 → 1 / 4 ≤ h ∧ h ≤ 3 / 4) →
      ∀ h : N.Fits (discFun c σ) J, InvObj C Z (N.cell (discFun c σ) contDiff_discFun J h).toObj

omit [DecidableEq ι] in
/-- The product of the split spheres times the disc space is a submanifold of the dimension of
the product of the spheres times the line. -/
theorem isSubmanifold_splitDims [DecidableEq ι] (hn : n = ∑ o, splitDims a i₀ α o + m + 1) :
    IsSubmanifold n (sphereProd (splitDims a i₀ α) ×ˢ (univ : Set ((Fin m → ℝ) × ℝ))) := by
  have h := isSubmanifold_sphereProd (W := (Fin m → ℝ) × ℝ) (splitDims a i₀ α)
  rwa [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin,
    ← add_assoc, ← hn] at h

/-- **A side of a cut of a split factor is an invertible 1-morphism.** -/
theorem invHor_cell_split_side (hC : IsSymmetricMonoidalComplete C)
    (hL : ∀ x, sumSq (L x).1 + sumSq (L x).2 = sumSq x)
    (hn : n = ∑ o, splitDims a i₀ α o + m + 1)
    (hP : ClosedInvertible Z (withCircles (splitDims a i₀ α) m))
    (hM : MiddleInvertible Z (splitDims a i₀ α) m)
    (N : StructuredSubset F E n (LineSpace a)) (hN : N.carrier = sphereProd a ×ˢ univ)
    {s : LineSpace a → ℝ} (hs : ContDiff ℝ ∞ s) {c σ : ℝ} (hσ : σ ≠ 0)
    (hsL : ∀ x ∈ N.carrier, s x = c + σ * sumSq (L (x.1 i₀)).2) (T : Cuts 2 0)
    (hlo : ∀ h ∈ Icc (0 : ℝ) (2 * m), T.right 0 0 < c + σ * h)
    (hhi : ∀ h ∈ Icc (0 : ℝ) (2 * m), c + σ * h < T.left 0 (2 : Fin 3))
    (hmid : ∀ h, T.left 0 (1 : Fin 3) ≤ c + σ * h → c + σ * h ≤ T.right 0 (1 : Fin 3) →
      1 / 4 ≤ h ∧ h ≤ 3 / 4)
    {i : Fin 3} (hi : i = 2 ∨ i = 0)
    (hside : ∀ y : Fin (1 + 1) → ℝ, (T.select (SimplexCategory.δ i) (𝟙 _)).InBox y →
      ∀ h, 0 ≤ h → y 0 = c + σ * h → h ≤ 7 / 10)
    (hreg : ∀ j h, 0 ≤ h → (T.select (SimplexCategory.δ i) (𝟙 _)).left 0 j ≤ c + σ * h →
      c + σ * h ≤ (T.select (SimplexCategory.δ i) (𝟙 _)).right 0 j → 0 < h)
    (h : N.Fits (lineFun s) (T.select (SimplexCategory.δ i) (𝟙 _))) :
    InvHor C Z (N.cell (lineFun s) (contDiff_lineFun hs) _ h) := by
  set b := splitDims a i₀ α
  have hO : IsOpen {z : DiscSpace b m | sumSq z.2.1 < 7 / 8} := isOpen_Iio.preimage
    (contDiff_sumSq.continuous.comp (continuous_fst.comp continuous_snd))
  have hkM : MapsTo (splitParam L)
      ((sphereProd b ×ˢ univ) ∩ {z : DiscSpace b m | sumSq z.2.1 < 7 / 8}) N.carrier := fun z hz =>
    hN ▸ ⟨splitParam_mem hL hz.1.1 (le_of_lt hz.2), mem_univ _⟩
  have hgk : LeftInvOn (splitChart L) (splitParam L)
      ((sphereProd b ×ˢ univ) ∩ {z : DiscSpace b m | sumSq z.2.1 < 7 / 8}) := fun z hz =>
    splitChart_splitParam hz.1.1 (le_of_lt hz.2)
  have hψ : ∀ z ∈ sphereProd b ×ˢ (univ : Set ((Fin m → ℝ) × ℝ)), discRetract z ∈
      (sphereProd b ×ˢ univ) ∩ {z : DiscSpace b m | sumSq z.2.1 < 7 / 8} := fun z hz =>
    ⟨⟨hz.1, mem_univ _⟩, sumSq_discRetract_lt z⟩
  have hψt : ∀ z ∈ sphereProd b ×ˢ (univ : Set ((Fin m → ℝ) × ℝ)),
      tangentSpace (sphereProd b ×ˢ (univ : Set ((Fin m → ℝ) × ℝ))) (discRetract z) =
        tangentSpace (sphereProd b ×ˢ univ) z := fun z hz => by
    ext u
    exact (mem_tangentSpace_sphereProd (z := discRetract z) hz.1).trans
      (mem_tangentSpace_sphereProd (z := z) hz.1).symm
  let N' := N.pullChart (isSubmanifold_splitDims hn) (contDiff_splitParam L) (contDiff_splitChart L)
    hO hkM hgk continuous_discRetract hψ hψt
  have hr : ∀ y : Fin (1 + 1) → ℝ, (T.select (SimplexCategory.δ i) (𝟙 _)).InBox y →
      ∀ h, 0 ≤ h → y 0 = c + σ * h → h ≤ 3 / 4 := fun y hy h h0 he =>
    (hside y hy h h0 he).trans (by norm_num)
  have hN' : N'.Fits (discFun c σ) (T.select (SimplexCategory.δ i) (𝟙 _)) :=
    fits_discFun N' rfl hσ hr hreg
  have key : InvHor C Z (N'.cell (discFun c σ) contDiff_discFun _ hN') :=
    invHor_cell_disc_of_torus_cut hC N' rfl hn hσ hP T hlo hhi hmid
      (fun hF => hM N' rfl c σ hσ _ hmid hF) hi hr hN'
  have hsx : ∀ x : LineSpace a, x ∈ N.carrier → sumSq (L (x.1 i₀)).1 + sumSq (L (x.1 i₀)).2 = 1 :=
    fun x hx => (hL _).trans ((hN ▸ hx : x ∈ sphereProd a ×ˢ univ).1 i₀)
  have hcont : Continuous fun x : LineSpace a => sumSq (L (x.1 i₀)).1 :=
    contDiff_sumSq.continuous.comp (continuous_fst.comp (L.continuous.comp
      ((continuous_apply i₀).comp continuous_fst)))
  have hcont' : Continuous fun z : DiscSpace b m => sumSq z.2.1 :=
    contDiff_sumSq.continuous.comp (continuous_fst.comp continuous_snd)
  refine (invHor_congr hC (StructuredSubset.piZero_mk_cell_pullChart N (isSubmanifold_splitDims hn)
    (contDiff_splitParam L) (contDiff_splitChart L) hO hkM hgk continuous_discRetract hψ hψt
    (O₁ := {z : DiscSpace b m | sumSq z.2.1 < 3 / 4}) (isOpen_Iio.preimage hcont')
    (fun z hz => discRetract_of_lt hz.2)
    (O₂ := {x : LineSpace a | 1 / 4 < sumSq (L (x.1 i₀)).1}) (isOpen_Ioi.preimage hcont)
    ?_ ?_ ?_ (contDiff_lineFun hs) contDiff_discFun ?_
    (K₁ := {z : DiscSpace b m | sumSq z.2.1 ≤ 7 / 10}) (isClosed_le hcont' continuous_const)
    (fun z hz => (show sumSq z.2.1 ≤ 7 / 10 from hz).trans_lt (by norm_num))
    (fun z _ hb => hside _ hb _ (sumSq_nonneg _) rfl)
    (K₂ := {x : LineSpace a | 3 / 10 ≤ sumSq (L (x.1 i₀)).1}) (isClosed_le continuous_const hcont)
    (fun x hx => lt_of_lt_of_le (by norm_num) (show 3 / 10 ≤ sumSq (L (x.1 i₀)).1 from hx))
    ?_ h hN')).1 key
  · intro z hz
    refine ⟨hkM ⟨hz.1, lt_trans (show sumSq z.2.1 < 3 / 4 from hz.2) (by norm_num)⟩, ?_⟩
    have h34 : sumSq z.2.1 < 3 / 4 := hz.2
    show 1 / 4 < sumSq (L ((splitParam L z).1 i₀)).1
    rw [splitParam_self, ContinuousLinearEquiv.apply_symm_apply]
    exact lt_of_lt_of_eq (show 1 / 4 < 1 - sumSq z.2.1 by linarith)
      (joinParam_mem (q := (z.1 none, z.2.1)) (hz.1.1 none)
        (show sumSq z.2.1 ≤ 7 / 8 by linarith)).1.symm
  · intro x hx
    have h14 : 1 / 4 < sumSq (L (x.1 i₀)).1 := hx.2
    refine ⟨⟨splitChart_mem hL (hN ▸ hx.1 : x ∈ sphereProd a ×ˢ univ).1 (by linarith),
      mem_univ _⟩, ?_⟩
    show sumSq (L (x.1 i₀)).2 < 3 / 4
    linarith [hsx x hx.1]
  · exact fun x hx => splitParam_splitChart hL (hN ▸ hx.1 : x ∈ sphereProd a ×ˢ univ).1
      (by have h14 : 1 / 4 < sumSq (L (x.1 i₀)).1 := hx.2; linarith)
  · intro z hz
    have h34 : sumSq z.2.1 < 3 / 4 := hz.2
    have hm := hkM ⟨hz.1, lt_trans h34 (by norm_num)⟩
    show lineFun s (splitParam L z) = discFun c σ z
    rw [lineFun, hsL _ hm, splitParam_self, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · intro x hx hb
    show 3 / 10 ≤ sumSq (L (x.1 i₀)).1
    linarith [hsx x hx, hside _ hb _ (sumSq_nonneg (L (x.1 i₀)).2) (hsL x hx)]

end HigherBord.Torus
