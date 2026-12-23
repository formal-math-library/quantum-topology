/-
Squares of retimings and of products of levels over a part of a step.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.NormalSimplices
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.OuterParts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.RetimedFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ShiftSquare

/-!
# The squares over a part of a step

Over a part of a step without critical points two squares are read in the tetrahedron through the
corners `(0, 0), (1, 0), (0, 1), (1, 1)` of its vertices.  In the first the height is retimed
along the first side towards a value which moves along the second; in the second the products of
the moving level are turned back along the first side while their frames run to the stabilised
ones and their intervals to the unit interval.  Both keep off the intervals of the first
direction.

## Main definitions

* `FusionFieldTheory.Handles.Tower.smoothWeight`: the smooth step of an affine function.
* `FusionFieldTheory.Handles.Tower.movingInterval`, `FusionFieldTheory.Handles.Tower.partFamily`:
  the intervals of the squares.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_retimeSquare`: **the square of retimings.**
* `FusionFieldTheory.Handles.Tower.NormalFrames.exists_liftSquare`: **the square of products.**
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {l m : ℕ}

/-- The smooth step of the affine function with the values `d` at the vertices, on all of
space. -/
def smoothWeight (d : Fin (l + 1) → ℝ) (x : Fin (l + 1) → ℝ) : ℝ :=
  Real.smoothTransition (∑ j, d j * x j)

/-- The step is smooth. -/
theorem contDiff_smoothWeight (d : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (smoothWeight d) :=
  Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j))

/-- The step lies between zero and one. -/
theorem smoothWeight_mem_Icc (d : Fin (l + 1) → ℝ) (x : Fin (l + 1) → ℝ) :
    smoothWeight d x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The step pulled back along a map of vertices. -/
theorem smoothWeight_map (d : Fin (l + 1) → ℝ) (f : Fin (m + 1) → Fin (l + 1))
    (s : ExtSimplex m) :
    smoothWeight d (ExtSimplex.map f s).1 = smoothWeight (d ∘ f) s.1 :=
  congrArg Real.smoothTransition (weight_map d f s)

/-- The step of the values zero and one is that of the second coordinate. -/
theorem smoothWeight_zero_one (x : Fin 2 → ℝ) :
    smoothWeight ![0, 1] x = Real.smoothTransition (x 1) := by
  simp [smoothWeight, Fin.sum_univ_two]

/-- The step of one value is constant on the simplex. -/
theorem smoothWeight_const (b : ℝ) (s : ExtSimplex l) :
    smoothWeight (fun _ : Fin (l + 1) => b) s.1 = Real.smoothTransition b :=
  congrArg Real.smoothTransition (weight_const b s)

/-- One interval with smooth moving ends. -/
def movingInterval (A B : (Fin (l + 1) → ℝ) → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (h : ∀ s : ExtSimplex l, A s.1 < B s.1) : IntSimplex 0 l where
  a _ s := A s.1
  b _ s := B s.1
  smooth_a _ := ⟨A, hA, fun _ => rfl⟩
  smooth_b _ := ⟨B, hB, fun _ => rfl⟩
  lt _ s := h s
  a_mono _ _ _ _ := le_rfl
  b_mono _ _ _ _ := le_rfl

/-- The intervals of a part with the ends `xs` in a moving interval of the last direction. -/
def partFamily (xs : Fin 2 → ℝ) (hxs : Monotone xs) {r : ℝ} (hr : 0 < r) (L : IntSimplex 0 l) :
    ∀ i : Fin 3, IntSimplex (partObjIndex i).len l := fun i =>
  match i with
  | 0 => (levelIntervals outerValues monotone_outerValues hr).spatial fun _ => 0
  | 1 => (levelIntervals xs hxs hr).spatial fun _ => 0
  | 2 => L

/-- The intervals of a part restricted along a map of vertices. -/
theorem spatial_partFamily {xs : Fin 2 → ℝ} (hxs : Monotone xs) {r : ℝ} (hr : 0 < r)
    (L : IntSimplex 0 l) (f : Fin (m + 1) → Fin (l + 1)) :
    (fun i => (partFamily xs hxs hr L i).spatial f) = partFamily xs hxs hr (L.spatial f) := by
  funext i
  fin_cases i <;> rfl

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {T : EuclideanSpace ℝ (Fin 3) → ℝ} {r : ℝ} {xs : Fin 2 → ℝ}

/-- Where a height has no critical point over a part, varies along the slices at its ends and
keeps off the intervals of the first direction, it meets every cut of the part's intervals
transversally. -/
theorem exists_partVector (hxs : Monotone xs) (hr : 0 < r) (hr1 : r ≤ 1) {B : Set ℝ}
    (hpoint : ∀ q : EuclideanSpace ℝ (Fin 3), xs 0 - r ≤ q 0 → q 0 ≤ xs 1 + r →
      T q ∈ B → fderiv ℝ T q ≠ 0 ∧ |q 1| < 2)
    (hends : ∀ (j : Fin 2) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - xs j| ≤ r → T q ∈ B →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (L : IntSimplex 0 l) (s : ExtSimplex l) (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hb : (![q 1, q 0, t], s) ∈ boxFamily (partFamily xs hxs hr L)) (hq : T q ∈ B) :
    (fderiv ℝ T q ≠ 0 ∧ -4 + r < q 1 ∧ q 1 < 4 - r) ∧
      ∀ i j, (partFamily xs hxs hr L i).a j s ≤ ![q 1, q 0, t] i →
      ![q 1, q 0, t] i ≤ (partFamily xs hxs hr L i).b j s →
      ∃ u : EuclideanSpace ℝ (Fin 3), fderiv ℝ T q u ≠ 0 ∧
        ∀ i', i ≤ i' → ![u 1, u 0, 0] i' = 0 := by
  have h := hb 1
  obtain ⟨hne, hy⟩ := hpoint q (show xs 0 - r ≤ q 0 from h.1.le)
    (show q 0 ≤ xs 1 + r from h.2.le) hq
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  refine ⟨⟨hne, by linarith, by linarith⟩, fun i j h1 h2 => ?_⟩
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · change Fin 2 at j
    fin_cases j
    · exact absurd (show q 1 ≤ -4 + r from h2) (by linarith)
    · exact absurd (show 4 - r ≤ q 1 from h1) (by linarith)
  · change Fin 2 at j
    refine exists_cutVector (hends j q ?_ hq) one_ne_zero
    exact abs_le.2 ⟨by linarith [show xs j - r ≤ q 0 from h1],
      by linarith [show q 0 ≤ xs j + r from h2]⟩
  · obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ T q u ≠ 0 := by
      by_contra! h
      exact hne (ContinuousLinearMap.ext h)
    exact ⟨u, hu, fun a' ha' => by
      obtain rfl : a' = 2 := by omega
      simp⟩

/-- A simplex over the intervals of a part whose points keep between those of the first direction
avoids them. -/
theorem avoidsIntervals_partFamily {hxs : Monotone xs} {hr : 0 < r} {L : IntSimplex 0 l}
    {τ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋l⦌}
    (hI : τ.1.1 = partFamily xs hxs hr L)
    (h : ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (τ.1.2 0),
      -4 + r ≤ y.2.1 0 ∧ y.2.1 0 ≤ 4 - r) :
    AvoidsIntervals (k := 1) (m := 2) τ := by
  intro y hy a ha j
  obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.1 ha)
  obtain ⟨h1, h2⟩ := h y hy
  rw [hI]
  change Fin 2 at j
  fin_cases j
  exacts [Or.inr h1, Or.inl h2]

/-- A face of a family of retimings over a part is the simplex with the restricted parameters. -/
theorem spatial_eq_of_retimed {hxs : Monotone xs} {hr : 0 < r} {L : IntSimplex 0 l}
    {L' : IntSimplex 0 m} {f₀ : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E}
    {τ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋l⦌} {a c : ExtSimplex l → ℝ}
    (hI : τ.1.1 = partFamily xs hxs hr L) (hG : τ.1.2 0 = retimedGraph T a c τ.1.1 f₀)
    (f : Fin (m + 1) → Fin (l + 1))
    {σ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋m⦌} {a' c' : ExtSimplex m → ℝ}
    (hL : L.spatial f = L') (hI' : σ.1.1 = partFamily xs hxs hr L')
    (hG' : σ.1.2 0 = retimedGraph T a' c' σ.1.1 f₀)
    (ha : ∀ s, a (ExtSimplex.map f s) = a' s)
    (hc : ∀ s, a (ExtSimplex.map f s) * c (ExtSimplex.map f s) = a' s * c' s) :
    StableStrTuple.spatial f τ = σ := by
  have hs : (fun i => (τ.1.1 i).spatial f) = σ.1.1 := by
    rw [hI, hI', ← hL]
    exact spatial_partFamily hxs hr L f
  refine Subtype.ext (Prod.ext hs (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine ((congrArg (GraphInf.map f ⁻¹' ·) hG).trans (preimage_retimedGraph _ _ _ _ _)).trans ?_
  rw [hs, hG']
  refine Set.ext fun z => exists_congr fun s => exists_congr fun q => exists_congr fun u =>
    exists_congr fun t => exists_congr fun d => ?_
  beta_reduce
  rw [hc, ha]

/-- **The square of retimings.** Along the first side of the square the height is retimed, from
the interval round `k` to that round the value, which moves from `p` to `p'` along the second. -/
theorem exists_retimeSquare (hT : ContDiff ℝ ∞ T) (hxs : Monotone xs) (hr : 0 < r) (hr1 : r ≤ 1)
    {lo hi k p p' : ℝ} (hK : IsCompact {q | T q ∈ Icc lo hi})
    (hk : k - r ∈ Icc lo hi ∧ k + r ∈ Icc lo hi) (hp : p - r ∈ Icc lo hi ∧ p + r ∈ Icc lo hi)
    (hp' : p' - r ∈ Icc lo hi ∧ p' + r ∈ Icc lo hi)
    (hpoint : ∀ q : EuclideanSpace ℝ (Fin 3), xs 0 - r ≤ q 0 → q 0 ≤ xs 1 + r →
      T q ∈ Icc lo hi → fderiv ℝ T q ≠ 0 ∧ |q 1| < 2)
    (hends : ∀ (j : Fin 2) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - xs j| ≤ r → T q ∈ Icc lo hi →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E)) :
    ∃ (τ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋3⦌) (L : IntSimplex 0 3),
      (∀ s, L.a 0 s = k + smoothWeight ![0, 1, 0, 1] s.1 *
          (p + smoothWeight ![0, 0, 1, 1] s.1 * (p' - p) - k) - r ∧
        L.b 0 s = k + smoothWeight ![0, 1, 0, 1] s.1 *
          (p + smoothWeight ![0, 0, 1, 1] s.1 * (p' - p) - k) + r) ∧
      τ.1.1 = partFamily xs hxs hr L ∧ AvoidsIntervals (k := 1) (m := 2) τ ∧
      τ.1.2 0 = retimedGraph T (fun s => smoothWeight ![0, 1, 0, 1] s.1)
        (fun s => p + smoothWeight ![0, 0, 1, 1] s.1 * (p' - p)) τ.1.1 f := by
  let a : (Fin 4 → ℝ) → ℝ := smoothWeight ![0, 1, 0, 1]
  let c : (Fin 4 → ℝ) → ℝ := fun x => p + smoothWeight ![0, 0, 1, 1] x * (p' - p)
  let e : (Fin 4 → ℝ) → ℝ := fun x => k + a x * (c x - k)
  have ha : ContDiff ℝ ∞ a := contDiff_smoothWeight _
  have hc : ContDiff ℝ ∞ c := contDiff_const.add ((contDiff_smoothWeight _).mul contDiff_const)
  have he : ContDiff ℝ ∞ e := contDiff_const.add (ha.mul (hc.sub contDiff_const))
  have hmix : ∀ {u v w : ℝ}, u ∈ Icc lo hi → v ∈ Icc lo hi → w ∈ Icc (0 : ℝ) 1 →
      u + w * (v - u) ∈ Icc lo hi := fun {u v w} hu hv hw => by
    have h := (convex_Icc lo hi) hu hv (sub_nonneg.2 hw.2) hw.1 (by ring : 1 - w + w = 1)
    simp only [smul_eq_mul] at h
    exact (show u + w * (v - u) = (1 - w) * u + w * v by ring) ▸ h
  have hc' : ∀ x, c x - r ∈ Icc lo hi ∧ c x + r ∈ Icc lo hi := fun x => by
    constructor
    · convert hmix hp.1 hp'.1 (smoothWeight_mem_Icc ![0, 0, 1, 1] x) using 1; ring
    · convert hmix hp.2 hp'.2 (smoothWeight_mem_Icc ![0, 0, 1, 1] x) using 1; ring
  have he' : ∀ x, e x - r ∈ Icc lo hi ∧ e x + r ∈ Icc lo hi := fun x => by
    constructor
    · convert hmix hk.1 (hc' x).1 (smoothWeight_mem_Icc ![0, 1, 0, 1] x) using 1; ring
    · convert hmix hk.2 (hc' x).2 (smoothWeight_mem_Icc ![0, 1, 0, 1] x) using 1; ring
  let L := movingInterval (fun x => e x - r) (fun x => e x + r) (he.sub contDiff_const)
    (he.add contDiff_const) fun s => by linarith
  obtain ⟨σ, hσI, hσG⟩ := exists_retimedFamily hT (partFamily xs hxs hr L) ha hc
    (fun s => smoothWeight_mem_Icc _ _) (fun s => ⟨(he' s.1).1.1, (he' s.1).2.2⟩)
    (fun s => ⟨by linarith [(hc' s.1).1.1], by linarith [(hc' s.1).2.2]⟩) hK
    (fun s q t hb hq => (exists_partVector hxs hr hr1 hpoint hends L s q t hb hq).1.1)
    (fun s q t hb hq => (exists_partVector hxs hr hr1 hpoint hends L s q t hb hq).2) f
  let τ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋3⦌ :=
    ⟨(partFamily xs hxs hr L, fun _ => σ.graphInf), ⟨1, fun _ => ⟨σ, hσI, rfl⟩⟩,
      fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩
  refine ⟨τ, L, fun s => ⟨rfl, rfl⟩, rfl, avoidsIntervals_partFamily rfl ?_, hσG⟩
  intro y hy
  change y ∈ GraphInf.support _ E σ.graphInf at hy
  rw [hσG] at hy
  obtain ⟨_, ⟨s, q, u, t, d, h₁, -, hb, rfl⟩, rfl⟩ := hy
  have h2 := hb 2
  have hq : T q ∈ Icc lo hi := by
    have ht : t ∈ Icc lo hi := ⟨(he' s.1).1.1.trans h2.1.le, h2.2.le.trans (he' s.1).2.2⟩
    have hcm : c s.1 ∈ Icc lo hi :=
      ⟨by linarith [(hc' s.1).1.1], by linarith [(hc' s.1).2.2]⟩
    rw [h₁]
    convert hmix ht hcm (smoothWeight_mem_Icc ![0, 1, 0, 1] s.1) using 1
    ring
  obtain ⟨⟨-, h3, h4⟩, -⟩ := exists_partVector hxs hr hr1 hpoint hends L s q t hb hq
  exact ⟨h3.le, h4.le⟩

section Frames

variable {X₂ Q Q' : Type} [TopologicalSpace X₂] {E₂ : X₂ → Type}
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)]
  {φ : Q → OrthonormalFrameB 2 E₂} {φ' : Q' → OrthonormalFrameB 3 E}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂ × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
  {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E} {h : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- **The square of products.** The products of the levels of `h` which move from `p` to `p'`
along the second side, along the first side turned back from the angle of the chain `i` with
their frames run and their intervals, round the value of the chain, moved to the unit one. -/
theorem NormalFrames.exists_liftSquare [MulAction (Matrix.rotationGroup 3) Q']
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] (N : NormalFrames φ φ' Φ f)
    (i : Fin 2) (hh : ContDiff ℝ ∞ h) (hxs : Monotone xs) (hr : 0 < r) (hr1 : r ≤ 1)
    {lo hi p p' : ℝ} (hK : IsCompact {q | h q ∈ Icc lo hi})
    (hp : p ∈ Icc lo hi) (hp' : p' ∈ Icc lo hi)
    (hpoint : ∀ q : EuclideanSpace ℝ (Fin 3), xs 0 - r ≤ q 0 → q 0 ≤ xs 1 + r →
      h q ∈ Icc lo hi → fderiv ℝ h q ≠ 0 ∧ |q 1| < 2)
    (hends : ∀ (j : Fin 2) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - xs j| ≤ r → h q ∈ Icc lo hi →
      fderiv ℝ h q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ h q (EuclideanSpace.single 2 1) ≠ 0) :
    ∃ (τ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋3⦌) (L : IntSimplex 0 3),
      (∀ s, L.a 0 s = (1 - smoothWeight ![0, 1, 0, 1] s.1) *
          (chainSign i * (p + smoothWeight ![0, 0, 1, 1] s.1 * (p' - p)) - r) ∧
        L.b 0 s = (1 - smoothWeight ![0, 1, 0, 1] s.1) *
          (chainSign i * (p + smoothWeight ![0, 0, 1, 1] s.1 * (p' - p)) + r) +
            smoothWeight ![0, 1, 0, 1] s.1) ∧
      τ.1.1 = partFamily xs hxs hr L ∧ AvoidsIntervals (k := 1) (m := 2) τ ∧
      τ.1.2 0 = N.liftGraph i (fun s q => h q - (p + smoothWeight ![0, 0, 1, 1] s.1 * (p' - p)))
        (fun s => chainAngle i * (1 - smoothWeight ![0, 1, 0, 1] s.1))
        (fun s => smoothWeight ![0, 1, 0, 1] s.1) τ.1.1 := by
  let w : (Fin 4 → ℝ) → ℝ := smoothWeight ![0, 1, 0, 1]
  let c : (Fin 4 → ℝ) → ℝ := fun x => p + smoothWeight ![0, 0, 1, 1] x * (p' - p)
  have hw : ContDiff ℝ ∞ w := contDiff_smoothWeight _
  have hc : ContDiff ℝ ∞ c := contDiff_const.add ((contDiff_smoothWeight _).mul contDiff_const)
  have hcm : ∀ x, c x ∈ Icc lo hi := fun x => by
    obtain ⟨h0, h1⟩ := smoothWeight_mem_Icc ![0, 0, 1, 1] x
    have h2 := (convex_Icc lo hi) hp hp' (sub_nonneg.2 h1) h0 (by ring)
    simp only [smul_eq_mul] at h2
    convert h2 using 1
    ring
  let L := movingInterval (fun x => (1 - w x) * (chainSign i * c x - r))
    (fun x => (1 - w x) * (chainSign i * c x + r) + w x)
    ((contDiff_const.sub hw).mul ((contDiff_const.mul hc).sub contDiff_const))
    (((contDiff_const.sub hw).mul ((contDiff_const.mul hc).add contDiff_const)).add hw) fun s => by
      obtain ⟨h0, h1⟩ := smoothWeight_mem_Icc ![0, 1, 0, 1] s.1
      rcases h0.eq_or_lt with h2 | h2
      · simp only [w, ← h2]
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 h1) hr.le]
  let G : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ := fun x q => h q - c x
  have hd : ∀ x q, fderiv ℝ (G x) q = fderiv ℝ h q := fun x q => fderiv_sub_const _
  have hband : ∀ (s : ExtSimplex 3) q, G s.1 q = 0 → h q ∈ Icc lo hi := fun s q hq => by
    rw [sub_eq_zero.1 hq]
    exact hcm _
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨σ, hσI, hσG⟩ := N.exists_liftSimplex i (G := G)
    ((hh.comp contDiff_snd).sub (hc.comp contDiff_fst))
    (contDiff_const.mul (contDiff_const.sub hw) : ContDiff ℝ ∞ fun x => chainAngle i * (1 - w x))
    hw.continuous (partFamily xs hxs hr L) (R := R)
    (fun s q t _ hq => (PiLp.norm_apply_le q 2).trans (hR q (hband s q hq)))
    (fun s q t hb hq => by
      rw [hd]
      exact (exists_partVector hxs hr hr1 hpoint hends L s q t hb (hband s q hq)).1.1)
    (fun s q t hb hq => by
      simp only [hd]
      exact (exists_partVector hxs hr hr1 hpoint hends L s q t hb (hband s q hq)).2)
  let τ : (((oriented E).obj (1 : ℕ)).obj (op partObjIndex)) _⦋3⦌ :=
    ⟨(partFamily xs hxs hr L, fun _ => σ.graphInf), ⟨2, fun _ => ⟨σ, hσI, rfl⟩⟩,
      fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩
  refine ⟨τ, L, fun s => ⟨rfl, rfl⟩, rfl, avoidsIntervals_partFamily rfl ?_, hσG⟩
  intro y hy
  change y ∈ GraphInf.support _ E σ.graphInf at hy
  rw [hσG] at hy
  obtain ⟨_, ⟨s, q, u, t, d, hw', hq, hb, -, rfl⟩, rfl⟩ := hy
  obtain ⟨⟨-, h3, h4⟩, -⟩ := exists_partVector hxs hr hr1 hpoint hends L s q t hb (hband s q hq)
  exact ⟨h3.le, h4.le⟩

end Frames

end FusionFieldTheory.Handles.Tower
