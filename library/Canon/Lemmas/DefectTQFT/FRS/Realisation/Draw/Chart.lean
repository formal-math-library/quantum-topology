/-
Parts of networks drawn in coordinates of the plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Charted
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Glue
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Parts drawn in coordinates

In a drawing map the coupons of a part are affine squares of the plane, of the orientation of the
map, and its ribbons are plane curves.  A part with one coupon has all its slots on one base, in
the order of their places there.

## Main definitions

* `DefectTQFT.FRS.affineSquare o u v`: the square with corner `o` and sides `u`, `v`.
* `DefectTQFT.FRS.PlanePart`, `DefectTQFT.FRS.PlanePart.toLocalPart`: parts of the plane.
* `DefectTQFT.FRS.PlanePart.single`: one coupon with all slots on one base.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-- Legs of one colour. -/
theorem map_ofFn_eq_replicate {α β : Type*} {m : ℕ} (f : Fin m → α) (g : α → β) {M : β}
    (h : ∀ i, g (f i) = M) : (List.ofFn f).map g = List.replicate m M := by
  rw [List.map_ofFn, show g ∘ f = fun _ => M from funext h, List.ofFn_const]

/-- The affine square with corner `o` and sides `u` and `v`. -/
def affineSquare (o u v : Plane) (q : ℝ × ℝ) : Plane :=
  o + q.1 • u + q.2 • v

theorem contDiff_affineSquare (o u v : Plane) : ContDiff ℝ ∞ (affineSquare o u v) := by
  unfold affineSquare
  fun_prop

theorem fderiv_affineSquare (o u v : Plane) (q w : ℝ × ℝ) :
    fderiv ℝ (affineSquare o u v) q w = w.1 • u + w.2 • v := by
  have h : HasFDerivAt (affineSquare o u v)
      ((0 + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) q :=
    ((hasFDerivAt_const o q).add
      ((hasFDerivAt_fst (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul_const u)).add
        ((hasFDerivAt_snd (p := q) (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul_const v)
  rw [h.fderiv]
  simp

/-- A square with sides of non-zero area has distinct points. -/
theorem affineSquare_injective {o u v : Plane} (h : area u v ≠ 0) :
    Function.Injective (affineSquare o u v) := by
  intro q q' e
  have e' : (q.1 - q'.1) • u + (q.2 - q'.2) • v = 0 := by
    simp only [affineSquare] at e
    rw [sub_smul, sub_smul]
    linear_combination (norm := module) e
  have e0 := congrArg (fun z : Plane => z 0) e'
  have e1 := congrArg (fun z : Plane => z 1) e'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
  have a1 : (q.1 - q'.1) * area u v = 0 := by
    simp only [area]
    linear_combination v 1 * e0 - v 0 * e1
  have a2 : (q.2 - q'.2) * area u v = 0 := by
    simp only [area]
    linear_combination u 0 * e1 - u 1 * e0
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 a1).resolve_right h))
    (sub_eq_zero.1 ((mul_eq_zero.1 a2).resolve_right h))

/-- The plane vector `w` leaves the side `top` of a square with sides `u`, `v`. -/
def LeavesSide (u v : Plane) (top : Bool) (w : Plane) : Prop :=
  ∃ a : ℝ, ∃ β > 0, w = a • u + (β * outward top) • v

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {Φ : Plane → X} {U : Set Plane}

theorem IsDrawingMap.squareDeriv_affineSquare (h : IsDrawingMap Φ U) {o u v : Plane}
    (hU : MapsTo (affineSquare o u v) unitSquare U) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (w : ℝ × ℝ) :
    squareDeriv (Φ ∘ affineSquare o u v) q w =
      drawDeriv Φ U (affineSquare o u v q) (w.1 • u + w.2 • v) := by
  rw [h.squareDeriv_eq (contDiff_affineSquare o u v) hU hq w, fderiv_affineSquare]

theorem IsDrawingMap.leavesAt (h : IsDrawingMap Φ U) {o u v : Plane}
    (hU : MapsTo (affineSquare o u v) unitSquare U) {top : Bool} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {w : Plane} (hw : LeavesSide u v top w) :
    LeavesAt (Φ ∘ affineSquare o u v) top x
      (drawDeriv Φ U (affineSquare o u v (x, level top)) w) := by
  obtain ⟨a, β, hβ, rfl⟩ := hw
  have hq : (x, level top) ∈ unitSquare := ⟨hx, by cases top <;> simp [level]⟩
  refine ⟨a, β, hβ, ?_⟩
  rw [h.squareDeriv_affineSquare hU hq, h.squareDeriv_affineSquare hU hq, map_add, map_smul,
    map_smul]
  simp

theorem IsDrawingMap.mfderivWithin_comp (h : IsDrawingMap Φ U) {γ : ℝ → Plane}
    (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1)) (hγU : MapsTo γ (Icc 0 1) U) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Φ ∘ γ) (Icc 0 1) s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      drawDeriv Φ U (γ s) (derivWithin γ (Icc 0 1) s) := by
  have hd := ((hγ.differentiableOn (by simp) s hs).hasFDerivWithinAt).hasMFDerivWithinAt
  rw [((h.hasMFDerivWithinAt (hγU hs)).comp s hd hγU).mfderivWithin
    ((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt]
  show drawDeriv Φ U (γ s) (fderivWithin ℝ γ (Icc 0 1) s 1) = _
  rw [fderivWithin_derivWithin]

end

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

variable (X) in
/-- A part in the plane: in the set `U`, for a map of the sign `σ`. -/
structure PlanePart (U : Set Plane) (σ : ℝ) (n : ℕ) (pt vec : Fin n → Plane) (out : Fin n → Bool)
    (col : Fin n → C) where
  /-- The coupons. -/
  Coupon : Type
  [fintypeCoupon : Fintype Coupon]
  /-- The inner ribbons. -/
  Inner : Type
  [fintypeInner : Fintype Inner]
  /-- Their colours. -/
  colour : Inner → C
  /-- The kinds of the coupons. -/
  kind : Coupon → CouponKind X
  /-- The corners of the squares. -/
  corner : Coupon → Plane
  /-- Their sides along the bases. -/
  base : Coupon → Plane
  /-- Their sides from bottom to top. -/
  height : Coupon → Plane
  /-- The curves of the inner ribbons. -/
  core : Inner → ℝ → Plane
  /-- The legs at the bases. -/
  legs : Coupon → Bool → List (Inner ⊕ Fin n)
  /-- The morphisms. -/
  morph : Coupon → Arrow C
  morph_left : ∀ c, (morph c).left = tensorList ((legs c false).map (Sum.elim colour col))
  morph_right : ∀ c, (morph c).right = tensorList ((legs c true).map (Sum.elim colour col))
  positive : ∀ c, 0 < σ * area (base c) (height c)
  square_mem : ∀ c, MapsTo (affineSquare (corner c) (base c) (height c)) unitSquare U
  square_disjoint : ∀ c c', c ≠ c' →
    Disjoint (affineSquare (corner c) (base c) (height c) '' unitSquare)
      (affineSquare (corner c') (base c') (height c') '' unitSquare)
  core_smooth : ∀ r, ContDiffOn ℝ ∞ (core r) (Icc 0 1)
  core_mem : ∀ r, MapsTo (core r) (Icc 0 1) U
  core_regular : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, derivWithin (core r) (Icc 0 1) s ≠ 0
  core_injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    core r s = core r' s' → r = r' ∧ s = s'
  core_square : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
    core r s = affineSquare (corner c) (base c) (height c) q →
      ∃ top, Sum.inl r ∈ legs c top ∧ s = level (!top) ∧ q.2 = level top
  pt_mem : ∀ j, pt j ∈ U
  core_pt : ∀ r j, ∀ s ∈ Icc (0 : ℝ) 1, core r s ≠ pt j
  legs_nodup : ∀ c top, (legs c top).Nodup
  legs_unique : ∀ c c' top x, x ∈ legs c top → x ∈ legs c' top → c = c'
  legs_out : ∀ c top j, Sum.inr j ∈ legs c top → top = out j
  slot_leg : ∀ j, ∃ c, Sum.inr j ∈ legs c (out j)
  legs_attached : ∀ c top, ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
    List.Forall₂ (fun l x => Sum.elim
      (fun r => core r (level (!top)) = affineSquare (corner c) (base c) (height c) (x, level top) ∧
        LeavesSide (base c) (height c) top
          (-outward (!top) • derivWithin (core r) (Icc 0 1) (level (!top))))
      (fun j => pt j = affineSquare (corner c) (base c) (height c) (x, level top) ∧
        LeavesSide (base c) (height c) top (vec j)) l)
      (legs c top) xs

instance PlanePart.instFintypeCoupon {U : Set Plane} {σ : ℝ} {n : ℕ} {pt vec : Fin n → Plane}
    {out : Fin n → Bool} {col : Fin n → C} (L : PlanePart X U σ n pt vec out col) :
    Fintype L.Coupon :=
  L.fintypeCoupon

instance PlanePart.instFintypeInner {U : Set Plane} {σ : ℝ} {n : ℕ} {pt vec : Fin n → Plane}
    {out : Fin n → Bool} {col : Fin n → C} (L : PlanePart X U σ n pt vec out col) :
    Fintype L.Inner :=
  L.fintypeInner

namespace PlanePart

variable {U : Set Plane} {σ : ℝ} {n : ℕ} {pt vec : Fin n → Plane} {out : Fin n → Bool}
  {col : Fin n → C} (L : PlanePart X U σ n pt vec out col)

/-- The square of a coupon. -/
def square (c : L.Coupon) : ℝ × ℝ → Plane :=
  affineSquare (L.corner c) (L.base c) (L.height c)

/-- The points of a part. -/
def image : Set Plane :=
  (⋃ c, L.square c '' unitSquare) ∪ ⋃ r, L.core r '' Icc 0 1

theorem image_subset : L.image ⊆ U :=
  union_subset (iUnion_subset fun c => (L.square_mem c).image_subset)
    (iUnion_subset fun r => (L.core_mem r).image_subset)

/-- A part of the plane drawn through a map. -/
def toLocalPart {Φ : Plane → X.carrier} (h : IsDrawingMap Φ U)
    (hσ : ∀ z ∈ U, ∀ a b : Plane, 0 < σ * area a b →
      IsPositivePair X.orientation (Φ z) (drawDeriv Φ U z a) (drawDeriv Φ U z b))
    (hint : ∀ c, ∀ q ∈ unitSquare, Φ (L.square c q) ∈ (𝓡∂ 2).interior X.carrier) :
    LocalPart X n (fun j => Φ (pt j)) (fun j => drawDeriv Φ U (pt j) (vec j)) out col where
  Coupon := L.Coupon
  Inner := L.Inner
  colour := L.colour
  kind := L.kind
  plaque c := Φ ∘ L.square c
  core r := Φ ∘ L.core r
  legs := L.legs
  morph := L.morph
  morph_left := L.morph_left
  morph_right := L.morph_right
  plaque_smooth c := h.smooth.comp (contDiff_affineSquare _ _ _).contMDiff.contMDiffOn
    (L.square_mem c)
  plaque_interior := hint
  plaque_positive c q hq := by
    have h1 := h.squareDeriv_affineSquare (L.square_mem c) hq
    show IsPositivePair X.orientation (Φ (affineSquare (L.corner c) (L.base c) (L.height c) q))
      (squareDeriv (Φ ∘ affineSquare (L.corner c) (L.base c) (L.height c)) q (1, 0))
      (squareDeriv (Φ ∘ affineSquare (L.corner c) (L.base c) (L.height c)) q (0, 1))
    rw [h1, h1]
    simpa using hσ _ (L.square_mem c hq) _ _ (L.positive c)
  plaque_injective c c' q hq q' hq' e := by
    have e' := h.injOn (L.square_mem c hq) (L.square_mem c' hq') e
    obtain rfl : c = c' := by
      by_contra hne
      exact (L.square_disjoint c c' hne).notMem_of_mem_left (mem_image_of_mem _ hq)
        (e' ▸ mem_image_of_mem _ hq')
    refine ⟨rfl, affineSquare_injective (fun h0 => ?_) e'⟩
    have := L.positive c
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  core_smooth r := h.smooth.comp (L.core_smooth r).contMDiffOn (L.core_mem r)
  core_regular r s hs e := L.core_regular r s hs (h.injective_drawDeriv (L.core_mem r hs) <| by
    rw [map_zero]
    exact (h.mfderivWithin_comp (L.core_smooth r) (L.core_mem r) hs).symm.trans e)
  core_injective r r' s hs s' hs' e :=
    L.core_injective r r' s hs s' hs' (h.injOn (L.core_mem r hs) (L.core_mem r' hs') e)
  core_plaque r c s hs q hq e :=
    L.core_square r c s hs q hq (h.injOn (L.core_mem r hs) (L.square_mem c hq) e)
  core_slot r j s hs e := L.core_pt r j s hs (h.injOn (L.core_mem r hs) (L.pt_mem j) e)
  legs_nodup := L.legs_nodup
  legs_unique := L.legs_unique
  legs_out := L.legs_out
  slot_leg := L.slot_leg
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := L.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_get] at h3 ⊢
    refine ⟨h3.1, fun m hm hm' => ?_⟩
    have hx := h2 _ (List.get_mem xs ⟨m, hm'⟩)
    have := h3.2 m hm hm'
    revert this
    rcases (L.legs c top).get ⟨m, hm⟩ with r | j
    · rintro ⟨hp, hw⟩
      have hs : level (!top) ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
      refine (h.leavesAt (L.square_mem c) (Ioo_subset_Icc_self hx) hw).isAttachedAt (c := 1)
        ((h.smooth.comp (L.core_smooth r).contMDiffOn (L.core_mem r) _ hs).mdifferentiableWithinAt
          (by simp)) (congrArg Φ hp) one_pos ?_
      refine (congrArg ((-outward (!top)) • ·)
        (h.mfderivWithin_comp (L.core_smooth r) (L.core_mem r) hs)).trans ?_
      rw [hp, one_smul]
      exact (map_smul _ _ _).symm
    · rintro ⟨hp, hw⟩
      refine ⟨congrArg Φ hp, ?_⟩
      simp only [hp]
      exact h.leavesAt (L.square_mem c) (Ioo_subset_Icc_self hx) hw

theorem image_toLocalPart {Φ : Plane → X.carrier} (h : IsDrawingMap Φ U)
    (hσ : ∀ z ∈ U, ∀ a b : Plane, 0 < σ * area a b →
      IsPositivePair X.orientation (Φ z) (drawDeriv Φ U z a) (drawDeriv Φ U z b))
    (hint : ∀ c, ∀ q ∈ unitSquare, Φ (L.square c q) ∈ (𝓡∂ 2).interior X.carrier) :
    (L.toLocalPart h hσ hint).image = Φ '' L.image := by
  simp only [LocalPart.image, image, toLocalPart, image_union, image_iUnion, image_image,
    image_comp]

/-- One coupon with all slots, of one colour, on its side `top`, in the order of their places. -/
def single (o u v : Plane) (hpos : 0 < σ * area u v)
    (hU : MapsTo (affineSquare o u v) unitSquare U) (top : Bool) (K : CouponKind X) (m : Arrow C)
    (M : C) (hcol : ∀ j, col j = M) (hout : ∀ j, out j = top) (x : Fin n → ℝ)
    (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective x)
    (hpt : ∀ j, pt j = affineSquare o u v (x j, level top))
    (hvec : ∀ j, LeavesSide u v top (vec j))
    (hleft : m.left = tensorList (if top then [] else List.replicate n M))
    (hright : m.right = tensorList (if top then List.replicate n M else [])) :
    PlanePart X U σ n pt vec out col where
  Coupon := Unit
  Inner := Empty
  colour := Empty.elim
  kind _ := K
  corner _ := o
  base _ := u
  height _ := v
  core := Empty.elim
  legs _ t := if t = top then List.ofFn fun i => Sum.inr (Tuple.sort x i) else []
  morph _ := m
  morph_left _ := by
    cases top
    · simp only [if_true, Bool.false_eq_true, if_false] at hleft ⊢
      rw [hleft, map_ofFn_eq_replicate (fun i => Sum.inr (Tuple.sort x i)) (Sum.elim Empty.elim col)
        fun i => hcol _]
    · simpa using hleft
  morph_right _ := by
    cases top
    · simpa using hright
    · simp only [if_true] at hright ⊢
      rw [hright, map_ofFn_eq_replicate (fun i => Sum.inr (Tuple.sort x i)) (Sum.elim Empty.elim col)
        fun i => hcol _]
  positive _ := hpos
  square_mem _ := hU
  square_disjoint c c' hne := absurd (Subsingleton.elim c c') hne
  core_smooth r := r.elim
  core_mem r := r.elim
  core_regular r := r.elim
  core_injective r := r.elim
  core_square r := r.elim
  pt_mem j := hpt j ▸ hU ⟨Ioo_subset_Icc_self (hx j), by cases top <;> simp [level]⟩
  core_pt r := r.elim
  legs_nodup _ t := by
    split_ifs
    · exact List.nodup_ofFn.2 (Sum.inr_injective.comp (Tuple.sort x).injective)
    · exact List.nodup_nil
  legs_unique c c' _ _ _ _ := Subsingleton.elim c c'
  legs_out _ t j hj := by
    split_ifs at hj with ht
    · exact ht.trans (hout j).symm
    · simp at hj
  slot_leg j := ⟨(), by
    rw [if_pos (hout j), List.mem_ofFn]
    exact ⟨(Tuple.sort x).symm j, by simp⟩⟩
  legs_attached _ t := by
    by_cases ht : t = top
    · subst ht
      refine ⟨List.ofFn fun i => x (Tuple.sort x i), ?_, ?_, ?_⟩
      · exact List.sortedLT_ofFn_iff.2
          ((Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective))
      · intro z hz
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
        exact hx _
      · rw [if_pos rfl, List.forall₂_iff_get]
        refine ⟨by simp, fun i hi hi' => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_ofFn, Sum.elim_inr]
        exact ⟨hpt _, hvec _⟩
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, by rw [if_neg ht]; exact List.Forall₂.nil⟩

end PlanePart

end DefectTQFT.FRS

end
