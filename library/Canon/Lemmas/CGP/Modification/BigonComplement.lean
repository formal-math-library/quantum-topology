/-
First cohomology classes of the complement of the graph of a local modification.
-/
import Canon.Lemmas.CGP.Modification.BigonPoints
import Canon.Lemmas.CGP.Modification.TubeClass
import Canon.Lemmas.SingularCohomology.VanishUnion
import Mathlib.Analysis.Convex.PathConnected

/-!
# Classes of the complement of the graph of a local modification

Let `β` embed a neighbourhood of the closed cube openly in a Hausdorff space `M` and let `S` be a
closed set which meets the image of the cube in the image of the graph `Γ` of a local
modification.  A class of `H¹(M ∖ S; A)` which vanishes away from the image of the cube and on a
small circle around the ribbon `y = 1 / 2 - w(t)` of `Γ` is zero.

The complement is covered by the complement of the rectangle of the bigon, which is pushed out
of the cube, and by two boxes around the two middle ribbons, each without its ribbon, which
retract on circles around them.  A large circle around the ribbon `y = 1 / 2 + w(t)` runs in
the first two of the three pieces.

## Main results

* `CGP.eq_zero_of_map_compl_cube_of_evalLoop_leftCircle`: the vanishing.
-/

universe v u

open CategoryTheory MonoidalCategory Set AlgebraicTopology RibbonGraphB Function

noncomputable section

namespace CGP

/-- The half width of the bigon at the middle height is `1 / 4`. -/
theorem bigonWidth_half : bigonWidth (1 / 2) = 1 / 4 := by
  rw [bigonWidth_of_le le_rfl,
    smoothStep_of_ge (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 6 * (1 / 2) - 2)]
  norm_num

/-- The curve of the ribbon `y = 1 / 2 - w(t)`. -/
def leftCurve (t : ℝ) : ℝ :=
  1 / 2 - bigonWidth t

/-- The curve of the ribbon `y = 1 / 2 + w(t)`. -/
def rightCurve (t : ℝ) : ℝ :=
  1 / 2 + bigonWidth t

/-- The curve of the ribbon `y = 1 / 2 - w(t)` is continuous. -/
theorem continuous_leftCurve : Continuous leftCurve :=
  continuous_iff_continuousAt.2 fun t =>
    continuousAt_const.sub (hasDerivAt_bigonWidth t).continuousAt

/-- The curve of the ribbon `y = 1 / 2 + w(t)` is continuous. -/
theorem continuous_rightCurve : Continuous rightCurve :=
  continuous_iff_continuousAt.2 fun t =>
    continuousAt_const.add (hasDerivAt_bigonWidth t).continuousAt

/-- The box around the ribbon `y = 1 / 2 - w(t)`, without it. -/
abbrev leftTube : Set (ℝ × ℝ × ℝ) :=
  curveTube leftCurve 0 (9 / 16) (1 / 3) (2 / 3)

/-- The box around the ribbon `y = 1 / 2 + w(t)`, without it. -/
abbrev rightTube : Set (ℝ × ℝ × ℝ) :=
  curveTube rightCurve (1 / 2) 1 (1 / 3) (2 / 3)

/-- A small circle fits around the ribbon `y = 1 / 2 - w(t)` at every height. -/
theorem leftCurve_fit : ∀ t ∈ Ioo (1 / 3 : ℝ) (2 / 3),
    0 + 1 / 16 < leftCurve t ∧ leftCurve t + 1 / 16 < 9 / 16 := fun t _ => by
  have h := bigonWidth_mem t
  unfold leftCurve
  constructor <;> linarith [h.1, h.2]

/-- A small circle fits around the ribbon `y = 1 / 2 + w(t)` at every height. -/
theorem rightCurve_fit : ∀ t ∈ Ioo (1 / 3 : ℝ) (2 / 3),
    1 / 2 + 1 / 16 < rightCurve t ∧ rightCurve t + 1 / 16 < 1 := fun t _ => by
  have h := bigonWidth_mem t
  unfold rightCurve
  constructor <;> linarith [h.1, h.2]

/-- The middle height lies between the two coupons. -/
theorem half_mem_heights : (1 / 2 : ℝ) ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
  norm_num

/-- The small circle around the ribbon `y = 1 / 2 - w(t)` at the middle height. -/
def leftCircle : C(Circle, ↥leftTube) :=
  tubeCircle (by norm_num) (by norm_num) half_mem_heights (leftCurve_fit _ half_mem_heights).1
    (leftCurve_fit _ half_mem_heights).2

/-- A box without a curve is open, when the curve is continuous. -/
theorem isOpen_curveTube {c : ℝ → ℝ} (hc : Continuous c) (lo hi a b : ℝ) :
    IsOpen (curveTube c lo hi a b) :=
  ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo) :
      IsOpen (Ioo (0 : ℝ) 1 ×ˢ (Ioo lo hi ×ˢ Ioo a b)))).inter
    (isOpen_ne_fun (continuous_tubeOffset hc) continuous_const)

/-- A box without a curve lies in the cube, when its sides do. -/
theorem curveTube_subset_Icc {c : ℝ → ℝ} {lo hi a b : ℝ} (hlo : 0 ≤ lo) (hhi : hi ≤ 1) (ha : 0 ≤ a)
    (hb : b ≤ 1) : curveTube c lo hi a b ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  rintro q ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩, -⟩
  simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
  exact ⟨⟨h1.le, by linarith, by linarith⟩, h2.le, by linarith, by linarith⟩

/-- The part of the left box outside the rectangle is path-connected. -/
theorem isPathConnected_leftTube_diff : IsPathConnected (leftTube \ bigonRectangle) := by
  let B₁ : Set (ℝ × ℝ × ℝ) :=
    Ioo (0 : ℝ) (1 / 2) ×ˢ (Ioo (0 : ℝ) (9 / 16) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3))
  let B₂ : Set (ℝ × ℝ × ℝ) :=
    Ioo (1 / 2 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) (9 / 16) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3))
  let B₃ : Set (ℝ × ℝ × ℝ) :=
    Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) (1 / 4) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3))
  have hbox : ∀ {a b c d : ℝ}, a < b → c < d →
      IsPathConnected (Ioo a b ×ˢ (Ioo c d ×ˢ Ioo (1 / 3 : ℝ) (2 / 3))) := fun hab hcd =>
    ((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))).isPathConnected
      ((nonempty_Ioo.2 hab).prod ((nonempty_Ioo.2 hcd).prod (nonempty_Ioo.2 (by norm_num))))
  have h : leftTube \ bigonRectangle = (B₁ ∪ B₃) ∪ B₂ := by
    ext q
    obtain ⟨x, y, t⟩ := q
    constructor
    · rintro ⟨⟨⟨hx, hy, ht⟩, -⟩, hR⟩
      rcases lt_trichotomy x (1 / 2) with h | h | h
      · exact Or.inl (Or.inl ⟨⟨hx.1, h⟩, hy, ht⟩)
      · refine Or.inl (Or.inr ⟨hx, ⟨hy.1, ?_⟩, ht⟩)
        by_contra h'
        obtain ⟨ht1, ht2⟩ := ht
        obtain ⟨hy1, hy2⟩ := hy
        dsimp only at ht1 ht2 hy1 hy2 h'
        exact hR ⟨h, ⟨not_lt.1 h', by dsimp only; linarith⟩, by dsimp only; linarith,
          by dsimp only; linarith⟩
      · exact Or.inr ⟨⟨h, hx.2⟩, hy, ht⟩
    · have key : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → q.2.1 ∈ Ioo (0 : ℝ) (9 / 16) →
          q.2.2 ∈ Ioo (1 / 3 : ℝ) (2 / 3) → (q.1 ≠ 1 / 2 ∨ q.2.1 < 1 / 4) →
            q ∈ leftTube \ bigonRectangle := fun q hx hy ht hne => by
        refine ⟨⟨⟨hx, hy, ht⟩, fun h0 => ?_⟩, fun hR => ?_⟩
        · have h1 := congrArg Complex.re h0
          have h2 := congrArg Complex.im h0
          rw [tubeOffset_re, Complex.zero_re] at h1
          rw [tubeOffset_im, Complex.zero_im, leftCurve] at h2
          rcases hne with hne | hne
          · exact hne (by linarith)
          · linarith [(bigonWidth_mem q.2.2).2]
        · rcases hne with hne | hne
          · exact hne hR.1
          · linarith [hR.2.1.1]
      rintro ((⟨hx, hy, ht⟩ | ⟨hx, hy, ht⟩) | ⟨hx, hy, ht⟩)
      · exact key _ ⟨hx.1, hx.2.trans (by norm_num)⟩ hy ht (Or.inl hx.2.ne)
      · exact key _ hx ⟨hy.1, hy.2.trans (by norm_num)⟩ ht (Or.inr hy.2)
      · exact key _ ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, hx.2⟩ hy ht (Or.inl hx.1.ne')
  rw [h]
  refine ((hbox (by norm_num) (by norm_num)).union (hbox (by norm_num) (by norm_num))
    ⟨(1 / 4, 1 / 8, 1 / 2), ?_, ?_⟩).union (hbox (by norm_num) (by norm_num))
    ⟨(3 / 4, 1 / 8, 1 / 2), Or.inr ?_, ?_⟩ <;>
  norm_num [B₁, B₂, B₃, mem_prod, mem_Ioo]

/-- The part of the right box outside the rectangle and the left box: off the strip `x = 1 / 2`,
`9 / 16 ≤ y ≤ 3 / 4`. -/
def rightPart : Set (ℝ × ℝ × ℝ) :=
  rightTube ∩ {q | q.1 ≠ 1 / 2 ∨ q.2.1 < 9 / 16 ∨ 3 / 4 < q.2.1}

/-- The part of the right box is path-connected. -/
theorem isPathConnected_rightPart : IsPathConnected rightPart := by
  let B₁ : Set (ℝ × ℝ × ℝ) :=
    Ioo (0 : ℝ) (1 / 2) ×ˢ (Ioo (1 / 2 : ℝ) 1 ×ˢ Ioo (1 / 3 : ℝ) (2 / 3))
  let B₂ : Set (ℝ × ℝ × ℝ) :=
    Ioo (1 / 2 : ℝ) 1 ×ˢ (Ioo (1 / 2 : ℝ) 1 ×ˢ Ioo (1 / 3 : ℝ) (2 / 3))
  let B₃ : Set (ℝ × ℝ × ℝ) :=
    Ioo (0 : ℝ) 1 ×ˢ (Ioo (1 / 2 : ℝ) (9 / 16) ×ˢ Ioo (1 / 3 : ℝ) (2 / 3))
  let B₄ : Set (ℝ × ℝ × ℝ) :=
    Ioo (0 : ℝ) 1 ×ˢ (Ioo (3 / 4 : ℝ) 1 ×ˢ Ioo (1 / 3 : ℝ) (2 / 3))
  have hbox : ∀ {a b c d : ℝ}, a < b → c < d →
      IsPathConnected (Ioo a b ×ˢ (Ioo c d ×ˢ Ioo (1 / 3 : ℝ) (2 / 3))) := fun hab hcd =>
    ((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _))).isPathConnected
      ((nonempty_Ioo.2 hab).prod ((nonempty_Ioo.2 hcd).prod (nonempty_Ioo.2 (by norm_num))))
  have h : rightPart = ((B₁ ∪ B₃) ∪ B₂) ∪ B₄ := by
    ext q
    obtain ⟨x, y, t⟩ := q
    constructor
    · rintro ⟨⟨⟨hx, hy, ht⟩, -⟩, hR⟩
      rcases lt_trichotomy x (1 / 2) with h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hx.1, h⟩, hy, ht⟩))
      · rcases hR.resolve_left (fun hne => hne h) with h' | h'
        · exact Or.inl (Or.inl (Or.inr ⟨hx, ⟨hy.1, h'⟩, ht⟩))
        · exact Or.inr ⟨hx, ⟨h', hy.2⟩, ht⟩
      · exact Or.inl (Or.inr ⟨⟨h, hx.2⟩, hy, ht⟩)
    · have key : ∀ q : ℝ × ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → q.2.1 ∈ Ioo (1 / 2 : ℝ) 1 →
          q.2.2 ∈ Ioo (1 / 3 : ℝ) (2 / 3) →
            (q.1 ≠ 1 / 2 ∨ q.2.1 < 9 / 16 ∨ 3 / 4 < q.2.1) → q ∈ rightPart :=
        fun q hx hy ht hne => by
        refine ⟨⟨⟨hx, hy, ht⟩, fun h0 => ?_⟩, hne⟩
        have h1 := congrArg Complex.re h0
        have h2 := congrArg Complex.im h0
        rw [tubeOffset_re, Complex.zero_re] at h1
        rw [tubeOffset_im, Complex.zero_im, rightCurve] at h2
        have hw := bigonWidth_mem q.2.2
        rcases hne with hne | hne | hne
        · exact hne (by linarith)
        · linarith [hw.1]
        · linarith [hw.2]
      rintro (((⟨hx, hy, ht⟩ | ⟨hx, hy, ht⟩) | ⟨hx, hy, ht⟩) | ⟨hx, hy, ht⟩)
      · exact key _ ⟨hx.1, hx.2.trans (by norm_num)⟩ hy ht (Or.inl hx.2.ne)
      · exact key _ hx ⟨hy.1, hy.2.trans (by norm_num)⟩ ht (Or.inr (Or.inl hy.2))
      · exact key _ ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, hx.2⟩ hy ht (Or.inl hx.1.ne')
      · exact key _ hx ⟨(by norm_num : (1 / 2 : ℝ) < 3 / 4).trans hy.1, hy.2⟩ ht
          (Or.inr (Or.inr hy.1))
  rw [h]
  refine (((hbox (by norm_num) (by norm_num)).union (hbox (by norm_num) (by norm_num))
    ⟨(1 / 4, 17 / 32, 1 / 2), ?_, ?_⟩).union (hbox (by norm_num) (by norm_num))
    ⟨(3 / 4, 17 / 32, 1 / 2), Or.inr ?_, ?_⟩).union (hbox (by norm_num) (by norm_num))
    ⟨(1 / 4, 7 / 8, 1 / 2), Or.inl (Or.inl ?_), ?_⟩ <;>
  norm_num [B₁, B₂, B₃, B₄, mem_prod, mem_Ioo]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {P V W : C} (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)

/-- The left box meets no point of `Γ`. -/
theorem notMem_bigonPoints_of_mem_leftTube {q : ℝ × ℝ × ℝ} (hq : q ∈ leftTube) :
    q ∉ bigonSupport f g := by
  obtain ⟨⟨-, ⟨-, hy⟩, ht1, ht2⟩, hoff⟩ := hq
  intro h
  obtain ⟨hx, h2⟩ := mem_bigonPoints_cases f g h
  rcases h2 with ⟨-, h | h⟩ | ⟨-, h | h⟩ | ⟨-, h | h⟩
  · linarith
  · linarith
  · linarith [h.2]
  · linarith [h.1]
  · exact hoff (Complex.ext (by rw [tubeOffset_re, hx]; simp)
      (by rw [tubeOffset_im, leftCurve, h]; simp))
  · linarith [(bigonWidth_mem q.2.2).1]

/-- The right box meets no point of `Γ`. -/
theorem notMem_bigonPoints_of_mem_rightTube {q : ℝ × ℝ × ℝ} (hq : q ∈ rightTube) :
    q ∉ bigonSupport f g := by
  obtain ⟨⟨-, ⟨hy, -⟩, ht1, ht2⟩, hoff⟩ := hq
  intro h
  obtain ⟨hx, h2⟩ := mem_bigonPoints_cases f g h
  rcases h2 with ⟨-, h | h⟩ | ⟨-, h | h⟩ | ⟨-, h | h⟩
  · linarith
  · linarith
  · linarith [h.2]
  · linarith [h.1]
  · linarith [(bigonWidth_mem q.2.2).1]
  · exact hoff (Complex.ext (by rw [tubeOffset_re, hx]; simp)
      (by rw [tubeOffset_im, rightCurve, h]; simp))

variable {M : Type} [TopologicalSpace M] {A : Type*} [AddCommGroup A]
  {N : Set (ℝ × ℝ × ℝ)} {β : ℝ × ℝ × ℝ → M}

/-- A class of a space which vanishes on the circle around the curve of a box without the curve,
mapped openly into the space, vanishes on the loops in the image of the box. -/
theorem evalLoop_eq_zero_of_mem_image_tube {Y : Type} [TopologicalSpace Y] {c : ℝ → ℝ}
    {lo hi a b ρ t₀ : ℝ} (hc : Continuous c) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) (ht : t₀ ∈ Ioo a b)
    (hfit : ∀ t ∈ Ioo a b, lo + ρ < c t ∧ c t + ρ < hi) (e : C(↥(curveTube c lo hi a b), Y))
    (he : Topology.IsEmbedding e) (w : singularCohomologyB ℤ Y A 1)
    (hw : singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop
      (e.comp (tubeCircle hρ hρ' ht (hfit t₀ ht).1 (hfit t₀ ht).2))) w = 0)
    {y : Y} (γ : Path y y) (hγ : ∀ s, γ s ∈ range e) :
    singularCohomologyB.evalLoop ℤ A γ w = 0 := by
  have h0 : singularCohomologyB.map ℤ A 1 e w = 0 := by
    refine eq_zero_of_evalLoop_tubeCircle hc hρ hρ' ht hfit _ ?_
    rw [singularCohomologyB.evalLoop_map]
    exact hw
  let k : C(↥(range e), ↥(curveTube c lo hi a b)) :=
    ⟨he.toHomeomorph.symm, he.toHomeomorph.symm.continuous⟩
  refine singularCohomologyB.evalLoop_eq_zero_of_map_eq_zero (e.comp k)
    (fun z => congrArg Subtype.val (he.toHomeomorph.apply_symm_apply z)) ?_ γ hγ
  rw [singularCohomologyB.map_comp, LinearMap.comp_apply, h0, map_zero]

variable [T2Space M] {S : Set M}

/-- **The vanishing.**  A class of the complement of `S` which vanishes away from the image of
the cube and on the small circle around the ribbon `y = 1 / 2 - w(t)` is zero. -/
theorem eq_zero_of_map_compl_cube_of_evalLoop_leftCircle (hN : IsOpen N)
    (hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ N) (hβ : ContinuousOn β N) (hinj : InjOn β N)
    (hopen : ∀ U ⊆ N, IsOpen U → IsOpen (β '' U)) (hS : IsClosed S)
    (hSΓ : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β q ∈ S ↔ q ∈ bigonSupport f g)
    (w : singularCohomologyB ℤ ↥Sᶜ A 1)
    (i : C(↥(S ∪ β '' Icc 0 1)ᶜ, ↥Sᶜ)) (hi : ∀ y, (i y : M) = y)
    (hout : singularCohomologyB.map ℤ A 1 i w = 0)
    (e : C(↥leftTube, ↥Sᶜ)) (he : ∀ q, (e q : M) = β q)
    (hcirc : singularCohomologyB.evalLoop ℤ A
      (FundamentalGroup.circleLoop (e.comp leftCircle)) w = 0) : w = 0 := by
  have hLN : leftTube ⊆ N :=
    (curveTube_subset_Icc le_rfl (by norm_num) (by norm_num) (by norm_num)).trans hcube
  have hRI : rightTube ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    curveTube_subset_Icc (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hRN : rightTube ⊆ N := hRI.trans hcube
  let e' : C(↥rightTube, ↥Sᶜ) :=
    ⟨fun q => ⟨β q, fun h => notMem_bigonPoints_of_mem_rightTube f g q.2
      ((hSΓ q (hRI q.2)).1 h)⟩,
      (hβ.comp_continuous continuous_subtype_val fun q => hRN q.2).subtype_mk _⟩
  have hemb : ∀ {B : Set (ℝ × ℝ × ℝ)} (ε : C(↥B, ↥Sᶜ)), IsOpen B → B ⊆ N →
      (∀ q, (ε q : M) = β q) → Topology.IsOpenEmbedding ε := by
    intro B ε hB hBN hε
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ε.continuous
      (fun p q h => Subtype.ext (hinj (hBN p.2) (hBN q.2)
        (by rw [← hε, ← hε, h]))) fun U hU => ?_
    have h : ε '' U = Subtype.val ⁻¹' (β '' (Subtype.val '' U)) := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, ⟨q, hq, rfl⟩, (hε q).symm⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, hy⟩
        exact ⟨q, hq, Subtype.ext ((hε q).trans hy)⟩
    rw [h]
    exact (hopen _ ((Subtype.coe_image_subset _ _).trans hBN)
      (hB.isOpenMap_subtype_val U hU)).preimage continuous_subtype_val
  have he1 := hemb e (isOpen_curveTube continuous_leftCurve _ _ _ _) hLN he
  have he2 := hemb e' (isOpen_curveTube continuous_rightCurve _ _ _ _) hRN fun _ => rfl
  -- the complement of the rectangle
  let A₀ : Set ↥Sᶜ := {y | (y : M) ∉ β '' bigonRectangle}
  have hA₀o : IsOpen A₀ :=
    (isCompact_bigonRectangle.image_of_continuousOn
      (hβ.mono (bigonRectangle_subset_Icc.trans hcube))).isClosed.isOpen_compl.preimage
        continuous_subtype_val
  have hA₀ : ∀ {y : ↥Sᶜ} (γ : Path y y), (∀ s, γ s ∈ A₀) →
      singularCohomologyB.evalLoop ℤ A γ w = 0 := by
    let j : C(↥(S ∪ β '' bigonRectangle)ᶜ, ↥Sᶜ) :=
      ⟨fun y => ⟨y, fun h => y.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
    obtain ⟨ρ, hρ⟩ := exists_outside_push hN hcube hβ hinj hopen hS
      (show pushCentre ∈ bigonRectangle from
        ⟨rfl, ⟨by norm_num [pushCentre], by norm_num [pushCentre]⟩, by norm_num [pushCentre],
          by norm_num [pushCentre]⟩)
      (fun q hq hqR hqS s hs hmem h => notMem_bigonPoints_of_ray f g hq hqR
        (fun h' => hqS ((hSΓ q hq).2 h')) hs hmem ((hSΓ _ hmem).1 h)) j (fun _ => rfl) i hi
    intro y γ hγ
    let k : C(↥A₀, ↥(S ∪ β '' bigonRectangle)ᶜ) :=
      ⟨fun z => ⟨z.1.1, fun h => h.elim z.1.2 z.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    refine singularCohomologyB.evalLoop_eq_zero_of_map_eq_zero (j.comp k) (fun _ => rfl) ?_ γ hγ
    rw [singularCohomologyB.map_comp, LinearMap.comp_apply,
      singularCohomologyB.map_eq_of_homotopic ℤ A 1 hρ, singularCohomologyB.map_comp,
      LinearMap.comp_apply, hout, map_zero, map_zero]
  -- the rectangle is added on the side of the left box
  let U₁ : Set ↥Sᶜ := A₀ ∪ range e
  have hU₁o : IsOpen U₁ := hA₀o.union he1.isOpen_range
  let ι₁ : C(↥U₁, ↥Sᶜ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hW₁ : singularCohomologyB.map ℤ A 1 ι₁ w = 0 := by
    refine singularCohomologyB.eq_zero_of_isOpen_union (U := Subtype.val ⁻¹' A₀)
      (V := Subtype.val ⁻¹' range e) (hA₀o.preimage continuous_subtype_val)
      (he1.isOpen_range.preimage continuous_subtype_val)
      (eq_univ_of_forall fun z => z.2) ?_ _ (fun z γ hγ => ?_) fun z γ hγ => ?_
    · rw [← preimage_inter]
      refine IsPathConnected.preimage_coe ?_ (inter_subset_left.trans subset_union_left)
      have himg : A₀ ∩ range e = e '' (Subtype.val ⁻¹' (leftTube \ bigonRectangle)) := by
        ext y
        constructor
        · rintro ⟨hy, q, rfl⟩
          exact ⟨q, ⟨q.2, fun hq => hy ⟨q, hq, (he q).symm⟩⟩, rfl⟩
        · rintro ⟨q, ⟨-, hq⟩, rfl⟩
          refine ⟨?_, q, rfl⟩
          rintro ⟨p, hp, hpe⟩
          rw [he] at hpe
          exact hq (hinj (hcube (bigonRectangle_subset_Icc hp)) (hLN q.2) hpe ▸ hp)
      rw [himg]
      exact (isPathConnected_leftTube_diff.preimage_coe sdiff_subset).image e.continuous
    · rw [singularCohomologyB.evalLoop_map]
      exact hA₀ _ hγ
    · rw [singularCohomologyB.evalLoop_map]
      exact evalLoop_eq_zero_of_mem_image_tube continuous_leftCurve (by norm_num) (by norm_num)
        half_mem_heights leftCurve_fit e he1.isEmbedding w hcirc _ hγ
  -- the small circle around the right ribbon
  have hρ : 1 / 2 + 7 / 32 < rightCurve (1 / 2) ∧ rightCurve (1 / 2) + 7 / 32 < 1 := by
    rw [rightCurve, bigonWidth_half]
    norm_num
  let big : C(Circle, ↥rightTube) :=
    tubeCircle (by norm_num) (by norm_num) half_mem_heights hρ.1 hρ.2
  have hcirc' : singularCohomologyB.evalLoop ℤ A (FundamentalGroup.circleLoop (e'.comp
      (tubeCircle (by norm_num) (by norm_num) half_mem_heights
        (rightCurve_fit _ half_mem_heights).1 (rightCurve_fit _ half_mem_heights).2))) w = 0 := by
    have hbig : ∀ z, e' (big z) ∈ U₁ := by
      intro z
      by_cases hz : (big z : ℝ × ℝ × ℝ) ∈ bigonRectangle
      · obtain ⟨hx, ⟨hy1, hy2⟩, -⟩ := hz
        change 1 / 2 + 7 / 32 * (z : ℂ).re = 1 / 2 at hx
        change rightCurve (1 / 2) + 7 / 32 * (z : ℂ).im ≤ 3 / 4 at hy2
        rw [rightCurve, bigonWidth_half] at hy2
        have hre : (z : ℂ).re = 0 := by linarith
        have him : (z : ℂ).im = -1 := by
          have h := Circle.normSq_coe z
          rw [Complex.normSq_apply, hre] at h
          rcases mul_self_eq_one_iff.1 (by linarith : (z : ℂ).im * (z : ℂ).im = 1) with h' | h'
          · linarith
          · exact h'
        refine Or.inr ⟨⟨(1 / 2, 17 / 32, 1 / 2), ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, Subtype.ext ?_⟩
        · norm_num
        · constructor <;> norm_num
        · exact half_mem_heights
        · intro h0
          have h2 := congrArg Complex.im h0
          rw [tubeOffset_im, Complex.zero_im, leftCurve, bigonWidth_half] at h2
          norm_num at h2
        · rw [he]
          refine congrArg β (Prod.ext ?_ (Prod.ext ?_ rfl))
          · show (1 / 2 : ℝ) = 1 / 2 + 7 / 32 * (z : ℂ).re
            rw [hre, mul_zero, add_zero]
          · show (17 / 32 : ℝ) = rightCurve (1 / 2) + 7 / 32 * (z : ℂ).im
            rw [rightCurve, bigonWidth_half, him]
            norm_num
      · refine Or.inl ?_
        rintro ⟨p, hp, hpe⟩
        exact hz (hinj (hcube (bigonRectangle_subset_Icc hp)) (hRN (big z).2) hpe ▸ hp)
    let m : C(Circle, ↥U₁) := ⟨fun z => ⟨e' (big z), hbig z⟩,
      (e'.continuous.comp big.continuous).subtype_mk _⟩
    have h1 : singularCohomologyB.evalLoop ℤ A
        ((FundamentalGroup.circleLoop (ContinuousMap.id Circle)).map m.continuous)
        (singularCohomologyB.map ℤ A 1 ι₁ w) = 0 := by rw [hW₁, map_zero]
    rw [← singularCohomologyB.evalLoop_map m, ← LinearMap.comp_apply
      (singularCohomologyB.map ℤ A 1 m) (singularCohomologyB.map ℤ A 1 ι₁),
      ← singularCohomologyB.map_comp, show ι₁.comp m = e'.comp big from rfl,
      singularCohomologyB.map_eq_of_homotopic ℤ A 1 ((ContinuousMap.Homotopic.refl e').comp
        (tubeCircle_homotopic (t₀ := (1 / 2 : ℝ)) (ρ := 7 / 32) (ρ' := 1 / 16) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) half_mem_heights hρ.1 hρ.2
          (rightCurve_fit _ half_mem_heights).1 (rightCurve_fit _ half_mem_heights).2)),
      singularCohomologyB.evalLoop_map] at h1
    exact h1
  -- the whole complement
  refine singularCohomologyB.eq_zero_of_isOpen_union (U := U₁) (V := range e') hU₁o
    he2.isOpen_range ?_ ?_ w
    (fun y γ hγ => singularCohomologyB.evalLoop_eq_zero_of_map_eq_zero ι₁ (fun _ => rfl) hW₁ γ hγ)
    fun y γ hγ => evalLoop_eq_zero_of_mem_image_tube continuous_rightCurve (by norm_num)
      (by norm_num) half_mem_heights rightCurve_fit e' he2.isEmbedding w hcirc' γ hγ
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : (y : M) ∈ β '' bigonRectangle
    swap
    · exact Or.inl (Or.inl hy)
    obtain ⟨⟨x, yy, t⟩, hqR, hqy⟩ := hy
    have hqI := bigonRectangle_subset_Icc hqR
    obtain ⟨ht, hl, hr⟩ := mem_bigonRectangle_cases f g hqR fun h =>
      y.2 (hqy ▸ (hSΓ _ hqI).2 h)
    obtain ⟨hx, ⟨hy1, hy2⟩, -⟩ := hqR
    dsimp only at hx hy1 hy2 hl hr ht
    rcases lt_or_ge yy (9 / 16) with h | h
    · refine Or.inl (Or.inr ⟨⟨(x, yy, t), ⟨⟨?_, ⟨?_, h⟩, ht⟩, fun h0 => hl ?_⟩⟩, Subtype.ext
        ((he _).trans hqy)⟩)
      · rw [hx]; norm_num
      · show 0 < yy
        linarith
      · have h2 := congrArg Complex.im h0
        rw [tubeOffset_im, Complex.zero_im, leftCurve] at h2
        dsimp only at h2
        linarith
    · refine Or.inr ⟨⟨(x, yy, t), ⟨⟨?_, ⟨?_, ?_⟩, ht⟩, fun h0 => hr ?_⟩⟩, Subtype.ext hqy⟩
      · rw [hx]; norm_num
      · show 1 / 2 < yy
        linarith
      · show yy < 1
        linarith
      · have h2 := congrArg Complex.im h0
        rw [tubeOffset_im, Complex.zero_im, rightCurve] at h2
        dsimp only at h2
        linarith
  · have himg : U₁ ∩ range e' = e' '' (Subtype.val ⁻¹' rightPart) := by
      ext y
      constructor
      · rintro ⟨hy, q, rfl⟩
        refine ⟨q, ⟨q.2, ?_⟩, rfl⟩
        by_contra hne
        simp only [mem_ofPred_eq, not_or, not_not, not_lt] at hne
        rcases hy with hy | ⟨p, hp⟩
        · refine hy ⟨q, ⟨hne.1, ⟨by linarith [hne.2.1], hne.2.2⟩, ?_, ?_⟩, rfl⟩
          · linarith [q.2.1.2.2.1]
          · linarith [q.2.1.2.2.2]
        · have hpq : β p = β q := by rw [← he, hp]; rfl
          have := hinj (hLN p.2) (hRN q.2) hpq
          exact (this ▸ p.2.1.2.1.2).not_ge hne.2.1
      · rintro ⟨q, ⟨-, hq⟩, rfl⟩
        refine ⟨?_, q, rfl⟩
        by_cases hqR : (q : ℝ × ℝ × ℝ) ∈ bigonRectangle
        · obtain ⟨hx, ⟨-, hy2⟩, -⟩ := hqR
          have hlt : (q : ℝ × ℝ × ℝ).2.1 < 9 / 16 := by
            rcases hq with hq | hq | hq
            · exact absurd hx hq
            · exact hq
            · linarith
          have hmem : (q : ℝ × ℝ × ℝ) ∈ leftTube := by
            refine ⟨⟨q.2.1.1, ⟨?_, hlt⟩, q.2.1.2.2⟩, fun h0 => ?_⟩
            · linarith [q.2.1.2.1.1]
            · have h2 := congrArg Complex.im h0
              rw [tubeOffset_im, Complex.zero_im, leftCurve] at h2
              linarith [q.2.1.2.1.1, (bigonWidth_mem (q : ℝ × ℝ × ℝ).2.2).1]
          exact Or.inr ⟨⟨q, hmem⟩, Subtype.ext (he _)⟩
        · refine Or.inl ?_
          rintro ⟨p, hp, hpe⟩
          exact hqR (hinj (hcube (bigonRectangle_subset_Icc hp)) (hRN q.2) hpe ▸ hp)
    rw [himg]
    exact (isPathConnected_rightPart.preimage_coe inter_subset_left).image e'.continuous

end CGP
