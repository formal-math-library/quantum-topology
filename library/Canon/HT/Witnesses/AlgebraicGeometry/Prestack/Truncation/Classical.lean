import Canon.AlgebraicGeometry.Prestack.Truncation.Classical
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.Lattice

universe w u v

open CategoryTheory Opposite Topology unitInterval

namespace HT.Witnesses.AlgebraicGeometry.Prestack.Truncation.Classical

section Cone

variable (X : Type w) [TopologicalSpace X]

/-- The underlying set `X × [0,1) ⊔ π₀(X)` of the `0`-th Postnikov section of `X`. -/
inductive ConeZero : Type w
  /-- The point `(x, t)` of height `t < 1` over `x`. -/
  | base : X × Set.Ico (0 : ℝ) 1 → ConeZero
  /-- The cone point over a path component. -/
  | apex : ZerothHomotopy X → ConeZero

variable {X}

namespace ConeZero

/-- The path component of a point of the cone. -/
def cls : ConeZero X → ZerothHomotopy X
  | .base p => Quotient.mk'' p.1
  | .apex c => c

/-- The height of a point of the cone (`1` at the cone points). -/
def ht : ConeZero X → ℝ
  | .base p => p.2
  | .apex _ => 1

/-- The generating open sets: open subsets of `X × [0,1)`, and the upper parts of the cone over a
single path component. -/
def gens : Set (Set (ConeZero X)) :=
  {U | ∃ W : Set (X × Set.Ico (0 : ℝ) 1), IsOpen W ∧ U = ConeZero.base '' W} ∪
    {U | ∃ (c : ZerothHomotopy X) (a : ℝ), 0 ≤ a ∧ U = {z | cls z = c ∧ a < ht z}}

instance : TopologicalSpace (ConeZero X) := .generateFrom gens

theorem isOpen_inl_image {W : Set (X × Set.Ico (0 : ℝ) 1)} (hW : IsOpen W) :
    IsOpen (ConeZero.base '' W : Set (ConeZero X)) :=
  .basic _ (Or.inl ⟨W, hW, rfl⟩)

theorem isOpen_top (c : ZerothHomotopy X) {a : ℝ} (ha : 0 ≤ a) :
    IsOpen {z : ConeZero X | cls z = c ∧ a < ht z} :=
  .basic _ (Or.inr ⟨c, a, ha, rfl⟩)

theorem isOpen_range_inl : IsOpen (Set.range ConeZero.base : Set (ConeZero X)) := by
  rw [← Set.image_univ]; exact isOpen_inl_image isOpen_univ

theorem ht_nonneg (z : ConeZero X) : 0 ≤ ht z := by
  cases z with
  | base p => exact p.2.2.1
  | apex _ => exact zero_le_one

theorem continuous_ht : Continuous (ht : ConeZero X → ℝ) := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with h | h
    · exact Filter.Eventually.of_forall fun w => h.trans_le (ht_nonneg w)
    · exact Filter.mem_of_superset ((isOpen_top (cls z) h).mem_nhds ⟨rfl, ha⟩)
        fun w hw => hw.2
  · rcases lt_or_ge 1 b with h | h
    · refine Filter.Eventually.of_forall fun w => lt_of_le_of_lt ?_ h
      cases w with
      | base p => exact p.2.2.2.le
      | apex _ => exact le_rfl
    · cases z with
      | apex _ => exact absurd hb (not_lt.2 h)
      | base p =>
        refine Filter.mem_of_superset ((isOpen_inl_image
          ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const :
            IsOpen {q : X × Set.Ico (0 : ℝ) 1 | (q.2 : ℝ) < b}))).mem_nhds ⟨p, hb, rfl⟩) ?_
        rintro _ ⟨q, hq, rfl⟩
        exact hq

/-- The coordinates of a point of `X × [0,1)`, extended arbitrarily to the cone points. -/
noncomputable def proj : ConeZero X → X × Set.Ico (0 : ℝ) 1
  | .base p => p
  | .apex c => (c.out, ⟨0, le_rfl, zero_lt_one⟩)

theorem continuousOn_proj : ContinuousOn (proj : ConeZero X → _) (Set.range ConeZero.base) := by
  refine (continuousOn_open_iff isOpen_range_inl).2 fun t ht => ?_
  convert isOpen_inl_image ht using 1
  ext z
  cases z with
  | base p => simp [proj]
  | apex c => simp

theorem cls_eq_of_mem {z : ConeZero X} (hz : z ∈ Set.range ConeZero.base) :
    cls z = Quotient.mk'' (proj z).1 := by
  obtain ⟨p, rfl⟩ := hz; rfl

/-- The straight segment between two points of `I`. -/
def seg (a b : I) : Path a b where
  toFun τ := ⟨a + τ * (b - a), by
    constructor <;> nlinarith [a.2.1, a.2.2, b.2.1, b.2.2, τ.2.1, τ.2.2]⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

theorem dist_seg_le (a b : I) (τ : I) : dist (seg a b τ) a ≤ dist b a := by
  simp only [Subtype.dist_eq, seg, Path.coe_mk_mk, Real.dist_eq, add_sub_cancel_left, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [τ.2.1], τ.2.2⟩)

/-- The path component `cls` is constant along paths of the cone. -/
theorem cls_eq_of_path (γ : C(I, ConeZero X)) (s : I) : cls (γ s) = cls (γ 0) := by
  have hloc : IsLocallyConstant (cls ∘ γ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    rcases h : γ s₀ with p | c
    · have hO : IsOpen (γ ⁻¹' Set.range ConeZero.base) := isOpen_range_inl.preimage γ.continuous
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO s₀ ⟨p, h.symm⟩
      filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
      have hmem : ∀ τ, γ (seg s₀ s τ) ∈ Set.range ConeZero.base := fun τ =>
        hball (lt_of_le_of_lt (dist_seg_le s₀ s τ) hs)
      have hcont : Continuous fun τ => (proj (γ (seg s₀ s τ))).1 :=
        continuous_fst.comp (continuousOn_proj.comp_continuous
          (γ.continuous.comp (seg s₀ s).continuous) hmem)
      have hj : Joined (proj (γ s₀)).1 (proj (γ s)).1 :=
        ⟨{ toFun := fun τ => (proj (γ (seg s₀ s τ))).1
           continuous_toFun := hcont
           source' := by simp
           target' := by simp }⟩
      have hs1 : γ s ∈ Set.range ConeZero.base := by simpa using hmem 1
      have hs0 : γ s₀ ∈ Set.range ConeZero.base := ⟨p, h.symm⟩
      change cls (γ s) = cls (γ s₀)
      rw [cls_eq_of_mem hs1, cls_eq_of_mem hs0]
      exact (Quotient.sound hj).symm
    · have hm : s₀ ∈ γ ⁻¹' {z | cls z = c ∧ 0 < ht z} := by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, h]; exact ⟨rfl, zero_lt_one⟩
      filter_upwards [((isOpen_top c le_rfl).preimage γ.continuous).mem_nhds hm] with s hs
      change cls (γ s) = cls (γ s₀)
      rw [hs.1, h]; rfl
  exact hloc.apply_eq_of_preconnectedSpace s 0

theorem cls_eq_of_joined {z z' : ConeZero X} (h : Joined z z') : cls z = cls z' := by
  obtain ⟨γ⟩ := h
  simpa using (cls_eq_of_path γ.toContinuousMap 1).symm

/-- The point of height `t` (clamped to `[0,1]`) over `x`. -/
noncomputable def mk (x : X) (t : ℝ) : ConeZero X :=
  if h : t < 1 then .base (x, ⟨max t 0, le_max_right _ _, max_lt h zero_lt_one⟩)
  else .apex (Quotient.mk'' x)

/-- Push a point up the cone to height at least `l`. -/
noncomputable def push : ConeZero X → ℝ → ConeZero X
  | .base p, l => mk p.1 (max p.2 l)
  | .apex c, _ => .apex c

theorem cls_push (z : ConeZero X) (l : ℝ) : cls (push z l) = cls z := by
  cases z with
  | base p => simp only [push, mk]; split <;> rfl
  | apex c => rfl

theorem ht_push (z : ConeZero X) (l : ℝ) : ht (push z l) = min (max (ht z) l) 1 := by
  cases z with
  | base p =>
    have h0 : (0 : ℝ) ≤ p.2 := p.2.2.1
    show ht (mk p.1 (max (p.2 : ℝ) l)) = min (max (p.2 : ℝ) l) 1
    unfold mk
    split_ifs with h
    · show max (max (p.2 : ℝ) l) 0 = min (max (p.2 : ℝ) l) 1
      rw [max_eq_left (le_max_of_le_left h0), min_eq_left h.le]
    · show (1 : ℝ) = min (max (p.2 : ℝ) l) 1
      rw [min_eq_right (not_lt.1 h)]
  | apex c => simp [push, ht]

theorem push_zero (z : ConeZero X) : push z 0 = z := by
  cases z with
  | base p =>
    have h0 : (0 : ℝ) ≤ p.2 := p.2.2.1
    simp only [push, mk, max_eq_left h0, dif_pos p.2.2.2]
  | apex c => rfl

theorem push_one (z : ConeZero X) : push z 1 = .apex (cls z) := by
  cases z with
  | base p => simp only [push, mk, dif_neg (not_lt.2 (le_max_right _ _))]; rfl
  | apex c => rfl

theorem push_inl_zero (x : X) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    push (.base (x, ⟨0, le_rfl, zero_lt_one⟩)) t = .base (x, ⟨t, h0, h1⟩) := by
  simp only [push, mk, max_eq_right h0, dif_pos h1, max_eq_left h0]

theorem push_mem_iff (z : ConeZero X) (l : ℝ) (W' : Set (X × ℝ)) :
    push z l ∈ ConeZero.base '' (Prod.map id Subtype.val ⁻¹' W') ↔
      z ∈ Set.range ConeZero.base ∧
        (((proj z).1, max ((proj z).2 : ℝ) l) ∈ W' ∧ max ((proj z).2 : ℝ) l < 1) := by
  cases z with
  | apex c =>
    simp only [push, Set.mem_image, Set.mem_range, reduceCtorEq, and_false, exists_false,
      false_and]
  | base p =>
    have h0 : (0 : ℝ) ≤ p.2 := p.2.2.1
    have hr : ConeZero.base p ∈ Set.range ConeZero.base := ⟨p, rfl⟩
    change mk p.1 (max (p.2 : ℝ) l) ∈ _ ↔ _ ∧ ((p.1, max (p.2 : ℝ) l) ∈ W' ∧ _)
    by_cases h : max (p.2 : ℝ) l < 1
    · rw [mk, dif_pos h]
      refine ⟨fun ⟨q, hq, hqe⟩ => ?_, fun hW => ⟨_, ?_, rfl⟩⟩
      · obtain rfl := ConeZero.base.inj hqe
        refine ⟨hr, ?_, h⟩
        simpa [max_eq_left (le_max_of_le_left h0)] using hq
      · simpa [max_eq_left (le_max_of_le_left h0)] using hW.2.1
    · rw [mk, dif_neg h]
      simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, false_iff, not_and]
      exact fun _ _ h' => h h'

/-- Pushing a family of points of one component up the cone is continuous. -/
theorem continuous_push {Y : Type*} [TopologicalSpace Y] {g : Y → ConeZero X} (hg : Continuous g)
    {c₀ : ZerothHomotopy X} (hc : ∀ y, cls (g y) = c₀) {l : Y → ℝ} (hl : Continuous l) :
    Continuous fun y => push (g y) (l y) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s (⟨W, hW, rfl⟩ | ⟨c, a, ha, rfl⟩)
  · obtain ⟨W', hW', rfl⟩ :=
      (IsInducing.id.prodMap IsInducing.subtypeVal).isOpen_iff.1 hW
    have hφ : ContinuousOn (fun y => ((proj (g y)).1, max ((proj (g y)).2 : ℝ) (l y)))
        (g ⁻¹' Set.range ConeZero.base) := by
      have hp := continuousOn_proj.comp hg.continuousOn
        (fun _ hy => hy : Set.MapsTo g (g ⁻¹' Set.range ConeZero.base) _)
      exact (continuous_fst.comp_continuousOn hp).prodMk (ContinuousOn.sup
        (continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn hp))
          hl.continuousOn)
    convert hφ.isOpen_inter_preimage (isOpen_range_inl.preimage hg)
      (hW'.inter (isOpen_lt continuous_snd
        (continuous_const : Continuous fun _ : X × ℝ => (1 : ℝ)))) using 1
    ext y
    exact push_mem_iff _ _ _
  · by_cases hc' : c₀ = c
    · subst hc'
      convert isOpen_lt (continuous_const : Continuous fun _ : Y => a)
        (((continuous_ht.comp hg).max hl).min continuous_const) using 1
      ext y
      change cls (push (g y) (l y)) = c₀ ∧ a < ht (push (g y) (l y)) ↔ _
      rw [cls_push, ht_push, hc]
      exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    · convert isOpen_empty using 1
      ext y
      change cls (push (g y) (l y)) = c ∧ a < ht (push (g y) (l y)) ↔ False
      rw [cls_push, hc]
      exact ⟨fun h => hc' h.1, False.elim⟩

end ConeZero

open ConeZero

/-- The map `π₀` induced by a continuous map. -/
def zerothMap {Y : Type w} [TopologicalSpace Y] (f : C(X, Y)) :
    ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map' f fun _ _ h => h.map f.continuous

/-- The action of `P≤0` on a continuous map. -/
def ConeZero.map {Y : Type w} [TopologicalSpace Y] (f : C(X, Y)) : ConeZero X → ConeZero Y
  | .base p => .base (f p.1, p.2)
  | .apex c => .apex (zerothMap f c)

theorem ConeZero.continuous_map {Y : Type w} [TopologicalSpace Y] (f : C(X, Y)) :
    Continuous (ConeZero.map f) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s (⟨W, hW, rfl⟩ | ⟨c, a, ha, rfl⟩)
  · convert isOpen_inl_image (hW.preimage (f.continuous.prodMap continuous_id)) using 1
    ext z
    cases z with
    | base p => simp [ConeZero.map, Prod.map]
    | apex c => simp [ConeZero.map]
  · convert isOpen_iUnion fun c' : {c' // zerothMap f c' = c} => isOpen_top c'.1 ha using 1
    ext z
    cases z with
    | base p =>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h => ⟨⟨Quotient.mk'' p.1, h.1⟩, rfl, h.2⟩,
        fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨by subst h2; exact h1, h3⟩⟩
    | apex c' =>
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h => ⟨⟨c', h.1⟩, rfl, h.2⟩, fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨by subst h2; exact h1, h3⟩⟩

theorem ConeZero.continuous_base : Continuous fun x : X =>
    (ConeZero.base (x, ⟨0, le_rfl, zero_lt_one⟩) : ConeZero X) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro s (⟨W, hW, rfl⟩ | ⟨c, a, ha, rfl⟩)
  · convert hW.preimage (Continuous.prodMk_left (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1))
      using 1
    ext x; simp
  · convert isOpen_empty using 1
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, ht, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun _ h => absurd ha (not_le.2 h)

end Cone

/-- The `0`-th Postnikov section `P≤0 : TopCat ⥤ TopCat`. -/
noncomputable def postnikovZeroFunctor : TopCat.{w} ⥤ TopCat.{w} where
  obj X := TopCat.of (ConeZero X)
  map f := TopCat.ofHom ⟨ConeZero.map f.hom, ConeZero.continuous_map f.hom⟩
  map_id X := by
    ext z
    cases z with
    | base p => rfl
    | apex c => induction c using Quotient.inductionOn; rfl
  map_comp f g := by
    ext z
    cases z with
    | base p => rfl
    | apex c => induction c using Quotient.inductionOn; rfl

/-- The unit `X → P≤0 X`, the inclusion of the base of the cone. -/
noncomputable def postnikovZeroUnit : 𝟭 TopCat.{w} ⟶ postnikovZeroFunctor where
  app X := TopCat.ofHom ⟨fun x => (ConeZero.base (x, ⟨0, le_rfl, zero_lt_one⟩) : ConeZero X),
    ConeZero.continuous_base⟩

section Cube

variable {N : Type*} [Fintype N] [Nonempty N]

/-- The distance of a point of the cube `I^N` to its boundary. -/
noncomputable def cubeDist (y : N → I) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => min (y i : ℝ) (1 - y i)

theorem cubeDist_le (y : N → I) (i : N) : cubeDist y ≤ min (y i : ℝ) (1 - y i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem cubeDist_nonneg (y : N → I) : 0 ≤ cubeDist y :=
  Finset.le_inf' _ _ fun i _ => le_min (y i).2.1 (by linarith [(y i).2.2])

theorem continuous_cubeDist : Continuous (cubeDist : (N → I) → ℝ) :=
  Continuous.finset_inf'_apply _ fun i _ =>
    (continuous_subtype_val.comp (continuous_apply i)).min
      (continuous_const.sub (continuous_subtype_val.comp (continuous_apply i)))

theorem cubeDist_boundary {y : N → I} (hy : y ∈ Cube.boundary N) : cubeDist y = 0 := by
  obtain ⟨i, hi | hi⟩ := hy
  · exact le_antisymm ((cubeDist_le y i).trans (by simp [hi])) (cubeDist_nonneg y)
  · exact le_antisymm ((cubeDist_le y i).trans (by simp [hi])) (cubeDist_nonneg y)

/-- The rescaling factor `max (1/2) (1 - 2 d)` of the squeeze map. -/
noncomputable def cubeScale (y : N → I) : ℝ := max (1 / 2) (1 - 2 * cubeDist y)

theorem cubeScale_pos (y : N → I) : 0 < cubeScale y := lt_max_of_lt_left (by norm_num)

/-- The coordinates of the homotopy from the identity of the cube to the map squeezing the collar
`d < 1/4` onto the boundary. -/
noncomputable def squeezeCoord (s : I) (y : N → I) (i : N) : ℝ :=
  (1 - s) * y i + s * (1 / 2 + (y i - 1 / 2) / cubeScale y)

theorem squeezeCoord_mem (s : I) (y : N → I) (i : N) : squeezeCoord s y i ∈ I := by
  have hd := cubeDist_le y i
  have hd1 := hd.trans (min_le_left _ _)
  have hd2 := hd.trans (min_le_right _ _)
  have hM : 1 - 2 * cubeDist y ≤ cubeScale y := le_max_right _ _
  have hMp := cubeScale_pos y
  have hw1 : ((y i : ℝ) - 1 / 2) / cubeScale y ≤ 1 / 2 := by
    rw [div_le_iff₀ hMp]; linarith
  have hw2 : -(1 / 2) ≤ ((y i : ℝ) - 1 / 2) / cubeScale y := by
    rw [le_div_iff₀ hMp]; linarith
  have h1 := mul_nonneg (sub_nonneg.2 s.2.2) (y i).2.1
  have h2 := mul_nonneg s.2.1 (by linarith : (0 : ℝ) ≤ 1 / 2 + ((y i : ℝ) - 1 / 2) / cubeScale y)
  have h3 := mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 (y i).2.2)
  have h4 := mul_nonneg s.2.1 (by linarith : (0 : ℝ) ≤ 1 / 2 - ((y i : ℝ) - 1 / 2) / cubeScale y)
  unfold squeezeCoord
  exact ⟨by linarith, by nlinarith⟩

/-- The squeeze homotopy of the cube. -/
noncomputable def squeeze (s : I) (y : N → I) : N → I := fun i =>
  ⟨squeezeCoord s y i, squeezeCoord_mem s y i⟩

theorem continuous_squeeze : Continuous fun q : I × (N → I) => squeeze q.1 q.2 := by
  refine continuous_pi fun i => Continuous.subtype_mk ?_ _
  have cs : Continuous fun q : I × (N → I) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have cy : Continuous fun q : I × (N → I) => (q.2 i : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have cM : Continuous fun q : I × (N → I) => cubeScale q.2 :=
    continuous_const.max (continuous_const.sub
      (continuous_const.mul (continuous_cubeDist.comp continuous_snd)))
  exact ((continuous_const.sub cs).mul cy).add (cs.mul (continuous_const.add
    ((cy.sub continuous_const).div cM fun q => (cubeScale_pos q.2).ne')))

theorem squeeze_zero (y : N → I) : squeeze 0 y = y := by
  funext i; apply Subtype.ext; simp [squeeze, squeezeCoord]

theorem squeeze_boundary {y : N → I} (hy : y ∈ Cube.boundary N) (s : I) : squeeze s y = y := by
  have h : cubeScale y = 1 := by simp only [cubeScale, cubeDist_boundary hy]; norm_num
  funext i; apply Subtype.ext
  simp only [squeeze, squeezeCoord, h, div_one]
  ring

/-- The radial coordinate `min 1 (4 d)`: `0` on the boundary, `1` off the collar. -/
noncomputable def cubeRad (y : N → I) : ℝ := min 1 (4 * cubeDist y)

theorem continuous_cubeRad : Continuous (cubeRad : (N → I) → ℝ) :=
  continuous_const.min (continuous_const.mul continuous_cubeDist)

theorem cubeRad_boundary {y : N → I} (hy : y ∈ Cube.boundary N) : cubeRad y = 0 := by
  simp [cubeRad, cubeDist_boundary hy]

theorem squeeze_one_mem_boundary {y : N → I} (h : cubeRad y < 1) :
    squeeze 1 y ∈ Cube.boundary N := by
  have hd : cubeDist y < 1 / 4 := by
    rcases min_lt_iff.1 h with h | h
    · exact absurd h (lt_irrefl _)
    · linarith
  have hM : cubeScale y = 1 - 2 * cubeDist y := max_eq_right (by linarith)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, cubeDist y = min (y i : ℝ) (1 - y i) :=
    Finset.exists_mem_eq_inf' _ _
  refine ⟨i, ?_⟩
  rcases min_choice (y i : ℝ) (1 - y i) with hm | hm <;> rw [hm] at hi
  · left
    apply Subtype.ext
    have hne : (1 : ℝ) - 2 * y i ≠ 0 := by rw [← hi]; linarith
    have hq : ((y i : ℝ) - 1 / 2) / (1 - 2 * y i) = -(1 / 2) := by rw [div_eq_iff hne]; ring
    change (1 - ((1 : I) : ℝ)) * y i + ((1 : I) : ℝ) * (1 / 2 + (y i - 1 / 2) / cubeScale y) = 0
    rw [hM, hi, hq]; norm_num
  · right
    apply Subtype.ext
    have hne : (1 : ℝ) - 2 * (1 - y i) ≠ 0 := by rw [← hi]; linarith
    have hq : ((y i : ℝ) - 1 / 2) / (1 - 2 * (1 - y i)) = 1 / 2 := by
      rw [div_eq_iff hne]; ring
    change (1 - ((1 : I) : ℝ)) * y i + ((1 : I) : ℝ) * (1 / 2 + (y i - 1 / 2) / cubeScale y) = 1
    rw [hM, hi, hq]; norm_num

end Cube

section Homotopy

variable {X : Type w} [TopologicalSpace X]

open ConeZero

theorem ConeZero.cls_const {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    (g : C(Y, ConeZero X)) (a b : Y) : cls (g a) = cls (g b) := by
  simpa using cls_eq_of_path (g.comp (PathConnectedSpace.somePath b a).toContinuousMap) 1

/-- Every higher homotopy group of the cone `P≤0 X` vanishes, at every basepoint: a generalized
loop is homotopic, relative to the boundary, to the loop which runs radially up to the cone
point. -/
theorem ConeZero.subsingleton_homotopyGroup {N : Type*} [Fintype N] [Nonempty N]
    (z₀ : ConeZero X) : Subsingleton (HomotopyGroup N (ConeZero X) z₀) := by
  let G : GenLoop N (ConeZero X) z₀ :=
    ⟨⟨fun y => push z₀ (cubeRad y), continuous_push continuous_const (fun _ => rfl)
      continuous_cubeRad⟩, fun y hy => by simp [cubeRad_boundary hy, push_zero]⟩
  have key : ∀ p : GenLoop N (ConeZero X) z₀, GenLoop.Homotopic p G := by
    intro p
    have hb : (0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
    have : PathConnectedSpace I := ⟨⟨0⟩, fun a b => ⟨seg a b⟩⟩
    have hcls : ∀ y, cls (p.1 y) = cls z₀ := fun y => by
      rw [cls_const p.1 y 0, p.2 0 hb]
    refine ⟨{ toFun := fun q => push (p.1 (squeeze q.1 q.2)) (q.1 * cubeRad q.2)
              continuous_toFun := continuous_push (p.1.continuous.comp continuous_squeeze)
                (fun q => hcls _) ((continuous_subtype_val.comp continuous_fst).mul
                  (continuous_cubeRad.comp continuous_snd))
              map_zero_left := fun y => by simp [squeeze_zero, push_zero]
              map_one_left := fun y => ?_
              prop' := fun t y hy => ?_ }⟩
    · change push (p.1 (squeeze 1 y)) ((1 : I) * cubeRad y) = push z₀ (cubeRad y)
      rw [Set.Icc.coe_one, one_mul]
      by_cases h : cubeRad y < 1
      · rw [p.2 _ (squeeze_one_mem_boundary h)]
      · have h1 : cubeRad y = 1 := le_antisymm (min_le_left _ _) (not_lt.1 h)
        rw [h1, push_one, push_one, hcls]
    · change push (p.1 (squeeze t y)) (t * cubeRad y) = p.1 y
      rw [squeeze_boundary hy, cubeRad_boundary hy, mul_zero, push_zero]
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q =>
    Quotient.sound (ContinuousMap.HomotopicRel.trans (key p) (key q).symm)⟩

theorem ConeZero.joined_push (z : ConeZero X) (l : ℝ) : Joined z (push z l) :=
  ⟨{ toFun := fun τ => push z (τ * l)
     continuous_toFun := continuous_push continuous_const (fun _ => rfl)
       (continuous_subtype_val.mul continuous_const)
     source' := by simp [push_zero]
     target' := by simp }⟩

end Homotopy

/-- On `π₀`, the unit `X → P≤0 X` is a bijection. -/
theorem bijective_zerothMap_unit (X : TopCat.{w}) :
    Function.Bijective (zerothMap (postnikovZeroUnit.app X).hom) := by
  constructor
  · intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h a b =>
      intro h
      exact ConeZero.cls_eq_of_joined (Quotient.exact h)
  · intro c
    induction c using Quotient.inductionOn with
    | h z =>
      cases z with
      | base p =>
        refine ⟨Quotient.mk'' p.1, Quotient.sound ?_⟩
        have := ConeZero.joined_push (.base (p.1, ⟨0, le_rfl, zero_lt_one⟩)) p.2
        rwa [ConeZero.push_inl_zero p.1 p.2.2.1 p.2.2.2] at this
      | apex c =>
        induction c using Quotient.inductionOn with
        | h x =>
          refine ⟨Quotient.mk'' x, Quotient.sound ?_⟩
          have := ConeZero.joined_push (.base (x, ⟨0, le_rfl, zero_lt_one⟩)) 1
          rwa [ConeZero.push_one] at this

/-- On `π₀`, the unit `X → P≤0 X` induces a bijection at every basepoint. -/
theorem bijective_induced_unit (X : TopCat.{w}) (x : X) :
    Function.Bijective (HomotopyGroup.induced (N := Fin 0) (postnikovZeroUnit.app X).hom x) := by
  let eX := homotopyGroupEquivZerothHomotopyOfIsEmpty (X := X) (Fin 0) x
  let eT := homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) ((postnikovZeroUnit.app X).hom x)
  have hfun : HomotopyGroup.induced (N := Fin 0) (postnikovZeroUnit.app X).hom x =
      eT.symm ∘ zerothMap (postnikovZeroUnit.app X).hom ∘ eX := by
    funext a
    apply eT.injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact Quotient.inductionOn a fun γ => rfl
  rw [hfun]
  exact eT.symm.bijective.comp ((bijective_zerothMap_unit X).comp eX.bijective)

/-- The `0`-th Postnikov localization `P≤0 : ≤ⁿPreStk → ≤ⁿPreStk≤0` on prestacks over any test
category `D`, applying the cone construction `P≤0` objectwise. -/
noncomputable def postnikovTruncationZero (D : Type u) [Category.{v} D] :
    _root_.AlgebraicGeometry.Prestack.PostnikovTruncation.{w} D 0 where
  functor := ObjectProperty.lift _
    ((Functor.whiskeringRight Dᵒᵖ TopCat.{w} TopCat.{w}).obj postnikovZeroFunctor)
    fun Y S m hm z => by
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact ConeZero.subsingleton_homotopyGroup (X := Y.obj S) z
  unit :=
    { app := fun Y => Functor.whiskerLeft Y postnikovZeroUnit
      naturality := by intro Y Y' α; ext S z; rfl }
  nonempty_of_obj Y S z := by
    change ConeZero (Y.obj S) at z
    cases z with
    | base p => exact ⟨p.1⟩
    | apex c => exact ⟨c.out⟩
  bijective_map Y S m hm y := by
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    exact bijective_induced_unit (Y.obj S) y

/-- The `0`-th Postnikov localization `P≤0` of prestacks of topological spaces on classical affine
schemes `⁰Sch^aff = clSch^aff`: objectwise, the cone over each path component.
Catalogue: ht-def-subcategory-of-k-truncated-n-truncated-prestacks-and-its-loc. -/
noncomputable def postnikovTruncationZeroAffine :
    _root_.AlgebraicGeometry.Prestack.PostnikovTruncation.{0}
      _root_.AlgebraicGeometry.AffineScheme.{0} 0 :=
  postnikovTruncationZero _root_.AlgebraicGeometry.AffineScheme.{0}

/-- The units functor `M ↦ Mˣ` on monoids. -/
def unitsFunctor : MonCat.{u} ⥤ MonCat.{u} where
  obj M := MonCat.of Mˣ
  map f := MonCat.ofHom (Units.map f.hom)

theorem isGroupoid_toCat_units (M : MonCat.{u}) :
    IsGroupoid (MonCat.toCat.obj (unitsFunctor.obj M)) :=
  inferInstanceAs (IsGroupoid (SingleObj Mˣ))

/-- The functor `S ↦ B(Γ(S, 𝒪)ˣ)`: the one-object groupoid of trivial `𝔾ₘ`-torsors on `S`. -/
noncomputable def trivialGmTorsors : _root_.AlgebraicGeometry.AffineScheme.{0}ᵒᵖ ⥤ Cat.{0, 0} :=
  _root_.AlgebraicGeometry.AffineScheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙
    forget₂ CommMonCat MonCat ⋙ unitsFunctor ⋙ MonCat.toCat

/-- The ordinary classical prestack `pt / 𝔾ₘ` of trivial line bundles,
`S ↦ B(Γ(S, 𝒪)ˣ)`, whose values are one-object groupoids, not discrete in general.
Catalogue: ht-def-ordinary-classical-prestack. -/
noncomputable def classifyingPrestackGm : _root_.AlgebraicGeometry.ClassicalPrestack.{0} where
  toPseudofunctor := trivialGmTorsors.toPseudofunctor'
  isGroupoid _ := isGroupoid_toCat_units _

end HT.Witnesses.AlgebraicGeometry.Prestack.Truncation.Classical
