/-
A loop with one coupon in the 3-sphere, drawn as the closure of one strand.
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.TurnBox
import Canon.FieldTheoryResults.SurgeryHQFT.Filling

/-!
# A loop with one coupon in the sphere

* `FieldTheoryResults.SurgeryHQFT.ofCobordism`: a cobordism out of the empty surface as a filling with the
  empty graph.
* `FieldTheoryResults.SurgeryHQFT.emptyFilling`: the sphere with the empty graph and the constant map.
* `FieldTheoryResults.SurgeryHQFT.loopFilling`: the sphere with the round loop through one coupon, the
  constant map, a colour of neutral degree and an endomorphism.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- The sphere as a cobordism over a point between empty surfaces. -/
abbrev sphereBare : XCobordism.{0} PUnit.{1} PUnit.unit 2 :=
  SphereCobordism.xCobordism PUnit.unit

/-- The ribbon graph without coupons. -/
def emptyGraph (W : HQFT.Cobordism.{0} 2) : RibbonGraph W where
  coupons := 0
  size c := c.elim0
  size_pos c := c.elim0
  perm := 1
  coupon c := c.elim0
  arc a := a.1.elim0
  isBoxEmbedding_coupon c := c.elim0
  isBoxEmbedding_arc a := a.1.elim0
  arc_start a := a.1.elim0
  arc_end a := a.1.elim0
  coupon_disjoint c := c.elim0
  arc_disjoint a := a.1.elim0
  arc_coupon a := a.1.elim0

/-- The round loop through one coupon. -/
def loopGraph : RibbonGraph sphereBare.toCobordism where
  coupons := 1
  size _ := 1
  size_pos _ := one_pos
  perm := 1
  coupon _ := turnBox (11 / 8) (3 / 4) (Real.pi / 4) (Real.pi / 2)
  arc _ := turnBox (9 / 8) (1 / 4) (7 * Real.pi / 4) (3 * Real.pi / 2)
  isBoxEmbedding_coupon _ := isBoxEmbedding_turnBox (by norm_num) (by norm_num) (by positivity)
    (by linarith [Real.pi_pos])
  isBoxEmbedding_arc _ := isBoxEmbedding_turnBox (by norm_num) (by norm_num) (by positivity)
    (by linarith [Real.pi_pos])
  arc_start a := by
    obtain ⟨c, i⟩ := a
    refine ⟨1, one_pos, fun s _ z _ t _ => ?_⟩
    rw [Subsingleton.elim i 0, turnBox_eq, turnBox_eq]
    simp only [portPlace, Fin.val_zero, CharP.cast_eq_zero, Nat.cast_one]
    congr 2
    · refine Prod.ext ?_ rfl
      ring
    · ring
  arc_end a := by
    obtain ⟨c, i⟩ := a
    refine ⟨1, one_pos, fun s _ z _ t _ => ?_⟩
    rw [turnBox_eq, turnBox_eq, Equiv.Perm.coe_one, id_eq, Subsingleton.elim i 0]
    simp only [portPlace, Fin.val_zero, CharP.cast_eq_zero, Nat.cast_one]
    rw [← Braid.ClosedBraid.cyl_add_int_mul_two_pi _ (Real.pi / 4 - Real.pi / 2 * (1 + 3 * t)) 1]
    congr 2
    · refine Prod.ext ?_ rfl
      ring
    · push_cast
      ring
  coupon_disjoint c c' h := absurd (Subsingleton.elim c c') h
  arc_disjoint a a' h := by
    obtain ⟨c, i⟩ := a
    obtain ⟨c', i'⟩ := a'
    obtain rfl := Subsingleton.elim c c'
    obtain rfl := Subsingleton.elim i i'
    exact absurd rfl h
  arc_coupon a c p hp q hq h := by
    obtain ⟨⟨hp1, hp1'⟩, ⟨hp2, hp2'⟩, -⟩ := hp
    obtain ⟨⟨hq1, hq1'⟩, ⟨hq2, hq2'⟩, -⟩ := hq
    obtain ⟨-, -, m, hm⟩ := (turnBox_eq_iff (by linarith) (by linarith)).1 h
    have hpi := Real.pi_pos
    have hm0 : (0 : ℝ) ≤ m := by nlinarith
    have hm1 : (m : ℝ) ≤ 1 := by nlinarith
    have hm' : m = 0 ∨ m = 1 := by
      have : (0 : ℤ) ≤ m := by exact_mod_cast hm0
      have : m ≤ 1 := by exact_mod_cast hm1
      omega
    rcases hm' with rfl | rfl
    · exact Or.inl ⟨by push_cast at hm; nlinarith, Subsingleton.elim _ _⟩
    · exact Or.inr ⟨by push_cast at hm; nlinarith, Subsingleton.elim _ _⟩

/-- The loop lies in the plane of height zero. -/
theorem height_of_mem_support {p : EuclideanSpace ℝ (Fin 3)}
    (h : spaceSphere p ∈ loopGraph.support) : p 2 = 0 := by
  rcases h with h | h <;> obtain ⟨_, h⟩ := mem_iUnion.1 h <;>
    obtain ⟨⟨s, t, z⟩, ⟨-, -, rfl : z = 0⟩, e⟩ := h <;>
    · rw [← spaceSphere_injective e]
      simp [toSpace_apply, turnCoord]

/-- The points of the loop are at distance one from the axis away from the coupon. -/
theorem radius_of_mem_support {r h θ : ℝ} (hr : 0 < r) (hθ : θ = Real.pi / 2)
    (hmem : spaceSphere (Braid.ClosedBraid.cyl (r, h) θ) ∈ loopGraph.support) : r = 1 := by
  rcases hmem with hmem | hmem <;> obtain ⟨_, hmem⟩ := mem_iUnion.1 hmem <;>
    obtain ⟨⟨s, t, z⟩, ⟨hs, ht, -⟩, e⟩ := hmem
  · exfalso
    change turnBox _ _ _ _ _ = _ at e
    rw [turnBox_eq] at e
    obtain ⟨-, m, hm⟩ :=
      Braid.ClosedBraid.cyl_eq_cyl (by simp only; linarith [hs.2]) hr (spaceSphere_injective e)
    have hpi := Real.pi_pos
    simp only at hm ht
    rcases le_or_gt 0 m with h0 | h0
    · have : (0 : ℝ) ≤ m := by exact_mod_cast h0
      nlinarith [ht.1]
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith [ht.2]
  · change turnBox _ _ _ _ _ = _ at e
    rw [turnBox_eq] at e
    have hs' : s = 1 / 2 := hs
    obtain ⟨hr', -⟩ :=
      Braid.ClosedBraid.cyl_eq_cyl (by simp only; linarith) hr (spaceSphere_injective e)
    simp only [Prod.mk.injEq] at hr'
    linarith [hr'.1]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The class of the constant loop. -/
theorem mk_refl_eq_one (φ : FundamentalGroup.Concat X x ≃* G) :
    φ (FundamentalGroup.Concat.mk (Path.refl x)) = 1 := by
  rw [← FundamentalGroup.Concat.one_eq_mk_refl, map_one]

variable (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- The colouring of the graph without coupons. -/
def emptyColouring {W : HQFT.Cobordism.{0} 2} (g : C(↥(emptyGraph W).supportᶜ, X)) :
    Colouring S φ (emptyGraph W) g where
  arcTrack a := a.1.elim0
  couponTrack c := c.elim0
  degree a := a.1.elim0
  degree_eq a := a.1.elim0
  colour a := a.1.elim0
  colour_mem a := a.1.elim0
  inElem c := c.elim0
  inElem_eq c := c.elim0
  outElem c := c.elim0
  outElem_eq c := c.elim0
  hom c := c.elim0

/-- A cobordism out of the empty surface, filled with the empty graph. -/
def ofCobordism (W : XCobordism.{0} X x 2) (h : IsEmpty W.base₀.M) : Filling S φ where
  bare := W.map (ContinuousMap.const X PUnit.unit) rfl
  isEmpty₀ := h
  graph := emptyGraph _
  map := W.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  map_basepoint p hp _ := W.charMap_basepoint₁ p hp
  colouring := emptyColouring S φ _

/-- The sphere with the empty graph and the constant map. -/
def emptyFilling : Filling S φ where
  bare := sphereBare
  isEmpty₀ := inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
  graph := emptyGraph _
  map := ContinuousMap.const _ x
  map_basepoint _ _ _ := rfl
  colouring := emptyColouring S φ _

variable {V : C} (hV : S.grading.component 1 V)

/-- The object of the row of the loop at the coupon. -/
abbrev loopObj (V : C) : C :=
  (S.action.F 1).obj V ⊗ 𝟙_ C

/-- The constant loop along a curve off the graph. -/
theorem liesAlong_refl {γ : ℝ → sphereBare.W}
    (h : ∀ s : I, γ s ∈ loopGraph.supportᶜ) :
    LiesAlong (ContinuousMap.const ↥loopGraph.supportᶜ x) γ (Path.refl x) :=
  fun s => ⟨h s, rfl⟩

theorem meridianLoop_mem_box (s : ℝ) : meridianLoop s ∈ box :=
  ⟨⟨by simp only [meridianLoop]; linarith [Real.sin_le_one (2 * Real.pi * s)],
      by simp only [meridianLoop]; linarith [Real.neg_one_le_sin (2 * Real.pi * s)]⟩,
    ⟨by norm_num [meridianLoop], by norm_num [meridianLoop]⟩,
    Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- The loop around an arc misses the graph. -/
theorem arc_meridianLoop_notMem {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (a : Γ.Arc)
    (s : ℝ) : Γ.arc a (meridianLoop s) ∈ Γ.supportᶜ := by
  by_cases hc : Real.cos (2 * Real.pi * s) = 0
  · have hbox := meridianLoop_mem_box s
    have hne : (meridianLoop s).1 ≠ 1 / 2 := by
      have h1 := Real.cos_sq_add_sin_sq (2 * Real.pi * s)
      intro h
      simp only [meridianLoop] at h
      have h0 : Real.sin (2 * Real.pi * s) = 0 := by linarith
      rw [hc, h0] at h1
      norm_num at h1
    rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨c, ⟨u, t, z⟩, ⟨hu, ht, rfl : z = 0⟩, e⟩ := h
      rcases Γ.arc_coupon a c _ hbox (u, t, 0) ⟨hu, ht, by norm_num⟩ e.symm with h | h <;>
        norm_num [meridianLoop] at h
    · obtain ⟨a', ⟨u, t, z⟩, ⟨rfl : u = 1 / 2, ht, rfl : z = 0⟩, e⟩ := h
      have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
      by_cases ha : a' = a
      · subst ha
        obtain ⟨U, -, hU, -, hi, -⟩ := Γ.isBoxEmbedding_arc a'
        exact hne (congrArg Prod.fst (hi.mono hU hq hbox e)).symm
      · exact (Γ.arc_disjoint a' a ha).ne_of_mem (mem_image_of_mem _ hq)
          (mem_image_of_mem _ hbox) e
  · exact Γ.arc_notMem a (meridianLoop_mem_box s) hc

/-- The sphere with the round loop through a coupon with the endomorphism `f`. -/
def loopFilling (f : loopObj S V ⟶ loopObj S V) : Filling S φ where
  bare := sphereBare
  isEmpty₀ := inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
  graph := loopGraph
  map := ContinuousMap.const _ x
  map_basepoint _ _ _ := rfl
  colouring :=
    { arcTrack := fun _ => Path.refl x
      couponTrack := fun _ => Path.refl x
      degree := fun _ => 1
      degree_eq := fun a => ⟨x, Path.refl x, Path.refl x,
        liesAlong_refl fun s => loopGraph.arc_notMem a
          ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [s.2.2], by linarith [s.2.1]⟩,
            by norm_num, by norm_num⟩ one_ne_zero,
        liesAlong_refl fun s => arc_meridianLoop_notMem loopGraph a s,
        by simp [mk_refl_eq_one]⟩
      colour := fun _ => V
      colour_mem := fun _ => hV
      inElem := fun _ _ => 1
      inElem_eq := fun c i => ⟨Path.refl x, liesAlong_refl fun s => by
          have hi := loopGraph.portPlace_mem ⟨c, i⟩
          exact loopGraph.coupon_notMem c
            ⟨⟨by nlinarith [s.2.1, s.2.2, hi.1], by nlinarith [s.2.1, s.2.2, hi.2]⟩,
              ⟨by linarith [s.2.2], by linarith [s.2.1]⟩, by norm_num, by norm_num⟩ one_ne_zero,
        by simp [mk_refl_eq_one]⟩
      outElem := fun _ _ => 1
      outElem_eq := fun c j => ⟨x, Path.refl x, Path.refl x,
        liesAlong_refl fun s => by
          have hj := loopGraph.portPlace_mem ⟨c, j⟩
          exact loopGraph.coupon_notMem c
            ⟨⟨by nlinarith [s.2.1, s.2.2, hj.1], by nlinarith [s.2.1, s.2.2, hj.2]⟩,
              ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, by norm_num, by norm_num⟩ one_ne_zero,
        liesAlong_refl fun s => loopGraph.arc_notMem _
          ⟨⟨by norm_num, by norm_num⟩, ⟨s.2.1, s.2.2⟩, by norm_num, by norm_num⟩ one_ne_zero,
        by simp [mk_refl_eq_one]⟩
      hom := fun _ => f }

end FieldTheoryResults.SurgeryHQFT

end
