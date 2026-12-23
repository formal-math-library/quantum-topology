/-
Shapes of vertical and horizontal composites of 2-cells.
-/
import Canon.Lemmas.BordismPresentation.Model.ShapeReparam
import Canon.Lemmas.Bordism.Oriented.TwoClassGlue

/-!
# Shapes of composites

A space `Q` is a shape of the vertical composite of two classes as soon as shapes of the two map
into it continuously and injectively, cover it and meet exactly in the common face, the sides
being one above the other with the seam at height `1 / 2`; the maps of the segment which a gluing
of bordisms uses do not matter.  In the same way `Q` is a shape of the horizontal composite when
the two shapes cover it and meet exactly in the common side.  Composing with the class of a
mapping cylinder changes one face map and nothing else.

## Main definitions

* `BordismPresentation.Model.lowerHalf`, `upperHalf`: the two halves of the segment.
* `BordismPresentation.Model.CellShape.relabelSrc`, `CellShape.relabelTgt`: a face map precomposed.

## Main results

* `BordismPresentation.Model.exists_homeomorph_paste`: spaces made of homeomorphic pieces.
* `BordismPresentation.Model.HasShape.vcomp`: shapes of vertical composites.
* `BordismPresentation.Model.HasShape.hcomp`, `HasShape.hglue`: shapes of horizontal composites.
* `BordismPresentation.Model.HasShape.vcomp_ofDiffeo`, `HasShape.ofDiffeo_vcomp`: composites with
  mapping cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold BordismB BordismB.TwoBordism

noncomputable section

namespace BordismPresentation.Model

/-- **Pasting.**  Two compact spaces, each the union of two pieces, are homeomorphic by a map which
extends given homeomorphisms of the pieces, when these carry the common part of the first pair to
the common part of the second. -/
theorem exists_homeomorph_paste {A₁ A₂ B₁ B₂ X Y F : Type*} [TopologicalSpace A₁]
    [TopologicalSpace A₂] [TopologicalSpace B₁] [TopologicalSpace B₂] [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace A₁] [CompactSpace A₂] [CompactSpace X] [T2Space X]
    [T2Space Y] {f₁ : A₁ → X} {f₂ : A₂ → X} {g₁ : B₁ → Y} {g₂ : B₂ → Y} {c₁ : F → A₁}
    {c₂ : F → A₂} {d₁ : F → B₁} {d₂ : F → B₂} (h₁ : A₁ ≃ₜ B₁) (h₂ : A₂ ≃ₜ B₂)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hfi₁ : Injective f₁) (hfi₂ : Injective f₂)
    (hfc : range f₁ ∪ range f₂ = univ)
    (hfm : ∀ a b, f₁ a = f₂ b ↔ ∃ y, a = c₁ y ∧ b = c₂ y)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hgi₁ : Injective g₁) (hgi₂ : Injective g₂)
    (hgc : range g₁ ∪ range g₂ = univ)
    (hgm : ∀ a b, g₁ a = g₂ b ↔ ∃ y, a = d₁ y ∧ b = d₂ y)
    (hc₁ : ∀ y, h₁ (c₁ y) = d₁ y) (hc₂ : ∀ y, h₂ (c₂ y) = d₂ y) :
    ∃ H : X ≃ₜ Y, (∀ a, H (f₁ a) = g₁ (h₁ a)) ∧ ∀ b, H (f₂ b) = g₂ (h₂ b) := by
  have hmeet : ∀ a b, g₁ (h₁ a) = g₂ (h₂ b) ↔ f₁ a = f₂ b := fun a b => by
    rw [hgm, hfm]
    exact exists_congr fun y => by
      rw [← hc₁, ← hc₂, h₁.injective.eq_iff, h₂.injective.eq_iff]
  let q : A₁ ⊕ A₂ → X := Sum.elim f₁ f₂
  let r : A₁ ⊕ A₂ → Y := Sum.elim (g₁ ∘ h₁) (g₂ ∘ h₂)
  have hqs : Surjective q := fun x => by
    rcases (hfc.symm ▸ mem_univ x : x ∈ range f₁ ∪ range f₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    exacts [⟨Sum.inl a, rfl⟩, ⟨Sum.inr b, rfl⟩]
  have hqr : ∀ s t, q s = q t ↔ r s = r t := by
    rintro (a | b) (a' | b')
    · exact hfi₁.eq_iff.trans (h₁.injective.eq_iff.symm.trans hgi₁.eq_iff.symm)
    · exact (hmeet a b').symm
    · exact eq_comm.trans ((hmeet a' b).symm.trans eq_comm)
    · exact hfi₂.eq_iff.trans (h₂.injective.eq_iff.symm.trans hgi₂.eq_iff.symm)
  have hqc : Continuous q := hf₁.sumElim hf₂
  let H₀ : X → Y := fun x => r (hqs x).choose
  have hH : ∀ s, H₀ (q s) = r s := fun s => (hqr _ _).1 (hqs (q s)).choose_spec
  have hH₀ : Continuous H₀ := by
    refine (hqc.isClosedMap.isQuotientMap hqc hqs).continuous_iff.2 ?_
    rw [show H₀ ∘ q = r from funext hH]
    exact (hg₁.comp h₁.continuous).sumElim (hg₂.comp h₂.continuous)
  have hb : Bijective H₀ := by
    refine ⟨fun x x' h => ?_, fun y => ?_⟩
    · obtain ⟨s, rfl⟩ := hqs x
      obtain ⟨t, rfl⟩ := hqs x'
      rw [hH, hH] at h
      exact (hqr s t).2 h
    · rcases (hgc.symm ▸ mem_univ y : y ∈ range g₁ ∪ range g₂) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · obtain ⟨a, rfl⟩ := h₁.surjective a
        exact ⟨q (Sum.inl a), hH _⟩
      · obtain ⟨b, rfl⟩ := h₂.surjective b
        exact ⟨q (Sum.inr b), hH _⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H₀ hb) hH₀,
    fun a => hH (Sum.inl a), fun b => hH (Sum.inr b)⟩

/-! ### Stacked segments -/

/-- The point `u / 2` of the segment. -/
def lowerHalf (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(u : ℝ) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩

/-- The point `(u + 1) / 2` of the segment. -/
def upperHalf (u : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨((u : ℝ) + 1) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩

/-- The first half of the segment starts at `0`. -/
@[simp] theorem lowerHalf_zero : lowerHalf 0 = 0 := Subtype.ext (by simp [lowerHalf])

/-- The second half of the segment ends at `1`. -/
@[simp] theorem upperHalf_one : upperHalf 1 = 1 := Subtype.ext (by norm_num [upperHalf])

/-- The two halves of the segment meet. -/
theorem lowerHalf_one : lowerHalf 1 = upperHalf 0 :=
  Subtype.ext (by norm_num [lowerHalf, upperHalf])

/-- The first half is placed continuously. -/
theorem continuous_lowerHalf : Continuous lowerHalf :=
  Continuous.subtype_mk (by fun_prop) _

/-- The second half is placed continuously. -/
theorem continuous_upperHalf : Continuous upperHalf :=
  Continuous.subtype_mk (by fun_prop) _

/-- The first half is placed injectively. -/
theorem injective_lowerHalf : Injective lowerHalf := fun u v h =>
  Subtype.ext (by have := congrArg Subtype.val h; simpa [lowerHalf] using this)

/-- The second half is placed injectively. -/
theorem injective_upperHalf : Injective upperHalf := fun u v h =>
  Subtype.ext (by have := congrArg Subtype.val h; simpa [upperHalf] using this)

/-- Two continuous injective maps of the segment, the first starting at `0`, the second ending at
`1` and starting where the first ends, cover the segment and meet in that one point only. -/
theorem range_union_and_meet {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (h₁ : Continuous k₁)
    (h₂ : Continuous k₂) (hi₁ : Injective k₁) (hi₂ : Injective k₂) (h0 : k₁ 0 = 0)
    (hm : k₁ 1 = k₂ 0) (h1 : k₂ 1 = 1) :
    range k₁ ∪ range k₂ = univ ∧
      ∀ a b, k₁ a = k₂ b ↔ ∃ _y : Unit, a = 1 ∧ b = 0 := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  refine ⟨eq_univ_of_forall fun v => ?_, fun a b => ⟨fun h => ⟨(), ?_⟩, ?_⟩⟩
  · rcases le_total v (k₁ 1) with hv | hv
    · exact .inl (intermediate_value_univ 0 1 h₁ ⟨h0.le.trans v.2.1, hv⟩)
    · exact .inr (intermediate_value_univ 0 1 h₂
        ⟨hm ▸ hv, (show v ≤ 1 from v.2.2).trans_eq h1.symm⟩)
  · have s₁ : StrictMono k₁ := h₁.strictMono_of_inj_boundedOrder (h0.le.trans (k₁ 1).2.1) hi₁
    have s₂ : StrictMono k₂ := h₂.strictMono_of_inj_boundedOrder
      ((show k₂ 0 ≤ 1 from (k₂ 0).2.2).trans_eq h1.symm) hi₂
    have ha : k₁ a ≤ k₁ 1 := s₁.monotone a.2.2
    have hb : k₂ 0 ≤ k₂ b := s₂.monotone b.2.1
    exact ⟨hi₁ (le_antisymm ha (hm ▸ h ▸ hb)), hi₂ (le_antisymm (hm ▸ h ▸ ha) hb)⟩
  · rintro ⟨-, rfl, rfl⟩
    exact hm

/-- Two identifications of two stacked segments with one differ by an increasing map. -/
theorem exists_segment_map {k₁ k₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (h₁ : Continuous k₁)
    (h₂ : Continuous k₂) (hi₁ : Injective k₁) (hi₂ : Injective k₂) (h0 : k₁ 0 = 0)
    (hm : k₁ 1 = k₂ 0) (h1 : k₂ 1 = 1) :
    ∃ φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, Continuous φ ∧ StrictMono φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      (∀ u, φ (k₁ u) = lowerHalf u) ∧ ∀ u, φ (k₂ u) = upperHalf u := by
  obtain ⟨hc, hmeet⟩ := range_union_and_meet h₁ h₂ hi₁ hi₂ h0 hm h1
  obtain ⟨hc', hmeet'⟩ := range_union_and_meet continuous_lowerHalf continuous_upperHalf
    injective_lowerHalf injective_upperHalf lowerHalf_zero lowerHalf_one upperHalf_one
  obtain ⟨H, hl, hu⟩ := exists_homeomorph_paste (Homeomorph.refl _) (Homeomorph.refl _)
    (c₁ := fun _ : Unit => 1) (c₂ := fun _ => 0) (d₁ := fun _ => 1) (d₂ := fun _ => 0) h₁ h₂ hi₁
    hi₂ hc hmeet continuous_lowerHalf continuous_upperHalf injective_lowerHalf injective_upperHalf
    hc' hmeet' (fun _ => rfl) fun _ => rfl
  have H0 : H 0 = 0 := (congrArg H h0.symm).trans ((hl 0).trans lowerHalf_zero)
  have H1 : H 1 = 1 := (congrArg H h1.symm).trans ((hu 1).trans upperHalf_one)
  exact ⟨H, H.continuous, H.continuous.strictMono_of_inj_boundedOrder
    (H0.le.trans (H 1).2.1) H.injective, H0, H1, hl, hu⟩

/-- Two stacked arcs are placed in the arc which they form by continuous injective maps of the
segment. -/
theorem stacking_maps {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {f f₁ f₂ : Icc (0 : ℝ) 1 → Z} {κ₁ κ₂ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hf : Continuous f)
    (hfi : Injective f) (hf₁ : Continuous f₁) (hfi₁ : Injective f₁) (hf₂ : Continuous f₂)
    (hfi₂ : Injective f₂) (hκ₁ : ∀ u, f (κ₁ u) = f₁ u) (hκ₂ : ∀ u, f (κ₂ u) = f₂ u)
    (h0 : f₁ 0 = f 0) (hm : f₁ 1 = f₂ 0) (h1 : f₂ 1 = f 1) :
    Continuous κ₁ ∧ Continuous κ₂ ∧ Injective κ₁ ∧ Injective κ₂ ∧ κ₁ 0 = 0 ∧ κ₁ 1 = κ₂ 0 ∧
      κ₂ 1 = 1 := by
  have hemb := (hf.isClosedEmbedding hfi).isInducing
  exact ⟨hemb.continuous_iff.2 (hf₁.congr fun u => (hκ₁ u).symm),
    hemb.continuous_iff.2 (hf₂.congr fun u => (hκ₂ u).symm),
    fun u v h => hfi₁ (by rw [← hκ₁, ← hκ₁, h]), fun u v h => hfi₂ (by rw [← hκ₂, ← hκ₂, h]),
    hfi (by rw [hκ₁, h0]), hfi (by rw [hκ₁, hκ₂, hm]), hfi (by rw [hκ₂, h1])⟩

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

section Sides

variable {S T : BordismB M N} (W : TwoBordism S T)

/-- The side over `M` of a bordism, as a map of `[0, 1] × M`, is continuous. -/
theorem continuous_shapeOf_inSide : Continuous (shapeOf W).inSide :=
  W.forget.continuous_inCollar.comp
    ((Continuous.prodMk_right _).comp (cylinderDiffeomorph M).symm.toHomeomorph.continuous)

/-- The side over `N` of a bordism, as a map of `[0, 1] × N`, is continuous. -/
theorem continuous_shapeOf_outSide : Continuous (shapeOf W).outSide :=
  W.forget.continuous_outCollar.comp
    ((Continuous.prodMk_right _).comp (cylinderDiffeomorph N).symm.toHomeomorph.continuous)

/-- The side over `M` of a bordism is injective. -/
theorem injective_shapeOf_inSide : Injective (shapeOf W).inSide := fun _ _ h =>
  (cylinderDiffeomorph M).symm.injective (Prod.mk.inj (W.injective_inCollar h)).2

/-- The side over `N` of a bordism is injective. -/
theorem injective_shapeOf_outSide : Injective (shapeOf W).outSide := fun _ _ h =>
  (cylinderDiffeomorph N).symm.injective (Prod.mk.inj (W.injective_outCollar h)).2

/-- The side over `M` starts at the end of the source. -/
theorem shapeOf_inSide_zero (x : M.carrier) :
    (shapeOf W).inSide (0, x) = (shapeOf W).src (S.inCollar (halfLineMk 0, x)) := by
  refine Eq.trans (congrArg (fun c => W.inCollar (halfLineMk 0, c))
    ((cylinderDiffeomorph M).injective ?_)) (W.forget.sourceCollar_inCollar_zero x).symm
  exact ((cylinderDiffeomorph M).apply_symm_apply _).trans
    (BordismB.cylinderDiffeomorph_inCollar_zero x).symm

/-- The side over `M` ends at the end of the target. -/
theorem shapeOf_inSide_one (x : M.carrier) :
    (shapeOf W).inSide (1, x) = (shapeOf W).tgt (T.inCollar (halfLineMk 0, x)) := by
  refine Eq.trans (congrArg (fun c => W.inCollar (halfLineMk 0, c))
    ((cylinderDiffeomorph M).injective ?_)) (W.forget.targetCollar_inCollar_zero x).symm
  exact ((cylinderDiffeomorph M).apply_symm_apply _).trans
    (BordismB.cylinderDiffeomorph_outCollar_zero x).symm

/-- The side over `N` starts at the end of the source. -/
theorem shapeOf_outSide_zero (y : N.carrier) :
    (shapeOf W).outSide (0, y) = (shapeOf W).src (S.outCollar (halfLineMk 0, y)) := by
  refine Eq.trans (congrArg (fun c => W.outCollar (halfLineMk 0, c))
    ((cylinderDiffeomorph N).injective ?_)) (W.forget.sourceCollar_outCollar_zero y).symm
  exact ((cylinderDiffeomorph N).apply_symm_apply _).trans
    (BordismB.cylinderDiffeomorph_inCollar_zero y).symm

/-- The side over `N` ends at the end of the target. -/
theorem shapeOf_outSide_one (y : N.carrier) :
    (shapeOf W).outSide (1, y) = (shapeOf W).tgt (T.outCollar (halfLineMk 0, y)) := by
  refine Eq.trans (congrArg (fun c => W.outCollar (halfLineMk 0, c))
    ((cylinderDiffeomorph N).injective ?_)) (W.forget.targetCollar_outCollar_zero y).symm
  exact ((cylinderDiffeomorph N).apply_symm_apply _).trans
    (BordismB.cylinderDiffeomorph_outCollar_zero y).symm

end Sides

section Vertical

variable {S T U : BordismB M N}

/-- The shape `Q` with the source read through `f`. -/
def CellShape.relabelSrc {R : BordismB M N} (Q : CellShape S T) (f : R.carrier → S.carrier) :
    CellShape R T where
  carrier := Q.carrier
  src := Q.src ∘ f
  tgt := Q.tgt
  inSide := Q.inSide
  outSide := Q.outSide

/-- The shape `Q` with the target read through `f`. -/
def CellShape.relabelTgt (Q : CellShape S T) (f : U.carrier → T.carrier) : CellShape S U where
  carrier := Q.carrier
  src := Q.src
  tgt := Q.tgt ∘ f
  inSide := Q.inSide
  outSide := Q.outSide

/-- A class followed by the mapping cylinder of `q` has the same shape with the target read
through the inverse of `q`. -/
theorem HasShape.vcomp_ofDiffeo {a : Class S T} {Q : CellShape S T} (ha : HasShape a Q)
    (q : CollarDiffeo T U) : HasShape (Class.vcomp a (Class.ofDiffeo q)) (Q.relabelTgt q.symm) := by
  obtain ⟨W, rfl, h, h₁, h₂, h₃, h₄⟩ := ha
  exact ⟨W.relabelTarget q.toDiffeomorph q.preserves q.inCollar q.outCollar,
    Class.mk_relabelTarget W q, h, h₁, fun u => h₂ (q.symm u), h₃, h₄⟩

/-- The mapping cylinder of `p` followed by a class has the shape of the class with the source
read through `p`. -/
theorem HasShape.ofDiffeo_vcomp {b : Class T U} {Q : CellShape T U} (hb : HasShape b Q)
    (p : CollarDiffeo S T) : HasShape (Class.vcomp (Class.ofDiffeo p) b) (Q.relabelSrc p) := by
  obtain ⟨W, rfl, h, h₁, h₂, h₃, h₄⟩ := hb
  exact ⟨W.relabelSource p.toDiffeomorph p.preserves p.inCollar p.outCollar,
    Class.mk_relabelSource W p, h, fun s => h₁ (p s), h₂, h₃, h₄⟩

/-- **Vertical gluing of shapes.**  The space `Q` is a shape of the vertical composite of `a` and
`b` when shapes of `a` and `b` cover it by continuous injective maps which meet exactly in the
common face, the sides stacked with the seam at `1 / 2`. -/
theorem HasShape.vcomp {a : Class S T} {b : Class T U} {Q₁ : CellShape S T} {Q₂ : CellShape T U}
    (ha : HasShape a Q₁) (hb : HasShape b Q₂) (Q : CellShape S U) [T2Space Q.carrier]
    (j₁ : Q₁.carrier → Q.carrier) (j₂ : Q₂.carrier → Q.carrier)
    (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hji₁ : Injective j₁) (hji₂ : Injective j₂)
    (hcover : range j₁ ∪ range j₂ = univ)
    (hmeet : ∀ x y, j₁ x = j₂ y ↔ ∃ t, x = Q₁.tgt t ∧ y = Q₂.src t)
    (hsrc : ∀ p, Q.src p = j₁ (Q₁.src p)) (htgt : ∀ q, Q.tgt q = j₂ (Q₂.tgt q))
    (hin₁ : ∀ u x, Q.inSide (lowerHalf u, x) = j₁ (Q₁.inSide (u, x)))
    (hin₂ : ∀ u x, Q.inSide (upperHalf u, x) = j₂ (Q₂.inSide (u, x)))
    (hout₁ : ∀ u y, Q.outSide (lowerHalf u, y) = j₁ (Q₁.outSide (u, y)))
    (hout₂ : ∀ u y, Q.outSide (upperHalf u, y) = j₂ (Q₂.outSide (u, y))) :
    HasShape (Class.vcomp a b) Q := by
  obtain ⟨W₁, rfl, h₁, hs₁, ht₁, hi₁, ho₁⟩ := ha
  obtain ⟨W₂, rfl, h₂, hs₂, ht₂, hi₂, ho₂⟩ := hb
  obtain ⟨X, i₁, i₂, hX⟩ := exists_isVerticalGluing W₁ W₂
  refine ⟨X, Class.IsVComp.eq_vcomp ⟨W₁, W₂, X, i₁, i₂, rfl, rfl, rfl, hX⟩, ?_⟩
  obtain ⟨⟨⟨hc₁, hc₂⟩, ⟨hii₁, hii₂⟩, ⟨hcov, him⟩, -⟩, ⟨εs, hεs, hXs⟩, ⟨εt, hεt, hXt⟩,
    κ₁, κ₂, ε, hε, hM, hN⟩ := hX
  have h0lt : ∀ {r : ℝ}, 0 < r → (halfLineMk 0).1 0 < r := fun {r} hr => by
    show halfLineCoord (halfLineMk 0) < r
    rwa [halfLineCoord_mk_of_nonneg le_rfl]
  have eS : ∀ p, i₁ ((shapeOf W₁).src p) = (shapeOf X).src p := fun p => hXs (_, p) (h0lt hεs)
  have eT : ∀ q, i₂ ((shapeOf W₂).tgt q) = (shapeOf X).tgt q := fun q => hXt (_, q) (h0lt hεt)
  have eM : ∀ t, i₁ ((shapeOf W₁).tgt t) = i₂ ((shapeOf W₂).src t) := fun t =>
    (him _ _).2 ⟨t, rfl, rfl⟩
  obtain ⟨H, hH₁, hH₂⟩ := exists_homeomorph_paste (A₁ := W₁.carrier) (A₂ := W₂.carrier)
    (X := X.carrier) (Y := Q.carrier) (c₁ := (shapeOf W₁).tgt) (c₂ := (shapeOf W₂).src)
    (d₁ := Q₁.tgt) (d₂ := Q₂.src) h₁ h₂
    hc₁ hc₂ hii₁ hii₂ hcov him hj₁ hj₂ hji₁ hji₂ hcover hmeet ht₁ hs₂
  suffices h : ∃ φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, Continuous φ ∧ StrictMono φ ∧ φ 0 = 0 ∧
      φ 1 = 1 ∧ (∀ u x, H ((shapeOf X).inSide (u, x)) = Q.inSide (φ u, x)) ∧
      ∀ u y, H ((shapeOf X).outSide (u, y)) = Q.outSide (φ u, y) by
    obtain ⟨φ, hφ, hmono, h0, h1, hi, ho⟩ := h
    refine IsShapeOf.of_reparam hφ hmono h0 h1 H (fun p => ?_) (fun q => ?_) hi ho
      (isShapeOf_shapeOf X)
    · exact ((congrArg H (eS p).symm).trans (hH₁ _)).trans
        ((congrArg j₁ (hs₁ p)).trans (hsrc p).symm)
    · exact ((congrArg H (eT q).symm).trans (hH₂ _)).trans
        ((congrArg j₂ (ht₂ q)).trans (htgt q).symm)
  rcases isEmpty_or_nonempty (M.carrier ⊕ N.carrier) with he | hne
  · exact ⟨id, continuous_id, strictMono_id, rfl, rfl, fun _ x => (IsEmpty.false (α := M.carrier ⊕
      N.carrier) (Sum.inl x)).elim, fun _ y => (IsEmpty.false (α := M.carrier ⊕ N.carrier)
      (Sum.inr y)).elim⟩
  have iM : ∀ u x, i₁ ((shapeOf W₁).inSide (u, x)) = (shapeOf X).inSide (κ₁ u, x) ∧
      i₂ ((shapeOf W₂).inSide (u, x)) = (shapeOf X).inSide (κ₂ u, x) := fun u x =>
    hM _ u x (h0lt hε)
  have iN : ∀ u y, i₁ ((shapeOf W₁).outSide (u, y)) = (shapeOf X).outSide (κ₁ u, y) ∧
      i₂ ((shapeOf W₂).outSide (u, y)) = (shapeOf X).outSide (κ₂ u, y) := fun u y =>
    hN _ u y (h0lt hε)
  have hκ : Continuous κ₁ ∧ Continuous κ₂ ∧ Injective κ₁ ∧ Injective κ₂ ∧ κ₁ 0 = 0 ∧
      κ₁ 1 = κ₂ 0 ∧ κ₂ 1 = 1 := by
    obtain ⟨z⟩ := hne
    rcases z with x | y
    · refine stacking_maps (Z := X.carrier) (f := fun u => (shapeOf X).inSide (u, x))
        (f₁ := fun u => i₁ ((shapeOf W₁).inSide (u, x)))
        (f₂ := fun u => i₂ ((shapeOf W₂).inSide (u, x)))
        ((continuous_shapeOf_inSide X).comp (Continuous.prodMk_left x))
        (fun u v h => (Prod.mk.inj (injective_shapeOf_inSide X h)).1)
        (hc₁.comp ((continuous_shapeOf_inSide W₁).comp (Continuous.prodMk_left x)))
        (fun u v h => (Prod.mk.inj (injective_shapeOf_inSide W₁ (hii₁ h))).1)
        (hc₂.comp ((continuous_shapeOf_inSide W₂).comp (Continuous.prodMk_left x)))
        (fun u v h => (Prod.mk.inj (injective_shapeOf_inSide W₂ (hii₂ h))).1)
        (fun u => (iM u x).1.symm) (fun u => (iM u x).2.symm) ?_ ?_ ?_
      · show i₁ ((shapeOf W₁).inSide (0, x)) = (shapeOf X).inSide (0, x)
        rw [shapeOf_inSide_zero, shapeOf_inSide_zero, eS]
      · show i₁ ((shapeOf W₁).inSide (1, x)) = i₂ ((shapeOf W₂).inSide (0, x))
        rw [shapeOf_inSide_one, shapeOf_inSide_zero, eM]
      · show i₂ ((shapeOf W₂).inSide (1, x)) = (shapeOf X).inSide (1, x)
        rw [shapeOf_inSide_one, shapeOf_inSide_one, eT]
    · refine stacking_maps (Z := X.carrier) (f := fun u => (shapeOf X).outSide (u, y))
        (f₁ := fun u => i₁ ((shapeOf W₁).outSide (u, y)))
        (f₂ := fun u => i₂ ((shapeOf W₂).outSide (u, y)))
        ((continuous_shapeOf_outSide X).comp (Continuous.prodMk_left y))
        (fun u v h => (Prod.mk.inj (injective_shapeOf_outSide X h)).1)
        (hc₁.comp ((continuous_shapeOf_outSide W₁).comp (Continuous.prodMk_left y)))
        (fun u v h => (Prod.mk.inj (injective_shapeOf_outSide W₁ (hii₁ h))).1)
        (hc₂.comp ((continuous_shapeOf_outSide W₂).comp (Continuous.prodMk_left y)))
        (fun u v h => (Prod.mk.inj (injective_shapeOf_outSide W₂ (hii₂ h))).1)
        (fun u => (iN u y).1.symm) (fun u => (iN u y).2.symm) ?_ ?_ ?_
      · show i₁ ((shapeOf W₁).outSide (0, y)) = (shapeOf X).outSide (0, y)
        rw [shapeOf_outSide_zero, shapeOf_outSide_zero, eS]
      · show i₁ ((shapeOf W₁).outSide (1, y)) = i₂ ((shapeOf W₂).outSide (0, y))
        rw [shapeOf_outSide_one, shapeOf_outSide_zero, eM]
      · show i₂ ((shapeOf W₂).outSide (1, y)) = (shapeOf X).outSide (1, y)
        rw [shapeOf_outSide_one, shapeOf_outSide_one, eT]
  obtain ⟨k₁c, k₂c, k₁i, k₂i, k0, km, k1⟩ := hκ
  obtain ⟨φ, hφ, hmono, hφ0, hφ1, hl, hu⟩ := exists_segment_map k₁c k₂c k₁i k₂i k0 km k1
  refine ⟨φ, hφ, hmono, hφ0, hφ1, fun v x => ?_, fun v y => ?_⟩
  · rcases ((range_union_and_meet k₁c k₂c k₁i k₂i k0 km k1).1.symm ▸ mem_univ v :
      v ∈ range κ₁ ∪ range κ₂) with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ((congrArg H (iM u x).1.symm).trans (hH₁ _)).trans
        ((congrArg j₁ (hi₁ (u, x))).trans ((hin₁ u x).symm.trans
          (congrArg (fun w => Q.inSide (w, x)) (hl u).symm)))
    · exact ((congrArg H (iM u x).2.symm).trans (hH₂ _)).trans
        ((congrArg j₂ (hi₂ (u, x))).trans ((hin₂ u x).symm.trans
          (congrArg (fun w => Q.inSide (w, x)) (hu u).symm)))
  · rcases ((range_union_and_meet k₁c k₂c k₁i k₂i k0 km k1).1.symm ▸ mem_univ v :
      v ∈ range κ₁ ∪ range κ₂) with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ((congrArg H (iN u y).1.symm).trans (hH₁ _)).trans
        ((congrArg j₁ (ho₁ (u, y))).trans ((hout₁ u y).symm.trans
          (congrArg (fun w => Q.outSide (w, y)) (hl u).symm)))
    · exact ((congrArg H (iN u y).2.symm).trans (hH₂ _)).trans
        ((congrArg j₂ (ho₂ (u, y))).trans ((hout₂ u y).symm.trans
          (congrArg (fun w => Q.outSide (w, y)) (hu u).symm)))

end Vertical

section Horizontal

variable {S T : BordismB M N} {S' T' : BordismB N P}

/-- **Horizontal gluing of shapes.**  For presentations `a₁, a₂` and `b₁, b₂` of `A` and `B` as
gluings, the space `Q` is a shape of the horizontal composite when shapes of the two classes
cover it by continuous injective maps which meet exactly in the common side, at equal parameters
of the segment. -/
theorem HasShape.hcomp {A B : BordismB M P} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂) {a : Class S T} {b : Class S' T'}
    {Q₁ : CellShape S T} {Q₂ : CellShape S' T'} (ha : HasShape a Q₁) (hb : HasShape b Q₂)
    (Q : CellShape A B) [T2Space Q.carrier]
    (j₁ : Q₁.carrier → Q.carrier) (j₂ : Q₂.carrier → Q.carrier)
    (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hji₁ : Injective j₁) (hji₂ : Injective j₂)
    (hcover : range j₁ ∪ range j₂ = univ)
    (hmeet : ∀ x y, j₁ x = j₂ y ↔ ∃ c, x = Q₁.outSide c ∧ y = Q₂.inSide c)
    (hsrc₁ : ∀ p, Q.src (a₁ p) = j₁ (Q₁.src p)) (hsrc₂ : ∀ p, Q.src (a₂ p) = j₂ (Q₂.src p))
    (htgt₁ : ∀ q, Q.tgt (b₁ q) = j₁ (Q₁.tgt q)) (htgt₂ : ∀ q, Q.tgt (b₂ q) = j₂ (Q₂.tgt q))
    (hin : ∀ c, Q.inSide c = j₁ (Q₁.inSide c)) (hout : ∀ c, Q.outSide c = j₂ (Q₂.outSide c)) :
    HasShape (Class.hcomp hA hB a b) Q := by
  obtain ⟨W₁, rfl, h₁, hs₁, ht₁, hi₁, ho₁⟩ := ha
  obtain ⟨W₂, rfl, h₂, hs₂, ht₂, hi₂, ho₂⟩ := hb
  obtain ⟨X, i₁, i₂, hX⟩ := exists_isHorizontalGluing hA hB W₁ W₂
  refine ⟨X, Class.IsHComp.eq_hcomp ⟨W₁, W₂, X, i₁, i₂, rfl, rfl, rfl, hX⟩ hA hB, ?_⟩
  obtain ⟨-, -, ⟨⟨hc₁, hc₂⟩, ⟨hii₁, hii₂⟩, ⟨hcov, him⟩, -⟩, ⟨εi, hεi, hXi⟩, ⟨εo, hεo, hXo⟩,
    ⟨εs, hεs, hXs⟩, εt, hεt, hXt⟩ := hX
  have h0lt : ∀ {r : ℝ}, 0 < r → (halfLineMk 0).1 0 < r := fun {r} hr => by
    show halfLineCoord (halfLineMk 0) < r
    rwa [halfLineCoord_mk_of_nonneg le_rfl]
  obtain ⟨H, hH₁, hH₂⟩ := exists_homeomorph_paste (X := X.carrier) (Y := Q.carrier)
    (c₁ := fun c => W₁.outCollar (halfLineMk 0, c)) (c₂ := fun c => W₂.inCollar (halfLineMk 0, c))
    (d₁ := fun c => Q₁.outSide (cylinderDiffeomorph N c))
    (d₂ := fun c => Q₂.inSide (cylinderDiffeomorph N c)) h₁ h₂ hc₁ hc₂ hii₁ hii₂ hcov him hj₁ hj₂
    hji₁ hji₂ hcover (fun x y => by
      rw [hmeet]
      refine ⟨fun ⟨c, hc⟩ => ⟨(cylinderDiffeomorph N).symm c, ?_⟩,
        fun ⟨c, hc⟩ => ⟨cylinderDiffeomorph N c, hc⟩⟩
      exact ⟨hc.1.trans (congrArg Q₁.outSide ((cylinderDiffeomorph N).apply_symm_apply c).symm),
        hc.2.trans (congrArg Q₂.inSide ((cylinderDiffeomorph N).apply_symm_apply c).symm)⟩)
    (fun c => by
      have := ho₁ (cylinderDiffeomorph N c)
      rwa [Diffeomorph.symm_apply_apply] at this)
    (fun c => by
      have := hi₂ (cylinderDiffeomorph N c)
      rwa [Diffeomorph.symm_apply_apply] at this)
  refine ⟨H, fun p => ?_, fun q => ?_, fun c => ?_, fun c => ?_⟩
  · rcases (hA.range_union.symm ▸ mem_univ p : p ∈ range a₁ ∪ range a₂) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [← (hXs _ (h0lt hεs)).1 p, hH₁, hs₁, hsrc₁]
    · rw [← (hXs _ (h0lt hεs)).2 p, hH₂, hs₂, hsrc₂]
  · rcases (hB.range_union.symm ▸ mem_univ q : q ∈ range b₁ ∪ range b₂) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [← (hXt _ (h0lt hεt)).1 q, hH₁, ht₁, htgt₁]
    · rw [← (hXt _ (h0lt hεt)).2 q, hH₂, ht₂, htgt₂]
  · rw [← hXi _ (h0lt hεi), hH₁, hi₁, hin]
  · rw [← hXo _ (h0lt hεo), hH₂, ho₂, hout]

/-- **Shapes of horizontal composites in the bordism bicategory**, for the gluings which it
uses. -/
theorem HasShape.hglue {a : Class S T} {b : Class S' T'}
    {Q₁ : CellShape S T} {Q₂ : CellShape S' T'} (ha : HasShape a Q₁) (hb : HasShape b Q₂)
    (Q : CellShape (glue S S') (glue T T')) [T2Space Q.carrier]
    (j₁ : Q₁.carrier → Q.carrier) (j₂ : Q₂.carrier → Q.carrier)
    (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hji₁ : Injective j₁) (hji₂ : Injective j₂)
    (hcover : range j₁ ∪ range j₂ = univ)
    (hmeet : ∀ x y, j₁ x = j₂ y ↔ ∃ c, x = Q₁.outSide c ∧ y = Q₂.inSide c)
    (hsrc₁ : ∀ p, Q.src (glueL S S' p) = j₁ (Q₁.src p))
    (hsrc₂ : ∀ p, Q.src (glueR S S' p) = j₂ (Q₂.src p))
    (htgt₁ : ∀ q, Q.tgt (glueL T T' q) = j₁ (Q₁.tgt q))
    (htgt₂ : ∀ q, Q.tgt (glueR T T' q) = j₂ (Q₂.tgt q))
    (hin : ∀ c, Q.inSide c = j₁ (Q₁.inSide c)) (hout : ∀ c, Q.outSide c = j₂ (Q₂.outSide c)) :
    HasShape (Class.hglue a b) Q :=
  ha.hcomp (isGluing_glueL_glueR S S') (isGluing_glueL_glueR T T') hb Q j₁ j₂ hj₁ hj₂ hji₁ hji₂
    hcover hmeet hsrc₁ hsrc₂ htgt₁ htgt₂ hin hout

end Horizontal

end BordismPresentation.Model
