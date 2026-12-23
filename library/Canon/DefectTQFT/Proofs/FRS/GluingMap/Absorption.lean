/-
A cobordism to a cut surface absorbs the cobordism back.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure
import Canon.Lemmas.Bordism.GluingDesc
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit
import Canon.Lemmas.FurtherTheory.FRSGluing.Absorption
import Canon.Lemmas.FurtherTheory.FRSGluing.CobordismMap

/-!
# A cobordism to a cut surface absorbs the cobordism back

The cobordism back from a cut surface is the cylinder over it with the hemispheres identified in
pairs on top.  A cobordism `A` to the cut surface is diffeomorphic to its gluing with the cylinder,
which is mapped onto the gluing of `A` with the cobordism back.

## Main definitions

* `FurtherTheory.FRSGluing.pushCylinder`: the map of the gluing with the cylinder.

## Main results

* `FurtherTheory.FRSGluing.CutPieces.IsCobordism.exists_absorption`.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set Function
open DefectTQFT.FRS (pole)
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

section

variable {F G : ClosedOrientedManifold 2} {W Y : BordismB F G} {i₁ : W.carrier → Y.carrier}
  {i₂ : (BordismB.cylinder G).carrier → Y.carrier}
  (hi : BordismB.IsGluing W (BordismB.cylinder G) Y i₁ i₂) {Z : Type} {j₁ : W.carrier → Z}
  {q : Icc (0 : ℝ) 1 × G.carrier → Z}

/-- A gluing with a cylinder mapped to a space, by `j₁` and on the cylinder by `q`. -/
def pushCylinder (j₁ : W.carrier → Z) (q : Icc (0 : ℝ) 1 × G.carrier → Z) : Y.carrier → Z :=
  hi.desc j₁ (q ∘ cylinderDiffeomorph G)

theorem pushCylinder_left (w : W.carrier) : pushCylinder hi j₁ q (i₁ w) = j₁ w :=
  hi.desc_left _ _ w

include hi

/-- The end is the top of the cylinder. -/
theorem right_top (y : G.carrier) : i₂ ((cylinderDiffeomorph G).symm
    (⟨1, right_mem_Icc.2 zero_le_one⟩, y)) = Y.outEnd y := by
  refine Eq.trans (congrArg i₂ ?_) (hi.outCollar_zero y)
  rw [← cylinderDiffeomorph_outCollar_zero, Diffeomorph.symm_apply_apply]

/-- Every point lies in the cobordism or in the cylinder. -/
theorem exists_eq_left_or_right (x : Y.carrier) : (∃ w, x = i₁ w) ∨
    ∃ a, x = i₂ ((cylinderDiffeomorph G).symm a) := by
  rcases hi.exists_eq x with ⟨w, rfl⟩ | ⟨z, rfl⟩
  · exact Or.inl ⟨w, rfl⟩
  · exact Or.inr ⟨_, congrArg i₂ ((cylinderDiffeomorph G).symm_apply_apply z).symm⟩

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}

namespace CutPieces.IsCobordism

variable {K : CutPieces (M := E.surface) f ε Γ.surface} {N : DecoratedCobordism Γ E}
  {proj : Icc (0 : ℝ) 1 × Γ.surface.carrier → N.toBordismB.carrier} (h : K.IsCobordism N proj)
  {W Y : BordismB R.surface Γ.surface} {X : BordismB R.surface E.surface}
  {i₁ : W.carrier → Y.carrier} {i₂ : (BordismB.cylinder Γ.surface).carrier → Y.carrier}
  (hi : BordismB.IsGluing W (BordismB.cylinder Γ.surface) Y i₁ i₂)
  {j₁ : W.carrier → X.carrier} {j₂ : N.toBordismB.carrier → X.carrier}
  (hj : BordismB.IsGluing W N.toBordismB X j₁ j₂)
include h

/-- The incoming end is the bottom of the cylinder. -/
theorem proj_zero (y : Γ.surface.carrier) :
    proj (⟨0, left_mem_Icc.2 zero_le_one⟩, y) = N.toBordismB.inEnd y := by
  rw [show N.toBordismB.inEnd y = N.toBordismB.inCollar (halfLineMk 0, y) from rfl, ← h.bottom]
  simp [cylinderInCollar, collarProfile_zero]

/-- Above the bottom the incoming end is not met. -/
theorem notMem_inSeam {t : Icc (0 : ℝ) 1} (ht : 0 < (t : ℝ)) {y : Γ.surface.carrier} :
    proj (t, y) ∉ N.toBordismB.inCollar '' {p | p.1.1 0 = 0} := fun ht' => by
  obtain ⟨y', hy'⟩ := (IsGluing.mem_inSeam_iff _ _).1 ht'
  have e := h.eq_of_lt_one (by norm_num) ((h.proj_zero y').trans hy'.symm)
  exact ht.ne (congrArg (fun a : Icc (0 : ℝ) 1 × Γ.surface.carrier => (a.1 : ℝ)) e)

include hj

/-- The two maps agree on the seam. -/
theorem apply_seam (y : Γ.surface.carrier) : j₁ (W.outCollar (halfLineMk 0, y)) =
    ((j₂ ∘ proj) ∘ cylinderDiffeomorph Γ.surface)
      ((BordismB.cylinder Γ.surface).inCollar (halfLineMk 0, y)) :=
  (hj.eq_iff _ _).2 ⟨y, rfl, h.bottom _⟩

theorem pushCylinder_right (a : Icc (0 : ℝ) 1 × Γ.surface.carrier) :
    pushCylinder hi j₁ (j₂ ∘ proj) (i₂ ((cylinderDiffeomorph Γ.surface).symm a)) = j₂ (proj a) :=
  (hi.desc_right (h.apply_seam hj) _).trans
    (congrArg (j₂ ∘ proj) ((cylinderDiffeomorph Γ.surface).apply_symm_apply a))

/-- The bicollars correspond. -/
theorem pushCylinder_comp_bicollar : pushCylinder hi j₁ (j₂ ∘ proj) ∘
    bicollar W (BordismB.cylinder Γ.surface) i₁ i₂ = bicollar W N.toBordismB j₁ j₂ := by
  funext p
  refine (hi.desc_bicollar (h.apply_seam hj) p).trans ?_
  unfold bicollar
  split_ifs
  · rfl
  · exact congrArg j₂ (h.bottom _)

theorem continuous_pushCylinder : Continuous (pushCylinder hi j₁ (j₂ ∘ proj)) :=
  hi.continuous_desc (h.apply_seam hj) hj.continuous_left
    ((hj.continuous_right.comp h.continuous).comp (cylinderDiffeomorph Γ.surface).continuous)

theorem surjective_pushCylinder : Surjective (pushCylinder hi j₁ (j₂ ∘ proj)) := by
  intro x
  rcases hj.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact ⟨_, pushCylinder_left hi w⟩
  · obtain ⟨a, rfl⟩ := h.surjective w
    exact ⟨_, h.pushCylinder_right hi hj a⟩

theorem pushCylinder_outEnd (y : Γ.surface.carrier) : pushCylinder hi j₁ (j₂ ∘ proj) (Y.outEnd y) =
    j₂ (proj (⟨1, right_mem_Icc.2 zero_le_one⟩, y)) := by
  rw [← right_top hi, h.pushCylinder_right hi hj]

/-- **Just the hemispheres on the end are identified in pairs.** -/
theorem pushCylinder_eq_iff (a b : Y.carrier) :
    pushCylinder hi j₁ (j₂ ∘ proj) a = pushCylinder hi j₁ (j₂ ∘ proj) b ↔
      a = b ∨ ∃ i u, 0 ≤ height u ∧
        ((a = Y.outEnd (K.cap i true u) ∧ b = Y.outEnd (K.cap i false (mirror u))) ∨
          (b = Y.outEnd (K.cap i true u) ∧ a = Y.outEnd (K.cap i false (mirror u)))) := by
  have cross : ∀ w c, j₁ w = j₂ (proj c) → i₁ w = i₂ ((cylinderDiffeomorph Γ.surface).symm c) := by
    intro w c e
    obtain ⟨y, rfl, hy⟩ := (hj.eq_iff _ _).1 e
    have hc : (⟨0, left_mem_Icc.2 zero_le_one⟩, y) = c :=
      h.eq_of_lt_one (by norm_num) ((h.proj_zero y).trans hy.symm)
    refine (hi.eq_iff _ _).2 ⟨y, rfl, ?_⟩
    rw [← hc, ← cylinderDiffeomorph_inCollar_zero, Diffeomorph.symm_apply_apply]
  constructor
  · intro e
    rcases exists_eq_left_or_right hi a with ⟨w, rfl⟩ | ⟨c, rfl⟩ <;>
      rcases exists_eq_left_or_right hi b with ⟨w', rfl⟩ | ⟨c', rfl⟩
    · rw [pushCylinder_left, pushCylinder_left] at e
      exact Or.inl (congrArg i₁ (hj.injective_left e))
    · rw [pushCylinder_left, h.pushCylinder_right hi hj] at e
      exact Or.inl (cross w c' e)
    · rw [pushCylinder_left, h.pushCylinder_right hi hj] at e
      exact Or.inl (cross w' c e.symm).symm
    · rw [h.pushCylinder_right hi hj, h.pushCylinder_right hi hj] at e
      rcases (h.eq_iff c c').1 (hj.injective_right e) with rfl | ⟨h1, h2, i, u, hu, hcap⟩
      · exact Or.inl rfl
      · have hend : ∀ {c : Icc (0 : ℝ) 1 × Γ.surface.carrier} {y}, (c.1 : ℝ) = 1 → c.2 = y →
            i₂ ((cylinderDiffeomorph Γ.surface).symm c) = Y.outEnd y := by
          rintro ⟨t, y⟩ _ ht rfl
          obtain rfl : t = ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext ht
          exact right_top hi y
        exact Or.inr ⟨i, u, hu, hcap.imp (fun hc => ⟨hend h1 hc.1, hend h2 hc.2⟩)
          fun hc => ⟨hend h2 hc.1, hend h1 hc.2⟩⟩
  · rintro (rfl | ⟨i, u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · rw [h.pushCylinder_outEnd hi hj, h.pushCylinder_outEnd hi hj]
      exact congrArg j₂ ((h.eq_iff _ _).2 (Or.inr ⟨rfl, rfl, i, u, hu, Or.inl ⟨rfl, rfl⟩⟩))
    · rw [h.pushCylinder_outEnd hi hj, h.pushCylinder_outEnd hi hj]
      exact congrArg j₂ ((h.eq_iff _ _).2 (Or.inr ⟨rfl, rfl, i, u, hu, Or.inr ⟨rfl, rfl⟩⟩))

theorem isLocalDiffeomorphAt_pushCylinder_left (w : W.carrier) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (pushCylinder hi j₁ (j₂ ∘ proj)) (i₁ w) := by
  by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff W w).1 hw
    rw [← hi.bicollar_zero y]
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (hi.isLocalDiffeomorphAt_bicollar y) ?_
    rw [h.pushCylinder_comp_bicollar hi hj]
    exact hj.isLocalDiffeomorphAt_bicollar y
  · exact hi.isLocalDiffeomorphAt_desc_left hw (hj.isLocalDiffeomorphAt_left w hw)

/-- **Off the end it is a local diffeomorphism.** -/
theorem isLocalDiffeomorphAt_pushCylinder {x : Y.carrier} (hx : x ∉ range Y.outEnd) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (pushCylinder hi j₁ (j₂ ∘ proj)) x := by
  rcases exists_eq_left_or_right hi x with ⟨w, rfl⟩ | ⟨⟨t, y⟩, rfl⟩
  · exact h.isLocalDiffeomorphAt_pushCylinder_left hi hj w
  rcases t.2.1.eq_or_lt with ht | ht
  · obtain rfl : t = ⟨0, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext ht.symm
    rw [← cylinderDiffeomorph_inCollar_zero, Diffeomorph.symm_apply_apply,
      ← (hi.eq_iff _ _).2 ⟨y, rfl, rfl⟩]
    exact h.isLocalDiffeomorphAt_pushCylinder_left hi hj _
  rcases t.2.2.eq_or_lt with ht1 | ht1
  · obtain rfl : t = ⟨1, right_mem_Icc.2 zero_le_one⟩ := Subtype.ext ht1
    exact absurd ⟨y, (right_top hi y).symm⟩ hx
  refine hi.isLocalDiffeomorphAt_desc_right (h.apply_seam hj) (fun ht' => ?_) ?_
  · obtain ⟨y', hy'⟩ := (IsGluing.mem_inSeam_iff _ _).1 ht'
    have e := congrArg (cylinderDiffeomorph Γ.surface) hy'
    rw [Diffeomorph.apply_symm_apply, cylinderDiffeomorph_inCollar_zero] at e
    exact ht.ne (congrArg (fun a : Icc (0 : ℝ) 1 × Γ.surface.carrier => (a.1 : ℝ)) e).symm
  · refine ((cylinderDiffeomorph Γ.surface).isLocalDiffeomorph _).comp _ _ ?_
    rw [Diffeomorph.apply_symm_apply]
    exact (h.isLocalDiffeomorphAt ⟨ht, ht1⟩).comp _ _
      (hj.isLocalDiffeomorphAt_right _ (h.notMem_inSeam ht))

/-- Near the end it follows the cylinder. -/
theorem exists_pushCylinder_outCollar : ∃ r > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 ×
    Γ.surface.carrier, halfLineCoord p.1 < r →
      pushCylinder hi j₁ (j₂ ∘ proj) (Y.outCollar p) = j₂ (proj (cylinderOutCollar _ p)) := by
  obtain ⟨r, hr, hc⟩ := hi.exists_outCollar
  refine ⟨r, hr, fun p hp => ?_⟩
  rw [← hc p hp, ← h.pushCylinder_right hi hj, ← cylinderDiffeomorph_outCollar,
    Diffeomorph.symm_apply_apply]

end CutPieces.IsCobordism

section Figure

variable {K : CutPieces (M := E.surface) f ε Γ.surface} {N : DecoratedCobordism Γ E}
  {proj : Icc (0 : ℝ) 1 × Γ.surface.carrier → N.toBordismB.carrier} (h : K.IsCobordism N proj)
  {A Y : DecoratedCobordism R Γ} {X : DecoratedCobordism R E}
  {G : CobordismGraph (S := Γ) (S' := Γ) (BordismB.cylinder Γ.surface)}
  (hG : G.figure = verticalFigure Γ (CGP.cylinderPoint Γ.surface))
  {i₁ : A.toBordismB.carrier → Y.toBordismB.carrier}
  {i₂ : (BordismB.cylinder Γ.surface).carrier → Y.toBordismB.carrier}
  (hi : BordismB.IsGluing A.toBordismB (BordismB.cylinder Γ.surface) Y.toBordismB i₁ i₂)
  {j₁ : A.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : N.toBordismB.carrier → X.toBordismB.carrier}
  (hj : BordismB.IsGluing A.toBordismB N.toBordismB X.toBordismB j₁ j₂)
include h hG

omit hG in
theorem isLocalDiffeomorphAt_cylinderPoint {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (x : Γ.surface.carrier) : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞
      (proj ∘ cylinderDiffeomorph Γ.surface) (CGP.cylinderPoint Γ.surface t x) := by
  refine ((cylinderDiffeomorph Γ.surface).isLocalDiffeomorph _).comp _ _
    (h.isLocalDiffeomorphAt ?_)
  rwa [CGP.cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ (Ioo_subset_Icc_self ht)]

/-- The vertical ribbons of the cylinder are carried to those of the cobordism back. -/
theorem figure_map_cylinder : (G.figure.map (proj ∘ cylinderDiffeomorph Γ.surface)).1 =
    {z ∈ N.graph.figure.1 |
      ∀ i, z.1 ≠ proj (⟨1, right_mem_Icc.2 zero_le_one⟩, K.cap i true (ofSpace (pole true)))} := by
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1))
      (fun q : ℝ × Γ.surface.carrier => CGP.cylinderPoint Γ.surface q.1 q.2) (t, x) :=
    fun t ht x => ((CGP.contMDiffOn_cylinderPoint Γ.surface).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt (by simp)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1))
      (proj ∘ cylinderDiffeomorph Γ.surface) (CGP.cylinderPoint Γ.surface t x) := fun t ht x =>
    (isLocalDiffeomorphAt_cylinderPoint h ht x).mdifferentiableAt (by simp)
  rw [h.ribbons, hG, verticalFigure_map Γ (CGP.cylinderPoint Γ.surface)
    (proj ∘ cylinderDiffeomorph Γ.surface) (fun p _ t ht => hd t ht p.pt) hpt fun t ht x =>
      MDifferentiableAt.comp (t, x) (g := proj ∘ cylinderDiffeomorph Γ.surface) (hd t ht x)
        (hpt t ht x)]
  simp only [comp_apply, CGP.cylinderDiffeomorph_cylinderPoint]

include hi hj

/-- **The ribbons are kept, off the points where they cross the discs.** -/
theorem figure_fst_pushCylinder
    (hY : Y.graph.support = i₁ '' A.graph.support ∪ i₂ '' G.support)
    (hYf : {z ∈ Y.graph.figure.1 | z.1 ∉ range (i₁ ∘ A.toBordismB.outEnd)} =
      (A.graph.figure.map i₁).1 ∪ (G.figure.map i₂).1)
    (hX : X.graph.support = j₁ '' A.graph.support ∪ j₂ '' N.graph.support)
    (hXf : {z ∈ X.graph.figure.1 | z.1 ∉ range (j₁ ∘ A.toBordismB.outEnd)} =
      (A.graph.figure.map j₁).1 ∪ (N.graph.figure.map j₂).1) :
    {z ∈ X.graph.figure.1 | ∀ i, z.1 ≠
      j₂ (proj (⟨1, right_mem_Icc.2 zero_le_one⟩, K.cap i true (ofSpace (pole true))))} =
      (Y.graph.figure.map (pushCylinder hi j₁ (j₂ ∘ proj))).1 := by
  set P := pushCylinder hi j₁ (j₂ ∘ proj) with hP
  have hsX := DecoratedCobordism.figure_seam hj X.graph hX hXf
  have hsY := DecoratedCobordism.figure_seam (N := ⟨BordismB.cylinder Γ.surface, G, 0⟩)
    hi Y.graph hY hYf
  have hd : ∀ {x : Y.toBordismB.carrier}, x ∉ range Y.toBordismB.outEnd →
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) P x := fun hx =>
    (h.isLocalDiffeomorphAt_pushCylinder hi hj hx).mdifferentiableAt (by simp)
  have hdY : ∀ z ∈ Y.graph.figure.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) P z.1 := by
    intro z hz
    refine hd fun ⟨y, hy⟩ => (Y.graph.fst_mem_of_mem_figure hz).2.2 ?_
    exact (mem_image_collar_zero_iff _ _).2 ⟨y, hy.symm⟩
  have hA : ((A.graph.figure.map i₁).map P).1 = (A.graph.figure.map j₁).1 := by
    rw [BordismFigure.map_map_of_mem i₁ P _ (fun z hz => ?_) fun z hz => ?_]
    · rw [show P ∘ i₁ = j₁ from funext (pushCylinder_left hi)]
    · exact hi.contMDiff_left.mdifferentiableAt (by simp)
    · exact hdY ⟨i₁ z.1, _, _, _⟩ (hYf.ge (Or.inl ⟨z, hz, rfl⟩)).1
  have hN : ((G.figure.map i₂).map P).1 =
      ((G.figure.map (proj ∘ cylinderDiffeomorph Γ.surface)).map j₂).1 := by
    rw [BordismFigure.map_map_of_mem i₂ P _ (fun z hz => ?_) fun z hz => ?_,
      BordismFigure.map_map_of_mem _ j₂ _ (fun z hz => ?_) fun z hz => ?_]
    · refine congrArg (fun k => (G.figure.map k).1) (funext fun z => ?_)
      exact (congrArg (P ∘ i₂) ((cylinderDiffeomorph Γ.surface).symm_apply_apply z).symm).trans
        (h.pushCylinder_right hi hj _)
    · rw [hG, verticalFigure_fst] at hz
      obtain ⟨p, -, t, ht, hz⟩ := mem_ribbonsOver_iff.1 hz
      rw [fst_of_mem_coreFigure hz]
      exact (isLocalDiffeomorphAt_cylinderPoint h ht p.pt).mdifferentiableAt (by simp)
    · exact hj.contMDiff_right.mdifferentiableAt (by simp)
    · exact hi.contMDiff_right.mdifferentiableAt (by simp)
    · exact hdY ⟨i₂ z.1, _, _, _⟩ (hYf.ge (Or.inr ⟨z, hz, rfl⟩)).1
  have hS : (BordismFigure.map P (ribbonsOver (bicollar A.toBordismB
      (BordismB.cylinder Γ.surface) i₁ i₂) Γ.marks {0}, ∅)).1 =
      ribbonsOver (bicollar A.toBordismB N.toBordismB j₁ j₂) Γ.marks {0} := by
    have hp : ∀ p ∈ Γ.marks, (BordismFigure.map P (coreFigure (bicollar A.toBordismB
        (BordismB.cylinder Γ.surface) i₁ i₂) p 0, ∅)).1 =
        coreFigure (bicollar A.toBordismB N.toBordismB j₁ j₂) p 0 := fun p hp =>
      image_coreFigure (f := id) (by
          rw [hi.bicollar_zero]
          exact (h.isLocalDiffeomorphAt_pushCylinder_left hi hj _).mdifferentiableAt (by simp))
        ((hi.isLocalDiffeomorphAt_bicollar p.pt).mdifferentiableAt (by simp))
        ((hj.isLocalDiffeomorphAt_bicollar p.pt).mdifferentiableAt (by simp)) (hasDerivAt_id _)
        one_pos (Filter.Eventually.of_forall fun q =>
          congrFun (h.pushCylinder_comp_bicollar hi hj) q)
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hpm, v, rfl, hw⟩ := mem_ribbonsOver_iff.1 hw
      exact mem_ribbonsOver_iff.2 ⟨p, hpm, 0, rfl, (hp p hpm).le ⟨w, hw, rfl⟩⟩
    · intro hz
      obtain ⟨p, hpm, v, rfl, hz⟩ := mem_ribbonsOver_iff.1 hz
      obtain ⟨w, hw, rfl⟩ := (hp p hpm).ge hz
      exact ⟨w, mem_ribbonsOver_iff.2 ⟨p, hpm, 0, rfl, hw⟩, rfl⟩
  have hne : ∀ w i, j₁ w ≠
      j₂ (proj (⟨1, right_mem_Icc.2 zero_le_one⟩, K.cap i true (ofSpace (pole true)))) := by
    intro w i e
    obtain ⟨y, -, hy⟩ := (hj.eq_iff _ _).1 e
    exact h.notMem_inSeam (by norm_num) ((IsGluing.mem_inSeam_iff _ _).2 ⟨y, hy⟩)
  have hcyl := figure_map_cylinder h hG
  ext z
  constructor
  · rintro ⟨hz, hc⟩
    by_cases hs : z.1 ∈ range (j₁ ∘ A.toBordismB.outEnd)
    · obtain ⟨w, hw, rfl⟩ := hS.ge (hsX.le ⟨hz, hs⟩)
      exact ⟨w, (hsY.ge hw).1, rfl⟩
    rcases hXf.le ⟨hz, hs⟩ with hz | ⟨w, hw, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := hA.ge hz
      exact ⟨w, (hYf.ge (Or.inl hw)).1, rfl⟩
    · obtain ⟨w', hw', e⟩ := hN.ge ⟨w, hcyl.ge ⟨hw, fun i e => hc i (congrArg j₂ e)⟩, rfl⟩
      exact ⟨w', (hYf.ge (Or.inr hw')).1, e⟩
  · rintro ⟨w, hw, rfl⟩
    by_cases hs : w.1 ∈ range (i₁ ∘ A.toBordismB.outEnd)
    · obtain ⟨h1, y, hy⟩ := hsX.ge (hS.le ⟨w, hsY.le ⟨hw, hs⟩, rfl⟩)
      exact ⟨h1, fun i => hy ▸ hne _ i⟩
    rcases hYf.le ⟨hw, hs⟩ with hw | hw
    · obtain ⟨w', hw', e⟩ := hA.le ⟨w, hw, rfl⟩
      refine e ▸ ⟨(hXf.ge (Or.inl ⟨w', hw', rfl⟩)).1, fun i => hne _ i⟩
    · obtain ⟨w', hw', e⟩ := hN.le ⟨w, hw, rfl⟩
      obtain ⟨hw', hc⟩ := hcyl.le hw'
      exact e ▸ ⟨(hXf.ge (Or.inr ⟨w', hw', rfl⟩)).1, fun i e' => hc i (hj.injective_right e')⟩

omit hG hj in
/-- The coupons are kept. -/
theorem figure_snd_pushCylinder (hG : G.figure.2 = ∅)
    (hY : Y.graph.figure.2 = (A.graph.figure.map i₁).2 ∪ (G.figure.map i₂).2)
    (hX : X.graph.figure.2 = (A.graph.figure.map j₁).2 ∪ (N.graph.figure.map j₂).2) :
    X.graph.figure.2 = (Y.graph.figure.map (pushCylinder hi j₁ (j₂ ∘ proj))).2 := by
  have h1 : ∀ {Z Z' : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z]
      [TopologicalSpace Z'] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z'] {k : Z → Z'}
      {T : BordismFigure C Z}, T.2 = ∅ → (T.map k).2 = ∅ := fun hT => by
    rw [BordismFigure.map, hT, image_empty]
  rw [h1 hG, union_empty] at hY
  rw [hX, h1 h.coupons, union_empty]
  show _ = (fun w => (pushCylinder hi j₁ (j₂ ∘ proj) ∘ w.1, w.2)) '' Y.graph.figure.2
  rw [hY]
  show (fun w => (j₁ ∘ w.1, w.2)) '' A.graph.figure.2 =
    _ '' ((fun w => (i₁ ∘ w.1, w.2)) '' A.graph.figure.2)
  rw [image_image]
  exact image_congr fun w _ => Prod.ext (funext fun a => (pushCylinder_left hi _).symm) rfl

end Figure

/-- **Absorbing the cobordism back.**  A cobordism to a cut surface can be mapped onto its gluing
with the cobordism back to the old surface so that just the hemispheres at its end are identified
in pairs. -/
theorem CutPieces.IsCobordism.exists_absorption {K : CutPieces (M := E.surface) f ε Γ.surface}
    {N : DecoratedCobordism Γ E}
    {proj : Icc (0 : ℝ) 1 × Γ.surface.carrier → N.toBordismB.carrier} (h : K.IsCobordism N proj)
    {A : DecoratedCobordism R Γ} {X : DecoratedCobordism R E} (hX : A.IsGluing N X) :
    ∃ Q, IsCutAbsorption K A X Q := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes Γ
  have hI : (⟨BordismB.cylinder Γ.surface, D.graph, 0⟩ : DecoratedCobordism Γ Γ).IsMappingCylinder
      (Diffeomorph.refl (𝓡 2) Γ.surface.carrier ∞) :=
    ⟨cylinderDiffeomorph Γ.surface, CGP.isCylinderMap_cylinder Γ.surface, D.figure_graph, rfl⟩
  obtain ⟨Y, hY⟩ := A.exists_isGluing ⟨BordismB.cylinder Γ.surface, D.graph, 0⟩
  obtain ⟨ψ, hψ, hψf, -⟩ := DecoratedCobordism.gluing_refl hI hY
  obtain ⟨i₁, i₂, hi, hYs, hYf, hYc, -⟩ := hY
  obtain ⟨j₁, j₂, hj, hXs, hXf, hXc, -⟩ := hX
  set P := pushCylinder hi j₁ (j₂ ∘ proj) with hP
  have hend : ∀ y, ψ.symm (A.toBordismB.outEnd y) = Y.toBordismB.outEnd y := fun y => by
    rw [← hψ.apply_outEnd, Diffeomorph.symm_apply_apply]
  have hout : ∃ r > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × Γ.surface.carrier,
      halfLineCoord p.1 < r →
        P (ψ.symm (A.toBordismB.outCollar p)) = j₂ (proj (cylinderOutCollar _ p)) := by
    obtain ⟨r, hr, hc⟩ := h.exists_pushCylinder_outCollar hi hj
    obtain ⟨r', hr', hc'⟩ := hψ.2.2
    refine ⟨min r r', lt_min hr hr', fun p hp => ?_⟩
    rw [← hc' p (hp.trans_le (min_le_right _ _)), Diffeomorph.symm_apply_apply]
    exact hc p (hp.trans_le (min_le_left _ _))
  obtain ⟨r, hr, hout⟩ := hout
  have htop : ∀ y, P (ψ.symm (A.toBordismB.outEnd y)) =
      j₂ (proj (⟨1, right_mem_Icc.2 zero_le_one⟩, y)) := fun y => by
    rw [hend]
    exact h.pushCylinder_outEnd hi hj y
  have hψs : Injective ψ.symm := ψ.symm.injective
  have hψi : ∀ {a y}, ψ.symm a = Y.toBordismB.outEnd y ↔ a = A.toBordismB.outEnd y := by
    intro a y
    rw [← hend, hψs.eq_iff]
  have hdiff : ∀ a ∉ range A.toBordismB.outEnd,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (P ∘ ψ.symm) a := fun a ha =>
    (ψ.symm.isLocalDiffeomorph a).comp _ _ (h.isLocalDiffeomorphAt_pushCylinder hi hj
      fun ⟨y, hy⟩ => ha ⟨y, (hψi.1 hy.symm).symm⟩)
  have hfig : Y.graph.figure.map P = A.graph.figure.map (P ∘ ψ.symm) := by
    have hd : ∀ z ∈ Y.graph.figure.1,
        MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (P ∘ ψ.symm) (ψ z.1) := fun z hz =>
      (hdiff _ fun ⟨y, hy⟩ => (A.graph.fst_mem_of_mem_figure (hψf.le.1 ⟨z, hz, rfl⟩)).2.2
        ((mem_image_collar_zero_iff _ _).2 ⟨y, hy.symm⟩)).mdifferentiableAt (by simp)
    rw [← hψf, BordismFigure.map_map_of_mem ψ _ _ (fun z _ => ψ.mdifferentiable (by simp) _) hd]
    exact congrArg (fun k => Y.graph.figure.map k)
      (funext fun z => (congrArg P (ψ.symm_apply_apply z)).symm)
  refine ⟨P ∘ ψ.symm, ⟨(h.continuous_pushCylinder hi hj).comp ψ.symm.continuous,
    (h.surjective_pushCylinder hi hj).comp ψ.symm.surjective, fun a b => ?_, ?_, fun x hx => ?_,
    fun m hm => ?_, fun a ha => hdiff a fun ⟨y, hy⟩ => ha ?_, fun i u hu => ?_, ?_, ?_⟩⟩
  · refine (h.pushCylinder_eq_iff hi hj (ψ.symm a) (ψ.symm b)).trans ?_
    simp only [hψi, hψs.eq_iff]
  · obtain ⟨r₁, hr₁, h1⟩ := hi.exists_inCollar
    obtain ⟨r₂, hr₂, h2⟩ := hj.exists_inCollar
    obtain ⟨r₃, hr₃, h3⟩ := hψ.2.1
    refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun p hp => ?_⟩
    simp only [lt_min_iff] at hp
    rw [comp_apply, ← h3 p hp.2.2, Diffeomorph.symm_apply_apply, ← h1 p hp.1, ← h2 p hp.2.1]
    exact pushCylinder_left hi _
  · exact (htop _).trans ((congrArg j₂ (h.top x hx)).trans (hj.outCollar_zero x))
  · obtain ⟨r', hr', h'⟩ := hj.exists_outCollar
    filter_upwards [h.collar m hm, (continuous_halfLineCoord.comp continuous_fst).continuousAt
      (Iio_mem_nhds (show halfLineCoord (halfLineMk 0) < min r r' by simp [hr, hr']))] with p hp hp'
    have hp' : halfLineCoord p.1 < min r r' := hp'
    refine (hout _ (hp'.trans_le (min_le_left _ _))).trans ?_
    rw [hp]
    exact h' p (hp'.trans_le (min_le_right _ _))
  · rw [BordismB.boundary_eq]
    exact Or.inr ((mem_image_collar_zero_iff _ _).2 ⟨y, hy.symm⟩)
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((h.isLocalDiffeomorphAt_across i hu).comp _ _
        (hj.isLocalDiffeomorphAt_right _ (h.notMem_inSeam (by simp)))) ?_
    have hc : ContinuousAt (fun z : ℝ × S2 => collarDepth |z.1|) (0, u) :=
      (continuous_fst.abs.continuousAt).div (by fun_prop) (by simp)
    filter_upwards [hc (Iio_mem_nhds (show collarDepth |((0 : ℝ), u).1| < r by
        simpa [collarDepth] using hr)), (continuous_fst.abs.continuousAt (x := ((0 : ℝ), u)))
        (Iio_mem_nhds (show |((0 : ℝ), u).1| < 1 / 2 by simp))] with z hz hz'
    have hz' : |z.1| < 1 / 2 := hz'
    have hn : 0 ≤ collarDepth |z.1| := collarProfileInv_nonneg (abs_nonneg _) hz'
    refine Eq.symm ((hout _ ?_).trans ?_)
    · rw [halfLineCoord_mk_of_nonneg hn]
      exact hz
    · rw [cylinderOutCollar, halfLineCoord_mk_of_nonneg hn,
        show collarProfile (collarDepth |z.1|) = |z.1| from collarProfile_collarProfileInv hz']
      rfl
  · rw [← hfig]
    simp only [Function.comp_apply, htop]
    exact figure_fst_pushCylinder h D.figure_graph hi hj hYs hYf hXs hXf
  · rw [← hfig]
    exact figure_snd_pushCylinder h hi (congrArg Prod.snd D.figure_graph) hYc hXc

end FurtherTheory.FRSGluing

end
