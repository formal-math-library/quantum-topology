/-
The surgery invariant of a graph in an open book through stacked closures of diagrams.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.AnyUniverse.ClosureInvariant
import Canon.Lemmas.Analysis.PeriodicReparam
import Canon.Lemmas.RibbonGraph.EvalLaws.InPlace
import Canon.Lemmas.RibbonGraph.StackIsotopy

/-!
# Stacked closures in an open book

When the round closure of the link and the graph of an open book consists of a diagram, a second
diagram over its boundary in the closing part and vertical ribbons for the rest, the surgery
invariant is the surgery sum of the traces of the composites of the values.

## Main results

* `FieldTheoryResults.Orbifold.exists_stackTime`: the change of heights that stacks two diagrams.
* `FieldTheoryResults.Orbifold.isGraphInvariant_stackedClosure`: the invariant.
* `FieldTheoryResults.Orbifold.isGraphInvariant_slabClosure`: the invariant when the second diagram fills a
  dyadic slab of the closing part.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open DefectTQFT.SurgeryHQFT.OpenBook
open scoped Manifold ContDiff Topology Real

universe w' v' u v

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- An increasing change of heights of period four that doubles the heights between `0` and
`1`. -/
theorem exists_stackTime :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ z, 0 < deriv σ z) ∧ (∀ z, σ (z + 4) = σ z + 4) ∧
      ∃ w > (0 : ℝ), ∀ h ∈ Ioo (-w) (1 + w), σ h = 2 * h := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * x) 2 x := fun x => by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  obtain ⟨σ', hσ', hpos, heq, c', d', hc', hd', hl, hr⟩ :=
    SmoothReparam.exists_contDiff_eq_on_Icc (φ := fun x : ℝ => 2 * x) (a := -(1 / 16))
      (b := 1 / 4 + 1 / 16) (c := -1 / 4) (d := 3 / 4) (by fun_prop)
      (fun x _ => by rw [(hd x).deriv]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨ρ, hρ, hρpos, hρper, hρeq⟩ :=
    SmoothReparam.exists_periodic_of_eq_id hσ' hpos hc' (by linarith) hl hr
  refine ⟨fun h => 4 * ρ (h / 4), contDiff_const.mul (hρ.comp (contDiff_id.div_const 4)),
    fun z => ?_, fun z => ?_, 1 / 4, by norm_num, fun h hh => ?_⟩
  · have hh := ((hρ.differentiable (by simp) (z / 4)).hasDerivAt.comp z
      ((hasDerivAt_id z).div_const 4)).const_mul 4
    rw [show deriv (fun h => 4 * ρ (h / 4)) z = _ from hh.deriv]
    linarith [hρpos (z / 4)]
  · show 4 * ρ ((z + 4) / 4) = 4 * ρ (z / 4) + 4
    rw [show (z + 4) / 4 = z / 4 + 1 by ring, hρper]
    ring
  · show 4 * ρ (h / 4) = 2 * h
    rw [hρeq _ ⟨by linarith [hh.1], by linarith [hh.2]⟩,
      heq _ ⟨by linarith [hh.1], by linarith [hh.2]⟩]
    ring

section Figures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R b μ : ℝ} {τ σ : ℝ → ℝ} {A : Boundary C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons after a change of heights fill the heights between the images. -/
theorem map_heightMap_cylinder (hσ : ContDiff ℝ ∞ σ) (hpos : ∀ z, 0 < deriv σ z) :
    (A.cylinder.map (stretchHeight 1 3)).map (heightMap σ) =
      A.cylinder.map (stretchHeight (σ 1) (σ 4 - σ 1)) := by
  have hd : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hm : StrictMono σ := strictMono_of_deriv_pos hpos
  rw [map_stretchHeight_cylinder A 1 three_pos,
    map_stretchHeight_cylinder A _ (sub_pos.2 (hm (by norm_num : (1 : ℝ) < 4)))]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (by simp [Figure.map])
  · rintro ⟨_, ⟨p, hp, u, hu, x, hx, y, hy, w, rfl⟩, rfl⟩
    have h4 : σ u ≤ σ 4 := hm.monotone (by linarith [hu.2])
    refine ⟨p, hp, σ u, ⟨hm.monotone hu.1, by linarith⟩, deriv σ u * x, mul_pos (hpos u) hx, y, hy,
      deriv σ u * w, ?_⟩
    simp only [fderiv_heightMap (p := (p.1.1, p.1.2, u)) (hd u)]
    simp [heightMap, heightLin_apply, mul_assoc]
  · rintro ⟨p, hp, v, hv, x, hx, y, hy, w, rfl⟩
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (1 : ℝ) 4, σ u = v :=
      intermediate_value_Icc (by norm_num) hσ.continuous.continuousOn
        ⟨hv.1, by linarith [hv.2]⟩
    have hne : deriv σ u ≠ 0 := (hpos u).ne'
    refine ⟨_, ⟨p, hp, u, ⟨hu.1, by linarith [hu.2]⟩, x / deriv σ u, div_pos hx (hpos u), y, hy,
      w / deriv σ u, rfl⟩, ?_⟩
    simp only [fderiv_heightMap (p := (p.1.1, p.1.2, u)) (hd u)]
    simp [heightMap, heightLin_apply]
    refine ⟨?_, ?_⟩ <;> field_simp

/-- The round closure of a stack, with the heights doubled on the cube, is that of the lower
diagram, the upper one on top of it and the vertical ribbons above. -/
theorem map_boxMap_stack (hB : IsBox R b μ τ) (hσ : ContDiff ℝ ∞ σ)
    (hpos : ∀ z, 0 < deriv σ z) (hper : ∀ z, σ (z + 4) = σ z + 4) {w : ℝ} (hw : 0 < w)
    (heq : ∀ h ∈ Ioo (-w) (1 + w), σ h = 2 * h) {D E H : Diagram A A}
    (hS : D.IsStack E H) :
    (H.figure ⊔ A.cylinder.map (stretchHeight 1 3)).map (boxMap R b μ (τ ∘ σ)) =
      (D.figure ⊔ E.figure.map (stretchHeight 1 1) ⊔
        A.cylinder.map (stretchHeight 2 2)).map (boxMap R b μ τ) := by
  have hd : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hσd : Differentiable ℝ (heightMap σ) := (contDiff_heightMap hσ).differentiable (by simp)
  have h1 : σ 1 = 2 := by rw [heq 1 ⟨by linarith, by linarith⟩]; norm_num
  have h4 : σ 4 = 4 := by
    rw [show (4 : ℝ) = 0 + 4 by norm_num, hper, heq 0 ⟨by linarith, by linarith⟩]
    norm_num
  have hbd : Differentiable ℝ (boxMap R b μ τ) := by
    have := hB.contDiff.differentiable (by simp)
    unfold boxMap
    fun_prop
  have hfig : H.figure = D.figure.map (RibbonGraphB.squeeze false) ⊔
      E.figure.map (RibbonGraphB.squeeze true) :=
    Prod.ext hS.1 hS.2
  have hnear : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∈ Icc (0 : ℝ) 1 →
      heightMap σ =ᶠ[𝓝 p] stretchHeight 0 2 := fun p hp => by
    filter_upwards [((continuous_snd.comp continuous_snd).continuousAt (x := p)).preimage_mem_nhds
      (Ioo_mem_nhds (show -w < p.2.2 by linarith [hp.1])
        (show p.2.2 < 1 + w by linarith [hp.2]))] with x hx
    have e : σ x.2.2 = 2 * x.2.2 := heq _ hx
    simp [heightMap, stretchHeight, e]
  have hH : H.figure.map (heightMap σ) = H.figure.map (stretchHeight 0 2) :=
    Figure.map_congr
      (fun z hz => hnear _ (H.mem_openSquare_and_mem_Icc_of_mem_support
        (H.fst_mem_support_of_mem_figure hz)).2)
      fun q hq e => (hnear _ (H.mem_openSquare_and_mem_Icc_of_mem_support
        (H.apply_mem_support_of_mem_figure hq e)).2).eq_of_nhds
  have hlow : stretchHeight 0 2 ∘ RibbonGraphB.squeeze false = id := funext fun p => by
    simp [stretchHeight, RibbonGraphB.squeeze, level]
    ring_nf
  have hhigh : stretchHeight 0 2 ∘ RibbonGraphB.squeeze true = stretchHeight 1 1 :=
    funext fun p => by
    simp [stretchHeight, RibbonGraphB.squeeze, level]
    ring
  rw [show boxMap R b μ (τ ∘ σ) = boxMap R b μ τ ∘ heightMap σ from rfl,
    ← Figure.map_map hσd hbd, Figure.map_sup, hH,
    map_heightMap_cylinder hσ hpos, hfig, Figure.map_sup (stretchHeight 0 2),
    Figure.map_map (DefectTQFT.SurgeryHQFT.OpenBook.differentiable_squeeze false)
      (differentiable_stretchHeight 0 2),
    Figure.map_map (DefectTQFT.SurgeryHQFT.OpenBook.differentiable_squeeze true)
      (differentiable_stretchHeight 0 2), hlow, hhigh,
    Figure.map_id, h1, h4]
  norm_num

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Vertical ribbons over adjacent heights are vertical ribbons over both. -/
theorem cylinder_stretchHeight_sup (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    A.cylinder.map (stretchHeight a b) ⊔ A.cylinder.map (stretchHeight (a + b) c) =
      A.cylinder.map (stretchHeight a (b + c)) := by
  rw [map_stretchHeight_cylinder A a hb, map_stretchHeight_cylinder A (a + b) hc,
    map_stretchHeight_cylinder A a (add_pos hb hc)]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (by show (∅ : Set _) ∪ ∅ = ∅; simp)
  · rintro (⟨p, hp, u, hu, rest⟩ | ⟨p, hp, u, hu, rest⟩)
    · exact ⟨p, hp, u, ⟨hu.1, by linarith [hu.2]⟩, rest⟩
    · exact ⟨p, hp, u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rest⟩
  · rintro ⟨p, hp, u, hu, rest⟩
    rcases le_total u (a + b) with h | h
    · exact Or.inl ⟨p, hp, u, ⟨hu.1, h⟩, rest⟩
    · exact Or.inr ⟨p, hp, u, ⟨h, by linarith [hu.2]⟩, rest⟩

end Figures

section Slab

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {A : Boundary C}

/-- A diagram of vertical ribbons has the identity as value. -/
theorem presentedVal_of_isVertical (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    {V : Diagram A A} (hV : V.IsVertical) : V.presentedVal hθ hA hA = 𝟙 A.evalObj := by
  rw [Diagram.presentedVal_eq_of_figure_eq hθ hA hA
      (hV.trans A.isVertical_cylinderDiagram.symm),
    Diagram.presentedVal_eq_val hθ hA hA fun _ => rfl,
    Diagram.val_eq_freeVal hθ rfl hA hA]
  refine (Diagram.freeVal_eq hθ A.cylinderDiagram rfl hA hA).trans ?_
  rw [Diagram.cval_tangleClass_cylinderDiagram hθ hA, Category.id_comp, Iso.hom_inv_id]

/-- A diagram squeezed to a dyadic slab, with vertical ribbons above, keeps its value. -/
theorem exists_slabDiagram (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (E : Diagram A A)
    (m : ℕ) :
    ∃ E' : Diagram A A, E'.presentedVal hθ hA hA = E.presentedVal hθ hA hA ∧
      E'.figure ⊔ A.cylinder.map (stretchHeight 1 2) =
        E.figure.map (stretchHeight 0 ((1 / 2) ^ m)) ⊔
          A.cylinder.map (stretchHeight ((1 / 2) ^ m) (3 - (1 / 2) ^ m)) := by
  induction m with
  | zero =>
    refine ⟨E, rfl, ?_⟩
    have h : stretchHeight 0 1 = id := funext fun p => by simp [stretchHeight]
    norm_num [h, Figure.map_id]
  | succ m ih =>
    obtain ⟨E₁, hv, hfig⟩ := ih
    obtain ⟨H, hH⟩ := E₁.exists_isStack A.cylinderDiagram
    refine ⟨H, ?_, ?_⟩
    · rw [hH.presentedVal_eq hθ hA hA hA, hv,
        presentedVal_of_isVertical hθ hA A.isVertical_cylinderDiagram, Category.comp_id]
    set a : ℝ := (1 / 2) ^ m with ha_def
    have ha : 0 < a ∧ a ≤ 1 := ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    have e : (1 / 2 : ℝ) ^ (m + 1) = a / 2 := by rw [pow_succ, ← ha_def]; ring
    have hsq : ∀ a b : ℝ, RibbonGraphB.squeeze false ∘ stretchHeight a b =
        stretchHeight (a / 2) (b / 2) := fun a b => funext fun p => by
      simp [stretchHeight, RibbonGraphB.squeeze, level]
      ring
    have htop : RibbonGraphB.squeeze true = stretchHeight (1 / 2) (1 / 2) := funext fun p => by
      simp [stretchHeight, RibbonGraphB.squeeze, level]
      ring
    have hfig' := congrArg (fun T : Figure C => T.map (RibbonGraphB.squeeze false)) hfig
    simp only [Figure.map_sup, Figure.map_map (differentiable_stretchHeight _ _)
      (DefectTQFT.SurgeryHQFT.OpenBook.differentiable_squeeze false), hsq] at hfig'
    have hsplit : A.cylinder.map (stretchHeight (1 / 2) (1 / 2)) ⊔
        A.cylinder.map (stretchHeight 1 2) = A.cylinder.map (stretchHeight (1 / 2) 1) ⊔
          A.cylinder.map (stretchHeight (3 / 2) (3 / 2)) := by
      have h₁ := cylinder_stretchHeight_sup (A := A) (1 / 2) (b := 1 / 2) (c := 2)
        (by norm_num) (by norm_num)
      have h₂ := cylinder_stretchHeight_sup (A := A) (1 / 2) (b := 1) (c := 3 / 2)
        (by norm_num) (by norm_num)
      norm_num at h₁ h₂ ⊢
      rw [h₁, h₂]
    rw [show H.figure = E₁.figure.map (RibbonGraphB.squeeze false) ⊔
        A.cylinderDiagram.figure.map (RibbonGraphB.squeeze true) from Prod.ext hH.1 hH.2,
      A.figure_cylinderDiagram, htop, sup_assoc, hsplit, ← sup_assoc, e]
    norm_num at hfig' ⊢
    have h₁ := cylinder_stretchHeight_sup (A := A) (a / 2) (b := (3 - a) / 2) (c := 3 / 2)
      (by linarith) (by norm_num)
    rw [show a / 2 + (3 - a) / 2 = 3 / 2 by ring,
      show (3 - a) / 2 + 3 / 2 = 3 - a / 2 by ring] at h₁
    rw [hfig', sup_assoc, h₁]

end Slab

section Value

variable {k : Type v} [Field k] [IsAlgClosed k] {Cat : Type u} [Category.{v} Cat]
  [Preadditive Cat] [Linear k Cat] [MonoidalCategory Cat] [MonoidalPreadditive Cat]
  [MonoidalLinear k Cat] [BraidedCategory Cat] [RigidCategory Cat] {θ : 𝟭 Cat ≅ 𝟭 Cat} {D₀ : k}
  {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G}

/-- **The invariant of a graph in an open book from stacked closures.** -/
theorem isGraphInvariant_stackedClosure (hθ : TensorCat.IsModular k θ)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) [Fintype (TensorCat.SimpleClass Cat)]
    (P : Presentation φ w t d V.orientation g) (T : InManifold Cat V.orientation) (F : Figure Cat)
    (hF₁ : ∀ z ∈ F.1, ∀ c s, z.1 ≠ linkStrand P.link c s)
    (hF₂ : ∀ q ∈ F.2, ∀ e c s, q.1 e ≠ linkStrand P.link c s)
    (hT : T.figure = Figure.image (𝓡∂ (2 + 1)) (P.surgery ∘ CGP.sphereChart) F)
    {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Manifold.IsSupportedFamily univ Φ)
    (hvert : ∃ ε > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) ε,
      Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u))
    {R b μ : ℝ} {τ : ℝ → ℝ} (hB : IsBox R b μ τ)
    (A : (Fin P.m → TensorCat.SimpleClass Cat) → Boundary Cat) (hA : ∀ col, (A col).IsCentred)
    (D E : ∀ col, Diagram (A col) (A col))
    (hD : ∀ col, ((D col).figure ⊔ (E col).figure.map (stretchHeight 1 1) ⊔
        (A col).cylinder.map (stretchHeight 2 2)).map (boxMap R b μ τ) =
      (linkFigure P.link (fun j => (col j).out) ⊔ F).map (Φ 1)) :
    ReshetikhinTuraev.IsGraphInvariant k θ D₀ T 0
      (ReshetikhinTuraev.surgeryFactor k θ D₀ (ReshetikhinTuraev.braidClosureValue.signature w)
          P.m *
        ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) *
          TensorCat.endScalar k (TensorCat.ribbonTrace θ
            ((D col).presentedVal hθ.1.2 (hA col) (hA col) ≫
              (E col).presentedVal hθ.1.2 (hA col) (hA col)))) := by
  obtain ⟨σ, hσ, hpos, hper, w₀, hw₀, heq⟩ := exists_stackTime
  choose H hH using fun col => (D col).exists_isStack (E col)
  have hτd : Differentiable ℝ τ := hB.contDiff.differentiable (by simp)
  have hσd : Differentiable ℝ σ := hσ.differentiable (by simp)
  have hB' : IsBox R b μ (τ ∘ σ) :=
    { hB with
      contDiff := hB.contDiff.comp hσ
      deriv_neg := fun z => by
        rw [((hτd (σ z)).hasDerivAt.comp z (hσd z).hasDerivAt).deriv]
        exact mul_neg_of_neg_of_pos (hB.deriv_neg _) (hpos z)
      add_four := fun z => by simp [hper, hB.add_four] }
  convert FieldTheoryResults.Orbifold.isGraphInvariant_closure hθ hD₀ P T F hF₁ hF₂ hT hΦ hvert hB' A hA H
    (fun col => (map_boxMap_stack hB hσ hpos hper hw₀ heq (hH col)).trans (hD col)) using 2
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [(hH col).presentedVal_eq hθ.1.2 (hA col) (hA col) (hA col)]

/-- **The invariant of a graph in an open book from slab closures.** -/
theorem isGraphInvariant_slabClosure (hθ : TensorCat.IsModular k θ)
    (hD₀ : D₀ ^ 2 = TensorCat.premodularDim k θ) [Fintype (TensorCat.SimpleClass Cat)]
    (P : Presentation φ w t d V.orientation g) (T : InManifold Cat V.orientation) (F : Figure Cat)
    (hF₁ : ∀ z ∈ F.1, ∀ c s, z.1 ≠ linkStrand P.link c s)
    (hF₂ : ∀ q ∈ F.2, ∀ e c s, q.1 e ≠ linkStrand P.link c s)
    (hT : T.figure = Figure.image (𝓡∂ (2 + 1)) (P.surgery ∘ CGP.sphereChart) F)
    {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Manifold.IsSupportedFamily univ Φ)
    (hvert : ∃ ε > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) ε,
      Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u))
    {R b μ : ℝ} {τ : ℝ → ℝ} (hB : IsBox R b μ τ)
    (A : (Fin P.m → TensorCat.SimpleClass Cat) → Boundary Cat) (hA : ∀ col, (A col).IsCentred)
    (D E : ∀ col, Diagram (A col) (A col)) (m : ℕ)
    (hD : ∀ col, ((D col).figure ⊔ (E col).figure.map (stretchHeight 1 ((1 / 2) ^ m)) ⊔
        (A col).cylinder.map (stretchHeight (1 + (1 / 2) ^ m) (3 - (1 / 2) ^ m))).map
          (boxMap R b μ τ) =
      (linkFigure P.link (fun j => (col j).out) ⊔ F).map (Φ 1)) :
    ReshetikhinTuraev.IsGraphInvariant k θ D₀ T 0
      (ReshetikhinTuraev.surgeryFactor k θ D₀ (ReshetikhinTuraev.braidClosureValue.signature w)
          P.m *
        ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) *
          TensorCat.endScalar k (TensorCat.ribbonTrace θ
            ((D col).presentedVal hθ.1.2 (hA col) (hA col) ≫
              (E col).presentedVal hθ.1.2 (hA col) (hA col)))) := by
  choose E' hv hfig using fun col => exists_slabDiagram hθ.1.2 (hA col) (E col) m
  have hkey : ∀ col, (D col).figure ⊔ (E' col).figure.map (stretchHeight 1 1) ⊔
      (A col).cylinder.map (stretchHeight 2 2) =
        (D col).figure ⊔ (E col).figure.map (stretchHeight 1 ((1 / 2) ^ m)) ⊔
          (A col).cylinder.map (stretchHeight (1 + (1 / 2) ^ m) (3 - (1 / 2) ^ m)) := fun col => by
    have hsh : ∀ a b : ℝ, stretchHeight 1 1 ∘ stretchHeight a b = stretchHeight (1 + a) b :=
      fun a b => funext fun p => by
        simp [stretchHeight]
        ring
    have h := congrArg (fun T : Figure Cat => T.map (stretchHeight 1 1)) (hfig col)
    simp only [Figure.map_sup, Figure.map_map (differentiable_stretchHeight _ _)
      (differentiable_stretchHeight 1 1), hsh] at h
    norm_num at h ⊢
    rw [sup_assoc, h, ← sup_assoc]
  convert isGraphInvariant_stackedClosure hθ hD₀ P T F hF₁ hF₂ hT hΦ hvert hB A hA D E'
    (fun col => by rw [hkey col]; exact hD col) using 2
  exact Finset.sum_congr rfl fun col _ => by rw [hv col]

end Value

end FieldTheoryResults.Orbifold

end
