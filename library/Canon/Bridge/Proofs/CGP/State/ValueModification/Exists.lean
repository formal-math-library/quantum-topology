/-
Local modifications exist at projective edges.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.ClassOfValues
import Canon.Bridge.Proofs.CGP.State.ValueCompatible
import Canon.Bridge.Proofs.CGP.State.ValueModification.Insert
import Canon.Bridge.Proofs.CGP.State.ValueModification.InsertedGraph
import Canon.Bridge.Proofs.CGP.State.ValueModification.StraightChart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationExistence

/-!
# Local modifications exist

A ribbon of projective colour of a drawn compatible triple is straight in the cube of some chart.
There the strand of a reading is broken by two coupons, with a compatible class;
the broken graph, its colours pulled back, pictures the modified triple.

## Main results

* `CGP.Bridge.exists_splitting_typical`: a projective colour splits through a typical module.
* `CGP.exists_isModelModification`: a local modification of the triple.
-/

open CategoryTheory MonoidalCategory Set Function AlgebraicTopology QuantumGroup UnrolledSl2
open scoped Manifold ContDiff
open RibbonSkein.OtherBridge (SpaceChart IsPictureOf isPictureOf_embedded)
open Canon (EmbeddedRibbonGraph CouponColour)

noncomputable section

namespace CGP

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- A projective colour splits through a typical module and a colour that has, for each of its
degrees, that degree less the degree of the typical module. -/
theorem Bridge.exists_splitting_typical (α : ℂ) (P : WeightModuleB r) (hP : Projective P) :
    ∃ (W : WeightModuleB r) (f : P ⟶ typicalModule r α ⊗ W) (g : typicalModule r α ⊗ W ⟶ P),
      f ≫ g = 𝟙 P ∧ ∀ d, Canon.UnrolledWeightModule.weightDegree d (Bridge.toOtherObj P) →
        Canon.UnrolledWeightModule.weightDegree (d - QuotientAddGroup.mk (α + r - 1))
          (Bridge.toOtherObj W) := by
  have : Projective (Bridge.toOtherObj P) := (Bridge.projective_toOtherObj_iff P).2 hP
  set V := Canon.UnrolledWeightModule.highestWeightModule r α
  set Q := Bridge.toOtherObj P
  obtain ⟨f₀, g₀, h₀⟩ := Canon.UnrolledWeightModule.exists_splitting_of_projective α Q
  let e : V ⊗ (Vᘁ ⊗ Q) ≅
      (Bridge.toOtherModule r).obj (typicalModule r α ⊗ Bridge.ofOtherObj (Vᘁ ⊗ Q)) :=
    (eqToIso (Bridge.toOtherObj_typicalModule α).symm ⊗ᵢ
        eqToIso (Bridge.toOtherObj_ofOtherObj (Vᘁ ⊗ Q)).symm) ≪≫
      Functor.Monoidal.μIso (Bridge.toOtherModule r) _ _
  refine ⟨Bridge.ofOtherObj (Vᘁ ⊗ Q), (Bridge.toOtherModule r).preimage (f₀ ≫ e.hom),
    (Bridge.toOtherModule r).preimage (e.inv ≫ g₀), (Bridge.toOtherModule r).map_injective ?_,
    fun d hd => ?_⟩
  · refine (Functor.map_comp _ _ _).trans ?_
    rw [Functor.map_preimage, Functor.map_preimage]
    exact (Category.assoc f₀ e.hom _).trans ((congrArg (f₀ ≫ ·) (e.hom_inv_id_assoc g₀)).trans
      (h₀.trans ((Bridge.toOtherModule r).map_id P).symm))
  · have h := Canon.UnrolledWeightModule.weightDegree_tensor
      (Canon.UnrolledWeightModule.weightDegree_rightDual
        (Canon.UnrolledWeightModule.weightDegree_highestWeightModule_iff (α := α) (r := r).2 rfl))
      hd
    rw [Bridge.toOtherObj_ofOtherObj, sub_eq_neg_add]
    exact h

variable {X₀ : Canon.ClosedOrientedManifold 3}
  {T : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.ofOther X₀.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

open ModelBox in
/-- **A compatible triple with a ribbon of projective colour has a local modification.** -/
theorem exists_isModelModification (hc : IsCompatible r T w)
    (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r)
      (Manifold.Orientation.ofOther X₀.orientation)) (hP : P.graph = T)
    (ρ : Fin P.diagram.graph.ribbons) (hproj : Projective (P.diagram.colouring.ribbon ρ)) :
    ∃ T' w', IsModelModification T w T' w' := by
  -- the descriptions of the unit cube agree
  obtain ⟨hce, hcc⟩ : ({q : ℝ × ℝ × ℝ | (q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      q.2.1 ∈ Set.Icc (0 : ℝ) 1) ∧ q.2.2 ∈ Set.Icc (0 : ℝ) 1} : Set (ℝ × ℝ × ℝ)) =
        ModelBox.cube ∧ cube = ModelBox.cube := by
    constructor <;> ext ⟨x, y, z⟩ <;>
    refine Iff.trans (b := (0 ≤ x ∧ x ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) ∧ 0 ≤ z ∧ z ≤ 1) ?_
      (Iff.symm ?_) <;>
    first
    | exact Iff.rfl
    | exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
    | exact ⟨fun ⟨⟨a, b, c⟩, d, e, f⟩ => ⟨⟨a, d⟩, ⟨b, e⟩, c, f⟩,
        fun ⟨⟨a, d⟩, ⟨b, e⟩, c, f⟩ => ⟨⟨a, b, c⟩, d, e, f⟩⟩
    | (simp [cube, ModelBox.cube, Prod.le_def] <;> tauto)
  obtain ⟨ψ, hcube, hpart⟩ := exists_straightChart P ρ
  rw [hce] at hcube hpart
  rw [hP] at hpart
  obtain ⟨H, hH, ε, hε, hmem, P₁, R₁, θ₁, hid, hgr, hY₁, hbox, hθ₁, -⟩ :=
    exists_boxReading ⟨P, hP⟩ hc hcube hproj hpart
  obtain ⟨W, f, g, hfg, hdeg⟩ := Bridge.exists_splitting_typical (1 / 2) _ hproj
  obtain ⟨k, l, -, -, hka, hlb⟩ := (Bridge.transfer r).exists_bigonColours f g hfg
  set φ := spaceMap (boxChart ψ hε hmem)
  set B := φ '' Canon.ColouredTriple.modificationBox
  have hB : B = ψ.chart '' ModelBox.cube := image_boxMap ψ hε hmem
  let G₁ := R₁.embedded (weightLabelling P₁.diagram.colouring) P₁.isEmbeddingOn
    P₁.support_subset_nhd P₁.diagram.not_isFree_empty
  -- the graph with the two coupons and its class
  obtain ⟨e, a, b, η, c, v, hb⟩ := hbox.exists_boxStrand
  obtain ⟨G, hG, hs, hcs, hck⟩ := hbox.exists_graph hb
    ((Bridge.transfer r).translateCoupon k) ((Bridge.transfer r).translateCoupon l)
  have hmid : φ !₂[1, 0, 1] = Canon.ColouredTriple.boxCoordinates φ !₂[1, 0, 2] := by
    refine congrArg φ ?_
    ext i; fin_cases i <;> simp; norm_num
  have hV : Canon.UnrolledWeightModule.weightDegree (QuotientAddGroup.mk ((1 / 2 : ℂ) + r - 1))
      (Bridge.toOtherObj (typicalModule r (1 / 2))) := by
    rw [Bridge.toOtherObj_typicalModule]
    exact Canon.UnrolledWeightModule.weightDegree_highestWeightModule_iff.2 rfl
  obtain ⟨ω', ⟨hG', hcomp⟩, j, j', hj, hj', hjw⟩ := hbox.exists_compatible_of_eq hs hcs hck hY₁
    hG hV fun e γ he hγ => hdeg _ (hbox.weightDegree_omega hY₁ (hmid ▸ he) hγ)
  -- the modified graph
  obtain ⟨S, hSin, hSout, hScoup, hS⟩ := exists_pulledBack R₁ k l hG hs hcs hck
  obtain ⟨T', hpic, hin', hoff⟩ := exists_inserted ψ hε hmem f g P hP hcube hid hpart
    (hgr ▸ isPictureOf_embedded P₁ R₁ P₁.isEmbeddingOn) hka hlb hSin hSout hScoup
  have : Nonempty X₀.carrier := ⟨ψ.chart 0⟩
  obtain ⟨hGi, Q, R', hQ, hcar⟩ := exists_drawing_of_isPictureOf hS hpic
  -- its class
  let j₀ : C(↥(T'.support)ᶜ, ↥G.imageᶜ) :=
    ⟨fun p => ⟨p, fun h => p.2 (hGi.subset h)⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨w', hw'⟩ := singularCohomologyB.exists_evalLoop_eq_hom
    (ω'.comp (Canon.singularHomologyMap 1 j₀))
  have hval : ∀ (γ : C(Circle, ↥G.imageᶜ)) (γ' : C(Circle, ↥(T'.support)ᶜ)),
      (∀ z, (γ' z : X₀.carrier) = γ z) → ω' (Canon.loopHomologyClass γ) =
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
          (FundamentalGroup.circleLoop γ') w' := fun γ γ' h => by
    have he : γ = j₀.comp γ' := ContinuousMap.ext fun z => Subtype.ext (h z).symm
    exact (DFunLike.congr_arg ω' ((congrArg Canon.loopHomologyClass he).trans
      (Canon.singularHomologyMap_loopHomologyClass j₀ γ').symm)).trans (hw' γ').symm
  have hread : IsTripleReading ⟨X₀, G, hG, ω'⟩ T' w' := ⟨Q, R', hQ, hcar, hval⟩
  -- the parts of the figures, written out
  have hfig (S : RibbonGraphB.InManifold (WeightModuleB r)
      (Manifold.Orientation.ofOther X₀.orientation)) (U : Set X₀.carrier) :
      RibbonGraphB.ManifoldFigure.part S.figure U =
        ({x | x ∈ S.figure.1 ∧ x.1 ∈ U}, {c | c ∈ S.figure.2 ∧ ∃ p, c.1 p ∈ U}) := by
    refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun c => ?_) <;>
      simp [RibbonGraphB.ManifoldFigure.part, Set.Nonempty, Set.not_disjoint_iff]
  refine ⟨T', w', ?_⟩
  unfold IsModelModification
  try rw [hcc]
  refine ⟨_, W, 1 / 2, f, g, ψ, hproj, fun n hn => ?_, hfg, hcube,
    (hfig T _).symm.trans hpart, (hfig T' _).symm.trans hin',
    (hfig T _).symm.trans (hoff.trans (hfig T' _)), ?_, hread.isCompatible_of hcomp⟩
  · have h2 : (2 : ℤ) * n = 1 := by
      have : (2 : ℂ) * n = 1 := by rw [← hn]; norm_num
      exact_mod_cast this
    omega
  -- off the cube the classes agree
  have hback : ∀ x, H x ∈ B → x ∈ B := fun x hx => by
    by_contra h
    exact h (hid x (hB ▸ h) ▸ hx)
  have hG₁i : G₁.1.image = H '' T.support := by
    rw [R₁.image_embedded, ← P₁.support_graph, hgr,
      RibbonGraphB.InManifold.mapDiffeomorph_support]
  have hsub : ∀ x, x ∉ T.support ∪ ψ.chart '' ModelBox.cube → x ∉ G₁.1.image ∪ B := by
    rintro x hx (h | h)
    · obtain ⟨y, hy, rfl⟩ := hG₁i.subset h
      have hyB : y ∉ B := fun hyB => by
        by_cases hH : H y ∈ B
        · exact hx (Or.inr (hB.subset hH))
        · exact hH ((congrArg (· ∈ B) (H.injective (hid (H y) (hB ▸ hH)))).mpr hyB)
      exact hx (Or.inl ((hid y (hB ▸ hyB)).symm ▸ hy))
    · exact hx (Or.inr (hB.subset h))
  let m : C(↥(T.support ∪ ψ.chart '' ModelBox.cube)ᶜ, ↥(G₁.1.image ∪ B)ᶜ) :=
    ⟨fun p => ⟨p, hsub p p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let ι : C(↥(T.support ∪ ψ.chart '' ModelBox.cube)ᶜ, ↥(T.support)ᶜ) :=
    ⟨fun p => ⟨p, fun h => p.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  let ι' : C(↥(T.support ∪ ψ.chart '' ModelBox.cube)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨fun p => ⟨p, fun h => (j' (m p)).2 ((hj' (m p)).symm ▸ hGi.superset h)⟩,
      continuous_subtype_val.subtype_mk _⟩
  refine ⟨ι, ι', fun _ => rfl, fun _ => rfl,
    singularCohomologyB.eq_of_evalLoop_circleLoop_eq fun γ => ?_⟩
  refine (singularCohomologyB.evalLoop_map ι _ w).trans
    (Eq.trans ?_ (singularCohomologyB.evalLoop_map ι' _ w').symm)
  have h₁ : θ₁ (Canon.loopHomologyClass (j.comp (m.comp γ))) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (ι.comp γ)) w :=
    hθ₁ _ _ fun z => (hid _ fun h => (γ z).2 (Or.inr h)).trans (hj (m (γ z))).symm
  have h₂ : ω' (Canon.loopHomologyClass (j'.comp (m.comp γ))) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (ι'.comp γ)) w' :=
    hval _ _ fun z => (hj' (m (γ z))).symm
  have h₃ := hjw (Canon.loopHomologyClass (m.comp γ))
  exact h₁.symm.trans ((DFunLike.congr_arg θ₁
      (Canon.singularHomologyMap_loopHomologyClass j (m.comp γ))).symm.trans
    (h₃.symm.trans ((DFunLike.congr_arg ω'
      (Canon.singularHomologyMap_loopHomologyClass j' (m.comp γ))).trans h₂)))

end CGP

end
