/-
The degree on the sutures of the map dual to a capped Seifert surface.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.Converse.ProductLoops
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertCappingFibre

/-!
# The degree on the sutures of the map dual to a capped Seifert surface

The map from a closure of the exterior of a knot to the circle that is dual to the capped Seifert
surface turns once round each suture, in one of the two directions.

## Main results

* `ComplementaryLemmas.PreferredClosure.not_nullhomotopic_suture`
* `ComplementaryLemmas.PreferredClosure.not_nullhomotopic_edgeLoop`
-/

open Set Topology Function
open Knot FurtherProofs.InstantonKnot Sutured Sutured.SuturedManifold
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

section Meridian

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [T2Space Z]
  {K : Link (𝓡 3) Z 1}

/-- The meridian of a tube at a time. -/
def tubeMeridian (T : Tube K) (t : ℝ) : C(Circle, K.complement) where
  toFun z := ⟨T 0 (t, z), T.mem_complement 0 _ z.coe_ne_zero⟩
  continuous_toFun := ((T.continuous 0).comp (by fun_prop)).subtype_mk _

/-- The meridians of a tube are homotopic. -/
theorem homotopic_tubeMeridian (T : Tube K) (t t' : ℝ) :
    (tubeMeridian T t).Homotopic (tubeMeridian T t') := by
  refine ⟨⟨⟨fun p => tubeMeridian T (t + p.1 * (t' - t)) p.2,
    ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact congrArg (tubeMeridian T · z) (by simp)
  · exact congrArg (tubeMeridian T · z) (by simp)

/-- A curve that runs through a meridian circle without double points is the meridian after a map
of the circle without double points. -/
theorem exists_comp_tubeMeridian (T : Tube K) {t : ℝ} {c : C(Circle, K.complement)}
    (hc : Injective c) (h : ∀ z, ∃ w : Circle, (c z : Z) = T 0 (t, w)) :
    ∃ σ : C(Circle, Circle), Injective σ ∧ c = (tubeMeridian T t).comp σ := by
  have hm : IsEmbedding (tubeMeridian T t) :=
    (tubeMeridian T t).continuous.isClosedEmbedding (fun z w hzw => Circle.ext
      (T.injective (congrArg Subtype.val hzw)).2.1) |>.isEmbedding
  have hr (z : Circle) : c z ∈ range (tubeMeridian T t) :=
    (h z).imp fun w hw => Subtype.ext hw.symm
  refine ⟨⟨fun z => hm.toHomeomorph.symm ⟨c z, hr z⟩, hm.toHomeomorph.symm.continuous.comp
    (c.continuous.subtype_mk _)⟩, fun z w hzw => hc ?_, ContinuousMap.ext fun z => ?_⟩
  · exact congrArg Subtype.val (hm.toHomeomorph.symm.injective hzw)
  · exact (congrArg Subtype.val (hm.toHomeomorph.apply_symm_apply ⟨c z, hr z⟩)).symm

end Meridian

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY} {Z : Type} [TopologicalSpace Z]
  [T2Space Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} {K : Link (𝓡 3) Z 1} {j : M → Z} {F : Set Z} {θ : Y → ℂ}

/-- **The map dual to a capped Seifert surface is not null-homotopic on the sutures.** -/
theorem not_nullhomotopic_suture (h : C.IsSeifertCapping K j F θ oZ) (n : Fin γ.numAnnuli)
    {f : C(Circle, Circle)} (hf : ∀ z, (f z : ℂ) = θ (C.inclM (γ.suture n z))) :
    ¬ f.Nullhomotopic := by
  obtain ⟨T, a, -, -, -, -, ha, hT, hg, -, -, -⟩ := exists_isCappedFibre_of_isSeifertCapping h
  obtain ⟨T₁, hj, -, -, -, -, -, ht⟩ := isKnotExterior_of_isSeifertCapping h
  obtain ⟨g, hgx⟩ := exists_extension_complement hj ha.range_incl
    (ha.isCircleMap.1.continuous.comp C.inclM.continuous) fun _ => ha.isCircleMap.2 _
  obtain ⟨b, hb⟩ := T₁.exists_conjOn_preserves oZ
  obtain ⟨t, ht⟩ := ht n
  have hm (x : M) : j x ∈ K.complement :=
    T.exterior_subset_coe_complement (ha.range_incl ▸ mem_range_self x)
  let c : C(Circle, K.complement) := ⟨fun z => ⟨j (γ.suture n z), hm _⟩, (hj.continuous.comp
    ((γ.collar n).contMDiff.continuous.comp (by fun_prop))).subtype_mk _⟩
  have hci : Injective c := fun z w hzw =>
    congrArg Prod.fst ((γ.collar_isEmbedding n).injective
      (hj.injective (congrArg Subtype.val hzw)))
  have hct (z : Circle) : ∃ w : Circle, (c z : Z) = T₁.conjOn b 0 (t, w) := by
    obtain ⟨⟨t', w⟩, ⟨rfl, hw⟩, hz⟩ := ht.le ⟨_, mem_range_self z, rfl⟩
    refine ⟨⟨(Tube.discConjIf (b 0) (t', w)).2, ?_⟩, hz.symm.trans ?_⟩
    · rw [mem_sphere_zero_iff_norm] at hw
      exact mem_sphere_zero_iff_norm.2 ((Tube.norm_discConjIf_snd _ _).trans hw)
    · exact congrArg (T₁ 0) ((Tube.discConjIf_discConjIf (b 0) (t', w)).symm.trans
        (congrArg _ (Prod.ext (Tube.discConjIf_fst _ _) rfl)))
  obtain ⟨σ, hσ, hc⟩ := exists_comp_tubeMeridian (T₁.conjOn b) hci hct
  have h1 : f = (g.comp (tubeMeridian (T₁.conjOn b) t)).comp σ := by
    rw [ContinuousMap.comp_assoc, ← hc]
    exact ContinuousMap.ext fun z => Circle.ext ((hf z).trans (hgx (c z) _ rfl).symm)
  have h2 : Circle.degree (g.comp (tubeMeridian (T₁.conjOn b) t)) = 1 :=
    (Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl g).comp
      (homotopic_tubeMeridian _ t 0))).trans <|
    (degree_meridian_eq hb hT (fun _ => rfl) (fun _ => rfl) g).trans <|
      degree_eq_one_of_turnsPositively ha.range_incl hgx hg (c := tubeMeridian T 0) fun _ => rfl
  rw [← Circle.degree_eq_zero_iff_nullhomotopic, h1, Circle.degree_comp, h2, one_mul]
  rcases Circle.degree_eq_one_or_neg_one_of_injective σ hσ with h3 | h3 <;> simp [h3]

/-- **The edges of the annuli are not null-homotopic** in the surface of a closure. -/
theorem not_nullhomotopic_edgeLoop (h : C.IsSeifertCapping K j F θ oZ) (n : Fin γ.numAnnuli)
    {s : ℝ} (hs : s = 1 ∨ s = -1) : ¬ (edgeLoop C n hs).Nullhomotopic := by
  intro hn
  obtain ⟨-, -, -, -, -, -, ⟨hθ, -⟩, -⟩ := exists_isCappedFibre_of_isSeifertCapping h
  let e : C(Y, Circle) := ⟨fun y => ⟨θ y, mem_sphere_zero_iff_norm.2 (hθ.2 y)⟩,
    hθ.1.continuous.subtype_mk _⟩
  let f (s : ℝ) : C(Circle, Circle) := e.comp (C.inclM.comp
    ⟨fun z => γ.collar n (z, s), (γ.collar n).contMDiff.continuous.comp (by fun_prop)⟩)
  have hf : (f 0).Homotopic (f s) := by
    refine ⟨⟨⟨fun p => e (C.inclM (γ.collar n (p.2, p.1 * s))), e.continuous.comp
      (C.inclM.continuous.comp ((γ.collar n).contMDiff.continuous.comp (by fun_prop)))⟩,
      fun z => ?_, fun z => ?_⟩⟩
    · exact congrArg (f · z) (zero_mul s)
    · exact congrArg (f · z) (one_mul s)
  obtain ⟨y, hy⟩ := hn.comp_right (e.comp ⟨Subtype.val, continuous_subtype_val⟩)
  exact not_nullhomotopic_suture h n (f := f 0) (fun _ => rfl) ⟨y, hf.trans hy⟩

end ComplementaryLemmas.PreferredClosure
