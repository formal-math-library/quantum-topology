/-
Vector fields of an immersed manifold read in the ambient space.
-/
import Canon.EulerStructure.Smooth
import Canon.Lemmas.EulerStructure.Vect.LeftInverse
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.UrysohnsLemma

/-!
# Vector fields read through an immersion

Let `ι : M → W` be an immersion of a manifold in an inner product space.  A family of tangent
vectors is continuous exactly when its image in `W` is, and the orthogonal left inverses of the
differentials turn families of vectors of `W` into families of tangent vectors.  So the vector
fields without zeros inherit the extension properties of maps to `W`.

## Main definitions and results

* `EulerVect.ambient`, `EulerVect.pull`: the differential and its left inverse.
* `EulerVect.isImmersion_iff_manifold_isImmersion`: immersions are those of Mathlib.
* `EulerVect.IsImmersion.continuousWithinAt_ambient_iff`: continuity is read in `W`.
* `EulerVect.Deformation`: a homotopy of fields without new zeros.
* `EulerVect.IsImmersion.exists_extension`: a homotopy on a closed set extends.
* `EulerVect.Deformation.push`: diffeomorphisms carry deformations to deformations.
* `EulerVect.Deformation.homologous`: deformed fields without zeros are homologous.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace EulerVect

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The differential of `ι` at `x`, as a map from the model space to `W`. -/
def ambient (ι : M → W) (x : M) : E →L[ℝ] W :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) ι x

/-- The orthogonal left inverse of the differential of `ι` at `x`. -/
def pull (ι : M → W) (x : M) : W →L[ℝ] E :=
  pinv (ambient (E := E) ι x)

/-- The map `ι` is an immersion of class `C^∞`. -/
def IsImmersion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ι : M → W) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ ι ∧ ∀ x, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) ι x)

variable {ι : M → W}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The differential of an immersion is injective. -/
theorem IsImmersion.injective_ambient (hι : IsImmersion E ι) (x : M) :
    Injective (ambient (E := E) ι x) :=
  hι.2 x

/-- The differential of a self-map at `x`, as a map of the model space. -/
def selfDeriv (k : M → M) (x : M) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) k x

/-- The left inverse inverts the differential. -/
theorem IsImmersion.pull_ambient (hι : IsImmersion E ι) (x : M) (v : E) :
    pull ι x (ambient ι x v) = v :=
  pinv_apply (hι.injective_ambient x) v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The differential of an immersion kills only zero. -/
theorem IsImmersion.ambient_eq_zero_iff (hι : IsImmersion E ι) {x : M} {v : E} :
    ambient ι x v = 0 ↔ v = 0 :=
  map_eq_zero_iff _ (hι.injective_ambient x)

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- In finite dimensions this is Mathlib's notion of an immersion. -/
theorem isImmersion_iff_manifold_isImmersion :
    IsImmersion E ι ↔ Manifold.IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ ι :=
  (Manifold.isImmersion_iff_injective_mfderiv (by simp)).symm

/-- The differential of the chart at `a`. -/
def chartDeriv (a x : M) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a) x

omit [FiniteDimensional ℝ E] in
/-- The differential of a chart is bijective on its domain. -/
theorem bijective_chartDeriv {a x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) a).source) :
    Bijective (chartDeriv (E := E) a x) := by
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hx
  have h : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a) x) := by
    rw [← he]
    exact e.bijective
  exact h

omit [FiniteDimensional ℝ E] in
/-- The differential of a map read in the chart at `a`. -/
theorem mfderiv_eq_fderiv_comp_chartDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {a x : M} (hx : x ∈ (extChartAt 𝓘(ℝ, E) a).source)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x v =
      fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) a).symm) (extChartAt 𝓘(ℝ, E) a x)
        (chartDeriv a x v) := by
  set c := extChartAt 𝓘(ℝ, E) a
  have ht : c x ∈ c.target := c.map_source hx
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds ht)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (c.symm (c x)) := by rwa [c.left_inv hx]
  have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x :=
    mdifferentiableAt_extChartAt (by simpa [c] using hx)
  have hev : f =ᶠ[𝓝 x] (f ∘ c.symm) ∘ c := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) a).mem_nhds hx] with y hy
    simp [c.left_inv hy]
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (f ∘ c.symm) (c x) := hf'.comp _ hsymm
  rw [hev.mfderiv_eq, mfderiv_comp x h2 hc, mfderiv_eq_fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The differential of a map in the chart at `a` depends continuously on the point. -/
theorem continuousOn_fderiv_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (a : M) :
    ContinuousOn (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) a).symm)) (extChartAt 𝓘(ℝ, E) a).target := by
  have h : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (f ∘ (extChartAt 𝓘(ℝ, E) a).symm)
      (extChartAt 𝓘(ℝ, E) a).target := hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)
  exact h.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target a) (by simp)

/-- **Continuity is read in the ambient space.** -/
theorem IsImmersion.continuousWithinAt_ambient_iff (hι : IsImmersion E ι) {X : Type*}
    [TopologicalSpace X] {s : Set X} {z : X} {p : X → M} {u : X → E}
    (hp : ContinuousWithinAt p s z) :
    ContinuousWithinAt (fun q => ambient ι (p q) (u q)) s z ↔
      ContinuousWithinAt (fun q => (⟨p q, u q⟩ : TangentBundle 𝓘(ℝ, E) M)) s z := by
  set a := p z
  set c := extChartAt 𝓘(ℝ, E) a
  set A : M → E →L[ℝ] W := fun x => fderiv ℝ (ι ∘ c.symm) (c x)
  have hsrc : ∀ᶠ q in 𝓝[s] z, p q ∈ c.source :=
    hp ((isOpen_extChartAt_source a).mem_nhds (mem_extChartAt_source a))
  have hpz : p z ∈ c.source := mem_extChartAt_source a
  have hA : ∀ x ∈ c.source, ∀ v, ambient ι x v = A x (chartDeriv a x v) := fun x hx v =>
    mfderiv_eq_fderiv_comp_chartDeriv hx (hι.1.mdifferentiableAt (by simp)) v
  have hAinj : ∀ x ∈ c.source, Injective (A x) := fun x hx b b' h => by
    obtain ⟨v, rfl⟩ := (bijective_chartDeriv hx).2 b
    obtain ⟨v', rfl⟩ := (bijective_chartDeriv hx).2 b'
    rw [← hA x hx, ← hA x hx] at h
    rw [hι.injective_ambient x h]
  have hAc : ContinuousWithinAt (fun q => A (p q)) s z :=
    ((((continuousOn_fderiv_chart hι.1 a).continuousAt
      ((isOpen_extChartAt_target a).mem_nhds (c.map_source hpz)))).comp
        (continuousAt_extChartAt' hpz)).comp_continuousWithinAt hp
  rw [FiberBundle.continuousWithinAt_totalSpace]
  have hcoord : ∀ x ∈ c.source, ∀ v : E,
      (trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) a ⟨x, v⟩).2 =
        chartDeriv a x v := by
    intro x hx v
    have hx' : x ∈ (chartAt E a).source := by simpa [c] using hx
    rw [show chartDeriv a x v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) a) x v from rfl,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hx']
    exact (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (by exact hx') _).symm
  constructor
  · refine fun h => ⟨hp, ?_⟩
    have h0 : ContinuousWithinAt (fun q => pinv (A (p q))) s z :=
      ContinuousAt.comp_continuousWithinAt (g := pinv) (f := fun q => A (p q))
        (continuousAt_pinv (hAinj _ hpz)) hAc
    have h1 : ContinuousWithinAt (fun q => pinv (A (p q)) (ambient ι (p q) (u q))) s z :=
      h0.clm_apply h
    refine h1.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hsrc] with q hq
      rw [hA _ hq, pinv_apply (hAinj _ hq)]
      exact hcoord _ hq _
    · rw [hA _ hpz, pinv_apply (hAinj _ hpz)]
      exact hcoord _ hpz _
  · rintro ⟨-, h⟩
    refine (hAc.clm_apply h).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hsrc] with q hq
      rw [hcoord _ hq, hA _ hq]
    · rw [hcoord _ hpz, hA _ hpz]

/-- The projection to the tangent spaces is continuous on `M × W`. -/
theorem IsImmersion.continuous_ambient_pull (hι : IsImmersion E ι) :
    Continuous fun q : M × W => ambient ι q.1 (pull (E := E) ι q.1 q.2) := by
  refine continuous_iff_continuousAt.2 fun ⟨a, w⟩ => ?_
  set c := extChartAt 𝓘(ℝ, E) a
  set A : M → E →L[ℝ] W := fun x => fderiv ℝ (ι ∘ c.symm) (c x)
  have hA : ∀ x ∈ c.source, ambient ι x = A x ∘L chartDeriv a x := fun x hx =>
    ContinuousLinearMap.ext fun v =>
      mfderiv_eq_fderiv_comp_chartDeriv hx (hι.1.mdifferentiableAt (by simp)) v
  have hAinj : ∀ x ∈ c.source, Injective (A x) := fun x hx b b' h => by
    obtain ⟨v, rfl⟩ := (bijective_chartDeriv hx).2 b
    obtain ⟨v', rfl⟩ := (bijective_chartDeriv hx).2 b'
    have h' : ambient ι x v = ambient ι x v' := by rw [hA x hx]; exact h
    rw [hι.injective_ambient x h']
  have ha : a ∈ c.source := mem_extChartAt_source a
  have hA1 : ContinuousAt A a :=
    ((continuousOn_fderiv_chart hι.1 a).continuousAt
      ((isOpen_extChartAt_target a).mem_nhds (c.map_source ha))).comp
        (continuousAt_extChartAt' ha)
  have hAc : ContinuousAt (fun q : M × W => A q.1) (a, w) :=
    hA1.comp_of_eq continuousAt_fst rfl
  have h1 : ContinuousAt (fun q : M × W => A q.1 (pinv (A q.1) q.2)) (a, w) :=
    hAc.clm_apply ((ContinuousAt.comp (g := pinv) (f := fun q : M × W => A q.1)
      (continuousAt_pinv (hAinj a ha)) hAc :
        ContinuousAt (fun q : M × W => pinv (A q.1)) (a, w)).clm_apply continuousAt_snd)
  refine h1.congr ?_
  filter_upwards [continuousAt_fst ((isOpen_extChartAt_source a).mem_nhds ha)] with q hq
  show A q.1 (pinv (A q.1) q.2) = ambient ι q.1 (pinv (ambient ι q.1) q.2)
  rw [hA _ hq]
  exact (apply_pinv_comp (hAinj _ hq) (bijective_chartDeriv hq) q.2).symm

/-- A diffeomorphism carries a continuous family of tangent vectors to a continuous family. -/
theorem IsImmersion.continuousWithinAt_ambient_mfderiv (hι : IsImmersion E ι)
    (k : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {X : Type*} [TopologicalSpace X] {s : Set X} {z : X}
    {p : X → M} {u : X → E} (hp : ContinuousWithinAt p s z)
    (hu : ContinuousWithinAt (fun q => ambient ι (p q) (u q)) s z) :
    ContinuousWithinAt
      (fun q => ambient ι (k (p q)) (selfDeriv (E := E) k (p q) (u q))) s z := by
  refine (hι.continuousWithinAt_ambient_iff (p := fun q => k (p q))
    (k.continuous.continuousAt.comp_continuousWithinAt hp)).2 ?_
  exact (k.contMDiff.continuous_tangentMap (by simp)).continuousAt.comp_continuousWithinAt
    ((hι.continuousWithinAt_ambient_iff hp).1 hu)

/-- The image of a vector field under a diffeomorphism. -/
def push (k : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (u : M → E) (y : M) : E :=
  selfDeriv (E := E) k (k.symm y) (u (k.symm y))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The image of a field at an image point. -/
theorem push_apply (k : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (u : M → E) (x : M) :
    push k u (k x) = selfDeriv (E := E) k x (u x) := by
  rw [push, k.symm_apply_apply]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Where the diffeomorphism is the identity nearby, the field does not change. -/
theorem push_eq_of_eventually_eq_id (k : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (u : M → E) {x : M}
    (h : ∀ᶠ y in 𝓝 x, k y = y) : push k u x = u x := by
  have hx : k.symm x = x := by
    conv_lhs => rw [← h.self_of_nhds]
    exact k.symm_apply_apply x
  have h1 : (k : M → M) =ᶠ[𝓝 x] id := h
  rw [push, hx, selfDeriv, h1.mfderiv_eq, mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The image of a field has no new zeros. -/
theorem push_eq_zero_iff (k : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (u : M → E) {y : M} :
    push k u y = 0 ↔ u (k.symm y) = 0 :=
  map_eq_zero_iff (selfDeriv (E := E) k (k.symm y))
    (k.mfderivToContinuousLinearEquiv (by simp) (k.symm y)).injective

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The image of the image is the image under the composite. -/
theorem push_trans (k l : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (u : M → E) :
    push (k.trans l) u = push l (push k u) := by
  funext y
  obtain ⟨x, rfl⟩ := (k.trans l).surjective y
  show push (k.trans l) u ((k.trans l) x) = push l (push k u) (l (k x))
  rw [push_apply, push_apply, push_apply, selfDeriv, show ⇑(k.trans l) = l ∘ k from rfl,
    mfderiv_comp x (l.contMDiff.mdifferentiableAt (by simp))
      (k.contMDiff.mdifferentiableAt (by simp))]
  rfl

/-! ### Deformations -/

/-- The field `u` is deformed to `u'` through fields which vanish only in `Z`. -/
def Deformation (ι : M → W) (Z : Set M) (u u' : M → E) : Prop :=
  ∃ F : ℝ → M → E, Continuous (fun q : ℝ × M => ambient ι q.2 (F q.1 q.2)) ∧
    (∀ t, ∀ x ∉ Z, F t x ≠ 0) ∧ F 0 = u ∧ F 1 = u'

/-- The fields `u` and `v` are homotopic on `A` through fields without zeros. -/
def HomotopicOn (ι : M → W) (A : Set M) (u v : M → E) : Prop :=
  ∃ F : ℝ → M → E, ContinuousOn (fun q : ℝ × M => ambient ι q.2 (F q.1 q.2)) (univ ×ˢ A) ∧
    (∀ t, ∀ x ∈ A, F t x ≠ 0) ∧ ∀ x ∈ A, F 0 x = u x ∧ F 1 x = v x

/-- The reparametrisation of `[0, 1]` by the real line. -/
def clamp (t : ℝ) : ℝ := max 0 (min t 1)

/-- The reparametrisation is continuous. -/
theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

/-- The reparametrisation lands in `[0, 1]`. -/
theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A homotopy given on `[0, 1]` extends to all times. -/
theorem homotopicOn_of_Icc {A : Set M} {u v : M → E} (F : ℝ → M → E)
    (hF : ContinuousOn (fun q : ℝ × M => ambient ι q.2 (F q.1 q.2)) (Icc 0 1 ×ˢ A))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, F t x ≠ 0) (hu : ∀ x ∈ A, F 0 x = u x)
    (hv : ∀ x ∈ A, F 1 x = v x) : HomotopicOn ι A u v :=
  ⟨fun t => F (clamp t),
    hF.comp ((continuous_clamp.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => ⟨clamp_mem _, hq.2⟩,
    fun t x hx => h0 _ (clamp_mem t) x hx,
    fun x hx => ⟨by simpa [clamp] using hu x hx, by simpa [clamp] using hv x hx⟩⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A deformation is a homotopy away from the zeros. -/
theorem Deformation.homotopicOn {Z A : Set M} {u u' : M → E} (h : Deformation ι Z u u')
    (hA : Disjoint A Z) : HomotopicOn ι A u u' :=
  let ⟨F, hF, h0, hu, hv⟩ := h
  ⟨F, hF.continuousOn, fun t x hx => h0 t x (disjoint_left.1 hA hx),
    fun x _ => ⟨congrFun hu x, congrFun hv x⟩⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Deformations compose. -/
theorem Deformation.trans {Z : Set M} {u v w : M → E} (h : Deformation ι Z u v)
    (h' : Deformation ι Z v w) : Deformation ι Z u w := by
  obtain ⟨F, hF, hF0, hFu, hFv⟩ := h
  obtain ⟨G, hG, hG0, hGv, hGw⟩ := h'
  refine ⟨fun t x => if t ≤ 1 / 2 then F (2 * t) x else G (2 * t - 1) x, ?_, fun t x hx => ?_,
    ?_, ?_⟩
  · have hc : Continuous fun q : ℝ × M =>
        if q.1 ≤ 1 / 2 then ambient ι q.2 (F (2 * q.1) q.2)
          else ambient ι q.2 (G (2 * q.1 - 1) q.2) := by
      refine Continuous.if_le
        (hF.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
        (hG.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
          continuous_snd)) continuous_fst continuous_const fun q hq => ?_
      rw [hq]
      norm_num [hFv, hGv]
    refine hc.congr fun q => ?_
    dsimp only
    split_ifs <;> rfl
  · dsimp only
    split_ifs
    exacts [hF0 _ x hx, hG0 _ x hx]
  · funext x
    norm_num [hFu]
  · funext x
    norm_num [hGw]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Deformations can be reversed. -/
theorem Deformation.symm {Z : Set M} {u v : M → E} (h : Deformation ι Z u v) :
    Deformation ι Z v u :=
  let ⟨F, hF, h0, hu, hv⟩ := h
  ⟨fun t => F (1 - t),
    hF.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd :
      Continuous fun q : ℝ × M => ((1 : ℝ) - q.1, q.2)),
    fun t => h0 _, by simpa using hv, by simpa using hu⟩

/-- Diffeomorphisms carry deformations to deformations. -/
theorem Deformation.push (hι : IsImmersion E ι) {Z : Set M} {u v : M → E}
    (h : Deformation ι Z u v) (k : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    Deformation ι (k '' Z) (EulerVect.push k u) (EulerVect.push k v) := by
  obtain ⟨F, hF, h0, hu, hv⟩ := h
  refine ⟨fun t => EulerVect.push k (F t), continuous_iff_continuousAt.2 fun q => ?_,
    fun t y hy => ?_, congrArg (EulerVect.push k) hu, congrArg (EulerVect.push k) hv⟩
  · have hp : Continuous fun q : ℝ × M => (q.1, k.symm q.2) :=
      continuous_fst.prodMk (k.symm.continuous.comp continuous_snd)
    have h1 := hι.continuousWithinAt_ambient_mfderiv k (s := univ) (z := q)
      (p := fun q => k.symm q.2) (u := fun q => F q.1 (k.symm q.2))
      (k.symm.continuous.comp continuous_snd).continuousWithinAt
      (hF.comp hp).continuousWithinAt
    rw [continuousWithinAt_univ] at h1
    simpa [EulerVect.push, k.apply_symm_apply] using h1
  · rw [Ne, push_eq_zero_iff]
    exact h0 t _ fun h => hy ⟨_, h, k.apply_symm_apply y⟩

/-- **Extension of homotopies.**  A homotopy on a closed set away from the zeros extends to a
deformation of the whole field which does not change it near the zeros. -/
theorem IsImmersion.exists_extension [CompactSpace M] [T2Space M] (hι : IsImmersion E ι)
    {Z A : Set M} (hZ : IsClosed Z) (hA : IsClosed A) (hd : Disjoint Z A) {u v : M → E}
    (hu : Continuous fun x => ambient ι x (u x)) (hu0 : ∀ x ∉ Z, u x ≠ 0)
    (h : HomotopicOn ι A u v) :
    ∃ u' : M → E, Continuous (fun x => ambient ι x (u' x)) ∧ EqOn u' v A ∧
      (∀ z ∈ Z, ∀ᶠ x in 𝓝 z, u' x = u x) ∧ Deformation ι Z u u' := by
  obtain ⟨F, hF, hF0, hFe⟩ := h
  set C : Set (ℝ × M) := {(0 : ℝ)} ×ˢ univ ∪ univ ×ˢ A with hC
  have hCc : IsClosed C := (isClosed_singleton.prod isClosed_univ).union (isClosed_univ.prod hA)
  have hg : ContinuousOn (fun q : ℝ × M =>
      if q.1 = 0 then ambient ι q.2 (u q.2) else ambient ι q.2 (F q.1 q.2)) C := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod isClosed_univ)
      (isClosed_univ.prod hA)
    · exact (hu.comp continuous_snd).continuousOn.congr fun q hq => if_pos hq.1
    · refine hF.congr fun q hq => ?_
      dsimp only
      split_ifs with h0
      · rw [h0, (hFe q.2 hq.2).1]
      · rfl
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hCc ⟨_, hg.domRestrict⟩
  have hGC : ∀ q ∈ C, G q =
      if q.1 = 0 then ambient ι q.2 (u q.2) else ambient ι q.2 (F q.1 q.2) := fun q hq =>
    ContinuousMap.congr_fun hG ⟨q, hq⟩
  have hG0 : ∀ x, pull (E := E) ι x (G (0, x)) = u x := fun x => by
    rw [hGC (0, x) (Or.inl ⟨rfl, mem_univ _⟩), if_pos rfl, hι.pull_ambient]
  have hGA : ∀ t, ∀ x ∈ A, pull (E := E) ι x (G (t, x)) = F t x := fun t x hx => by
    rw [hGC (t, x) (Or.inr ⟨mem_univ _, hx⟩)]
    dsimp only
    split_ifs with h0
    · rw [hι.pull_ambient, h0, (hFe x hx).1]
    · rw [hι.pull_ambient]
  set P : ℝ × M → W := fun q => ambient ι q.2 (pull (E := E) ι q.2 (G q)) with hP
  have hPc : Continuous P := hι.continuous_ambient_pull.comp (continuous_snd.prodMk G.continuous)
  obtain ⟨U₁, O, -, hOo, hIU, hAO, hUO⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
    (b := 1)) hA.isCompact (isOpen_ne.preimage hPc) fun q hq => by
      show P q ≠ 0
      rw [hP]
      simp only [ne_eq, hι.ambient_eq_zero_iff]
      rw [show q = (q.1, q.2) from rfl, hGA _ _ hq.2]
      exact hF0 _ _ hq.2
  obtain ⟨U, hUo, hZU, hUA⟩ := normal_exists_closure_subset hZ hA.isOpen_compl
    (disjoint_left.1 hd)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure.union hOo.isClosed_compl) hA
    (disjoint_union_left.2 ⟨disjoint_compl_left.mono_left hUA,
      disjoint_compl_left.mono_right hAO⟩)
  refine ⟨fun x => pull ι x (G (χ x, x)), ?_, fun x hx => ?_, fun z hz => ?_,
    fun t x => pull ι x (G (clamp t * χ x, x)), ?_, fun t x hx => ?_, ?_, ?_⟩
  · exact hPc.comp (χ.continuous.prodMk continuous_id)
  · simp only [hχ1 hx, Pi.one_apply]
    rw [hGA 1 x hx, (hFe x hx).2]
  · filter_upwards [hUo.mem_nhds (hZU hz)] with x hx
    rw [hχ0 (Or.inl (subset_closure hx)), Pi.zero_apply, hG0]
  · exact hPc.comp (((continuous_clamp.comp continuous_fst).mul
      (χ.continuous.comp continuous_snd)).prodMk continuous_snd)
  · by_cases hχ : χ x = 0
    · simpa [hχ, hG0] using hu0 x hx
    · have hxO : x ∈ O := by
        by_contra h
        exact hχ (hχ0 (Or.inr h))
      have hmem : clamp t * χ x ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (clamp_mem t).1 (hχI x).1,
          mul_le_one₀ (clamp_mem t).2 (hχI x).1 (hχI x).2⟩
      intro h0
      exact hUO (mk_mem_prod (hIU hmem) hxO) (show P _ = 0 by simp [hP, h0])
  · funext x
    simp [clamp, hG0]
  · funext x
    simp [clamp]

/-- Fields without zeros joined by a deformation are homologous. -/
theorem Deformation.homologous (hι : IsImmersion E ι) {u v : M → E}
    (h : Deformation ι (∅ : Set M) u v) :
    SmoothEulerStructure.Homologous 𝓘(ℝ, E) (fun x => u x) (fun x => v x) := by
  obtain ⟨F, hF, h0, hu, hv⟩ := h
  refine fun x => ⟨fun t y => F t y, fun q _ => ?_, fun t _ y _ => ⟨h0 t y (notMem_empty y),
    fun hy => ?_⟩, fun y _ => ⟨congrFun hu y, congrFun hv y⟩⟩
  · exact (hι.continuousWithinAt_ambient_iff continuousWithinAt_snd).1 hF.continuousWithinAt
  · exact absurd hy (by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; exact notMem_empty y)

end EulerVect
