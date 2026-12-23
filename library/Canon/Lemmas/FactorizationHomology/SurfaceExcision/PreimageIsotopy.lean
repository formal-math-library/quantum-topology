/-
Isotopies of the preimages of intervals along a product structure over the interior.
-/
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.FactorizationHomology.SurfaceFactor
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.FamilyIsotopy
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalPush
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.CircleExp

/-!
# Pushing preimages of intervals

Let `p` be a real function on a surface with values in an interval `J` and suppose that over the
interior of `J` it is the projection of a product `Y × interior J`.  An increasing map of a
basic interval into itself that is the identity near the end of `J` gives an embedding of the
preimage of the interval in itself, isotopic to the identity: it moves the points along the lines
of the product and is the identity over the end.

* `FactorizationHomology.Surface.exists_push_hom`: the embedding of the preimage of a disc-like
  set and its isotopy to the identity.
-/

universe u

open CategoryTheory Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

/-- A continuous map that a local diffeomorphism turns into a local diffeomorphism is one. -/
theorem isLocalDiffeomorphAt_of_comp_left {E E' E'' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {I'' : ModelWithCorners ℝ E'' H''} {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] [TopologicalSpace C] [ChartedSpace H'' C]
    {g : B → C} {f : A → B} {x : A} (hg : IsLocalDiffeomorphAt I' I'' ∞ g (f x))
    (hf : ContinuousAt f x) (h : IsLocalDiffeomorphAt I I'' ∞ (g ∘ f) x) :
    IsLocalDiffeomorphAt I I' ∞ f x := by
  have h1 := h.comp I' B (g := hg.localInverse) hg.localInverse_isLocalDiffeomorphAt
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
  filter_upwards [hf.preimage_mem_nhds
    (hg.localInverse.open_target.mem_nhds hg.localInverse_mem_target)] with y hy
  exact hg.localInverse_left_inv hy

/-- An increasing map is a local diffeomorphism of the line. -/
theorem IncreasingMap.isLocalDiffeomorph (a : IncreasingMap) :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (a : ℝ → ℝ) := fun x => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => a.contDiff.contMDiff.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv, (a.hasDerivAt x).hasFDerivAt.fderiv]
  change Function.Bijective fun v : ℝ => v • deriv a x
  exact ⟨fun v w h => mul_right_cancel₀ (a.deriv_pos x).ne' h,
    fun w => ⟨w / deriv a x, div_mul_cancel₀ w (a.deriv_pos x).ne'⟩⟩

namespace IntervalOp

variable {k : ℕ} {J : Set ℝ} (B : Fin k → Set ℝ) (ψ : Fin k → IncreasingMap)

/-- The time of a push, a point of the unit interval that goes smoothly from `0` to `1`. -/
def pushTime (t : ℝ) : unitInterval :=
  ⟨Real.smoothTransition t, Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

open scoped Classical in
/-- The push of the line at the time `t`: on the interval `B i` the convex combination of the
identity and `ψ i`, and the identity outside the intervals. -/
def pushMap (t x : ℝ) : ℝ :=
  if h : ∃ i, x ∈ B i then IncreasingMap.mix (pushTime t) IncreasingMap.id (ψ h.choose) x else x

variable {B ψ}

/-- The push on one of the intervals. -/
theorem pushMap_of_mem (hd : Pairwise (Function.onFun Disjoint B)) {i : Fin k} {x : ℝ}
    (hx : x ∈ B i) (t : ℝ) :
    pushMap B ψ t x = IncreasingMap.mix (pushTime t) IncreasingMap.id (ψ i) x := by
  have h : ∃ i, x ∈ B i := ⟨i, hx⟩
  have hi : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) h.choose_spec hx
  rw [pushMap, dif_pos h, hi]

/-- The push outside the intervals. -/
theorem pushMap_of_notMem {x : ℝ} (hx : ∀ i, x ∉ B i) (t : ℝ) : pushMap B ψ t x = x := by
  rw [pushMap, dif_neg (not_exists.2 hx)]

/-- A convex combination of a point and a point of the same interval lies in the interval. -/
theorem mix_mem {A : Set ℝ} (hA : A.OrdConnected) {a : IncreasingMap} {x : ℝ} (hx : x ∈ A)
    (hax : a x ∈ A) (t : unitInterval) : IncreasingMap.mix t IncreasingMap.id a x ∈ A :=
  hA.convex hx hax (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))

/-- The push keeps each interval. -/
theorem pushMap_mem (hB : ∀ i, IsBasic J (B i)) (hd : Pairwise (Function.onFun Disjoint B))
    (hψ : ∀ i, ∀ x ∈ B i, ψ i x ∈ B i) {i : Fin k} {x : ℝ} (hx : x ∈ B i) (t : ℝ) :
    pushMap B ψ t x ∈ B i := by
  rw [pushMap_of_mem hd hx]
  exact mix_mem (hB i).2.2.1 hx (hψ i x hx) _

/-- The push keeps the interior of `J` when it fixes the end points. -/
theorem pushMap_mem_interior (hJ : J.OrdConnected)
    (hd : Pairwise (Function.onFun Disjoint B)) (hψ : ∀ i, ∀ x ∈ B i, ψ i x ∈ B i)
    (hfix : ∀ i, ∀ x ∈ B i, x ∉ interior J → ∀ᶠ y in 𝓝 x, ψ i y = y) {x : ℝ}
    (hx : x ∈ interior J) (t : ℝ) : pushMap B ψ t x ∈ interior J := by
  by_cases h : ∃ i, x ∈ B i
  · obtain ⟨i, hi⟩ := h
    rw [pushMap_of_mem hd hi]
    refine mix_mem hJ.convex.interior.ordConnected hx (not_not.1 fun hc => hc ?_) _
    have h1 := (hfix i _ (hψ i x hi) hc).self_of_nhds
    rwa [(ψ i).injective h1]
  · rw [pushMap_of_notMem (not_exists.1 h)]
    exact hx

/-- The push fixes the points of the intervals outside the interior of `J`. -/
theorem pushMap_eq_self (hd : Pairwise (Function.onFun Disjoint B))
    (hfix : ∀ i, ∀ x ∈ B i, x ∉ interior J → ∀ᶠ y in 𝓝 x, ψ i y = y) {x : ℝ}
    (hx : x ∉ interior J) (t : ℝ) : pushMap B ψ t x = x := by
  by_cases h : ∃ i, x ∈ B i
  · obtain ⟨i, hi⟩ := h
    rw [pushMap_of_mem hd hi, IncreasingMap.mix_apply, IncreasingMap.id_apply,
      (hfix i x hi hx).self_of_nhds]
    ring
  · exact pushMap_of_notMem (not_exists.1 h) t

/-- The push is injective on the union of the intervals. -/
theorem injOn_pushMap (hB : ∀ i, IsBasic J (B i)) (hd : Pairwise (Function.onFun Disjoint B))
    (hψ : ∀ i, ∀ x ∈ B i, ψ i x ∈ B i) (t : ℝ) : InjOn (pushMap B ψ t) (⋃ i, B i) := by
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 hy
  have h1 := pushMap_mem hB hd hψ hi t
  have h2 := pushMap_mem hB hd hψ hj t
  rw [hxy] at h1
  obtain rfl : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) h1 h2
  rw [pushMap_of_mem hd hi, pushMap_of_mem hd hj] at hxy
  exact (IncreasingMap.mix _ _ _).injective hxy

end IntervalOp

namespace Surface

open IntervalOp

variable {s : Bool} {M : Surface.{u} s} {J : Set ℝ} {p : C(M, ℝ)}
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 1) Y]

/-- Let `p` be, over the interior of the interval `J`, the projection of a product, and let
increasing maps send each of finitely many disjoint basic intervals into itself and be the
identity near the ends of `J`.  Then the preimage `V` of the union of the intervals has an
embedding in itself, isotopic to the identity, whose image is the preimage of the images of the
intervals. -/
theorem exists_push_hom (hJ : J.OrdConnected)
    (e : Diffeomorph ((𝓡∂ 1).prod 𝓘(ℝ)) M.corners
      (Y × (⟨interior J, isOpen_interior⟩ : Opens ℝ))
      (⟨p ⁻¹' interior J, isOpen_interior.preimage p.continuous⟩ : Opens M) ∞)
    (he : ∀ y, p (e y).1 = y.2.1) (hp : ∀ x, p x ∈ J) {k : ℕ} {B : Fin k → Set ℝ}
    (hB : ∀ i, IsBasic J (B i)) (hd : Pairwise (Function.onFun Disjoint B))
    {ψ : Fin k → IncreasingMap} (hψ : ∀ i, ∀ x ∈ B i, ψ i x ∈ B i)
    (hfix : ∀ i, ∀ x ∈ B i, x ∉ interior J → ∀ᶠ y in 𝓝 x, ψ i y = y)
    {V : Opens M} (hV : (V : Set M) = p ⁻¹' ⋃ i, B i) :
    ∃ h : M.restrict V ⟶ M.restrict V, Joined (𝟙 _) h ∧
      range (Hom.toContinuousMap h) = {x | p x.1 ∈ ⋃ i, ψ i '' B i} := by
  classical
  let Jo : Opens ℝ := ⟨interior J, isOpen_interior⟩
  let W : Opens M := ⟨p ⁻¹' interior J, isOpen_interior.preimage p.continuous⟩
  let E : Y × Jo → M := fun q => (e q).1
  let c : ℝ → Jo → Jo := fun t y =>
    ⟨pushMap B ψ t y.1, pushMap_mem_interior hJ hd hψ hfix y.2 t⟩
  let G : ℝ → M → M := fun t x =>
    if hx : p x ∈ interior J then E ((e.symm ⟨x, hx⟩).1, c t (e.symm ⟨x, hx⟩).2) else x
  have hsymm : ∀ (x : M) (hx : p x ∈ interior J), (e.symm ⟨x, hx⟩).2.1 = p x := fun x hx => by
    rw [← he, e.apply_symm_apply]
  have hGE : ∀ t q, G t (E q) = E (q.1, c t q.2) := fun t q => by
    have hq : p (E q) ∈ interior J := (e q).2
    simp only [G, dif_pos hq]
    rw [show (⟨E q, hq⟩ : W) = e q from rfl, e.symm_apply_apply]
  have hpG : ∀ t x, p (G t x) = pushMap B ψ t (p x) := fun t x => by
    by_cases hx : p x ∈ interior J
    · simp only [G, dif_pos hx, E]
      rw [he]
      change pushMap B ψ t (e.symm ⟨x, hx⟩).2.1 = _
      rw [hsymm x hx]
    · simp only [G, dif_neg hx]
      exact (pushMap_eq_self hd hfix hx t).symm
  have hmemV : ∀ x : V, ∃ i, p x.1 ∈ B i := fun x => mem_iUnion.1 (hV.le x.2)
  have hGV : ∀ t (x : V), G t x.1 ∈ V := fun t x => hV.ge (by
    obtain ⟨i, hi⟩ := hmemV x
    exact mem_iUnion.2 ⟨i, by rw [hpG]; exact pushMap_mem hB hd hψ hi t⟩)
  let F : ℝ → V → V := fun t x => ⟨G t x.1, hGV t x⟩
  have hnhds : ∀ (x : V) i, p x.1 ∈ B i → ∀ᶠ y : V in 𝓝 x, p y.1 ∈ B i := fun x i hi => by
    obtain ⟨O, hO, hBO⟩ := (hB i).2.2.2.1
    rw [hBO] at hi ⊢
    filter_upwards [(p.continuous.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
      (hO.mem_nhds hi.1)] with y hy
    exact ⟨hy, hp _⟩
  have hnJo : ∀ (y : Jo) i, y.1 ∈ B i → ∀ᶠ z : Jo in 𝓝 y, z.1 ∈ B i := fun y i hi => by
    obtain ⟨O, hO, hBO⟩ := (hB i).2.2.2.1
    rw [hBO] at hi ⊢
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hO.mem_nhds hi.1)]
      with z hz
    exact ⟨hz, interior_subset z.2⟩
  have hGfix : ∀ (x : V), p x.1 ∉ interior J →
      ∀ᶠ y : V in 𝓝 x, ∀ t, G t y.1 = y.1 := fun x hx => by
    obtain ⟨i, hi⟩ := hmemV x
    filter_upwards [hnhds x i hi, ((p.continuous.comp continuous_subtype_val).continuousAt
      (x := x)).eventually (hfix i _ hi hx)] with y hyi hyψ t
    have h1 : pushMap B ψ t (p y.1) = p y.1 := by
      rw [pushMap_of_mem hd hyi, IncreasingMap.mix_apply, IncreasingMap.id_apply]
      simp only [Function.comp_apply] at hyψ
      rw [hyψ]
      ring
    by_cases hy : p y.1 ∈ interior J
    · simp only [G, dif_pos hy, E]
      have h2 : c t (e.symm ⟨y.1, hy⟩).2 = (e.symm ⟨y.1, hy⟩).2 := Subtype.ext (by
        change pushMap B ψ t (e.symm ⟨y.1, hy⟩).2.1 = _
        rw [hsymm, h1])
      rw [h2]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    · simp only [G, dif_neg hy]
  -- the push is smooth
  have hsmooth : ContMDiff (𝓘(ℝ).prod M.corners) M.corners ∞ (Function.uncurry F) := by
    rintro ⟨t₀, x₀⟩
    refine (ContMDiffAt.subtypeVal_comp_iff V _ _).1 ?_
    by_cases hx : p x₀.1 ∈ interior J
    · obtain ⟨i, hi⟩ := hmemV x₀
      let L : M → Y × Jo := fun x =>
        if h : p x ∈ interior J then e.symm ⟨x, h⟩ else e.symm ⟨x₀.1, hx⟩
      have hL : ContMDiffAt M.corners ((𝓡∂ 1).prod 𝓘(ℝ)) ∞ L x₀.1 := by
        refine contMDiffAt_subtype_iff (U := W) (x := ⟨x₀.1, hx⟩).1 ?_
        exact e.symm.contMDiff.contMDiffAt.congr_of_eventuallyEq
          (Eventually.of_forall fun w => by
            simp only [L, dif_pos (show p w.1 ∈ interior J from w.2)])
      have hLx : (L x₀.1).2.1 = p x₀.1 := by
        simp only [L, dif_pos hx]
        exact hsymm _ hx
      have hc : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (Function.uncurry c)
          (t₀, (L x₀.1).2) := by
        refine (ContMDiffAt.subtypeVal_comp_iff Jo _ _).1 ?_
        have hev : ∀ᶠ q : ℝ × Jo in 𝓝 (t₀, (L x₀.1).2), q.2.1 ∈ B i :=
          continuous_snd.continuousAt.eventually (hnJo _ i (by rw [hLx]; exact hi))
        have hg : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
            (1 - Real.smoothTransition q.1) * q.2 + Real.smoothTransition q.1 * ψ i q.2 :=
          ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
            contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
              ((ψ i).contDiff.comp contDiff_snd))
        have hsub : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
            (fun q : ℝ × Jo => ((q.1, q.2.1) : ℝ × ℝ)) (t₀, (L x₀.1).2) :=
          (contMDiffAt_fst).prodMk_space
            (contMDiff_subtype_val.contMDiffAt.comp _ contMDiffAt_snd)
        refine (hg.contMDiff.contMDiffAt.comp _ hsub).congr_of_eventuallyEq ?_
        filter_upwards [hev] with q hq
        exact pushMap_of_mem hd hq q.1
      have hL' : ContMDiffAt (𝓘(ℝ).prod M.corners) ((𝓡∂ 1).prod 𝓘(ℝ)) ∞
          (fun q : ℝ × V => L q.2.1) (t₀, x₀) :=
        (hL.comp x₀ contMDiff_subtype_val.contMDiffAt).comp (t₀, x₀) contMDiffAt_snd
      have hE : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ)) M.corners ∞ E :=
        contMDiff_subtype_val.comp e.contMDiff
      have hpair : ContMDiffAt (𝓘(ℝ).prod M.corners) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
          (fun q : ℝ × V => (q.1, (L q.2.1).2)) (t₀, x₀) :=
        contMDiffAt_fst.prodMk (contMDiffAt_snd.comp _ hL')
      have hcomp : ContMDiffAt (𝓘(ℝ).prod M.corners) M.corners ∞
          (fun q : ℝ × V => E ((L q.2.1).1, Function.uncurry c (q.1, (L q.2.1).2))) (t₀, x₀) :=
        hE.contMDiffAt.comp _ ((contMDiffAt_fst.comp _ hL').prodMk
          (hc.comp_of_eq hpair rfl))
      refine hcomp.congr_of_eventuallyEq ?_
      have hW : ∀ᶠ q : ℝ × V in 𝓝 (t₀, x₀), p q.2.1 ∈ interior J :=
        (p.continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousAt.eventually
          (isOpen_interior.mem_nhds hx)
      filter_upwards [hW] with q hq
      change G q.1 q.2.1 = _
      simp only [G, L, dif_pos hq]
      rfl
    · refine (contMDiff_subtype_val.contMDiffAt.comp (t₀, x₀)
        contMDiffAt_snd).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hGfix x₀ hx)] with q hq
      exact hq q.1
  have hFc : ∀ t, Continuous (F t) := fun t =>
    hsmooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hval : IsLocalDiffeomorph M.corners M.corners ∞ (Subtype.val : V → M) :=
    isLocalDiffeomorph_opens_val V
  have hemb : ∀ t, Function.Injective (F t) ∧ IsLocalDiffeomorph M.corners M.corners ∞ (F t) := by
    refine fun t => ⟨fun x y hxy => Subtype.ext ?_, fun x => ?_⟩
    · have h1 : G t x.1 = G t y.1 := congrArg Subtype.val hxy
      have h2 : p x.1 = p y.1 := injOn_pushMap hB hd hψ t (hV.le x.2) (hV.le y.2)
        (by rw [← hpG, ← hpG, h1])
      by_cases hx : p x.1 ∈ interior J
      · have hy : p y.1 ∈ interior J := h2 ▸ hx
        simp only [G, dif_pos hx, dif_pos hy, E] at h1
        have h3 := congrArg Prod.fst (e.injective (Subtype.ext h1))
        have h4 : e.symm ⟨x.1, hx⟩ = e.symm ⟨y.1, hy⟩ :=
          Prod.ext h3 (Subtype.ext (by rw [hsymm, hsymm, h2]))
        exact congrArg (fun w : W => (w : M)) (e.symm.injective h4)
      · have hy : p y.1 ∉ interior J := h2 ▸ hx
        simpa only [G, dif_neg hx, dif_neg hy] using h1
    · refine isLocalDiffeomorphAt_of_comp_left (hval _) (hFc t).continuousAt ?_
      change IsLocalDiffeomorphAt _ _ ∞ (G t ∘ Subtype.val) x
      by_cases hx : p x.1 ∈ interior J
      · refine IsLocalDiffeomorphAt.comp M.corners M (hval x) ?_
        obtain ⟨q, hq⟩ : ∃ q, E q = x.1 :=
          ⟨e.symm ⟨x.1, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
        have hE : IsLocalDiffeomorphAt ((𝓡∂ 1).prod 𝓘(ℝ)) M.corners ∞ E q :=
          (e.isLocalDiffeomorph q).comp M.corners M (isLocalDiffeomorph_opens_val W _)
        obtain ⟨i, hi⟩ := hmemV x
        have hq2 : q.2.1 ∈ B i := by
          rw [← he q]
          change p (E q) ∈ B i
          rwa [hq]
        have hcd : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (c t) q.2 := by
          have hvalJ : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : Jo → ℝ) :=
            isLocalDiffeomorph_opens_val Jo
          have hmix : Continuous fun y : Jo => IncreasingMap.mix (pushTime t) IncreasingMap.id
              (ψ i) y.1 :=
            (IncreasingMap.mix _ _ _).contDiff.continuous.comp continuous_subtype_val
          have hev : (fun y : Jo => IncreasingMap.mix (pushTime t) IncreasingMap.id (ψ i) y.1)
              =ᶠ[𝓝 q.2] fun y => (c t y).1 := by
            filter_upwards [hnJo q.2 i hq2] with y hy
            exact (pushMap_of_mem hd hy t).symm
          refine isLocalDiffeomorphAt_of_comp_left (hvalJ _) ?_
            (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
              ((hvalJ q.2).comp 𝓘(ℝ) ℝ ((IncreasingMap.mix _ _ _).isLocalDiffeomorph _)) hev)
          exact Topology.IsInducing.subtypeVal.continuousAt_iff.2
            (hmix.continuousAt.congr hev)
        rw [← hq]
        refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hE
          (j' := fun r => E (r.1, c t r.2)) ?_ (Eventually.of_forall (hGE t))
        exact (IsLocalDiffeomorphAt.prodMap
          ((Diffeomorph.refl (𝓡∂ 1) Y ∞).isLocalDiffeomorph q.1) hcd).comp M.corners M
            ((e.isLocalDiffeomorph _).comp M.corners M (isLocalDiffeomorph_opens_val W _))
      · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hval x) ?_
        filter_upwards [hGfix x hx] with y hy
        exact (hy t).symm
  have h0 : ∀ x, F 0 x = x := fun x => Subtype.ext (by
    change G 0 x.1 = x.1
    obtain ⟨i, hi⟩ := hmemV x
    have h1 : pushMap B ψ 0 (p x.1) = p x.1 := by
      rw [pushMap_of_mem hd hi, IncreasingMap.mix_apply, IncreasingMap.id_apply]
      simp [pushTime]
    by_cases hx : p x.1 ∈ interior J
    · simp only [G, dif_pos hx, E]
      have h2 : c 0 (e.symm ⟨x.1, hx⟩).2 = (e.symm ⟨x.1, hx⟩).2 := Subtype.ext (by
        change pushMap B ψ 0 (e.symm ⟨x.1, hx⟩).2.1 = _
        rw [hsymm, h1])
      rw [h2]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    · simp only [G, dif_neg hx])
  obtain ⟨h, hh, hj⟩ := exists_hom_joined (M := M.restrict V) (F := F) hsmooth hemb h0
  refine ⟨h, hj, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := hmemV x
    refine mem_iUnion.2 ⟨i, p x.1, hi, ?_⟩
    rw [hh]
    change _ = p (G 1 x.1)
    rw [hpG, pushMap_of_mem hd hi, IncreasingMap.mix_apply]
    simp [pushTime]
  · obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.1 hy
    have h1 : pushMap B ψ 1 z = p y.1 := by
      rw [pushMap_of_mem hd hz, IncreasingMap.mix_apply]
      simp [pushTime, hzy]
    by_cases hzi : z ∈ interior J
    · have hy' : p y.1 ∈ interior J :=
        h1 ▸ pushMap_mem_interior hJ hd hψ hfix hzi 1
      let x₁ : M := E ((e.symm ⟨y.1, hy'⟩).1, ⟨z, hzi⟩)
      have hx₁ : x₁ ∈ V := hV.ge (mem_iUnion.2 ⟨i, by
        change p (e _).1 ∈ B i
        rw [he]
        exact hz⟩)
      refine ⟨⟨x₁, hx₁⟩, (hh _).trans (Subtype.ext ?_)⟩
      change G 1 x₁ = y.1
      rw [hGE]
      have h2 : c 1 ⟨z, hzi⟩ = (e.symm ⟨y.1, hy'⟩).2 := Subtype.ext (by rw [hsymm]; exact h1)
      simp only [E, h2]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    · have hzy' : p y.1 = z := h1.symm.trans (pushMap_eq_self hd hfix hzi 1)
      refine ⟨y, (hh _).trans (Subtype.ext ?_)⟩
      change G 1 y.1 = y.1
      simp only [G, dif_neg (hzy' ▸ hzi)]

end Surface

end FactorizationHomology
