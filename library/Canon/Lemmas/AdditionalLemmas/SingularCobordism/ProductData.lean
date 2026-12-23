/-
The product of singular bundle data with a space.
-/
import Canon.Lemmas.AdditionalLemmas.SingularCobordism.ProductDouble
import Canon.Lemmas.Topology.FiberBundle.PrincipalPullback

/-!
# The product of singular bundle data with a space

Let `X` be a space with a homeomorphism onto `T × Y`, and `P` singular bundle data on `(Y, K)` for a
closed set `K`.  The part of `X` over `K` has the product of `T` with the double cover, and the
bundle of `P` pulls back to the doubled space of `X`.  Its reduction is that of `P`, and frames of
the standard form for `P` give such frames for the product.

* `AdditionalLemmas.ProductData.bundle`, `AdditionalLemmas.ProductData.reduction`: the bundle and its
  reduction.
* `AdditionalLemmas.ProductData.total`: the total space is the product of `T` with that of `P`.
* `AdditionalLemmas.ProductData.exists_frames`: frames of the standard form.
-/

open Set Topology MulOpposite InstantonFloer AdditionalLemmas.ProductDouble

noncomputable section

namespace AdditionalLemmas.ProductData

variable {X T Y : Type} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace Y]
  (h : X ≃ₜ T × Y) {K : Set Y} (P : SingularBundleData Y K)

/-- The bundle of singular bundle data, pulled back to the doubled space of the product. -/
def bundle : SO3Bundle (NonHausdorffDouble (over h K) (cover h P.cover)) :=
  P.bundle.pullback ⟨snd h P.cover, continuous_snd h P.cover⟩

/-- The reduction of the pulled-back bundle. -/
def reduction : Set (bundle h P).E := {r | r.1.2 ∈ P.reduction}

/-- The total space of the pulled-back bundle is a product. -/
def total (hK : IsClosed K) : T × P.bundle.E ≃ₜ (bundle h P).E where
  toFun q := ⟨(lift h P.cover q.1 (P.bundle.proj q.2), q.2), (snd_lift h P.cover _ _).symm⟩
  invFun r := ((h r.1.1.proj).1, r.1.2)
  left_inv q := Prod.ext (by
    change (h (lift h P.cover q.1 (P.bundle.proj q.2)).proj).1 = q.1
    rw [proj_lift, h.apply_symm_apply]) rfl
  right_inv r := Subtype.ext (Prod.ext (by
    change lift h P.cover (h r.1.1.proj).1 (P.bundle.proj r.1.2) = r.1.1
    rw [r.2]
    exact lift_snd h P.cover r.1.1) rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ _root_.continuous_snd) _
    exact (continuous_lift h P.cover hK P.isDoubleCover.isCoveringMap.continuous
      P.isDoubleCover.isCoveringMap.isOpenMap).comp (_root_.continuous_fst.prodMk
        (P.bundle.continuous_proj.comp _root_.continuous_snd))
  continuous_invFun := by
    have h1 : Continuous fun q => (homeomorph h P.cover hK P.isDoubleCover q).1 :=
      _root_.continuous_fst.comp (homeomorph h P.cover hK P.isDoubleCover).continuous
    exact (h1.comp (_root_.continuous_fst.comp continuous_subtype_val)).prodMk
      (_root_.continuous_snd.comp continuous_subtype_val)

variable {h P}

/-- The point of the doubled space under a point of the total space. -/
theorem proj_total (hK : IsClosed K) (t : T) (r : P.bundle.E) :
    (bundle h P).proj (total h P hK (t, r)) = lift h P.cover t (P.bundle.proj r) :=
  rfl

/-- The group acts on the second factor of the total space. -/
theorem smul_total (hK : IsClosed K) (t : T) (r : P.bundle.E) (g : SO3) :
    op g • total h P hK (t, r) = total h P hK (t, op g • r) :=
  Subtype.ext (Prod.ext (congrArg (lift h P.cover t) (P.bundle.proj_smul _ r).symm) rfl)

/-- The reduction is that of the second factor. -/
theorem total_mem_reduction (hK : IsClosed K) (t : T) (r : P.bundle.E) :
    total h P hK (t, r) ∈ reduction h P ↔ r ∈ P.reduction :=
  Iff.rfl

/-- The reduction has local frames. -/
theorem locallyTrivial_reduction (r : (bundle h P).E) (hr : r ∈ reduction h P) :
    ∃ V ∈ 𝓝 ((bundle h P).proj r), ∃ σ : V → (bundle h P).E, Continuous σ ∧
      ∀ v, (bundle h P).proj (σ v) = v ∧
        ∀ g : SO3, op g • σ v ∈ reduction h P ↔ g ∈ lineStabilizer := by
  obtain ⟨W, hW, τ, hτ, hp, hs, -, hm⟩ := P.locallyTrivial_reduction r.1.2 hr
  refine ⟨snd h P.cover ⁻¹' W, (continuous_snd h P.cover).continuousAt.preimage_mem_nhds ?_,
    fun v => ⟨(v.1, τ (⟨snd h P.cover v.1, v.2⟩, 1)), hp _ _⟩, ?_, fun v => ⟨rfl, fun g => ?_⟩⟩
  · have h1 : snd h P.cover r.1.1 = P.bundle.proj r.1.2 := r.2.symm
    change W ∈ 𝓝 (snd h P.cover r.1.1)
    rwa [h1]
  · refine Continuous.subtype_mk (continuous_subtype_val.prodMk (hτ.continuous.comp ?_)) _
    exact (((continuous_snd h P.cover).comp continuous_subtype_val).subtype_mk _).prodMk
      continuous_const
  · change op g • τ (⟨snd h P.cover v.1, v.2⟩, 1) ∈ P.reduction ↔ _
    rw [← hs, one_mul]
    exact hm _ g

/-- **Frames of the product.**  Frames over the two sheets through a part `V` of `Y` that are
adapted to the reduction and differ off `K` by the clutching of a function `z` give such frames over
the part of `X` over `V`. -/
theorem exists_frames (hK : IsClosed K) {V : Set Y} {z : Y → ℂ} {τ : Bool → V × SO3 → P.bundle.E}
    (hτ : ∀ b, IsOpenEmbedding (τ b)) (hp : ∀ b y g, (P.bundle.proj (τ b (y, g))).proj = y)
    (hne : ∀ y : V, (y : Y) ∈ K → P.bundle.proj (τ true (y, 1)) ≠ P.bundle.proj (τ false (y, 1)))
    (he : ∀ b y g k, τ b (y, g * k) = op k • τ b (y, g))
    (hr : ∀ b y g, τ b (y, g) ∈ P.reduction ↔ g ∈ lineStabilizer)
    (hc : ∀ (y : V) g, (y : Y) ∉ K → τ false (y, g) = τ true (y, clutchingMap (z y) * g)) :
    ∃ τ' : Bool → over h V × SO3 → (bundle h P).E, (∀ b, IsOpenEmbedding (τ' b)) ∧
      (∀ b y g, ((bundle h P).proj (τ' b (y, g))).proj = y) ∧
      (∀ y : over h V, (y : X) ∈ over h K →
        (bundle h P).proj (τ' true (y, 1)) ≠ (bundle h P).proj (τ' false (y, 1))) ∧
      (∀ b y g k, τ' b (y, g * k) = op k • τ' b (y, g)) ∧
      (∀ b y g, τ' b (y, g) ∈ reduction h P ↔ g ∈ lineStabilizer) ∧
      ∀ (y : over h V) g, (y : X) ∉ over h K →
        τ' false (y, g) = τ' true (y, clutchingMap (z (h y).2) * g) := by
  let ρ : over h V × SO3 ≃ₜ T × (V × SO3) :=
    ((overHomeomorph h).symm.prodCongr (.refl SO3)).trans (.prodAssoc T V SO3)
  refine ⟨fun b q => total h P hK ((ρ q).1, τ b (ρ q).2), fun b => ?_, fun b y g => ?_,
    fun y hy hyy => ?_, fun b y g k => ?_, fun b y g => hr b _ g, fun y g hy => ?_⟩
  · exact (total h P hK).isOpenEmbedding.comp
      ((IsOpenEmbedding.id.prodMap (hτ b)).comp ρ.isOpenEmbedding)
  · rw [proj_total, proj_lift]
    change h.symm ((h y).1, (P.bundle.proj (τ b (⟨(h y).2, y.2⟩, g))).proj) = y
    rw [hp, Prod.mk.eta, h.symm_apply_apply]
  · have h1 := congrArg (snd h P.cover) hyy
    rw [proj_total, proj_total, snd_lift, snd_lift] at h1
    exact hne ⟨(h y).2, y.2⟩ hy h1
  · rw [smul_total]
    exact congrArg (fun r => total h P hK ((h y).1, r)) (he b _ g k)
  · exact congrArg (fun r => total h P hK ((h y).1, r)) (hc ⟨(h y).2, y.2⟩ g hy)

end AdditionalLemmas.ProductData
