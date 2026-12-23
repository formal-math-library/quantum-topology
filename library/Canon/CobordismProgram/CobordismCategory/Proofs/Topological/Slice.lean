import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.FibreComp
import Canon.CobordismSingularities.Structured.Proofs.Extend.FibreDiffeo

/-!
# Graph points of fibrewise submanifolds

Over a point `x` of a vector space `F` a submanifold of `E` has a graph point in a compact set `K`
when a linear map `E → F` takes just one of its points in `K` to `x`, and this point lies in the
interior of `K` and has a tangent space injective over `F`.  For a family of submanifolds such
points persist when `x` and the parameter move, and give a map which is smooth along the fibres.

## Main definitions

* `CobordismProgram.Topological.slice S s`: the member of a family of sets at a parameter.
* `CobordismProgram.Topological.IsGraphPoint`: graph points.

## Main results

* `CobordismProgram.Topological.exists_coordinate`: projections injective on tangent spaces.
* `CobordismProgram.Topological.IsGraphPoint.exists_graph`: graph points persist.
* `CobordismProgram.Topological.isOpen_setOf_isGraphPoint`: they persist over compact sets.
-/

open Set Filter Canon.Bordism CobordismSingularities.Extend
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Topological

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Type*}
  [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

/-- The slice of a family of sets at a parameter. -/
def slice (S : Set (E × P)) (s : P) : Set E := {e | (e, s) ∈ S}

/-- Some projection onto a subspace of dimension `d` is injective on the tangent space. -/
theorem exists_coordinate (hS : IsFibrewiseSubmanifold d S) {p : E × P} (hp : p ∈ S) :
    ∃ (T : Submodule ℝ E) (π : E →L[ℝ] T), Module.finrank ℝ T = d ∧ (∀ x : T, π x = x) ∧
      InjOn π (Submodule.span ℝ (tangentConeAt ℝ (slice S p.2) p.1)) := by
  obtain ⟨Φ, L, hpΦ, hL, hfst, hs, hs', hmem⟩ := hS p hp
  have hΦ : ∀ e, (e, p.2) ∈ Φ.source → ((Φ (e, p.2)).1, p.2) = Φ (e, p.2) := fun e he ↦
    Prod.ext rfl (hfst _ he).symm
  have hev : ∀ᶠ e in 𝓝 p.1, (e, p.2) ∈ Φ.source :=
    (Φ.open_source.preimage (Continuous.prodMk_left p.2)).mem_nhds hpΦ
  have h₁ := ((hs.1 p hpΦ).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((hs'.1 _ (Φ.map_source hpΦ)).differentiableAt (by simp)).hasFDerivAt
  rw [hfst p hpΦ] at h₂
  set A := fderiv ℝ (fun e ↦ (Φ (e, p.2)).1) p.1
  have hid := (h₂.comp p.1 h₁).congr_of_eventuallyEq (f₁ := id) (hev.mono fun e he ↦ by
    simp [hΦ e he, Φ.left_inv he])
  have hinj : Function.Injective A := Function.LeftInverse.injective
    (g := fderiv ℝ (fun e ↦ (Φ.symm (e, p.2)).1) (Φ p).1)
      (DFunLike.congr_fun (hid.unique (hasFDerivAt_id p.1)))
  have hmaps : ∀ u ∈ Submodule.span ℝ (tangentConeAt ℝ (slice S p.2) p.1), A u ∈ L := by
    obtain ⟨κ, hκ⟩ := exists_projection L
    let κ' : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - L.subtypeL.comp κ
    have hκ' : ∀ x, κ' x = 0 ↔ x ∈ L := fun x ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ sub_eq_zero.2 (congrArg Subtype.val (hκ ⟨x, h⟩)).symm⟩
      rw [show x = (κ x : E) from sub_eq_zero.1 h]
      exact (κ x).2
    have hc : HasFDerivWithinAt (fun e ↦ κ' (Φ (e, p.2)).1) (κ'.comp A) (slice S p.2) p.1 :=
      (κ'.hasFDerivAt.comp p.1 h₁).hasFDerivWithinAt
    have h0 : HasFDerivWithinAt (fun e ↦ κ' (Φ (e, p.2)).1) 0 (slice S p.2) p.1 :=
      (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : E) p.1 _).congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.2 (hev.mono fun e he heS ↦ (hκ' _).2 ((hmem _ he).1 heS)))
        ((hκ' _).2 ((hmem _ hpΦ).1 hp))
    have h : EqOn (κ'.comp A).toLinearMap (0 : E →ₗ[ℝ] E)
      (tangentConeAt ℝ (slice S p.2) p.1) := hc.unique_on h0
    exact fun u hu ↦ (hκ' _).1 (LinearMap.eqOn_span' h hu)
  obtain ⟨π, hπ⟩ := exists_projection (L.comap A.toLinearMap)
  refine ⟨L.comap A.toLinearMap, π, ?_, hπ, fun u hu u' hu' h ↦ ?_⟩
  · rw [(Submodule.equivMapOfInjective A.toLinearMap hinj _).finrank_eq,
      Submodule.map_comap_eq_of_surjective (LinearMap.surjective_of_injective hinj), hL]
  · have h' : ((π u : L.comap A.toLinearMap) : E) = π u' := congrArg Subtype.val h
    rwa [hπ ⟨u, hmaps u hu⟩, hπ ⟨u', hmaps u' hu'⟩] at h'

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Near each point a fibrewise submanifold is a graph over every space of its dimension to which
its tangent space there goes injectively. -/
theorem exists_graph (hS : IsFibrewiseSubmanifold d S) (hF : Module.finrank ℝ F = d)
    (π : E →L[ℝ] F) {p : E × P} (hp : p ∈ S)
    (hinj : InjOn π (Submodule.span ℝ (tangentConeAt ℝ (slice S p.2) p.1))) :
    ∃ (N : Set (E × P)) (N' : Set (F × P)) (g : F × P → E), IsOpen N ∧ IsOpen N' ∧ p ∈ N ∧
      IsSmoothAlongFibres g N' ∧ (∀ y ∈ N', (g y, y.2) ∈ S ∧ π (g y) = y.1) ∧
      ∀ z ∈ S ∩ N, (π z.1, z.2) ∈ N' ∧ g (π z.1, z.2) = z.1 := by
  have huniv : IsFibrewiseSubmanifold d (univ : Set (F × P)) := fun q _ ↦
    ⟨.refl _, ⊤, mem_univ _, (finrank_top ℝ F).trans hF, fun _ _ ↦ rfl,
      isSmoothAlongFibres_linear (ContinuousLinearMap.id ℝ F),
      isSmoothAlongFibres_linear (ContinuousLinearMap.id ℝ F), fun _ _ ↦ by simp⟩
  have hd : fibreDeriv (fun q : E × P ↦ π q.1) p = π := π.fderiv
  obtain ⟨N, N', g, hN, hN', hpN, hg, h₁, h₂, h₃⟩ := exists_local_inverse hS huniv isOpen_univ
    (isSmoothAlongFibres_linear π) (subset_univ _) (fun _ _ ↦ mem_univ _) hp (hd.symm ▸ hinj)
  exact ⟨N, N', g, hN, hN', hpN, hg, fun y hy ↦ ⟨(h₁ y hy).1, h₂ y ⟨mem_univ _, hy⟩⟩, h₃⟩

/-- Over `x` the set `M` has exactly the point `w` in `K`; it lies in the interior of `K`, and the
tangent space of `M` there goes injectively to the base. -/
structure IsGraphPoint (π : E →L[ℝ] F) (K M : Set E) (x : F) (w : E) : Prop where
  mem_interior : w ∈ interior K
  mem : w ∈ M
  apply_eq : π w = x
  injOn : InjOn π (Submodule.span ℝ (tangentConeAt ℝ M w))
  eq : ∀ w' ∈ K, w' ∈ M → π w' = x → w' = w

variable {W : Set (E × P)} {K : Set E} {π : E →L[ℝ] F}

/-- **Graph points persist**, and vary smoothly along the fibres. -/
theorem IsGraphPoint.exists_graph (hS : IsFibrewiseSubmanifold d S) (hF : Module.finrank ℝ F = d)
    (hcl : ∀ p ∈ closure S, p ∈ W → p ∈ S) (hK : IsCompact K) {s₀ : P}
    (hKW : ∀ e ∈ K, (e, s₀) ∈ W) {x₀ : F} {w₀ : E} (h : IsGraphPoint π K (slice S s₀) x₀ w₀) :
    ∃ (O : Set (F × P)) (g : F × P → E), IsOpen O ∧ (x₀, s₀) ∈ O ∧ IsSmoothAlongFibres g O ∧
      ∀ y ∈ O, IsGraphPoint π K (slice S y.2) y.1 (g y) := by
  obtain ⟨N, N', g, hN, hN', hpN, hg, hval, huniq⟩ :=
    Topological.exists_graph hS hF π (p := (w₀, s₀)) h.mem h.injOn
  obtain ⟨hxN', hgx⟩ := huniq _ ⟨h.mem, hpN⟩
  rw [h.apply_eq] at hxN' hgx
  have hc : ContinuousAt g (x₀, s₀) := ((continuousMultilinearCurryFin0 ℝ F
    E).continuous.comp_continuousOn (hg.2 0)).continuousAt (hN'.mem_nhds hxN')
  have h₁ : ∀ᶠ y in 𝓝 (x₀, s₀), g y ∈ interior K :=
    hc.eventually_mem (isOpen_interior.mem_nhds (hgx ▸ h.mem_interior))
  have h₂ : ∀ᶠ y in 𝓝 (x₀, s₀), (g y, y.2) ∈ N :=
    (hc.prodMk continuous_snd.continuousAt).eventually_mem (hN.mem_nhds (hgx.symm ▸ hpN))
  have h₃ : ∀ᶠ y in 𝓝 (x₀, s₀), ∀ w ∈ K, (w, y.2) ∈ S → π w = y.1 → (w, y.2) ∈ N := by
    refine hK.eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have hm : Tendsto (fun z : (F × P) × E ↦ (z.2, z.1.2)) (𝓝 ((x₀, s₀), w)) (𝓝 (w, s₀)) :=
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousAt
    by_cases hwS : (w, s₀) ∈ S
    · by_cases hwx : π w = x₀
      · exact (hm.eventually (hN.mem_nhds (h.eq w hw hwS hwx ▸ hpN))).mono fun z hz _ _ ↦ hz
      · have hne : ∀ᶠ z in 𝓝 ((x₀, s₀), w), π z.2 ≠ z.1.1 :=
          (isOpen_ne_fun (π.continuous.comp continuous_snd)
            (continuous_fst.comp continuous_fst)).mem_nhds hwx
        exact hne.mono fun z hz _ h ↦ absurd h hz
    · exact (hm.eventually (isClosed_closure.isOpen_compl.mem_nhds fun hc ↦ hwS
        (hcl _ hc (hKW w hw)))).mono fun z hz hzS ↦ absurd (subset_closure hzS) hz
  have h₀ : ∀ᶠ y in 𝓝 (x₀, s₀), y ∈ N' := hN'.mem_nhds hxN'
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (h₀.and (h₁.and (h₂.and h₃)))
  refine ⟨O, g, hOo, hxO, ⟨fun y hy ↦ hg.1 y (hO y hy).1, fun k ↦ (hg.2 k).mono fun y hy ↦
    (hO y hy).1⟩, fun y hy ↦ ?_⟩
  obtain ⟨hy', hyK, hyN, hyu⟩ := hO y hy
  refine ⟨hyK, (hval y hy').1, (hval y hy').2, fun u hu u' hu' he ↦ ?_, fun w hw hwS hwy ↦ ?_⟩
  · have hd : HasFDerivAt (fun x ↦ g (x, y.2)) (fibreDeriv g y) (π (g y)) := by
      rw [(hval y hy').2]
      exact ((hg.1 y hy').differentiableAt (by simp)).hasFDerivAt
    have hgid : ∀ᶠ e in 𝓝[slice S y.2] g y, e = g (π e, y.2) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hN.preimage (Continuous.prodMk_left y.2)).mem_nhds hyN)] with e he heN
      exact (huniq (e, y.2) ⟨he, heN⟩).2.symm
    have hid : HasFDerivWithinAt (fun e ↦ e) ((fibreDeriv g y).comp π) (slice S y.2) (g y) :=
      (hd.comp (g y) π.hasFDerivAt).hasFDerivWithinAt.congr_of_eventuallyEq hgid
        (huniq (g y, y.2) ⟨(hval y hy').1, hyN⟩).2.symm
    have hon : EqOn ((fibreDeriv g y).comp π).toLinearMap (ContinuousLinearMap.id ℝ E).toLinearMap
        (tangentConeAt ℝ (slice S y.2) (g y)) :=
      hid.unique_on (hasFDerivWithinAt_id (g y) (slice S y.2))
    have hu₁ := LinearMap.eqOn_span' hon hu
    have hu₂ := LinearMap.eqOn_span' hon hu'
    calc u = fibreDeriv g y (π u) := hu₁.symm
      _ = fibreDeriv g y (π u') := by rw [he]
      _ = u' := hu₂
  · have := (huniq (w, y.2) ⟨hwS, hyu w hw hwS hwy⟩).2
    simpa only [hwy] using this.symm

/-- The parameters for which there is a graph point over each point of a compact set are open. -/
theorem isOpen_setOf_isGraphPoint (hS : IsFibrewiseSubmanifold d S) (hF : Module.finrank ℝ F = d)
    (hW : IsOpen W) (hcl : ∀ p ∈ closure S, p ∈ W → p ∈ S) (hK : IsCompact K) {V : Set F}
    (hV : IsCompact V) :
    IsOpen {s | (∀ e ∈ K, (e, s) ∈ W) ∧ ∀ x ∈ V, ∃ w, IsGraphPoint π K (slice S s) x w} := by
  refine isOpen_iff_eventually.2 fun s₀ ⟨h₁, h₂⟩ ↦ ?_
  refine (hK.eventually_forall_of_forall_eventually fun e he ↦ ?_).and
    (hV.eventually_forall_of_forall_eventually fun x hx ↦ ?_)
  · exact (hW.preimage continuous_swap).mem_nhds (h₁ e he)
  · obtain ⟨w, hw⟩ := h₂ x hx
    obtain ⟨O, g, hO, hxO, -, hg⟩ := hw.exists_graph hS hF hcl hK h₁
    exact eventually_of_mem ((hO.preimage continuous_swap).mem_nhds hxO) fun z hz ↦
      ⟨g (z.2, z.1), hg (z.2, z.1) hz⟩

end CobordismProgram.Topological
