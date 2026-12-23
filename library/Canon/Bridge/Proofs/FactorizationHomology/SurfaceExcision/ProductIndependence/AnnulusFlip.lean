/-
An oriented open annulus has an automorphism that exchanges its two ends.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Topology.CylinderPlane
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# Exchanging the ends of an annulus

The inversion `z ↦ z⁻¹` of the punctured complex plane preserves the orientation and exchanges
the two ends.  An oriented surface homeomorphic to `Circle × ℝ` is orientedly diffeomorphic to
the punctured plane, so it has such an automorphism, whatever the coordinates on it; such
automorphisms of disjoint open and closed parts of a surface, with the identity elsewhere, make
an automorphism of the surface.

## Main results

* `FactorizationHomology.Surface.exists_hom_exchange_ends`
* `FactorizationHomology.Surface.exists_hom_piecewise`
* `FactorizationHomology.Surface.exists_hom_exchange_ends_of_family`
-/

universe u

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology

namespace Surface

/-- The punctured complex plane has type `(0, 0, 2)`, and its coordinates `(θ, t) ↦ exp t • θ`
turn the inversion into the reversal of both factors. -/
theorem exists_homeomorph_punctured :
    ∃ P : Circle × ℝ ≃ₜ (⟨{(0 : ℂ)}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ),
      ∀ p : Circle × ℝ, (P (p.1⁻¹, -p.2) : ℂ) = (P p : ℂ)⁻¹ := by
  refine ⟨{ toFun := fun p => ⟨(Real.exp p.2 : ℂ) * (p.1 : ℂ),
              mul_ne_zero (by exact_mod_cast (Real.exp_pos p.2).ne') p.1.coe_ne_zero⟩
            invFun := fun z => (Circle.ofNonzero ⟨z, z.2⟩, Real.log ‖(z : ℂ)‖)
            left_inv := fun p => ?_
            right_inv := fun z => ?_
            continuous_toFun := Continuous.subtype_mk (by fun_prop) _
            continuous_invFun := ?_ }, fun p => ?_⟩
  · have hn : ‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ = Real.exp p.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos p.2)]
    refine Prod.ext (Circle.ext ?_) ?_
    · change (Real.exp p.2 : ℂ) * (p.1 : ℂ) / (‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ : ℂ) = p.1
      rw [hn]
      have h0 : (Real.exp p.2 : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos p.2).ne'
      field_simp
    · change Real.log ‖(Real.exp p.2 : ℂ) * (p.1 : ℂ)‖ = p.2
      rw [hn, Real.log_exp]
  · have hz : (z : ℂ) ≠ 0 := z.2
    have hz' : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    refine Subtype.ext ?_
    change (Real.exp (Real.log ‖(z : ℂ)‖) : ℂ) * ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) = z
    rw [Real.exp_log (norm_pos_iff.2 hz)]
    field_simp
  · exact Continuous.prodMk (Circle.ofNonzero.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _))
      (Continuous.log (by fun_prop) fun z => norm_ne_zero_iff.2 z.2)
  · change (Real.exp (-p.2) : ℂ) * ((p.1⁻¹ : Circle) : ℂ) =
      ((Real.exp p.2 : ℂ) * (p.1 : ℂ))⁻¹
    rw [Real.exp_neg, Complex.ofReal_inv, Circle.coe_inv, mul_inv]

/-- The inversion of the punctured complex plane is an orientation preserving diffeomorphism. -/
theorem exists_diffeomorph_inv
    (w : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ))) :
    ∃ J : (⟨{(0 : ℂ)}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ),
        𝓘(ℝ, ℂ)⟯ (⟨{(0 : ℂ)}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ),
      ((Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).restrictOpens
            ⟨{(0 : ℂ)}ᶜ, isOpen_compl_singleton⟩).Preserves
          ((Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).restrictOpens
            ⟨{(0 : ℂ)}ᶜ, isOpen_compl_singleton⟩) J ∧
        ∀ z, (J z : ℂ) = (z : ℂ)⁻¹ := by
  set O : TopologicalSpace.Opens ℂ := ⟨{(0 : ℂ)}ᶜ, isOpen_compl_singleton⟩
  set o := (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).restrictOpens O
  let j : O → O := fun z => ⟨(z : ℂ)⁻¹, inv_ne_zero z.2⟩
  have hinv : ∀ z : O, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : ℂ => y⁻¹) (z : ℂ) :=
    fun z => (contDiffAt_inv ℝ z.2).contMDiffAt
  have hj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ j := fun z => by
    have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : O => (j y : ℂ)) z :=
      (hinv z).comp z contMDiff_subtype_val.contMDiffAt
    rw [ContMDiffAt, contMDiffWithinAt_iff_target] at h ⊢
    exact ⟨IsInducing.subtypeVal.continuousWithinAt_iff.2 h.1, h.2⟩
  have hjj : ∀ z, j (j z) = z := fun z => Subtype.ext (inv_inv (z : ℂ))
  refine ⟨⟨⟨j, j, hjj, hjj⟩, hj, hj⟩, fun z => ?_, fun z => rfl⟩
  have hdet : 0 < (fderiv ℝ (fun y : ℂ => y⁻¹) (z : ℂ)).det := by
    rw [((hasDerivAt_inv (show (z : ℂ) ≠ 0 from z.2)).complexToReal_fderiv).fderiv]
    have e : ((-(((z : ℂ) ^ 2)⁻¹)) • (1 : ℂ →L[ℝ] ℂ)).det =
        Algebra.norm ℝ (LinearMap.det ((-(((z : ℂ) ^ 2)⁻¹)) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))) := by
      rw [← LinearMap.det_restrictScalars]
      rfl
    rw [e, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one,
      Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 z.2)))
  have hval := (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).restrictOpens_preserves O
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : O → ℂ) z :=
    contMDiff_subtype_val.contMDiffAt.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 : o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w)
      ((fun y : ℂ => y⁻¹) ∘ Subtype.val) z :=
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos w hdet).comp (hval z)
      ((hinv z).mdifferentiableAt (by simp)) hd
  obtain ⟨A, hA, hAo⟩ := h1
  refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
  have hjd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) j z := (hj z).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z
    ((contMDiff_subtype_val (n := ∞) (I := 𝓘(ℝ, ℂ)) (U := O)).contMDiffAt.mdifferentiableAt
      (x := j z) (by simp)) hjd
  rw [Manifold.mfderiv_opens_subtype_val] at hc
  exact DFunLike.congr_fun hc v

/-- A homeomorphism of `Circle × ℝ` conjugates the reversal of both factors to a map that
exchanges the ends. -/
theorem tendsto_snd_conj_reversal (k : Circle × ℝ ≃ₜ Circle × ℝ) :
    Tendsto (fun p => (k ((k.symm p).1⁻¹, -(k.symm p).2)).2) (comap Prod.snd atTop) atBot ∧
      Tendsto (fun p => (k ((k.symm p).1⁻¹, -(k.symm p).2)).2) (comap Prod.snd atBot) atTop := by
  have hr₁ : Tendsto (fun p : Circle × ℝ => (p.1⁻¹, -p.2)) (comap Prod.snd atTop)
      (comap Prod.snd atBot) := tendsto_comap_iff.2 (tendsto_neg_atTop_atBot.comp tendsto_comap)
  have hr₂ : Tendsto (fun p : Circle × ℝ => (p.1⁻¹, -p.2)) (comap Prod.snd atBot)
      (comap Prod.snd atTop) := tendsto_comap_iff.2 (tendsto_neg_atBot_atTop.comp tendsto_comap)
  rcases k.tendsto_snd_atTop_or_atBot with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    rcases k.symm.tendsto_snd_atTop_or_atBot with ⟨g, g'⟩ | ⟨g, g'⟩
  · exact ⟨h'.comp (hr₁.comp (tendsto_comap_iff.2 g)), h.comp (hr₂.comp (tendsto_comap_iff.2 g'))⟩
  · exact absurd ((g.comp (tendsto_comap_iff.2 h)).congr
      fun p => congrArg Prod.snd (k.symm_apply_apply p))
      (tendsto_comap.not_tendsto disjoint_atTop_atBot)
  · exact absurd ((g'.comp (tendsto_comap_iff.2 h)).congr
      fun p => congrArg Prod.snd (k.symm_apply_apply p))
      (tendsto_comap.not_tendsto disjoint_atTop_atBot)
  · exact ⟨h.comp (hr₂.comp (tendsto_comap_iff.2 g)), h'.comp (hr₁.comp (tendsto_comap_iff.2 g'))⟩

/-- An oriented surface homeomorphic to `Circle × ℝ` has an automorphism that exchanges the two
ends, whatever the homeomorphism. -/
theorem exists_hom_exchange_ends (A : Surface.{u} false) (h : A ≃ₜ Circle × ℝ) :
    ∃ φ : A ⟶ A, Function.Surjective (Hom.toContinuousMap φ) ∧
      Tendsto (fun x => (h (Hom.toContinuousMap φ x)).2) (comap (fun x => (h x).2) atTop) atBot ∧
      Tendsto (fun x => (h (Hom.toContinuousMap φ x)).2)
        (comap (fun x => (h x).2) atBot) atTop := by
  obtain ⟨P, hP⟩ := exists_homeomorph_punctured
  let w : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)) :=
    (Module.finBasis ℝ ℂ).orientation
  obtain ⟨J, hJ, hJv⟩ := exists_diffeomorph_inv w
  have hA : _root_.Surface.IsOfType A 0 0 2 :=
    _root_.Surface.isOfType_circle_prod_real.of_homeomorph h.symm
  obtain ⟨Φ, hΦ⟩ := _root_.Surface.exists_diffeomorph_of_isOfType_punctured A.orientation
    ((Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) w).restrictOpens ⟨{(0 : ℂ)}ᶜ, isOpen_compl_singleton⟩) hA
    (_root_.Surface.isOfType_circle_prod_real.of_homeomorph P)
  let F := (Φ.trans J).trans Φ.symm
  have hF : A.orientation.Preserves A.orientation F := fun x => by
    refine Manifold.Orientation.PreservesAt.comp (f := Φ.trans J) (g := Φ.symm)
      (hΦ.diffeomorph_symm _) ?_ (Φ.symm.mdifferentiable (by simp) _)
      ((Φ.trans J).mdifferentiable (by simp) _)
    exact Manifold.Orientation.PreservesAt.comp (f := Φ) (g := J) (hJ _) (hΦ x)
      (J.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _)
  refine ⟨(⟨⟨F, F.continuous⟩, ⟨F.injective, F.isLocalDiffeomorph⟩, hF⟩ : OrientedEmbedding A A),
    F.surjective, ?_⟩
  let k : Circle × ℝ ≃ₜ Circle × ℝ := P.trans (Φ.toHomeomorph.symm.trans h)
  have hrev : ∀ q, J (P q) = P (q.1⁻¹, -q.2) := fun q =>
    Subtype.ext ((hJv _).trans (hP q).symm)
  have hk : ∀ x, h (F x) = k ((k.symm (h x)).1⁻¹, -(k.symm (h x)).2) := fun x => by
    show h (Φ.symm (J (Φ x))) = h (Φ.symm (P (_, _)))
    rw [← hrev]
    simp [k]
  obtain ⟨h₁, h₂⟩ := tendsto_snd_conj_reversal k
  exact ⟨(h₁.comp (tendsto_comap_iff.2 tendsto_comap)).congr fun x => congrArg Prod.snd (hk x).symm,
    (h₂.comp (tendsto_comap_iff.2 tendsto_comap)).congr fun x => congrArg Prod.snd (hk x).symm⟩

/-- Automorphisms of pairwise disjoint open parts of an oriented surface whose union is closed
make, with the identity elsewhere, an automorphism of the surface. -/
theorem exists_hom_piecewise {M : Surface.{u} false} {ι : Type*}
    (C : ι → TopologicalSpace.Opens M)
    (hd : Pairwise fun i j => Disjoint (C i : Set M) (C j)) (hc : IsClosed (⋃ i, (C i : Set M)))
    (f : ∀ i, M.restrict (C i) ⟶ M.restrict (C i))
    (hf : ∀ i, Function.Surjective (Hom.toContinuousMap (f i))) :
    ∃ φ : M ⟶ M, Function.Surjective (Hom.toContinuousMap φ) ∧
      (∀ i (x : M.restrict (C i)),
        Hom.toContinuousMap φ x.1 = ((Hom.toContinuousMap (f i) x).1 : M)) ∧
      ∀ x, (∀ i, x ∉ C i) → Hom.toContinuousMap φ x = x := by
  classical
  let F : M → M := fun x =>
    if hx : ∃ i, x ∈ C i then (Hom.toContinuousMap (f hx.choose) ⟨x, hx.choose_spec⟩).1 else x
  have hFi : ∀ i (x : M.restrict (C i)), F x.1 = (Hom.toContinuousMap (f i) x).1 := fun i x => by
    have hx : ∃ j, x.1 ∈ C j := ⟨i, x.2⟩
    simp only [F, dif_pos hx]
    have hi : hx.choose = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hd hne) hx.choose_spec x.2
    generalize hx.choose_spec = hm
    revert hm
    rw [hi]
    exact fun hm => rfl
  have hFo : ∀ x, (∀ i, x ∉ C i) → F x = x := fun x hx => dif_neg fun ⟨i, hi⟩ => hx i hi
  have hloc : ∀ x, (∀ i, x ∉ C i) → F =ᶠ[𝓝 x] id := fun x hx =>
    eventually_of_mem (hc.isOpen_compl.mem_nhds fun h' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact hx i hi) fun y hy => hFo y fun i hi => hy (mem_iUnion.2 ⟨i, hi⟩)
  have hstep : ∀ i (x : C i),
      IsLocalDiffeomorphAt M.corners M.corners ∞ F x.1 ∧
        M.orientation.PreservesAt M.orientation F x.1 := fun i x => by
    let v : C i → M := Subtype.val
    let g : C i → M := v ∘ Hom.toContinuousMap (f i)
    have hv : IsLocalDiffeomorph M.corners M.corners ∞ v :=
      isLocalDiffeomorph_opens_val (I := M.corners) (C i)
    have hg : IsLocalDiffeomorphAt M.corners M.corners ∞ g x :=
      ((Hom.isEmbedding (f i)).2 x).comp M.corners M (hv _)
    have hFv : F ∘ v = g := funext (hFi i)
    have hFd : IsLocalDiffeomorphAt M.corners M.corners ∞ F x.1 := by
      refine (hv x).of_comp_right ?_
      rw [hFv]
      exact hg
    refine ⟨hFd, Manifold.Orientation.PreservesAt.of_comp_right
      (M.orientation.restrictOpens_preserves (C i) x) ?_ (hFd.mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp))⟩
    have hgo : (M.orientation.restrictOpens (C i)).PreservesAt M.orientation g x :=
      Manifold.Orientation.PreservesAt.comp
        (M.orientation.restrictOpens_preserves (C i) _) ((Subtype.property (f i)).2 x)
        ((hv _).mdifferentiableAt (by simp)) ((Hom.isEmbedding (f i)).mdifferentiableAt x)
    rw [hFv]
    exact hgo
  have hall : ∀ x, IsLocalDiffeomorphAt M.corners M.corners ∞ F x ∧
      M.orientation.PreservesAt M.orientation F x := fun x => by
    by_cases hx : ∃ i, x ∈ C i
    · obtain ⟨i, hi⟩ := hx
      exact hstep i ⟨x, hi⟩
    · push Not at hx
      exact ⟨((Diffeomorph.refl M.corners M ∞).isLocalDiffeomorph x).congr_of_eventuallyEq
          (hloc x hx),
        (M.orientation.preservesAt_id x).congr_of_eventuallyEq (hloc x hx).symm⟩
  have hmem : ∀ x i, F x ∈ C i ↔ x ∈ C i := fun x i => by
    by_cases hx : ∃ j, x ∈ C j
    · obtain ⟨j, hj⟩ := hx
      have hFx := hFi j ⟨x, hj⟩
      constructor <;> intro hi
      · by_cases hij : j = i
        · exact hij ▸ hj
        · exact absurd hi fun h' => Set.disjoint_left.1 (hd hij)
            (hFx ▸ (Hom.toContinuousMap (f j) ⟨x, hj⟩).2) h'
      · obtain rfl : j = i := by
          by_contra hij
          exact Set.disjoint_left.1 (hd hij) hj hi
        exact hFx ▸ (Hom.toContinuousMap (f j) ⟨x, hj⟩).2
    · push Not at hx
      rw [hFo x hx]
  have hinj : Function.Injective F := fun x y hxy => by
    by_cases hx : ∃ i, x ∈ C i
    · obtain ⟨i, hi⟩ := hx
      have hy : y ∈ C i := (hmem y i).1 (hxy ▸ (hmem x i).2 hi)
      have h := ((hFi i ⟨x, hi⟩).symm.trans hxy).trans (hFi i ⟨y, hy⟩)
      exact congrArg Subtype.val (Hom.injective (f i) (Subtype.ext h))
    · push Not at hx
      have hy : ∀ i, y ∉ C i := fun i hi => hx i ((hmem x i).1 (hxy ▸ (hmem y i).2 hi))
      rwa [hFo x hx, hFo y hy] at hxy
  refine ⟨(⟨⟨F, continuous_iff_continuousAt.2 fun x => (hall x).1.contMDiffAt.continuousAt⟩,
    ⟨hinj, fun x => (hall x).1⟩, fun x => (hall x).2⟩ : OrientedEmbedding M M),
    fun y => ?_, hFi, hFo⟩
  by_cases hy : ∃ i, y ∈ C i
  · obtain ⟨i, hi⟩ := hy
    obtain ⟨x, hx⟩ := hf i ⟨y, hi⟩
    exact ⟨x.1, (hFi i x).trans (congrArg Subtype.val hx)⟩
  · push Not at hy
    exact ⟨y, hFo y hy⟩

/-- An oriented surface has an automorphism that exchanges the ends of each of a family of
disjoint annuli with closed union, in given coordinates, and is the identity off them. -/
theorem exists_hom_exchange_ends_of_family {M : Surface.{u} false} {ι : Type*}
    (C : ι → TopologicalSpace.Opens M)
    (hd : Pairwise fun i j => Disjoint (C i : Set M) (C j)) (hc : IsClosed (⋃ i, (C i : Set M)))
    (h : ∀ i, M.restrict (C i) ≃ₜ Circle × ℝ) :
    ∃ φ : M ⟶ M, Function.Surjective (Hom.toContinuousMap φ) ∧
      (∀ x, (∀ i, x ∉ C i) → Hom.toContinuousMap φ x = x) ∧
      ∀ i, ∃ f : M.restrict (C i) ⟶ M.restrict (C i),
        (∀ x, Hom.toContinuousMap φ x.1 = ((Hom.toContinuousMap f x).1 : M)) ∧
        Tendsto (fun x => (h i (Hom.toContinuousMap f x)).2)
          (comap (fun x => (h i x).2) atTop) atBot ∧
        Tendsto (fun x => (h i (Hom.toContinuousMap f x)).2)
          (comap (fun x => (h i x).2) atBot) atTop := by
  choose f hf hf₁ hf₂ using fun i => exists_hom_exchange_ends (M.restrict (C i)) (h i)
  obtain ⟨φ, hφ, hφi, hφo⟩ := exists_hom_piecewise C hd hc f hf
  exact ⟨φ, hφ, hφo, fun i => ⟨f i, hφi i, hf₁ i, hf₂ i⟩⟩

end Surface

end FactorizationHomology

end
