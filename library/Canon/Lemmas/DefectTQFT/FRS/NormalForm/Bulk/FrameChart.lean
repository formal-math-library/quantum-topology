/-
Frames at bulk insertions as parametrisations, and isotopies read through them.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Frame
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Isotopies in frames

A frame at a bulk insertion is a local diffeomorphism onto an open piece of the interior, so an
isotopy of the plane supported in its domain is read through it as one of the world sheet.
Isotopies with disjoint supports run at once.

## Main results

* `DefectTQFT.FRS.BulkFrame.isLocalDiffeomorphAt`: the local diffeomorphism.
* `DefectTQFT.FRS.BulkFrame.exists_implant`: the implanted isotopy.
* `Clasper.SupportedIsotopy.exists_disjointUnion`: disjoint isotopies at once.
-/

open CategoryTheory Set Function
open scoped ContDiff Manifold

noncomputable section

universe w v u

/-- Finitely many isotopies with disjoint supports run at once. -/
theorem Clasper.SupportedIsotopy.exists_disjointUnion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} [Fintype ι]
    (ψ : ι → Clasper.SupportedIsotopy I M)
    (hd : Pairwise fun i j => Disjoint (ψ i).support (ψ j).support) :
    ∃ Ψ : Clasper.SupportedIsotopy I M, Ψ.support = ⋃ i, (ψ i).support ∧
      ∀ i, ∀ x ∈ (ψ i).support, ∀ t, Ψ.toFun t x = (ψ i).toFun t x := by
  classical
  suffices h : ∀ S : Finset ι, ∃ Ψ : Clasper.SupportedIsotopy I M,
      Ψ.support = ⋃ i ∈ S, (ψ i).support ∧
      ∀ i ∈ S, ∀ x ∈ (ψ i).support, ∀ t, Ψ.toFun t x = (ψ i).toFun t x by
    obtain ⟨Ψ, h1, h2⟩ := h Finset.univ
    exact ⟨Ψ, by simpa using h1, fun i => h2 i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨.refl, by simp [Clasper.SupportedIsotopy.refl], by simp⟩
  | insert a S ha ih =>
    obtain ⟨Ψ, h1, h2⟩ := ih
    refine ⟨Ψ.trans (ψ a), ?_, fun i hi x hx t => ?_⟩
    · rw [Clasper.SupportedIsotopy.trans_support, h1, Finset.set_biUnion_insert, union_comm]
    · rw [Clasper.SupportedIsotopy.trans_toFun]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [Ψ.fixed t x]
        rw [h1]
        simp only [mem_iUnion, not_exists]
        exact fun j hj hxj => disjoint_left.1 (hd (i := i) (j := j) fun e => ha (e.symm ▸ hj)) hx
          hxj
      · rw [h2 i hi x hx t]
        refine (ψ a).fixed t _ fun hxa => ?_
        exact disjoint_left.1 (hd fun e : a = i => ha (e ▸ hi)) hxa
          ((ψ i).mapsTo_support t hx)

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}
  (F : BulkFrame X b)

namespace BulkFrame

/-- The vectors of the axes of a frame are a basis. -/
theorem linearIndependent_diff {q : ℝ × ℝ} (hq : q ∈ F.dom) :
    LinearIndependent ℝ ![F.diff q (1, 0), F.diff q (0, 1)] := by
  obtain ⟨B, hB, -⟩ := F.positive q hq
  have e : (![F.diff q (1, 0), F.diff q (0, 1)] : Fin 2 → EuclideanSpace ℝ (Fin 2)) =
      fun i => B (Fin.cast finrank_euclideanSpace_fin.symm i) := funext fun i =>
    ((hB (Fin.cast finrank_euclideanSpace_fin.symm i)).trans (congrArg _ (by simp))).symm
  rw [e]
  exact B.linearIndependent.comp _ (Fin.cast_injective _)

/-- The differential of a frame on the two axes. -/
theorem diff_apply (q v : ℝ × ℝ) :
    F.diff q v = v.1 • F.diff q (1, 0) + v.2 • F.diff q (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  exact congrArg _ (Prod.ext (by simp) (by simp))

/-- The differential of a frame is bijective. -/
theorem bijective_diff {q : ℝ × ℝ} (hq : q ∈ F.dom) : Bijective (F.diff q) := by
  have hinj : Injective (F.diff q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [F.diff_apply] at hv
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (F.linearIndependent_diff hq) _ _ hv
    exact Prod.ext h1 h2
  exact ⟨hinj, ((F.diff q).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])).1 hinj⟩

/-- A frame is a local diffeomorphism on its domain. -/
theorem isLocalDiffeomorphAt {q : ℝ × ℝ} (hq : q ∈ F.dom) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F q :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.eventually_of_mem (F.isOpen_dom.mem_nhds hq) fun _ hy =>
      F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hy))
    (F.bijective_diff hq)

/-- An isotopy of the plane supported in the domain of a frame, read through it. -/
theorem exists_implant (ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (hψ : ψ.support ⊆ F.dom) :
    ∃ Ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier, Ψ.support = F '' ψ.support ∧
      ∀ t, ∀ q ∈ F.dom, Ψ.toFun t (F q) = F (ψ.toFun t q) := by
  have hmaps : ∀ t, MapsTo (ψ.toFun t) F.dom F.dom := fun t q hq => by
    by_cases h : q ∈ ψ.support
    · exact hψ (ψ.mapsTo_support t h)
    · rwa [ψ.fixed t q h]
  have hmaps' : ∀ t, MapsTo (ψ.invFun t) F.dom F.dom := fun t q hq => by
    by_cases h : q ∈ ψ.support
    · exact hψ (ψ.mapsTo_support_inv t h)
    · rwa [ψ.inv_fixed t h]
  have hloc : ∀ q ∈ F.dom, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ F q := fun q hq =>
    F.isLocalDiffeomorphAt hq
  have hs : ∀ {θ : ℝ → ℝ × ℝ → ℝ × ℝ},
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) →
      (∀ t, ∀ q ∉ ψ.support, θ t q = q) → (∀ t, MapsTo (θ t) F.dom F.dom) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
        fun p : ℝ × X.carrier => Manifold.implantOn F F.dom (θ p.1) p.2 := fun {θ} h hid hm => by
    refine Manifold.contMDiff_implantOn F.isOpen_dom hloc F.injOn ψ.isCompact_support hψ
      (h := fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) ?_ hid hm
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  have hinv : ∀ {θ η : ℝ → ℝ × ℝ → ℝ × ℝ}, (∀ t, MapsTo (θ t) F.dom F.dom) →
      (∀ t q, η t (θ t q) = q) → ∀ t x,
      Manifold.implantOn F F.dom (η t) (Manifold.implantOn F F.dom (θ t) x) = x := by
    intro θ η hm he t x
    by_cases hx : x ∈ F '' F.dom
    · obtain ⟨q, hq, rfl⟩ := hx
      rw [Manifold.implantOn_apply F.injOn _ hq, Manifold.implantOn_apply F.injOn _ (hm t hq), he]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  refine ⟨{
    toFun := fun t => Manifold.implantOn F F.dom (ψ.toFun t)
    invFun := fun t => Manifold.implantOn F F.dom (ψ.invFun t)
    support := F '' ψ.support
    left_inv := hinv hmaps ψ.left_inv
    right_inv := hinv hmaps' ψ.right_inv
    contMDiff_toFun := hs ψ.contMDiff_toFun (fun t q => ψ.fixed t q) hmaps
    contMDiff_invFun := hs ψ.contMDiff_invFun (fun t q => ψ.inv_fixed t) hmaps'
    map_zero := fun x => ?_
    isCompact_support := ψ.isCompact_support.image_of_continuousOn
      (F.contMDiffOn.continuousOn.mono hψ)
    support_subset_interior := ((F.mapsTo_interior).mono_left hψ).image_subset
    fixed := fun t x hx => Manifold.implantOn_of_notMem_image F.injOn (ψ.fixed t) hx },
    rfl, fun t q hq => Manifold.implantOn_apply F.injOn _ hq⟩
  exact Manifold.implantOn_of_notMem_image F.injOn (C := ∅) (h := ψ.toFun 0)
    (fun q _ => ψ.map_zero q) (by simp)

/-- Near a point of the domain the implanted isotopy has the differential of the given one. -/
theorem mfderiv_implant {ψ : Clasper.SupportedIsotopy 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)}
    {Ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier} {t : ℝ}
    (h : ∀ q ∈ F.dom, Ψ.toFun t (F q) = F (ψ.toFun t q)) {q : ℝ × ℝ} (hq : q ∈ F.dom)
    (hq' : ψ.toFun t q ∈ F.dom) (v : ℝ × ℝ) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Ψ.toFun t) (F q) (F.diff q v) : EuclideanSpace ℝ (Fin 2)) =
      F.diff (ψ.toFun t q) (fderiv ℝ (ψ.toFun t) q v) := by
  have hF : ∀ {y}, y ∈ F.dom → MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) F y := fun hy =>
    (F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hy)).mdifferentiableAt (by simp)
  have e := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ 2)
    (f₁ := Ψ.toFun t ∘ F) (f := F ∘ ψ.toFun t)
    (Filter.eventually_of_mem (F.isOpen_dom.mem_nhds hq) h)
  have h1 := mfderiv_comp_apply q ((Ψ.contMDiff t).mdifferentiable (by simp) (F q)) (hF hq) v
  have h2 := mfderiv_comp_apply q (hF hq') ((ψ.contMDiff t).mdifferentiable (by simp) q) v
  refine h1.symm.trans ((congrArg (fun L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) e).trans
    (h2.trans ?_))
  rw [mfderiv_eq_fderiv]
  rfl

end BulkFrame

end DefectTQFT.FRS

end
