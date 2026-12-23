/-
Homeomorphisms fixing the boundary at the stages of a gluing decomposition.
-/
import Canon.BlobComplex.Action
import Canon.ChainFactorization.HomeoRelBoundary.Glue
import Canon.Lemmas.ChainFactorization.BlobImages
import Canon.Lemmas.ChainFactorization.Blob.Components

/-!
# Homeomorphisms at the stages of a decomposition

A homeomorphism of the first manifold of a gluing decomposition that fixes the boundary descends
along the decomposition.  Gluing fields commutes with it, and it keeps the combinations whose
restriction to a ball component is a local relation.

## Main results

* `FieldTheoryResults.BlobAction.exists_descend`: descending along a decomposition.
* `FieldTheoryResults.BlobAction.glueLinear_mapLinear_of_descend`: naturality of gluing fields.
* `FieldTheoryResults.BlobAction.mapLinear_mem_restrictionMem`: relations on components are kept.
-/

open Set Topology BlobComplex ChainFactorization

universe w

noncomputable section

namespace FieldTheoryResults.BlobAction

/-- A homeomorphism fixing the boundary descends along a gluing decomposition to one fixing the
boundary. -/
theorem exists_descend : ∀ {k : ℕ} {X W : Manifold (k + 1)} (h : GluingSequence X W)
    (F : homeoRelBoundary X), ∃ F' : homeoRelBoundary W, ∀ x, h.proj (F x) = F' (h.proj x)
  | _, _, W, .homeo e, F =>
    ⟨⟨e.symm.trans (F.1.trans e), fun w hw => by
        show e (F.1 (e.symm w)) = w
        rw [F.2 _ ((TopManifold.mem_boundary_iff_of_isOpenEmbedding e.symm.isOpenEmbedding w).2 hw),
          e.apply_symm_apply]⟩,
      fun x => (congrArg (fun y => e (F.1 y)) (e.symm_apply_apply x)).symm⟩
  | _, _, _, .glue g h, F => by
    obtain ⟨F', hF'⟩ := exists_descend h (homeoRelBoundary.glue g F)
    exact ⟨F', fun x => (congrArg h.proj (homeoRelBoundary.glueFun_proj g F x).symm).trans
      (hF' (g.proj x))⟩

/-- A ball has boundary points. -/
theorem exists_mem_boundarySet_of_isBall {k : ℕ} {P : Manifold (k + 1)} (hP : P.IsBall) :
    ∃ p : P, p ∈ P.boundarySet := by
  obtain ⟨e⟩ := hP
  let v : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  refine ⟨e.symm ⟨v, mem_closedBall_zero_iff.2 hv.le⟩,
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding _).1 ?_⟩
  rw [e.apply_symm_apply, TopManifold.boundary_closedBall]
  exact hv

/-- A homeomorphism of a disjoint union that keeps the first part and whose inverse keeps it is a
disjoint union of homeomorphisms. -/
theorem exists_eq_sumCongr {k : ℕ} {P R : Manifold k} (Θ : P.sum R ≃ₜ P.sum R)
    (h : ∀ p, ∃ q, Θ (Sum.inl p) = Sum.inl q) (h' : ∀ p, ∃ q, Θ.symm (Sum.inl p) = Sum.inl q) :
    ∃ (a : P ≃ₜ P) (θ : R ≃ₜ R), Θ = (a.sumCongr θ : P.sum R ≃ₜ P.sum R) := by
  choose a ha using h
  choose b hb using h'
  have hl : Function.LeftInverse b a := fun p => Sum.inl_injective
    ((hb (a p)).symm.trans ((congrArg Θ.symm (ha p)).symm.trans (Θ.symm_apply_apply _)))
  have hr : Function.RightInverse b a := fun p => Sum.inl_injective
    ((ha (b p)).symm.trans ((congrArg Θ (hb p)).symm.trans (Θ.apply_symm_apply _)))
  have hac : Continuous a := IsEmbedding.inl.continuous_iff.2
    (by rw [show (Sum.inl : P → P ⊕ R) ∘ a = Θ ∘ Sum.inl from funext fun p => (ha p).symm]
        exact Θ.continuous.comp continuous_inl)
  let α : P ≃ₜ P := hac.homeoOfEquivCompactToT2 (f := ⟨a, b, hl, hr⟩)
  let c : P.sum R ≃ₜ P.sum R := α.sumCongr (Homeomorph.refl R)
  obtain ⟨θ, hθ⟩ := exists_homeomorph_inr (c.symm.trans Θ) fun p =>
    (ha (α.symm p)).trans (congrArg Sum.inl (α.apply_symm_apply p))
  refine ⟨α, θ, Homeomorph.ext fun v => ?_⟩
  rcases v with p | r
  exacts [ha p, hθ r]

/-- A homeomorphism fixing the boundary keeps every ball component, so it is a disjoint union of
homeomorphisms of the component and of the rest. -/
theorem exists_component_homeo {k : ℕ} {P R Z : Manifold (k + 1)} (hP : P.IsBall)
    (e : P.sum R ≃ₜ Z) (F : homeoRelBoundary Z) :
    ∃ (a : P ≃ₜ P) (θ : R ≃ₜ R), (∀ p ∈ P.boundarySet, a p = p) ∧
      e.trans (F.1.trans e.symm) = (a.sumCongr θ : P.sum R ≃ₜ P.sum R) := by
  have key : ∀ F : homeoRelBoundary Z, ∀ p, ∃ q, e.symm (F.1 (e (Sum.inl p))) = Sum.inl q := by
    intro F p
    have := hP.preconnectedSpace
    obtain ⟨p₀, hp₀⟩ := exists_mem_boundarySet_of_isBall hP
    let f : P → P.sum R := fun p => e.symm (F.1 (e (Sum.inl p)))
    have hf : Continuous f :=
      e.symm.continuous.comp (F.1.continuous.comp (e.continuous.comp continuous_inl))
    have hclopen : IsClopen (range (Sum.inl : P → P ⊕ R)) :=
      ⟨isClosed_range_inl, isOpen_range_inl⟩
    have hall := IsClopen.eq_univ (hclopen.preimage hf) ⟨p₀, p₀, by
      show Sum.inl p₀ = e.symm (F.1 (e (Sum.inl p₀)))
      exact ((congrArg e.symm (F.2 _ ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
        (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p₀).2 hp₀))).trans
          (e.symm_apply_apply _)).symm⟩
    obtain ⟨q, hq⟩ := hall.symm.subset (mem_univ p)
    exact ⟨q, hq.symm⟩
  let Θ : P.sum R ≃ₜ P.sum R := e.trans (F.1.trans e.symm)
  obtain ⟨a, θ, hΘ⟩ := exists_eq_sumCongr Θ (key F) (key F⁻¹)
  refine ⟨a, θ, fun p hp => Sum.inl_injective (β := R) ?_, hΘ⟩
  exact ((congrArg (fun G : P.sum R ≃ₜ P.sum R => G (Sum.inl p)) hΘ).symm.trans
    (congrArg e.symm (F.2 _ ((TopManifold.mem_boundary_iff_of_isOpenEmbedding
      (e.isOpenEmbedding.comp IsOpenEmbedding.inl) p).2 hp)))).trans (e.symm_apply_apply _)


section Fields

variable {N : ℕ} (S : SystemOfFields N) {k : ℕ} {X W : Manifold (k + 1)}

/-- Gluing fields commutes with a homeomorphism fixing the boundary and its descendant. -/
theorem glueAlong_map_of_descend (h : GluingSequence X W) (F : homeoRelBoundary X)
    (F' : W ≃ₜ W) (hF : ∀ x, h.proj (F x) = F' (h.proj x)) (x : S.Field X) :
    S.glueAlong h (S.map F.1 x) = (S.glueAlong h x).map (S.map F') := by
  have hbd : ∀ y, S.bd (S.map F.1 y) = S.bd y := fun y => by
    rw [S.bd_map, S.map_boundaryMap_eq_self F.1 F.2]
  cases hx : S.glueAlong h x with
  | none =>
    rw [Option.map_none, Option.eq_none_iff_forall_ne_some]
    intro w hw
    obtain ⟨w', hw', -⟩ := S.bd_glueAlong_congr h _ x w (hbd x) hw
    simp [hx] at hw'
  | some w =>
    obtain ⟨w', hw', -⟩ := S.bd_glueAlong_congr h x (S.map F.1 x) w (hbd x).symm hx
    rw [hw', Option.map_some]
    refine congrArg some (S.glue_assoc ((GluingSequence.homeo F.1).append h)
      (h.append (.homeo F')) (ContinuousMap.ext fun y => ?_) x w' (S.map F' w) ?_ ?_)
    · rw [GluingSequence.proj_homeo_append, GluingSequence.proj_append]
      exact hF y
    · exact (S.glueAlong_homeo_append _ _ _).trans hw'
    · exact (S.glueAlong_append _ _ _).trans (by rw [hx]; rfl)

variable (K : Type w) [CommRing K]

/-- Gluing combinations commutes with a homeomorphism fixing the boundary and its descendant. -/
theorem glueLinear_mapLinear_of_descend (h : GluingSequence X W) (F : homeoRelBoundary X)
    (F' : W ≃ₜ W) (hF : ∀ x, h.proj (F x) = F' (h.proj x)) (y : S.LinearFields K X) :
    S.glueLinear K h (S.mapLinear K F.1 y) = S.mapLinear K F' (S.glueLinear K h y) := by
  refine LinearMap.congr_fun (f := S.glueLinear K h ∘ₗ S.mapLinear K F.1)
    (g := S.mapLinear K F' ∘ₗ S.glueLinear K h) (Finsupp.lhom_ext fun x t => ?_) y
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    SystemOfFields.glueLinear, Finsupp.linearCombination_single, glueAlong_map_of_descend S h F F'
    hF x]
  cases S.glueAlong h x <;> simp

/-- A homeomorphism of a disjoint union that is a disjoint union of two carries the coefficient
of a field on the second part to the coefficient of its image. -/
theorem slice_mapLinear_sumCongr {P R : Manifold k} (a : P ≃ₜ P) (θ : R ≃ₜ R) (r : S.Field R)
    (z : S.LinearFields K (P.sum R)) :
    S.slice K r (S.mapLinear K (a.sumCongr θ : P.sum R ≃ₜ P.sum R) z) =
      S.mapLinear K a (S.slice K ((S.map θ).symm r) z) := by
  classical
  refine LinearMap.congr_fun (f := S.slice K r ∘ₗ
      S.mapLinear K (a.sumCongr θ : P.sum R ≃ₜ P.sum R))
    (g := S.mapLinear K a ∘ₗ S.slice K ((S.map θ).symm r)) (Finsupp.lhom_ext fun v t => ?_) z
  obtain ⟨⟨p, s⟩, rfl⟩ := (S.sumEquiv P R).surjective v
  have h1 : Finsupp.single (S.sumEquiv P R (p, s)) t = S.withField K s (Finsupp.single p t) :=
    (Finsupp.mapDomain_single (f := fun p => S.sumEquiv P R (p, s))).symm
  have h2 : S.mapLinear K (a.sumCongr θ : P.sum R ≃ₜ P.sum R)
      (Finsupp.single (S.sumEquiv P R (p, s)) t) =
      S.withField K (S.map θ s) (Finsupp.single (S.map a p) t) := by
    simp [SystemOfFields.withField, S.map_sumEquiv]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h2, h1, S.slice_withField, S.slice_withField]
  by_cases hr : r = S.map θ s
  · rw [if_pos hr, if_pos (by rw [hr, Equiv.symm_apply_apply])]
    simp
  · rw [if_neg hr, if_neg fun h => hr (by rw [← h, Equiv.apply_symm_apply]), map_zero]

end Fields

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)

/-- A homeomorphism fixing the boundary keeps the combinations whose restriction to a ball
component is a local relation. -/
theorem mapLinear_mem_restrictionMem {P R Z : Manifold (n + 1)} (hP : P.IsBall)
    (e : P.sum R ≃ₜ Z) (F : homeoRelBoundary Z) {z : S.LinearFields K Z}
    (hz : z ∈ S.restrictionMem K U.rel hP e) :
    S.mapLinear K F.1 z ∈ S.restrictionMem K U.rel hP e := by
  classical
  let Θ : P.sum R ≃ₜ P.sum R := e.trans (F.1.trans e.symm)
  obtain ⟨a, θ, -, hΘ : Θ = _⟩ := exists_component_homeo hP e F
  refine (Submodule.mem_iInf _).2 fun r => ?_
  have hmaps : S.mapLinear K e.symm (S.mapLinear K F.1 z) =
      S.mapLinear K Θ (S.mapLinear K e.symm z) := by
    simp only [Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    congr 1
    funext v
    simp only [Function.comp_apply, ← S.map_trans, Θ]
    exact congrArg (fun f => S.map f v) (Homeomorph.ext fun x => by simp)
  rw [Submodule.mem_comap, LinearMap.comp_apply, hmaps, hΘ, slice_mapLinear_sumCongr]
  have hr : S.slice K ((S.map θ).symm r) (S.mapLinear K e.symm z) ∈ ⨆ b, U.rel P hP b :=
    (Submodule.mem_iInf _).1 hz _
  generalize S.slice K ((S.map θ).symm r) (S.mapLinear K e.symm z) = u at hr ⊢
  induction hr using Submodule.iSup_induction' with
  | mem b u hu =>
    exact Submodule.mem_iSup_of_mem (p := fun b => U.rel P hP b) (S.map (Manifold.boundaryMap a) b)
      (U.map_rel P P hP hP a b ▸ Submodule.mem_map_of_mem hu)
  | zero => rw [map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv

end FieldTheoryResults.BlobAction

end
