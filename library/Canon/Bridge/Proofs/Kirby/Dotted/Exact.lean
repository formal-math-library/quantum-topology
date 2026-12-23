/-
Cocycles near a compact set that deforms into a space without real second cohomology.
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Retract
import Canon.Lemmas.Manifold.ConnectedSum.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.RelativeCocycleFinite
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureForm
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Mathlib.Topology.TietzeExtension

/-!
# Cocycles near a compact set

If the inclusion of a closed set `Γ` of a compact manifold is homotopic to a map through an open
set `V` of a Euclidean space on which a cocycle pulls back to a coboundary, the cocycle is a
coboundary near `Γ`: the map and the homotopy extend to a neighbourhood by a retraction of a
Euclidean neighbourhood of the manifold, and homotopic maps carry cycles to homologous ones.

## Main results

* `Manifold.Orientation.exists_euclidean_retraction`: a closed oriented manifold is a retract of
  an open set of a Euclidean space.
* `Canon.exists_coboundaryOne_eq_nhds_of_homotopic`: exactness near a closed set.
-/

noncomputable section

open Set Filter Topology Metric Module
open scoped Manifold ContDiff unitInterval

/-- A closed oriented manifold is a retract of an open set of a Euclidean space. -/
theorem Manifold.Orientation.exists_euclidean_retraction {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    [T2Space M] [Nonempty M] (o : Manifold.Orientation (𝓡 n) M) :
    ∃ (N : ℕ) (e : C(M, EuclideanSpace ℝ (Fin N))) (U : Set (EuclideanSpace ℝ (Fin N)))
      (r : EuclideanSpace ℝ (Fin N) → M),
      IsOpen U ∧ ContinuousOn r U ∧ ∀ y, e y ∈ U ∧ r (e y) = y := by
  obtain ⟨y₀⟩ := ‹Nonempty M›
  have h : Nonempty (TangentOrientation (𝓡 n) M n) := by
    have h' : ∀ m, finrank ℝ (EuclideanSpace ℝ (Fin n)) = m →
        Nonempty (TangentOrientation (𝓡 n) M m) := by
      rintro _ rfl
      exact ⟨o.toTangentOrientation⟩
    exact h' n finrank_euclideanSpace_fin
  obtain ⟨oT⟩ := h
  obtain ⟨N, e, U, r, he, hU, mem, hr, hext⟩ := BordismConstruction.retract n ⟨M, oT⟩
  obtain ⟨r', hr', hr's⟩ := hext y₀
  exact ⟨N, ⟨e, he.continuous⟩, U, r', hU, hr's.continuousOn,
    fun y => ⟨mem y, (hr' ⟨e y, mem y⟩).trans (hr y)⟩⟩

namespace Canon

section Lift

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {g : C(Y, X)}

/-- An embedding induces an injective map of singular chains. -/
theorem injective_pushChain_of_isEmbedding (hg : Topology.IsEmbedding g) (n : ℕ) :
    Function.Injective (pushChain g n) := by
  let e : Y ≃ₜ range g := hg.toHomeomorph
  let ge : C(Y, range g) := ⟨e, e.continuous⟩
  let es : C(range g, Y) := ⟨e.symm, e.symm.continuous⟩
  have key : ∀ p, pushChain es n (pushChain ge n p) = p := fun p => by
    rw [← pushChain_comp, show es.comp ge = ContinuousMap.id Y from
      ContinuousMap.ext fun y => e.symm_apply_apply y, pushChain_id]
  intro p p' hp
  rw [← key p, ← key p']
  refine congrArg _ (pushChain_subtypeInclusion_injective (range g) ?_)
  rw [← pushChain_comp, ← pushChain_comp]
  exact hp

/-- A chain supported in the range of an embedding lifts to a chain over it. -/
theorem exists_pushChain_eq_of_mem_range (hg : Topology.IsEmbedding g) {V : Set X}
    (hV : V ⊆ range g) {c : singularChains X n} (hc : c ∈ chainsWithin V n) :
    ∃ r ∈ chainsWithin (g ⁻¹' V) n, pushChain g n r = c := by
  let e : Y ≃ₜ range g := hg.toHomeomorph
  let back : C(↥V, Y) := (⟨e.symm, e.symm.continuous⟩ : C(range g, Y)).comp
    ⟨Set.inclusion hV, continuous_inclusion hV⟩
  have hback : g.comp back = subtypeInclusion V := ContinuousMap.ext fun p =>
    congrArg Subtype.val (e.apply_symm_apply (Set.inclusion hV p))
  obtain ⟨c', rfl⟩ := exists_pushChain_eq hc
  refine ⟨pushChain back n c', pushChain_mem back (fun p => ?_) c', ?_⟩
  · change g (back p) ∈ V
    rw [show g (back p) = (p : X) from DFunLike.congr_fun hback p]
    exact p.2
  · rw [← pushChain_comp, hback]

end Lift

variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V]

/-- A cocycle vanishes on the cycles in a set whose inclusion is homotopic to a map through a
space on which it pulls back to a coboundary. -/
theorem vanishesOnRelCycles_of_homotopic {a : SingularSimplex X 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles (∅ : Set X)) {O : Set X} (R : C(O, V)) (E : C(V, X))
    (hV : ∃ b, ∀ s, a (E.comp s) = coboundaryOne b s)
    (h : (E.comp R).Homotopic (subtypeInclusion O)) :
    VanishesOnRelCycles a (∅ : Set X) O := by
  intro z hz hz0
  rw [chainsWithin_empty, AddSubgroup.mem_bot] at hz0
  have hι : IsEmbedding (subtypeInclusion O) := IsEmbedding.subtypeVal
  obtain ⟨z₀, -, rfl⟩ := exists_pushChain_eq_of_mem_range hι
    (show O ⊆ range (subtypeInclusion O) from fun x hx => ⟨⟨x, hx⟩, rfl⟩) hz
  have hc : singularBoundary (↥O) 1 z₀ = 0 := by
    apply injective_pushChain_of_isEmbedding hι 1
    rw [map_zero, pushChain_singularBoundary, hz0]
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub_of_homotopic h hc
  have h1 := evalChain_singularBoundary_eq_zero ha w
  obtain ⟨b, hb⟩ := hV
  have h2 : (evalChain a).comp (pushChain E 2) = (evalChain b).comp (singularBoundary V 1) :=
    singularChains_addHom_ext fun s => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain,
        hb, coboundaryOne_eq_evalChain]
  rw [hw, map_sub, pushChain_comp, show evalChain a (pushChain E 2 (pushChain R 2 z₀)) =
    evalChain b (singularBoundary V 1 (pushChain R 2 z₀)) from DFunLike.congr_fun h2 _,
    ← pushChain_singularBoundary, hc, map_zero, map_zero, zero_sub, neg_eq_zero] at h1
  exact h1

/-- **Exactness near a closed set.**  Let `r` be a retraction of an open set of a Euclidean space
to the compact space `X` along `e`, and let the inclusion of the closed set `Γ` be homotopic to a
map through an open set of a Euclidean space on which every cocycle of `X` is exact.  Then every
cocycle is a coboundary near `Γ`. -/
theorem exists_coboundaryOne_eq_nhds_of_homotopic [CompactSpace X] [T2Space X] {N d : ℕ}
    {e : C(X, EuclideanSpace ℝ (Fin N))} {U : Set (EuclideanSpace ℝ (Fin N))}
    {r : EuclideanSpace ℝ (Fin N) → X} (hU : IsOpen U) (hr : ContinuousOn r U)
    (hre : ∀ y, e y ∈ U ∧ r (e y) = y) {Γ : Set X} (hΓ : IsClosed Γ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (ρ : C(Γ, D)) (E : C(D, X))
    (hE : ∀ a ∈ relativeTwoCocycles (∅ : Set X), ∃ b, ∀ s, a (E.comp s) = coboundaryOne b s)
    (h : (E.comp ρ).Homotopic (subtypeInclusion Γ))
    {a : SingularSimplex X 2 → ℝ} (ha : a ∈ relativeTwoCocycles (∅ : Set X)) :
    ∃ O : Set X, IsOpen O ∧ Γ ⊆ O ∧ ∃ b : SingularSimplex X 1 → ℝ,
      ∀ s : SingularSimplex X 2, range s ⊆ O → a s = coboundaryOne b s := by
  obtain ⟨H⟩ := h
  obtain ⟨R, hR⟩ := ContinuousMap.exists_restrict_eq hΓ
    (⟨fun x => (ρ x : EuclideanSpace ℝ (Fin d)), continuous_subtype_val.comp ρ.continuous⟩ :
      C(Γ, EuclideanSpace ℝ (Fin d)))
  have hR' : ∀ x (hx : x ∈ Γ), R x = ρ ⟨x, hx⟩ := fun x hx => DFunLike.congr_fun hR ⟨x, hx⟩
  set O₁ : Set X := R ⁻¹' D with hO₁
  have hO₁o : IsOpen O₁ := hD.preimage R.continuous
  have hΓO₁ : Γ ⊆ O₁ := fun x hx => by
    show R x ∈ D
    rw [hR' x hx]
    exact (ρ ⟨x, hx⟩).2
  let R₁ : C(O₁, D) := ⟨fun x => ⟨R x, x.2⟩, by fun_prop⟩
  -- the homotopy in the Euclidean space, extended
  have hemb : IsClosedEmbedding (Prod.map id Subtype.val : I × Γ → I × X) :=
    IsClosedEmbedding.id.prodMap hΓ.isClosedEmbedding_subtypeVal
  obtain ⟨K, hK⟩ := ContinuousMap.exists_extension hemb (e.comp H.toContinuousMap)
  have hK' : ∀ t x (hx : x ∈ Γ), K (t, x) = e (H (t, ⟨x, hx⟩)) := fun t x hx =>
    DFunLike.congr_fun hK ((t, ⟨x, hx⟩) : I × Γ)
  -- corrected at the ends
  let P : I × O₁ → EuclideanSpace ℝ (Fin N) := fun p => K (p.1, p.2) +
    ((1 - (p.1 : ℝ)) • (e (E (R₁ p.2)) - K (0, p.2)) + (p.1 : ℝ) • (e p.2 - K (1, p.2)))
  have hP : Continuous P := by fun_prop
  have hPΓ : ∀ t (x : O₁), x.1 ∈ Γ → P (t, x) ∈ U := fun t x hx => by
    have e0 : (E (R₁ x) : X) = H (0, ⟨x.1, hx⟩) := by
      rw [H.apply_zero]
      exact congrArg E (Subtype.ext (hR' x.1 hx))
    have e1 : H (1, ⟨x.1, hx⟩) = x.1 := H.apply_one _
    simp [P, hK' _ _ hx, e0, e1, hre]
  let O₂ : Set O₁ := {x | ∀ t : I, P (t, x) ∈ U}
  have hO₂ : IsOpen O₂ := by
    refine isOpen_iff_eventually.2 fun x hx => ?_
    have hev : ∀ t ∈ (univ : Set I), ∀ᶠ z : O₁ × I in 𝓝 (x, t), P (z.2, z.1) ∈ U := fun t _ =>
      ((hU.preimage hP).preimage continuous_swap).mem_nhds (show (x, t).swap ∈ P ⁻¹' U from hx t)
    have := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (y : O₁) (t : I) => P (t, y) ∈ U) hev
    exact this.mono fun y hy t => hy t (mem_univ _)
  set O : Set X := Subtype.val '' O₂
  have hO : IsOpen O := hO₁o.isOpenMap_subtype_val _ hO₂
  refine ⟨O, hO, fun x hx => ⟨⟨x, hΓO₁ hx⟩, fun t => hPΓ t _ hx, rfl⟩, ?_⟩
  have hsub : O ⊆ O₁ := image_subset_iff.2 fun x _ => x.2
  let incl : C(O, O₁) := ⟨inclusion hsub, continuous_inclusion hsub⟩
  have hmem : ∀ (p : I × O), P (p.1, incl p.2) ∈ U := by
    rintro ⟨t, _, x, hx, rfl⟩
    exact hx t
  have hhom : (E.comp (R₁.comp incl)).Homotopic (subtypeInclusion O) :=
    ⟨{ toFun := fun p => r (P (p.1, incl p.2))
       continuous_toFun := hr.comp_continuous (hP.comp (by fun_prop)) hmem
       map_zero_left := fun x => by simp [P, incl, R₁, hre]
       map_one_left := fun x => by simp [P, incl, hre, subtypeInclusion] }⟩
  obtain ⟨b, -, hb⟩ :=
    (vanishesOnRelCycles_of_homotopic ha (R₁.comp incl) E (hE a ha) hhom).exists_primitive
  exact ⟨b, fun s hs => by rw [coboundaryOne_eq_evalChain, hb s hs]⟩

end Canon

end
