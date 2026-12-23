/-
The bound on non-planar parts in a compact three-manifold.
-/
import Canon.Bridge.Proofs.KneserMilnor.DisjointCollars
import Canon.Bridge.Proofs.KneserMilnor.Parts
import Canon.Bridge.Proofs.KneserMilnor.SideModel
import Canon.Bridge.Proofs.KneserMilnor.Straighten
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.MeshExistence

/-!
# Sphere families in a side model

A compact three-manifold is a compact side in a smooth manifold without boundary.  There a family
of spheres is made smooth on its shells by a homeomorphism which keeps the side and its edge, so
the bound for smooth families bounds the non-planar parts.

* `KneserMilnor.exists_bound_hasNonplanarParts`
-/

open Set Metric Filter Topology Function TopologicalSpace Geometry
open scoped Manifold ContDiff

noncomputable section

universe u

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Space minus the origin. -/
private def punctured : Opens E3 :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- Polar coordinates are a local diffeomorphism of the cylinder with space. -/
theorem isLocalDiffeomorph_radial :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun p : S2 × ℝ ↦ Real.exp p.2 • (p.1 : E3)) := by
  classical
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let v₀ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let inv : E3 → S2 × ℝ := fun x ↦
    (if h : x = 0 then v₀ else ⟨‖x‖⁻¹ • x, by simp [norm_smul, h]⟩, Real.log ‖x‖)
  have hto : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (fun p : S2 × ℝ ↦ Real.exp p.2 • (p.1 : E3)) :=
    (Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
      ((contMDiff_coe_sphere (E := E3) (n := 2)).comp contMDiff_fst)
  have hinv : ∀ x : E3, x ≠ 0 → ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ inv x := by
    intro x hx
    refine ContMDiffAt.prodMk ?_ ((contDiffAt_norm ℝ hx).log (norm_ne_zero_iff.2 hx)).contMDiffAt
    have h : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : punctured ↦ ‖(y : E3)‖⁻¹ • (y : E3) := fun y ↦ by
      have hy : (y : E3) ≠ 0 := y.2
      have h' : ContDiffAt ℝ ∞ (fun z : E3 ↦ ‖z‖⁻¹ • z) (y : E3) :=
        ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
      exact h'.contMDiffAt.comp y (contMDiff_subtype_val y)
    have h' := (h.codRestrict_sphere (n := 2) fun y : punctured ↦ by
      simp [norm_smul, show (y : E3) ≠ 0 from y.2]) ⟨x, hx⟩
    refine contMDiffAt_subtype_iff.1 (h'.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_))
    apply Subtype.ext
    simp [show (y : E3) ≠ 0 from y.2]
  intro p
  refine ⟨{ toFun := fun p ↦ Real.exp p.2 • (p.1 : E3)
            invFun := inv
            source := univ
            target := {0}ᶜ
            map_source' := fun q _ ↦ by simp [ne_zero_of_mem_unit_sphere q.1, (Real.exp_pos _).ne']
            map_target' := fun _ _ ↦ mem_univ _
            left_inv' := fun q _ ↦ ?_
            right_inv' := fun x hx ↦ ?_
            open_source := isOpen_univ
            open_target := isOpen_compl_singleton
            contMDiffOn_toFun := hto.contMDiffOn
            contMDiffOn_invFun := fun x hx ↦ (hinv x hx).contMDiffWithinAt },
    mem_univ p, fun _ _ ↦ rfl⟩
  · have h0 : Real.exp q.2 • (q.1 : E3) ≠ 0 :=
      smul_ne_zero (Real.exp_pos _).ne' (ne_zero_of_mem_unit_sphere q.1)
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [inv, h0, norm_smul, smul_smul, (Real.exp_pos q.2).ne']
    · simp [inv, norm_smul]
  · have hx' : x ≠ 0 := hx
    simp [inv, hx', Real.exp_log, smul_smul]

variable {P : Type*} [TopologicalSpace P] [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P] [T2Space P]

omit [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P] [T2Space P] in
/-- A homeomorphism which fixes the points outside a set carries the set to itself. -/
theorem image_eq_of_fix {Ψ : P ≃ₜ P} {R : Set P} (h : ∀ y ∉ R, Ψ y = y) : Ψ '' R = R := by
  rw [← compl_compl R, image_compl_eq Ψ.bijective]
  congr 1
  ext y
  exact ⟨fun ⟨z, hz, e⟩ ↦ by rwa [← e, h z hz], fun hy ↦ ⟨y, hy, h y hy⟩⟩

/-- A bicollar becomes smooth on a thicker shell after a homeomorphism supported in its range. -/
theorem exists_smoothing {c : S2 × ℝ → P} (hc : IsOpenEmbedding c) :
    ∃ Ψ : P ≃ₜ P, (∀ y ∉ range c, Ψ y = y) ∧ ∀ p : S2 × ℝ, |p.2| ≤ 2 →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (Ψ ∘ c) p := by
  obtain ⟨r, hr⟩ := Manifold3.RoundSphere.exists_homeomorph_radial E3
  let R : S2 × ℝ ≃ₜ punctured := r
  let f : punctured → P := c ∘ R.symm
  have hf : IsOpenEmbedding f := hc.comp R.symm.isOpenEmbedding
  obtain ⟨Ψ, D, -, hΨ, hreg⟩ := exists_homeomorph_regular hf
    ((isCompact_univ.prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).image R.continuous)
  refine ⟨Ψ, fun y hy ↦ hΨ y fun h ↦ hy ?_, fun p hp ↦ ?_⟩
  · obtain ⟨x, -, rfl⟩ := h
    exact ⟨R.symm x, rfl⟩
  · have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Ψ ∘ f) (R p) :=
      hreg ⟨p, ⟨mem_univ _, abs_le.1 hp⟩, rfl⟩
    have h2 : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ R p := by
      refine IsLocalDiffeomorphAt.of_comp (f := ((↑) : punctured → E3))
        (punctured.isLocalDiffeomorph_val _) R.continuous.continuousAt ?_
      exact (isLocalDiffeomorph_radial p).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ hr q.1 q.2)
    exact (h2.comp (K := 𝓡 3) (P := P) h1).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [f])

/-- Bicollars with disjoint ranges become smooth on thicker shells together. -/
theorem exists_smoothing_family {ι : Type*} {c : ι → S2 × ℝ → P}
    (hc : ∀ i, IsOpenEmbedding (c i)) (hd : Pairwise fun i j ↦ Disjoint (range (c i)) (range (c j)))
    (s : Finset ι) :
    ∃ Ψ : P ≃ₜ P, (∀ y, (∀ i ∈ s, y ∉ range (c i)) → Ψ y = y) ∧ ∀ i ∈ s, ∀ p : S2 × ℝ, |p.2| ≤ 2 →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (Ψ ∘ c i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.refl P, fun _ _ ↦ rfl, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨Ψ, hΨ, hΨr⟩ := ih
    obtain ⟨Φ, hΦ, hΦr⟩ := exists_smoothing (hc a)
    refine ⟨Φ.trans Ψ, fun y hy ↦ ?_, ?_⟩
    · rw [Homeomorph.trans_apply, hΦ y (hy a (Finset.mem_insert_self a s)),
        hΨ y fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)]
    · intro i hi p hp
      rcases Finset.mem_insert.1 hi with rfl | hi
      · refine (hΦr p hp).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ hΨ _ fun j hj ↦ ?_)
        exact disjoint_left.1 (hd (fun h : i = j ↦ ha (h ▸ hj)))
          ((image_eq_of_fix hΦ).subset ⟨_, mem_range_self q, rfl⟩)
      · refine (hΨr i hi p hp).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ congrArg Ψ ?_)
        exact hΦ _ (disjoint_left.1 (hd (fun h : i = a ↦ ha (h ▸ hi))) (mem_range_self q))

omit [ChartedSpace E3 P] [IsManifold (𝓡 3) ∞ P] [T2Space P] in
/-- An embedding carries the components of a set to those of its image. -/
theorem image_connectedComponentIn_of_isEmbedding {X : Type*} [TopologicalSpace X] {f : X → P}
    (hf : IsEmbedding f) {s : Set X} {x : X} (hx : x ∈ s) :
    f '' connectedComponentIn s x = connectedComponentIn (f '' s) (f x) := by
  refine subset_antisymm ((isPreconnected_connectedComponentIn.image _
    hf.continuous.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hx, rfl⟩ (image_mono (connectedComponentIn_subset _ _))) ?_
  have hsub : connectedComponentIn (f '' s) (f x) ⊆ range f :=
    (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
  have hD : IsPreconnected (f ⁻¹' connectedComponentIn (f '' s) (f x)) := by
    rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
    exact isPreconnected_connectedComponentIn
  have h : f ⁻¹' connectedComponentIn (f '' s) (f x) ⊆ connectedComponentIn s x :=
    hD.subset_connectedComponentIn
      (show x ∈ f ⁻¹' connectedComponentIn (f '' s) (f x) from
        mem_connectedComponentIn ⟨x, hx, rfl⟩)
      fun z hz ↦ hf.injective.mem_set_image.1 (connectedComponentIn_subset _ _ hz)
  exact (image_preimage_eq_of_subset hsub).superset.trans (image_mono h)

/-- The non-planar parts of the families of spheres in a compact three-manifold are bounded in
number. -/
theorem exists_bound_hasNonplanarParts
    (hcore : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
      [T2Space N] [SigmaCompactSpace N] {k : ℕ} {K : SimplicialComplex ℝ (Fin k → ℝ)}
      {φ : (Fin k → ℝ) → N}, Canon.IsMesh K φ → ∃ B : ℕ, ∀ h, IsSphereSystem h →
        {x | h x = 0} ⊆ interior (φ '' K.space) → (goodPieces K φ h).encard ≤ B)
    (M : Type u) [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    ∃ B : ℕ, ∀ n, HasNonplanarParts M n → n ≤ B := by
  have hT2 : T2Space M := hM.2.1
  rcases isEmpty_or_nonempty M with hE | hne
  · refine ⟨0, fun n ⟨m, F, _⟩ ↦ ?_⟩
    obtain ⟨v⟩ := ((NormedSpace.sphere_nonempty (E := E3) (x := 0)).2 zero_le_one).to_subtype
    exact isEmptyElim (F.chart 0 (v, 0))
  obtain ⟨P, _, _, _, _, _, g, hg, -, e, he⟩ := exists_compactSideModel hM.toOther
  have : Nonempty P := hne.map fun x ↦ (e x : P)
  obtain ⟨k, K, φ, hK, hsub⟩ := Canon.exists_isMesh hg.isCompact
  obtain ⟨Bc, hBc⟩ := hcore hK
  obtain ⟨B, hB⟩ := exists_bound_parts K φ hg hsub hBc
  refine ⟨B, fun n ⟨m, F, C, hC, hCk⟩ ↦ ?_⟩
  obtain ⟨G, hbody, -, -, hdis⟩ := F.exists_disjoint_ranges
  have hedge : ∀ x, g (e x) = 0 ↔ x ∈ TopManifold.boundary 3 M := fun x ↦ by
    rw [he, hM.boundary_eq_other]
  let ι : M → P := fun x ↦ (e x : P)
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hι0 : ∀ x, 0 ≤ g (ι x) := fun x ↦ (e x).2
  have hιr : range ι = {x | 0 ≤ g x} := by
    rw [show ι = Subtype.val ∘ e from rfl, range_comp, e.range_coe, image_univ, Subtype.range_coe]
  have hint : ∀ x, x ∉ TopManifold.boundary 3 M ↔ 0 < g (ι x) := fun x ↦ by
    rw [← hedge, lt_iff_le_and_ne]
    exact ⟨fun h ↦ ⟨hι0 x, Ne.symm h⟩, fun h ↦ Ne.symm h.2⟩
  -- the side model is open in the interior
  have hU : IsOpen (TopManifold.boundary 3 M)ᶜ := by
    rw [show (TopManifold.boundary 3 M)ᶜ = ι ⁻¹' {y | 0 < g y} from ext hint]
    exact (isOpen_lt continuous_const hg.contMDiff.continuous).preimage hι.continuous
  have hιo : IsOpenEmbedding ((TopManifold.boundary 3 M)ᶜ.domRestrict ι) := by
    refine ⟨hι.comp IsEmbedding.subtypeVal, ?_⟩
    rw [Set.range_domRestrict, show ι '' (TopManifold.boundary 3 M)ᶜ = {y | 0 < g y} from ?_]
    · exact isOpen_lt continuous_const hg.contMDiff.continuous
    ext y
    refine ⟨fun ⟨x, hx, e⟩ ↦ e ▸ (hint x).1 hx, fun hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hιr.superset (show 0 ≤ g y from le_of_lt hy)
    exact ⟨x, (hint x).2 hy, rfl⟩
  obtain ⟨r, hr, -, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  have hch : ∀ i p, G.chart i p ∈ (TopManifold.boundary 3 M)ᶜ := fun i p h ↦ by
    rw [TopManifold.mem_boundary_iff_of_isOpenEmbedding (G.isOpenEmbedding i),
      ← TopManifold.mem_boundary_iff_of_isOpenEmbedding hr,
      TopManifold.boundary_euclideanSpace] at h
    exact h
  let c : Fin (m + 1) → S2 × ℝ → P := fun i ↦ ι ∘ G.chart i
  have hc : ∀ i, IsOpenEmbedding (c i) := fun i ↦
    (hιo.comp ((hU.isOpenEmbedding_subtypeVal).of_comp
      (codRestrict (G.chart i) _ (hch i)) (G.isOpenEmbedding i :)) :)
  have hcd : Pairwise fun i j ↦ Disjoint (range (c i)) (range (c j)) := fun i j hij ↦ by
    show Disjoint (range (c i)) (range (c j))
    rw [show range (c i) = ι '' range (G.chart i) from range_comp _ _,
      show range (c j) = ι '' range (G.chart j) from range_comp _ _]
    exact disjoint_image_of_injective hι.injective (hdis hij)
  have hcg : ∀ i, range (c i) ⊆ {x | 0 < g x} := fun i ↦ range_subset_iff.2 fun p ↦
    (hint _).1 (hch i p)
  obtain ⟨Ψ, hΨ, hΨr⟩ := exists_smoothing_family hc hcd Finset.univ
  have hfix : ∀ y ∉ ⋃ i, range (c i), Ψ y = y := fun y hy ↦
    hΨ y fun i _ hi ↦ hy (mem_iUnion.2 ⟨i, hi⟩)
  have hpos : ∀ y, 0 < g y → 0 < g (Ψ y) := fun y hy ↦ by
    by_cases h : y ∈ ⋃ i, range (c i)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 ((image_eq_of_fix hfix).subset ⟨y, h, rfl⟩)
      exact hcg i hi
    · rwa [hfix y h]
  have hzero : ∀ y, g y = 0 → Ψ y = y := fun y hy ↦ hfix y fun h ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact (hcg i hi).ne' hy
  have hside : Ψ '' {y | 0 ≤ g y} = {y | 0 ≤ g y} := by
    refine subset_antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨y, hy, rfl⟩
      rcases (show 0 ≤ g y from hy).lt_or_eq with h | h
      · exact (hpos y h).le
      · show 0 ≤ g (Ψ y)
        rwa [hzero y h.symm]
    · by_cases h : y ∈ ⋃ i, range (c i)
      · obtain ⟨z, hz, rfl⟩ := (image_eq_of_fix hfix).superset h
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        exact ⟨z, (show 0 ≤ g z from le_of_lt (hcg i hi)), rfl⟩
      · exact ⟨y, hy, hfix y h⟩
  let d : Fin (m + 1) → S2 × ℝ → P := fun i ↦ Ψ ∘ c i
  have hY : cutComplement d ∩ {x | 0 ≤ g x} = Ψ '' (ι '' G.body) := by
    rw [SphereFamily.body, compl_eq_univ_sdiff, image_sdiff hι.injective, image_univ, hιr,
      image_sdiff Ψ.injective, hside, image_iUnion, image_iUnion, sdiff_eq, inter_comm]
    congr 1
    ext y
    simp [cutComplement, d, c, abs_lt]
  refine hB (m + 1) d (fun i ↦ Ψ.isOpenEmbedding.comp (hc i)) ?_ (fun i ↦ ?_)
    (fun i p hp ↦ hΨr i (Finset.mem_univ i) p hp) n (fun j ↦ Ψ '' (ι '' C j)) ?_ fun j ↦ ?_
  · intro i j hij
    show Disjoint (range (d i)) (range (d j))
    rw [show range (d i) = Ψ '' range (c i) from range_comp _ _,
      show range (d j) = Ψ '' range (c j) from range_comp _ _]
    exact disjoint_image_of_injective Ψ.injective (hcd hij)
  · rintro _ ⟨p, rfl⟩
    exact hpos _ (hcg i (mem_range_self p))
  · exact fun a b h ↦ hC (image_injective.2 hι.injective (image_injective.2 Ψ.injective h))
  · obtain ⟨hnp, x, hx, hCx⟩ := hCk j
    rw [← hbody] at hx hCx
    refine ⟨?_, Ψ (ι x), hY.superset ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    · by_cases hb : C j ⊆ (TopManifold.boundary 3 M)ᶜ
      · exact Or.inl fun h ↦ hnp ((show IsPlanar (ι '' C j) by
          simpa [Ψ.preimage_image] using IsPlanar.preimage Ψ h).of_image hU hιo hb)
      · obtain ⟨y, hy, hyb⟩ := not_subset.1 hb
        have hy0 : g (ι y) = 0 := (hedge y).2 (not_not.1 hyb)
        exact Or.inr ⟨ι y, ⟨ι y, ⟨y, hy, rfl⟩, hzero _ hy0⟩, hy0⟩
    · rw [hY, hCx, image_connectedComponentIn_of_isEmbedding hι hx,
        Ψ.image_connectedComponentIn (show ι x ∈ ι '' G.body from ⟨x, hx, rfl⟩)]

end KneserMilnor
