/-
The double of a closed surface in a part of the 3-sphere has two sheets.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Lemmas.Manifold3.TubularBoundaryBicollar
import Canon.Lemmas.Manifold3.TubularBoundaryCover
import Canon.Lemmas.Surface.AntipodalQuotient
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The sheets over closed components of a one-sided surface

A closed surface in the 3-sphere is two-sided.  In the form needed here: let `D` be the boundary
of a tubular neighbourhood of a surface in a 3-manifold `A` inside the 3-sphere.  The exchange of
the ends of the segments moves each closed component of `D` to another one.  Otherwise the
segments over such a component would give a map of the 3-sphere to a real projective space that
does not lift to the sphere.

## Main results

* `Manifold3.TubularBoundary.isOpen_image_val_segments`
* `Manifold3.TubularBoundary.exchange_notMem`
* `Manifold3.TubularBoundary.isEmpty_component_homeomorph_sphere`
-/

open Set Topology Function Metric

noncomputable section

namespace Manifold3.TubularBoundary

variable {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {S D : Set A} {τ : D → D}
  {h : D × unitInterval → A} {C : Set D}

/-- The segments over a clopen part of the double that is carried to itself and misses the
boundary fill, without their ends in the double, an open subset of the sphere. -/
theorem isOpen_image_val_segments (hM : TopManifold.IsTopologicalManifold 3 A)
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h)
    (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (hfr : frontier (range h) = D) (hC : IsClopen C)
    (hinv : ∀ x ∈ C, τ x ∈ C) (hb : ∀ x ∈ C, (x : A) ∉ TopManifold.boundary 3 A) :
    IsOpen (Subtype.val '' (h '' (C ×ˢ {t | t ≠ 1}))) := by
  -- open in the manifold
  set V := h '' (C ×ˢ {t : unitInterval | t ≠ 1}) with hV
  have hVo : IsOpen V := by
    have hV' : V = interior (range h) ∩ (h '' (Cᶜ ×ˢ univ) ∪ D)ᶜ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        refine ⟨segment_mem_interior h1 hinj hfr x ht, ?_⟩
        rintro (⟨⟨y, s⟩, ⟨hy, -⟩, he⟩ | hD)
        · rcases ((hinj _ _ _ _).1 he.symm).2 with rfl | ⟨-, rfl⟩
          · exact hy hx
          · exact hy (hinv x hx)
        · exact ht ((hinj x ⟨_, hD⟩ t 1).1 (h1 ⟨_, hD⟩).symm).1
      · rintro _ ⟨hy, hn⟩
        obtain ⟨⟨x, t⟩, rfl⟩ := interior_subset hy
        refine ⟨(x, t), ⟨?_, fun ht : t = 1 => hn (Or.inr ?_)⟩, rfl⟩
        · by_contra hx
          exact hn (Or.inl ⟨(x, t), ⟨hx, trivial⟩, rfl⟩)
        · rw [ht, h1]
          exact x.2
    rw [hV']
    exact isOpen_interior.inter
      ((hcl _ (hC.compl.isClosed.prod isClosed_univ)).union hDp.2.1).isOpen_compl
  -- interior points of the manifold are interior in the sphere
  have hsph : Canon.manifoldInterior 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = univ :=
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
    Canon.manifoldInterior_eq_univ_of_chartedSpace
  have hint : IsOpenMap fun y : Canon.manifoldInterior 3 A =>
      ((y : A) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine Canon.isOpenMap_of_injective_interior (n := 3) (fun y => ?_)
      (fun z => hsph ▸ mem_univ z) (continuous_subtype_val.comp continuous_subtype_val)
      (Subtype.val_injective.comp Subtype.val_injective)
    obtain ⟨e, he⟩ := y.2
    have : Nonempty (Canon.manifoldInterior 3 A) := ⟨y⟩
    exact ⟨(IsOpenEmbedding.toOpenPartialHomeomorph _
      Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal).trans e, by simpa using he⟩
  -- the open segments
  have hD2 := hDp.isTopologicalManifold hM
  let g : C × Ioo (0 : ℝ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => (h (p.1.1, ⟨p.2, p.2.2.1.le, p.2.2.2.le⟩) : A)
  have hgc : Continuous g := by fun_prop
  have hgi : Injective g := fun p q hpq => by
    obtain ⟨hst, hxy⟩ := (hinj _ _ _ _).1 (Subtype.ext hpq)
    exact Prod.ext (Subtype.ext (hxy.resolve_right fun h2 =>
      p.2.2.1.ne' (congrArg Subtype.val h2.1))) (Subtype.ext (congrArg Subtype.val hst :))
  have hgo : IsOpenMap g := by
    refine Canon.isOpenMap_of_injective_interior (n := 3) (fun p => ?_)
      (fun z => hsph ▸ mem_univ z) hgc hgi
    have hp : (p.1 : D) ∈ Canon.manifoldInterior 2 D := by
      by_contra hp
      refine hb p.1 p.1.2 ((hDp.mem_boundary_subtype_iff _).1 ?_)
      rw [hD2.boundary_eq_other]
      exact hp
    obtain ⟨e, he⟩ := hp
    have : Nonempty C := ⟨p.1⟩
    have : Nonempty (Ioo (0 : ℝ) 1) := ⟨p.2⟩
    exact ⟨(((IsOpenEmbedding.toOpenPartialHomeomorph _ hC.isOpen.isOpenEmbedding_subtypeVal).trans
      e).prod (IsOpenEmbedding.toOpenPartialHomeomorph _
        isOpen_Ioo.isOpenEmbedding_subtypeVal)).transHomeomorph Canon.planeProdLine,
      by simpa using he⟩
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · -- a foot
    have hfoot : h (x, 0) ∈ Canon.manifoldInterior 3 A := by
      by_contra hn
      refine hb x hx ((coe_mem_boundary_iff hSp hDp hτ hfix hh hcl hinj hS x).2 ?_)
      rw [hM.boundary_eq_other]
      exact hn
    refine ⟨_, ?_, hint _ (hVo.preimage continuous_subtype_val),
      ⟨⟨_, hfoot⟩, ⟨(x, 0), ⟨hx, zero_ne_one⟩, rfl⟩, rfl⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · refine ⟨range g, ?_, hgo.isOpen_range, ⟨(⟨x, hx⟩,
      ⟨t, t.2.1.lt_of_ne fun e => ht0 (Subtype.ext e.symm),
        t.2.2.lt_of_ne fun e => ht (Subtype.ext e)⟩), rfl⟩⟩
    rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨(p.1.1, _), ⟨p.1.2, fun e => p.2.2.2.ne (congrArg Subtype.val e)⟩, rfl⟩, rfl⟩

/-- The exchange moves each point of a closed connected part of the double, clopen in it and off
the boundary, out of that part. -/
theorem exchange_notMem [CompactSpace A] (hM : TopManifold.IsTopologicalManifold 3 A)
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h)
    (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (hfr : frontier (range h) = D) (hC : IsClopen C)
    (hCp : IsPreconnected C) (hb : ∀ x ∈ C, (x : A) ∉ TopManifold.boundary 3 A) {x₀ : D}
    (hx₀ : x₀ ∈ C) : τ x₀ ∉ C := by
  classical
  intro hmem
  have hinv : ∀ x ∈ C, τ x ∈ C := fun x hx =>
    hCp.subset_isClopen (hC.preimage hτ) ⟨x₀, hx₀, hmem⟩ hx
  -- the classifying vectors on the segments
  let φ : D → EuclideanSpace ℝ (Fin 4) := fun x => (x.1.1 : EuclideanSpace ℝ (Fin 4)) - (τ x).1.1
  have hφc : Continuous φ := by fun_prop
  have hφτ : ∀ x, φ (τ x) = -φ x := fun x => by simp [φ, tau_tau hfix hinj]
  have hφ0 : ∀ x, φ x ≠ 0 := fun x e => hfix x
    (Subtype.ext (Subtype.ext (Subtype.ext (sub_eq_zero.1 e).symm)))
  let w : D × unitInterval → EuclideanSpace ℝ (Fin 4) × ℝ :=
    fun p => ((1 - (p.2 : ℝ)) • φ p.1, (p.2 : ℝ))
  have hw0 : ∀ p, w p ≠ 0 := fun p e => by
    have e2 : (p.2 : ℝ) = 0 := congrArg Prod.snd e
    have e1 : (1 - (p.2 : ℝ)) • φ p.1 = 0 := congrArg Prod.fst e
    rw [e2, sub_zero, one_smul] at e1
    exact hφ0 _ e1
  let u : D × unitInterval → sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 := fun p =>
    ⟨‖w p‖⁻¹ • w p, by simp [norm_smul, norm_ne_zero_iff.2 (hw0 p)]⟩
  have huc : Continuous u := Continuous.subtype_mk
    (((continuous_norm.comp (by fun_prop : Continuous w)).inv₀ fun p =>
      norm_ne_zero_iff.2 (hw0 p)).smul (by fun_prop)) _
  have huτ : ∀ x, u (τ x, 0) = -u (x, 0) := fun x => by
    have hwτ : w (τ x, 0) = -w (x, 0) := by simp [w, hφτ]
    exact Subtype.ext (show ‖w (τ x, 0)‖⁻¹ • w (τ x, 0) = -(‖w (x, 0)‖⁻¹ • w (x, 0)) by
      rw [hwτ, norm_neg, smul_neg])
  -- the projective space
  let rel : Setoid (sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1) :=
    { r := fun a b => b = a ∨ b = -a
      iseqv :=
        ⟨fun a => Or.inl rfl, fun {a b} h' => h'.imp Eq.symm (fun e => by rw [e, neg_neg]),
          fun {a b c} h' h'' => by
            rcases h' with rfl | rfl <;> rcases h'' with rfl | rfl <;> simp⟩ }
  let q : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 → Quotient rel := Quotient.mk rel
  have hfib : ∀ a b, q a = q b ↔ b = a ∨ b = -a := fun a b => Quotient.eq
  have hcov := (Surface.isQuotientCoveringMap_of_antipodal
    (isQuotientMap_quotient_mk' (s := rel)) hfib).isCoveringMap
  have hqu : ∀ p p', h p = h p' → q (u p) = q (u p') := by
    rintro ⟨x, s⟩ ⟨y, t⟩ he
    obtain ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ := (hinj x y s t).1 he
    · rfl
    · exact (hfib _ _).2 (Or.inr (huτ x))
  let pole : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1 := ⟨(0, 1), by simp [Prod.norm_def]⟩
  have hu1 : ∀ x, u (x, 1) = pole := fun x => Subtype.ext (by
    show ‖w (x, 1)‖⁻¹ • w (x, 1) = ((0, 1) : EuclideanSpace ℝ (Fin 4) × ℝ)
    simp [w, Prod.norm_def])
  -- the map of the 3-sphere
  let P : Set (D × unitInterval) := C ×ˢ univ
  let N : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.val '' (h '' P)
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDp.2.1.isCompact
  have hP : IsCompact P := hC.isClosed.isCompact.prod isCompact_univ
  have hNcl : IsClosed N := ((hP.image hh).image continuous_subtype_val).isClosed
  let Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Quotient rel := fun p =>
    if hp : ∃ z ∈ P, (h z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = p then q (u hp.choose)
    else q pole
  have hΦN : ∀ z ∈ P, Φ (h z : A) = q (u z) := fun z hz => by
    have hp : ∃ z' ∈ P, (h z' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = (h z : A) :=
      ⟨z, hz, rfl⟩
    simp only [Φ, dif_pos hp]
    exact hqu _ _ (Subtype.ext hp.choose_spec.2)
  set W := Subtype.val '' (h '' (C ×ˢ {t : unitInterval | t ≠ 1})) with hW
  have hWo : IsOpen W :=
    isOpen_image_val_segments hM hSp hDp hτ hfix hh hcl h1 hinj hS hfr hC hinv hb
  have hΦW : ∀ p ∈ Wᶜ, Φ p = q pole := fun p hp => by
    by_cases hN : p ∈ N
    · obtain ⟨_, ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩, rfl⟩ := hN
      have ht : t = 1 := by
        by_contra ht
        exact hp ⟨_, ⟨(x, t), ⟨hx, ht⟩, rfl⟩, rfl⟩
      rw [hΦN _ ⟨hx, trivial⟩, ht, hu1]
    · exact dif_neg fun ⟨z, hz, e⟩ => hN ⟨_, ⟨z, hz, rfl⟩, e⟩
  have hΦc : Continuous Φ := by
    have hcover : N ∪ Wᶜ = univ := eq_univ_of_forall fun p => (em (p ∈ W)).imp
      (fun ⟨_, ⟨z, hz, e⟩, e'⟩ => ⟨_, ⟨z, ⟨hz.1, trivial⟩, e⟩, e'⟩) id
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hΦW) hNcl hWo.isClosed_compl
    have : CompactSpace P := isCompact_iff_compactSpace.1 hP
    let π : P → N := fun z => ⟨(h z : A), _, ⟨z, z.2, rfl⟩, rfl⟩
    have hπc : Continuous π :=
      (continuous_subtype_val.comp (hh.comp continuous_subtype_val)).subtype_mk _
    have hπ : IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc (by
      rintro ⟨_, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩)
    rw [continuousOn_iff_continuous_domRestrict, hπ.continuous_iff,
      show N.domRestrict Φ ∘ π = fun z : P => q (u z) from funext fun z => hΦN _ z.2]
    exact continuous_quotient_mk'.comp (huc.comp continuous_subtype_val)
  -- its lift
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ⟨Φ, hΦc⟩
    (h (x₀, 0) : A).1 (u (x₀, 0)) (hΦN _ ⟨hx₀, trivial⟩).symm
  have hFq : ∀ x ∈ C, u (x, 0) = F (h (x, 0) : A) ∨ u (x, 0) = -F (h (x, 0) : A) := fun x hx =>
    (hfib _ _).1 ((congrFun hF _).trans (hΦN _ ⟨hx, trivial⟩))
  -- the two signs
  have hGc : Continuous fun x : D => F (h (x, 0) : A) :=
    F.continuous.comp (continuous_subtype_val.comp (hh.comp (Continuous.prodMk_left 0)))
  have hu0 : Continuous fun x : D => u (x, 0) := huc.comp (Continuous.prodMk_left 0)
  have hne : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin 4) × ℝ) 1, v ≠ -v := fun v e => by
    have h2 : (2 : ℝ) • (v : EuclideanSpace ℝ (Fin 4) × ℝ) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 (congrArg Subtype.val e :)
    exact ne_zero_of_mem_unit_sphere v ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  have hsign : ∀ x y, x ∈ C → y ∈ C → u (x, 0) = F (h (x, 0) : A) →
      u (y, 0) = F (h (y, 0) : A) := fun x y hx hy hxF => by
    by_contra hyF
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hCp _ _
      (isClosed_eq hu0 hGc) (isClosed_eq hu0 hGc.neg) (fun z hz => hFq z hz)
      ⟨x, hx, hxF⟩ ⟨y, hy, (hFq y hy).resolve_left hyF⟩
    exact hne _ (hz1.symm.trans hz2)
  have hfoot : h (τ x₀, 0) = h (x₀, 0) :=
    ((hinj x₀ (τ x₀) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
  rcases hFq x₀ hx₀ with hs | hs
  · have := hsign x₀ (τ x₀) hx₀ hmem hs
    rw [hfoot, huτ, ← hs] at this
    exact hne _ this.symm
  · have hs' : u (τ x₀, 0) = F (h (τ x₀, 0) : A) := by rw [hfoot, huτ, hs, neg_neg]
    rw [hsign (τ x₀) x₀ hmem hx₀ hs'] at hs
    exact hne _ hs

/-- The double of a surface without spherical components has none either. -/
theorem isEmpty_component_homeomorph_sphere [CompactSpace A]
    (hM : TopManifold.IsTopologicalManifold 3 A)
    (hSp : TopManifold.IsProperSubmanifold 3 2 S) (hDp : TopManifold.IsProperSubmanifold 3 2 D)
    (hτ : Continuous τ) (hfix : ∀ x, τ x ≠ x) (hh : Continuous h) (hcl : IsClosedMap h)
    (h1 : ∀ x, h (x, 1) = x)
    (hinj : ∀ x y s t, h (x, s) = h (y, t) ↔ s = t ∧ (x = y ∨ (s = 0 ∧ y = τ x)))
    (hS : range (fun x => h (x, 0)) = S) (hfr : frontier (range h) = D)
    (hsph : ∀ y : S, IsEmpty
      (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : D) :
    IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun g => ?_⟩
  set C := connectedComponent x with hCdef
  have hD2 := hDp.isTopologicalManifold hM
  have := hD2.toOther.locallyPathConnectedSpace
  have hC : IsClopen C := isClopen_connectedComponent
  have hb : ∀ z ∈ C, (z : A) ∉ TopManifold.boundary 3 A := fun z hz hzb => by
    have hz2 := (hDp.mem_boundary_subtype_iff z).2 hzb
    have hopen : IsOpenEmbedding (Subtype.val : C → D) := hC.isOpen.isOpenEmbedding_subtypeVal
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have h3 : g ⟨z, hz⟩ ∈ TopManifold.boundary 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (TopManifold.mem_boundary_iff_of_isLocalHomeomorph g.isLocalHomeomorph ⟨z, hz⟩).2
        ((TopManifold.mem_boundary_iff_of_isLocalHomeomorph hopen.isLocalHomeomorph ⟨z, hz⟩).1 hz2)
    rw [TopManifold.boundary_eq_empty_of_chartedSpace] at h3
    exact h3
  have hfree : ∀ z ∈ C, τ z ∉ C := fun z hz =>
    exchange_notMem hM hSp hDp hτ hfix hh hcl h1 hinj hS hfr hC
      isPreconnected_connectedComponent hb hz
  let p := proj h hS
  have hp := continuous_proj hh hS
  have hinjC : Injective fun z : C => p z := fun z z' e => Subtype.ext <| by
    rcases (proj_eq_proj_iff hinj hS).1 e with h2 | h2
    · exact h2.symm
    · exact absurd z'.2 (h2 ▸ hfree z z.2)
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDp.2.1.isCompact
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isClosed.isCompact
  have himg : p '' C = connectedComponent (p x) := by
    refine Subset.antisymm (hp.image_connectedComponent_subset x) ?_
    exact IsClopen.connectedComponent_subset
      ⟨(hC.isClosed.isCompact.image hp).isClosed,
        isOpenMap_proj hτ hfix hh hcl hinj hS _ hC.isOpen⟩
      (mem_image_of_mem p mem_connectedComponent)
  let e : C ≃ₜ connectedComponent (p x) :=
    ((hp.comp continuous_subtype_val).isClosedEmbedding hinjC).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (show range (p ∘ Subtype.val) = _ by
        rw [range_comp, Subtype.range_coe]; exact himg))
  exact (hsph (p x)).false (e.symm.trans g)

end Manifold3.TubularBoundary

end
