/-
Isotopic isomorphisms of world sheets and homotopies through homeomorphisms that keep the arcs.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Brouwer.ChartedDomain
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Follow
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.NearBoundary
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.NearBulk
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Proofs.Homotopy
import Canon.Lemmas.DefectTQFT.FRS.MappingClass.Tracks

/-!
# Mapping classes of world sheets

Isomorphisms of world sheets are smooth and keep the directions of the insertions.  Two of them
which map arcs through the insertions to arcs are smoothly isotopic exactly when they are homotopic
through homeomorphisms that keep the arcs and the labels of the boundary segments.

## Main results

* `DefectTQFT.FRS.WorldSheet.Iso.isIsotopic_iff_exists_homotopy_arcs`.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Function
open scoped ContDiff Manifold Topology unitInterval

noncomputable section

universe w v u

namespace DefectTQFT.FRS.WorldSheet

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A}

/-- Distinct insertions are at distinct points. -/
theorem injective_pt (Y : WorldSheet k A) : Injective (Sum.elim Y.bulkPt Y.bdryPt) :=
  Y.bulkPt_injective.sumElim Y.bdryPt_injective fun a b h =>
    (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨Y.bulkPt_interior a, h ▸ Y.bdryPt_boundary b⟩

namespace Iso

/-- Isomorphisms with the same map of the surfaces are equal. -/
theorem eq_of_toDiffeomorph_eq {f g : Iso X Y} (h : f.toDiffeomorph = g.toDiffeomorph) :
    f = g := by
  have h1 : f.bulkEquiv = g.bulkEquiv := Equiv.ext fun b => Y.bulkPt_injective
    ((f.map_bulkPt b).symm.trans ((congrArg (fun φ => φ (X.bulkPt b)) h).trans (g.map_bulkPt b)))
  have h2 : f.bdryEquiv = g.bdryEquiv := Equiv.ext fun b => Y.bdryPt_injective
    ((f.map_bdryPt b).symm.trans ((congrArg (fun φ => φ (X.bdryPt b)) h).trans (g.map_bdryPt b)))
  cases f
  cases g
  cases h
  cases h1
  cases h2
  rfl

/-- An isotopy of isomorphisms keeps the images of the insertions. -/
theorem apply_pt_eq_of_isotopy {F : ℝ → Iso X Y}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun p : ℝ × X.carrier => (F p.1).toDiffeomorph p.2) (t : ℝ) (b : X.Bulk ⊕ X.Bdry) :
    (F t).toDiffeomorph (Sum.elim X.bulkPt X.bdryPt b) =
      (F 0).toDiffeomorph (Sum.elim X.bulkPt X.bdryPt b) := by
  set x := Sum.elim X.bulkPt X.bdryPt b with hx
  have hc : Continuous fun s : ℝ => (F s).toDiffeomorph x :=
    hF.continuous.comp (Continuous.prodMk_left x)
  have hfin : (range fun s : ℝ => (F s).toDiffeomorph x).Finite :=
    ((finite_range Y.bulkPt).union (finite_range Y.bdryPt)).subset (by
      rintro _ ⟨s, rfl⟩
      rcases b with b | b
      · exact Or.inl ⟨_, ((F s).map_bulkPt b).symm⟩
      · exact Or.inr ⟨_, ((F s).map_bdryPt b).symm⟩)
  have hsub : (range fun s : ℝ => (F s).toDiffeomorph x).Subsingleton :=
    not_nontrivial_iff.1 fun h => (isPreconnected_range hc).infinite_of_nontrivial h hfin
  exact hsub (mem_range_self t) (mem_range_self 0)

/-- The ratio of two isomorphisms which agree at the bulk insertions keeps the directions there. -/
theorem exists_mfderiv_ratio (f g : Iso X Y)
    (h : ∀ b, g.toDiffeomorph (X.bulkPt b) = f.toDiffeomorph (X.bulkPt b)) (b : Y.Bulk) :
    (f.toDiffeomorph.symm.trans g.toDiffeomorph) (Y.bulkPt b) = Y.bulkPt b ∧
      ∃ c > (0 : ℝ), tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2)
        (f.toDiffeomorph.symm.trans g.toDiffeomorph) (Y.bulkPt b) (Y.bulkVec b)) =
          c • tangentCoord (Y.bulkVec b) := by
  obtain ⟨b, rfl⟩ := f.bulkEquiv.surjective b
  have hg : g.bulkEquiv b = f.bulkEquiv b :=
    Y.bulkPt_injective ((g.map_bulkPt b).symm.trans ((h b).trans (f.map_bulkPt b)))
  have hs : f.toDiffeomorph.symm (Y.bulkPt (f.bulkEquiv b)) = X.bulkPt b := by
    rw [← f.map_bulkPt b, Diffeomorph.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · show g.toDiffeomorph (f.toDiffeomorph.symm (Y.bulkPt (f.bulkEquiv b))) = _
    rw [hs, h, f.map_bulkPt]
  · have h1 := g.map_bulkVec b
    rw [hg] at h1
    exact Manifold.exists_mfderiv_trans_eq_smul _ _ hs (Manifold.exists_mfderiv_symm_eq_smul _
      (f.map_bulkPt b) (f.map_bulkVec b)) h1

/-- A map which fixes an arc in the boundary of a surface fixes the boundary near it. -/
theorem eventually_eq_self_of_arc {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {φ : S → S} {a : ℝ → S}
    (ha : Continuous a) {δ : ℝ} (hδ : 0 < δ) (hinj : InjOn a (Icc (-δ) δ))
    (hb : ∀ s, a s ∈ (𝓡∂ 2).boundary S) (h : ∀ᶠ s in 𝓝 0, φ (a s) = a s) :
    ∀ᶠ x in 𝓝 (a 0), x ∈ (𝓡∂ 2).boundary S → φ x = x := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  obtain ⟨V, hV, hVo, h0⟩ := eventually_nhds_iff.1 (h.and (Icc_mem_nhds (neg_lt_zero.2 hδ) hδ))
  have ho : IsOpen ((fun s => (⟨a s, hb s⟩ : (𝓡∂ 2).boundary S)) '' V) :=
    Brouwer.isOpen_image_of_charted (E := ℝ) (F := EuclideanSpace ℝ (Fin 1)) (by simp) hVo
      (ha.subtype_mk hb).continuousOn
      fun s hs t ht hst => hinj (hV s hs).2 (hV t ht).2 (congrArg Subtype.val hst)
  have h1 : ∀ᶠ x : (𝓡∂ 2).boundary S in 𝓝 ⟨a 0, hb 0⟩, φ x = x := by
    refine eventually_of_mem (ho.mem_nhds ⟨0, h0, rfl⟩) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (hV s hs).1
  exact eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ _ fun x => φ x = x).1 h1)

/-- **From homotopies to isotopies.** -/
theorem isIsotopic_of_homotopy (f g : Iso X Y) {α : X.Bulk → ℝ → X.carrier}
    (hα : ∀ b, Continuous (α b)) (hinj : ∀ b, ∀ᶠ s in 𝓝[≠] 0, α b s ≠ α b 0)
    (hα0 : ∀ b, α b 0 = X.bulkPt b) {F : I → X.carrier ≃ₜ Y.carrier}
    (hF0 : ∀ x, F 0 x = f.toDiffeomorph x) (hF1 : ∀ x, F 1 x = g.toDiffeomorph x)
    (hF : Continuous fun p : I × X.carrier => F p.1 p.2)
    (harc : ∀ b, ∀ᶠ s in 𝓝 0, ∀ t, F t (α b s) = f.toDiffeomorph (α b s))
    (hbd : ∀ b t, F t (X.bdryPt b) = f.toDiffeomorph (X.bdryPt b)) : f.IsIsotopic g := by
  set e := f.toDiffeomorph with he
  have hpt : ∀ b t, F t (X.bulkPt b) = e (X.bulkPt b) := fun b t => by
    have h := (harc b).self_of_nhds t
    rwa [hα0] at h
  have hfg : ∀ b, g.toDiffeomorph (X.bulkPt b) = f.toDiffeomorph (X.bulkPt b) := fun b =>
    (hF1 _).symm.trans (hpt b 1)
  obtain ⟨ψ, hψ, hψ0, hψp, hψv, hψb, hψ1, hψf⟩ := exists_isotopy_eq_near_bulk
    (φ := e.symm.trans g.toDiffeomorph) (f.preserves.diffeomorph_symm.diffeomorph_trans g.preserves)
    (fun b => (exists_mfderiv_ratio f g hfg b).1) fun b => (exists_mfderiv_ratio f g hfg b).2
  -- the homotopy on the second world sheet, with the germs at the bulk insertions taken off
  let G : I → Y.carrier ≃ₜ Y.carrier := fun t =>
    (e.symm.toHomeomorph.trans (F t)).trans (ψ t).symm.toHomeomorph
  have hG : ∀ t y, G t y = (ψ t).symm (F t (e.symm y)) := fun _ _ => rfl
  have hGp : ∀ t b, G t (Y.bulkPt b) = Y.bulkPt b := fun t b => by
    obtain ⟨b, rfl⟩ := f.bulkEquiv.surjective b
    rw [hG, ← f.map_bulkPt b, ← he, e.symm_apply_apply, hpt, he, f.map_bulkPt b]
    exact (ψ t).injective (((ψ t).apply_symm_apply _).trans (hψp t _).symm)
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨp, hΨb⟩ := Surface.exists_isotopy_eq_near_marked Y.orientation
    (finite_range Y.bulkPt) (range_subset_iff.2 Y.bulkPt_interior)
    (φ := e.symm.trans g.toDiffeomorph) hψ hψ0 (forall_mem_range.2 hψ1)
    (F := fun z : I × Y.carrier => G z.1 z.2)
    ((Manifold.contMDiff_symm_family hψ hψb).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (hF.comp (continuous_fst.prodMk
        (e.symm.continuous.comp continuous_snd)))))
    (fun y => by
      show (ψ ((0 : I) : ℝ)).symm (F 0 (e.symm y)) = y
      rw [hF0, e.apply_symm_apply, Set.Icc.coe_zero, hψ0]
      rfl)
    (fun y => by
      show (ψ ((1 : I) : ℝ)).symm (F 1 (e.symm y)) = _
      rw [hF1, Set.Icc.coe_one]
      rfl)
    (fun t y hy => (Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding (𝓡∂ 2) (𝓡∂ 2)
      (G t).isOpenEmbedding y).2 hy)
    (fun t y hy h => by
      obtain ⟨b, hb⟩ := h
      exact hy ⟨b, (G t).injective ((hGp t b).trans hb)⟩)
    (forall_mem_range.2 fun b => by
      obtain ⟨b, rfl⟩ := f.bulkEquiv.surjective b
      have hb0 : e (α b 0) = Y.bulkPt (f.bulkEquiv b) := by rw [hα0, he, f.map_bulkPt]
      have h1 : Tendsto (fun s => e (α b s)) (𝓝 0) (𝓝 (Y.bulkPt (f.bulkEquiv b))) :=
        (e.continuous.comp (hα b)).tendsto' _ _ hb0
      have h2 : Tendsto (fun s => e (α b s)) (𝓝[≠] 0) (𝓝[≠] (Y.bulkPt (f.bulkEquiv b))) :=
        tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds,
          (hinj b).mono fun s hs h => hs (e.injective (h.trans hb0.symm))⟩
      have h3 : (range Y.bulkPt \ {Y.bulkPt (f.bulkEquiv b)})ᶜ ∈ 𝓝 (Y.bulkPt (f.bulkEquiv b)) :=
        ((finite_range Y.bulkPt).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 rfl
      refine h2.frequently (Eventually.frequently ?_)
      filter_upwards [h2.eventually eventually_mem_nhdsWithin,
        (h1.mono_left nhdsWithin_le_nhds).eventually_mem h3,
        (harc b).filter_mono nhdsWithin_le_nhds,
        (h1.eventually (hψf (f.bulkEquiv b))).filter_mono nhdsWithin_le_nhds] with s hs hsP hF hψs
      have hfix : ∀ t, ψ t (e (α b s)) = e (α b s) := hψs (by
        show g.toDiffeomorph (e.symm (e (α b s))) = _
        rw [e.symm_apply_apply, ← hF1, hF])
      refine ⟨ContinuousMap.const _ (e (α b s)), fun t => ?_, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
        fun _ h => hsP ⟨h, hs⟩⟩
      show e (α b s) = (ψ t).symm (F t (e.symm (e (α b s))))
      rw [e.symm_apply_apply, hF]
      exact (ψ t).injective ((hfix t).trans ((ψ t).apply_symm_apply _).symm))
  obtain ⟨F', hF'0, hF', -, -⟩ := exists_follow f hΨ hΨ0
    (fun t b => ((hΨp _ (mem_range_self b)).self_of_nhds t).trans (hψp t b))
    (fun t b => by
      have h : (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Ψ t) (Y.bulkPt b) : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ t) (Y.bulkPt b) :=
        Filter.EventuallyEq.mfderiv_eq ((hΨp _ (mem_range_self b)).mono fun y hy => hy t)
      obtain ⟨c, hc, h'⟩ := hψv t b
      exact ⟨c, hc, (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        L (Y.bulkVec b)) h).trans h'⟩)
    (fun t b => by
      have hfix := (hψb _ (Y.bdryPt_boundary b)).self_of_nhds
      refine (hΨb _ (Y.bdryPt_boundary b) (fun t => ?_) t).trans (hfix t)
      obtain ⟨b, rfl⟩ := f.bdryEquiv.surjective b
      show (ψ t).symm (F t (e.symm (Y.bdryPt (f.bdryEquiv b)))) = _
      rw [← f.map_bdryPt b, ← he, e.symm_apply_apply, hbd, he, f.map_bdryPt b]
      exact (ψ t).injective (((ψ t).apply_symm_apply _).trans (hfix t).symm))
  refine ⟨F', hF'0, eq_of_toDiffeomorph_eq ?_, ?_⟩
  · rw [hF', hΨ1]
    exact Diffeomorph.ext fun x => congrArg g.toDiffeomorph (e.symm_apply_apply x)
  · refine (hΨ.comp (contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd))).congr fun p => ?_
    rw [hF']
    rfl

/-- **An isotopy may be changed so as to fix near the insertions what its end fixes.** -/
theorem exists_isotopy_fixing_near {K : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun z : ℝ × Y.carrier => K z.1 z.2)
    (hK0 : K 0 = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞)
    (hp : ∀ t b, K t (Y.bulkPt b) = Y.bulkPt b)
    (hv : ∀ t b, ∃ c > (0 : ℝ), tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (K t) (Y.bulkPt b)
      (Y.bulkVec b)) = c • tangentCoord (Y.bulkVec b))
    (hq : ∀ b t, K t (Y.bdryPt b) = Y.bdryPt b)
    (hfix : ∀ b, ∀ᶠ y in 𝓝 (Y.bdryPt b), y ∈ (𝓡∂ 2).boundary Y.carrier → K 1 y = y) :
    ∃ Ψ : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun z : ℝ × Y.carrier => Ψ z.1 z.2) ∧
      Ψ 0 = Diffeomorph.refl (𝓡∂ 2) Y.carrier ∞ ∧ Ψ 1 = K 1 ∧
      (∀ b, ∀ᶠ y in 𝓝 (Y.bulkPt b), K 1 y = y → ∀ t, Ψ t y = y) ∧
      ∀ b, ∀ᶠ y in 𝓝 (Y.bdryPt b), y ∈ (𝓡∂ 2).boundary Y.carrier → ∀ t, Ψ t y = y := by
  obtain ⟨ψ, hψ, hψ0, hψp, hψv, hψb, hψ1, hψf⟩ := exists_isotopy_eq_near_bulk
    (Y.orientation.preserves_of_diffeomorph_family K hK hK0 1) (hp 1) (hv 1)
  -- the isotopy with the germs at the bulk insertions taken off
  let G : ℝ → Y.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y.carrier := fun t => (K t).trans (ψ t).symm
  have hG : ∀ t y, G t y = (ψ t).symm (K t y) := fun _ _ => rfl
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun z : ℝ × Y.carrier => G z.1 z.2 :=
    (Manifold.contMDiff_symm_family hψ hψb).comp (contMDiff_fst.prodMk hK)
  have hsymm : ∀ t {y}, ψ t y = y → (ψ t).symm y = y := fun t y h =>
    (ψ t).injective (((ψ t).apply_symm_apply y).trans h.symm)
  have hG0 : ∀ y, G 0 y = y := fun y => by
    rw [hG, hψ0, hK0]
    rfl
  have hGp : ∀ t b, G t (Y.bulkPt b) = Y.bulkPt b := fun t b =>
    (congrArg (ψ t).symm (hp t b)).trans (hsymm t (hψp t b))
  have hGv : ∀ t b, ∃ c > (0 : ℝ), tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G t) (Y.bulkPt b)
      (Y.bulkVec b)) = c • tangentCoord (Y.bulkVec b) := fun t b =>
    Manifold.exists_mfderiv_trans_eq_smul _ _ (hp t b) (hv t b)
      (Manifold.exists_mfderiv_symm_eq_smul _ (hψp t b) (hψv t b))
  have hGq : ∀ b (t : I), G t (Y.bdryPt b) = Y.bdryPt b := fun b t =>
    (congrArg (ψ t).symm (hq b t)).trans
      (hsymm t ((hψb _ (Y.bdryPt_boundary b)).self_of_nhds t))
  -- it is changed so as to fix the boundary near the boundary insertions
  obtain ⟨U, hU, hUd⟩ := ((finite_range Y.bulkPt).union (finite_range Y.bdryPt)).t2_separation
  have hUab : ∀ a b, Disjoint (U (Y.bulkPt a)) (U (Y.bdryPt b)) := fun a b =>
    hUd (Or.inl (mem_range_self a)) (Or.inr (mem_range_self b))
      (Y.injective_pt.ne (Sum.inl_ne_inr : Sum.inl a ≠ Sum.inr b))
  have hG1 : ∀ b, ∀ᶠ y in 𝓝 (Y.bdryPt b), y ∈ (𝓡∂ 2).boundary Y.carrier → G 1 y = y := fun b => by
    filter_upwards [hfix b, hψb _ (Y.bdryPt_boundary b)] with y h1 h2 hy
    exact (congrArg (ψ 1).symm (h1 hy)).trans (hsymm 1 (h2 1))
  have hGb : ∀ t, ∀ y ∈ (𝓡∂ 2).boundary Y.carrier, G t y ∈ (𝓡∂ 2).boundary Y.carrier :=
    fun t y hy => (IsLocalDiffeomorph.preimage_boundary (by simp) (G t).isLocalDiffeomorph).ge hy
  obtain ⟨G', hG'c, hG'0, hG'1, hG'b, hG'q, hG'or⟩ := Manifold.exists_homotopy_eq_self_near_boundary
    (F := fun z : I × Y.carrier => G z.1 z.2) (p := Y.bdryPt) (U := fun b => U (Y.bdryPt b))
    (hGs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    hG0 (fun t => hGb t) hGq hG1 (fun b => (hU _).2) (fun b => (hU _).1)
    fun b b' hb => hUd (Or.inr (mem_range_self b)) (Or.inr (mem_range_self b'))
      (Y.bdryPt_injective.ne hb)
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨp, hΨb⟩ := Surface.exists_isotopy_eq_near_marked Y.orientation
    (finite_range Y.bulkPt) (range_subset_iff.2 Y.bulkPt_interior)
    (φ := K 1) hψ hψ0 (forall_mem_range.2 hψ1) hG'c hG'0 hG'1 hG'b
    (fun t y hy h => by
      rcases hG'or t y with h' | ⟨b, -, h'⟩
      · rw [h'] at h
        obtain ⟨a, ha⟩ := h
        exact hy ⟨a, (G t).injective ((hGp t a).trans ha)⟩
      · obtain ⟨a, ha⟩ := h
        exact disjoint_left.1 (hUab a b) (ha ▸ (hU _).1) h')
    (forall_mem_range.2 fun b => by
      have hUb : U (Y.bulkPt b) ∈ 𝓝 (Y.bulkPt b) := (hU _).2.mem_nhds (hU _).1
      refine ((Manifold.frequently_contractible_track hGs (Y.bulkPt_interior b) (fun t => hGp t b)
        hG0 ((hψ1 b).mono fun y hy => (congrArg (ψ 1).symm hy.symm).trans
          ((ψ 1).symm_apply_apply y)) (Y.bulkVec_ne_zero b) (fun t _ => hGv t b)
        hUb).and_eventually (eventually_nhdsWithin_of_eventually_nhds hUb)).mono ?_
      rintro x ⟨⟨Γ, hΓ0, hΓ1, hΓe, hΓ⟩, hx⟩
      refine ⟨Γ, fun t => (hΓ0 t).trans ((hG'or t x).resolve_right fun ⟨b', hb', _⟩ =>
        disjoint_left.1 (hUab b b') hx hb').symm, hΓ1, hΓe, fun w hw => ?_⟩
      obtain ⟨a, ha⟩ := hw
      have hab : Y.bulkPt b ≠ Y.bulkPt a := fun h => (hΓ w).2 (ha.symm.trans h.symm)
      exact disjoint_left.1 (hUd (Or.inl (mem_range_self b)) (Or.inl (mem_range_self a)) hab)
        (hΓ w).1 (ha ▸ (hU _).1))
  refine ⟨Ψ, hΨ, hΨ0, hΨ1, fun b => ?_, fun b => ?_⟩
  · filter_upwards [hΨp _ (mem_range_self b), hψf b] with y h1 h2 h3 t
    exact (h1 t).trans (h2 h3 t)
  · filter_upwards [hG'q b, hψb _ (Y.bdryPt_boundary b)] with y h1 h2 hy t
    exact (hΨb y hy (h1 hy) t).trans (h2 t)

/-- **Isotopic isomorphisms represent the same class of `Map(X, Y)`.**  Let `α` and `β` be any arcs
through the insertions of `X` and `Y`, those of boundary insertions inside the boundary, and let
the isomorphisms `f` and `g` map each arc of `X`, near the insertion, to an arc of `Y`.  Then `f`
and `g` are isotopic exactly when they are homotopic through homeomorphisms that map each arc of `X`
to an arc of `Y` and each boundary segment of `X` to one of `Y` with the same module.  A piece of
each arc is kept at all times at once: otherwise a full turn about an insertion could be made in
smaller and smaller annuli, and would be homotopic to the identity. -/
theorem isIsotopic_iff_exists_homotopy_arcs (f g : Iso X Y)
    {α : X.Bulk ⊕ X.Bdry → ℝ → X.carrier} {β : Y.Bulk ⊕ Y.Bdry → ℝ → Y.carrier}
    (hα : ∀ b, Continuous (α b) ∧ (∃ δ > 0, InjOn (α b) (Icc (-δ) δ)) ∧
      α b 0 = Sum.elim X.bulkPt X.bdryPt b)
    (hαb : ∀ b s, α (.inr b) s ∈ (𝓡∂ 2).boundary X.carrier)
    (hβ : ∀ b, β b 0 = Sum.elim Y.bulkPt Y.bdryPt b)
    (hf : ∀ b, ∃ b', ∀ᶠ s in 𝓝 0, f.toDiffeomorph (α b s) = β b' s)
    (hg : ∀ b, ∃ b', ∀ᶠ s in 𝓝 0, g.toDiffeomorph (α b s) = β b' s) :
    f.IsIsotopic g ↔ ∃ F : I → X.carrier ≃ₜ Y.carrier,
      F 0 = f.toDiffeomorph.toHomeomorph ∧ F 1 = g.toDiffeomorph.toHomeomorph ∧
      Continuous (fun p : I × X.carrier => F p.1 p.2) ∧
      (∀ b, ∃ b', ∀ᶠ s in 𝓝 0, ∀ t, F t (α b s) = β b' s) ∧
      ∀ t x y, F t x.1 = y.1 → Y.segmentLabel y = X.segmentLabel x := by
  constructor
  · rintro ⟨K, rfl, rfl, hK⟩
    set e := (K 0).toDiffeomorph with he
    have hpt := apply_pt_eq_of_isotopy hK
    have hs : ∀ b, e.symm (Y.bdryPt ((K 0).bdryEquiv b)) = X.bdryPt b := fun b => by
      rw [← (K 0).map_bdryPt b, ← he, e.symm_apply_apply]
    -- both isomorphisms map an arc to the same arc
    have hfg : ∀ b, ∀ᶠ s in 𝓝 0, (K 1).toDiffeomorph (α b s) = e (α b s) := fun b => by
      obtain ⟨b₀, h0⟩ := hf b
      obtain ⟨b₁, h1⟩ := hg b
      obtain rfl : b₀ = b₁ := Y.injective_pt (by
        rw [← hβ, ← hβ, ← h0.self_of_nhds, ← h1.self_of_nhds, (hα b).2.2]
        exact (hpt 1 b).symm)
      filter_upwards [h0, h1] with s h0 h1
      exact h1.trans h0.symm
    have heb : ∀ x ∈ (𝓡∂ 2).boundary X.carrier, e x ∈ (𝓡∂ 2).boundary Y.carrier := fun x hx =>
      (IsLocalDiffeomorph.preimage_boundary (by simp) e.isLocalDiffeomorph).ge hx
    have hrat : ∀ x, (K 1).toDiffeomorph x = e x →
        (e.symm.trans (K 1).toDiffeomorph) (e x) = e x := fun x hx =>
      (congrArg (K 1).toDiffeomorph (e.symm_apply_apply x)).trans hx
    obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨp, hΨq⟩ := exists_isotopy_fixing_near
      (K := fun t => e.symm.trans (K t).toDiffeomorph)
      (hK.comp (contMDiff_fst.prodMk (e.symm.contMDiff.comp contMDiff_snd)))
      (Diffeomorph.ext fun y => e.apply_symm_apply y)
      (fun t b => (exists_mfderiv_ratio _ _ (fun b => hpt t (.inl b)) b).1)
      (fun t b => (exists_mfderiv_ratio _ _ (fun b => hpt t (.inl b)) b).2)
      (fun b t => by
        obtain ⟨b, rfl⟩ := (K 0).bdryEquiv.surjective b
        exact (congrArg (K t).toDiffeomorph (hs b)).trans
          ((hpt t (.inr b)).trans ((K 0).map_bdryPt b)))
      (fun b => by
        obtain ⟨b, rfl⟩ := (K 0).bdryEquiv.surjective b
        obtain ⟨hc, ⟨δ, hδ, hinj⟩, -⟩ := hα (.inr b)
        have h := eventually_eq_self_of_arc (φ := e.symm.trans (K 1).toDiffeomorph)
          (a := fun s => e (α (.inr b) s)) (e.continuous.comp hc) hδ
          (e.injective.comp_injOn hinj) (fun s => heb _ (hαb b s))
          ((hfg (.inr b)).mono fun s hs => hrat _ hs)
        rwa [(hα _).2.2, show e (Sum.elim X.bulkPt X.bdryPt (.inr b)) = _ from
          (K 0).map_bdryPt b] at h)
    have harc : ∀ b, ∀ᶠ s in 𝓝 0, ∀ t, Ψ t (e (α b s)) = e (α b s) := fun b => by
      have ht : Tendsto (fun s => e (α b s)) (𝓝 0) (𝓝 (e (Sum.elim X.bulkPt X.bdryPt b))) :=
        (e.continuous.comp (hα b).1).tendsto' _ _ (congrArg e (hα b).2.2)
      rcases b with b | b
      · rw [show e (Sum.elim X.bulkPt X.bdryPt (.inl b)) = _ from (K 0).map_bulkPt b] at ht
        filter_upwards [ht.eventually (hΨp _), hfg (.inl b)] with s hs hs' t
        exact hs (hrat _ hs') t
      · rw [show e (Sum.elim X.bulkPt X.bdryPt (.inr b)) = _ from (K 0).map_bdryPt b] at ht
        filter_upwards [ht.eventually (hΨq _)] with s hs t
        exact hs (heb _ (hαb b s)) t
    refine ⟨fun t => e.toHomeomorph.trans (Ψ t).toHomeomorph, Homeomorph.ext fun x => ?_,
      Homeomorph.ext fun x => ?_, hΨ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)),
      fun b => ?_, fun t x y hxy => ?_⟩
    · show Ψ ((0 : I) : ℝ) (e x) = e x
      rw [Set.Icc.coe_zero, hΨ0]
      rfl
    · show Ψ ((1 : I) : ℝ) (e x) = (K 1).toDiffeomorph x
      rw [Set.Icc.coe_one, hΨ1]
      exact congrArg (K 1).toDiffeomorph (e.symm_apply_apply x)
    · obtain ⟨b', hb'⟩ := hf b
      refine ⟨b', ?_⟩
      filter_upwards [harc b, hb'] with s h1 h2 t
      exact (h1 t).trans h2
    · have hz : e x.1 ∈ (𝓡∂ 2).boundary Y.carrier \ range Y.bdryPt := by
        refine ⟨heb _ x.2.1, ?_⟩
        rintro ⟨b, hb⟩
        refine x.2.2 ⟨(K 0).bdryEquiv.symm b, e.injective ?_⟩
        exact ((K 0).map_bdryPt _).trans
          ((congrArg Y.bdryPt (Equiv.apply_symm_apply _ b)).trans hb)
      exact (segmentLabel_eq_of_isotopy hΨ hΨ0 (fun t b => (hΨq b).self_of_nhds
        (Y.bdryPt_boundary b) t) t ⟨_, hz⟩ y hxy).trans ((K 0).segmentLabel_eq x ⟨_, hz⟩ rfl)
  · rintro ⟨F, hF0, hF1, hF, harc, -⟩
    have hF0' : ∀ x, F 0 x = f.toDiffeomorph x := fun x => by
      rw [hF0]
      rfl
    have harc' : ∀ b, ∀ᶠ s in 𝓝 0, ∀ t, F t (α b s) = f.toDiffeomorph (α b s) := fun b => by
      obtain ⟨b', hb'⟩ := harc b
      exact hb'.mono fun s hs t => (hs t).trans ((hs 0).symm.trans (hF0' _))
    refine isIsotopic_of_homotopy f g (fun b => (hα (.inl b)).1) (fun b => ?_)
      (fun b => (hα (.inl b)).2.2) hF0' (fun x => by rw [hF1]; rfl) hF (fun b => harc' (.inl b))
      fun b t => ?_
    · obtain ⟨-, ⟨δ, hδ, hinj⟩, -⟩ := hα (.inl b)
      filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds
        (Icc_mem_nhds (neg_lt_zero.2 hδ) hδ)] with s hs hs' h
      exact hs (hinj hs' ⟨(neg_lt_zero.2 hδ).le, hδ.le⟩ h)
    have h := (harc' (.inr b)).self_of_nhds t
    rwa [(hα _).2.2] at h

end Iso

end DefectTQFT.FRS.WorldSheet

end
