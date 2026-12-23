/-
Isotopies of labelled surfaces that are cut open.
-/
import Canon.Lemmas.DefectTQFT.Bord.ConeIsotopy
import Canon.Lemmas.DefectTQFT.Bord.Proofs.CutSurface
import Canon.Lemmas.PiecewiseLinear.Cells

/-!
# Homeomorphisms of surfaces that are piecewise linear on a subcomplex

A homeomorphism of labelled closed surfaces that is piecewise linear on a subcomplex becomes
piecewise linear by an isotopy that fixes the image of the subcomplex: it lifts to the surfaces cut
open along the subcomplexes, which are surfaces with boundary, and there such an isotopy is known.

## Main results

* `Topology.IsCutOpen.exists_isotopy`: an isotopy of the space cut open comes from one of the space.
* `PL.exists_collapse_inverse`: the complex cut open, simplex by simplex.
* `DefectTQFT.StratifiedComplex.exists_isotopy_isPLAt_of_isPLOn`: the isotopy.
-/

open Set Function Topology Geometry DecompositionSpace
open scoped unitInterval

noncomputable section

namespace Topology.IsCutOpen

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {R : Set X} {π : Y → X}

/-- An isotopy of a space cut open that fixes the cuts comes from an isotopy of the space. -/
theorem exists_isotopy [CompactSpace X] [T2Space X] [CompactSpace Y] (h : IsCutOpen R π)
    (hR : IsOpen R) (Φ : SupportedIsotopy Y (π ⁻¹' R)) :
    ∃ Ψ : SupportedIsotopy X R, ∀ t y, Ψ.slice t (π y) = π (Φ.slice t y) := by
  have hcont := h.isProperMap.continuous
  have : CompactSpace ↥Rᶜ := isCompact_iff_compactSpace.1 hR.isClosed_compl.isCompact
  have hfix (t : I) {y : Y} (hy : π (Φ.slice t y) ∉ R) : Φ.slice t y = y :=
    (Φ.slice t).injective (Φ.slice_of_notMem t hy)
  have hiff (t : I) (y : Y) : π (Φ.slice t y) ∈ R ↔ π y ∈ R := not_iff_not.1
    ⟨fun hy => hfix t hy ▸ hy, fun hy => (Φ.slice_of_notMem t hy).symm ▸ hy⟩
  have hinj (t : I) (y y' : Y) : π (Φ.slice t y) = π (Φ.slice t y') ↔ π y = π y' := by
    by_cases hy : π y ∈ R <;> by_cases hy' : π y' ∈ R
    · rw [h.bijOn.injOn.eq_iff hy hy', h.bijOn.injOn.eq_iff ((hiff t y).2 hy) ((hiff t y').2 hy'),
        (Φ.slice t).injective.eq_iff]
    · exact iff_of_false (fun e => hy' ((hiff t y').1 (e ▸ (hiff t y).2 hy))) fun e => hy' (e ▸ hy)
    · exact iff_of_false (fun e => hy ((hiff t y).1 (e ▸ (hiff t y').2 hy'))) fun e => hy (e ▸ hy')
    · rw [Φ.slice_of_notMem t hy, Φ.slice_of_notMem t hy']
  have hoff (t : I) (y : Y) {x : X} (hx : x ∉ R) : π (Φ.slice t y) = x ↔ π y = x := by
    by_cases hy : π y ∈ R
    · exact iff_of_false (fun e => hx (e ▸ (hiff t y).2 hy)) fun e => hx (e ▸ hy)
    · rw [Φ.slice_of_notMem t hy]
  have hcases (x : X) : x ∉ R ∨ ∃ y, π y = x := by
    by_cases hx : x ∈ R
    · obtain ⟨y, -, hy⟩ := h.bijOn.surjOn hx
      exact .inr ⟨y, hy⟩
    · exact .inl hx
  let p : I × Y ⊕ I × ↥Rᶜ → I × X := Sum.elim (Prod.map id π) (Prod.map id (↑))
  let q : I × Y ⊕ I × ↥Rᶜ → I × X :=
    Sum.elim (fun a => (a.1, π (Φ.slice a.1 a.2))) (Prod.map id (↑))
  obtain ⟨T, hT⟩ := exists_homeomorph_of_fibers (p := p) (q := q)
    (.sumElim (by fun_prop) (by fun_prop))
    (.sumElim (continuous_fst.prodMk (hcont.comp (Φ.track.continuous.snd))) (by fun_prop))
    (fun ⟨t, x⟩ => (hcases x).elim (fun hx => ⟨.inr (t, ⟨x, hx⟩), rfl⟩)
      fun ⟨y, hy⟩ => ⟨.inl (t, y), congrArg (t, ·) hy⟩)
    (fun ⟨t, x⟩ => (hcases x).elim (fun hx => ⟨.inr (t, ⟨x, hx⟩), rfl⟩)
      fun ⟨y, hy⟩ => ⟨.inl (t, (Φ.slice t).symm y), by simp [q, hy]⟩)
    (by
      rintro (⟨t, y⟩ | ⟨t, x⟩) (⟨t', y'⟩ | ⟨t', x'⟩) <;>
        simp only [p, q, Sum.elim_inl, Sum.elim_inr, Prod.map_apply, id, Prod.mk.injEq]
      · exact and_congr_right fun e => e ▸ (hinj t y y').symm
      · exact and_congr_right' (hoff t y x'.2).symm
      · exact and_congr_right' (eq_comm.trans ((hoff t' y' x.2).symm.trans eq_comm)))
  have hrest (t : I) {x : X} (hx : x ∉ R) : T (t, x) = (t, x) := hT (.inr (t, ⟨x, hx⟩))
  have hval (t : I) (y : Y) : T (t, π y) = (t, π (Φ.slice t y)) := hT (.inl (t, y))
  refine ⟨⟨T, fun ⟨t, x⟩ => ?_, fun x => ?_, fun t x hx => hrest t hx⟩, fun t y =>
    congrArg Prod.snd (hval t y)⟩
  · obtain hx | ⟨y, rfl⟩ := hcases x
    · rw [hrest t hx]
    · rw [hval]
  · obtain hx | ⟨y, rfl⟩ := hcases x
    · exact hrest 0 hx
    · rw [hval, Φ.slice_zero]

end Topology.IsCutOpen

namespace PL

variable {V : Type*} {R : Set (Finset V)} [Fintype (Side R)]

/-- Finitely many affine maps undo the collapse of the complex cut open. -/
theorem exists_collapse_inverse : ∃ B : Finset ((V → ℝ) →ᵃ[ℝ] Side R → ℝ), ∀ y ∈ cutSpace R,
    ∃ β ∈ B, β (collapse R y) = y := by
  classical
  let C := {s : Finset (Side R) // IsChain (· ≤ ·) (s : Set (Side R))}
  let F (s : C) : Set (Side R → ℝ) := {y | (∀ a, 0 ≤ y a) ∧ ∑ a, y a = 1 ∧ ∀ a ∉ s.1, y a = 0}
  have hF {s : C} {y : Side R → ℝ} (hy : y ∈ F s) : y ∈ cutSpace R := mem_cutSpace.2
    ⟨hy.1, hy.2.1, fun a b ha hb => s.2.total (not_not.1 fun h => ha (hy.2.2 a h))
      (not_not.1 fun h => hb (hy.2.2 b h))⟩
  have hconv (s : C) : Convex ℝ (F s) := fun y hy z hz a b ha hb hab =>
    ⟨fun i => add_nonneg (mul_nonneg ha (hy.1 i)) (mul_nonneg hb (hz.1 i)), by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hy.2.1, hz.2.1, hab],
      fun i hi => by simp [hy.2.2 i hi, hz.2.2 i hi]⟩
  have hinj (s : C) : InjOn (collapse R).toAffineMap (F s) := by
    intro y hy z hz h
    obtain ⟨a, ha⟩ := exists_isTop (hF hy)
    obtain ⟨b, hb⟩ := exists_isTop (hF hz)
    have hab : a.face = b.face := Finset.ext fun v => by
      rw [← collapse_ne_zero_iff (hF hy) ha, ← collapse_ne_zero_iff (hF hz) hb]
      exact iff_of_eq (congrArg (fun x : V → ℝ => x v ≠ 0) h)
    have : a = b := (s.2.total (not_not.1 fun h => ha.1 (hy.2.2 a h))
      (not_not.1 fun h => hb.1 (hz.2.2 b h))).elim (Side.eq_of_le · le_rfl hab)
      (Side.eq_of_le le_rfl · hab)
    exact eq_of_collapse_eq (hF hy) (hF hz) ha (this ▸ hb) h
  choose β hβ using fun s : C =>
    PiecewiseLinear.exists_affine_leftInverse (hconv s) (collapse R).toAffineMap (hinj s)
  refine ⟨Finset.univ.image β, fun y hy => ?_⟩
  obtain ⟨h0, h1, hc⟩ := mem_cutSpace.1 hy
  let s : C := ⟨Finset.univ.filter fun a => y a ≠ 0, fun a ha b hb _ =>
    hc a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2⟩
  exact ⟨β s, Finset.mem_image_of_mem _ (Finset.mem_univ s), hβ s y ⟨h0, h1, fun a ha =>
    by_contra fun h => ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)⟩⟩

end PL

namespace DefectTQFT.StratifiedComplex

universe u

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {R R' : Set (Finset ℕ)}

open Canon PL in
/-- **Surfaces cut open.**  Let a homeomorphism of closed surfaces take a subcomplex to a subcomplex
without isolated points, and be piecewise linear on it.  It becomes piecewise linear by an isotopy
that fixes the second subcomplex. -/
theorem exists_isotopy_isPLAt_of_isPLOn
    (hP : ∀ x : P.Space, ∃ e : OpenPartialHomeomorph P.Space (EuclideanSpace ℝ (Fin 2)),
      x ∈ e.source)
    (hR : R ⊆ P.faces) (hup : ∀ s ∈ R, ∀ t ∈ P.faces, s ⊆ t → t ∈ R)
    (hR' : R' ⊆ Q.faces) (hup' : ∀ s ∈ R', ∀ t ∈ Q.faces, s ⊆ t → t ∈ R')
    (hRe : ∀ s ∈ Q.faces, s ∉ R' → ∃ t ∈ Q.faces, t ∉ R' ∧ s ⊆ t ∧ 2 ≤ t.card)
    (g : P.Space ≃ₜ Q.Space) (hg : ∀ x, Q.support (g x).1 ∈ R' ↔ P.support x.1 ∈ R)
    (hPL : IsPLOn g {x | P.support x.1 ∉ R}) :
    ∃ H : SupportedIsotopy Q.Space {y | Q.support y.1 ∈ R'},
      ∀ x, IsPLAt (fun x => H.slice 1 (g x)) x := by
  classical
  have : Finite R := P.finite_faces.subset hR
  have : Finite R' := Q.finite_faces.subset hR'
  have := Fintype.ofFinite (Side R)
  have := Fintype.ofFinite (Side R')
  have hM := TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart hP
  have hN := hM.of_homeomorph g
  -- the lift to the surfaces cut open
  obtain ⟨f, hf, -⟩ := (isCutOpen_uncut hR).existsUnique_homeomorph (isCutOpen_uncut hR') g hg
  have hf (y : cutSpace R) : uncut hR' (f y) = g (uncut hR y) := congrFun hf y
  obtain ⟨B, hB⟩ := PL.exists_collapse_inverse (R := R)
  obtain ⟨B', hB'⟩ := PL.exists_collapse_inverse (R := R')
  let K := chainComplex (Side R)
  let K' := chainComplex (Side R')
  have hK : K.faces.Finite := finite_faces_chainComplex _
  have hK' : K'.faces.Finite := finite_faces_chainComplex _
  have hsp : K.space = cutSpace R := space_chainComplex_side
  have hsp' : K'.space = cutSpace R' := space_chainComplex_side
  have hKM : TopManifold.IsTopologicalManifold 2 K.space := by
    convert (isOpenPart_triangles hM hR hup).isTopologicalManifold (isSurface_triangles hM).1
  have hKM' : TopManifold.IsTopologicalManifold 2 K'.space := by
    convert (isOpenPart_triangles hN hR' hup').isTopologicalManifold (isSurface_triangles hN).1
  let ρ (y : Side R → ℝ) : Side R' → ℝ := if h : y ∈ cutSpace R then (f ⟨y, h⟩).1 else 0
  have hρ (y : cutSpace R) : ρ y = f y := dif_pos y.2
  have hb {y : Side R → ℝ} (hy : y ∈ (K.boundary 2).space) : ∃ h : y ∈ cutSpace R,
      P.support (uncut hR ⟨y, h⟩).1 ∉ R := by
    have h : y ∈ cutSpace R := hsp.subset (biUnion_subset_biUnion_left (fun _ hs => hs.1) hy)
    exact ⟨h, fun h' => notMem_boundary_chainComplex hM hR hup h' (hP _) hy⟩
  have hρb : IsPiecewiseAffineOn ρ (K.boundary 2).space := by
    refine ⟨ContinuousOn.mono (s := cutSpace R) (continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp f.continuous).congr fun y => (hρ y).symm))
      fun y hy => (hb hy).1, fun y hy => ?_⟩
    obtain ⟨hyR, hyP⟩ := hb hy
    obtain ⟨u, hu, A, hA⟩ := hPL ⟨_, hyP⟩
    obtain ⟨v, hv, hvu⟩ := mem_nhds_subtype _ _ _ |>.1 hu
    have hv' := mem_nhds_subtype_iff_nhdsWithin.1
      ((isCutOpen_uncut hR).isProperMap.continuous.continuousAt hv)
    refine ⟨_, Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_mono y (fun z hz => (hb hz).1) hv'),
      (fun p : ((ℕ → ℝ) →ᵃ[ℝ] ℕ → ℝ) × ((ℕ → ℝ) →ᵃ[ℝ] Side R' → ℝ) =>
        ⟨p.2.comp (p.1.comp (collapse R).toAffineMap),
          AffineMap.continuous_of_finiteDimensional _⟩) '' (A ×ˢ B' : Set _),
      (A.finite_toSet.prod B'.finite_toSet).image _, ?_⟩
    rintro _ ⟨hz, z, hzv, rfl⟩
    obtain ⟨hzR, hzP⟩ := hb hz
    obtain ⟨α, hα, e⟩ := hA ⟨_, hzP⟩ (hvu hzv)
    obtain ⟨β, hβ, e'⟩ := hB' _ (f z).2
    exact ⟨_, mem_image_of_mem _ (mk_mem_prod hα hβ),
      (hρ z).trans (e'.symm.trans (congrArg β ((congrArg Subtype.val (hf z)).trans e)))⟩
  have key {S : Set (Side R → ℝ)} {S' : Set (Side R' → ℝ)} (hS : K.space = S) (hS' : K'.space = S')
      (h : S ≃ₜ S') (hρh : ∀ x : S, ρ x = h x) :
      ∃ (Φ : SupportedIsotopy S' univ) (τ : (Side R → ℝ) → Side R' → ℝ),
        (∀ t (y : S'), (y : Side R' → ℝ) ∈ (K'.boundary 2).space → Φ.slice t y = y) ∧
        IsPiecewiseAffineOn τ S ∧ ∀ x : S, τ x = Φ.slice 1 (h x) := by
    subst hS hS'
    obtain ⟨Φ, τ, hΦ, hτ, hτΦ⟩ :=
      Surface.exists_isotopy_isPiecewiseAffineOn hK hK' hKM h hρb fun x _ => hρh x
    refine ⟨Φ, τ, fun t y hy => ?_, hτ, hτΦ⟩
    have := hΦ (h.symm y) t
    rw [h.apply_symm_apply] at this
    refine this ((Surface.apply_mem_boundary_iff hK hK' hKM hKM' h.isEmbedding
      (h.surjective.range_eq ▸ isClopen_univ)).1 ?_)
    rwa [h.apply_symm_apply]
  obtain ⟨Φ, τ, hΦ, hτ, hτΦ⟩ := key hsp hsp' f hρ
  have : CompactSpace K.space := Surface.compactSpace_space hK
  have : CompactSpace K'.space := Surface.compactSpace_space hK'
  have hopen : IsOpen {y : Q.Space | Q.support y.1 ∈ R'} := isOpen_iff_eventually.2 fun x hx =>
    (eventually_support_subset x).mono fun z hz => hup' _ hx _ z.2.2.2.1 hz
  have : CompactSpace (cutSpace R') := hsp' ▸ this
  obtain ⟨Ψ, hΨ⟩ := (isCutOpen_uncut hR').exists_isotopy hopen ⟨Φ.track, Φ.fst_track, Φ.track_zero,
    fun t y hy => (Φ.track_eq t y).trans
      (congrArg (t, ·) (hΦ t y (mem_boundary_chainComplex hN hR' hup' hRe hy)))⟩
  -- over `R` the new map is a selection of finitely many affine maps
  obtain ⟨A, hA, hAτ⟩ := hτ.exists_finite_selection (isCompact_iff_compactSpace.2 (hsp ▸ ‹_›))
  let C : Finset ((ℕ → ℝ) →ᵃ[ℝ] ℕ → ℝ) := (hA.toFinset ×ˢ B).image fun p =>
    (collapse R').toAffineMap.comp (p.1.toAffineMap.comp p.2)
  have hC (x : P.Space) (hx : P.support x.1 ∈ R) : ∃ γ ∈ C, (Ψ.slice 1 (g x)).1 = γ x.1 := by
    obtain ⟨y, -, rfl⟩ := (isCutOpen_uncut hR).bijOn.surjOn hx
    obtain ⟨a, ha, e⟩ := hAτ y y.2
    obtain ⟨β, hβ, e'⟩ := hB y y.2
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product (hA.mem_toFinset.2 ha) hβ), ?_⟩
    rw [← hf, hΨ]
    show collapse R' (Φ.slice 1 (f y)).1 = collapse R' (a (β (collapse R y.1)))
    rw [e', ← hτΦ, e]
  refine ⟨Ψ, fun x => ?_⟩
  by_cases hx : P.support x.1 ∈ R
  · exact ⟨{y | P.support y.1 ∈ R}, (eventually_support_subset x).mono fun z hz =>
      hup _ hx _ z.2.2.2.1 hz, C, hC⟩
  · obtain ⟨u, hu, D, hD⟩ := hPL ⟨x, hx⟩
    obtain ⟨v, hv, hvu⟩ := mem_nhds_subtype _ _ _ |>.1 hu
    refine ⟨v, hv, C ∪ D, fun y hy => ?_⟩
    by_cases hyR : P.support y.1 ∈ R
    · obtain ⟨γ, hγ, e⟩ := hC y hyR
      exact ⟨γ, Finset.mem_union_left D hγ, e⟩
    · obtain ⟨δ, hδ, e⟩ := hD ⟨y, hyR⟩ (hvu hy)
      refine ⟨δ, Finset.mem_union_right C hδ, ?_⟩
      rw [← e, Function.comp_apply, Ψ.slice_of_notMem 1 fun h => hyR ((hg y).1 h)]

end DefectTQFT.StratifiedComplex
