/-
The orbit space of a hyperelliptic involution is the marked sphere.
-/
import Canon.Bridge.Proofs.Surface.BirmanHilden.OrbitSurface
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.ConfigurationSpace.Asphericity
import Canon.Lemmas.Surface.BirmanHilden.Cover
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.FinitePuncturesGroup
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Topology.CoveringMap
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.DoubleCover
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.HurewiczReduced
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.OpenManifoldModTop
import Canon.Surface.HyperellipticHomeomorph

/-!
# The orbit space of a hyperelliptic involution

Let an involution of the closed surface of genus `g` fix `2 g + 2` points.  Off their images the
orbit map is a double covering, so twice the rank of the first homology of the orbit surface
without them is at most one more than that of the surface without the points, which is `4 g + 1`.
An orientable surface of genus `h` without `2 g + 2` points has rank `2 h + 2 g + 1`, so the orbit
surface is a sphere.  A homeomorphism of the sphere carries the images of the fixed points to the
standard marked points, and then the orbit map is a covering branched at them.

Route: the genus of the orbit surface is bounded by homology modulo two in the double covering,
not computed by the Riemann–Hurwitz formula; no smooth structure adapted to the involution is
used.

## Main results

* `Canon.PlaneInvolution.nonempty_homeomorph_sphere`: the orbit surface is a sphere.
* `Surface.BirmanHilden.exists_isBranchedOver`: the orbit map as a branched covering of the
  marked sphere.
-/

noncomputable section

open Set Function Topology Metric Module TopologicalSpace
open scoped Manifold

namespace Canon.PlaneInvolution

/-- The orbit surface of an involution of the closed surface of genus `g` with `2 g + 2` fixed
points is a sphere. -/
theorem nonempty_homeomorph_sphere {S Q : Type} [TopologicalSpace S] [TopologicalSpace Q] {g : ℕ}
    (hS : IsSurfaceOfType g 0 S) (hQ : IsOrientableManifold 2 Q)
    (hint : manifoldInterior 2 Q = univ) {σ : S ≃ₜ S} (hinv : Involutive σ)
    (hcard : (fixedPoints σ).ncard = 2 * g + 2) {π : S → Q} (hπ : IsOpenQuotientMap π)
    (hfib : ∀ a b, π a = π b ↔ b = a ∨ b = σ a)
    (hcov : IsCoveringMapOn π (π '' fixedPoints σ)ᶜ) :
    Nonempty (Q ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  classical
  have := hS.compactSpace
  have := hS.connectedSpace
  have := hS.orientable.1.t2Space
  have := hQ.1.t2Space
  have hfin : (fixedPoints σ).Finite := Set.finite_of_ncard_ne_zero (by omega)
  set V : Finset S := hfin.toFinset with hVdef
  set B : Finset Q := V.image π with hBdef
  have hV : (V : Set S) = fixedPoints σ := hfin.coe_toFinset
  have hB : (B : Set Q) = π '' fixedPoints σ := by rw [hBdef, Finset.coe_image, hV]
  have hVcard : V.card = 2 * g + 2 := by rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]
  have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
  have hBcard : B.card = 2 * g + 2 := by
    rw [hBdef, Finset.card_image_of_injOn, hVcard]
    intro a ha b _ h
    rw [hV] at ha
    rcases (hfib a b).1 h with h1 | h1
    · exact h1.symm
    · rw [h1]; exact ha.symm
  have hBne : B.Nonempty := hVne.image π
  -- the orbit surface is of some genus
  have : CompactSpace Q := hπ.surjective.compactSpace hπ.continuous
  have : ConnectedSpace Q := hπ.surjective.connectedSpace hπ.continuous
  obtain ⟨q₀⟩ := (inferInstance : Nonempty Q)
  obtain ⟨h, b, hQt, -, -⟩ := hQ.exists_isSurfaceOfType q₀
  obtain rfl : b = 0 := by
    by_contra hb
    obtain ⟨e⟩ := hQt.boundaryComponents
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe (e.symm ⟨0, Nat.pos_of_ne_zero hb⟩)
    exact y.2 (hint ▸ mem_univ _)
  -- the two punctured surfaces
  choose cS hcS using hS.mem_manifoldInterior
  choose cQ hcQ using hQt.mem_manifoldInterior
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range cS
      chartAt := cS
      mem_chart_source := hcS
      chart_mem_atlas := mem_range_self }
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Q :=
    { atlas := range cQ
      chartAt := cQ
      mem_chart_source := hcQ
      chart_mem_atlas := mem_range_self }
  let U : Opens S := ⟨(V : Set S)ᶜ, V.finite_toSet.isClosed.isOpen_compl⟩
  let W : Opens Q := ⟨(B : Set Q)ᶜ, B.finite_toSet.isClosed.isOpen_compl⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1 + 1))) ↥((V : Set S)ᶜ) :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1 + 1))) ↥((B : Set Q)ᶜ) :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) W)
  have hpre : ((V : Set S))ᶜ = π ⁻¹' ((B : Set Q))ᶜ := by
    rw [hB, hV, preimage_compl, compl_inj_iff]
    refine Subset.antisymm (subset_preimage_image π _) fun y ⟨a, ha, hay⟩ => ?_
    rcases (hfib a y).1 hay with rfl | rfl
    · exact ha
    · rwa [show σ a = a from ha]
  have hmem : ∀ {y : S}, π y ∉ (B : Set Q) → y ∉ (V : Set S) := fun {y} hy hyV =>
    hy (hB ▸ mem_image_of_mem π (hV ▸ hyV))
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hUne : (U : Set S).Nonempty := by
    by_contra hU
    rw [Set.not_nonempty_iff_eq_empty] at hU
    have : Finite S := Set.finite_univ_iff.1
      ((compl_empty_iff.1 hU : (V : Set S) = univ) ▸ V.finite_toSet)
    have : Subsingleton S := PreconnectedSpace.trivial_of_discrete
    have := Finset.card_le_one_of_subsingleton V
    omega
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace ↥((V : Set S)ᶜ) := by
    refine isPathConnected_iff_pathConnectedSpace.1
      (U.2.isConnected_iff_isPathConnected.1 ⟨hUne, ?_⟩)
    have h := isPreconnected_diff_finite (M := S) hrank isOpen_univ isPreconnected_univ
      V.finite_toSet
    rwa [← compl_eq_univ_sdiff] at h
  obtain ⟨⟨x₀, hx₀⟩⟩ := (inferInstance : PathConnectedSpace ↥((V : Set S)ᶜ)).nonempty
  let π' : C(↥((V : Set S)ᶜ), ↥((B : Set Q)ᶜ)) :=
    ⟨fun y => ⟨π y, hpre.le y.2⟩, (hπ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hπ's : Surjective π' := fun y => by
    obtain ⟨a, ha⟩ := hπ.surjective y
    exact ⟨⟨a, hpre.ge (show π a ∈ ((B : Set Q))ᶜ by rw [ha]; exact y.2)⟩, Subtype.ext ha⟩
  let τ : C(↥((V : Set S)ᶜ), ↥((V : Set S)ᶜ)) :=
    ⟨fun y => ⟨σ y, fun h => y.2 ((Set.ext_iff.1 hV _).2
      (hinv.injective ((Set.ext_iff.1 hV _).1 h)))⟩,
      (σ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hdeck : IsDeckInvolution π' τ :=
    { isCoveringMap := by
        have hcov' : IsCoveringMapOn π ((B : Set Q))ᶜ := by rwa [hB]
        exact hcov'.isCoveringMap_restrictPreimage.comp_homeomorph (Homeomorph.setCongr hpre)
      surjective := hπ's
      apply_eq_iff := fun a b => by simp [π', τ, Subtype.ext_iff, hfib]
      apply_ne := fun a ha => a.2 ((Set.ext_iff.1 hV _).2 (congrArg Subtype.val ha)) }
  have : PathConnectedSpace ↥((B : Set Q)ᶜ) := hπ's.pathConnectedSpace π'.continuous
  have := hS.noncompactSpace_compl hVne ⟨x₀, hx₀⟩
  have := hQt.noncompactSpace_compl hBne (π' ⟨x₀, hx₀⟩)
  have htf : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (0 + 1 + 1))) M] [PreconnectedSpace M]
      [NoncompactSpace M], Module.IsTorsionFree ℤ (ReducedHomology M 1) := fun M _ _ _ _ _ =>
    Module.IsTorsionFree.of_smul_eq_zero fun n a h => or_iff_not_imp_left.2 fun hn =>
      (reducedHomologyEquiv M 0).injective (by
        rw [map_zero]
        exact eq_zero_of_zsmul_eq_zero_of_noncompact (m := 0) le_rfl hn
          (by rw [← map_zsmul, h, map_zero]))
  have := htf ↥((V : Set S)ᶜ)
  have := htf ↥((B : Set Q)ᶜ)
  have : Module.Finite ℤ (ReducedHomology ↥((V : Set S)ᶜ) 1) := by
    have hG := fundamentalGroup_fg_of_compl_finite (J := 𝓡 2) (S := S)
      (eq_univ_of_forall fun _ => BoundarylessManifold.isInteriorPoint) (U := U)
      (show ((V : Set S)ᶜ)ᶜ.Finite by rw [compl_compl]; exact V.finite_toSet) ⟨x₀, hx₀⟩
    have : Group.FG (Abelianization (FundamentalGroup ↥((V : Set S)ᶜ) ⟨x₀, hx₀⟩)) :=
      Group.fg_of_surjective (f := Abelianization.of) QuotientGroup.mk_surjective
    have : AddGroup.FG (AbelianizedFundamentalGroup ↥((V : Set S)ᶜ) ⟨x₀, hx₀⟩) :=
      GroupFG.iff_add_fg.1 this
    have := Module.Finite.iff_addGroup_fg.2 this
    exact Module.Finite.of_surjective (toReducedHomology _).toIntLinearMap
      (bijective_toReducedHomology (⟨x₀, hx₀⟩ : ↥((V : Set S)ᶜ))).2
  have hle := hdeck.two_mul_finrank_le fun w u hwu => by
    obtain ⟨a, b, hab⟩ := exists_eq_boundary_add_zsmul_of_noncompact (m := 0) (p := 2) two_ne_zero
      (i := 1) le_rfl (z := w) (w := u) (by rw [hwu, ← natCast_zsmul]; rfl)
    exact ⟨a, b, by rw [hab, ← natCast_zsmul b 2]; rfl⟩
  -- the two ranks
  have hrk : ∀ {M : Type} [TopologicalSpace M] [PathConnectedSpace M] (x : M) {n : ℕ},
      Module.rank ℤ (AbelianizedFundamentalGroup M x) = n →
        finrank ℤ (ReducedHomology M 1) = n := fun x n hx =>
    Module.finrank_eq_of_rank_eq
      ((AddEquiv.ofBijective _ (bijective_toReducedHomology x)).toIntLinearEquiv.rank_eq ▸ hx)
  rw [hrk _ (hS.rank_abelianizedFundamentalGroup_compl hVne ⟨x₀, hx₀⟩),
    hrk _ (hQt.rank_abelianizedFundamentalGroup_compl hBne (π' ⟨x₀, hx₀⟩)), hVcard, hBcard] at hle
  obtain rfl : h = 0 := by omega
  -- so no homomorphism of its group to a group of order two is non-trivial
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) Q
  have : PathConnectedSpace Q := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine nonempty_homeomorph_sphere_of_homTwoCard_eq_one hQ.1
    (manifoldBoundary_eq_empty_iff.2 hint) ?_
  obtain ⟨a⟩ := hQt.firstHomology q₀
  have hab : ∀ p : Abelianization (FundamentalGroup Q q₀), p = 1 := fun p =>
    Additive.ofMul.injective (a.injective (funext fun i => i.elim0))
  rw [homTwoCard_eq q₀]
  exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => MonoidHom.ext fun p => by
    rw [← Abelianization.lift_apply_of u p, ← Abelianization.lift_apply_of v p,
      hab (Abelianization.of p), map_one, map_one]⟩, ⟨1⟩⟩

end Canon.PlaneInvolution

namespace Surface.BirmanHilden

open OnePoint

/-- A homeomorphism of the sphere carries any `n + 1` points to the standard marked points. -/
theorem exists_homeomorph_image_branchSet {n : ℕ} {B : Set (OnePoint ℂ)} (hB : B.ncard = n + 1) :
    ∃ M : OnePoint ℂ ≃ₜ OnePoint ℂ, M '' B = branchSet n := by
  classical
  have hBf : B.Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (s := B) (by omega)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : OnePoint ℂ ≃ₜ OnePoint ℂ, M₁ b = ∞ := by
    cases b with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe a =>
      refine ⟨(Homeomorph.addRight (-a)).onePointCongr.trans MarkedSurface.sphereInv, ?_⟩
      show MarkedSurface.sphereInv (((a + -a : ℂ)) : OnePoint ℂ) = ∞
      rw [add_neg_cancel, MarkedSurface.sphereInv_zero]
  set A : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' (M₁ '' B) with hA
  have himg : M₁ '' B = insert ∞ ((↑) '' A) := by
    ext z
    cases z with
    | infty => simpa using ⟨b, hb, hM₁⟩
    | coe z => simp [hA]
  have hAf : A.Finite := (hBf.image M₁).preimage OnePoint.coe_injective.injOn
  have hAcard : A.ncard = n := by
    have h1 := Set.ncard_image_of_injective B M₁.injective
    rw [himg, Set.ncard_insert_of_notMem (by simp) (hAf.image _),
      Set.ncard_image_of_injective A OnePoint.coe_injective, hB] at h1
    omega
  let e : A ≃ Fin n := (Equiv.setCongr hAf.coe_toFinset.symm).trans
    (hAf.toFinset.equivFinOfCardEq (by rw [← hAcard, Set.ncard_eq_toFinset_card _ hAf]))
  let a : ConfigurationSpace.Tuples n :=
    ⟨fun k => e.symm k, Subtype.val_injective.comp e.symm.injective⟩
  have ha : range a.1 = A := by
    rw [show a.1 = Subtype.val ∘ e.symm from rfl, e.symm.surjective.range_comp, Subtype.range_coe]
  have := ConfigurationSpace.pathConnectedSpace n
  obtain ⟨F, hF⟩ := Braid.SphereMotion.exists_follows
    (PathConnectedSpace.somePath a (ConfigurationSpace.standard n))
  refine ⟨M₁.trans (F 1), ?_⟩
  rw [show ((M₁.trans (F 1) : OnePoint ℂ ≃ₜ OnePoint ℂ) : OnePoint ℂ → OnePoint ℂ) = F 1 ∘ M₁
    from rfl, image_comp, himg, image_insert_eq, hF.infty, ← ha, hF.image_range, Path.target]
  rfl

/-- The product with the line of an orbit map with half-turn charts at the fixed points is a
branched double covering. -/
theorem isDoubleBranchedCover_prodMap {S Q : Type*} [TopologicalSpace S] [TopologicalSpace Q]
    {π : S → Q} (hπ : IsOpenQuotientMap π) {σ : S → S}
    (hfib : ∀ a b, π a = π b ↔ b = a ∨ b = σ a)
    (hcov : IsCoveringMapOn π (π '' fixedPoints σ)ᶜ)
    (hfix : ∀ x ∈ fixedPoints σ, ∃ (c : OpenPartialHomeomorph S ℂ)
      (e : OpenPartialHomeomorph Q ℂ), π x ∈ e.source ∧ c.source = π ⁻¹' e.source ∧
        c.target = ball 0 1 ∧ e.target = ball 0 1 ∧ (∀ y ∈ c.source, e (π y) = c y ^ 2) ∧
        ∀ y ∈ c.source, σ y = y ↔ c y = 0) :
    Manifold3.IsDoubleBranchedCover (Prod.map π (id : ℝ → ℝ))
      ((π '' fixedPoints σ) ×ˢ (univ : Set ℝ)) := by
  refine ⟨fun ⟨y, t⟩ hy => ?_, ?_⟩
  · have hy' : y ∈ (π '' fixedPoints σ)ᶜ := fun h => hy ⟨h, mem_univ _⟩
    obtain ⟨a, rfl⟩ := hπ.surjective y
    have hne : a ≠ σ a := fun h => hy' ⟨a, h.symm, rfl⟩
    have hfibre : π ⁻¹' {π a} = {a, σ a} := by
      ext b
      rw [mem_preimage, mem_singleton_iff, eq_comm, hfib, mem_insert_iff, mem_singleton_iff]
    have h1 := hcov _ hy'
    have : DiscreteTopology (π ⁻¹' {π a}) := h1.1
    have : Finite (π ⁻¹' {π a}) := by rw [hfibre]; exact Set.toFinite _
    have hcard : Nat.card (π ⁻¹' {π a}) = 2 := by
      rw [Nat.card_coe_set_eq, hfibre, Set.ncard_pair hne]
    exact (h1.of_fiber_homeomorph
      (Homeomorph.mk (Finite.equivFinOfCardEq hcard) continuous_of_discreteTopology
        continuous_of_discreteTopology)).prodMap_id t
  rintro ⟨_, t⟩ ⟨⟨x, hx, rfl⟩, -⟩
  obtain ⟨c, e, hxe, hce, hct, het, hsq, hzero⟩ := hfix x hx
  refine ⟨c.prod (OpenPartialHomeomorph.refl ℝ),
    (e.trans BranchedCover.sqrtScale.toOpenPartialHomeomorph).prod (OpenPartialHomeomorph.refl ℝ),
    ⟨⟨hxe, mem_univ _⟩, mem_univ _⟩, ?_, ?_, ?_, ?_⟩
  · ext ⟨y, s⟩
    simp [hce]
  · ext ⟨z, s⟩
    have hnorm : ‖(Manifold3.angleDoubling (z, s)).1‖ = ‖z‖ := BranchedCover.norm_polarDouble z
    have hsymm : ∀ u : ℂ, ‖BranchedCover.sqrtScale.symm u‖ = ‖u‖ * ‖u‖ := fun u => by
      show ‖‖u‖ • u‖ = _
      rw [norm_smul, norm_norm]
    simp only [OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.refl_target, mem_prod,
      mem_univ, and_true, mem_preimage, OpenPartialHomeomorph.trans_target,
      Homeomorph.toOpenPartialHomeomorph_target, mem_inter_iff, true_and,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, hct, het, mem_ball_zero_iff, hsymm, hnorm]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  · rintro ⟨y, s⟩ ⟨hy, -⟩
    show (BranchedCover.sqrtScale (e (π y)), s) = Manifold3.angleDoubling (c y, s)
    rw [hsq y hy, show Manifold3.angleDoubling (c y, s) = (BranchedCover.polarDouble (c y), s)
      from rfl, BranchedCover.sqrtScale_apply, BranchedCover.polarDouble_eq_div, norm_pow,
      Real.sqrt_sq (norm_nonneg _), Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  · rintro ⟨z, s⟩ ⟨⟨hz, -⟩, -⟩
    obtain ⟨y, rfl⟩ := hπ.surjective z
    have hy : y ∈ c.source := hce ▸ hz
    simp only [mem_prod, mem_univ, and_true, OpenPartialHomeomorph.prod_apply]
    show π y ∈ π '' fixedPoints σ ↔ BranchedCover.sqrtScale (e (π y)) = 0
    have h0 : BranchedCover.sqrtScale 0 = 0 := by simp [BranchedCover.sqrtScale_apply]
    rw [← h0, BranchedCover.sqrtScale.injective.eq_iff, hsq y hy, pow_eq_zero_iff two_ne_zero,
      ← hzero y hy]
    refine ⟨fun ⟨a, ha, hay⟩ => ?_, fun h => ⟨y, h, rfl⟩⟩
    rcases (hfib a y).1 hay with rfl | rfl
    · exact ha
    · exact congrArg σ ha

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ((⊤ : ℕ∞) : WithTop ℕ∞) S]

/-- **The orbit space of a hyperelliptic involution** is the marked sphere: the orbits are the
fibres of a double covering branched at `2 g + 1` numbers and `∞`. -/
theorem exists_isBranchedOver {g : ℕ} (Sg : ClosedOriented S g)
    {ι : homeoGroup Sg.orientation (∅ : Set S)}
    (hι : IsHyperellipticHomeomorph Sg.orientation g ι) :
    ∃ q : S → OnePoint ℂ, IsBranchedOver (2 * g + 1) q ∧
      ∀ x y, q x = q y ↔ y = x ∨ y = (ι : S ≃ₜ S) x := by
  have := Sg.isOfType.t2Space
  obtain ⟨T, Φ, -, hT⟩ := Sg.exists_model_other
  set φ : S ≃ₜ T.carrier := Φ.toHomeomorph
  set σ : T.carrier ≃ₜ T.carrier := φ.symm.trans ((ι : S ≃ₜ S).trans φ)
  have hσ : ∀ z, σ z = φ ((ι : S ≃ₜ S) (φ.symm z)) := fun _ => rfl
  have hinv : Involutive σ := fun z => by
    rw [hσ, hσ, φ.symm_apply_apply, hι.1, φ.apply_symm_apply]
  have hfp : fixedPoints σ = φ '' fixedPoints (ι : S ≃ₜ S) := by
    ext z
    rw [φ.image_eq_preimage_symm]
    exact φ.eq_symm_apply.symm.trans eq_comm |>.trans eq_comm
  have hcard : (fixedPoints σ).ncard = 2 * g + 2 := by
    rw [hfp, Set.ncard_image_of_injective _ φ.injective, hι.2.1]
  have hne : (fixedPoints σ).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have := hT.compactSpace
  have := hT.connectedSpace
  obtain ⟨Q, _, π, hQ, hQint, hπ, hfib, hcov, hfix⟩ :=
    Canon.PlaneInvolution.exists_orbit_surface hT.orientable
      (eq_univ_of_forall hT.mem_manifoldInterior) σ hinv
      (Set.finite_of_ncard_ne_zero (by omega)) hne
  obtain ⟨e⟩ := Canon.PlaneInvolution.nonempty_homeomorph_sphere hT hQ hQint hinv hcard hπ hfib
    hcov
  let e' : Q ≃ₜ OnePoint ℂ :=
    e.trans (onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])).symm
  obtain ⟨M, hM⟩ := exists_homeomorph_image_branchSet
    (B := e' '' (π '' fixedPoints σ)) (n := 2 * g + 1) (by
      rw [Set.ncard_image_of_injective _ e'.injective, Set.InjOn.ncard_image, hcard]
      intro a ha b _ h
      rcases (hfib a b).1 h with h1 | h1
      · exact h1.symm
      · rw [h1]; exact ha.symm)
  refine ⟨M ∘ e' ∘ π ∘ φ, ?_, fun x y => ?_⟩
  · have h1 := BranchedCover.isDoubleBranchedCover_homeomorph_comp
      (BranchedCover.isDoubleBranchedCover_comp_homeomorph
        (isDoubleBranchedCover_prodMap hπ hfib hcov hfix) (φ.prodCongr (Homeomorph.refl ℝ)))
      ((e'.trans M).prodCongr (Homeomorph.refl ℝ))
    rw [Homeomorph.coe_prodCongr, Homeomorph.coe_prodCongr, prodMap_image_prod, image_univ,
      (Homeomorph.refl ℝ).surjective.range_eq,
      show ((e'.trans M : Q ≃ₜ OnePoint ℂ) : Q → OnePoint ℂ) = M ∘ e' from rfl, image_comp, hM]
      at h1
    exact h1
  · simp only [comp_apply, M.injective.eq_iff, e'.injective.eq_iff, hfib, hσ, φ.injective.eq_iff,
      φ.symm_apply_apply]

end Surface.BirmanHilden
