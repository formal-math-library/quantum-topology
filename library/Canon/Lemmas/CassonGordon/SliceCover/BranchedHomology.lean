/-
The homology of the completed double covering along a flat plane.
-/
import Canon.Lemmas.CassonGordon.SliceCover.BranchedPlane
import Canon.Lemmas.CassonGordon.SliceCover.CoverPieces
import Canon.Lemmas.CassonGordon.SliceCover.DoubleCoverExists
import Canon.Lemmas.CassonGordon.SliceCover.DoubleCoverHomology
import Canon.Lemmas.SingularHomology.MayerVietorisSymmetric

/-!
# Homology of the completed double covering

Let `U` be the completion of the connected double covering `p : E → X ∖ Z` along a flat plane `Z`
of a contractible four-manifold `X`, with involution `T`.  In positive degrees `H(E) → H(U)` is
onto, and every class of `U` is `T y - y`; so it is divisible by two.

## Main results

* `CassonGordon.exists_tube_surjective`: classes of `U` come from the covering.
* `CassonGordon.exists_involution_sub_eq`, `CassonGordon.exists_two_nsmul_eq_completion`.
-/

open Set Metric TopManifold Topology SingularHomology CategoryTheory AlgebraicTopology

noncomputable section

namespace CassonGordon

/-- Integral homology, with the coefficients lifted as in the chain complex of singular chains. -/
abbrev chainHomology (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [ContractibleSpace X] {f : ℝ × ℝ → X}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {p : E → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (hs : Function.Surjective p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] in
/-- A contractible space is acyclic. -/
theorem isAcyclic_univ_of_contractibleSpace :
    IsAcyclic (ModuleCat.of ℤ ℤ) (univ : Set X) :=
  have : ContractibleSpace ↥(univ : Set X) := (Homeomorph.Set.univ X).contractibleSpace
  isAcyclic_of_contractibleSpace _ _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] in
include hf hflat in
/-- The homology of the complement of the plane has no element of order two. -/
theorem eq_zero_of_add_self_eq_zero_compl (n : ℕ)
    (c : (chainHomology n).obj (TopCat.of ↥(range f)ᶜ)) (h : c + c = 0) : c = 0 := by
  have hX := isAcyclic_univ_of_contractibleSpace (X := X)
  match n with
  | 0 =>
    have : PathConnectedSpace ↥(range f)ᶜ :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_range_plane hf hflat hX)
    let e := (singularHomologyZeroLinearEquivOfPathConnected
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ↥(range f)ᶜ).trans ULift.moduleEquiv
    have h1 : e c + e c = 0 := by rw [← map_add, h, map_zero]
    exact e.map_eq_zero_iff.1 (by omega)
  | 1 =>
    obtain ⟨e₁⟩ := nonempty_homology_one_compl_range_plane_addEquiv hf hflat hX
    let e := (intCoeffEquiv 1 ↥(range f)ᶜ).toAddEquiv.trans e₁
    have h1 : e c + e c = 0 := by rw [← map_add, h, map_zero]
    exact e.map_eq_zero_iff.1 (by omega)
  | k + 2 =>
    have := subsingleton_homology_compl_range_plane hf hflat hX (k := k + 2) (by omega)
    exact (intCoeffEquiv (k + 2) ↥(range f)ᶜ).map_eq_zero_iff.1 (Subsingleton.elim _ _)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] in
include hf hflat in
/-- The homology of the complement of the plane vanishes above degree one. -/
theorem eq_zero_compl_of_two_le {k : ℕ} (hk : 2 ≤ k)
    (c : (chainHomology k).obj (TopCat.of ↥(range f)ᶜ)) : c = 0 := by
  have := subsingleton_homology_compl_range_plane hf hflat
    (isAcyclic_univ_of_contractibleSpace (X := X)) hk
  exact (intCoeffEquiv k ↥(range f)ᶜ).map_eq_zero_iff.1 (Subsingleton.elim _ _)

include hf hflat hp hs h2 in
/-- **A tube upstairs.**  Every class of positive degree of the completion comes from the
covering, and there is a path-connected space mapping onto the first homology of the complement
whose preimage has no first homology in the completion. -/
theorem exists_tube_surjective :
    (∀ k, Function.Surjective ((chainHomology (k + 1)).map (TopCat.ofHom
      ⟨Completion.ofCover (p := p),
        (Completion.isOpenEmbedding_ofCover hp.continuous).continuous⟩)).hom) ∧
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : PathConnectedSpace W)
      (g : C(W, ↥(range f)ᶜ)),
      Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)).hom ∧
      ∀ c : (chainHomology 1).obj (TopCat.of ↥(p ⁻¹' range g)),
        ((chainHomology 1).map (TopCat.ofHom ((⟨Completion.ofCover (p := p),
          (Completion.isOpenEmbedding_ofCover hp.continuous).continuous⟩ :
            C(E, Completion p)).comp ⟨Subtype.val, continuous_subtype_val⟩))).hom c = 0 := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) X
  have hX := isAcyclic_univ_of_contractibleSpace (X := X)
  have : PathConnectedSpace ↥(range f)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_range_plane hf hflat hX)
  obtain ⟨e, r, g, hr, hsub, he, hg, hproj, hrange⟩ :=
    exists_branchChart hf hflat hX hp h2 (0 : ℝ × ℝ)
  obtain ⟨φ, -⟩ := exists_homeomorph_squareModel hf hflat hX hp h2 he hr hsub
  have : ContractibleSpace ↥(ball (0 : ℝ × ℝ) r) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
  -- the punctured tube downstairs
  let W := ↥(e '' (ball (0 : ℝ × ℝ) r ×ˢ ball 0 r) \ range f)
  have : PathConnectedSpace W :=
    have := (FoxMilnor.punctured_product_homology ↥(ball (0 : ℝ × ℝ) r) hr).1
    (puncturedTubeHomeomorph he hsub).surjective.pathConnectedSpace
      (puncturedTubeHomeomorph he hsub).continuous
  let g₀ : C(W, ↥(range f)ᶜ) := ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hg₀ : range g₀ = Subtype.val ⁻¹' (e '' (ball (0 : ℝ × ℝ) r ×ˢ ball 0 r)) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2.1, fun hx => ⟨⟨x.1, hx, x.2⟩, rfl⟩⟩
  have hg₁ := (bijective_incl_puncturedTube (ModuleCat.of ℤ ℤ) hf hflat hX he hr hsub 1).2
  -- the punctured tube upstairs
  let φ' := φ.trans (Homeomorph.setCongr (congrArg (p ⁻¹' ·) hg₀.symm))
  obtain ⟨hpc', ⟨e'⟩, h2'⟩ := punctured_squareDomain_homology ↥(ball (0 : ℝ × ℝ) r) hr
  have : PathConnectedSpace ↥(p ⁻¹' range g₀) :=
    φ'.surjective.pathConnectedSpace φ'.continuous
  obtain ⟨e₁⟩ := nonempty_homology_one_compl_range_plane_addEquiv hf hflat hX
  have hinj : ∀ n, Function.Injective ((chainHomology n).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' range g₀), E)))).hom := by
    intro n
    match n with
    | 0 => exact injective_map_zero_of_pathConnectedSpace _ _
    | 1 =>
      have h := injective_map_preimage_val hp hs h2 g₀ hg₁ e₁
        ((singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) 1 φ').symm.toAddEquiv.trans
          e')
      refine fun a b hab => (intCoeffEquiv 1 _).injective (h ?_)
      rw [← intCoeffEquiv_map, ← intCoeffEquiv_map, hab]
    | k + 2 =>
      have := h2' (k + 2) (by omega)
      have := ((intCoeffEquiv (k + 2) ↥(p ⁻¹' range g₀)).trans
        (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) (k + 2)
          φ').symm).toEquiv.subsingleton
      exact fun a b _ => Subsingleton.elim a b
  -- the square of open sets of the completion
  set A : Set (Completion p) := range Completion.ofCover with hA
  set R := openRect (-r) r (-r) r with hR
  have hι := Completion.isOpenEmbedding_ofCover (p := p) hp.continuous
  have hRball : R = ball (0 : ℝ × ℝ) r := by
    ext ⟨a, b⟩
    simp [hR, openRect, Prod.norm_def, abs_lt]
  have hfB := Completion.isClosedEmbedding_branchPlane (p := p) hf
  have hplane : ∀ q, Completion.branchPlane p q ∈ range g ↔ q ∈ R := by
    intro q
    rw [hrange, mem_preimage, Completion.proj_branchPlane, hRball]
    constructor
    · rintro ⟨y, hy, hyq⟩
      have h0 : y.2 = 0 := (he y (hsub hy)).1.1 (hyq ▸ mem_range_self q)
      rw [(he y (hsub hy)).2 h0] at hyq
      exact hf.injective hyq ▸ hy.1
    · exact fun hq => ⟨(q, 0), ⟨hq, mem_ball_self hr⟩,
        (he (q, 0) (hsub ⟨hq, mem_ball_self hr⟩)).2 rfl⟩
  have hS : A ∪ range g = planeAdjoin (Completion.branchPlane p) R := by
    ext u
    rw [planeAdjoin, Completion.compl_range_branchPlane]
    refine ⟨?_, ?_⟩
    · rintro (h | h)
      · exact Or.inl h
      · by_cases hu : u ∈ A
        · exact Or.inl hu
        · rw [hA, ← Completion.compl_range_branchPlane, mem_compl_iff, not_not] at hu
          obtain ⟨q, rfl⟩ := hu
          exact Or.inr ⟨q, (hplane q).1 h, rfl⟩
    · rintro (h | ⟨q, hq, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ((hplane q).2 hq)
  have sq : IsCoverSquare (A ∩ range g) A (range g) (planeAdjoin (Completion.branchPlane p) R) :=
    ⟨hι.isOpen_range, hg.isOpen_range, rfl, hS⟩
  let hE : E ≃ₜ ↥A := hι.toIsEmbedding.toHomeomorph
  have hmem : ∀ a : E, a ∈ p ⁻¹' range g₀ ↔ Completion.ofCover a ∈ range g := fun a => by
    rw [hrange, mem_preimage, mem_preimage, Completion.proj_ofCover, hg₀, mem_preimage]
  let Φ : ↥(p ⁻¹' range g₀) ≃ₜ ↥(A ∩ range g) :=
    { toFun := fun a => ⟨Completion.ofCover a.1, mem_range_self _, (hmem a.1).1 a.2⟩
      invFun := fun y => ⟨hE.symm ⟨y.1, y.2.1⟩, (hmem _).2 (by
        show ((hE (hE.symm ⟨y.1, y.2.1⟩)) : Completion p) ∈ range g
        rw [hE.apply_symm_apply]
        exact y.2.2)⟩
      left_inv := fun a => Subtype.ext (hE.symm_apply_apply a.1)
      right_inv := fun y => Subtype.ext
        (congrArg Subtype.val (hE.apply_symm_apply ⟨y.1, y.2.1⟩) :)
      continuous_toFun := (hι.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hE.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
  have hinjQ : ∀ n, Function.Injective
      (subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) sq.subset_left n) := by
    intro n a b hab
    obtain ⟨a, rfl⟩ :=
      (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) n Φ).surjective a
    obtain ⟨b, rfl⟩ :=
      (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) n Φ).surjective b
    refine congrArg _ (hinj n
      ((singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) n hE).injective ?_))
    have key : ∀ c, ((chainHomology n).map (TopCat.ofHom (hE : C(E, ↥A)))).hom
        (((chainHomology n).map (TopCat.ofHom
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' range g₀), E)))).hom c) =
        subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) sq.subset_left n
          (((chainHomology n).map (TopCat.ofHom (Φ : C(_, _)))).hom c) := fun c => by
      simp only [subspaceHomologyIncl_eq, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        ← Functor.map_comp]
      rfl
    exact (key a).trans (hab.trans (key b).symm)
  -- the tube upstairs is contractible
  have : ContractibleSpace ↥(range g) := by
    have hconv : Convex ℝ (ball (0 : ℝ × ℝ) r ×ˢ
        (planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r)) := by
      refine (convex_ball _ _).prod ?_
      rw [show planeSq ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 2)) r = ball (0 : ℂ) (√r) from by
        ext w
        simp [norm_planeSq, Real.lt_sqrt (norm_nonneg w)]]
      exact convex_ball _ _
    have := hconv.contractibleSpace ⟨((0 : ℝ × ℝ), (0 : ℂ)), mem_ball_self hr, by
      rw [mem_preimage, (planeSq_eq_zero_iff 0).2 rfl]
      exact mem_ball_self hr⟩
    exact hg.toIsEmbedding.toHomeomorph.symm.contractibleSpace
  refine ⟨fun k x => ?_, W, inferInstance, inferInstance, g₀, hg₁, fun c => ?_⟩
  · obtain ⟨z, rfl⟩ := (singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ))
      (k + 1) (Homeomorph.Set.univ (Completion p))).surjective x
    obtain ⟨y, rfl⟩ := (bijective_incl_planeAdjoin_univ (ModuleCat.of ℤ (ULift.{0} ℤ)) hfB
      (hasFlatChartAt_branchPlane hf hflat hX hp h2) (neg_lt_self hr) (neg_lt_self hr)
      (k + 1)).2 z
    have hbd : sq.bd (ModuleCat.of ℤ (ULift.{0} ℤ)) k y = 0 :=
      hinjQ k ((sq.incl_left_bd _ k y).trans (map_zero _).symm)
    obtain ⟨u, v, rfl⟩ := (sq.bd_eq_zero_iff _ k y).1 hbd
    have := subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      (Nat.succ_ne_zero k) ↥(range g)
    rw [Subsingleton.elim v 0, map_zero, sub_zero]
    obtain ⟨u, rfl⟩ := (singularHomologyLinearEquivOfHomeomorph
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (k + 1) hE).surjective u
    refine ⟨u, ?_⟩
    show _ = ((chainHomology (k + 1)).map _).hom (subspaceHomologyIncl _ _ _
      (subspaceHomologyIncl _ _ _ (((chainHomology (k + 1)).map _).hom u)))
    simp only [subspaceHomologyIncl_eq, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ← Functor.map_comp]
    rfl
  · let κ : C(↥(p ⁻¹' range g₀), ↥(range g)) :=
      ⟨fun a => ⟨Completion.ofCover a.1, (hmem a.1).1 a.2⟩,
        (hι.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have := subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      one_ne_zero ↥(range g)
    have h := Subsingleton.elim (((chainHomology 1).map (TopCat.ofHom κ)).hom c) 0
    have h' := congrArg ((chainHomology 1).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range g), Completion p)))).hom h
    rw [map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp] at h'
    exact h'

include hf hflat hp hs h2 in
/-- **The involution of the completion.**  In positive degrees every class of the completion is
the difference of a class and its translate by the involution. -/
theorem exists_involution_sub_eq (T : E ≃ₜ E) (hT : ∀ a, T (T a) = a) (hfree : ∀ a, T a ≠ a)
    (hpT : ∀ a, p (T a) = p a) (hfib : ∀ a b, p a = p b → b = a ∨ b = T a) (k : ℕ)
    (x : (chainHomology (k + 1)).obj (TopCat.of (Completion p))) :
    ∃ y, ((chainHomology (k + 1)).map (TopCat.ofHom
      (Completion.involution T hT hpT : C(Completion p, Completion p)))).hom y - y = x := by
  obtain ⟨hsurj, W, _, _, g, hg, hzero⟩ := exists_tube_surjective hf hflat hp hs h2
  obtain ⟨x, rfl⟩ := hsurj k x
  set ι : C(E, Completion p) :=
    ⟨Completion.ofCover, (Completion.isOpenEmbedding_ofCover hp.continuous).continuous⟩
  let π : C(E, ↥(range f)ᶜ) := ⟨p, hp.continuous⟩
  suffices h : ∃ z, ((chainHomology (k + 1)).map (TopCat.ofHom π)).hom z = 0 ∧
      ((chainHomology (k + 1)).map (TopCat.ofHom ι)).hom z =
        ((chainHomology (k + 1)).map (TopCat.ofHom ι)).hom x by
    obtain ⟨z, hz, hzx⟩ := h
    obtain ⟨y₀, hy₀⟩ := exists_homologyMap_sub_eq (π := π) hp hs T hpT hT hfree hfib k
      (eq_zero_of_add_self_eq_zero_compl hf hflat k) z hz
    let y : (chainHomology (k + 1)).obj (TopCat.of E) := y₀
    have hy : ((chainHomology (k + 1)).map (TopCat.ofHom (T : C(E, E)))).hom y - y = z := hy₀
    refine ⟨((chainHomology (k + 1)).map (TopCat.ofHom ι)).hom y, ?_⟩
    rw [← hzx, ← hy, map_sub]
    congr 1
    simp only [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp]
    rfl
  match k with
  | k + 1 => exact ⟨x, eq_zero_compl_of_two_le hf hflat (by omega) _, rfl⟩
  | 0 =>
    have : PathConnectedSpace ↥(range f)ᶜ := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_compl_range_plane hf hflat isAcyclic_univ_of_contractibleSpace)
    obtain ⟨c, hc⟩ := exists_map_sub_eq_zero hp hs h2 g hg (intCoeffEquiv 1 E x)
    refine ⟨x - ((chainHomology 1).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' range g), E)))).hom
        ((intCoeffEquiv 1 _).symm c), (intCoeffEquiv 1 _).map_eq_zero_iff.1 ?_, ?_⟩
    · rw [intCoeffEquiv_map, map_sub, intCoeffEquiv_map, LinearEquiv.apply_symm_apply]
      exact hc
    · have h0 := hzero ((intCoeffEquiv 1 _).symm c)
      rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h0
      rw [map_sub, h0, sub_zero]

include hf hflat hp hs h2 in
/-- **In positive degrees the homology of the completion is divisible by two.** -/
theorem exists_two_nsmul_eq_completion (T : E ≃ₜ E) (hT : ∀ a, T (T a) = a)
    (hfree : ∀ a, T a ≠ a) (hpT : ∀ a, p (T a) = p a)
    (hfib : ∀ a b, p a = p b → b = a ∨ b = T a) (k : ℕ)
    (x : (chainHomology (k + 1)).obj (TopCat.of (Completion p))) : ∃ y, (2 : ℕ) • y = x := by
  refine exists_two_nsmul_eq (((chainHomology (k + 1)).map (TopCat.ofHom
    (Completion.involution T hT hpT : C(Completion p, Completion p)))).hom.toAddMonoidHom)
    (fun y => ?_) (exists_involution_sub_eq hf hflat hp hs h2 T hT hfree hpT hfib k) x
  simp only [LinearMap.toAddMonoidHom_coe, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← Functor.map_comp, ← TopCat.ofHom_comp]
  have hc : (Completion.involution T hT hpT : C(Completion p, Completion p)).comp
      (Completion.involution T hT hpT : C(Completion p, Completion p)) = ContinuousMap.id _ :=
    ContinuousMap.ext (Completion.involution_involution T hT hpT)
  rw [hc, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  rfl

end CassonGordon
