import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.HeegaardLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Extension
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.Surface.DiscFillingSurjective
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.TypeHandle
import Mathlib.Analysis.Complex.Tietze

/-!
# The Lagrangians of a splitting in an embedded surface

A surface of genus `g` with one boundary circle in the surface of a genus `g` Heegaard splitting:
a map of the Heegaard surface to the capped surface which extends the capping shows that the
classes of the small surface are those of the large one.  So, in a simply connected space, they
split into the kernels of the two pieces, which are isotropic.

## Main results

* `FiniteTypeFoundations.exists_collapse`: the collapse.
* `FiniteTypeFoundations.eq_one_of_map_surfaceMap`: the small surface generates the classes.
* `FiniteTypeFoundations.exists_lagrangian_of_splitting`: the projection of the classes.
-/

open Set Metric Topology Function Matrix
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open MoritaCore Regluing

variable {M : Type} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M} {g gH : ℕ}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {e : S → M}

omit [T2Space S] in
/-- **The collapse**: the capping of the surface extends to the Heegaard surface. -/
theorem exists_collapse (hH : Manifold3.IsHeegaardSplitting gH H₁ H₂)
    (hS : Surface.IsOfType S g 1 0) (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂)
    (γ : C(Circle, S)) (hγi : Injective γ) (hγr : range γ = (𝓡∂ 2).boundary S) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → Surface.standard g) (k : C(S, Surface.standard g))
      (c : C(↥(H₁ ∩ H₂), Surface.standard g)),
      IsOpenEmbedding D ∧ IsEmbedding k ∧ range k = (D '' ball 0 1)ᶜ ∧
        (∀ z, k (γ z) = D (Surface.circlePlane z)) ∧ ∀ x, c (surfaceMap he' x) = k x := by
  classical
  have hbd : ∀ z, ¬ Surface.IsPlanarAt (γ z) := fun z => by
    have hz : γ z ∈ (𝓡∂ 2).boundary S := hγr ▸ mem_range_self z
    rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at hz
    exact hz
  obtain ⟨D₀, P₀, hD₀, hdisj, hdP, hP₀, hhom⟩ := id hS
  obtain ⟨Hh, ε, hHh⟩ := Surface.IsOfType.exists_homeomorph_compl_discs_of_circles
    (k := 1) (m := 0) hS (γ := fun _ => γ) (fun _ => γ.continuous) (fun _ => hγi)
    (fun _ z => hbd z) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    ⟨Homeomorph.refl (Surface.standard g)⟩ (E := D₀) hD₀ hdisj
  -- the disc, turned so that its circle runs as the boundary
  obtain ⟨D, hD, hball, hDγ⟩ : ∃ D : EuclideanSpace ℝ (Fin 2) → Surface.standard g,
      IsOpenEmbedding D ∧ D '' ball 0 1 = D₀ 0 '' ball 0 1 ∧
        ∀ z, D₀ 0 (Surface.circlePlane (z ^ ((ε 0 : ℤˣ) : ℤ))) = D (Surface.circlePlane z) := by
    rcases Int.units_eq_one_or (ε 0) with h | h
    · exact ⟨D₀ 0, hD₀ 0, rfl, fun z => by simp [h]⟩
    · let σ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
        ⟨⟨Surface.planeConj, Surface.planeConj, Surface.planeConj_planeConj,
          Surface.planeConj_planeConj⟩, Surface.continuous_planeConj,
          Surface.continuous_planeConj⟩
      refine ⟨D₀ 0 ∘ Surface.planeConj, (hD₀ 0).comp σ.isOpenEmbedding,
        by rw [image_comp, Surface.planeConj_image_ball], fun z => ?_⟩
      simp [h, Surface.planeConj_circlePlane]
  have hU : (⋃ j : Fin (1 + 0), D₀ j '' ball 0 1) = D '' ball 0 1 := by
    rw [hball]
    exact iUnion_eq_const fun i => by rw [Fin.fin_one_eq_zero i]
  let k : C(S, Surface.standard g) := ⟨fun x => (Hh x : Surface.standard g),
    continuous_subtype_val.comp Hh.continuous⟩
  have hkγ : ∀ z, k (γ z) = D (Surface.circlePlane z) := fun z => (hHh 0 z).trans (hDγ z)
  have hkr : range k = (D '' ball 0 1)ᶜ := by
    rw [← hU]
    exact (range_comp Subtype.val Hh).trans
      (by rw [Hh.surjective.range_eq, image_univ, Subtype.range_coe])
  -- the complement into the disc
  have : CompactSpace M := hH.compactSpace
  have : CompactSpace ↥(H₁ ∩ H₂) :=
    isCompact_iff_compactSpace.1 (hH.isCompact_fst.inter_right hH.isClosed_snd)
  let δ : Circle → ↥(H₁ ∩ H₂) := fun z => surfaceMap he' (γ z)
  have hδ : IsClosedEmbedding δ :=
    ((he.continuous.comp γ.continuous).subtype_mk _).isClosedEmbedding fun z w h =>
      hγi (he.injective (congrArg Subtype.val h))
  have : TietzeExtension.{0, 0} (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.instTietzeExtensionClosedBall ℝ 0 one_pos
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension hδ
    (⟨fun z => ⟨Surface.circlePlane z, mem_closedBall_zero_iff.2 (Surface.norm_circlePlane z).le⟩,
      Surface.continuous_circlePlane.subtype_mk _⟩ :
      C(Circle, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
  let c : ↥(H₁ ∩ H₂) → Surface.standard g :=
    extend (surfaceMap he') k fun y => D (F y : EuclideanSpace ℝ (Fin 2))
  have hinj : Injective (surfaceMap he') := fun _ _ h => he.injective (congrArg Subtype.val h)
  have hc : ∀ x, c (surfaceMap he' x) = k x := fun x => hinj.extend_apply _ _ x
  have hout : ∀ y ∉ surfaceMap he' '' (𝓡∂ 2).interior S,
      c y = D (F y : EuclideanSpace ℝ (Fin 2)) := fun y hy => by
    by_cases hr : y ∈ range (surfaceMap he')
    · obtain ⟨x, rfl⟩ := hr
      obtain ⟨z, rfl⟩ : x ∈ range γ := by
        rw [hγr]
        exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).2 fun hi =>
          hy ⟨x, hi, rfl⟩
      rw [hc, hkγ]
      exact congrArg D (congrArg Subtype.val (DFunLike.congr_fun hF z)).symm
    · exact extend_apply' _ _ _ fun ⟨x, hx⟩ => hr ⟨x, hx⟩
  have hcl := isClosedEmbedding_surfaceMap he' he
  have hcont : Continuous c := by
    rw [← continuousOn_univ, show (univ : Set ↥(H₁ ∩ H₂)) =
      range (surfaceMap he') ∪ (surfaceMap he' '' (𝓡∂ 2).interior S)ᶜ from
        (eq_univ_of_forall fun y => (em (y ∈ surfaceMap he' '' (𝓡∂ 2).interior S)).imp
          (image_subset_range _ _ ·) id).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl.isClosed_range
      (isOpen_image_interior he' hH he).isClosed_compl
    · rw [← image_univ, hcl.isEmbedding.isInducing.continuousOn_image_iff]
      exact k.continuous.continuousOn.congr fun x _ => hc x
    · exact ((hD.continuous.comp (continuous_subtype_val.comp F.continuous)).continuousOn).congr
        hout
  exact ⟨D, k, ⟨c, hcont⟩, hD, IsEmbedding.subtypeVal.comp Hh.isEmbedding, hkr, hkγ, hc⟩

/-- The inclusion of the surface in a piece of the splitting. -/
def pieceMap (he : IsEmbedding e) {H : Set M} (h : range e ⊆ H) : C(S, ↥H) :=
  ⟨fun x => ⟨e x, h (mem_range_self x)⟩, he.continuous.subtype_mk _⟩

omit [T2Space S] in
/-- The surface of the splitting as a group to which the free group of the small surface maps,
with a back map to the surface group of the capped surface. -/
theorem exists_surface_group (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hS : Surface.IsOfType S g 1 0) (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂)
    (γ : C(Circle, S)) (hγi : Injective γ) (hγr : range γ = (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : E (FundamentalGroup.circleClass γ) = Surface.surfaceRelator g) :
    ∃ (P : Type) (_ : Group P) (q : FreeGroup (Fin g ⊕ Fin g) →* P)
      (c : FundamentalGroup ↥(H₁ ∩ H₂) (surfaceMap he' (γ 1)) →* P)
      (_ : FundamentalGroup ↥(H₁ ∩ H₂) (surfaceMap he' (γ 1)) ≃* P),
      Surjective q ∧ q (Surface.surfaceRelator g) = 1 ∧
        (∀ (H : Type) [Group H] (f : FreeGroup (Fin g ⊕ Fin g) →* H),
          f (Surface.surfaceRelator g) = 1 → ∃ f' : P →* H, f'.comp q = f) ∧
        c.comp ((FundamentalGroup.map (⟨surfaceMap he', he.continuous.subtype_mk _⟩ :
          C(S, ↥(H₁ ∩ H₂))) (γ 1)).comp E.symm.toMonoidHom) = q := by
  obtain ⟨D, k, c, hD, hk, hkr, hkγ, hc⟩ := exists_collapse hH hS he he' γ hγi hγr
  have : PathConnectedSpace S := hS.pathConnectedSpace
  obtain ⟨hkill, huniv⟩ := Surface.existsUnique_monoidHom_of_compl_disc D hD k hk hkr γ hkγ
    (FundamentalGroup.circleLoop γ) fun _ => rfl
  let ι : C(S, ↥(H₁ ∩ H₂)) := ⟨surfaceMap he', he.continuous.subtype_mk _⟩
  let q : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup (Surface.standard g) (k (γ 1)) :=
    (FundamentalGroup.map k (γ 1)).comp E.symm.toMonoidHom
  let ιF : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup ↥(H₁ ∩ H₂) (ι (γ 1)) :=
    (FundamentalGroup.map ι (γ 1)).comp E.symm.toMonoidHom
  have hci : c.comp ι = k := ContinuousMap.ext hc
  let cF : FundamentalGroup ↥(H₁ ∩ H₂) (ι (γ 1)) →*
      FundamentalGroup (Surface.standard g) (k (γ 1)) :=
    FundamentalGroup.mapOfEq c (hc (γ 1))
  have hcF : cF.comp ιF = q := MonoidHom.ext fun x => by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (E.symm x)
    simp only [cF, ιF, q, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hp,
      FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hc (p t)))
  -- the surface group
  have : PathConnectedSpace (Surface.standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)
  obtain ⟨eS⟩ := hH.nonempty_homeomorph_inter_standard
  let ψ : FundamentalGroup ↥(H₁ ∩ H₂) (ι (γ 1)) ≃*
      FundamentalGroup (Surface.standard g) (k (γ 1)) :=
    (MulEquiv.ofBijective (FundamentalGroup.map (eS : C(_, _)) (ι (γ 1)))
      (FundamentalGroup.map_homeomorph_bijective eS (ι (γ 1)))).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ _))
  refine ⟨_, inferInstance, q, cF, ψ,
    (Surface.map_surjective_of_compl_disc D hD k hk hkr (γ 1)).comp E.symm.surjective, ?_,
    fun H _ f hf => ?_, hcF⟩
  · simp only [q]
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hE, MulEquiv.symm_apply_apply]
    exact hkill
  · obtain ⟨Ψ, hΨ, -⟩ := huniv (f.comp E.toMonoidHom) (by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      exact (congrArg f hE).trans hf)
    refine ⟨Ψ, MonoidHom.ext fun x => ?_⟩
    refine (DFunLike.congr_fun hΨ (E.symm x)).trans ?_
    simp

omit [T2Space S] in
/-- A homomorphism to a commutative group of the surface of the splitting which kills the small
surface is trivial. -/
theorem eq_one_of_map_surfaceMap (hH : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hS : Surface.IsOfType S g 1 0) (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂)
    (γ : C(Circle, S)) (hγi : Injective γ) (hγr : range γ = (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : E (FundamentalGroup.circleClass γ) = Surface.surfaceRelator g) {A : Type} [CommGroup A]
    (χ : FundamentalGroup ↥(H₁ ∩ H₂) (surfaceMap he' (γ 1)) →* A)
    (hχ : ∀ x, χ (FundamentalGroup.map (⟨surfaceMap he', he.continuous.subtype_mk _⟩ :
      C(S, ↥(H₁ ∩ H₂))) (γ 1) x) = 1) : χ = 1 := by
  obtain ⟨P, _, q, c, ψ, hq, -, hlift, hc⟩ := exists_surface_group hH hS he he' γ hγi hγr E hE
  exact eq_one_of_comp_eq_one q hq hlift _ c hc ψ χ (MonoidHom.ext fun x => hχ _)

omit [T2Space S] in
/-- **The Lagrangian projection of a splitting.** -/
theorem exists_lagrangian_of_splitting [SimplyConnectedSpace M]
    (hH : Manifold3.IsHeegaardSplitting g H₁ H₂) (hS : Surface.IsOfType S g 1 0)
    (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂) (γ : C(Circle, S)) (hγi : Injective γ)
    (hγr : range γ = (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hE : E (FundamentalGroup.circleClass γ) = Surface.surfaceRelator g) :
    ∃ L : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      omegaMatrix g * L + Lᵀ * omegaMatrix g = omegaMatrix g ∧
      (∀ (A : Type) [AddCommGroup A] (χ : Vec g →+ A),
        (∃ s₁ : FundamentalGroup ↥H₁ (pieceMap he (he'.trans inter_subset_left) (γ 1)) →*
            Multiplicative A, ∀ x,
          s₁ (FundamentalGroup.map (pieceMap he (he'.trans inter_subset_left)) (γ 1) (E.symm x)) =
            Multiplicative.ofAdd (χ (cl x - L *ᵥ cl x))) ∧
        ∃ s₂ : FundamentalGroup ↥H₂ (pieceMap he (he'.trans inter_subset_right) (γ 1)) →*
            Multiplicative A, ∀ x,
          s₂ (FundamentalGroup.map (pieceMap he (he'.trans inter_subset_right)) (γ 1) (E.symm x)) =
            Multiplicative.ofAdd (χ (L *ᵥ cl x))) ∧
      ∀ (A : Type) [CommGroup A] (x y : FreeGroup (Fin g ⊕ Fin g)),
        (∀ s₁ : FundamentalGroup ↥H₁ (pieceMap he (he'.trans inter_subset_left) (γ 1)) →* A,
          cl y = L *ᵥ cl x →
          s₁ (FundamentalGroup.map (pieceMap he (he'.trans inter_subset_left)) (γ 1)
            (E.symm y)) = 1) ∧
        ∀ s₂ : FundamentalGroup ↥H₂ (pieceMap he (he'.trans inter_subset_right) (γ 1)) →* A,
          cl y = cl x - L *ᵥ cl x →
          s₂ (FundamentalGroup.map (pieceMap he (he'.trans inter_subset_right)) (γ 1)
            (E.symm y)) = 1 := by
  obtain ⟨P, _, q, cF, ψ, hq, hR, hlift, hcF⟩ := exists_surface_group hH hS he he' γ hγi hγr E hE
  have : PathConnectedSpace S := hS.pathConnectedSpace
  let ι : C(S, ↥(H₁ ∩ H₂)) := ⟨surfaceMap he', he.continuous.subtype_mk _⟩
  let ιF : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup ↥(H₁ ∩ H₂) (ι (γ 1)) :=
    (FundamentalGroup.map ι (γ 1)).comp E.symm.toMonoidHom
  -- the pieces
  have hx₀ : e (γ 1) ∈ H₁ ∩ H₂ := he' (mem_range_self _)
  have basis : ∀ {H : Set M} (_h : ↥H ≃ₜ ↥(Manifold3.handlebody g)) (x : ↥H),
      Nonempty (FundamentalGroup ↥H x ≃* FreeGroup (Fin g)) := by
    intro H h x
    obtain ⟨φ, -, -⟩ := Manifold3.exists_isHandleCrossing g
    have : PathConnectedSpace ↥(Manifold3.handlebody g) :=
      isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody g)
    exact ⟨(MulEquiv.ofBijective (FundamentalGroup.map (h : C(_, _)) x)
      (FundamentalGroup.map_homeomorph_bijective h x)).trans
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath (h x) _)).trans φ)⟩
  obtain ⟨h₁, -⟩ := hH.exists_homeomorph_fst
  obtain ⟨h₂, -⟩ := hH.exists_homeomorph_snd
  obtain ⟨e₁⟩ := basis h₁ ⟨e (γ 1), hx₀.1⟩
  obtain ⟨e₂⟩ := basis h₂ ⟨e (γ 1), hx₀.2⟩
  let j₁ : C(↥(H₁ ∩ H₂), ↥H₁) :=
    ⟨Set.inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
  let j₂ : C(↥(H₁ ∩ H₂), ↥H₂) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  obtain ⟨L, hL, hchar, hvan⟩ := exists_lagrangian_projection q hq hlift hR ιF cF hcF ψ
    (FundamentalGroup.map j₁ (ι (γ 1))) (FundamentalGroup.map j₂ (ι (γ 1))) e₁ e₂
    fun A _ f₁ f₂ hf => hH.eq_one_of_simplyConnected hx₀ f₁ f₂ hf
  have h₁' : ∀ x, FundamentalGroup.map j₁ (ι (γ 1)) (ιF x) =
      FundamentalGroup.map (pieceMap he (he'.trans inter_subset_left)) (γ 1) (E.symm x) :=
    fun x => (FundamentalGroup.map_comp_apply j₁ ι (γ 1) (E.symm x)).symm
  have h₂' : ∀ x, FundamentalGroup.map j₂ (ι (γ 1)) (ιF x) =
      FundamentalGroup.map (pieceMap he (he'.trans inter_subset_right)) (γ 1) (E.symm x) :=
    fun x => (FundamentalGroup.map_comp_apply j₂ ι (γ 1) (E.symm x)).symm
  refine ⟨L, hL, fun A _ χ => ⟨?_, ?_⟩, fun A _ x y => ⟨fun s hy => ?_, fun s hy => ?_⟩⟩
  · obtain ⟨s, hs⟩ := (hchar A χ).1
    exact ⟨s, fun x => (congrArg s (h₁' x)).symm.trans (hs x)⟩
  · obtain ⟨s, hs⟩ := (hchar A χ).2
    exact ⟨s, fun x => (congrArg s (h₂' x)).symm.trans (hs x)⟩
  · exact (congrArg s (h₁' y)).symm.trans ((hvan A x y).1 s hy)
  · exact (congrArg s (h₂' y)).symm.trans ((hvan A x y).2 s hy)

end FiniteTypeFoundations
