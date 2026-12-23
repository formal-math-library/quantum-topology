/-
A surface of higher genus centralised by an infinite cyclic group.
-/
import Canon.Bridge.Proofs.TorusTheorem.Surface.SurfaceGroup
import Canon.Bridge.Proofs.TorusTheorem.Surface.Valence
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Manifold3.TorusDecomposition.Proofs.Slope
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Fold
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.NoFixedVertex
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Loops

/-!
# No centralised surface of higher genus in a piece with boundary tori

In a piece with boundary tori a π₁-injective closed surface whose group is not abelian is not
normalising an infinite cyclic group: in the tree of the surface in the interior the group of a
pushed boundary torus fixes a vertex, while two edges with commensurable groups at a vertex are
the only ones there.

## Main results

* `TorusTheorem.false_of_centralized_surface`
-/

open Set Function Topology MulAction Canon
open NormalSurfaces.TorusUniqueness NormalSurfaces.TorusFamily
open scoped Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (map fundamentalGroupMulEquivOfPath)

namespace TorusTheorem

/-- The inclusion of the interior of a compact manifold is bijective on fundamental groups. -/
theorem bijective_map_interior {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (hX : IsTopologicalManifoldWithBoundary 3 X) [PathConnectedSpace (manifoldInterior 3 X)]
    (y : manifoldInterior 3 X) :
    Bijective (map (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldInterior 3 X, X)) y) := by
  refine ⟨hX.interior_map_injective y, fun g => ?_⟩
  obtain ⟨K⟩ := hX.nonempty_collarPush
  obtain ⟨ψ, -, -, ⟨H⟩⟩ := exists_pushIn K (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  let vM : C(manifoldInterior 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let w := PathConnectedSpace.somePath y (ψ (y : X))
  have h : ∀ g', map vM y ((fundamentalGroupMulEquivOfPath w).symm g') =
      (fundamentalGroupMulEquivOfPath (w.map vM.continuous)).symm (map vM _ g') := fun g' => by
    rw [MulEquiv.eq_symm_apply, ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
      MulEquiv.apply_symm_apply]
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, fundamentalGroupMulEquivOfPath (H.evalAt (y : X)) g₁ =
      fundamentalGroupMulEquivOfPath (w.map vM.continuous) g := ⟨_, MulEquiv.apply_symm_apply _ _⟩
  refine ⟨(fundamentalGroupMulEquivOfPath w).symm (map ψ (y : X) g₁), ?_⟩
  rw [h]
  refine (congrArg (fundamentalGroupMulEquivOfPath (w.map vM.continuous)).symm
    (((fundamentalGroup_map_comp_apply vM ψ (y : X) g₁).symm).trans
      (FundamentalGroup.map_eq_mulEquivOfPath_evalAt H (y : X) g₁))).trans ?_
  have hid₁ : map (ContinuousMap.id X) (y : X) g₁ = g₁ := by
    induction g₁ using Path.Homotopic.Quotient.ind with | mk l => ?_
    exact congrArg qmk (Path.ext rfl)
  rw [hid₁]
  exact (MulEquiv.symm_apply_eq _).2 hg₁

/-- **A surface of higher genus normalises no infinite cyclic group.** -/
theorem false_of_centralized_surface {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
    {F : Set X} [ConnectedSpace F] (hFc : IsCompact F) {κ : F × ℝ → X} (hκ : IsOpenEmbedding κ)
    (hκi : range κ ⊆ manifoldInterior 3 X) (hκ0 : ∀ y : F, κ (y, 0) = y) (hFi : IsPi1Injective F)
    (hFint : manifoldInterior 2 F = univ) (hFor : IsOrientableManifold 2 F) (y : F)
    (hna : ∃ a b : FundamentalGroup F y, ¬ Commute a b) (c : FundamentalGroup X (y : X))
    (hc : ¬ IsOfFinOrder c)
    (hnorm : ∀ g ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) y).range,
      g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹) : False := by
  classical
  have := hX.compactSpace
  have := hX.connectedSpace
  have hXm := hX.isIrreducible.1
  have := hXm.t2Space
  have := hXm.secondCountable
  -- the interior
  set M := manifoldInterior 3 X
  have hFM : F ⊆ M := fun z hz =>
    hκi ⟨(⟨z, hz⟩, 0), hκ0 ⟨z, hz⟩⟩
  obtain ⟨cs⟩ := nonempty_chartedSpace_manifoldInterior (P := X)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M := cs
  let x₀ : M := ⟨y, hFM y.2⟩
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1
    ⟨⟨(y : X), hFM y.2⟩, hXm.isPreconnected_manifoldInterior⟩
  have hM : manifoldInterior 3 M = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have := hMm.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨K⟩ := hXm.nonempty_collarPush
  have hπ := subsingleton_piTwo_manifoldInterior
    (hX.isIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty hX.isOrientableManifold
      hX.boundary_nonempty) K
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x =>
    letI := hMm.atlas
    exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  let vM : C(M, X) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the surface in the interior
  set S : Set M := Subtype.val ⁻¹' F
  let eF : F ≃ₜ S :=
    { toFun := fun z => ⟨⟨z, hFM z.2⟩, z.2⟩
      invFun := fun z => ⟨(z : M), z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let C : TwoSidedCut M :=
    { surface := S
      collar := fun p => ⟨κ (eF.symm p.1, p.2), hκi (mem_range_self _)⟩
      isCompact := Subtype.isCompact_iff.2 <| by
        rwa [Subtype.image_preimage_coe, inter_eq_right.2 hFM]
      isOpenEmbedding := .of_comp _ isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
        (hκ.comp (eF.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
      collar_zero := fun s => Subtype.ext (hκ0 (eF.symm s)) }
  have : ConnectedSpace C.surface := eF.surjective.connectedSpace eF.continuous
  have hFm := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (n := 2) (M := F)
  have := hFor.1.locallyPathConnectedSpace
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace C.surface := eF.surjective.pathConnectedSpace eF.continuous
  have : CompactSpace F := isCompact_iff_compactSpace.1 hFc
  have hSint : manifoldInterior 2 C.surface = univ := by
    show manifoldInterior 2 S = univ
    rw [← image_manifoldInterior eF, hFint, image_univ, eF.range_coe]
  have hSi : IsPi1Injective C.surface := fun s =>
    fundamentalGroup_map_injective_of_comp (g := vM) <| by
      intro u v huv
      refine (fundamentalGroup_map_bijective_of_homeomorph eF.symm s).1 (hFi (eF.symm s) ?_)
      exact ((fundamentalGroup_map_comp_apply _ (eF.symm : C(S, F)) s u).symm.trans huv).trans
        (fundamentalGroup_map_comp_apply _ (eF.symm : C(S, F)) s v)
  let y' : C.surface := eF y
  let e₀ : Piece x₀ C.surface := Piece.of y'.2 (qmk (Path.refl x₀))
  set G := FundamentalGroup M x₀
  obtain ⟨ES⟩ := C.nonempty_mulEquiv_stabilizer hSi e₀ y'
  let E : stabilizer G e₀ ≃* FundamentalGroup F y := ES.trans
    (MulEquiv.ofBijective _ (fundamentalGroup_map_bijective_of_homeomorph eF.symm y'))
  -- the cyclic group, brought into the interior
  obtain ⟨c', hc'⟩ := (bijective_map_interior hXm x₀).2 c
  have hnorm' : ∀ g ∈ stabilizer G e₀, g * c' * g⁻¹ = c' ∨ g * c' * g⁻¹ = c'⁻¹ := by
    intro g hg
    obtain ⟨u, hu⟩ := (Piece.smul_mk_eq_iff g y'.2 (Path.refl x₀)).1 hg
    have hgu : map vM x₀ g ∈ (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) y).range := by
      refine ⟨map (eF.symm : C(S, F)) y' u, ?_⟩
      rw [← hu, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        (MulEquiv.symm_apply_eq _).2 (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm]
      exact (fundamentalGroup_map_comp_apply _ (eF.symm : C(S, F)) y' u).symm.trans
        (fundamentalGroup_map_comp_apply vM
          (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) y' u)
    refine (hnorm _ hgu).imp (fun h => ?_) (fun h => ?_) <;>
      refine (bijective_map_interior hXm x₀).1 ?_ <;>
      simpa only [map_mul, map_inv, hc'] using h
  have hsq : ∀ g ∈ stabilizer G e₀, Commute (g * g) c' := fun g hg => by
    have hconj : ∀ z, (g * g) * z * (g * g)⁻¹ = g * (g * z * g⁻¹) * g⁻¹ := fun z => by group
    refine mul_inv_eq_iff_eq_mul.1 ?_
    rw [hconj]
    rcases hnorm' g hg with h | h
    · rw [h, h]
    · rw [h, ← inv_inv (g * c'⁻¹ * g⁻¹), show (g * c'⁻¹ * g⁻¹)⁻¹ = g * c' * g⁻¹ by group, h,
        inv_inv]
  have hmove : ∀ z ∈ stabilizer G e₀, (∀ g ∈ stabilizer G e₀, Commute (g * g) z) → z = 1 := by
    intro z hz h
    have : E ⟨z, hz⟩ = 1 := eq_one_of_forall_commute_sq hFor hFint hna fun a => by
      obtain ⟨⟨g, hg⟩, rfl⟩ := E.surjective a
      have h' := (show Commute ((⟨g, hg⟩ : stabilizer G e₀) * ⟨g, hg⟩) ⟨z, hz⟩ from
        Subtype.ext (h g hg).eq).map E.toMonoidHom
      rw [map_mul] at h'
      exact h' 
    exact congrArg Subtype.val (E.map_eq_one_iff.1 this)
  have hc'fin : ¬ IsOfFinOrder c' := fun h => hc (hc' ▸ (map vM x₀).isOfFinOrder h)
  have h1 : c' • e₀ ≠ e₀ := fun h => hc'fin <| by
    rw [hmove c' h hsq]; exact IsOfFinOrder.one
  have h2 : c' • c' • e₀ ≠ e₀ := fun h => hc'fin <| by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩
    rw [pow_two]
    exact hmove _ ((mul_smul _ _ _).trans h) fun g hg => (hsq g hg).mul_right (hsq g hg)
  -- a part of finite index centralises
  let L : Subgroup G := stabilizer G e₀ ⊓ Subgroup.centralizer {c'}
  have hLi : L.relIndex (stabilizer G e₀) ≠ 0 := by
    let f : stabilizer G e₀ ⧸ L.subgroupOf (stabilizer G e₀) → ({c', c'⁻¹} : Set G) := fun q =>
      ⟨(q.out : G) * c' * (q.out : G)⁻¹, hnorm' _ q.out.2⟩
    have : Finite (stabilizer G e₀ ⧸ L.subgroupOf (stabilizer G e₀)) :=
      Finite.of_injective f fun p q h => by
        rw [← p.out_eq, ← q.out_eq]
        refine QuotientGroup.eq.2 ⟨(p.out⁻¹ * q.out).2, Subgroup.mem_centralizer_iff.2 ?_⟩
        intro z hz
        rw [mem_singleton_iff.1 hz]
        have h' : (p.out : G) * c' * (p.out : G)⁻¹ = (q.out : G) * c' * (q.out : G)⁻¹ :=
          congrArg Subtype.val h
        have h'' := congrArg (fun z => (p.out : G)⁻¹ * z * (q.out : G)) h'
        simpa [mul_assoc] using h''
    exact (Subgroup.finiteIndex_of_finite_quotient (H := L.subgroupOf _)).index_ne_zero
  -- the pushed boundary torus fixes a vertex
  obtain ⟨ε, hε, hε', hlow⟩ := exists_height_lt K hFc hFM
  obtain ⟨ψ, -, hψv, hpush⟩ := exists_pushIn K hε (by linarith)
  obtain ⟨b, hb⟩ := hX.boundary_nonempty
  let bd : manifoldBoundary 3 X := ⟨b, hb⟩
  let ι : C(manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hoff : ∀ a : manifoldBoundary 3 X, ψ (ι a) ∈ C.surfaceᶜ := fun a ha => by
    have h := hψv (ι a)
    rw [show (ι a : X) = (a : X) from rfl, K.push_boundary hε.le (by linarith)] at h
    have hm : (ψ (a : X) : X) ∈ F := ha
    rw [h] at hm
    exact (hlow _ hm).ne rfl
  obtain ⟨ζ⟩ := hX.nonempty_mulEquiv bd
  let r : Path x₀ (ψ (ι bd)) := PathConnectedSpace.somePath _ _
  let φ : Multiplicative (ℤ × ℤ) →* G :=
    (((fundamentalGroupMulEquivOfPath r).symm.toMonoidHom.comp (map ψ (ι bd))).comp
      (map ι bd)).comp ζ.symm.toMonoidHom
  have hφ : Injective φ := ((fundamentalGroupMulEquivOfPath r).symm.injective.comp
    (fundamentalGroup_map_injective_of_comp (g := vM)
      (fundamentalGroup_map_injective_of_homotopic hpush
        (fundamentalGroup_map_id_injective (ι bd))))).comp
    (hX.isPi1Injective bd) |>.comp ζ.symm.injective
  have hv₀ : ∀ u, φ u • Piece.of (hoff bd) (qmk r) = Piece.of (hoff bd) (qmk r) := fun u => by
    let j : C(manifoldBoundary 3 X, (C.surfaceᶜ : Set M)) :=
      ⟨fun a => ⟨ψ (ι a), hoff a⟩, by fun_prop⟩
    refine (Piece.smul_mk_eq_iff (φ u) (hoff bd) r).2 ⟨map j bd (ζ.symm u), ?_⟩
    simp only [MonoidHom.comp_apply, φ, MulEquiv.coe_toMonoidHom]
    exact congrArg (fundamentalGroupMulEquivOfPath r).symm
      ((fundamentalGroup_map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ :
          C((C.surfaceᶜ : Set M), M)) j bd (ζ.symm u)).symm.trans
        (fundamentalGroup_map_comp_apply ψ ι bd (ζ.symm u)))
  -- the tree
  have hst : ∀ e : Piece x₀ C.surface, Infinite (stabilizer G e) := fun e => by
    obtain ⟨E'⟩ := C.nonempty_mulEquiv_stabilizer hSi e y'
    have : Infinite (FundamentalGroup F (eF.symm y')) := infinite_of_not_commute hFor hFint hna
    have : Infinite (FundamentalGroup C.surface y') :=
      Infinite.of_injective _ (MulEquiv.ofBijective _
        (fundamentalGroup_map_bijective_of_homeomorph eF.symm y')).symm.injective
    exact Infinite.of_injective _ E'.symm.injective
  refine false_of_centralized_edge (C.isTree_graph (x₀ := x₀) hloc) C.minus C.plus
    C.minus_smul C.plus_smul (fun u v => ?_)
    (fun _ _ => C.ends_injective hloc) C.exists_smul_eq_of_connected e₀ ?_ ?_
    ⟨φ, hφ, hv₀⟩ (c := c') (K := L) inf_le_left hLi
    (fun k hk => (Subgroup.mem_centralizer_iff.1 hk.2 c' rfl)) h1 h2
  · rw [C.graph_adj_iff hloc]
    exact ⟨fun h => h.elim (fun ⟨e, he⟩ => ⟨e, .inl he⟩) fun ⟨e, he⟩ => ⟨e, .inr he⟩,
      fun ⟨e, he⟩ => he.imp (fun h => ⟨e, h⟩) fun h => ⟨e, h⟩⟩
  · rintro ⟨φ', hφ', hfix⟩
    exact not_exists_injective_hom_of_not_commute hFor hFint hna
      ⟨E.toMonoidHom.comp (φ'.codRestrict (stabilizer G e₀) hfix), E.injective.comp
        fun u v h => hφ' (congrArg Subtype.val h)⟩
  · exact fun u a b ha hb hab hrel =>
      C.eq_or_eq_of_relIndex_ne_zero hM hπ hSint hSi ha hb hab (fun e _ => hst e) hrel

end TorusTheorem
