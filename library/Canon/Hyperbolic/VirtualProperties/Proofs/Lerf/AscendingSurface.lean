/-
Surface groups over finitely generated groups that a character translates into themselves.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.AscendingTree
import Canon.Manifold3.Fibration.Proofs.FibreSurface
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.InfiniteSurfaceGroup
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The surface over an ascending subgroup

Let `φ` be an epimorphism of the group of a closed orientable 3-manifold to the integers and `W` a
finitely generated subgroup of its kernel that an element `t` of nonzero value conjugates into
itself.  The tree of a π₁-injective surface dual to `φ` has an edge fixed by `W`, so `W` lies in
the group of a closed orientable surface inside the kernel; if the conjugates of `W` exhaust the
kernel, a power of `t` conjugates that surface group back into `W`.

## Main results

* `LowDimensionalTopology.exists_surfaceGroup_of_conj_le`
* `LowDimensionalTopology.eq_ker_of_conj_le`: with co-Hopfian surface groups, `W` is the kernel.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Canon
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology

/-- **The surface group over an ascending subgroup.**  A finitely generated subgroup of the
kernel of a character that an element of nonzero value conjugates into itself lies in a surface
group inside the kernel; when its conjugates exhaust the kernel, one of them contains the
surface group. -/
theorem exists_surfaceGroup_of_conj_le {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (hor : IsOrientableManifold 3 M) (hbd : manifoldBoundary 3 M = ∅)
    {x₀ : M} {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} {W : Subgroup (FundamentalGroup M x₀)}
    (hW : W.FG) (hWK : W ≤ φ.ker) {t : FundamentalGroup M x₀} (ht : φ t ≠ 1)
    (hconj : ∀ w ∈ W, t * w * t⁻¹ ∈ W)
    (hunion : ∀ k ∈ φ.ker, ∃ n : ℕ, t ^ n * k * (t ^ n)⁻¹ ∈ W) :
    ∃ (U : Subgroup (FundamentalGroup M x₀)) (g n : ℕ), W ≤ U ∧ U ≤ φ.ker ∧
      Nonempty (U ≃* PresentedGroup {SurfaceWord.orientableWord g}) ∧
      ∀ u ∈ U, t ^ n * u * (t ^ n)⁻¹ ∈ W := by
  classical
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let act : MulAction (FundamentalGroup M x₀) ℤ := MulAction.compHom ℤ φ
  have hsmul : ∀ (g : FundamentalGroup M x₀) (n : ℤ), g • n = (φ g).toAdd + n := fun _ _ => rfl
  have hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h => by
      rw [intLine_adj_iff] at h ⊢
      rw [hsmul, hsmul]
      omega
  have hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h hab hba => by
      rw [intLine_adj_iff] at h
      rw [hsmul] at hab hba
      omega
  have ht0 : (φ t).toAdd ≠ 0 := fun e => ht (Multiplicative.toAdd.injective (by simpa using e))
  obtain ⟨S, hS, -, -, ⟨-, hinj⟩, -⟩ := exists_reduced_surface_of_action isTree_intLine
    hadj hinv (W₀ := ∅)
    { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
      map_path := fun x _ hx => hx.elim }
    (Or.inl rfl) fun m => ⟨t, by rw [hsmul]; omega⟩
  obtain ⟨E, rfl⟩ := hS.smooth.isTwoSided.exists_twoSidedCut hS.smooth.1.isCompact
  obtain ⟨L⟩ := hS.complement
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  let h : Piece x₀ E.surfaceᶜ → ℤ := Piece.lift L
  have hh : ∀ g v, h (g • v) = (φ g).toAdd + h v := fun g v => Piece.lift_smul L g v
  obtain ⟨a, b, hab, hfix⟩ := exists_adj_fixed_of_conj_le (E.isTree_graph hloc)
    (fun g {_ _} hvw => E.preservesAdj g hvw) h hh hW hWK ht hconj
  -- the edge and its component
  obtain ⟨e, hWe⟩ : ∃ e : Piece x₀ E.surface, ∀ w ∈ W, w • e = e := by
    rcases (E.graph_adj_iff hloc).1 hab with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    all_goals
      refine ⟨e, fun w hw => E.ends_injective hloc ?_ ?_⟩
      · rw [E.minus_smul, h1]; first | exact (hfix w hw).1 | exact (hfix w hw).2
      · rw [E.plus_smul, h2]; first | exact (hfix w hw).2 | exact (hfix w hw).1
  obtain ⟨x, hxS, p, rfl⟩ := e.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  set C := connectedComponentIn E.surface x
  have hC := hS.smooth.component x
  have hxC : x ∈ C := mem_connectedComponentIn hxS
  have hCS : C ⊆ E.surface := connectedComponentIn_subset _ x
  have : LocallyPathConnectedSpace E.surface := E.locallyPathConnectedSpace_surface
  have hsub : (Subtype.val ⁻¹' C : Set E.surface) = connectedComponent ⟨x, hxS⟩ := by
    show (Subtype.val ⁻¹' connectedComponentIn E.surface x) = _
    rw [connectedComponentIn_eq_image hxS, preimage_image_eq _ Subtype.val_injective]
  have hCo : IsOpen (Subtype.val ⁻¹' C : Set E.surface) := by
    rw [hsub]
    exact isOpen_connectedComponent
  have hcl : IsClosed (E.surface \ C) := by
    obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 hCo
    rw [show E.surface \ C = E.surface ∩ Oᶜ from Set.ext fun z =>
      ⟨fun hz => ⟨hz.1, fun hzO => hz.2 (hOC.le (show (⟨z, hz.1⟩ : E.surface) ∈ _ from hzO))⟩,
        fun hz => ⟨hz.1, fun hzC => hz.2 (hOC.ge (show (⟨z, hz.1⟩ : E.surface) ∈ _ from hzC))⟩⟩]
    exact E.isCompact.isClosed.inter hO.isClosed_compl
  set U := CharacterVariety.pi1Image C ⟨x, hxC⟩ q
  have hU : ∀ g, g ∈ U ↔ g • Piece.of hxS (qmk q) = Piece.of hxS (qmk q) := fun g => by
    have he : g • Piece.of hxS (qmk q) =
        Piece.ofSubset hCS (g • Piece.of hxC (qmk q)) :=
          ((Piece.ofSubset_smul hCS g (Piece.of hxC (qmk q))).trans rfl).symm
    rw [← Piece.smul_mk_eq_iff g hxC q, he]
    exact ⟨fun h => by rw [h]; rfl, fun h => Piece.ofSubset_injective (A := C)
      (B := E.surface \ C) hC.1 hcl disjoint_sdiff_right hCS (by rw [union_sdiff_cancel hCS]) h⟩
  have hUK : U ≤ φ.ker := fun g hg => by
    have h1 : h (g • E.minus (Piece.of hxS (qmk q))) = h (E.minus (Piece.of hxS (qmk q))) := by
      rw [← E.minus_smul, (hU g).1 hg]
    rw [hh] at h1
    exact Multiplicative.toAdd.injective (by simpa using h1)
  -- the group of the component
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.2 hxS
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCc
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.1.isCompact
  have : Nonempty C := ⟨⟨x, hxC⟩⟩
  have hCi : manifoldInterior 2 C = univ := manifoldBoundary_eq_empty_iff.1
    (image_eq_empty.1 (hC.boundary_eq.trans (by rw [hbd, inter_empty])))
  obtain ⟨D, hD⟩ := hC.isTwoSided.exists_twoSidedCut hC.1.isCompact
  have hCor : IsOrientableManifold 2 C := by
    have : Nonempty D.surface := hD.symm ▸ this
    have hDi : manifoldInterior 2 D.surface = univ := by rw [hD]; exact hCi
    have hDor := D.isOrientableManifold_surface hor hDi
    rw [hD] at hDor
    exact hDor
  obtain ⟨g, -, hg⟩ := hCor.exists_surfaceGroup hCi
  obtain ⟨eg⟩ := hg ⟨x, hxC⟩
  have hjinj : Injective ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.toMonoidHom.comp
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M)) ⟨x, hxC⟩)) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.injective.comp
      (hinj.connectedComponentIn x ⟨x, hxC⟩)
  have eU : U ≃* PresentedGroup {SurfaceWord.orientableWord g} :=
    (MonoidHom.ofInjective hjinj).symm.trans eg
  -- one power of `t` brings the generators back
  have : Group.FG (PresentedGroup {SurfaceWord.orientableWord g}) :=
    Group.fg_of_surjective (f := PresentedGroup.mk _) (PresentedGroup.mk_surjective _)
  have : Group.FG U := Group.fg_of_surjective (f := eU.symm.toMonoidHom) eU.symm.surjective
  obtain ⟨T, hT⟩ := (Group.fg_iff_subgroup_fg U).1 this
  choose! m hm using fun k (hk : k ∈ φ.ker) => hunion k hk
  have hup : ∀ k, ∀ w ∈ W, t ^ k * w * (t ^ k)⁻¹ ∈ W := by
    intro k
    induction k with
    | zero => intro w hw; rwa [pow_zero, one_mul, inv_one, mul_one]
    | succ k ih =>
      intro w hw
      rw [show t ^ (k + 1) * w * (t ^ (k + 1))⁻¹ = t * (t ^ k * w * (t ^ k)⁻¹) * t⁻¹ by
        rw [pow_succ', mul_inv_rev]; group]
      exact hconj _ (ih w hw)
  refine ⟨U, g, T.sup m, fun w hw => (hU w).2 (hWe w hw), hUK, ⟨eU⟩, fun u hu => ?_⟩
  suffices U ≤ W.comap (MulAut.conj (t ^ T.sup m)).toMonoidHom from this hu
  rw [← hT, Subgroup.closure_le]
  intro s hs
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup hs : m s ≤ T.sup m)
  have := hup d _ (hm s (hUK (hT ▸ Subgroup.subset_closure hs)))
  show t ^ T.sup m * s * (t ^ T.sup m)⁻¹ ∈ W
  rw [hd, add_comm, pow_add, show t ^ d * t ^ m s * s * (t ^ d * t ^ m s)⁻¹ =
    t ^ d * (t ^ m s * s * (t ^ m s)⁻¹) * (t ^ d)⁻¹ by group]
  exact this

/-- An injective image of a co-Hopfian subgroup under a conjugation into itself is all of it. -/
private theorem conj_eq_self {G : Type*} [Group G] {U : Subgroup G} (s : G)
    (hs : ∀ u ∈ U, s * u * s⁻¹ ∈ U) (hco : ∀ f : U →* U, Injective f → Surjective f) :
    ∀ u ∈ U, ∃ v ∈ U, s * v * s⁻¹ = u := fun u hu => by
  let f : U →* U :=
    { toFun := fun v => ⟨s * v * s⁻¹, hs _ v.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun v w => Subtype.ext (by simp [mul_assoc]) }
  obtain ⟨v, hv⟩ := hco f (fun a b h => Subtype.ext (by simpa [f] using h)) ⟨u, hu⟩
  exact ⟨v, v.2, congrArg Subtype.val hv⟩

/-- **Ascending subgroups are the kernel.**  When the surface subgroups of the kernel are
co-Hopfian, a finitely generated subgroup that an element of nonzero value conjugates into
itself, and whose conjugates exhaust the kernel, is the whole kernel, a surface group. -/
theorem eq_ker_of_conj_le {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : IsOrientableManifold 3 M) (hbd : manifoldBoundary 3 M = ∅)
    {x₀ : M} {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} {W : Subgroup (FundamentalGroup M x₀)}
    (hW : W.FG) (hWK : W ≤ φ.ker) {t : FundamentalGroup M x₀} (ht : φ t ≠ 1)
    (hconj : ∀ w ∈ W, t * w * t⁻¹ ∈ W)
    (hunion : ∀ k ∈ φ.ker, ∃ n : ℕ, t ^ n * k * (t ^ n)⁻¹ ∈ W)
    (hco : ∀ (g : ℕ) (U : Subgroup (FundamentalGroup M x₀)),
      Nonempty (U ≃* PresentedGroup {SurfaceWord.orientableWord g}) →
        ∀ f : U →* U, Injective f → Surjective f) :
    W = φ.ker ∧ ∃ g, Nonempty (W ≃* PresentedGroup {SurfaceWord.orientableWord g}) := by
  obtain ⟨U, g, n, hWU, hUK, hU, hn⟩ :=
    exists_surfaceGroup_of_conj_le hor hbd hW hWK ht hconj hunion
  have hWU' : W = U := le_antisymm hWU fun u hu => by
    obtain ⟨v, hv, rfl⟩ := conj_eq_self (t ^ n) (fun u hu => hWU (hn u hu)) (hco g U hU) u hu
    exact hn v hv
  subst hWU'
  have hback := conj_eq_self t hconj (hco g W hU)
  refine ⟨le_antisymm hWK fun k hk => ?_, g, hU⟩
  obtain ⟨m, hm⟩ := hunion k hk
  clear hk
  induction m generalizing k with
  | zero => rwa [pow_zero, one_mul, inv_one, mul_one] at hm
  | succ m ih =>
    refine ih k ?_
    obtain ⟨v, hv, hve⟩ := hback _ hm
    have he : t * v * t⁻¹ = t * (t ^ m * k * (t ^ m)⁻¹) * t⁻¹ := by
      rw [hve, pow_succ', mul_inv_rev]; group
    rwa [mul_left_cancel (mul_right_cancel he)] at hv

end LowDimensionalTopology
