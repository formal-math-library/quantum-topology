/-
The torus that separates the two boundary tori of a piece with two exceptional fibres.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.EdgeTorus
import Canon.Diagram.MoveBound.Proofs.Tower.TorusKind.Peripheral
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CableTree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberData
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.SeamTorus
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.Indecomposable

/-!
# The cabling torus of a piece with two tori

A piece whose group is the bordered group of two cones and two circles, the boundary tori carrying
the boundary subgroups, has an inner torus whose group is not peripheral, has a power of the fibre
and has an element that a given class killing the fibre does not kill.

Route: in place of an annulus between the boundary and a fibre, the torus of the action on the
tree of the splitting of the group that separates one cone and one circle from the others.

## Main results

* `LowDimensionalTopology.Tower.exists_cablingTorus`
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece IsInnerTorus)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Tower

variable {X : Type} [TopologicalSpace X]

/-- A loop in an embedded torus is the image of a loop of the torus. -/
private theorem exists_loop_lift {φ : C(Circle × Circle, X)} (hφ : IsEmbedding φ)
    {b : Circle × Circle} (l : Path (φ b) (φ b)) (hl : ∀ t, l t ∈ range φ) :
    ∃ l' : Path b b, l'.map φ.continuous = l := by
  choose c hc using hl
  have hcont : Continuous c :=
    hφ.continuous_iff.2 (l.continuous.congr fun t => (hc t).symm)
  exact ⟨⟨⟨c, hcont⟩, hφ.injective ((hc 0).trans l.source), hφ.injective ((hc 1).trans l.target)⟩,
    Path.ext (funext hc)⟩

/-- A loop at a point of the embedded torus has its class in the group of the torus. -/
private theorem mem_range_map_of_range_subset {φ : C(Circle × Circle, X)} (hφ : IsEmbedding φ)
    {b : Circle × Circle} (l : Path (φ b) (φ b)) (hl : ∀ t, l t ∈ range φ) :
    FundamentalGroup.fromPath (qmk l) ∈ (FundamentalGroup.map φ b).range := by
  obtain ⟨l', rfl⟩ := exists_loop_lift hφ l hl
  exact ⟨FundamentalGroup.fromPath (qmk l'), rfl⟩

/-- **The cabling torus.** -/
theorem exists_cablingTorus {Y : Type} [TopologicalSpace Y] (hY : IsToralPiece Y) {x₀ : Y}
    {α : Fin 2 → ℕ} {β : Fin 2 → ℤ} (hα : ∀ i, 2 ≤ α i)
    (e : FundamentalGroup Y x₀ ≃* BorderedGroup true 0 2 α β)
    (φ : Fin 2 → C(Circle × Circle, Y)) (hφ : ∀ i, IsEmbedding (φ i))
    (hd : Pairwise fun i k => Disjoint (range (φ i)) (range (φ k)))
    (hcov : ⋃ i, range (φ i) = Canon.manifoldBoundary 3 Y)
    (hper : ∀ i, ∃ p : Path (φ i (1, 1)) x₀,
      (FundamentalGroup.map (φ i) (1, 1)).range.map
        (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) = peripheralSubgroup i)
    {ν : FundamentalGroup Y x₀ →* Multiplicative ℤ} (hν : ν (e.symm fibre) = 1) (hν1 : ν ≠ 1) :
    ∃ (F : Set Y) (x : F) (p : Path (x : Y) x₀), IsInnerTorus F ∧
      ¬ IsPeripheral x₀ ((FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(F, Y)) x).range.map
          (fundamentalGroupMulEquivOfPath p).toMonoidHom) ∧
      (∃ k : ℤ, k ≠ 0 ∧ e.symm fibre ^ k ∈ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(F, Y)) x).range.map
          (fundamentalGroupMulEquivOfPath p).toMonoidHom) ∧
      ∃ g ∈ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(F, Y)) x).range.map
          (fundamentalGroupMulEquivOfPath p).toMonoidHom, ν g ≠ 1 := by
  have := hY.compactSpace
  have := hY.connectedSpace
  obtain ⟨M, _, _, _, ⟨f⟩⟩ := hY.isIrreducible.exists_halfSpaceModel hY.isOrientableManifold
  have := f.compactSpace
  have hor := hY.isOrientableManifold.of_homeomorph f
  have := hor.1.t2Space
  have := hY.isOrientableManifold.1.t2Space
  have : ConnectedSpace M := f.surjective.connectedSpace f.continuous
  let E : FundamentalGroup Y x₀ ≃* FundamentalGroup M (f x₀) :=
    MulEquiv.ofBijective _ (Canon.bijective_fundamentalGroup_map_homeomorph f x₀)
  let νG : BorderedGroup true 0 2 α β →* Multiplicative ℤ := ν.comp e.symm.toMonoidHom
  obtain ⟨V, _, T, hT, hadj, hinv, hfix, hbdv, hedge⟩ := exists_cableTree hα (ν := νG) hν
    fun h => hν1 (MonoidHom.ext fun g => by
      simpa [νG] using DFunLike.congr_fun h (e g))
  let Λ : FundamentalGroup M (f x₀) →* BorderedGroup true 0 2 α β :=
    e.toMonoidHom.comp E.symm.toMonoidHom
  have hΛE : ∀ g, Λ (E g) = e g := fun g => congrArg e (E.symm_apply_apply g)
  let _ : MulAction (FundamentalGroup M (f x₀)) V := MulAction.compHom V Λ
  have hΛsurj : Surjective Λ := e.surjective.comp E.symm.surjective
  choose q hq using hper
  choose v hv using hbdv
  have : ConnectedSpace (Circle × Circle) := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    infer_instance
  -- the boundary is labelled
  have hstay : ∀ {i : Fin 2} {A : Set Y}, IsPreconnected A → A ⊆ Canon.manifoldBoundary 3 Y →
      (A ∩ range (φ i)).Nonempty → A ⊆ range (φ i) := fun hA hsub hne =>
    Chambers.subset_range_of_isPreconnected φ hd hA (hcov.symm ▸ hsub) hne
  obtain ⟨L₀⟩ := nonempty_labelling_of_components
    (act := fun (g : FundamentalGroup M (f x₀)) (w : V) => g • w)
    (B := Canon.manifoldBoundary 3 M) fun b hb => by
      rw [← Canon.image_manifoldBoundary f, ← hcov] at hb
      obtain ⟨y, hy, rfl⟩ := hb
      obtain ⟨i, hy⟩ := mem_iUnion.1 hy
      have hsub : range (φ i) ⊆ Canon.manifoldBoundary 3 Y :=
        (subset_iUnion (fun i => range (φ i)) i).trans hcov.subset
      have hK : connectedComponentIn (Canon.manifoldBoundary 3 M) (f y) = f '' range (φ i) := by
        rw [← Canon.image_manifoldBoundary f, ← f.image_connectedComponentIn (hsub hy)]
        refine congrArg (f '' ·) (Subset.antisymm
          (hstay isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
            ⟨y, mem_connectedComponentIn (hsub hy), hy⟩)
          ((isPreconnected_range (φ i).continuous).subset_connectedComponentIn hy hsub))
      rw [hK]
      refine Manifold3.CyclicSurgery.nonempty_labelling_of_fixed
        ((isPathConnected_range (φ i).continuous).image f.continuous)
        (mem_image_of_mem f (mem_range_self (1, 1)))
        (qmk ((q i).map f.continuous).symm) (v := v i) fun l hl => ?_
      let ψ : C(Circle × Circle, M) := (f : C(Y, M)).comp (φ i)
      obtain ⟨u, hu⟩ := mem_range_map_of_range_subset (φ := ψ)
        (f.isEmbedding.comp (hφ i)) (b := (1, 1)) l fun t => by
          obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hl t
          exact ⟨w, hw⟩
      have hE : E (fundamentalGroupMulEquivOfPath (q i) (FundamentalGroup.map (φ i) (1, 1) u)) =
          fundamentalGroupMulEquivOfPath ((q i).map f.continuous)
            (FundamentalGroup.fromPath (qmk l)) := by
        rw [← hu]
        refine (FundamentalGroup.map_fundamentalGroupMulEquivOfPath (f : C(Y, M)) (q i) _).trans ?_
        exact congrArg _ (Canon.fundamentalGroup_map_comp_apply (f : C(Y, M)) (φ i) (1, 1) u).symm
      have hmem := hv i _ ((hq i).le ⟨_, ⟨u, rfl⟩, rfl⟩)
      show Λ _ • v i = v i
      refine Eq.trans (congrArg (fun g => Λ g • v i) ?_) ((congrArg (· • v i) (hΛE _)).trans hmem)
      refine Eq.trans ?_ hE.symm
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, ← Path.Homotopic.Quotient.mk_symm,
        Path.symm_symm, Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨C, hC, x, p, u, w, huw, hcyc, hfixC⟩ := exists_edgeTorus hor
    (hY.isIrreducible.of_homeomorph f) (V := V) hT (fun g => hadj (Λ g)) (fun g => hinv (Λ g))
    (fun a => by
      obtain ⟨g, hg⟩ := hfix a
      obtain ⟨g', rfl⟩ := hΛsurj g
      exact ⟨g', hg⟩) L₀
    fun a b hab g g' hga hgb hga' hgb' => by
      refine Commute.of_map (f := Λ) (e.injective.comp E.symm.injective)
        ((hedge hab (Subgroup.closure {Λ g, Λ g'}) ?_).1 _ (Subgroup.subset_closure (by simp))
          _ (Subgroup.subset_closure (by simp)))
      intro k hk
      have hle : Subgroup.closure {Λ g, Λ g'} ≤
          stabilizer (BorderedGroup true 0 2 α β) a ⊓ stabilizer (BorderedGroup true 0 2 α β) b :=
        (Subgroup.closure_le _).2 (by rintro _ (rfl | rfl); exacts [⟨hga, hgb⟩, ⟨hga', hgb'⟩])
      exact hle hk
  set K := (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M)) x).range.map
      (fundamentalGroupMulEquivOfPath p).toMonoidHom with hK
  obtain ⟨⟨k₀, hk₀, g₀, hg₀, hgfib⟩, g₁, hg₁, hνg, hnot⟩ := (hedge huw (K.map Λ) (by
      rintro _ ⟨g, hg, rfl⟩
      exact hfixC g hg)).2 fun h => hcyc
    (isCyclic_of_surjective (K.equivMapOfInjective Λ (e.injective.comp E.symm.injective)).symm
      (MulEquiv.surjective _))
  obtain ⟨g₂, hg₂, rfl⟩ := hg₁
  -- back in the piece
  obtain ⟨z, hzC⟩ := x
  obtain ⟨z, rfl⟩ := f.surjective z
  obtain ⟨⟨c, hc, hcint, hcF⟩, hCi⟩ := hC
  have hpre : f.symm '' C = f ⁻¹' C := congrFun f.image_symm C
  let F : Set Y := f ⁻¹' C
  let pY : Path z x₀ :=
    (p.map f.symm.continuous).cast (f.symm_apply_apply z).symm (f.symm_apply_apply x₀).symm
  have hpY : pY.map f.continuous = p := Path.ext (funext fun t => f.apply_symm_apply _)
  refine ⟨F, ⟨z, hzC⟩, pY, ⟨⟨f.symm ∘ c, f.symm.isOpenEmbedding.comp hc, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [range_comp, ← Canon.image_manifoldInterior f.symm]
    exact image_mono hcint
  · rw [show (fun w => (f.symm ∘ c) (w, 0)) = f.symm ∘ fun w => c (w, 0) from rfl, range_comp,
      hcF, hpre]
  · rw [show F = f.symm '' C from hpre.symm]
    exact Manifold3.IsPi1Injective.image f.symm hCi
  have hback : ∀ g ∈ K, ∃ gY ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(F, Y)) ⟨z, hzC⟩).range.map
        (fundamentalGroupMulEquivOfPath pY).toMonoidHom, e gY = Λ g := by
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    induction l using Path.Homotopic.Quotient.ind with
    | mk l =>
      let lY : Path (⟨z, hzC⟩ : F) ⟨z, hzC⟩ :=
        ⟨⟨fun t => ⟨f.symm (l t), show f (f.symm (l t)) ∈ C by
            rw [f.apply_symm_apply]; exact (l t).2⟩,
          (f.symm.continuous.comp (continuous_subtype_val.comp l.continuous)).subtype_mk _⟩,
          Subtype.ext (by show f.symm (l 0) = z; rw [l.source]; exact f.symm_apply_apply z),
          Subtype.ext (by show f.symm (l 1) = z; rw [l.target]; exact f.symm_apply_apply z)⟩
      set gY := fundamentalGroupMulEquivOfPath pY (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(F, Y)) ⟨z, hzC⟩
          (FundamentalGroup.fromPath (qmk lY))) with hgY
      have hlY : (lY.map continuous_subtype_val).map f.continuous = l.map continuous_subtype_val :=
        Path.ext (funext fun t => f.apply_symm_apply _)
      have hEg : E gY = fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.fromPath (qmk (l.map continuous_subtype_val))) := by
        show FundamentalGroup.map (f : C(Y, M)) x₀ gY = _
        refine (FundamentalGroup.map_fundamentalGroupMulEquivOfPath (f : C(Y, M)) pY _).trans ?_
        rw [← hlY]
        exact congrArg (fun r => fundamentalGroupMulEquivOfPath r
          (FundamentalGroup.fromPath (qmk ((lY.map continuous_subtype_val).map f.continuous)))) hpY
      have hgYmem : gY ∈ (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(F, Y)) ⟨z, hzC⟩).range.map
            (fundamentalGroupMulEquivOfPath pY).toMonoidHom := ⟨_, ⟨_, rfl⟩, rfl⟩
      have he : e gY = Λ (fundamentalGroupMulEquivOfPath p (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(C, M)) ⟨f z, hzC⟩
            (FundamentalGroup.fromPath (qmk l)))) := (hΛE gY).symm.trans (congrArg Λ hEg)
      exact ⟨gY, hgYmem, he⟩
  obtain ⟨g₀', hg₀', he₀⟩ := hback _ hg₀
  obtain ⟨gY, hgYmem, he⟩ := hback _ hg₂
  have hfibY : e.symm fibre ^ k₀ ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(F, Y)) ⟨z, hzC⟩).range.map
        (fundamentalGroupMulEquivOfPath pY).toMonoidHom := by
    rwa [← map_zpow, ← hgfib, ← he₀, e.symm_apply_apply]
  replace hnot : ∀ (k : ℕ), k ≠ 0 → ∀ (j : Fin 2) (y : BorderedGroup true 0 2 α β),
      y * e gY ^ k * y⁻¹ ∉ peripheralSubgroup j := fun k hk j y => by
    rw [he]
    exact hnot k hk j y
  replace hνg : νG (e gY) ≠ 1 := by
    rw [he]
    exact hνg
  refine ⟨?_, ⟨k₀, hk₀, hfibY⟩, gY, hgYmem, fun h => hνg ?_⟩
  · rintro ⟨a, π, hπ⟩
    obtain ⟨k, hk, u, hu⟩ := hπ gY hgYmem
    obtain ⟨a, ha⟩ := a
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm ▸ ha)
    obtain ⟨b, rfl⟩ := hj
    induction u using Path.Homotopic.Quotient.ind with
    | mk m =>
      have hm := mem_range_map_of_range_subset (hφ j) (m.map continuous_subtype_val) fun t =>
        hstay (isPreconnected_range (m.map continuous_subtype_val).continuous)
          (range_subset_iff.2 fun s => (m s).2) ⟨φ j b, ⟨0, (m.map _).source⟩, mem_range_self b⟩
          (mem_range_self t)
      have : gY ^ k ∈ (FundamentalGroup.map (φ j) b).range.map
          (fundamentalGroupMulEquivOfPath π.symm).toMonoidHom := by
        refine ⟨_, hm, ?_⟩
        refine (congrArg _ (hu.trans (map_pow _ gY k).symm)).trans ?_
        exact FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply π (gY ^ k)
      obtain ⟨c, hcz⟩ := Chambers.exists_conj_range_eq (φ j) (q j) π.symm
      rw [hcz] at this
      obtain ⟨h', ⟨h₀, hh₀, rfl⟩, hh'⟩ := this
      have hmem : e (fundamentalGroupMulEquivOfPath (q j) h₀) ∈
          (peripheralSubgroup j : Subgroup (BorderedGroup true 0 2 α β)) :=
        (hq j).le ⟨h₀, hh₀, rfl⟩
      refine hnot k hk j (e c)⁻¹ ?_
      rw [← map_pow, ← hh', MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        map_mul e, map_mul e, map_inv e, inv_inv]
      convert hmem using 1
      group
  · simpa [νG] using h

end LowDimensionalTopology.Tower
