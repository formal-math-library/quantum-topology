/-
Levels with a commutative group.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.OneTorus
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SpaceHomology
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Star
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.NormalGroup

/-!
# Levels with a commutative group

A level with more than one torus is a toral piece over a planar base.  If its group is commutative
the base is the annulus without cones, so the level has two tori and each carries the group.  If
every class of a torus extends to the level the base has no cones.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_borderedGroup_tori`: the group over a planar base.
* `LowDimensionalTopology.Tower.IsSeifertLevel.injective_map_torus`: each torus is injective.
* `LowDimensionalTopology.Tower.eq_annulus_of_commute_of_two_le`, `LowDimensionalTopology.Tower.no_cones_of_extension`:
  when the base is an annulus, and when it has no cones.
-/

open Set Topology
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open LowDimensionalTopology.SeifertBordered
open LowDimensionalTopology.Fibred (mem_peripheralSubgroup_of_annulus)
open NormalSurfaces.SeifertClass
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A component of a part of a set, seen in it. -/
theorem image_connectedComponentIn_preimage {E : Type*} [TopologicalSpace E] {X F : Set E}
    (hF : F ⊆ X) {y : X} (hy : (y : E) ∈ F) :
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' F) y = connectedComponentIn F (y : E) := by
  refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
    continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨y, mem_connectedComponentIn hy, rfl⟩
      (image_subset_iff.2 (connectedComponentIn_subset _ _))) fun z hz => ?_
  have hsub := connectedComponentIn_subset F (y : E)
  have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn F (y : E) : Set X) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset
      (by rw [Subtype.range_coe]; exact hsub.trans hF)]
    exact isPreconnected_connectedComponentIn
  exact ⟨⟨z, hF (hsub hz)⟩, hpre.subset_connectedComponentIn (mem_connectedComponentIn hy)
    (preimage_mono hsub) hz, rfl⟩

variable {t t' : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
  {h : ∀ x : X, FundamentalGroup X x} {h' : ∀ x : X', FundamentalGroup X' x}
  {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

namespace IsSeifertLevel

variable (hX : IsSeifertLevel t X h)
include hX

/-- **A level with more than one torus is a toral piece over a planar base**, with a power of the
fibre class on the fibre. -/
theorem exists_borderedGroup_tori (hnc : ¬ IsConnected (frontier X)) (x₀ : X) :
    IsToralPiece X ∧ ∃ (r n : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ)
      (φ : Fin n → C(Circle × Circle, X))
      (e : FundamentalGroup X x₀ ≃* BorderedGroup true 0 n α β),
      2 ≤ n ∧ (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
      (∀ i, IsClosedEmbedding (φ i)) ∧
      (Pairwise fun i k => Disjoint (range (φ i)) (range (φ k))) ∧
      ⋃ i, range (φ i) = Canon.manifoldBoundary 3 X ∧
      (∀ i, ∃ p : Path (φ i (1, 1)) x₀, (FundamentalGroup.map (φ i) (1, 1)).range.map
        (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
          peripheralSubgroup i) ∧
      ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ e (h x₀) ^ i = fibre ^ j := by
  have hcp := hX.polyhedron.isCompact
  have hsub : frontier X ⊆ X := hcp.isClosed.frontier_subset
  have := isCompact_iff_compactSpace.1 hcp
  have := isConnected_iff_connectedSpace.1 hX.isConnected
  have hbdy := hX.manifoldBoundary_eq
  have himg : Subtype.val '' (Subtype.val ⁻¹' frontier X : Set X) = frontier X :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  have hne : (Canon.manifoldBoundary 3 X).Nonempty := by
    obtain ⟨z, hz⟩ : (frontier X).Nonempty :=
      nonempty_frontier_iff.2 ⟨hX.isConnected.nonempty, fun h => noncompact_univ _ (h ▸ hcp)⟩
    exact ⟨⟨z, hsub hz⟩, hbdy.superset hz⟩
  have htor : ∀ y ∈ Canon.manifoldBoundary 3 X,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 X) y ≃ₜ Circle × Circle) := by
    rw [hbdy]
    intro y hy
    obtain ⟨T⟩ := hX.tori y hy
    exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr (image_connectedComponentIn_preimage hsub hy)).trans T)⟩
  have hor := isOrientableManifold_of_isClosed hcp.isClosed hX.isManifold
  have hirr := hX.isIrreducible.toOther hX.isManifold
  have hnb : ¬ IsConnected (Canon.manifoldBoundary 3 X) := fun hb => hnc (by
    rw [← himg, ← hbdy]
    exact hb.image _ continuous_subtype_val.continuousOn)
  -- the boundary of a solid torus is connected
  have hnot : ¬ Nonempty (X ≃ₜ Canon.SolidTorus) := by
    rintro ⟨e⟩
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    refine hnb ?_
    rw [← Canon.image_manifoldBoundary e.symm,
      show Canon.manifoldBoundary 3 Canon.SolidTorus = range Canon.SolidTorus.boundaryMap from
        Set.ext fun q => by
          rw [Canon.mem_manifoldBoundary_solidTorus_iff]
          exact ⟨fun hq => ⟨(q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 hq⟩), rfl⟩,
            fun ⟨u, hu⟩ => hu ▸ u.2.norm_coe⟩, ← range_comp]
    exact isConnected_range (e.symm.continuous.comp Canon.SolidTorus.continuous_boundaryMap)
  have hnorm : (Subgroup.zpowers (h x₀)).Normal := ⟨fun v hv a => by
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hv
    rw [← conj_zpow, hX.commute_fibreClass x₀ a, mul_inv_cancel_right]
    exact zpow_mem (Subgroup.mem_zpowers _) _⟩
  refine (Chambers.exists_chamberFibre hor hirr hne htor (h x₀)
    (hX.isFibreClass.infinite x₀) hnorm fun z => ?_).elim
    (fun h' => ?_) (fun h' => absurd h' hnot)
  · have := hX.isManifold.pathConnectedSpace
    let γ : Path (z : X) x₀ := PathConnectedSpace.somePath _ _
    exact ⟨z, mem_connectedComponent, γ, h z, hX.mem_range_boundary z,
      hX.isFibreClass.natural _ _ γ⟩
  obtain ⟨hT, -, -, hW⟩ := h'
  obtain ⟨ε, g, r, n, α, β, φ, e, hn0, hg, hα, hco, hφ, hd, hcov', hper, i₀, j₀, hi₀, hj₀, hij⟩ :=
    Chambers.exists_borderedGroup_of_normal hT x₀ (hX.isFibreClass.infinite x₀) hnorm hW
  obtain ⟨rfl, rfl, -⟩ := planar_of_borderedGroup hcp hX.isConnected hX.isManifold hg
    (fun i => (two_pos.trans_le (hα i)).ne') φ hφ hd hcov' e hper
  refine ⟨hT, r, n, α, β, φ, e, ?_, hα, hco, hφ, hd, hcov', hper, i₀, j₀, hi₀, hj₀, hij⟩
  by_contra hn2
  obtain rfl : n = 1 := by omega
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  refine hnb ?_
  rw [← hcov', show ⋃ i, range (φ i) = range (φ 0) from Subset.antisymm
    (iUnion_subset fun i => by rw [Subsingleton.elim i 0]) (subset_iUnion (fun i => range (φ i)) 0)]
  exact isConnected_range (φ 0).continuous

/-- **A torus of the frontier of a toral level is injective** on groups. -/
theorem injective_map_torus (hT : IsToralPiece X) {φ : C(Circle × Circle, X)} (hφ : IsEmbedding φ)
    (hr : Subtype.val '' range φ =
      connectedComponentIn (frontier X) (φ (1, 1) : EuclideanSpace ℝ (Fin 3))) :
    Function.Injective (FundamentalGroup.map φ (1, 1)) := by
  have hsub : frontier X ⊆ X := hX.polyhedron.isCompact.isClosed.frontier_subset
  have hy : ((φ (1, 1) : X) : EuclideanSpace ℝ (Fin 3)) ∈ frontier X :=
    connectedComponentIn_subset _ _ (hr.subset (mem_image_of_mem _ (mem_range_self _)))
  have hrange : range φ = connectedComponentIn (Canon.manifoldBoundary 3 X) (φ (1, 1)) := by
    refine Subtype.val_injective.image_injective ?_
    rw [hr, hX.manifoldBoundary_eq, image_connectedComponentIn_preimage hsub hy]
  let φ₀ : Circle × Circle ≃ₜ connectedComponentIn (Canon.manifoldBoundary 3 X) (φ (1, 1)) :=
    hφ.toHomeomorph.trans (Homeomorph.setCongr hrange)
  intro a b hab
  refine (FundamentalGroup.map_homeomorph_bijective φ₀ (1, 1)).1
    ((hT.isPi1Injective.connectedComponentIn (φ (1, 1))) _ ?_)
  rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
  exact hab

end IsSeifertLevel

/-- A member of a finite family of disjoint closed connected sets is a component of their union. -/
theorem eq_connectedComponentIn_of_iUnion {E ι : Type*} [TopologicalSpace E] [Finite ι]
    {s : ι → Set E} (hs : ∀ i, IsClosed (s i)) (hc : ∀ i, IsPreconnected (s i))
    (hd : Pairwise fun i k => Disjoint (s i) (s k)) (i : ι) {y : E} (hy : y ∈ s i) :
    s i = connectedComponentIn (⋃ k, s k) y := by
  refine Subset.antisymm ((hc i).subset_connectedComponentIn hy (subset_iUnion s i))
    fun z hz => by_contra fun hzi => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz)
  have hki : k ≠ i := fun e => hzi (e ▸ hk)
  obtain ⟨w, -, hw₁, hw₂⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := ⋃ k, s k) (x := y)) (s i)
    (⋃ k ∈ {k | k ≠ i}, s k) (hs i) ((toFinite _).isClosed_biUnion fun k _ => hs k)
    (fun w hw => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hw)
      by_cases h : l = i
      · exact .inl (h ▸ hl)
      · exact .inr (mem_biUnion h hl))
    ⟨y, mem_connectedComponentIn (mem_iUnion_of_mem i hy), hy⟩
    ⟨z, hz, mem_biUnion (show k ∈ {k | k ≠ i} from hki) hk⟩
  obtain ⟨l, hl, hwl⟩ := mem_iUnion₂.1 hw₂
  exact disjoint_left.1 (hd hl) hwl hw₁

/-- Over an annulus without cones every torus carries the group. -/
theorem surjective_map_of_annulus {Y : Type*} [TopologicalSpace Y] {x₀ : Y}
    {α : Fin 0 → ℕ} {β : Fin 0 → ℤ} {φ : C(Circle × Circle, Y)}
    (e : FundamentalGroup Y x₀ ≃* BorderedGroup true 0 2 α β) {j : Fin 2} (p : Path (φ (1, 1)) x₀)
    (hp : (FundamentalGroup.map φ (1, 1)).range.map
        (e.toMonoidHom.comp (fundamentalGroupMulEquivOfPath p).toMonoidHom) =
          peripheralSubgroup j) :
    Function.Surjective (FundamentalGroup.map φ (1, 1)) := fun v => by
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hp.ge
    (mem_peripheralSubgroup_of_annulus j (e (fundamentalGroupMulEquivOfPath p v)))
  exact ⟨u, (fundamentalGroupMulEquivOfPath p).injective (e.injective hu)⟩

/-- Over a planar base with two circles and no cones the group is commutative. -/
theorem commute_of_annulus {α : Fin 0 → ℕ} {β : Fin 0 → ℤ}
    (a b : BorderedGroup true 0 2 α β) : Commute a b :=
  commute_of_mem_peripheralSubgroup (mem_peripheralSubgroup_of_annulus 0 a)
    (mem_peripheralSubgroup_of_annulus 0 b)

/-- A commutative group over a planar base with two circles or more has two and no cones. -/
theorem eq_annulus_of_commute_of_two_le {r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} (hn : 2 ≤ n)
    (hα : ∀ i, 2 ≤ α i) (hcomm : ∀ a b : BorderedGroup true 0 n α β, Commute a b) :
    r = 0 ∧ n = 2 := by
  obtain ⟨-, -, h⟩ := eq_annulus_of_commute (by omega) hα (fun h => absurd h (by decide)) hcomm
    (a := periph ⟨0, by omega⟩) (b := fibre)
    fun m k hmk => periph_fibre_zpow_eq_one (fun i => (two_pos.trans_le (hα i)).ne') (.inl hn) hmk
  exact h

/-- **If every class of a torus extends to the group there are no cones.** -/
theorem no_cones_of_extension {r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} (hn : 2 ≤ n)
    (hα : ∀ i, 2 ≤ α i) (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) (j : Fin n)
    (hext : ∀ χ : (peripheralSubgroup j : Subgroup (BorderedGroup true 0 n α β)) →*
      Multiplicative ℤ, ∃ F : BorderedGroup true 0 n α β →* Multiplicative ℤ,
        ∀ v, F (Subtype.val v) = χ v) : r = 0 := by
  by_contra hr
  let i : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  let P : Subgroup (BorderedGroup true 0 n α β) := peripheralSubgroup j
  have hc : Commute (periph j : BorderedGroup true 0 n α β) fibre := commute_periph_fibre j
  let V : Multiplicative (ℤ × ℤ) →* P :=
    { toFun := fun v => ⟨periph j ^ v.toAdd.1 * fibre ^ v.toAdd.2,
        mem_peripheralSubgroup.2 ⟨_, _, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun u v => Subtype.ext (by
        show periph j ^ (u * v).toAdd.1 * fibre ^ (u * v).toAdd.2 = _
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add]
        exact ((hc.zpow_zpow v.toAdd.1 u.toAdd.2).symm.mul_mul_mul_comm _ _).symm) }
  have hV : Function.Bijective V := by
    refine ⟨(injective_iff_map_eq_one V).2 fun v hv => ?_, fun y => ?_⟩
    · obtain ⟨h1, h2⟩ := periph_fibre_zpow_eq_one (fun i => (two_pos.trans_le (hα i)).ne')
        (.inl hn) (congrArg Subtype.val hv)
      exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
    · obtain ⟨p, q, hpq⟩ := mem_peripheralSubgroup.1 y.2
      exact ⟨.ofAdd (p, q), Subtype.ext hpq⟩
  obtain ⟨F, hF⟩ := hext ((AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ)).comp
    (MulEquiv.ofBijective V hV).symm.toMonoidHom)
  have hfib : F fibre = .ofAdd 1 := by
    have hV01 : (V (.ofAdd (0, 1)) : BorderedGroup true 0 n α β) = fibre := by simp [V]
    rw [← hV01, hF]
    show AddMonoidHom.toMultiplicative (AddMonoidHom.snd ℤ ℤ)
      ((MulEquiv.ofBijective V hV).symm (MulEquiv.ofBijective V hV (.ofAdd (0, 1)))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  set c : BorderedGroup true 0 n α β :=
    PresentedGroup.of (some (cone (Fin.castAdd n i))) with hcdef
  have hcp : c ^ α i = fibre ^ (-β i) := by
    simpa [hcdef, liftWord, coneGen, PresentedGroup.of] using
      (cone_pow_eq (ε := true) (g := 0) (n := n) (α := α) (β := β) i)
  have h := congrArg (fun v => (F v).toAdd) hcp
  simp only [map_pow, map_zpow, hfib, toAdd_pow, toAdd_zpow, toAdd_ofAdd, nsmul_eq_mul,
    smul_eq_mul, mul_one] at h
  have hu := (hco i).isUnit_of_dvd' dvd_rfl ⟨-(F c).toAdd, by linarith⟩
  have := Int.isUnit_iff_natAbs_eq.1 hu
  have := hα i
  omega

end LowDimensionalTopology.Tower
