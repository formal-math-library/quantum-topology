/-
Residual finiteness of the groups of closed Seifert fibred manifolds.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.PlaneQuotient
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.SurfaceExtension
import Canon.Lemmas.Manifold3.SeifertFibred.ExistsNormalised
import Canon.Manifold3.SeifertInvariants.Proofs.FibreCover
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists

/-!
# Closed Seifert fibred manifolds have residually finite groups

Over a finite orbifold group the fibre spans a cyclic subgroup of finite index.  Otherwise the
cover by the plane times the circle gives an orientable surface group of finite index in the
orbifold group, whose preimage is a central extension by the fibre and so residually finite.

Route: the base is used only through the plane quotient by a torsion-free subgroup; no geometric
structure on the manifold enters.

## Main results

* `Group.residuallyFinite_zpowers`: cyclic groups.
* `Manifold3.SeifertFibration.residuallyFinite_fundamentalGroup`: the theorem.
-/

open Function Subgroup
open Canon.SurfaceWord (orientableWord)
open scoped Manifold ContDiff

/-- Cyclic groups are residually finite. -/
theorem Group.residuallyFinite_zpowers {G : Type*} [Group G] (h : G) :
    Group.ResiduallyFinite (zpowers h) := by
  by_cases hfin : IsOfFinOrder h
  · have : Finite (zpowers h) := hfin.finite_zpowers.to_subtype
    exact Group.residuallyFinite_iff_exists_finiteIndex.2 fun w hw =>
      ⟨⊥, inferInstance, by simpa using hw⟩
  refine NormalSurfaces.Conjugacy.residuallyFinite_of_separated fun w hw => ?_
  let f : Multiplicative ℤ ≃* zpowers h := MonoidHom.ofInjective
    (injective_zpow_iff_not_isOfFinOrder.2 hfin : Injective (zpowersHom G h))
      |>.trans (MulEquiv.subgroupCongr (range_zpowersHom h))
  let r : Multiplicative ℤ →* Multiplicative (ZMod ((f.symm w).toAdd.natAbs + 1)) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom _)
  refine ⟨_, inferInstance, inferInstance, r.comp f.symm.toMonoidHom, fun h1 => hw ?_⟩
  have h0 : ((f.symm w).toAdd : ZMod ((f.symm w).toAdd.natAbs + 1)) = 0 := by
    simpa [r] using congrArg Multiplicative.toAdd h1
  have h2 : (f.symm w).toAdd = 0 := by
    by_contra hne
    have := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0) hne
    omega
  exact f.symm.injective ((Multiplicative.toAdd.injective h2).trans (map_one _).symm)

namespace NormalSurfaces.SeifertClass

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- **Seifert groups over orbifold groups with surface subgroups of finite index** are residually
finite. -/
theorem residuallyFinite_seifertGroup [Infinite (OrbifoldGroup ε g α)] (hα : ∀ i, α i ≠ 0)
    (hord : ∀ i, orderOf (PresentedGroup.of (cone i) : OrbifoldGroup ε g α) = α i)
    (H : Subgroup (OrbifoldGroup ε g α)) [H.FiniteIndex] (hsign : ∀ q ∈ H, orbifoldSign ε g α q = 1)
    {m : ℕ} (e : H ≃* PresentedGroup {orientableWord m}) :
    Group.ResiduallyFinite (SeifertGroup ε g α β b) := by
  set τ := toOrbifold ε g α β b
  let p : H.comap τ →* PresentedGroup {orientableWord m} :=
    e.toMonoidHom.comp (τ.subgroupComap H)
  have hp : Surjective p :=
    e.surjective.comp (τ.subgroupComap_surjective_of_surjective H toOrbifold_surjective)
  have hm : m ≠ 0 := by
    rintro rfl
    have : Subsingleton (PresentedGroup {orientableWord 0}) :=
      (PresentedGroup.mk_surjective _).subsingleton
    have := e.toEquiv.subsingleton
    have : Finite H := inferInstance
    exact mul_ne_zero (Nat.card_pos (α := H)).ne' FiniteIndex.index_ne_zero
      (H.card_mul_index.trans Nat.card_eq_zero_of_infinite)
  have hhfib : PresentedGroup.of none ∈ H.comap τ := by
    rw [mem_comap, show τ (PresentedGroup.of none) = 1 from PresentedGroup.toGroup.of _]
    exact H.one_mem
  have : (H.comap τ).FiniteIndex := ⟨by
    rw [index_comap_of_surjective _ toOrbifold_surjective]
    exact FiniteIndex.index_ne_zero⟩
  have : Group.ResiduallyFinite (H.comap τ) := by
    refine Group.residuallyFinite_of_surjective_orientableWord hm p hp ⟨_, hhfib⟩ ?_ ?_ ?_
    · ext x
      rw [MonoidHom.mem_ker, mem_zpowers_iff]
      have hk := SetLike.ext_iff.1 (ker_toOrbifold (ε := ε) (g := g) (α := α) (β := β) (b := b))
        (x : SeifertGroup ε g α β b)
      rw [MonoidHom.mem_ker, mem_zpowers_iff] at hk
      simp only [p, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
        Subtype.ext_iff, OneMemClass.coe_one, coe_zpow]
      exact hk
    · intro x
      have := conj_fibre (x : SeifertGroup ε g α β b)
      rw [hsign _ x.2, Units.val_one, zpow_one, mul_inv_eq_iff_eq_mul] at this
      exact Subtype.ext this.symm
    · exact fun h => not_isOfFinOrder_fibre hα hord ((H.comap τ).subtype.isOfFinOrder h)
  exact Group.residuallyFinite_of_finiteIndex (H.comap τ)

end NormalSurfaces.SeifertClass

namespace Manifold3

open NormalSurfaces.SeifertClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [CompactSpace M] [ConnectedSpace M]

/-- **The group of a closed Seifert fibred manifold is residually finite.** -/
theorem SeifertFibration.residuallyFinite_fundamentalGroup
    (hor : Manifold.IsOrientableB (𝓡 3) M) (S : SeifertFibration M) (x : M) :
    Group.ResiduallyFinite (FundamentalGroup M x) := by
  have := S.t2Space
  obtain ⟨o⟩ := hor
  obtain ⟨I, ⟨hnorm, hinv⟩, -⟩ := S.existsUnique_normalised o
  obtain ⟨r, α, β, hpairs, ⟨P⟩⟩ :=
    NormalSurfaces.SeifertClass.exists_markedPresentation hinv
  have htwo := two_le_of_pairs hnorm hpairs
  have hcross := genus_ne_zero_of_hasInvariants hinv
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let e := P.presentation.trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (P.basePoint : M) x))
  suffices h : Group.ResiduallyFinite (SeifertGroup I.orientableBase I.genus α β I.b) by
    refine Group.residuallyFinite_iff_exists_finiteIndex.2 fun a ha => ?_
    obtain ⟨K, hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (e.symm a) (by simpa using ha)
    exact ⟨K.toSubgroup.comap e.symm.toMonoidHom, ⟨by
      rw [index_comap_of_surjective _ e.symm.surjective]
      exact FiniteIndex.index_ne_zero⟩, hK⟩
  rcases finite_or_exists_not_isOfFinOrder_orbifold htwo hcross with hfin | ⟨q, hq⟩
  · have : (zpowers (PresentedGroup.of none :
        SeifertGroup I.orientableBase I.genus α β I.b)).FiniteIndex := by
      rw [← ker_toOrbifold]
      exact ⟨by
        rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 toOrbifold_surjective, card_top]
        exact Nat.card_pos.ne'⟩
    have := Group.residuallyFinite_zpowers
      (PresentedGroup.of none : SeifertGroup I.orientableBase I.genus α β I.b)
    exact Group.residuallyFinite_of_finiteIndex (zpowers (PresentedGroup.of none :
      SeifertGroup I.orientableBase I.genus α β I.b))
  have : Infinite (OrbifoldGroup I.orientableBase I.genus α) :=
    not_finite_iff_infinite.1 fun _ => hq (isOfFinOrder_of_finite q)
  have hsphere : I.orientableBase = true → I.genus = 0 → 3 ≤ r := by
    intro h1 h2
    by_contra hr
    have : Finite (OrbifoldGroup I.orientableBase I.genus α) := by
      rw [h1, h2]
      exact finite_orbifold_sphere htwo (by omega) fun h => absurd h (by omega)
    exact not_finite (OrbifoldGroup I.orientableBase I.genus α)
  have hord := orderOf_orbifold_cone htwo hcross hsphere
  have hα : ∀ i, α i ≠ 0 := fun i => by have := htwo i; omega
  obtain ⟨Γ, -, hΓ, htf, hsign⟩ := exists_torsionFree_finiteIndex htwo hcross hsphere
  obtain ⟨C, -⟩ := exists_fibreCover P hα hord
  obtain ⟨H, hH, hHi, m, ⟨f⟩⟩ := C.exists_finiteIndex_mulEquiv_orientableWord Γ htf
  exact residuallyFinite_seifertGroup hα hord H (fun q hq => hsign q (hH hq)) f

end Manifold3
