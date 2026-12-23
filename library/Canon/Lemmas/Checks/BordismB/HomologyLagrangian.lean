/-
Lagrangian subspaces of the first homology of a surface, carried through a bordism.
-/
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealSpan
import Canon.Lemmas.Manifold.RealCapClass

/-!
# Lagrangian subspaces in homology

The extended surfaces of the library carry a Lagrangian subspace of the first real cohomology, and
a bordism carries such subspaces from one end to the other through restrictions of classes.  The
sources work in the first homology, where a bordism `M` with the inclusions `f₋` and `f₊` of its
ends carries `L` forwards to `(f₊)⁻¹ (f₋ (L))`, and where a surface that bounds has the classes
which bound as Lagrangian subspace.  Poincaré duality identifies the two descriptions, the weight of
a composite of extended bordisms included.

## Main definitions

* `Checks.IsDuality S D`: `D` is Poincaré duality from the first real cohomology to the first real
  homology of the surface `S`; there is exactly one such map (`Checks.existsUnique_isDuality`).
* `Checks.homologyForm D β`: the intersection form on the first homology.

## Main results

* `Checks.map_pushLagrangian`, `Checks.map_pullLagrangian`: the subspaces carried through a bordism.
* `Checks.isLagrangianB_iff_map`: Lagrangian subspaces of cohomology and of homology.
* `Checks.isGluing_iff`: the composition of extended bordisms, with its weight.
* `Checks.isLagrangianB_ker`: the classes which bound form a Lagrangian subspace.
-/

open AlgebraicTopology CategoryTheory BordismB Module
open scoped Manifold ContDiff

noncomputable section

namespace Checks

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The first real homology of a space. -/
abbrev HomologyOne (X : Type) [TopologicalSpace X] : Type :=
  ((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).obj
    (TopCat.of X)

/-- The map on first real homology which a continuous map induces. -/
abbrev HomologyOne.map (f : C(X, Y)) : HomologyOne X →ₗ[ℝ] HomologyOne Y :=
  (((singularHomologyFunctor (ModuleCat.{0} ℝ) 1).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).map
    (TopCat.ofHom f)).hom

/-- Real homology classes are separated by cohomology classes. -/
theorem HomologyOne.ext {x y : HomologyOne X}
    (h : ∀ a, singularCohomologyB.kronecker ℝ X ℝ 1 a x =
      singularCohomologyB.kronecker ℝ X ℝ 1 a y) : x = y :=
  eq_of_forall_kronecker_eq fun _ => h _

/-- `D` is Poincaré duality on the surface `S`: the value of `a` on `D b` is that of `a ∪ b` on the
fundamental class. -/
def IsDuality (S : ClosedOrientedManifold 2)
    (D : singularCohomologyB ℝ S.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S.carrier) : Prop :=
  ∃ β, S.IsCupPairing (p := 1) (q := 1) ℝ β ∧
    ∀ a b, singularCohomologyB.kronecker ℝ S.carrier ℝ 1 a (D b) = β a b

/-- **Poincaré duality** exists and is unique on every closed oriented surface. -/
theorem existsUnique_isDuality (S : ClosedOrientedManifold 2) : ∃! D, IsDuality S D := by
  obtain ⟨β, hβ⟩ := FarTopology.ConformalBlocks.exists_isCupPairing_real_one S
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  let K : singularCohomologyB ℝ S.carrier ℝ 1 ≃ₗ[ℝ] Dual ℝ (HomologyOne S.carrier) :=
    LinearEquiv.ofBijective _ (singularCohomologyB.kronecker_bijective_of_field ℝ S.carrier ℝ 1)
  have : FiniteDimensional ℝ (Dual ℝ (HomologyOne S.carrier)) := K.finiteDimensional
  have : FiniteDimensional ℝ (HomologyOne S.carrier) := (finite_dual_iff ℝ).1 this
  let T : singularCohomologyB ℝ S.carrier ℝ 1 →ₗ[ℝ] HomologyOne S.carrier :=
    (evalEquiv ℝ (HomologyOne S.carrier)).symm.toLinearMap ∘ₗ K.symm.toLinearMap.dualMap ∘ₗ β.flip
  have hT : ∀ a b, singularCohomologyB.kronecker ℝ S.carrier ℝ 1 a (T b) = β a b := fun a b =>
    (apply_evalEquiv_symm_apply (R := ℝ) (M := HomologyOne S.carrier) (K a)
      (K.symm.toLinearMap.dualMap (β.flip b))).trans
        (congrArg (fun c => β c b) (K.symm_apply_apply a))
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun b hb =>
    hβ.nondegenerate.2 b fun a => by rw [← hT, hb, map_zero]
  have hdim : finrank ℝ (singularCohomologyB ℝ S.carrier ℝ 1) =
      finrank ℝ (HomologyOne S.carrier) := K.finrank_eq.trans Subspace.dual_finrank_eq
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq T hinj hdim, ⟨β, hβ, hT⟩, ?_⟩
  rintro D ⟨β', hβ', hD⟩
  refine LinearEquiv.ext fun b => HomologyOne.ext fun a => ?_
  rw [hD, hβ'.eq hβ]
  exact (hT a b).symm

section Bordism

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N)
  {DM : singularCohomologyB ℝ M.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne M.carrier}
  {DN : singularCohomologyB ℝ N.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne N.carrier}

/-- **Classes of the two ends which are homologous in a bordism** are the Poincaré duals of the
pairs of restrictions of one class of the bordism. -/
theorem map_inEnd_eq_map_outEnd_iff (hM : IsDuality M DM) (hN : IsDuality N DN)
    (a : singularCohomologyB ℝ M.carrier ℝ 1) (b : singularCohomologyB ℝ N.carrier ℝ 1) :
    HomologyOne.map W.inEnd (DM a) = HomologyOne.map W.outEnd (DN b) ↔
      ∃ c, singularCohomologyB.map ℝ ℝ 1 W.inEnd c = a ∧
        singularCohomologyB.map ℝ ℝ 1 W.outEnd c = b := by
  obtain ⟨βM, hβM, hDM⟩ := hM
  obtain ⟨βN, hβN, hDN⟩ := hN
  have hin : ∀ c, singularCohomologyB.kronecker ℝ W.carrier ℝ 1 c
      (HomologyOne.map W.inEnd (DM a)) = βM (singularCohomologyB.map ℝ ℝ 1 W.inEnd c) a :=
    fun c => (singularCohomologyB.kronecker_map ℝ W.inEnd c (DM a)).symm.trans (hDM _ a)
  have hout : ∀ c, singularCohomologyB.kronecker ℝ W.carrier ℝ 1 c
      (HomologyOne.map W.outEnd (DN b)) = βN (singularCohomologyB.map ℝ ℝ 1 W.outEnd c) b :=
    fun c => (singularCohomologyB.kronecker_map ℝ W.outEnd c (DN b)).symm.trans (hDN _ b)
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (W.isLagrangianB_range_map_ends hβM hβN).mem_of_forall_apply_eq_zero
      (a := (a, b)) (LinearMap.BilinForm.isAlt_diffForm hβM.isAlt hβN.isAlt) (by
        rintro _ ⟨c, rfl⟩
        have hc := (hin c).symm.trans ((congrArg _ h).trans (hout c))
        rw [← hβM.isAlt.neg_eq, ← hβN.isAlt.neg_eq, neg_inj] at hc
        exact (congrArg (- · + βN b _) hc).trans (neg_add_cancel _))
    exact ⟨c, congrArg Prod.fst hc, congrArg Prod.snd hc⟩
  · rintro ⟨c, rfl, rfl⟩
    refine HomologyOne.ext fun c' => ?_
    rw [hin, hout]
    exact (intersectionForm_map_outEnd (k := 1) W hβM hβN c' c).symm

/-- **The subspace carried forwards, in homology**: under Poincaré duality it is
`(f₊)⁻¹ (f₋ (L))`, for the maps `f₋` and `f₊` of the ends into the bordism. -/
theorem map_pushLagrangian (hM : IsDuality M DM) (hN : IsDuality N DN)
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)) :
    (W.pushLagrangian L).map DN.toLinearMap =
      ((L.map DM.toLinearMap).map (HomologyOne.map W.inEnd)).comap (HomologyOne.map W.outEnd) := by
  ext y
  obtain ⟨b, rfl⟩ := DN.surjective y
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hb⟩
    obtain rfl := DN.injective hb
    exact ⟨_, ⟨_, hc, rfl⟩, (map_inEnd_eq_map_outEnd_iff W hM hN _ _).2 ⟨c, rfl, rfl⟩⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
    obtain ⟨c, rfl, rfl⟩ := (map_inEnd_eq_map_outEnd_iff W hM hN _ _).1 h
    exact ⟨_, ⟨c, ha, rfl⟩, rfl⟩

/-- **The subspace carried back, in homology**: under Poincaré duality it is `(f₋)⁻¹ (f₊ (L))`. -/
theorem map_pullLagrangian (hM : IsDuality M DM) (hN : IsDuality N DN)
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    (W.pullLagrangian L).map DM.toLinearMap =
      ((L.map DN.toLinearMap).map (HomologyOne.map W.outEnd)).comap (HomologyOne.map W.inEnd) := by
  ext x
  obtain ⟨a, rfl⟩ := DM.surjective x
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, ha⟩
    obtain rfl := DM.injective ha
    exact ⟨_, ⟨_, hc, rfl⟩, ((map_inEnd_eq_map_outEnd_iff W hM hN _ _).2 ⟨c, rfl, rfl⟩).symm⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, h⟩
    obtain ⟨c, rfl, rfl⟩ := (map_inEnd_eq_map_outEnd_iff W hM hN _ _).1 h.symm
    exact ⟨_, ⟨c, hb, rfl⟩, rfl⟩

end Bordism

section Form

variable {S : ClosedOrientedManifold 2}
  {D : singularCohomologyB ℝ S.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S.carrier}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}

variable (D β) in
/-- The intersection form on the first homology of a surface. -/
def homologyForm : LinearMap.BilinForm ℝ (HomologyOne S.carrier) :=
  β.compl₁₂ D.symm.toLinearMap D.symm.toLinearMap

/-- The intersection number of two Poincaré duals is the value of the intersection form of the
cohomology. -/
theorem homologyForm_apply (a b : singularCohomologyB ℝ S.carrier ℝ 1) :
    homologyForm D β (D a) (D b) = β a b := by
  simp [homologyForm]

/-- **Lagrangian subspaces in homology**: under Poincaré duality the Lagrangian subspaces are those
for the intersection form on the first homology. -/
theorem isLagrangianB_iff_map (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) :
    S.IsLagrangianB L ↔ (homologyForm D β).IsLagrangianB (L.map D.toLinearMap) := by
  constructor
  · rintro ⟨β', hβ', hL⟩
    obtain rfl := hβ'.eq hβ
    exact hL.map_of_surjective homologyForm_apply D.surjective
  · intro h
    refine ⟨β, hβ, ?_⟩
    have h' := h.map_of_surjective (β := β) (r := D.symm.toLinearMap) (fun _ _ => rfl)
      D.symm.surjective
    rwa [← Submodule.map_comp, LinearEquiv.comp_coe, D.self_trans_symm,
      LinearEquiv.refl_toLinearMap, Submodule.map_id] at h'

end Form

section Gluing

variable {M N P : ExtendedSurface}
  {DM : singularCohomologyB ℝ M.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne M.surface.carrier}
  {DN : singularCohomologyB ℝ N.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne N.surface.carrier}
  {DP : singularCohomologyB ℝ P.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne P.surface.carrier}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1)}

/-- **Composition of extended bordisms, in homology**: the weight of a gluing is
`n₁ + n₂ - μ(M₁_*(L₋), L, M₂^*(L₊))` for the Maslov index of three Lagrangian subspaces of the first
homology of the middle surface. -/
theorem isGluing_iff (hM : IsDuality M.surface DM) (hN : IsDuality N.surface DN)
    (hP : IsDuality P.surface DP)
    (hβ : @ClosedOrientedManifold.IsCupPairing 1 1 N.surface ℝ _ β)
    (W₁ : ExtendedBordismB M N) (W₂ : ExtendedBordismB N P) (X : ExtendedBordismB M P)
    (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier) :
    W₁.IsGluing W₂ X j₁ j₂ ↔
      BordismB.IsGluing W₁.toBordismB W₂.toBordismB X.toBordismB j₁ j₂ ∧
        X.weight = W₁.weight + W₂.weight - (homologyForm DN β).maslovIndexB
          (((M.lagrangian.map DM.toLinearMap).map (HomologyOne.map W₁.toBordismB.inEnd)).comap
            (HomologyOne.map W₁.toBordismB.outEnd))
          (N.lagrangian.map DN.toLinearMap)
          (((P.lagrangian.map DP.toLinearMap).map (HomologyOne.map W₂.toBordismB.outEnd)).comap
            (HomologyOne.map W₂.toBordismB.inEnd)) := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ N.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (HomologyOne N.surface.carrier) := DN.finiteDimensional
  rw [← map_pushLagrangian _ hM hN, ← map_pullLagrangian _ hN hP,
    LinearMap.BilinForm.maslovIndexB_map (α := β) homologyForm_apply fun v hv => by
      rw [show v = 0 from DN.injective (hv.trans (map_zero _).symm)]
      exact zero_mem _]
  exact ⟨fun ⟨h, β', hβ', hw⟩ => ⟨h, by rwa [hβ'.eq hβ] at hw⟩, fun ⟨h, hw⟩ => ⟨h, β, hβ, hw⟩⟩

end Gluing

section Bounding

variable {M N : ClosedOrientedManifold 2} (W : BordismB M N)
  {DN : singularCohomologyB ℝ N.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne N.carrier}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ N.carrier ℝ 1)}

/-- The zero subspace is carried forwards to the classes which bound in the bordism. -/
theorem map_pushLagrangian_bot (hN : IsDuality N DN) :
    (W.pushLagrangian ⊥).map DN.toLinearMap = LinearMap.ker (HomologyOne.map W.outEnd) := by
  obtain ⟨DM, hM, -⟩ := existsUnique_isDuality M
  rw [map_pushLagrangian W hM hN, Submodule.map_bot, Submodule.map_bot]
  rfl

/-- **The Lagrangian subspace of a bounding manifold**: the classes of a closed surface which bound
in a 3-manifold with this boundary form a Lagrangian subspace of its first homology. -/
theorem isLagrangianB_ker [IsEmpty M.carrier] (hN : IsDuality N DN)
    (hβ : N.IsCupPairing (p := 1) (q := 1) ℝ β) :
    (homologyForm DN β).IsLagrangianB (LinearMap.ker (HomologyOne.map W.outEnd)) := by
  obtain ⟨βM, hβM, hM⟩ := M.isLagrangian_of_isEmpty ⊥
  rw [← map_pushLagrangian_bot W hN, ← isLagrangianB_iff_map hβ]
  exact ⟨β, hβ, W.isLagrangianB_pushLagrangian hβM hβ hM⟩

end Bounding

end Checks
