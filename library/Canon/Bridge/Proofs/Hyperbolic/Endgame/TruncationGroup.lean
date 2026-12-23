import Canon.Bridge.Proofs.Hyperbolic.Endgame.Retraction
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.Hyperbolic.Endgame.Tori
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationInterior

/-!
# The fundamental group of a horoball truncation

The inclusion of a horoball truncation in its orbit space is an isomorphism of fundamental
groups: a retraction gives injectivity and the homotopy of the interior onto the orbit space gives
surjectivity.  The tori are `π₁`-injective and their groups are the conjugates of the groups of
translations at the cusps.

Route: lift to the universal cover of the truncation and compare with the horospheres.

## Main results

* `Canon.IsHoroballTruncationBy.exists_peripheralMulEquiv`: the isomorphism and the tori.
-/

noncomputable section

open Set Topology Function
open scoped MatrixGroups unitInterval

namespace Canon.IsHoroballTruncationBy

open Canon.UpperHalfSpace3

variable {M : Type} [TopologicalSpace M] {n : ℕ}
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : Fin n → SL(2, ℂ)} {h : Fin n → ℝ}
  {a b : Fin n → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}
  {e : Fin n → Torus → M} (H : IsHoroballTruncationBy Γ g h a b j e)

include H in
/-- The projection to the orbit space is a quotient covering map. -/
theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap H.proj Γ := by
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 H.isUniformizingGroup.eq_one_of_smul_eq
  have := H.isUniformizingGroup.properlyDiscontinuous
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

include H in
/-- The truncation is path connected. -/
theorem pathConnectedSpace_truncation : PathConnectedSpace M := by
  obtain ⟨r, hr⟩ := H.exists_leftInverse
  exact Function.Surjective.pathConnectedSpace (f := fun x => r (H.proj x))
    (fun x => (H.proj_surjective (j x)).imp fun y hy => (congrArg r hy).trans (hr x))
    (r.continuous.comp H.continuous_proj)

include H in
/-- The translations of a cusp generate the group of all of them. -/
theorem translation_eq_zpow_mul_zpow (i : Fin n) (m k : ℤ) :
    H.translation i m k = H.translation i 1 0 ^ m * H.translation i 0 1 ^ k := by
  let f : Multiplicative (ℤ × ℤ) →* Γ := MonoidHom.mk'
    (fun x => H.translation i x.toAdd.1 x.toAdd.2) fun x y => (H.translation_mul i _ _ _ _).symm
  have h1 : H.translation i m k = f (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ m *
      Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ k) := by
    rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    simp [f]
  rw [h1, map_mul, map_zpow, map_zpow]
  rfl

include H in
/-- Only the zero vector gives the trivial translation. -/
theorem translation_eq_one {i : Fin n} {m k : ℤ} (h1 : H.translation i m k = 1) :
    m = 0 ∧ k = 0 := by
  have h2 := congrArg (fun γ : Γ => γ • H.spherePoint i 0) h1
  simp only [H.translation_spherePoint, one_smul, zero_add] at h2
  have h3 := smul_left_cancel _ h2
  have h4 := (H.existsUnique_coordinates i 0).unique
    (y₁ := ((m : ℝ), (k : ℝ))) (y₂ := (0 : ℝ × ℝ))
    (by have h5 := congrArg UpperHalfSpace3.base h3; simpa using h5.symm) (by simp)
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h4
  exact h4

include H in
/-- The holonomy of the inclusion at a suitable base point is bijective. -/
theorem exists_bijective_holonomy :
    ∃ (y : M) (q₀ : UpperHalfSpace3) (hq₀ : H.proj q₀ = j y),
      Bijective ((H.isQuotientCoveringMap_proj.fundamentalGroupToMulOpposite (x := j y)
        ⟨q₀, hq₀⟩).comp (FundamentalGroup.map ⟨j, H.isEmbedding.continuous⟩ y)) := by
  have hU := H.isUniformizingGroup
  have := hU.properlyDiscontinuous
  have := H.compactSpace
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have := H.isEmbedding.t2Space
  have hcov := H.isQuotientCoveringMap_proj
  have cov := hcov.isCoveringMap
  have := hcov.toContinuousConstSMul
  have : LocallyPathConnectedSpace UpperHalfSpace3 :=
    isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  -- a base point in the interior and the homotopy to the inclusion
  obtain ⟨φ, ⟨F⟩⟩ := H.exists_interior_homeomorph
  let y' : manifoldInterior 3 M := φ.symm (H.proj default)
  let y : M := (y' : M)
  let η : C(I, UpperHalfSpace3) := cov.liftPath ⟨fun t => F (t, y'), by fun_prop⟩ default (by
    show F (0, y') = H.proj default
    rw [F.apply_zero]
    exact φ.apply_symm_apply _)
  have hη : ∀ t, H.proj (η t) = F (t, y') := fun t => congrFun (cov.liftPath_lifts ..) t
  have hη0 : η 0 = default := cov.liftPath_zero ..
  let q₀ : UpperHalfSpace3 := η 1
  have hq₀ : H.proj q₀ = j y := (hη 1).trans (F.apply_one y')
  let jc : C(M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) := ⟨j, H.isEmbedding.continuous⟩
  let β : FundamentalGroup M y →* Γᵐᵒᵖ :=
    (hcov.fundamentalGroupToMulOpposite (x := j y) ⟨q₀, hq₀⟩).comp (FundamentalGroup.map jc y)
  have hβmk : ∀ (l : Path y y) (γ : Γ) (L : Path q₀ (γ • q₀)),
      (∀ t, H.proj (L t) = j (l t)) →
      β (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = MulOpposite.op γ := by
    intro l γ L hL
    show hcov.fundamentalGroupToMulOpposite (x := j y) ⟨q₀, hq₀⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map jc.continuous))) = _
    rw [hcov.fundamentalGroupToMulOpposite_apply_eq_Iff, MulOpposite.unop_op]
    exact (congrArg Subtype.val
      (Hyperbolic.monodromy_eq_of_lift cov (l.map jc.continuous) L hL)).symm
  have : SimplyConnectedSpace UpperHalfSpace3 := by infer_instance
  have hβ : Bijective β := by
    constructor
    · obtain ⟨r, hr⟩ := H.exists_leftInverse
      refine (hcov.fundamentalGroupToMulOpposite_injective _).comp fun δ δ' hδ => ?_
      induction δ using Quotient.inductionOn with | _ l =>
      induction δ' using Quotient.inductionOn with | _ l' =>
      have e1 : ∀ l : Path y y, Path.Homotopic.Quotient.mk l =
          (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk (l.map jc.continuous)) r).cast
            (hr y).symm (hr y).symm := fun l => by
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        congr 1
        exact Path.ext (funext fun t => (hr (l t)).symm)
      show Path.Homotopic.Quotient.mk l = Path.Homotopic.Quotient.mk l'
      rw [e1 l, e1 l']
      exact congrArg (fun q => Path.Homotopic.Quotient.cast
        (Path.Homotopic.Quotient.map q r) (hr y).symm (hr y).symm) hδ
    · intro γ'
      set γ := γ'.unop with hγ
      obtain ⟨d⟩ := PathConnectedSpace.joined (default : UpperHalfSpace3) (γ • default)
      have hφy : φ y' = H.proj default := φ.apply_symm_apply _
      have hd0 : φ.symm (H.proj (d 0)) = y' := by rw [d.source]
      have hd1 : φ.symm (H.proj (d 1)) = y' := by
        rw [d.target, hcov.map_smul]
      let G : C(I × I, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
        ⟨fun x => F (x.1, φ.symm (H.proj (d x.2))),
          (map_continuous F).comp (continuous_fst.prodMk (φ.symm.continuous.comp
            (H.continuous_proj.comp (d.continuous.comp continuous_snd))))⟩
      have hG : ∀ s, G (0, s) = H.proj (d s) := fun s =>
        (F.apply_zero _).trans (φ.apply_symm_apply _)
      set L := cov.liftHomotopy G d.toContinuousMap hG
      have hL : ∀ t s, H.proj (L (t, s)) = G (t, s) := fun t s =>
        congrFun (cov.liftHomotopy_lifts G d.toContinuousMap hG) (t, s)
      have hL0 : ∀ s, L (0, s) = d s := cov.liftHomotopy_zero G d.toContinuousMap hG
      have hleft : (fun t => L (t, 0)) = η := cov.eq_of_comp_eq (by fun_prop) η.continuous
        (funext fun t => by
          show H.proj (L (t, 0)) = H.proj (η t)
          rw [hL, hη]; show F (t, _) = _; rw [hd0]) 0 (by rw [hL0, hη0, d.source])
      have hright : (fun t => L (t, 1)) = fun t => γ • η t := cov.eq_of_comp_eq (by fun_prop)
        ((continuous_const_smul γ).comp η.continuous) (funext fun t => by
          show H.proj (L (t, 1)) = H.proj (γ • η t)
          rw [hL, hcov.map_smul, hη]; show F (t, _) = _; rw [hd1]) 0
        (by rw [hL0, hη0, d.target])
      let l : Path y y :=
        { toFun := fun s => (φ.symm (H.proj (d s)) : M)
          continuous_toFun := continuous_subtype_val.comp
            (φ.symm.continuous.comp (H.continuous_proj.comp d.continuous))
          source' := congrArg Subtype.val hd0
          target' := congrArg Subtype.val hd1 }
      let L₁ : Path q₀ (γ • q₀) :=
        { toFun := fun s => L (1, s)
          continuous_toFun := by fun_prop
          source' := congrFun hleft 1
          target' := congrFun hright 1 }
      exact ⟨_, hβmk l γ L₁ fun s => (hL 1 s).trans (F.apply_one _)⟩
  exact ⟨y, q₀, hq₀, hβ⟩

include H in
/-- **The group of a truncation and its tori.** -/
theorem exists_peripheralMulEquiv :
    Manifold3.IsPi1Injective (TopManifold.boundary 3 M) ∧
    ∃ (y : M) (ψ : FundamentalGroup M y ≃* Γ),
      (∀ c : TopManifold.boundary 3 M, ∃ (i : Fin n) (γ : Path (c : M) y) (δ : Γ),
        (FundamentalGroup.peripheralSubgroupB _ c γ).map ψ.toMonoidHom =
          (Subgroup.closure {H.translation i 0 1, H.translation i 1 0}).map
            (MulAut.conj δ).toMonoidHom) ∧
      ∀ i : Fin n, ∃ (c : TopManifold.boundary 3 M) (γ : Path (c : M) y) (δ : Γ),
        (FundamentalGroup.peripheralSubgroupB _ c γ).map ψ.toMonoidHom =
          (Subgroup.closure {H.translation i 0 1, H.translation i 1 0}).map
            (MulAut.conj δ).toMonoidHom := by
  have hU := H.isUniformizingGroup
  have := hU.properlyDiscontinuous
  have := H.compactSpace
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have := H.isEmbedding.t2Space
  have hcov := H.isQuotientCoveringMap_proj
  have cov := hcov.isCoveringMap
  have := hcov.toContinuousConstSMul
  have : LocallyPathConnectedSpace UpperHalfSpace3 :=
    isOpenEmbedding_toEuclidean.locallyPathConnectedSpace
  obtain ⟨η₀, E₀, hE₀⟩ := H.exists_cuspEnds
  obtain ⟨hman, -, hbd⟩ := H.isManifold_and_manifoldInterior_eq hE₀
  have hM : TopManifold.IsTopologicalManifold 3 M := .ofOther hman
  have := H.pathConnectedSpace_truncation
  have := hM.locallyPathConnectedSpace
  obtain ⟨y, q₀, hq₀, hβ⟩ := H.exists_bijective_holonomy
  let jc : C(M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) := ⟨j, H.isEmbedding.continuous⟩
  let β : FundamentalGroup M y →* Γᵐᵒᵖ :=
    (hcov.fundamentalGroupToMulOpposite (x := j y) ⟨q₀, hq₀⟩).comp (FundamentalGroup.map jc y)
  have hβmk : ∀ (l : Path y y) (γ : Γ) (L : Path q₀ (γ • q₀)),
      (∀ t, H.proj (L t) = j (l t)) →
      β (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = MulOpposite.op γ := by
    intro l γ L hL
    show hcov.fundamentalGroupToMulOpposite (x := j y) ⟨q₀, hq₀⟩
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map jc.continuous))) = _
    rw [hcov.fundamentalGroupToMulOpposite_apply_eq_Iff, MulOpposite.unop_op]
    exact (congrArg Subtype.val
      (Hyperbolic.monodromy_eq_of_lift cov (l.map jc.continuous) L hL)).symm
  let ψ : FundamentalGroup M y ≃* Γ :=
    (MulEquiv.ofBijective β hβ).trans (MulEquiv.inv' Γ).symm
  have hψ : ∀ δ, ψ δ = (β δ).unop⁻¹ := fun _ => rfl
  -- the universal covering of the truncation and its map to hyperbolic space
  obtain ⟨E, _, _, p, hp, e₀, he₀⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Γ) (x₀ := y)
      ((MulEquiv.inv' Γ).toMonoidHom.comp ψ.toMonoidHom) hM.semilocallySimplyConnected
  have : SimplyConnectedSpace E := hp.simplyConnectedSpace_of_bijective e₀ (by
    rw [he₀]; exact (MulEquiv.inv' Γ).bijective.comp ψ.bijective)
  have : LocallyPathConnectedSpace E :=
    hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  have heβ : ∀ δ, hp.fundamentalGroupToMulOpposite e₀ δ = β δ := fun δ => by
    rw [he₀]; simp [hψ]
  obtain ⟨J, ⟨hJ0, hJ⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (jc.comp ⟨p, hp.continuous⟩) (e₀ : E) q₀ (hq₀.trans (congrArg j e₀.2.symm))
  have hJp : ∀ z, H.proj (J z) = j (p z) := congrFun hJ
  have hJG : ∀ (γ : Γ) z, J (γ • z) = γ • J z := by
    intro γ
    have := hp.toContinuousConstSMul
    obtain ⟨Γ₀⟩ := PathConnectedSpace.joined (e₀ : E) (γ • (e₀ : E))
    let l : Path y y := (Γ₀.map hp.continuous).cast (mem_preimage.1 e₀.2).symm
      (show p (γ • (e₀ : E)) = y from (hp.map_smul γ).trans e₀.2).symm
    have h1 : hp.fundamentalGroupToMulOpposite e₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = MulOpposite.op γ := by
      rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff, MulOpposite.unop_op]
      exact (congrArg Subtype.val
        (Hyperbolic.monodromy_eq_of_lift hp.isCoveringMap l Γ₀ fun _ => rfl)).symm
    rw [heβ] at h1
    obtain ⟨γ', hγ'⟩ := (H.proj_eq_proj (p := J (γ • (e₀ : E))) (q := q₀)).1 (by
      rw [hJp, hp.map_smul, hq₀]; exact congrArg j e₀.2)
    have h2 := hβmk l γ' ((Γ₀.map J.continuous).cast hJ0.symm hγ') fun t => hJp _
    rw [h1, MulOpposite.op_inj] at h2
    subst h2
    exact congrFun (cov.eq_of_comp_eq (g₁ := fun z => J (γ • z)) (g₂ := fun z => γ • J z)
      (J.continuous.comp (continuous_const_smul γ)) ((continuous_const_smul γ).comp J.continuous)
      (funext fun z => by
        show H.proj (J (γ • z)) = H.proj (γ • J z)
        rw [hJp, hcov.map_smul, hJp, hp.map_smul]) (e₀ : E) (by rw [hJ0, hγ']))
  -- the tori
  have hbd' : ⋃ i, range (e i) = TopManifold.boundary 3 M := hbd.trans hM.boundary_eq_other.symm
  let f : Fin n × (Circle × Circle) → TopManifold.boundary 3 M := fun x =>
    ⟨e x.1 x.2, hbd' ▸ mem_iUnion.2 ⟨x.1, x.2, rfl⟩⟩
  have hf : Bijective f := by
    constructor
    · intro x x' hx
      have h1 := H.isEmbedding_torus.injective (a₁ := ⟨x.1, x.2⟩) (a₂ := ⟨x'.1, x'.2⟩)
        (congrArg Subtype.val hx)
      exact Prod.ext (congrArg Sigma.fst h1) (congrArg (fun s : (_ : Fin n) × Torus => s.2) h1)
    · rintro ⟨c, hc⟩
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 (hbd'.symm ▸ hc)
      exact ⟨(i, z), rfl⟩
  have hfc : Continuous f := by
    refine Continuous.subtype_mk (continuous_prod_of_discrete_left.2 fun i => ?_) _
    exact H.isEmbedding_torus.continuous.comp (continuous_sigmaMk (i := i))
  let T : Fin n × (Circle × Circle) ≃ₜ TopManifold.boundary 3 M :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hfc
  have hT : ∀ i z, (T (i, z) : M) = e i z := fun _ _ => rfl
  obtain ⟨k, hk, hk0, -, -⟩ := TopManifold.exists_boundaryCollar hM
  obtain ⟨κ, α, hκ, hκα, -, hgrp⟩ := Hyperbolic.exists_collarLift hp T k hk.injective hk0 e₀
  have hc : ∀ i, ∃ c : Γ, ∀ v, J (κ i (v, 0)) = c • H.spherePoint i v := fun i => by
    have hpv : ∀ v, H.proj (J (κ i (v, 0))) = H.proj (H.spherePoint i v) := fun v => by
      rw [hJp, hκ, hk0, hT]
      exact H.apply_spherePoint i v
    obtain ⟨c, hc⟩ := H.proj_eq_proj.1 (hpv 0)
    exact ⟨c, fun v => congrFun (cov.eq_of_comp_eq (g₁ := fun v => J (κ i (v, 0)))
      (g₂ := fun v => c • H.spherePoint i v) (by fun_prop)
      ((continuous_const_smul c).comp (H.continuous_spherePoint i))
      (funext fun v => by
        show H.proj (J (κ i (v, 0))) = H.proj (c • H.spherePoint i v)
        rw [hpv, hcov.map_smul]) 0 hc.symm) v⟩
  choose c hc using hc
  have hα : ∀ i (m : ℤ × ℤ), α i (Multiplicative.ofAdd m) =
      c i * H.translation i m.1 m.2 * (c i)⁻¹ := fun i m => by
    refine hU.eq_of_smul_eq (p := c i • H.spherePoint i 0) ?_
    rw [← hc, ← hJG, ← hκα, hc, hc, mul_smul, mul_smul, inv_smul_smul, H.translation_spherePoint]
  refine ⟨Hyperbolic.isPi1Injective_of_collarLift hp T k hk0 κ α (fun i => ?_) hκ hκα, y, ψ, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro m hm
    rw [show m = Multiplicative.ofAdd m.toAdd from rfl, hα, mul_inv_eq_one, mul_eq_left] at hm
    exact Multiplicative.toAdd.injective
      (Prod.ext (H.translation_eq_one hm).1 (H.translation_eq_one hm).2)
  have hrange : ∀ i, (α i).range =
      (Subgroup.closure {H.translation i 0 1, H.translation i 1 0}).map
        (MulAut.conj (c i)).toMonoidHom := fun i => by
    apply le_antisymm
    · rintro _ ⟨m, rfl⟩
      refine ⟨H.translation i m.toAdd.1 m.toAdd.2, ?_, (hα i m.toAdd).symm⟩
      rw [SetLike.mem_coe, H.translation_eq_zpow_mul_zpow i m.toAdd.1 m.toAdd.2]
      exact Subgroup.mul_mem _
        (Subgroup.zpow_mem _ (Subgroup.subset_closure
          (mem_insert_of_mem (H.translation i 0 1) (mem_singleton _))) _)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure
          (mem_insert (H.translation i 0 1) {H.translation i 1 0})) _)
    · rw [MonoidHom.map_closure, Subgroup.closure_le, image_pair]
      rintro _ (rfl | rfl)
      · exact ⟨Multiplicative.ofAdd (0, 1), hα i _⟩
      · exact ⟨Multiplicative.ofAdd (1, 0), hα i _⟩
  choose γ hγ using hgrp
  have hper : ∀ i, (FundamentalGroup.peripheralSubgroupB _ (T (i, SmoothEulerStructure.torusExp 0)) (γ i)).map
      ψ.toMonoidHom = (Subgroup.closure {H.translation i 0 1, H.translation i 1 0}).map
        (MulAut.conj (c i)).toMonoidHom := fun i => by
    rw [← hrange]
    ext x
    rw [hγ i x]
    constructor
    · rintro ⟨δ, hδ, rfl⟩
      refine ⟨δ⁻¹, inv_mem hδ, ?_⟩
      rw [heβ, map_inv, MulOpposite.unop_inv]
      exact (hψ δ).symm
    · rintro ⟨δ, hδ, rfl⟩
      refine ⟨δ⁻¹, inv_mem hδ, ?_⟩
      show ψ δ⁻¹ = _
      rw [hψ, heβ, map_inv, MulOpposite.unop_inv, inv_inv]
  refine ⟨fun x => ?_, fun i => ⟨_, γ i, c i, hper i⟩⟩
  set i := (T.symm x).1
  obtain ⟨η'⟩ : Joined x (T (i, SmoothEulerStructure.torusExp 0)) := by
    have h1 := (PathConnectedSpace.joined (T.symm x).2 (SmoothEulerStructure.torusExp 0)).map
      (f := fun z => T (i, z)) (by fun_prop)
    rwa [T.apply_symm_apply] at h1
  refine ⟨i, (η'.map continuous_subtype_val).trans (γ i), c i, ?_⟩
  rw [FundamentalGroup.peripheralSubgroup_path_in]
  exact hper i

end Canon.IsHoroballTruncationBy

end
