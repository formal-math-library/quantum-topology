/-
The slopes of the boundary torus of a Seifert fibred piece.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.FillingGroup
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Manifold3.TorusDecomposition.Proofs.SlopeFibre

/-!
# Slopes of the boundary torus of a Seifert fibred piece

The classes of the curves of a torus of a space form the image of a homomorphism of `ℤ × ℤ`.  For
the boundary torus of a toral piece it is injective, a fibre of a Seifert fibration is the class
of a primitive vector, and a filling kills the class of its slope and no more.

## Main results

* `Manifold3.CyclicSurgery.torusClassHom`: the classes of the curves of a torus.
* `Manifold3.CyclicSurgery.exists_fibreVector`: the class of the fibre.
* `Manifold3.CyclicSurgery.exists_fillingHom`: the group of a filling.
-/

open Set Topology unitInterval
open scoped Manifold
open FundamentalGroup (map mapOfEq fromPath torusEquiv)
open Path.Homotopic.Quotient renaming mk → qmk
open NormalSurfaces.TorusUniqueness (IsToralPiece exists_torus_fibres)
open NormalSurfaces.TorusFamily (IsOrbitClass exists_fibreModel)
open NormalSurfaces.SeifertClass (mapOfEq_mapOfEq mapOfEq_congr mapOfEq_rfl
  mapOfEq_positiveGenerator_of_injective)

noncomputable section

namespace Manifold3.CyclicSurgery

variable {X : Type} [TopologicalSpace X]

/-- The classes of the curves of a torus, at the image of the base point. -/
def torusClassHom (τ : C(Circle × Circle, X)) :
    Multiplicative (ℤ × ℤ) →* FundamentalGroup X (τ (1, 1)) :=
  (map τ (1, 1)).comp ((torusEquiv (1 : Circle) 1).symm.toMonoidHom.comp
    (MulEquiv.prodMultiplicative ℤ ℤ).toMonoidHom)

theorem torusClassHom_apply (τ : C(Circle × Circle, X))
    (P : FundamentalGroup (Circle × Circle) (1, 1)) :
    torusClassHom τ (Multiplicative.ofAdd ((torusEquiv (1 : Circle) 1 P).1.toAdd,
      (torusEquiv (1 : Circle) 1 P).2.toAdd)) = map τ (1, 1) P := by
  show map τ (1, 1) ((torusEquiv (1 : Circle) 1).symm _) = _
  exact congrArg _ ((torusEquiv (1 : Circle) 1).symm_apply_apply P)

/-- A loop in the torus has the class of a vector. -/
theorem exists_torusClassHom_eq {τ : C(Circle × Circle, X)} (hτ : IsEmbedding τ)
    (η : Path (τ (1, 1)) (τ (1, 1))) (hη : ∀ t, η t ∈ range τ) :
    ∃ v : ℤ × ℤ, torusClassHom τ (Multiplicative.ofAdd v) = fromPath (qmk η) := by
  let e := hτ.toHomeomorph
  have hmem : ∀ t, e.symm ⟨η t, hη t⟩ = (1, 1) ↔ η t = τ (1, 1) := fun t => by
    rw [e.symm_apply_eq]
    exact Subtype.ext_iff
  let η' : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
    { toFun := fun t => e.symm ⟨η t, hη t⟩
      continuous_toFun := e.symm.continuous.comp (η.continuous.subtype_mk hη)
      source' := (hmem 0).2 η.source
      target' := (hmem 1).2 η.target }
  refine ⟨_, (torusClassHom_apply τ (fromPath (qmk η'))).trans ?_⟩
  refine congrArg (fun p => fromPath (qmk p)) (Path.ext (funext fun t => ?_))
  exact congrArg Subtype.val (e.apply_symm_apply ⟨η t, hη t⟩)

/-- The curves of the boundary torus of a toral piece have distinct classes. -/
theorem torusClassHom_injective (hX : IsToralPiece X) {τ : C(Circle × Circle, X)}
    (hτ : IsEmbedding τ) (hbd : Canon.manifoldBoundary 3 X = range τ) :
    Function.Injective (torusClassHom τ) := by
  let e : Circle × Circle ≃ₜ Canon.manifoldBoundary 3 X :=
    hτ.toHomeomorph.trans (Homeomorph.setCongr hbd.symm)
  have he : ∀ P, map τ (1, 1) P =
      map (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) (e (1, 1))
        (map (e : C(Circle × Circle, Canon.manifoldBoundary 3 X)) (1, 1) P) :=
    fun P => FundamentalGroup.map_comp_apply
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X))
      (e : C(Circle × Circle, Canon.manifoldBoundary 3 X)) _ P
  intro a b hab
  have h1 : map τ (1, 1) _ = map τ (1, 1) _ := hab
  rw [he, he] at h1
  exact (MulEquiv.prodMultiplicative ℤ ℤ).injective ((torusEquiv (1 : Circle) 1).symm.injective
    ((FundamentalGroup.map_homeomorph_bijective e _).1 (hX.isPi1Injective _ h1)))

/-- **The class of the fibre.** A primitive vector has the class of a loop in the fibre of the
base point, and an orbit class is a power of it. -/
theorem exists_fibreVector (hX : IsToralPiece X) (S : SeifertFibration X)
    {τ : C(Circle × Circle, X)} (hτ : IsEmbedding τ)
    (hbd : Canon.manifoldBoundary 3 X = range τ) :
    ∃ v : ℤ × ℤ, IsCoprime v.1 v.2 ∧
      (∃ l : Path (τ (1, 1)) (τ (1, 1)), (∀ t, S.fibreMk (l t) = S.fibreMk (τ (1, 1))) ∧
        fromPath (qmk l) = torusClassHom τ (Multiplicative.ofAdd v)) ∧
      ∃ o : FundamentalGroup X (τ (1, 1)), IsOrbitClass S o ∧
        o ∈ Subgroup.zpowers (torusClassHom τ (Multiplicative.ofAdd v)) := by
  have hx₀ : τ (1, 1) ∈ Canon.manifoldBoundary 3 X := hbd.symm ▸ mem_range_self _
  obtain ⟨h, hh, hsat, -⟩ := exists_torus_fibres hX S hx₀
  have hcc : connectedComponentIn (Canon.manifoldBoundary 3 X) (τ (1, 1)) = range τ := by
    rw [hbd]
    exact (isPreconnected_range τ.continuous).connectedComponentIn (mem_range_self _)
  let k : Circle × Circle ≃ₜ Circle × Circle :=
    h.trans ((Homeomorph.setCongr hcc).trans hτ.toHomeomorph.symm)
  have hk : ∀ a, τ (k a) = (h a : X) := fun a =>
    congrArg Subtype.val (hτ.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hcc (h a)))
  set a₀ := k.symm (1, 1) with ha₀
  have hha₀ : (h a₀ : X) = τ (1, 1) := by rw [← hk, k.apply_symm_apply]
  let gT : C(Circle, Circle × Circle) := ⟨fun u => k (a₀.1, a₀.2 * u), by fun_prop⟩
  have hgT : gT 1 = (1, 1) := by
    show k (a₀.1, a₀.2 * 1) = _
    rw [mul_one]
    exact k.apply_symm_apply _
  have hg : τ.comp gT 1 = τ (1, 1) := congrArg τ hgT
  set P := mapOfEq gT hgT (Circle.positiveGenerator 1)
  refine ⟨((torusEquiv (1 : Circle) 1 P).1.toAdd, (torusEquiv (1 : Circle) 1 P).2.toAdd), ?_, ?_⟩
  · -- the second coordinate of the fibre takes the class to a generator
    let w : C(Circle × Circle, Circle) := ContinuousMap.snd.comp ⟨k.symm, k.symm.continuous⟩
    let ψ : Multiplicative ℤ × Multiplicative ℤ →* Multiplicative ℤ :=
      ((Circle.fundamentalGroupEquiv _).toMonoidHom.comp (mapOfEq w (rfl : w (1, 1) = w (1, 1)))).comp
        (torusEquiv (1 : Circle) 1).symm.toMonoidHom
    have hψ : IsUnit (ψ (torusEquiv (1 : Circle) 1 P)).toAdd := by
      show IsUnit (Circle.fundamentalGroupEquiv (w (1, 1)) (mapOfEq w rfl
        ((torusEquiv (1 : Circle) 1).symm (torusEquiv (1 : Circle) 1 P)))).toAdd
      rw [MulEquiv.symm_apply_apply, mapOfEq_mapOfEq w gT hgT rfl]
      have hi : Function.Injective (w.comp gT) := fun u u' huu => by
        refine mul_left_cancel (a := a₀.2) ?_
        simpa [w, gT] using huu
      rcases mapOfEq_positiveGenerator_of_injective (w.comp gT) hi
        ((congrArg w hgT).trans rfl) with e | e <;>
      · rw [e]
        simp [Circle.fundamentalGroupEquiv_positiveGenerator]
    have hlin : ∀ q : Multiplicative ℤ × Multiplicative ℤ, (ψ q).toAdd =
        q.1.toAdd * (ψ (Multiplicative.ofAdd 1, 1)).toAdd +
          q.2.toAdd * (ψ (1, Multiplicative.ofAdd 1)).toAdd := fun q => by
      conv_lhs => rw [show q = (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ^ q.1.toAdd *
        ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) ^ q.2.toAdd by
          ext <;> simp [← ofAdd_zsmul]]
      rw [map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow, smul_eq_mul, smul_eq_mul]
    rw [hlin] at hψ
    refine ⟨(hψ.unit⁻¹ : ℤˣ) * (ψ (Multiplicative.ofAdd 1, 1)).toAdd,
      (hψ.unit⁻¹ : ℤˣ) * (ψ (1, Multiplicative.ofAdd 1)).toAdd, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, mul_comm _ (torusEquiv (1 : Circle) 1 P).1.toAdd,
      mul_comm _ (torusEquiv (1 : Circle) 1 P).2.toAdd]
    exact hψ.val_inv_mul
  rw [torusClassHom_apply]
  have hP : map τ (1, 1) P = mapOfEq (τ.comp gT) hg (Circle.positiveGenerator 1) := by
    rw [← mapOfEq_rfl]
    exact mapOfEq_mapOfEq τ gT hgT rfl _
  have hfib : ∀ u, S.fibreMk (τ (gT u)) = S.fibreMk (τ (1, 1)) := fun u => by
    refine S.fibreMk_eq_iff.2 ?_
    have h1 := (hh (a₀.1, a₀.2 * u) a₀).2 rfl
    rwa [hha₀, ← hk] at h1
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (Circle.positiveGenerator 1)
    refine ⟨(q.map (τ.comp gT).continuous).cast hg.symm hg.symm,
      fun t => hfib (q t), ?_⟩
    rw [hP, FundamentalGroup.mapOfEq_apply, ← hq]
    rfl
  · obtain ⟨K, hK⟩ := exists_fibreModel S (τ (1, 1))
    let y : K.carrier := ⟨τ (1, 1), interior_subset hK⟩
    refine ⟨K.loopClass y rfl, ⟨K, hK, .inl rfl⟩, ?_⟩
    have hrel : ∀ θ, S.fibres.r (h a₀ : X) (K.loop y θ) := fun θ => by
      rw [hha₀]
      exact (K.range_loop y).subset (mem_range_self θ)
    let s : C(Circle, Circle) := ⟨fun θ => a₀.2⁻¹ * (h.symm ⟨K.loop y θ, hsat _ _ (hrel θ)⟩).2,
      continuous_const.mul (continuous_snd.comp (h.symm.continuous.comp
        ((K.loop y).continuous.subtype_mk _)))⟩
    have hs : ∀ θ, τ (gT (s θ)) = K.loop y θ := fun θ => by
      have h1 : a₀.1 = (h.symm ⟨K.loop y θ, hsat _ _ (hrel θ)⟩).1 :=
        (hh _ _).1 (by rw [h.apply_symm_apply]; exact hrel θ)
      show τ (k (a₀.1, a₀.2 * (a₀.2⁻¹ * _))) = _
      rw [mul_inv_cancel_left, hk, h1, Prod.mk.eta, h.apply_symm_apply]
    have hs1 : s 1 = 1 := by
      have h2 : h.symm ⟨K.loop y 1, hsat _ _ (hrel 1)⟩ = a₀ :=
        h.symm_apply_eq.2 (Subtype.ext ((K.loop_one y).trans hha₀.symm))
      show a₀.2⁻¹ * _ = 1
      rw [h2, inv_mul_cancel]
    refine Subgroup.mem_zpowers_iff.2
      ⟨(Circle.fundamentalGroupEquiv 1 (mapOfEq s hs1 (Circle.positiveGenerator 1))).toAdd, ?_⟩
    rw [hP, ← map_zpow]
    refine Eq.trans ?_ ((mapOfEq_mapOfEq (τ.comp gT) s hs1 hg _).trans
      (mapOfEq_congr (ContinuousMap.ext hs) _ _ _))
    refine congrArg _ ((Circle.fundamentalGroupEquiv 1).injective ?_)
    rw [map_zpow, Circle.fundamentalGroupEquiv_positiveGenerator, ← ofAdd_zsmul, smul_eq_mul,
      mul_one, ofAdd_toAdd]

/-- **The group of a filling**: the inclusion is onto on fundamental groups, and its kernel is the
normal closure of the slope. -/
theorem exists_fillingHom [PathConnectedSpace X] (hor : Manifold3.IsOrientableManifold X)
    {τ : C(Circle × Circle, X)} (hτ : IsEmbedding τ)
    (hbd : TopManifold.boundary 3 X = range τ) {r : ℤ × ℤ} (hr : IsCoprime r.1 r.2)
    {W : Type} [TopologicalSpace W]
    (hW : IsDehnFilling X (fun _ : Unit => range τ) (fun _ u => τ (u ^ r.1, u ^ r.2)) W) :
    ∃ j : C(X, W), PathConnectedSpace W ∧ Function.Surjective (map j (τ (1, 1))) ∧
      (map j (τ (1, 1))).ker = Subgroup.normalClosure {torusClassHom τ (Multiplicative.ofAdd r)} := by
  obtain ⟨hT2, -, cs, -, -⟩ := hor
  let T : BoundaryTori X 1 :=
    ⟨fun _ => τ, fun _ => hτ, fun i k hik => (hik (Subsingleton.elim i k)).elim,
      (iUnion_const _).trans (hbd.symm.trans TopManifold.boundary_eq_modelBoundary)⟩
  obtain ⟨j, hpc, hnull, hj⟩ := T.exists_fillingMap 0 hr hW
  obtain ⟨hsurj, hker⟩ := hj (τ (1, 1))
  refine ⟨j, hpc, hsurj, ?_⟩
  let c : C(Circle, X) := ⟨T.curve 0 r.1 r.2, T.continuous_curve 0 r.1 r.2⟩
  have hc1 : c 1 = τ (1, 1) := by
    show τ (1 ^ r.1, 1 ^ r.2) = _
    rw [one_zpow, one_zpow]
  have hclass : fromPath ((qmk (((Path.refl _).cast rfl hc1).trans
      (Canon.circlePath.map c.continuous)) |>.trans
        (qmk ((Path.refl _).cast rfl hc1)).symm)) =
      torusClassHom τ (Multiplicative.ofAdd r) := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl_cast_conj]
    let p : Path ((1 : Circle), (1 : Circle)) (1, 1) :=
      { toFun := fun t => (Circle.exp (r.1 * (2 * Real.pi * t)), Circle.exp (r.2 * (2 * Real.pi * t)))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hp : torusEquiv (1 : Circle) 1 (fromPath (qmk p)) =
        (Multiplicative.ofAdd r.1, Multiplicative.ofAdd r.2) :=
      (FundamentalGroup.torusEquiv_apply_eq_iff p ⟨fun t => r.1 * (2 * Real.pi * t), by fun_prop⟩
        ⟨fun t => r.2 * (2 * Real.pi * t), by fun_prop⟩ (fun _ => rfl) (fun _ => rfl) _ _).2
        ⟨by simp, by simp⟩
    have h := torusClassHom_apply τ (fromPath (qmk p))
    rw [hp] at h
    refine Eq.trans ?_ h.symm
    refine congrArg (fun z => fromPath (qmk z)) (Path.ext (funext fun t => ?_))
    show τ ((Canon.circlePath t) ^ r.1, (Canon.circlePath t) ^ r.2) = τ _
    simp only [Canon.circlePath, Path.coe_mk', ContinuousMap.coe_mk, ← Circle.exp_zsmul,
      zsmul_eq_mul, p]
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 ?_))
  · refine (hker (QuotientGroup.mk' _) ?_).trans (QuotientGroup.ker_mk' _).le
    refine Canon.killsLoopsThrough_of_curve _ c ((Path.refl _).cast rfl hc1)
      (MonoidHom.mem_ker.1 ?_)
    rw [QuotientGroup.ker_mk', Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, hclass]
    exact Subgroup.subset_normalClosure rfl
  · rw [SetLike.mem_coe, MonoidHom.mem_ker, ← hclass, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl_cast_conj]
    refine Eq.trans ?_ ((Canon.killsLoopsThrough_of_nullhomotopic
      (MonoidHom.id (FundamentalGroup W (j (τ (1, 1))))) hnull) 1
        ((Path.refl _).cast rfl (congrArg j hc1)) Canon.circlePath)
    refine congrArg fromPath (Eq.trans ?_ (Path.Homotopic.Quotient.mk_refl_cast_conj
      (Canon.circlePath.map (j.comp c).continuous) (congrArg j hc1)).symm)
    rfl

end Manifold3.CyclicSurgery
