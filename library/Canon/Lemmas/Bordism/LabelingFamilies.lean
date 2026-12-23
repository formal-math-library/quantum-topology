import Canon.Lemmas.Bordism.CircleMorphisms
import Canon.Lemmas.Bordism.Colouring

/-!
# Two-dimensional theories on one-manifolds

A diffeomorphism from `n` circles onto a closed one-manifold `M` numbers the components of `M`, and
gives coordinates in the `n`-th tensor power of `Z(S¹)` on the value `Z(M)` of a two-dimensional
theory `Z`. Two diffeomorphisms give coordinates that differ by a permutation of the factors, and
`Z(M)` is the space of all families of coordinates with this property, as in the construction of a
theory from a Frobenius algebra.

## Main definitions

* `BordismB.CircleLabeling.components`: the numbering of the components.
* `BordismB.CircleLabeling.families`: the families of coordinates.

## Main results

* `BordismB.CircleLabeling.coordinate_eq_reindex`: the change of coordinates.
* `BordismB.CircleLabeling.exists_linearEquiv_families`: the value on a one-manifold.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory TensorCat Functor.LaxMonoidal

noncomputable section

universe u

namespace BordismB.CircleLabeling

open ClosedOrientedManifold

/-- The inclusion of the `i`-th of `n` circles in their disjoint union. -/
def inclusion : (n : ℕ) → Fin n → C(circle.carrier, (BraidRep.tensorPow circle n).carrier)
  | 0, i => i.elim0
  | n + 1, i => Fin.cases (motive := fun _ => C(circle.carrier,
      circle.carrier ⊕ (BraidRep.tensorPow circle n).carrier)) ⟨Sum.inl, continuous_inl⟩
      (fun j => ⟨fun x => Sum.inr (inclusion n j x),
        continuous_inr.comp (inclusion n j).continuous⟩) i

/-- The number of the circle that contains a point of the disjoint union of `n` circles. -/
def index : (n : ℕ) → C((BraidRep.tensorPow circle n).carrier, Fin n)
  | 0 => ⟨fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x,
      continuous_iff_continuousAt.2 fun x =>
        isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x⟩
  | n + 1 => ⟨Sum.elim (fun _ : circle.carrier => 0) fun q => (index n q).succ,
      continuous_const.sumElim
        ((continuous_of_discreteTopology (f := Fin.succ)).comp (index n).continuous)⟩

theorem index_inclusion : ∀ {n : ℕ} (i : Fin n) (x : circle.carrier),
    index n (inclusion n i x) = i
  | 0, i, _ => i.elim0
  | n + 1, i, x => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg Fin.succ (index_inclusion i x)

theorem exists_inclusion_index : ∀ {n : ℕ} (p : (BraidRep.tensorPow circle n).carrier),
    ∃ x, inclusion n (index n p) x = p
  | 0, p => isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) p
  | _ + 1, .inl x => ⟨x, rfl⟩
  | n + 1, .inr q => by
    obtain ⟨x, hx⟩ := exists_inclusion_index (n := n) q
    exact ⟨x, congrArg Sum.inr hx⟩

variable {M : ClosedOrientedManifold 1} {n : ℕ}

/-- The numbering of the components of a one-manifold by a diffeomorphism from `n` circles. -/
def components (d : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier) :
    Fin n ≃ ConnectedComponents M.carrier where
  toFun i := (d (inclusion n i (1 : Circle)) : ConnectedComponents M.carrier)
  invFun := ((index n).continuous.comp d.symm.continuous).connectedComponentsLift
  left_inv i := by
    rw [Continuous.connectedComponentsLift_apply_coe]
    exact (congrArg (index n) (d.symm_apply_apply _)).trans (index_inclusion i _)
  right_inv c := by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [Continuous.connectedComponentsLift_apply_coe]
    obtain ⟨x, hx⟩ := exists_inclusion_index (d.symm q)
    have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
    have hq : d (inclusion n (index n (d.symm q)) x) = q := by rw [hx, d.apply_symm_apply]
    exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range (d.continuous.comp
      (inclusion n (index n (d.symm q))).continuous)).subset_connectedComponent
        ⟨x, hq⟩ ⟨(1 : Circle), rfl⟩)

section Colouring

variable {k : Type u} [CommRing k] {κ : Type} [Finite κ]

/-- In the colouring theory a product of functions of the colours of the single circles has the
tensor of these functions as its coordinate. -/
theorem tensorPowEquiv_colouring : ∀ (n : ℕ) (f : Fin n → (LocallyConstant circle.carrier κ → k)),
    tensorPowEquiv (colouringTQFT k κ 1).toFunctor circle n
        (fun c : LocallyConstant (BraidRep.tensorPow circle n).carrier κ =>
          ∏ i, f i (c.comap (inclusion n i))) =
      PiTensorProduct.tprod k f
  | 0, f => by
    have h : (fun c : LocallyConstant (BraidRep.tensorPow circle 0).carrier κ =>
        ∏ i, f i (c.comap (inclusion 0 i))) = (ε (colouringTQFT k κ 1).toFunctor).hom 1 := rfl
    refine (congrArg _ h).trans ?_
    rw [tensorPowEquiv_zero_ε, one_smul]
    exact congrArg _ (Subsingleton.elim _ _)
  | n + 1, f => by
    have h : (fun c : LocallyConstant (BraidRep.tensorPow circle (n + 1)).carrier κ =>
        ∏ i, f i (c.comap (inclusion (n + 1) i))) =
          (μ (colouringTQFT k κ 1).toFunctor circle (BraidRep.tensorPow circle n)).hom
            (f 0 ⊗ₜ[k] (fun c : LocallyConstant (BraidRep.tensorPow circle n).carrier κ =>
              ∏ i, f (Fin.succ i) (c.comap (inclusion n i)))) :=
      funext fun c => Fin.prod_univ_succ _
    refine (congrArg _ h).trans ((tensorPowEquiv_succ_μ (colouringTQFT k κ 1).toFunctor circle n
      (f 0) _).trans ?_)
    refine (congrArg (fun z => consEquiv k (LocallyConstant circle.carrier κ → k) n (f 0 ⊗ₜ[k] z))
      (tensorPowEquiv_colouring n fun i => f (Fin.succ i))).trans ?_
    exact (consEquiv_tmul_tprod k _ n (f 0) _).trans (congrArg _ (Fin.cons_self_tail f))

variable [DecidableEq κ]

variable (k) in
/-- The function of the colours of the circle that is `1` at the colour `j` and else `0`. -/
def colourDelta (j : κ) : (colouringTQFT k κ 1).obj circle :=
  fun c : LocallyConstant circle.carrier κ => if c (1 : Circle) = j then 1 else 0

variable (k) in
/-- The function of the colours of a one-manifold that is `1` when the component number `i` has the
colour `e i`, for all `i`, and else `0`. -/
def colouringDelta (d : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier)
    (e : Fin n → κ) : (colouringTQFT k κ 1).obj M :=
  fun c : LocallyConstant M.carrier κ =>
    ∏ i, if c (d (inclusion n i (1 : Circle))) = e i then 1 else 0

theorem coordinate_colouringDelta
    (d : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier)
    (hd : (BraidRep.tensorPow circle n).orientation.Preserves M.orientation d) (e : Fin n → κ) :
    coordinate (colouringTQFT k κ 1).toFunctor (isoOfDiffeo d hd) (colouringDelta k d e) =
      PiTensorProduct.tprod k fun i => colourDelta k (e i) := by
  have h : (colouringTQFT k κ 1).toFunctor.map (isoOfDiffeo d hd).inv =
      ModuleCat.ofHom (Colouring.pushforward k κ ⟨d.symm, d.symm.continuous⟩) :=
    congrArg ModuleCat.ofHom (Colouring.colourMap_ofDiffeo d.symm (preserves_symm d hd))
  rw [coordinate_apply, h]
  refine Eq.trans (congrArg _ (funext fun c => ?_))
    (tensorPowEquiv_colouring n fun i => colourDelta k (e i))
  change (∏ i, if c (d.symm (d (inclusion n i (1 : Circle)))) = e i then (1 : k) else 0) =
    ∏ i, if c (inclusion n i (1 : Circle)) = e i then (1 : k) else 0
  simp only [d.symm_apply_apply]

end Colouring

variable {k : Type u} [CommRing k] (Z : TQFT 1 (ModuleCat.{u} k))

/-- The coordinates at two labelings of a one-manifold by `n` circles differ by the permutation of
the factors that compares the two numberings of the components. -/
theorem coordinate_eq_reindex
    (d d' : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier)
    (hd : (BraidRep.tensorPow circle n).orientation.Preserves M.orientation d)
    (hd' : (BraidRep.tensorPow circle n).orientation.Preserves M.orientation d') (x : Z.obj M) :
    coordinate Z.toFunctor (isoOfDiffeo d' hd') x =
      PiTensorProduct.reindex k (fun _ => Z.obj circle)
        ((components d).trans (components d').symm)
        (coordinate Z.toFunctor (isoOfDiffeo d hd) x) := by
  set σ := (components d).trans (components d').symm
  obtain ⟨t, rfl⟩ := (coordinate Z.toFunctor (isoOfDiffeo d hd)).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction t using PiTensorProduct.induction_on with
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | smul_tprod r a =>
    rw [map_smul, map_smul, map_smul]
    congr 1
    -- a linear map from the functions of `n` colours takes the tensor of all colours to that of `a`
    let F := (colouringTQFT k (Fin n) 1).toFunctor
    let h : F.obj circle →ₗ[k] Z.obj circle :=
      ∑ i, (LinearMap.toSpanSingleton k (Z.obj circle) (a i)).comp
        (LinearMap.proj (R := k) (φ := fun _ : LocallyConstant circle.carrier (Fin n) => k)
          (LocallyConstant.const _ i))
    have hh (i : Fin n) : h (colourDelta k i) = a i := by
      have h1 : h (colourDelta k i) = ∑ j, (if j = i then (1 : k) else 0) • a j :=
        LinearMap.sum_apply _ _ _
      simp [h1]
    have hy : colouringDelta k d id = colouringDelta k d' σ.symm := by
      funext c
      refine Fintype.prod_equiv σ _ _ fun i => if_congr ?_ rfl rfl
      have hi : components d i = components d' (σ i) := by
        rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      have hc : c (d (inclusion n i (1 : Circle))) = c (d' (inclusion n (σ i) (1 : Circle))) :=
        c.apply_eq_of_isPreconnected isPreconnected_connectedComponent
          (ConnectedComponents.coe_eq_coe'.1 hi) mem_connectedComponent
      rw [hc, Equiv.symm_apply_apply]
      rfl
    have ht : transfer F Z.toFunctor h (isoOfDiffeo d' hd') (colouringDelta k d id) =
        transfer F Z.toFunctor h (isoOfDiffeo d hd) (colouringDelta k d id) :=
      (show Intertwines F Z.toFunctor h (isoOfDiffeo d hd) (isoOfDiffeo d' hd') (𝟙 M) from
        intertwines_ofDiffeo (isGeometric_isoOfDiffeo d hd) (isGeometric_isoOfDiffeo d' hd')
          (Diffeomorph.refl (𝓡 1) M.carrier ∞) (preserves_refl M)).transfer_eq _
    have h1 : (coordinate Z.toFunctor (isoOfDiffeo d hd)).symm (PiTensorProduct.tprod k a) =
        transfer F Z.toFunctor h (isoOfDiffeo d hd) (colouringDelta k d id) := by
      rw [LinearEquiv.symm_apply_eq, coordinate_transfer, coordinate_colouringDelta,
        PiTensorProduct.map_tprod]
      exact congrArg _ (funext fun i => (hh i).symm)
    rw [h1, ← ht, coordinate_transfer, hy, coordinate_colouringDelta, PiTensorProduct.map_tprod,
      PiTensorProduct.reindex_tprod]
    exact congrArg _ (funext fun i => hh _)

/-- The families of coordinates of a one-manifold with `n` components, for a module `A`: a tensor of
`n` elements of `A` for each labeling of the components by `n` circles, such that the tensors at two
labelings differ by the permutation of the factors that compares the numberings. -/
def families (k : Type u) [CommRing k] (A : Type u) [AddCommGroup A] [Module k A] (n : ℕ)
    (M : ClosedOrientedManifold 1) :
    Submodule k ({d : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier //
      (BraidRep.tensorPow circle n).orientation.Preserves M.orientation d} → ⨂[k]^n A) where
  carrier := {a | ∀ d d', a d' = PiTensorProduct.reindex k (fun _ => A)
    ((components d.1).trans (components d'.1).symm) (a d)}
  add_mem' ha hb d d' := by rw [Pi.add_apply, Pi.add_apply, map_add, ← ha, ← hb]
  zero_mem' _ _ := (map_zero _).symm
  smul_mem' r a ha d d' := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, ← ha]

/-- **The value of a two-dimensional theory on a one-manifold** with `n` components is the space of
the families of coordinates for the value on the circle. -/
theorem exists_linearEquiv_families (hn : Nat.card (ConnectedComponents M.carrier) = n) :
    ∃ e : Z.obj M ≃ₗ[k] families k (Z.obj circle) n M,
      ∀ x d, (e x).1 d = coordinate Z.toFunctor (isoOfDiffeo d.1 d.2) x := by
  obtain ⟨l, -, d₀, hd₀, -⟩ := exists_isGeometric_labeling M
  obtain rfl : l = n := by rw [← hn, ← Nat.card_congr (components d₀), Nat.card_fin]
  let f : Z.obj M →ₗ[k] families k (Z.obj circle) l M :=
    LinearMap.codRestrict _ (LinearMap.pi fun d =>
      (coordinate Z.toFunctor (isoOfDiffeo d.1 d.2)).toLinearMap) fun x d d' =>
        coordinate_eq_reindex Z d.1 d'.1 d.2 d'.2 x
  refine ⟨LinearEquiv.ofBijective f ⟨fun x y h => ?_, fun a => ?_⟩, fun _ _ => rfl⟩
  · exact (coordinate Z.toFunctor (isoOfDiffeo d₀ hd₀)).injective
      (congrFun (congrArg Subtype.val h) ⟨d₀, hd₀⟩)
  · refine ⟨(coordinate Z.toFunctor (isoOfDiffeo d₀ hd₀)).symm (a.1 ⟨d₀, hd₀⟩),
      Subtype.ext (funext fun d => ?_)⟩
    refine (coordinate_eq_reindex Z d₀ d.1 hd₀ d.2 _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    exact (a.2 ⟨d₀, hd₀⟩ d).symm

end BordismB.CircleLabeling
