/-
The fundamental group of a plumbed surface of genus two and the orbifold group.
-/
import Canon.Bridge.Proofs.Surface.GenusTwo.ChainGroup
import Canon.Lemmas.Braid.InvolutionFixedClass
import Canon.Lemmas.Braid.InvolutionProductEven
import Canon.Lemmas.Braid.SphereOrbifoldTwists
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.Proofs.DiscComplement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Mathlib.Tactic.FinCases

/-!
# The fundamental group of genus two inside the orbifold group

Six plumbed bands on a closed surface of genus two act by their twists on the group of the
surface without the centre as the substitutions of five involutions act on the even elements of
their free product.  The loop round the centre is fixed, so it is a power of the square of the
product of all, and the group of the closed surface is the even part of the orbifold group of the
sphere with six cone points, the six twists acting as the six half twists.

## Main results

* `Surface.GenusTwo.IsPlumbed.exists_hom_involutions`: the punctured surface.
* `Surface.GenusTwo.IsPlumbed.exists_hom_orbifold`: the closed surface.
-/

open scoped Manifold ContDiff unitInterval
open Set Function
open Path.Homotopic.Quotient renaming mk → pathClass
open FundamentalGroup (fromPath)
open Canon (SimpleClosedCurve IsTransverseChain)
open InvolutionProduct (evenHom gen allProd squareWord)
open SphereOrbifold (edge halfTwist)

noncomputable section

namespace Surface.GenusTwo

/-- An isomorphism carries the normal closure of an element to that of its image. -/
theorem apply_mem_normalClosure_iff {A B : Type*} [Group A] [Group B] (E : A ≃* B) {u v : A} :
    E v ∈ Subgroup.normalClosure {E u} ↔ v ∈ Subgroup.normalClosure {u} := by
  rw [← MulEquiv.coe_toMonoidHom, ← image_singleton,
    ← Subgroup.map_normalClosure _ _ (by exact E.surjective)]
  exact Subgroup.mem_map_iff_mem E.injective

/-- The loop round the centre of an embedded plane generates what dies in the surface. -/
theorem ker_map_incl {X : Type*} [TopologicalSpace X] [T2Space X]
    {φ : ℂ → X} (hφ : Topology.IsOpenEmbedding φ) {p : X} (h0 : φ 0 = p)
    [PathConnectedSpace ({p}ᶜ : Set X)] {x a : ({p}ᶜ : Set X)} (ha : (a : X) = φ 1)
    (w : Path x a) (ℓ : Path a a) (hℓ : ∀ u : I, (ℓ u : X) = φ (Circle.exp (2 * Real.pi * u))) :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({p}ᶜ : Set X), X)) x).ker =
      Subgroup.normalClosure {fromPath (pathClass ((w.trans ℓ).trans w.symm))} := by
  -- the plane in real coordinates and its unit circle
  let D : EuclideanSpace ℝ (Fin 2) → X := φ ∘ Complex.orthonormalBasisOneI.repr.symm
  have hD : Topology.IsOpenEmbedding D :=
    hφ.comp Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isOpenEmbedding
  obtain rfl : D 0 = p := (congrArg φ (map_zero _)).trans h0
  let c : C(Circle, ({D 0}ᶜ : Set X)) :=
    ⟨fun u => ⟨φ u, fun h => u.coe_ne_zero (hφ.injective (h.trans h0.symm))⟩,
      (hφ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hc : ∀ u, (c u : X) = D (Surface.circlePlane u) := fun u => by
    refine congrArg φ ((LinearIsometryEquiv.eq_symm_apply _).2 ?_)
    ext i
    fin_cases i <;> simp [Surface.circlePlane]
  obtain rfl : a = c 1 := Subtype.ext (ha.trans (congrArg φ Circle.coe_one.symm))
  let E := FundamentalGroup.fundamentalGroupMulEquivOfPath w
  have hE : E (fromPath (pathClass ((w.trans ℓ).trans w.symm))) = FundamentalGroup.circleClass c := by
    obtain rfl : ℓ = FundamentalGroup.circleLoop c :=
      Path.ext (funext fun u => Subtype.ext (hℓ u))
    change (pathClass w.symm).trans ((pathClass ((w.trans _).trans w.symm)).trans (pathClass w)) =
      pathClass (FundamentalGroup.circleLoop c)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  ext γ
  rw [MonoidHom.mem_ker, ← MulEquiv.map_eq_one_iff
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (w.map continuous_subtype_val)),
    ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath
      (⟨Subtype.val, continuous_subtype_val⟩ : C(({D 0}ᶜ : Set X), X)), ← MonoidHom.mem_ker]
  change E γ ∈ (FundamentalGroup.map (FloerTheory.AbsoluteGrading.inclCentre D) (c 1)).ker ↔ _
  rw [FloerTheory.AbsoluteGrading.ker_map_compl_centre hD hc, ← hE, apply_mem_normalClosure_iff]

namespace IsPlumbed

variable {T : Canon.ClosedOrientedManifold 2} {b : ℕ → ℝ × ℝ → T.carrier} {t : ℕ → ℝ} {ε : ℝ}
  (H : IsPlumbed b t ε 5)

/-- The base point. -/
def base : ({H.centre}ᶜ : Set T.carrier) := (H.plumbing (by norm_num)).corner 0

/-- The loops of the six bands at the base point. -/
def punctureLoop (k : ℕ) : FundamentalGroup ({H.centre}ᶜ : Set T.carrier) H.base :=
  (H.plumbing (show 3 ≤ 5 by norm_num)).loop (by norm_num) k

/-- The inclusion of the surface without the centre. -/
def incl : C(({H.centre}ᶜ : Set T.carrier), T.carrier) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The twists as homeomorphisms, for all indices. -/
def twistFix (j : ℕ) : T.carrier ≃ₜ T.carrier := H.twistHomeo (min_le_right j 5)

/-- A twist in the surface without the centre fixes the base point. -/
theorem twistY_base (j : ℕ) : H.twistY (show 3 ≤ 5 by norm_num) j H.base = H.base := by
  have h := Plumbing.twist_corner_zero (P := H.plumbing (show 3 ≤ 5 by norm_num))
    (min_le_right j 5) (by norm_num)
  refine Subtype.ext (Eq.trans ?_ (congrArg Subtype.val h))
  exact (H.coe_twistY (show 3 ≤ 5 by norm_num) (min_le_right j 5) H.base).symm

/-- A twist fixes the base point. -/
theorem twistFix_base (j : ℕ) : H.twistFix j (H.base : T.carrier) = H.base :=
  congrArg Subtype.val (H.twistY_base j)

/-- The action of a twist on the group of the surface without the centre. -/
def punctureTwist (j : ℕ) : FundamentalGroup ({H.centre}ᶜ : Set T.carrier) H.base →*
    FundamentalGroup ({H.centre}ᶜ : Set T.carrier) H.base :=
  FundamentalGroup.mapOfEq (H.twistY (show 3 ≤ 5 by norm_num) j) (H.twistY_base j)

/-- The action of a twist on the group of the surface. -/
def surfaceTwist (j : ℕ) : FundamentalGroup T.carrier (H.base : T.carrier) →*
    FundamentalGroup T.carrier (H.base : T.carrier) :=
  FundamentalGroup.mapOfEq (H.twistFix j : C(T.carrier, T.carrier)) (H.twistFix_base j)

/-- The actions commute with the inclusion. -/
theorem map_incl_punctureTwist (j : ℕ)
    (γ : FundamentalGroup ({H.centre}ᶜ : Set T.carrier) H.base) :
    FundamentalGroup.map H.incl H.base (H.punctureTwist j γ) =
      H.surfaceTwist j (FundamentalGroup.map H.incl H.base γ) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rw [punctureTwist, surfaceTwist, FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply,
    FundamentalGroup.map_apply]
  erw [FundamentalGroup.mapOfEq_apply]
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg pathClass (Path.ext (funext fun _ => rfl))

/-- A twist fixes its loop and those of the bands not plumbed into its band. -/
theorem punctureTwist_of_ne {i j : ℕ} (hi : i ≤ 5) (hj : j ≤ 5) (h₁ : j ≠ i + 1) (h₂ : i ≠ j + 1)
    (h₀ : ¬(i = 0 ∧ j = 5)) (h₅ : ¬(j = 0 ∧ i = 5)) :
    H.punctureTwist i (H.punctureLoop j) = H.punctureLoop j := by
  rcases eq_or_ne i j with rfl | hne
  · exact Plumbing.map_loop_self (by norm_num) hi
  · exact Plumbing.map_loop_far (by norm_num) hi hj (by omega) h₀ h₅

/-- A twist puts its loop in front of that of the next band. -/
theorem punctureTwist_succ {i : ℕ} (hi : i < 5) :
    H.punctureTwist i (H.punctureLoop (i + 1)) = H.punctureLoop i * H.punctureLoop (i + 1) :=
  Plumbing.map_loop_succ (by norm_num) hi

/-- A twist takes its loop off that of the previous band. -/
theorem punctureTwist_pred {i : ℕ} (hi : i < 5) :
    H.punctureTwist (i + 1) (H.punctureLoop i) = H.punctureLoop i * (H.punctureLoop (i + 1))⁻¹ :=
  Plumbing.map_loop_pred (by norm_num) hi

variable (hS : Canon.IsSurfaceOfType 2 0 T.carrier) {c : ℕ → SimpleClosedCurve (𝓡 2) T.carrier}
  (hc : IsTransverseChain c 4) (hb : ∀ i ≤ 5, range (fun x => b i (x, 0)) = (c i).range)

include hS hc hb

/-- The four middle loops generate. -/
theorem closure_punctureLoop :
    Subgroup.closure (range fun k : Fin 4 => H.punctureLoop (k + 1)) = ⊤ :=
  H.closure_loop_eq_top (g := 2) (show 3 ≤ 5 by norm_num) (by norm_num) (by norm_num) hS hc hb

/-- **The punctured surface as even elements.** -/
theorem exists_hom_involutions :
    ∃ Λ : FundamentalGroup ({H.centre}ᶜ : Set T.carrier) H.base →* InvolutionProduct (Fin 5),
      Injective Λ ∧ Λ.range = (InvolutionProduct.parity (α := Fin 5)).ker ∧
      (∀ k : Fin 4, Λ (H.punctureLoop (k + 1)) = gen k.castSucc * gen k.succ) ∧
      ∀ (k : Fin 4) γ, Λ (H.punctureTwist (k + 1) γ) =
        InvolutionProduct.twist k.castSucc k.succ (Λ γ) := by
  have hbij : Bijective (FreeGroup.lift fun k : Fin 4 => H.punctureLoop (k + 1)) :=
    H.bijective_lift_loop (g := 2) (show 3 ≤ 5 by norm_num) (by norm_num) (by norm_num) hS hc hb
  let e := MulEquiv.ofBijective _ hbij
  let Λ := (evenHom 4).comp e.symm.toMonoidHom
  have hΛ : ∀ k : Fin 4, Λ (H.punctureLoop (k + 1)) = gen k.castSucc * gen k.succ := fun k => by
    rw [show H.punctureLoop (k + 1) = e (FreeGroup.of k) by simp [e]]
    simp [Λ]
  refine ⟨Λ, InvolutionProduct.evenHom_injective.comp e.symm.injective, ?_, hΛ, fun k γ => ?_⟩
  · rw [← InvolutionProduct.range_evenHom, MonoidHom.range_comp,
      MonoidHom.range_eq_top.2 e.symm.surjective, ← MonoidHom.range_eq_map]
  · refine DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense
      (f := Λ.comp (H.punctureTwist (k + 1)))
      (g := (InvolutionProduct.twist k.castSucc k.succ).comp Λ)
      (H.closure_punctureLoop hS hc hb) ?_) γ
    rintro _ ⟨l, rfl⟩
    simp only [MonoidHom.comp_apply, hΛ]
    have hk := k.isLt
    have hl := l.isLt
    rcases (show l.val = k.val + 1 ∨ k.val = l.val + 1 ∨ (l.val ≠ k.val + 1 ∧ k.val ≠ l.val + 1) by
      omega) with h | h | ⟨h, h'⟩
    · rw [show (l : ℕ) + 1 = k + 1 + 1 by omega, H.punctureTwist_succ (by omega), map_mul,
        show (k : ℕ) + 1 + 1 = l + 1 by omega, hΛ, hΛ]
      fin_cases k <;> fin_cases l <;> simp_all [InvolutionProduct.twist, mul_assoc]
    · rw [show (k : ℕ) + 1 = l + 1 + 1 by omega, H.punctureTwist_pred (by omega), map_mul, map_inv,
        show (l : ℕ) + 1 + 1 = k + 1 by omega, hΛ, hΛ]
      fin_cases k <;> fin_cases l <;> simp_all [InvolutionProduct.twist, mul_assoc]
    · rw [H.punctureTwist_of_ne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hΛ]
      fin_cases k <;> fin_cases l <;> simp_all [InvolutionProduct.twist, mul_assoc]

/-- **The group of the surface as even elements of the orbifold group.** -/
theorem exists_hom_orbifold :
    ∃ ι : FundamentalGroup T.carrier (H.base : T.carrier) →* SphereOrbifold 5,
      Injective ι ∧ ι.range = (SphereOrbifold.parity (n := 5)).ker ∧
      ∀ j ≤ 5, ∀ a, ι (H.surfaceTwist j a) = halfTwist j (ι a) := by
  obtain ⟨Λ, hΛi, hΛr, hΛv, hΛe⟩ := H.exists_hom_involutions hS hc hb
  have := hS.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) T.carrier
  have : PathConnectedSpace T.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨hpc, hsurj'⟩ := Canon.isPathConnected_compl_point_and_surjective
    (hS.mem_manifoldInterior H.centre)
  have := isPathConnected_iff_pathConnectedSpace.1 hpc
  let i : FundamentalGroup ({H.centre}ᶜ : Set T.carrier) H.base →*
      FundamentalGroup T.carrier (H.base : T.carrier) := FundamentalGroup.map H.incl H.base
  have hsurj : Surjective i := hsurj' H.base
  -- the loop round the centre
  let ℓ : Path (H.rim (show 3 ≤ 5 by norm_num)) (H.rim (show 3 ≤ 5 by norm_num)) :=
    { toFun := fun u => ⟨H.disc (Circle.exp (2 * Real.pi * u)), fun h => by
        have h' := (H.isOpenEmbedding_disc (by norm_num)).injective
          ((mem_singleton_iff.1 h).trans H.disc_zero.symm)
        exact Circle.coe_ne_zero _ h'⟩
      continuous_toFun := ((H.isOpenEmbedding_disc (by norm_num)).continuous.comp
        (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [H.coe_rim])
      target' := Subtype.ext (by simp [H.coe_rim]) }
  let w : Path H.base (H.rim (show 3 ≤ 5 by norm_num)) := H.lead (show 3 ≤ 5 by norm_num)
  let Q : FundamentalGroup ({H.centre}ᶜ : Set T.carrier) H.base :=
    fromPath (pathClass ((w.trans ℓ).trans w.symm))
  have hker : i.ker = Subgroup.normalClosure {Q} :=
    ker_map_incl (H.isOpenEmbedding_disc (by norm_num)) H.disc_zero (H.coe_rim (by norm_num)) _ ℓ
      fun _ => rfl
  have hQfix : ∀ j, H.punctureTwist j Q = Q := fun j => by
    refine Plumbing.mapOfEq_fixed _ _ fun u => ?_
    have hl : ∀ u, H.twistY (show 3 ≤ 5 by norm_num) j (H.lead (by norm_num) u) =
        H.lead (by norm_num) u := fun u =>
      (Subtype.ext (by
        rw [H.coe_twistY _ (min_le_right j 5)]; rfl) :
        H.twistY (show 3 ≤ 5 by norm_num) j (H.lead (by norm_num) u) =
          H.twistY (show 3 ≤ 5 by norm_num) (min j 5) (H.lead (by norm_num) u)).trans
        (H.twist_lead _ (min_le_right j 5) u)
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hl _
    · exact Subtype.ext (H.twist_disc (by norm_num) (min_le_right j 5) _)
    · exact hl _
  -- it is a power of the word of the square
  obtain ⟨r, hr⟩ := hΛr.ge (show allProd 5 * allProd 5 ∈ (InvolutionProduct.parity (α := Fin 5)).ker by
    rw [MonoidHom.mem_ker, ← InvolutionProduct.evenHom_squareWord]
    exact InvolutionProduct.range_evenHom.le ⟨_, rfl⟩)
  have hQne : Q ≠ 1 := fun hQ => by
    have hinj : Injective i := (MonoidHom.ker_eq_bot_iff i).1 (by simp [hker, hQ])
    obtain ⟨e⟩ := Canon.IsPuncturedClosedSurface.nonempty_mulEquiv_orientableWord (g := 2)
      (F := T.carrier) ⟨T.carrier, inferInstance, hS, (∅ : Finset T.carrier), Finset.card_empty,
      ⟨(Homeomorph.Set.univ T.carrier).symm.trans (Homeomorph.setCongr (by simp))⟩⟩ T.orientation
      (H.base : T.carrier)
    have hbij : Bijective (FreeGroup.lift fun k : Fin 4 => H.punctureLoop (k + 1)) :=
      H.bijective_lift_loop (g := 2) (show 3 ≤ 5 by norm_num) (by norm_num) (by norm_num) hS hc hb
    let e₁ : FundamentalGroup ({H.centre}ᶜ : Set T.carrier) H.base ≃* FreeGroup (Fin 2 × Fin 2) :=
      (MulEquiv.ofBijective _ hbij).symm.trans (FreeGroup.freeGroupCongr (finProdFinEquiv (m := 2) (n := 2)).symm)
    let e₂ := e₁.symm.trans ((MulEquiv.ofBijective i ⟨hinj, hsurj⟩).trans e)
    have hh := Canon.injective_of_surjective_freeGroup
      (f := e₂.symm.toMonoidHom.comp (PresentedGroup.mk {Canon.SurfaceWord.orientableWord 2}))
      (e₂.symm.surjective.comp (PresentedGroup.mk_surjective _))
    have hw : Canon.SurfaceWord.orientableWord 2 = 1 := hh (by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_one]
      rw [show PresentedGroup.mk {Canon.SurfaceWord.orientableWord 2}
        (Canon.SurfaceWord.orientableWord 2) = 1 from PresentedGroup.one_of_mem rfl, map_one])
    have hd : Canon.SurfaceWord.orientableWord 2 ≠ 1 := by decide
    exact hd hw
  have hpar : ∀ z, InvolutionProduct.parity (Λ z) = 1 := fun z => hΛr.le ⟨z, rfl⟩
  obtain ⟨n, hn⟩ := InvolutionProduct.isConj_zpow_allProd_of_isConj_twist (hpar Q) fun k => by
    rw [← hΛe k Q, hQfix]
  obtain ⟨g, hg⟩ := isConj_iff.1 hn.symm
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hQne (hΛi (by rw [map_one]; simpa using hg.symm))
  have hpow : allProd 5 ^ (2 * n) = Λ r ^ n := by rw [hr, zpow_mul, zpow_two]
  obtain ⟨γ, hγ⟩ : ∃ γ, Q = γ * r ^ n * γ⁻¹ := by
    by_cases hgp : InvolutionProduct.parity g = 1
    · obtain ⟨γ, rfl⟩ := hΛr.ge hgp
      exact ⟨γ, hΛi (by rw [map_mul, map_mul, map_zpow, map_inv, ← hpow, hg])⟩
    · obtain ⟨γ, hγ⟩ := hΛr.ge (show g * allProd 5 ∈ _ by
        rw [MonoidHom.mem_ker, map_mul]
        rcases (show ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 by decide)
          (InvolutionProduct.parity g) with h | h
        · exact absurd h hgp
        · rw [h, show InvolutionProduct.parity (allProd 5) = Multiplicative.ofAdd 1 by
            simp [SphereOrbifold.allProd_five]; decide]
          decide)
      refine ⟨γ, hΛi ?_⟩
      rw [map_mul, map_mul, map_zpow, map_inv, hγ, ← hpow, ← hg]
      have hcm : Commute (allProd 5) (allProd 5 ^ (2 * n)) := (Commute.refl _).zpow_right _
      rw [mul_inv_rev, mul_assoc g (allProd 5), hcm.eq]
      group
  have hr1 : i r = 1 := by
    have hQ1 : i Q = 1 := MonoidHom.mem_ker.1 (hker ▸ Subgroup.subset_normalClosure rfl)
    rw [hγ, map_mul, map_mul, map_inv, conj_eq_one_iff, map_zpow] at hQ1
    obtain ⟨htf, -⟩ := Canon.isMulTorsionFree_and_noncommutingPairsFree_of_surface
      finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) T.orientation
      (H.base : T.carrier)
    exact (zpow_left_injective (G := FundamentalGroup T.carrier (H.base : T.carrier)) hn0)
      (hQ1.trans (one_zpow n).symm)
  -- so the kernels agree
  let κ := SphereOrbifold.mk.comp Λ
  have hκ : κ.ker = i.ker := by
    have hκr : κ r = 1 := by
      simp only [κ, MonoidHom.comp_apply, hr, map_mul]
      exact SphereOrbifold.last_mul_last
    refine le_antisymm (fun z hz => ?_) ?_
    · obtain ⟨v, hv⟩ := InvolutionProduct.range_evenHom.ge (hΛr.le ⟨z, rfl⟩)
      have hv' : v ∈ Subgroup.normalClosure {squareWord} := by
        rw [← SphereOrbifold.ker_mk_comp_evenHom, MonoidHom.mem_ker, MonoidHom.comp_apply, hv]
        exact hz
      have hsq : ∀ v ∈ Subgroup.normalClosure {squareWord}, ∃ z ∈ i.ker, Λ z = evenHom 4 v := by
        have hle : Subgroup.normalClosure {squareWord} ≤ (i.ker.map Λ).comap (evenHom 4) := by
          refine (Subgroup.closure_le _).2 fun x hx => ?_
          obtain ⟨_, rfl, hxc⟩ := Group.mem_conjugatesOfSet_iff.1 hx
          obtain ⟨u, rfl⟩ := isConj_iff.1 hxc
          obtain ⟨u', hu'⟩ := hΛr.ge (InvolutionProduct.range_evenHom.le ⟨u, rfl⟩)
          exact ⟨u' * r * u'⁻¹, (MonoidHom.normal_ker i).conj_mem r hr1 u',
            by rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hu', hr,
              InvolutionProduct.evenHom_squareWord]⟩
        exact fun v hv => hle hv
      obtain ⟨z', hz', hΛz⟩ := hsq v hv'
      rwa [← hΛi (hΛz.trans hv)]
    · rw [hker]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ rfl
      rw [SetLike.mem_coe, MonoidHom.mem_ker, hγ, map_mul, map_mul, map_inv, map_zpow, hκr,
        one_zpow, mul_one, mul_inv_cancel]
  let ι : FundamentalGroup T.carrier (H.base : T.carrier) →* SphereOrbifold 5 :=
    i.liftOfRightInverse (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj)
      ⟨κ, hκ.ge⟩
  have hι : ∀ z, ι (i z) = κ z := fun z =>
    MonoidHom.liftOfRightInverse_comp_apply i _ _ ⟨κ, hκ.ge⟩ z
  refine ⟨ι, (injective_iff_map_eq_one ι).2 fun a ha => ?_, ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hsurj a
    rw [hι] at ha
    exact MonoidHom.mem_ker.1 (hκ ▸ ha)
  · have h1 : ι.range = κ.range := by
      rw [show κ = ι.comp i from MonoidHom.ext fun z => (hι z).symm, MonoidHom.range_comp,
        MonoidHom.range_eq_top.2 hsurj, ← MonoidHom.range_eq_map]
    rw [h1, show κ.range = Λ.range.map SphereOrbifold.mk from MonoidHom.range_comp _ _, hΛr,
      ← InvolutionProduct.range_evenHom, ← MonoidHom.range_comp,
      SphereOrbifold.range_mk_comp_evenHom]
  -- the images of the loops
  let q : ℕ → SphereOrbifold 5 := fun k => κ (H.punctureLoop k)
  have hmid : ∀ j, 1 ≤ j → j ≤ 4 → ∀ z, κ (H.punctureTwist j z) = halfTwist j (κ z) :=
    fun j h1 h4 z => by
      obtain ⟨k, rfl⟩ : ∃ k : Fin 4, j = k + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      simp only [κ, MonoidHom.comp_apply, hΛe, SphereOrbifold.halfTwist_mk]
  have hq : ∀ k, 1 ≤ k → k ≤ 4 → q k = edge k := fun k h1 h4 => by
    obtain ⟨k, rfl⟩ : ∃ l : Fin 4, k = l + 1 := ⟨⟨k - 1, by omega⟩, by simp; omega⟩
    simp only [q, κ, MonoidHom.comp_apply, hΛv, map_mul, edge]
    rw [← SphereOrbifold.point_val, ← SphereOrbifold.point_val]
    exact congrArg₂ (· * ·) (SphereOrbifold.point_congr (by simp; omega))
      (SphereOrbifold.point_congr (by simp))
  have hqpar : ∀ k, SphereOrbifold.parity (q k) = 1 := fun k =>
    (SphereOrbifold.parity_mk _).trans (hpar _)
  have hfix : ∀ j, 1 ≤ j → j ≤ 4 → ∀ k ≤ 5, k ≠ j + 1 → j ≠ k + 1 → halfTwist j (q k) = q k :=
    fun j h1 h4 k hk h h' => by
      rw [← hmid j h1 h4, H.punctureTwist_of_ne (by omega) hk h h' (by omega) (by omega)]
  have hq5 : q 5 = edge 5 := by
    have e4 : halfTwist 4 (q 5) = edge 4 * q 5 := by
      rw [← hmid 4 (by norm_num) le_rfl, H.punctureTwist_succ (by norm_num), map_mul,
        ← hq 4 (by norm_num) le_rfl]
    refine (inv_mul_eq_one.1 (SphereOrbifold.eq_one_of_halfTwist_fixed
      (g := (edge 5)⁻¹ * q 5) (by simp [hqpar]) fun j h1 h4 => ?_)).symm
    rcases eq_or_lt_of_le h4 with rfl | h4'
    · rw [map_mul, map_inv, e4, SphereOrbifold.halfTwist_edge_succ 4, mul_inv_rev, mul_assoc,
        inv_mul_cancel_left]
    · rw [map_mul, map_inv, hfix j h1 h4 5 le_rfl (by omega) (by omega),
        SphereOrbifold.halfTwist_edge_of_ne (by omega) (by omega)]
  have hq0 : q 0 = edge 0 := by
    have e1 : halfTwist 1 (q 0) = q 0 * (edge 1)⁻¹ := by
      rw [← hmid 1 le_rfl (by norm_num), H.punctureTwist_pred (by norm_num), map_mul, map_inv,
        ← hq 1 le_rfl (by norm_num)]
    refine mul_inv_eq_one.1 (SphereOrbifold.eq_one_of_halfTwist_fixed
      (g := q 0 * (edge 0)⁻¹) (by simp [hqpar]) fun j h1 h4 => ?_)
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · rw [map_mul, map_inv, e1, SphereOrbifold.halfTwist_succ_edge 0, zero_add, mul_inv_rev,
        inv_inv, ← mul_assoc, inv_mul_cancel_right]
    · rw [map_mul, map_inv, hfix j h1 h4 0 (by norm_num) (by omega) (by omega),
        SphereOrbifold.halfTwist_edge_of_ne (by omega) (by omega)]
  have hqall : ∀ k ≤ 5, q k = edge k := fun k hk => by
    rcases (show k = 0 ∨ k = 5 ∨ (1 ≤ k ∧ k ≤ 4) by omega) with rfl | rfl | ⟨h1, h4⟩
    exacts [hq0, hq5, hq k h1 h4]
  have hκall : ∀ k ≤ 5, κ (H.punctureLoop k) = edge k := hqall
  intro j hj
  suffices h : (ι.comp (H.surfaceTwist j)).comp i = ((halfTwist j).toMonoidHom.comp ι).comp i from
    fun a => by
      obtain ⟨z, rfl⟩ := hsurj a
      exact DFunLike.congr_fun h z
  refine MonoidHom.eq_of_eqOn_dense (H.closure_punctureLoop hS hc hb) ?_
  rintro _ ⟨l, rfl⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [show H.surfaceTwist j (i (H.punctureLoop (l + 1))) = i (H.punctureTwist j
    (H.punctureLoop (l + 1))) from (H.map_incl_punctureTwist j _).symm, hι, hι]
  have hl := l.isLt
  rcases (show (l : ℕ) + 1 = j + 1 ∨ j = (l : ℕ) + 1 + 1 ∨
      ((l : ℕ) + 1 ≠ j + 1 ∧ j ≠ (l : ℕ) + 1 + 1) by omega) with h | h | ⟨h, h'⟩
  · rw [h, H.punctureTwist_succ (by omega), map_mul, hκall j (by omega),
      hκall (j + 1) (by omega), SphereOrbifold.halfTwist_edge_succ]
  · subst h
    rw [H.punctureTwist_pred (by omega), map_mul, map_inv, hκall _ (by omega), hκall _ (by omega),
      SphereOrbifold.halfTwist_succ_edge]
  · rw [H.punctureTwist_of_ne hj (by omega) h h' (by omega) (by omega), hκall _ (by omega),
      SphereOrbifold.halfTwist_edge_of_ne (by omega) (by omega)]

end IsPlumbed

end Surface.GenusTwo
