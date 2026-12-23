/-
Bases of the two halves over one basis of the surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.HalvesExist
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Frame
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# Bases of the halves

In a doubled split with the odd circles on the level `1` each half has the group of the surface,
by the map to it along the collar, and across an annulus of the second piece an even circle goes
to the loop of the next odd one.  So a basis of the first half in which the odd circles are the
peripheral words, up to one inversion, gives one basis of the surface and bases of both halves
over it, in which the even circle `2 j + 2` is the word `j + 1`.

## Main results

* `CyclicSurgery.IsBandSplit.half_eq`: the levels of the halves.
* `CyclicSurgery.IsBandSplit.exists_halfProj`: the groups of the halves.
* `CyclicSurgery.IsBandSplit.exists_halfBases`: the bases.
-/

open Set Function Topology FundamentalGroup Surface
open scoped unitInterval

noncomputable section

namespace CyclicSurgery.IsBandSplit

variable {M : Type} [TopologicalSpace M] {P : Split M} {C : Canon.TwoSidedCut M} {R : C(M, M)}
  (hD : IsBandSplit P C R) (H : P.DoubledHalves)

include hD in
/-- The odd circles are on the level `1` and the even ones on `-1`, so the halves are. -/
theorem half_eq (b : Bool) : H.half b = R ⁻¹' collarBand C {cond b 1 (-1)} := by
  have hsub : ∀ b, R ⁻¹' collarBand C {cond b 1 (-1)} ⊆ H.half b := fun b => by
    have hε : cond b (1 : ℝ) (-1) = -1 ∨ cond b (1 : ℝ) (-1) = 1 := by cases b <;> simp
    obtain ⟨k, hk, hk'⟩ : ∃ k : ℕ, decide (Odd k) = b ∧ (-1 : ℝ) ^ (k + 1) = cond b 1 (-1) := by
      cases b
      exacts [⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
    have hmem : P.circle k 1 ∈ R ⁻¹' collarBand C {cond b 1 (-1)} := hk' ▸ hD.circle_mem k 1
    have hcov : R ⁻¹' collarBand C {cond b 1 (-1)} ⊆ H.half b ∪ H.half (!b) := by
      refine (hD.preimage_level_subset hε).trans ?_
      cases b <;> simp [← H.union, union_comm]
    intro z hz
    refine (hcov hz).resolve_right fun hz' => ?_
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1
      (hD.isPathConnected_level _).isConnected.isPreconnected _ _ (H.isClosed b) (H.isClosed !b)
      hcov ⟨_, hmem, hk ▸ H.circle_mem k 1⟩ ⟨z, hz, hz'⟩
    cases b
    exacts [disjoint_left.1 H.disjoint hy' hy, disjoint_left.1 H.disjoint hy hy']
  refine (hsub b).antisymm' fun z hz => ?_
  have hz' := H.half_subset_surface b hz
  rw [hD.surface_eq] at hz'
  obtain ⟨⟨w, t⟩, ⟨-, ht⟩, hw⟩ := hz'
  have hlev : ∀ b', t = cond b' 1 (-1) → z ∈ H.half b' := fun b' h => hsub b' (by
    rw [mem_preimage, ← hw, ← h]
    exact (collar_mem_collarBand C).2 rfl)
  rw [mem_preimage, ← hw, collar_mem_collarBand, mem_singleton_iff]
  have htf := disjoint_left.1 H.disjoint
  cases b <;> rcases ht with rfl | rfl <;>
    first | rfl | exact (htf (hlev true rfl) hz).elim | exact (htf hz (hlev false rfl)).elim

include hD in
/-- **The groups of the halves.** The collar coordinate along the map gives each half the group of
the surface. -/
theorem exists_halfProj (hS : IsPathConnected C.surface) (hinj : Canon.IsPi1Injective C.surface)
    :
    ∃ pr : ∀ b, C(H.half b, C.surface),
      (∀ b z, C.collar (pr b z, cond b 1 (-1)) = R (z : M)) ∧
      ∀ b, ∃ y : H.half b, Bijective (FundamentalGroup.map (pr b) y) := by
  have hmem : ∀ b (z : H.half b), R (z : M) ∈ collarBand C {cond b 1 (-1)} := fun b z =>
    (hD.half_eq H b).subset z.2
  let down : ∀ a : ℝ, C(collarBand C {a}, C.surface) := fun a =>
    ⟨fun z => (C.coord ⟨z, image_subset_range _ _ z.2⟩).1,
      continuous_fst.comp (C.continuous_coord.comp (continuous_subtype_val.subtype_mk _))⟩
  have hdown : ∀ a (z : collarBand C {a}), C.collar (down a z, a) = z := fun a z => by
    obtain ⟨⟨w, t⟩, ⟨-, ht⟩, hz⟩ := z.2
    obtain rfl : t = a := ht
    have e : C.coord ⟨z, image_subset_range _ _ z.2⟩ = (w, t) :=
      C.isOpenEmbedding.injective ((C.collar_coord _).trans hz.symm)
    show C.collar ((C.coord ⟨z, _⟩).1, t) = z
    rw [e, hz]
  let pr : ∀ b, C(H.half b, C.surface) := fun b => (down _).comp
    ⟨fun z => ⟨R (z : M), hmem b z⟩,
      (R.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨pr, fun b z => hdown _ _, fun b => ?_⟩
  obtain ⟨e, he⟩ := hD.exists_section
  obtain ⟨w, hw⟩ := hS.nonempty
  set a : ℝ := cond b 1 (-1) with ha
  let y₁ : collarBand C {a} := ⟨C.collar (⟨w, hw⟩, a), (collar_mem_collarBand C).2 rfl⟩
  have hsub : R ⁻¹' collarBand C {a} = H.half b := (hD.half_eq H b).symm
  let η : H.half b ≃ₜ R ⁻¹' collarBand C {a} := Homeomorph.setCongr hsub.symm
  let y : H.half b := ⟨e y₁, hsub.subset (by rw [mem_preimage, he]; exact y₁.2)⟩
  refine ⟨y, ?_⟩
  let G : C(R ⁻¹' collarBand C {a}, collarBand C {a}) := ⟨fun z => ⟨R z, z.2⟩, by fun_prop⟩
  have hG : Bijective (FundamentalGroup.map G ⟨e y₁, by rw [mem_preimage, he]; exact y₁.2⟩) :=
    bijective_map_preimage_section he hD.homotopicRel.homotopic
      (hD.isPi1Injective_preimage _ (isPi1Injective_collarBand C (fun x => hinj x) a)) y₁
  let up : C(C.surface, collarBand C {a}) :=
    ⟨fun z => ⟨C.collar (z, a), (collar_mem_collarBand C).2 rfl⟩,
      (C.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  let δ : collarBand C {a} ≃ₜ C.surface :=
    { toFun := down a
      invFun := up
      left_inv := fun z => Subtype.ext (hdown a z)
      right_inv := fun z => congrArg Prod.fst (C.isOpenEmbedding.injective (hdown a (up z)) :
        (down a (up z), a) = (z, a))
      continuous_toFun := (down a).continuous
      continuous_invFun := up.continuous }
  have hfac : pr b = (δ : C(collarBand C {a}, C.surface)).comp
      (G.comp (η : C(H.half b, R ⁻¹' collarBand C {a}))) := rfl
  refine (congrArg Bijective (funext fun g => ?_ : (FundamentalGroup.map (pr b) y :
    FundamentalGroup (H.half b) y → _) = fun g => FundamentalGroup.map
      (δ : C(collarBand C {a}, C.surface)) _ (FundamentalGroup.map G _
        (FundamentalGroup.map (η : C(H.half b, R ⁻¹' collarBand C {a})) y g)))).mpr ?_
  · rw [← FundamentalGroup.map_comp_apply, ← FundamentalGroup.map_comp_apply]
    rfl
  · exact ((FundamentalGroup.map_homeomorph_bijective δ _).comp hG).comp
      (FundamentalGroup.map_homeomorph_bijective η y)

include hD in
/-- Across an annulus of the second piece neighbouring circles have homotopic images. -/
theorem homotopic_halfProj_circle {k : ℕ} (hk : Even k) {pr : ∀ b, C(H.half b, C.surface)}
    (hpr : ∀ b z, C.collar (pr b z, cond b 1 (-1)) = R (z : M))
    (f : C(Circle, H.half false)) (hf : ∀ u, (f u : M) = P.circle k u)
    (f' : C(Circle, H.half true)) (hf' : ∀ u, (f' u : M) = P.circle (k + 1) u) :
    ((pr false).comp f).Homotopic ((pr true).comp f') := by
  let γ : C(I × Circle, M) := ⟨fun p => P.tubeMap (p.2, (k : ℝ) + p.1),
    P.continuous_tubeMap.comp (by fun_prop)⟩
  have hmem : ∀ p, R (γ p) ∈ range C.collar := fun p => by
    have h : γ p ∈ P.pieceTwo := P.annulus_subset_pieceTwo hk
      ⟨_, ⟨trivial, by linarith [p.1.2.1], by linarith [p.1.2.2]⟩, rfl⟩
    rw [hD.pieceTwo_eq] at h
    exact image_subset_range _ _ h
  refine ⟨{
    toFun := fun p => (C.coord ⟨R (γ p), hmem p⟩).1
    continuous_toFun := continuous_fst.comp
      (C.continuous_coord.comp ((R.continuous.comp γ.continuous).subtype_mk _))
    map_zero_left := fun u => ?_
    map_one_left := fun u => ?_ }⟩
  · refine congrArg Prod.fst (C.isOpenEmbedding.injective ((C.collar_coord _).trans ?_) :
      C.coord ⟨R (γ (0, u)), hmem _⟩ = (pr false (f u), cond false 1 (-1)))
    rw [hpr, hf]
    show R (P.tubeMap (u, (k : ℝ) + ((0 : I) : ℝ))) = _
    rw [Icc.coe_zero, add_zero]
    rfl
  · refine congrArg Prod.fst (C.isOpenEmbedding.injective ((C.collar_coord _).trans ?_) :
      C.coord ⟨R (γ (1, u)), hmem _⟩ = (pr true (f' u), cond true 1 (-1)))
    rw [hpr, hf']
    show R (P.tubeMap (u, (k : ℝ) + ((1 : I) : ℝ))) = _
    rw [Icc.coe_one, ← Nat.cast_add_one]
    rfl

include hD in
/-- **The bases.** -/
theorem exists_halfBases (hS : IsPathConnected C.surface) (hinj : Canon.IsPi1Injective C.surface)
    (s : C.surface) {m : ℕ}
    (hm : P.num = m + 1) (δ : ℤˣ)
    (hbasis : ∀ y : H.half true, ∃ Φ : FundamentalGroup (H.half true) y ≃*
        FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m),
      ∀ (j : Fin (m + 1)) (f : C(Circle, H.half true)),
        (∀ u, (f u : M) = P.circle (2 * (j : ℕ) + 1) u) →
          RepresentsLoop (Φ.symm (peripheralWord H.genus m j ^ (δ : ℤ))) f) :
    ∃ (e₀ : FundamentalGroup C.surface s ≃* FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m))
      (y : ∀ b, H.half b)
      (e : ∀ b, FundamentalGroup (H.half b) (y b) ≃*
        FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m))
      (pr : ∀ b, C(H.half b, C.surface)) (q : ∀ b, Path (pr b (y b)) s),
      (∀ b z, C.collar (pr b z, cond b 1 (-1)) = R (z : M)) ∧
      (∀ b w, e b w =
        e₀ (fundamentalGroupMulEquivOfPath (q b) (FundamentalGroup.map (pr b) (y b) w))) ∧
      (∀ (j : Fin (m + 1)) (f : C(Circle, H.half true)),
        (∀ u, (f u : M) = P.circle (2 * (j : ℕ) + 1) u) →
          RepresentsLoop ((e true).symm (peripheralWord H.genus m j ^ (δ : ℤ))) f ∧
          RepresentsLoop (e₀.symm (peripheralWord H.genus m j ^ (δ : ℤ))) ((pr true).comp f)) ∧
      ∀ (j : Fin (m + 1)) (f : C(Circle, H.half false)),
        (∀ u, (f u : M) = P.circle (2 * (j : ℕ) + 2) u) →
          RepresentsLoop ((e false).symm (peripheralWord H.genus m (j + 1) ^ (δ : ℤ))) f := by
  obtain ⟨pr, hpr, hbij⟩ := hD.exists_halfProj H hS hinj
  choose y hy using hbij
  have : PathConnectedSpace C.surface := isPathConnected_iff_pathConnectedSpace.1 hS
  let q : ∀ b, Path (pr b (y b)) s := fun b => PathConnectedSpace.somePath _ _
  let π : ∀ b, FundamentalGroup (H.half b) (y b) ≃* FundamentalGroup C.surface s := fun b =>
    (MulEquiv.ofBijective _ (hy b)).trans (fundamentalGroupMulEquivOfPath (q b))
  obtain ⟨Φ, hΦ⟩ := hbasis (y true)
  let e₀ := (π true).symm.trans Φ
  let e : ∀ b, FundamentalGroup (H.half b) (y b) ≃*
      FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) := fun b => (π b).trans e₀
  -- the projection keeps and reflects representatives
  have hmap : ∀ b (w : FundamentalGroup (H.half b) (y b)) (f : C(Circle, H.half b)),
      RepresentsLoop w f → RepresentsLoop (π b w) ((pr b).comp f) := fun b w f hw =>
    (representsLoop_mulEquivOfPath_iff _).2 (hw.map (pr b))
  have hrefl : ∀ b (w : FundamentalGroup (H.half b) (y b)) (f : C(Circle, H.half b)),
      RepresentsLoop (π b w) ((pr b).comp f) → RepresentsLoop w f := fun b w f hw => by
    have := isPathConnected_iff_pathConnectedSpace.1 (H.isPathConnected b)
    obtain ⟨w₀, hw₀⟩ := exists_representsLoop (y b) f
    obtain ⟨c, hc⟩ := isConj_iff.1 ((hmap b w₀ f hw₀).isConj hw)
    refine hw₀.iff_isConj.2 (isConj_iff.2 ⟨(π b).symm c, (π b).injective ?_⟩)
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, hc]
  have htrue : ∀ w, e true w = Φ w := fun w => by simp [e, e₀]
  have hodd : ∀ (j : Fin (m + 1)) (f : C(Circle, H.half true)),
      (∀ u, (f u : M) = P.circle (2 * (j : ℕ) + 1) u) →
        RepresentsLoop ((e true).symm (peripheralWord H.genus m j ^ (δ : ℤ))) f ∧
        RepresentsLoop (e₀.symm (peripheralWord H.genus m j ^ (δ : ℤ))) ((pr true).comp f) :=
    fun j f hf => by
      have e1 : ∀ x, (e true).symm x = Φ.symm x := fun x =>
        (e true).symm_apply_eq.2 (by rw [htrue, Φ.apply_symm_apply])
      refine ⟨by rw [e1]; exact hΦ j f hf, ?_⟩
      have h := hmap true _ f (hΦ j f hf)
      exact h
  refine ⟨e₀, y, e, pr, q, hpr, fun b w => rfl, hodd, fun j f hf => hrefl false _ f ?_⟩
  -- the next odd circle
  have hfm : ∀ u, P.circle (2 * (j : ℕ) + 2 + 1) u ∈ H.half true := fun u => by
    have h := H.circle_mem (2 * (j : ℕ) + 2 + 1) u
    rwa [show decide (Odd (2 * (j : ℕ) + 2 + 1)) = true by simp [parity_simps]] at h
  let f' : C(Circle, H.half true) :=
    ⟨fun u => ⟨P.circle (2 * (j : ℕ) + 2 + 1) u, hfm u⟩, (P.circle _).continuous.subtype_mk hfm⟩
  have hnext : ∀ u, (f' u : M) = P.circle (2 * ((j + 1 : Fin (m + 1)) : ℕ) + 1) u := fun u => by
    show P.circle _ u = _
    refine DFunLike.congr_fun (P.circle_eq_of_modEq ?_) u
    rw [Fin.val_add_one]
    split_ifs with hj
    · rw [hj, Fin.val_last, hm, Nat.ModEq]
      rw [show 2 * m + 2 + 1 = 2 * 0 + 1 + 2 * (m + 1) by ring, Nat.add_mod_right]
    · rw [show 2 * (j : ℕ) + 2 + 1 = 2 * ((j : ℕ) + 1) + 1 by ring]
  refine RepresentsLoop.of_homotopic ?_
    (hD.homotopic_halfProj_circle H ⟨(j : ℕ) + 1, by ring⟩ hpr f hf f' fun _ => rfl).symm
  show RepresentsLoop (π false ((e false).symm _)) _
  rw [show π false ((e false).symm (peripheralWord H.genus m (j + 1) ^ (δ : ℤ))) =
    e₀.symm (peripheralWord H.genus m (j + 1) ^ (δ : ℤ)) by simp [e]]
  exact (hodd (j + 1) f' hnext).2

end CyclicSurgery.IsBandSplit

end
