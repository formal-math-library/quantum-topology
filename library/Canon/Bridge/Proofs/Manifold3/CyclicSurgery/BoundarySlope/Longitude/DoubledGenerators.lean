/-
The surface of two halves tubed along one strand, with the other circles capped.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Defs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledHalves
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.Surface
import Canon.Lemmas.FundamentalGroup.AnnulusJoin
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.DoubledCapped

/-!
# The generators of two halves joined by a strand

Let the groups of the two halves be free so that the circles at the two ends of the strand `j`
are, up to one common inversion, the peripheral words `j` and `j + 1`.  Then the surface tubed
along the strand `i`, with the other circles capped, has the group of two copies of a surface
with a handle for each of the genus, joined along one circle, and it maps to the free product of
the closed surface groups as capping does on each half.

## Main results

* `CyclicSurgery.Split.DoubledHalves.exists_doubledGenerators`
-/

open Set Function Topology FundamentalGroup Surface Port.SurfaceWord
open Manifold3.CyclicSurgery.Tower

noncomputable section

namespace CyclicSurgery.Split.DoubledHalves

variable {M : Type} [TopologicalSpace M] [T2Space M] {S : Split M} (H : S.DoubledHalves)

/-- A half in a tubed surface. -/
def halfIncl (b : Bool) (l : ℕ) : C(H.half b, S.tubedAt l) :=
  ⟨Set.inclusion ((H.half_subset_surface b).trans subset_union_left), continuous_inclusion _⟩

omit [T2Space M] in
private theorem tubeMap_natCast_eq (k : ℕ) (u : Circle) : S.tubeMap (u, (k : ℝ)) = S.circle k u :=
  rfl

omit [T2Space M] in
/-- The two ends of a strand of the first piece, and where the annulus meets each half. -/
theorem tubeMap_mem_half_iff {i : ℕ} {p : Circle × ℝ}
    (hp : p.2 ∈ Icc ((2 * i + 1 : ℕ) : ℝ) ((2 * i + 1 : ℕ) + 1)) :
    (S.tubeMap p ∈ H.half true ↔ p.2 = (2 * i + 1 : ℕ)) ∧
      (S.tubeMap p ∈ H.half false ↔ p.2 = (2 * i + 1 : ℕ) + 1) := by
  have hT : S.circle (2 * i + 1) p.1 ∈ H.half true := by
    simpa [parity_simps] using H.circle_mem (2 * i + 1) p.1
  have hF : S.circle (2 * i + 1 + 1) p.1 ∈ H.half false := by
    simpa [parity_simps] using H.circle_mem (2 * i + 1 + 1) p.1
  have h0 : p.2 = (2 * i + 1 : ℕ) → S.tubeMap p = S.circle (2 * i + 1) p.1 := fun h => by
    rw [← tubeMap_natCast_eq, ← h]
  have h1 : p.2 = (2 * i + 1 : ℕ) + 1 → S.tubeMap p = S.circle (2 * i + 1 + 1) p.1 := fun h => by
    rw [← tubeMap_natCast_eq, Nat.cast_add_one, ← h]
  refine ⟨⟨fun h => ?_, fun h => h0 h ▸ hT⟩, ⟨fun h => ?_, fun h => h1 h ▸ hF⟩⟩
  · exact ((S.tubeMap_mem_surface_iff _ hp).1 (H.half_subset_surface _ h)).resolve_right
      fun e => disjoint_left.1 H.disjoint h (h1 e ▸ hF)
  · exact ((S.tubeMap_mem_surface_iff _ hp).1 (H.half_subset_surface _ h)).resolve_left
      fun e => disjoint_left.1 H.disjoint (h0 e ▸ hT) h

omit [T2Space M] in
/-- A circle as a loop in its half. -/
theorem exists_circle_in_half {k : ℕ} {b : Bool} (hk : decide (Odd k) = b) :
    ∃ f : C(Circle, H.half b), ∀ u, (f u : M) = S.circle k u :=
  ⟨⟨fun u => ⟨S.circle k u, hk ▸ H.circle_mem k u⟩, (S.circle k).continuous.subtype_mk _⟩,
    fun _ => rfl⟩

variable (y : ∀ b, H.half b) {m : ℕ} (hm : S.num = m + 1)
  (e : ∀ b, FundamentalGroup (H.half b) (y b) ≃*
    FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m)) (δ : ℤˣ)
  (he : ∀ (j : Fin (m + 1)) (f : C(Circle, H.half true)),
    (∀ u, (f u : M) = S.circle (2 * (j : ℕ) + 1) u) →
      RepresentsLoop ((e true).symm (peripheralWord H.genus m j ^ (δ : ℤ))) f)
  (he' : ∀ (j : Fin (m + 1)) (f : C(Circle, H.half false)),
    (∀ u, (f u : M) = S.circle (2 * (j : ℕ) + 2) u) →
      RepresentsLoop ((e false).symm (peripheralWord H.genus m (j + 1) ^ (δ : ℤ))) f)

include hm he he' in
/-- **Two halves joined by a strand, capped off it.** -/
theorem exists_doubledGenerators (i : Fin (m + 1)) (x : S.tubedAt (2 * (i : ℕ) + 1)) :
    let K := S.circleKernel x (S.otherCircles (2 * (i : ℕ) + 1))
    let C := PresentedGroup {orientableWord H.genus}
    ∃ (θB : FreeGroup ((Fin H.genus × Fin 2) ⊕ (Fin H.genus × Fin 2)) →*
        FundamentalGroup (S.tubedAt (2 * (i : ℕ) + 1)) x ⧸ K)
      (p : FundamentalGroup (S.tubedAt (2 * (i : ℕ) + 1)) x ⧸ K →* Monoid.Coprod C C)
      (ι : Bool → FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) →*
        FundamentalGroup (S.tubedAt (2 * (i : ℕ) + 1)) x),
      Surjective θB ∧ θB.ker = Subgroup.normalClosure {doubledRelator H.genus} ∧
      p.comp (θB.comp (FreeGroup.map Sum.inl)) =
        Monoid.Coprod.inl.comp (PresentedGroup.mk {orientableWord H.genus}) ∧
      p.comp (θB.comp (FreeGroup.map Sum.inr)) =
        Monoid.Coprod.inr.comp (PresentedGroup.mk {orientableWord H.genus}) ∧
      (∀ d, p (QuotientGroup.mk' K (ι true d)) = Monoid.Coprod.inl (capAll H.genus m d)) ∧
      (∀ d, p (QuotientGroup.mk' K (ι false d)) = Monoid.Coprod.inr (capAll H.genus m d)) ∧
      QuotientGroup.mk' K (ι true (peripheralWord H.genus m i)) =
        (θB (FreeGroup.map Sum.inl (orientableWord H.genus)))⁻¹ ∧
      ∀ b, ∃ q : Path (H.halfIncl b _ (y b)) x, ∀ d,
        ι b d = fundamentalGroupMulEquivOfPath q
          (FundamentalGroup.map (H.halfIncl b _) (y b) ((e b).symm d)) := by
  intro K C
  -- the annulus
  have hIcc : ∀ t : ℝ, ((2 * (i : ℕ) + 1 : ℕ) : ℝ) + max 0 (min 1 t) ∈
      Icc ((2 * (i : ℕ) + 1 : ℕ) : ℝ) (((2 * (i : ℕ) + 1 : ℕ) : ℝ) + 1) := fun t =>
    ⟨by linarith [le_max_left (0 : ℝ) (min 1 t)],
      by linarith [max_le zero_le_one (min_le_left (1 : ℝ) t)]⟩
  let a : C(Circle × ℝ, (S.tubedAt (2 * (i : ℕ) + 1))) :=
    ⟨fun p => ⟨S.tubeMap (p.1, ((2 * (i : ℕ) + 1 : ℕ) : ℝ) + max 0 (min 1 p.2)),
      Or.inr ⟨_, ⟨mem_univ _, hIcc p.2⟩, rfl⟩⟩,
      (S.continuous_tubeMap.comp (by fun_prop)).subtype_mk _⟩
  let A : Set (S.tubedAt (2 * (i : ℕ) + 1)) := Subtype.val ⁻¹' H.half true
  let B : Set (S.tubedAt (2 * (i : ℕ) + 1)) := Subtype.val ⁻¹' H.half false
  have ha : ∀ p ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1, (a p : M) =
      S.tubeMap (p.1, ((2 * (i : ℕ) + 1 : ℕ) : ℝ) + p.2) :=
    fun p hp => by
      show S.tubeMap (p.1, ((2 * (i : ℕ) + 1 : ℕ) : ℝ) + max 0 (min 1 p.2)) = _
      rw [min_eq_right hp.2.2, max_eq_right hp.2.1]
  have hinj : InjOn a (univ ×ˢ Icc 0 1) := fun p hp q hq h => by
    have h' := S.injOn_tubeMap (2 * (i : ℕ) + 1)
      ⟨mem_univ _, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
      ((ha p hp).symm.trans ((congrArg Subtype.val h).trans (ha q hq)))
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    exact Prod.ext h₁ (add_left_cancel h₂)
  have hA0 : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (a p ∈ A ↔ p.2 = 0) := fun p hp => by
    show (a p : M) ∈ H.half true ↔ _
    rw [ha p hp, (H.tubeMap_mem_half_iff ⟨by push_cast; linarith [hp.2.1],
      by push_cast; linarith [hp.2.2]⟩).1]
    simp
  have hB1 : ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, (a p ∈ B ↔ p.2 = 1) := fun p hp => by
    show (a p : M) ∈ H.half false ↔ _
    rw [ha p hp, (H.tubeMap_mem_half_iff ⟨by push_cast; linarith [hp.2.1],
      by push_cast; linarith [hp.2.2]⟩).2]
    simp
  have h0 : ∀ u, a (u, 0) ∈ A := fun u => (hA0 _ ⟨mem_univ _, by simp⟩).2 rfl
  have h1 : ∀ u, a (u, 1) ∈ B := fun u => (hB1 _ ⟨mem_univ _, by simp⟩).2 rfl
  have hsub : ∀ b, H.half b ⊆ S.tubedAt (2 * (i : ℕ) + 1) := fun b =>
    (H.half_subset_surface b).trans subset_union_left
  have hpc : ∀ b, IsPathConnected (Subtype.val ⁻¹' H.half b :
      Set (S.tubedAt (2 * (i : ℕ) + 1))) := fun b =>
    (H.isPathConnected b).preimage_coe (hsub b)
  have hAB : Disjoint A B := H.disjoint.preimage _
  have hcov : A ∪ B ∪ a '' (univ ×ˢ Icc 0 1) = univ := eq_univ_of_forall fun z => by
    rcases z.2 with hz | ⟨⟨u, t⟩, ⟨-, ht⟩, hz⟩
    · exact Or.inl (H.union.symm.subset hz)
    · have hp : (u, t - ((2 * (i : ℕ) + 1 : ℕ) : ℝ)) ∈ (univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 :=
        ⟨mem_univ _, sub_nonneg.2 ht.1, by linarith [ht.2]⟩
      refine Or.inr ⟨_, hp, Subtype.ext ?_⟩
      rw [ha _ hp, ← hz, add_sub_cancel]
      rfl
  have hAc : IsClosed A := (H.isClosed true).preimage continuous_subtype_val
  have hBc : IsClosed B := (H.isClosed false).preimage continuous_subtype_val
  -- the ends in the halves
  let cA : C(Circle, H.half true) := ⟨fun u => ⟨(a (u, 0) : M), h0 u⟩,
    (continuous_subtype_val.comp (a.continuous.comp (by fun_prop))).subtype_mk _⟩
  let cB : C(Circle, H.half false) := ⟨fun u => ⟨(a (u, 1) : M), h1 u⟩,
    (continuous_subtype_val.comp (a.continuous.comp (by fun_prop))).subtype_mk _⟩
  let rA : C(H.half true, A) := ⟨fun z => ⟨H.halfIncl true (2 * (i : ℕ) + 1) z, z.2⟩,
    (H.halfIncl true (2 * (i : ℕ) + 1)).continuous.subtype_mk _⟩
  let rB : C(H.half false, B) := ⟨fun z => ⟨H.halfIncl false (2 * (i : ℕ) + 1) z, z.2⟩,
    (H.halfIncl false (2 * (i : ℕ) + 1)).continuous.subtype_mk _⟩
  obtain ⟨qA, hqA⟩ := he i cA fun u => by
    show (a (u, 0) : M) = _
    rw [ha _ ⟨mem_univ _, by simp⟩]
    simp [← tubeMap_natCast_eq]
  obtain ⟨qB, hqB⟩ := he' i cB fun u => by
    show (a (u, 1) : M) = _
    rw [ha _ ⟨mem_univ _, by simp⟩]
    simp [← tubeMap_natCast_eq]
    ring_nf
  have : PathConnectedSpace (S.tubedAt (2 * (i : ℕ) + 1)) :=
    isPathConnected_iff_pathConnectedSpace.1
    (H.isPathConnected_tubedAt i)
  let γ : Path (a (1, 1 / 2)) x := PathConnectedSpace.somePath _ _
  let fA : FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) →*
      FundamentalGroup A (AnnulusJoin.endCircle h0 1) :=
    (FundamentalGroup.map rA (cA 1)).comp
      ((fundamentalGroupMulEquivOfPath qA).toMonoidHom.comp (e true).symm.toMonoidHom)
  let fB : FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) →*
      FundamentalGroup B (AnnulusJoin.endCircle h1 1) :=
    (FundamentalGroup.map rB (cB 1)).comp
      ((fundamentalGroupMulEquivOfPath qB).toMonoidHom.comp (e false).symm.toMonoidHom)
  have hbij : ∀ b (r : C(H.half b,
      (Subtype.val ⁻¹' H.half b : Set (S.tubedAt (2 * (i : ℕ) + 1))))),
      (∀ z, ((r z : (S.tubedAt (2 * (i : ℕ) + 1))) : M) = z) →
        ∀ w, Bijective (FundamentalGroup.map r w) := by
    intro b r hr w
    let φ : H.half b ≃ₜ
        (Subtype.val ⁻¹' H.half b : Set (S.tubedAt (2 * (i : ℕ) + 1))) :=
      { toFun := r
        invFun := fun z => ⟨z.1.1, z.2⟩
        left_inv := fun z => Subtype.ext (hr z)
        right_inv := fun z => Subtype.ext (Subtype.ext (hr _))
        continuous_toFun := r.continuous
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact map_homeomorph_bijective φ w
  have hfAs : Surjective fA := (hbij true rA (fun _ => rfl) _).surjective.comp
    ((fundamentalGroupMulEquivOfPath qA).surjective.comp (e true).symm.surjective)
  have hfBs : Surjective fB := (hbij false rB (fun _ => rfl) _).surjective.comp
    ((fundamentalGroupMulEquivOfPath qB).surjective.comp (e false).symm.surjective)
  have hfA : fA (peripheralWord H.genus m i ^ (δ : ℤ)) =
      circleClass (AnnulusJoin.endCircle h0) := by
    show FundamentalGroup.map rA (cA 1)
      (fundamentalGroupMulEquivOfPath qA ((e true).symm _)) = _
    rw [hqA]
    exact congrArg fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))
  have hfB : fB (peripheralWord H.genus m (i + 1) ^ (δ : ℤ)) =
      circleClass (AnnulusJoin.endCircle h1) := by
    show FundamentalGroup.map rB (cB 1)
      (fundamentalGroupMulEquivOfPath qB ((e false).symm _)) = _
    rw [hqB]
    exact congrArg fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))
  let E := fundamentalGroupMulEquivOfPath γ
  let iT : FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) →*
      FundamentalGroup (S.tubedAt (2 * (i : ℕ) + 1)) x :=
    E.toMonoidHom.comp ((AnnulusJoin.endHom h0).comp fA)
  let iF : FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) →*
      FundamentalGroup (S.tubedAt (2 * (i : ℕ) + 1)) x :=
    E.toMonoidHom.comp ((AnnulusJoin.endHom h1).comp fB)
  have hδ : ∀ z : FundamentalGroup (S.tubedAt (2 * (i : ℕ) + 1)) x, (z ^ (δ : ℤ)) ^ (δ : ℤ) = z :=
    fun z => by
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  have hglue : iT (peripheralWord H.genus m i) = iF (peripheralWord H.genus m (i + 1)) := by
    have h : iT (peripheralWord H.genus m i ^ (δ : ℤ)) =
        iF (peripheralWord H.genus m (i + 1) ^ (δ : ℤ)) := by
      show E (AnnulusJoin.endHom h0 (fA _)) = E (AnnulusJoin.endHom h1 (fB _))
      rw [hfA, hfB, AnnulusJoin.endHom_circleClass_eq hAc hinj hcov hAB hBc (hpc true) hA0 hB1
        (hpc false) h0 h1]
    rw [← hδ (iT _), ← hδ (iF _), ← map_zpow iT, ← map_zpow iF, h]
  have hgen : iT.range ⊔ iF.range = ⊤ := by
    rw [show iT.range = (AnnulusJoin.endHom h0).range.map E.toMonoidHom by
        rw [MonoidHom.range_comp, MonoidHom.range_comp, MonoidHom.range_eq_top.2 hfAs,
          ← MonoidHom.range_eq_map],
      show iF.range = (AnnulusJoin.endHom h1).range.map E.toMonoidHom by
        rw [MonoidHom.range_comp, MonoidHom.range_comp, MonoidHom.range_eq_top.2 hfBs,
          ← MonoidHom.range_eq_map], ← Subgroup.map_sup,
      AnnulusJoin.range_sup_range_eq_top hAc hinj hcov hAB hBc (hpc true) hA0 hB1 (hpc false) h0 h1]
    exact Subgroup.map_top_of_surjective _ E.surjective
  have hext : ∀ {G : Type} [Group G] (u v : FreeGroup ((Fin H.genus ⊕ Fin H.genus) ⊕ Fin m) →* G),
      u (peripheralWord H.genus m i) = v (peripheralWord H.genus m (i + 1)) →
        ∃ f : FundamentalGroup (S.tubedAt (2 * (i : ℕ) + 1)) x →* G,
          f.comp iT = u ∧ f.comp iF = v := by
    intro G _ u v huv
    have hinjA : Injective fA := (hbij true rA (fun _ => rfl) _).injective.comp
      ((fundamentalGroupMulEquivOfPath qA).injective.comp (e true).symm.injective)
    have hinjB : Injective fB := (hbij false rB (fun _ => rfl) _).injective.comp
      ((fundamentalGroupMulEquivOfPath qB).injective.comp (e false).symm.injective)
    let φA := MulEquiv.ofBijective fA ⟨hinjA, hfAs⟩
    let φB := MulEquiv.ofBijective fB ⟨hinjB, hfBs⟩
    obtain ⟨f, hfu, hfv⟩ := AnnulusJoin.exists_monoidHom hAc hinj hcov hAB hBc (hpc true) hA0 hB1
      (hpc false) h0 h1 (u.comp φA.symm.toMonoidHom) (v.comp φB.symm.toMonoidHom) (by
        rw [← hfA, ← hfB]
        show u (φA.symm (φA _)) = v (φB.symm (φB _))
        rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, map_zpow, map_zpow, huv])
    refine ⟨f.comp E.symm.toMonoidHom, MonoidHom.ext fun d => ?_, MonoidHom.ext fun d => ?_⟩
    · show f (E.symm (E (AnnulusJoin.endHom h0 (fA d)))) = u d
      rw [MulEquiv.symm_apply_apply, ← MonoidHom.comp_apply f, hfu]
      exact congrArg u (φA.symm_apply_apply d)
    · show f (E.symm (E (AnnulusJoin.endHom h1 (fB d)))) = v d
      rw [MulEquiv.symm_apply_apply, ← MonoidHom.comp_apply f, hfv]
      exact congrArg v (φB.symm_apply_apply d)
  -- the two images come from the halves along paths
  let pT : Path (H.halfIncl true (2 * (i : ℕ) + 1) (y true)) x :=
    (qA.map (H.halfIncl true (2 * (i : ℕ) + 1)).continuous).trans
      ((AnnulusJoin.endPath a 0).symm.trans γ)
  let pF : Path (H.halfIncl false (2 * (i : ℕ) + 1) (y false)) x :=
    (qB.map (H.halfIncl false (2 * (i : ℕ) + 1)).continuous).trans
      ((AnnulusJoin.endPath a 1).symm.trans γ)
  have hiT : ∀ d, iT d = fundamentalGroupMulEquivOfPath pT
      (FundamentalGroup.map (H.halfIncl true (2 * (i : ℕ) + 1)) (y true)
        ((e true).symm d)) := fun d => by
    show E (AnnulusJoin.endHom h0 (fA d)) = fundamentalGroupMulEquivOfPath
      ((qA.map (H.halfIncl true (2 * (i : ℕ) + 1)).continuous).trans
        ((AnnulusJoin.endPath a 0).symm.trans γ)) _
    refine Eq.trans ?_ (fundamentalGroupMulEquivOfPath_trans _ _ _).symm
    refine Eq.trans ?_
      (fundamentalGroupMulEquivOfPath_trans (AnnulusJoin.endPath a 0).symm γ _).symm
    refine congrArg E (congrArg (fundamentalGroupMulEquivOfPath (AnnulusJoin.endPath a 0).symm) ?_)
    exact ((map_comp_apply ⟨Subtype.val, continuous_subtype_val⟩ rA _ _).symm).trans
      (map_fundamentalGroupMulEquivOfPath (H.halfIncl true (2 * (i : ℕ) + 1)) qA _)
  have hiF : ∀ d, iF d = fundamentalGroupMulEquivOfPath pF
      (FundamentalGroup.map (H.halfIncl false (2 * (i : ℕ) + 1)) (y false)
        ((e false).symm d)) := fun d => by
    show E (AnnulusJoin.endHom h1 (fB d)) = fundamentalGroupMulEquivOfPath
      ((qB.map (H.halfIncl false (2 * (i : ℕ) + 1)).continuous).trans
        ((AnnulusJoin.endPath a 1).symm.trans γ)) _
    refine Eq.trans ?_ (fundamentalGroupMulEquivOfPath_trans _ _ _).symm
    refine Eq.trans ?_
      (fundamentalGroupMulEquivOfPath_trans (AnnulusJoin.endPath a 1).symm γ _).symm
    refine congrArg E (congrArg (fundamentalGroupMulEquivOfPath (AnnulusJoin.endPath a 1).symm) ?_)
    exact ((map_comp_apply ⟨Subtype.val, continuous_subtype_val⟩ rB _ _).symm).trans
      (map_fundamentalGroupMulEquivOfPath (H.halfIncl false (2 * (i : ℕ) + 1)) qB _)
  -- the kernel of the other circles
  have hrepT : ∀ (k : Fin (m + 1)) (f : C(Circle, H.half true)),
      (∀ u, (f u : M) = S.circle (2 * (k : ℕ) + 1) u) →
        RepresentsLoop (iT (peripheralWord H.genus m k) ^ (δ : ℤ))
          ((H.halfIncl true (2 * (i : ℕ) + 1)).comp f) :=
    fun k f hf => by
      rw [← map_zpow, hiT, representsLoop_mulEquivOfPath_iff]
      exact (he k f hf).map _
  have hrepF : ∀ (k : Fin (m + 1)) (f : C(Circle, H.half false)),
      (∀ u, (f u : M) = S.circle (2 * (k : ℕ) + 2) u) →
        RepresentsLoop (iF (peripheralWord H.genus m (k + 1)) ^ (δ : ℤ))
          ((H.halfIncl false (2 * (i : ℕ) + 1)).comp f) :=
    fun k f hf => by
      rw [← map_zpow, hiF, representsLoop_mulEquivOfPath_iff]
      exact (he' k f hf).map _
  have hoff : ∀ (k : Fin (m + 1)) (q : ℕ), q = 1 ∨ q = 2 →
      (2 * (k : ℕ) + q ∈ S.otherCircles (2 * (i : ℕ) + 1) ↔ k ≠ i) := fun k q hq => by
    have hk := k.2
    have hi := i.2
    show ¬ _ ≡ 2 * (i : ℕ) + 1 [MOD _] ∧ ¬ _ ≡ 2 * (i : ℕ) + 2 [MOD _] ↔ _
    rw [filledCircles_modEq (by omega) (by omega) hq (Or.inl rfl),
      filledCircles_modEq (by omega) (by omega) hq (Or.inr rfl), Ne, Fin.ext_iff]
    omega
  have hK : K = Subgroup.normalClosure ((fun k => iT (peripheralWord H.genus m k)) '' {i}ᶜ ∪
      (fun k => iF (peripheralWord H.genus m k)) '' {i + 1}ᶜ) := by
    set N := Subgroup.normalClosure ((fun k => iT (peripheralWord H.genus m k)) '' {i}ᶜ ∪
      (fun k => iF (peripheralWord H.genus m k)) '' {i + 1}ᶜ)
    refine le_antisymm ?_ (Subgroup.normalClosure_le_normal (union_subset ?_ ?_))
    · refine le_of_le_of_eq (S.circleKernel_le_of_representsLoop (QuotientGroup.mk' N)
        fun k hk f hf => ?_) (QuotientGroup.ker_mk' N)
      obtain ⟨k', ⟨j, hj, hk'⟩, hkk⟩ := exists_filledCircles_modEq S.num_pos k
      let j' : Fin (m + 1) := ⟨j, hm ▸ Finset.mem_range.1 hj⟩
      have hk'o : k' ∈ S.otherCircles (2 * (i : ℕ) + 1) :=
        ⟨fun h => hk.1 (hkk.trans h), fun h => hk.2 (hkk.trans h)⟩
      have hf' : ∀ u, (f u : M) = S.circle k' u := fun u => by
        rw [hf, S.circle_eq_of_modEq hkk]
      rcases hk' with rfl | rfl
      · obtain ⟨f', hf''⟩ := H.exists_circle_in_half (k := 2 * j + 1) (b := true)
          (by simp [parity_simps])
        have hji : j' ≠ i := (hoff j' 1 (Or.inl rfl)).1 hk'o
        refine ⟨iT (peripheralWord H.genus m j') ^ (δ : ℤ), ?_, (QuotientGroup.eq_one_iff _).2
          (zpow_mem (show iT (peripheralWord H.genus m j') ∈ N from
            Subgroup.subset_normalClosure (Or.inl ⟨j', hji, rfl⟩)) (δ : ℤ))⟩
        rw [show f = (H.halfIncl true (2 * (i : ℕ) + 1)).comp f' from
          ContinuousMap.ext fun u => Subtype.ext ((hf' u).trans (hf'' u).symm)]
        exact hrepT j' f' hf''
      · obtain ⟨f', hf''⟩ := H.exists_circle_in_half (k := 2 * j + 2) (b := false)
          (by simp [parity_simps])
        have hji : j' + 1 ≠ i + 1 := fun h => (hoff j' 2 (Or.inr rfl)).1 hk'o (add_right_cancel h)
        refine ⟨iF (peripheralWord H.genus m (j' + 1)) ^ (δ : ℤ), ?_,
          (QuotientGroup.eq_one_iff _).2 (zpow_mem (show iF (peripheralWord H.genus m (j' + 1)) ∈ N
            from Subgroup.subset_normalClosure (Or.inr ⟨j' + 1, hji, rfl⟩)) (δ : ℤ))⟩
        rw [show f = (H.halfIncl false (2 * (i : ℕ) + 1)).comp f' from
          ContinuousMap.ext fun u => Subtype.ext ((hf' u).trans (hf'' u).symm)]
        exact hrepF j' f' hf''
    · rintro _ ⟨k, hk, rfl⟩
      show iT _ ∈ K
      rw [← hδ (iT _)]
      refine zpow_mem ?_ _
      obtain ⟨f, hf⟩ := H.exists_circle_in_half (k := 2 * (k : ℕ) + 1) (b := true)
        (by simp [parity_simps])
      exact S.mem_circleKernel_of_representsLoop ((hoff k 1 (Or.inl rfl)).2 hk)
        ((H.halfIncl true (2 * (i : ℕ) + 1)).comp f) hf (hrepT k f hf)
    · rintro _ ⟨k, hk, rfl⟩
      show iF _ ∈ K
      rw [← hδ (iF _), ← sub_add_cancel k 1]
      refine zpow_mem ?_ _
      obtain ⟨f, hf⟩ := H.exists_circle_in_half (k := 2 * ((k - 1 : Fin (m + 1)) : ℕ) + 2)
        (b := false) (by simp [parity_simps])
      exact S.mem_circleKernel_of_representsLoop
        ((hoff (k - 1) 2 (Or.inr rfl)).2 fun h => hk (sub_eq_iff_eq_add.1 h))
        ((H.halfIncl false (2 * (i : ℕ) + 1)).comp f) hf (hrepF (k - 1) f hf)
  obtain ⟨θB, p, hθs, hθk, hpl, hpr, hpT, hpF, hW⟩ := exists_doubledCapped (MulEquiv.refl _)
    (c := fun k => peripheralWord H.genus m k) (fun k => rfl) iT iF i (i + 1) hglue hgen hext K hK
  refine ⟨θB, p, fun b => cond b iT iF, hθs, hθk, hpl, hpr, hpT, hpF, hW, fun b => ?_⟩
  cases b
  exacts [⟨pF, hiF⟩, ⟨pT, hiT⟩]

end CyclicSurgery.Split.DoubledHalves

end
