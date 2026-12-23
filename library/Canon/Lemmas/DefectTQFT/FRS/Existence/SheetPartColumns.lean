/-
Ribbons with a free start carried by identifications of parts of world sheets.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.FreeStarts
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartPiece
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps

/-!
# Ribbons with a free start of parts

An identification of parts of two world sheets carries the coordinates of bulk fields, the framed
curves over the part, and with them the columns and the half twists.

## Main results

* `DefectTQFT.FRS.IsFieldChart.carry`, `DefectTQFT.FRS.LocalPart.IsColumnLift.carry`,
  `DefectTQFT.FRS.LocalPart.IsTwistFraming.carry`: coordinates, columns and twists carried.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}

namespace SheetPatch

variable (P : SheetPatch X Y)

omit [RightRigidCategory C] in
/-- The differential of the identification, times the line. -/
theorem hasMFDerivAt_prod {z : X.carrier × ℝ} (hz : z.1 ∈ P.toPart.source) :
    HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) z
      ((P.deriv z.1).prodMap (ContinuousLinearMap.id ℝ ℝ)) :=
  ((P.hasMFDerivAt hz).comp z (hasMFDerivAt_fst z)).prodMk (hasMFDerivAt_snd z)

omit [RightRigidCategory C] in
/-- The velocity of the image of a curve over the part. -/
theorem curveVelocity_comp {f : ℝ → X.carrier × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hm : (f s).1 ∈ P.toPart.source) :
    curveVelocity (fun u => (P.toPart (f u).1, (f u).2)) s =
      (P.deriv (f s).1 (curveVelocity f s).1, (curveVelocity f s).2) := by
  unfold curveVelocity
  erw [((P.hasMFDerivAt_prod hm).comp_hasMFDerivWithinAt _
    ((hf s hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).mfderivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt]
  rfl

omit [RightRigidCategory C] in
/-- A smooth curve over the part goes to a smooth curve. -/
theorem contMDiffOn_comp {f : ℝ → X.carrier × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ P.toPart.source) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun u => (P.toPart (f u).1, (f u).2)) (Icc 0 1) :=
  (P.isSmoothPart.smooth.comp (contMDiff_fst.comp_contMDiffOn hf) hm).prodMk
    (contMDiff_snd.comp_contMDiffOn hf)

omit [RightRigidCategory C] in
/-- A smooth framing of a curve over the part goes to one. -/
theorem isSmoothFraming_comp {f : ℝ → X.carrier × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ P.toPart.source) (h : Network.IsSmoothFraming f ν) :
    Network.IsSmoothFraming (fun u => (P.toPart (f u).1, (f u).2))
      (fun u => (P.deriv (f u).1 (ν u).1, (ν u).2)) := by
  refine ⟨?_, fun s hs => ?_⟩
  · have hopen : IsOpen (P.toPart.source ×ˢ (univ : Set ℝ)) :=
      P.toPart.open_source.prod isOpen_univ
    have hΨ : ContMDiffOn ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun y : X.carrier × ℝ => (P.toPart y.1, y.2)) (P.toPart.source ×ˢ univ) :=
      (P.isSmoothPart.smooth.comp contMDiffOn_fst fun _ hy => hy.1).prodMk contMDiffOn_snd
    refine ((hΨ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hopen.uniqueMDiffOn).comp h.1
      fun s hs => ⟨hm s hs, mem_univ _⟩).congr fun s hs => ?_
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show (P.deriv (f s).1 (ν s).1, (ν s).2) = mfderivWithin ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun y : X.carrier × ℝ => (P.toPart y.1, y.2))
        (P.toPart.source ×ˢ univ) (f s) (ν s)
    rw [mfderivWithin_of_isOpen hopen ⟨hm s hs, mem_univ _⟩]
    erw [(P.hasMFDerivAt_prod (hm s hs)).mfderiv]
    rfl
  · rw [P.curveVelocity_comp hf hs (hm s hs)]
    rw [LinearIndependent.pair_iff]
    intro a b e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    refine (LinearIndependent.pair_iff.1 (h.2 s hs)) a b (Prod.ext ?_ e2)
    refine (P.bijective_deriv (hm s hs)).1 (Eq.trans ?_ (e1.trans (map_zero _).symm))
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))

omit [RightRigidCategory C] in
/-- The germ of a carried boundary insertion is positive exactly if the old one is. -/
theorem isBoundaryPositive_bdry_iff (b : {b // X.bdryPt b ∈ P.toPart.source}) :
    IsBoundaryPositive Y.orientation (Y.bdryPt (P.bdry b).1) (Y.bdryVec (P.bdry b).1) ↔
      IsBoundaryPositive X.orientation (X.bdryPt b.1) (X.bdryVec b.1) := by
  obtain ⟨c, hc, hcv⟩ := P.bdry_vec b
  obtain ⟨σ, -, hσ⟩ := exists_sign_isBoundaryPositive Y.orientation (Y.bdryPt (P.bdry b).1)
  rw [← isBoundaryPositive_mfderiv_iff (P.isLocalDiffeomorphAt b.2) (P.preserves _ b.2)
    (X.bdryPt_boundary b.1), ← P.bdry_pt b, hσ, hσ]
  have e0 : ∀ i, tangentCoord (Y.bdryVec (P.bdry b).1) i = c * tangentCoord
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) P.toPart (X.bdryPt b.1) (X.bdryVec b.1)) i :=
    fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w i) hcv
  simp only [e0, mul_left_comm σ c, mul_eq_zero, hc.ne', false_or, mul_pos_iff_of_pos_left hc]
  rfl

end SheetPatch

omit [RightRigidCategory C] in
/-- The coordinates of a bulk field go to coordinates of the carried field. -/
theorem IsFieldChart.carry {p : X.Bulk} {Φ : ℝ × ℝ → X.carrier} {O : Set (ℝ × ℝ)}
    (h : IsFieldChart p Φ O) (P : SheetPatch X Y) (hO : MapsTo Φ O P.toPart.source) :
    IsFieldChart (P.bulk p) (P.toPart ∘ Φ) O := by
  have hd : ∀ q ∈ O, ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (P.toPart ∘ Φ) q v :
      EuclideanSpace ℝ (Fin 2)) = P.deriv (Φ q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ q v) := by
    intro q hq v
    rw [((P.hasMFDerivAt (hO hq)).comp q ((h.smooth.contMDiffAt
      (h.isOpen.mem_nhds hq)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    rfl
  refine ⟨h.isOpen, h.square, fun q hq q' hq' e => h.injOn hq hq'
    (P.toPart.injOn (hO hq) (hO hq') e), P.isSmoothPart.smooth.comp h.smooth hO, ?_, ?_,
    by rw [P.bulk_pt, ← h.origin]; rfl, ?_⟩
  · intro q hq
    have hi := h.mapsTo hq
    rw [← (𝓡∂ 2).compl_boundary] at hi ⊢
    exact fun hb => hi ((P.boundary_iff _ (hO hq)).1 hb)
  · intro q hq
    show IsPositivePair Y.orientation (P.toPart (Φ q))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (P.toPart ∘ Φ) q (1, 0) : EuclideanSpace ℝ (Fin 2))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (P.toPart ∘ Φ) q (0, 1) : EuclideanSpace ℝ (Fin 2))
    erw [hd q hq, hd q hq]
    exact P.isPositivePair (hO hq) (h.positive q hq)
  · obtain ⟨a, ha, hav⟩ := h.germ
    obtain ⟨c, hc, hcv⟩ := P.bulk_vec p
    refine ⟨a / c, div_pos ha hc, ?_⟩
    have h00 : ((0, 0) : ℝ × ℝ) ∈ O :=
      h.square (mk_mem_prod (left_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num)))
    refine (hd _ h00 (0, 1)).trans ?_
    rw [h.origin, hcv]
    refine (congrArg (P.deriv (X.bulkPt p)) hav).trans ((map_smul _ _ _).trans ?_)
    exact ((smul_smul (a / c) c (_ : EuclideanSpace ℝ (Fin 2))).trans
      (congrArg (· • _) (div_mul_cancel₀ a hc.ne'))).symm

namespace LocalPart

variable {n : ℕ} {pt : Fin n → X.carrier} {vec : Fin n → EuclideanSpace ℝ (Fin 2)}
  {out : Fin n → Bool} {col : Fin n → C} {L : LocalPart X n pt vec out col}

/-- A column over coordinates in the part goes to a column over the carried coordinates. -/
theorem IsColumnLift.carry {D : Double X} {D' : Double Y} {p : X.Bulk} {Φ : ℝ × ℝ → X.carrier}
    {O : Set (ℝ × ℝ)} {above : Bool} {r₀ : L.Inner} {f : ℝ → X.carrier × ℝ}
    {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} (h : L.IsColumnLift D p Φ O above r₀ f ν)
    (P : SheetPatch X Y) (hP : P.Matches D D') (hL : L.image ⊆ P.toPart.source)
    (hΦ : IsFieldChart p Φ O) (hO : MapsTo Φ O P.toPart.source) :
    (L.carry P hL).IsColumnLift D' (P.bulk p) (P.toPart ∘ Φ) O above r₀
      (fun u => (P.toPart (f u).1, (f u).2)) (fun u => (P.deriv (f u).1 (ν u).1, (ν u).2)) := by
  obtain ⟨hf, hν, hmem, hside, hinj, hend, ⟨t, ht, hvel⟩, hν1, hcol, hmark⟩ := h
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ P.toPart.source := fun s hs => by
    obtain ⟨q, hq, e⟩ := hmem s hs
    exact e ▸ hO hq
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨P.contMDiffOn_comp hf hm, P.isSmoothFraming_comp hf hm hν, fun s hs => ?_, hside, ?_, ?_,
    ⟨t, ht, ?_⟩, ?_, ?_, fun m' hm' e => ?_⟩
  · obtain ⟨q, hq, e⟩ := hmem s hs
    exact ⟨q, hq, congrArg P.toPart e⟩
  · intro a ha b hb e
    exact hinj ha hb (Prod.ext (P.toPart.injOn (hm a ha) (hm b hb) (congrArg Prod.fst e))
      (congrArg Prod.snd e :))
  · show (P.toPart (f 1).1, (f 1).2) = _
    rw [hend]
    rfl
  · have hcore : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun s => (L.core r₀ s, (0 : ℝ))) (Icc 0 1) :=
      (L.core_smooth r₀).prodMk contMDiffOn_const
    have e := P.curveVelocity_comp hcore h1 (hL (L.core_mem_image r₀ h1))
    rw [P.curveVelocity_comp hf h1 (hm 1 h1)]
    refine Eq.trans ?_ (congrArg (t • ·) e).symm
    rw [hvel, hend]
    exact Prod.ext (map_smul _ _ _) rfl
  · show (P.deriv (f 1).1 (ν 1).1, (ν 1).2) = _
    rw [hν1, map_zero]
  · obtain ⟨g, hgm, hg0, hg1, hproj, hheight, hbelow, hfr⟩ := hcol
    refine ⟨g, hgm, hg0, hg1, fun s hs => congrArg P.toPart (hproj s hs), ?_, fun s hs => ?_,
      fun s hs => ?_⟩
    · rw [P.bulk_pt, hP.height _ (P.bulk_source p)]
      exact hheight
    · rw [hP.height _ (hm s (Ioo_subset_Icc_self hs))]
      exact hbelow s hs
    · obtain ⟨a, b, hab, hb, hb0, hg⟩ := hfr s hs
      refine ⟨a, b, ?_, hb, fun hbz => hb0 hbz, hg⟩
      have hq : ((if above then (1 : ℝ) else 3) * g s, g s) ∈ O := hΦ.square (by
        have hgs : g s ∈ Icc (0 : ℝ) 1 := ⟨hg0 ▸ hgm h0 (Ioo_subset_Icc_self hs) hs.1.le,
          hg1 ▸ hgm (Ioo_subset_Icc_self hs) h1 hs.2.le⟩
        cases above <;>
          exact ⟨⟨mul_nonneg (by norm_num) hgs.1, by simp; nlinarith [hgs.2]⟩, hgs.1,
            hgs.2.trans one_le_two⟩)
      have hd := fun v : ℝ × ℝ => congrArg (fun D => D v) ((P.hasMFDerivAt (hO hq)).comp _
        ((hΦ.smooth.contMDiffAt (hΦ.isOpen.mem_nhds hq)).mdifferentiableAt
          (by simp)).hasMFDerivAt).mfderiv
      show P.deriv (f s).1 (ν s).1 = _
      rw [hproj s (Ioo_subset_Icc_self hs)]
      refine (congrArg (P.deriv _) hab).trans ((map_add _ _ _).trans ?_)
      exact congrArg₂ (· + ·) ((map_smul _ _ _).trans (congrArg (_ • ·) (hd _).symm))
        ((map_smul _ _ _).trans (congrArg (_ • ·) (hd _).symm))
  · have hp0 : (f 0).1 = X.bulkPt p := by
      obtain ⟨g, -, hg0, -, hproj, -⟩ := hcol
      rw [hproj 0 h0, hg0, mul_zero, hΦ.origin]
    obtain ⟨m, hmm, hmi, c, hc, hcv⟩ := hP.marks p m' hm' (by
      rw [e, P.bulk_pt, ← hp0])
    have hev := hmark m hmm (by
      rw [hmi, e, ← hp0])
    filter_upwards [hev] with s hs
    obtain ⟨hs1, β, hβ, hνs⟩ := hs
    refine ⟨by rw [P.bulk_pt, ← hs1], β / c, div_pos hβ hc, ?_⟩
    show P.deriv (f s).1 (ν s).1 = _
    rw [hs1, hcv]
    refine (congrArg (P.deriv (X.bulkPt p)) hνs).trans ((map_smul _ _ _).trans ?_)
    exact ((smul_smul (β / c) c (_ : EuclideanSpace ℝ (Fin 2))).trans
      (congrArg (· • _) (div_mul_cancel₀ β hc.ne'))).symm

/-- A half twist goes to a half twist. -/
theorem IsTwistFraming.carry {r : L.Inner} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : L.IsTwistFraming r ν) (P : SheetPatch X Y) (hL : L.image ⊆ P.toPart.source) :
    (L.carry P hL).IsTwistFraming r fun u => (P.deriv (L.core r u) (ν u).1, (ν u).2) := by
  obtain ⟨hν, ⟨⟨hν0, hν0'⟩, hlean, s₀, hs₀, hne⟩, hν1, hev⟩ := h
  have hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun s => (L.core r s, (0 : ℝ))) (Icc 0 1) :=
    (L.core_smooth r).prodMk contMDiffOn_const
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, L.core r s ∈ P.toPart.source := fun s hs =>
    hL (L.core_mem_image r hs)
  refine ⟨P.isSmoothFraming_comp hf hm hν,
    ⟨⟨?_, hν0'⟩, fun s hs => ?_, s₀, hs₀, fun e => hne ?_⟩, ?_, ?_⟩
  · show P.deriv _ (ν 0).1 = 0
    rw [hν0, map_zero]
  · rcases hlean s hs with hz | hpp
    · exact Or.inl (show P.deriv _ (ν s).1 = 0 by rw [hz, map_zero])
    · refine Or.inr ?_
      show IsPositivePair Y.orientation (P.toPart (L.core r s)) _
        (curveVelocity (fun u => (P.toPart (L.core r u), (0 : ℝ))) s).1
      rw [P.curveVelocity_comp hf (Ioo_subset_Icc_self hs) (hm s (Ioo_subset_Icc_self hs))]
      exact P.isPositivePair (hm s (Ioo_subset_Icc_self hs)) hpp
  · exact (P.bijective_deriv (hm s₀ (Ioo_subset_Icc_self hs₀))).1 (e.trans (map_zero _).symm)
  · show (P.deriv _ (ν 1).1, (ν 1).2) = _
    rw [hν1, map_zero]
  · filter_upwards [hev] with s hs
    show P.deriv _ (ν s).1 = 0
    rw [hs, map_zero]

end LocalPart

end DefectTQFT.FRS

end
