import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Condition
import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Faces
import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Frozen

/-!
# Segments from the old inverse of a wall

A map of a family gives with the old inverse a segment of jets at each source.  That all of them
are good is what an approximation asks of a source, and it holds over a face where the map is an
approximation given on the face.

## Main definitions

* `CobordismSingularities.Extend.segmentJet Pr J h τ z`: the jet at the time `τ` of the segment.

## Main results

* `CobordismSingularities.Extend.isGoodJet_segment_iff`: good jets of a segment.
* `CobordismSingularities.Extend.isWallApproxOn_of_good`: good segments give an approximation.
* `CobordismSingularities.Extend.isGoodJet_segment_face`: approximations on faces have them.
-/

open Bundle Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

open StrataSmoothing (padTo padTo_apply)

variable {n k m l : ℕ} {K : Fin n → ℕ} {N : ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {i : Fin k} {W : ℝ} {β : Fin m}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {j : Fin ((i : ℕ) + 1)}

/-- The jet at the time `τ` of the segment from the old inverse to a map. -/
def segmentJet {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Pr : F × V → F →L[ℝ] F) (J : F × V → F × (F →L[ℝ] F × F))
    (h : F × V → F) (τ : ℝ) (z : F × V) : F × (F →L[ℝ] F × F) :=
  J z + τ • (memberJet Pr h z - J z)

/-- The zero vector of a link has no free part. -/
theorem freeVector_zero (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n)
    {s : TotalInf n l × (ℕ → ℝ)} (hs : s ∈ srcPoints p i β j) :
    freeVector p i β N j s 0 = 0 := by
  have h2 := (wallFun_smul_add (isRegularLink_toStructured hkn hX i j) hs hs rfl rfl 0 0).2
  simp only [zero_smul, add_zero] at h2
  funext d
  rw [freeVector, show (wallFun p i j β ((s.1, 0), (s.2, 0))).2 = 0 from congrArg Prod.snd h2]
  simp [restrictSeq, freePart_eq_indicator i.isLt.le]

/-- **Good jets of a segment**: the condition on the values and on the vectors of the link. -/
theorem isGoodJet_segment_iff (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n)
    (hroom : IsWallRoom X p i β R N)
    {Pr : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → (Fin N → ℝ) →L[ℝ] Fin N → ℝ}
    {J : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l →
      (Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ))}
    (hJ : IsWallJet p i W β N Pr J) {h : (Fin N → ℝ) × Ambient N n l → Fin N → ℝ}
    {s : TotalInf n l × (ℕ → ℝ)} (hs : s ∈ srcPoints p i β j)
    (hd : DifferentiableAt ℝ h (memberPoint p i W β N j s)) (τ : ℝ) :
    IsGoodJet X W R p β N j s (segmentJet (Pr j) (J j) h τ (memberPoint p i W β N j s)) ↔
      ∀ zS ∈ p.strata i.succ β, zS.1.1 = s.1 →
        let r := R zS.2.proj
        let e := padTo N r.N
          ((1 - τ) • restrictSeq N (linkEmb k i s.2) + τ • h (memberPoint p i W β N j s))
        (e, 0) ∈ r.O j ∧
        (∀ m' : Fin (i : ℕ), j ≤ m'.castSucc →
          W / 4 ≤ (linkBandCoords N i.isLt).radial m' (memberPoint p i W β N j s).1 →
            0 < (linkBandCoords r.N i.isLt).radial m' (r.R j (e, 0))) ∧
        ∀ u, ((s.1, 0), (s.2, u)) ∈ wallSource p i j β → u ≠ 0 →
          fderiv ℝ (fun y => r.R j (y, 0)) e (padTo N r.N ((1 - τ) • restrictSeq N (linkEmb k i u) +
            τ • fderiv ℝ h (memberPoint p i W β N j s) (freeVector p i β N j s u, 0))) ≠ 0 := by
  set z := memberPoint p i W β N j s
  have hfst : (segmentJet (Pr j) (J j) h τ z).1 =
      (1 - τ) • restrictSeq N (linkEmb k i s.2) + τ • h z := by
    show (J j z).1 + τ • (h z - (J j z).1) = _
    rw [hJ.fst j s hs, smul_sub, sub_smul, one_smul]
    abel
  have hsnd : ∀ v, ∃ u, ((s.1, 0), (s.2, u)) ∈ wallSource p i j β ∧
      Pr j z v = freeVector p i β N j s u ∧
      (segmentJet (Pr j) (J j) h τ z).2 v = ((1 - τ) • restrictSeq N (linkEmb k i u) +
        τ • fderiv ℝ h z (freeVector p i β N j s u, 0), v - Pr j z v) := by
    intro v
    obtain ⟨u, hu, hpr, hJv⟩ := hJ.exists_vector j s hs v
    refine ⟨u, hu, hpr, ?_⟩
    show (J j z).2 v + τ • ((memberJet (Pr j) h z).2 v - (J j z).2 v) = _
    rw [hJv, show (memberJet (Pr j) h z).2 v =
      (fderiv ℝ (fun y => h (y, z.2)) z.1 (Pr j z v), v - Pr j z v) from rfl, hpr, fderiv_member hd]
    refine Prod.ext ?_ ?_
    · show _ + τ • (fderiv ℝ h z (freeVector p i β N j s u, 0) - _) = _
      rw [smul_sub, sub_smul, one_smul]
      abel_nf
    · show _ + τ • (_ - _) = _
      rw [sub_self, smul_zero, add_zero]
  refine forall₂_congr fun zS _ => forall_congr' fun _ => ?_
  rw [hfst]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun hg u hu hne => ?_, fun hg v hv h2 => ?_⟩)
  · obtain ⟨u', hu', hpr, hval⟩ := hsnd (freeVector p i β N j s u)
    rw [hJ.proj_free j s hs u hu] at hpr hval
    obtain rfl := freeVector_injective hroom hu hu' hpr
    have := hg _ (fun h0 => hne (freeVector_injective hroom hu hs
      (h0.trans (freeVector_zero hX hkn hs).symm))) (by rw [hval]; exact sub_self _)
    rwa [hval] at this
  · obtain ⟨u, hu, hpr, hval⟩ := hsnd v
    rw [hval] at h2 ⊢
    refine hg u hu fun h0 => hv ?_
    rw [sub_eq_zero.1 h2, hpr, h0, freeVector_zero hX hkn hs]

/-- The first coordinates of a combination as a point of a smaller space. -/
theorem padTo_eq_restrict {r : ℕ} (w : Fin N → ℝ) :
    padTo N r w = fun c : Fin r => extendZero N w c :=
  funext fun c => padTo_apply w c

/-- **Good segments give an approximation** of the inverse of the wall. -/
theorem isWallApproxOn_of_good (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n)
    (hroom : IsWallRoom X p i β R N)
    {Pr : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → (Fin N → ℝ) →L[ℝ] Fin N → ℝ}
    {J : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l →
      (Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ))}
    (hJ : IsWallJet p i W β N Pr J)
    {O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l)}
    {F : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ}
    (hF : (linkBandCoords N i.isLt).IsBandFamily (fun _ _ => 1) (W / 2) O F)
    (hmem : ∀ j, memberSet p i W β N j ⊆ O j)
    (hgood : ∀ j, ∀ s ∈ srcPoints p i β j, ∀ τ ∈ Icc (0 : ℝ) 1,
      IsGoodJet X W R p β N j s (segmentJet (Pr j) (J j) (F j) τ (memberPoint p i W β N j s)))
    {G : Fin ((i : ℕ) + 1) → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
    (hG : ∀ j (a : ℕ → ℝ) (b : TotalInf n l), (restrictSeq N a, restrictPoint N b) ∈ O j →
      G j a b = extendMap N (F j) a b) :
    IsWallApproxOn X i R W p β G N O F := by
  refine ⟨hroom.le, hF.isOpen, hF.contDiffOn, hG,
    fun m' j hj q hq hb => hF.band m' j hj q hq (lt_of_lt_of_eq hb (mul_one _).symm), hF.support,
    fun j q hq => ?_⟩
  let s : TotalInf n l × (ℕ → ℝ) := (q.1.1, q.2.1)
  have hs : s ∈ srcPoints p i β j := mem_srcPoints hX hkn hq
  have hpt : (wallFun p i j β q).1 = (wallFun p i j β ((s.1, 0), (s.2, 0))).1 :=
    wallFun_fst_eq hq hs rfl rfl
  let x : Total N n l := (restrictSeq N (squashPoint k i W q.1.1).1, q.1.1.2)
  have hz : ((memberPoint p i W β N j s).1, x.toAmbient) = memberPoint p i W β N j s := rfl
  obtain ⟨h1, h2⟩ := extendZero_restrictSeq_free hroom hq
  refine ⟨(memberPoint p i W β N j s).1, restrictSeq N (linkEmb k i q.2.1), x,
    restrictSeq N (freePart k i (wallFun p i j β q).2),
    (congrArg (fun y => extendZero N (restrictSeq N (freePart k i y))) hpt).symm.trans h1, h2,
    (extendZero_restrictSeq_linkEmb hroom hq).1, (extendZero_restrictPoint_squash hroom hq).symm,
    hmem j ⟨s, hs, rfl⟩, fun x₀ hx τ hτ => ?_⟩
  obtain ⟨zS, hS, hz1, rfl⟩ := hx
  have hd := ((hF.contDiffOn j).contDiffAt ((hF.isOpen j).mem_nhds (hmem j ⟨s, hs, rfl⟩))
    ).differentiableAt (by simp)
  obtain ⟨he, hr, hv⟩ := (isGoodJet_segment_iff hX hkn hroom hJ hs hd τ).1 (hgood j s hs τ hτ)
    zS hS (congrArg Prod.fst hz1)
  rw [padTo_eq_restrict] at he hr hv
  refine ⟨he, hr, fun h0 hu => ?_⟩
  have hq0 : ((s.1, 0), (s.2, q.2.2)) = q := Prod.ext (Prod.ext rfl h0.symm) rfl
  have hv' := hv q.2.2 (hq0.symm ▸ hq) hu
  rw [padTo_eq_restrict, freeVector, hq0] at hv'
  rw [hz]
  refine fun h0' => hv' (Eq.trans ?_ h0')
  refine congrArg _ (funext fun c => ?_)
  have hc : (c : ℕ) < N := c.isLt.trans_le (hroom.width zS hS)
  simp [extendZero, restrictSeq, hc]

/-- **Over a face the segments to a map equal to an approximation given there are good.** -/
theorem isGoodJet_segment_face {p : X.toStructured.Tuple m K (l + 1)} (hX : ∀ i x, X.IsLink i x)
    (hkn : k ≤ n) (hroom : IsWallRoom X p i β R N)
    {Pr : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n (l + 1) → (Fin N → ℝ) →L[ℝ] Fin N → ℝ}
    {J : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n (l + 1) →
      (Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ))}
    (hJ : IsWallJet p i W β N Pr J) {a : Fin (l + 2)}
    {G : Fin ((i : ℕ) + 1) → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
    {O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l)}
    {F : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ}
    (hF : IsWallApproxOn X i R W (p.spatial a.succAbove) β G N O F)
    {Z : Set ((Fin N → ℝ) × Ambient N n (l + 1))}
    {e : (Fin N → ℝ) × Ambient N n (l + 1) → Fin N → ℝ} (hZ : IsOpen Z)
    (he : ContDiffOn ℝ ∞ e Z)
    (heq : ∀ z ∈ Z, z.2 ∈ faceSet a →
      (z.1, facePull a z.2) ∈ O j ∧ e z = F j (z.1, facePull a z.2))
    {s : TotalInf n (l + 1) × (ℕ → ℝ)} (hs : s ∈ srcPoints p i β j)
    (hsZ : memberPoint p i W β N j s ∈ Z)
    (ha : (memberPoint p i W β N j s).2 ∈ faceSet a) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsGoodJet X W R p β N j s (segmentJet (Pr j) (J j) e τ (memberPoint p i W β N j s)) := by
  obtain ⟨z, hzdef⟩ : ∃ z, z = memberPoint p i W β N j s := ⟨_, rfl⟩
  have hd : DifferentiableAt ℝ e z :=
    (he.contDiffAt (hZ.mem_nhds (hzdef ▸ hsZ))).differentiableAt (by simp)
  refine (isGoodJet_segment_iff hX hkn hroom hJ hs (hzdef ▸ hd) τ).2 fun zS hS h1 => ?_
  rw [← hzdef]
  obtain ⟨t, ht, htp, hsrc⟩ := exists_face_source ha
  have key : ∀ w, ((s.1, 0), (s.2, w)) ∈ wallSource p i j β → ∀ τ ∈ Icc (0 : ℝ) 1,
      let r := R zS.2.proj
      let y := padTo N r.N ((1 - τ) • restrictSeq N (linkEmb k i s.2) + τ • e z)
      (y, 0) ∈ r.O j ∧
      (∀ m' : Fin (i : ℕ), j ≤ m'.castSucc →
        W / 4 ≤ (linkBandCoords N i.isLt).radial m' z.1 →
          0 < (linkBandCoords r.N i.isLt).radial m' (r.R j (y, 0))) ∧
      (w ≠ 0 → fderiv ℝ (fun y => r.R j (y, 0)) y (padTo N r.N
        ((1 - τ) • restrictSeq N (linkEmb k i w) +
          τ • fderiv ℝ e z (freeVector p i β N j s w, 0))) ≠ 0) := by
    intro w hw τ hτ
    obtain ⟨hq, hval⟩ := hsrc w hw
    obtain ⟨y, y', x, v, h1', h2, h3, h4, hO, hx₀⟩ := hF.source j _ hq
    have hN : ∀ {v : Fin N → ℝ} {f : ℕ → ℝ}, extendZero N v = f → v = restrictSeq N f :=
      fun {v f} h => funext fun c => by simp [restrictSeq, ← h, extendZero]
    rw [hval] at h1' h2
    have hy : y = z.1 := by
      rw [hN h1', hzdef, wallFun_fst_eq hw hs rfl rfl]
      rfl
    have hy' : y' = restrictSeq N (linkEmb k i s.2) := hN h3
    have hv : v = freeVector p i β N j s w := hN h2
    have hx : x.toAmbient = facePull a z.2 := by
      rw [hzdef, ← htp, show squashPoint k i W (((t, 0), (s.2, w)) :
        FamilyVector n l × PointVector).1.1 = x.toInf from h4]
      exact Prod.ext (funext fun c => by simp [restrictPoint, restrictSeq, Total.toInf,
        Total.toAmbient, extendZero]) rfl
    subst hy hy' hv
    rw [hx] at hO hx₀
    obtain ⟨zS', hS', hz', -⟩ := mem_wallSource_iff.1 hq
    have hlab : zS'.2.proj = zS.2.proj := proj_eq (p.2.1 i.succ) β
      (show GraphInf.map a.succAbove zS' ∈ p.strata i.succ β from hS') hS (by
        show TotalInf.map a.succAbove zS'.1.1 = _
        rw [show zS'.1.1 = t from congrArg Prod.fst hz', ht, h1])
    obtain ⟨hO', hr, hvec⟩ := hx₀ zS.2.proj ⟨zS', hS', hz', hlab⟩ τ hτ
    have hez : z ∈ Z := hzdef ▸ hsZ
    have hval' := (heq z hez (hzdef ▸ ha)).2
    rw [← hval', ← padTo_eq_restrict] at hO' hr hvec
    refine ⟨hO', hr, fun hne h0 => hvec rfl hne (Eq.trans (congrArg _ ?_) h0)⟩
    have hfib : fderiv ℝ e z (freeVector p i β N j s w, 0) =
        fderiv ℝ (F j) (z.1, facePull a z.2) (freeVector p i β N j s w, 0) := by
      have h5 : (fun y => e (y, z.2)) =ᶠ[𝓝 z.1] fun y => F j (y, facePull a z.2) :=
        eventually_of_mem ((hZ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hez)
          fun y hy => (heq (y, z.2) hy (hzdef ▸ ha)).2
      have h6 := fderiv_member (((hF.contDiffOn j).contDiffAt
        ((hF.isOpen j).mem_nhds hO)).differentiableAt (by simp))
      have h7 := fderiv_member hd
      rw [h5.fderiv_eq, h6] at h7
      exact (DFunLike.congr_fun h7 (freeVector p i β N j s w)).symm
    funext c
    have hc : (c : ℕ) < N := c.isLt.trans_le (hroom.width zS hS)
    rw [hfib]
    simp [padTo_apply, extendZero, restrictSeq, hc]
  exact ⟨(key 0 hs τ hτ).1, (key 0 hs τ hτ).2.1, fun u hu => (key u hu τ hτ).2.2⟩

end CobordismSingularities.Extend
