import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Member

/-!
# Approximations in more coordinates and over maps of simplices

An approximation given in `N` coordinates is one in any larger number, and composed with a map of
extended simplices it approximates the inverses of the walls of the pulled back bordism.

## Main results

* `CobordismSingularities.Extend.wallFun_spatial`: the identifications of a pulled back bordism.
* `CobordismSingularities.Extend.IsWallApproxOn.mono`: more coordinates.
* `CobordismSingularities.Extend.IsWallApprox.comap`: maps of extended simplices.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

open StrataSmoothing (padTo padTo_apply extendZero_padTo_of_le padTo_padTo)

variable {n k m l l' : ℕ} {K : Fin n → ℕ}

section Spatial

variable {X : StructuredShape n k} (p : X.Tuple m K l) (φ : Fin (l' + 1) → Fin (l + 1)) {i : Fin k}
  {j : Fin ((i : ℕ) + 1)} {β : Fin m}

/-- The sources of the walls of a pulled back bordism. -/
theorem mem_wallSource_spatial {q : FamilyVector n l' × PointVector} :
    q ∈ wallSource (p.spatial φ) i j β ↔ mapSource φ q ∈ wallSource p i j β := by
  rw [mem_wallSource_iff, mem_wallSource_iff]
  constructor
  · rintro ⟨zS, hS, h1, hv⟩
    exact ⟨GraphInf.map φ zS, hS,
      congrArg (fun w : FamilyVector n l' => (TotalInf.map φ w.1, w.2)) h1, hv⟩
  · rintro ⟨zS, hS, h1, hv⟩
    refine ⟨(q.1, zS.2), ?_, rfl, hv⟩
    exact (Prod.ext h1 rfl : zS = GraphInf.map φ (q.1, zS.2)) ▸ hS

/-- **The identifications of a pulled back bordism.** -/
theorem wallFun_spatial {q : FamilyVector n l' × PointVector}
    (hq : q ∈ wallSource (p.spatial φ) i j β) :
    wallFun (p.spatial φ) i j β q = wallFun p i j β (mapSource φ q) :=
  ((mem_walls_iff.1 (show (mapSource φ q, wallFun (p.spatial φ) i j β q) ∈ p.walls i j β from
    (mem_walls_iff (p := p.spatial φ)).2 ⟨hq, rfl⟩)).2).symm

end Spatial

section Mono

variable {k' : ℕ} {i : ℕ} {N N' : ℕ}

/-- Padding commutes with keeping coordinates. -/
theorem padTo_keepCoords (N N' : ℕ) (A : Set ℕ) (v : Fin N → ℝ) :
    padTo N N' (keepCoords N A v) = keepCoords N' A (padTo N N' v) := by
  classical
  funext c
  simp only [padTo_apply, keepCoords_apply]
  unfold extendZero
  split_ifs with h h' <;> simp_all [keepCoords_apply]

/-- The coordinates that padding drops and restores. -/
theorem padTo_padTo_apply (N N' : ℕ) (v : Fin N' → ℝ) (c : Fin N') :
    padTo N N' (padTo N' N v) c = if (c : ℕ) < N then v c else 0 := by
  simp only [padTo_apply]
  unfold extendZero
  split_ifs with h
  · rw [padTo_apply]
    exact dif_pos c.isLt
  · rfl

/-- A radial coordinate below `N` is kept by padding. -/
theorem radialFunctional_padTo {m' : ℕ} (h : k' ≤ N) (hk : m' < k') (v : Fin N' → ℝ) :
    radialFunctional N k' m' (padTo N' N v) = radialFunctional N' k' m' v := by
  simp only [radialFunctional_apply]
  have hr : radialCoord k' m' < N := by
    unfold radialCoord
    omega
  rw [extendZero, dif_pos hr, padTo_apply]

end Mono

variable {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x} {W : ℝ}
  {p : X.toStructured.Tuple m K l}

/-- **An approximation in more coordinates.** -/
theorem IsWallApproxOn.mono {β : Fin m}
    {G : Fin ((i : ℕ) + 1) → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ} {N N' : ℕ}
    {O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l)}
    {F : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ}
    (h : IsWallApproxOn X i R W p β G N O F) (hN : N ≤ N') :
    ∃ O' F', IsWallApproxOn X i R W p β G N' O' F' := by
  let cut : (Fin N' → ℝ) × Ambient N' n l →L[ℝ] (Fin N → ℝ) × Ambient N n l :=
    (padTo N' N).prodMap ((padTo N' N).prodMap (ContinuousLinearMap.id ℝ _))
  let keep : (Fin N' → ℝ) × Ambient N' n l →L[ℝ] (Fin N' → ℝ) :=
    (ContinuousLinearMap.id ℝ (Fin N' → ℝ) - (padTo N N').comp (padTo N' N)).comp
      (ContinuousLinearMap.fst ℝ (Fin N' → ℝ) (Ambient N' n l))
  let F' : Fin ((i : ℕ) + 1) → (Fin N' → ℝ) × Ambient N' n l → Fin N' → ℝ := fun j z =>
    padTo N N' (F j (cut z)) + keep z
  have hF' : ∀ j z (c : Fin N'), F' j z c = if h : (c : ℕ) < N then F j (cut z) ⟨c, h⟩
      else z.1 c := by
    intro j z c
    show padTo N N' (F j (cut z)) c + (z.1 c - padTo N N' (padTo N' N z.1) c) = _
    rw [padTo_padTo_apply, padTo_apply, extendZero]
    split_ifs with hc <;> simp
  have hrad : ∀ (m' : Fin (i : ℕ)) (v : Fin N' → ℝ),
      (linkBandCoords N i.isLt).radial m' (padTo N' N v) =
        (linkBandCoords N' i.isLt).radial m' v := fun m' v =>
    radialFunctional_padTo h.le (m'.isLt.trans i.isLt) v
  have hproj : ∀ (m' : Fin (i : ℕ)) (v : Fin N' → ℝ),
      padTo N' N ((linkBandCoords N' i.isLt).proj m' v) =
        (linkBandCoords N i.isLt).proj m' (padTo N' N v) := fun m' v => padTo_keepCoords ..
  refine ⟨fun j => cut ⁻¹' O j, F', ?_⟩
  refine ⟨h.le.trans hN, fun j => (h.isOpen j).preimage cut.continuous, fun j => ?_,
    fun j a b hb => ?_, fun m' j hj z hz hband => ?_, fun m' z hz hp => ?_, fun j q hq => ?_⟩
  · exact ((padTo N N').contDiff.comp_contDiffOn ((h.contDiffOn j).comp cut.contDiff.contDiffOn
      fun z hz => hz)).add keep.contDiff.contDiffOn
  · have hcut : cut (restrictSeq N' a, restrictPoint N' b) = (restrictSeq N a, restrictPoint N b) :=
      Prod.ext (funext fun c => (padTo_apply _ c).trans (dif_pos (c.isLt.trans_le hN)))
        (Prod.ext (funext fun c => (padTo_apply _ c).trans (dif_pos (c.isLt.trans_le hN))) rfl)
    rw [h.eq j a b (show (_, _) ∈ O j from hcut ▸ (hb :))]
    funext c
    simp only [extendMap]
    by_cases hc : c < N
    · rw [dif_pos hc, dif_pos (hc.trans_le hN), hF', dif_pos hc, hcut]
    · rw [dif_neg hc]
      by_cases hc' : c < N'
      · rw [dif_pos hc', hF', dif_neg hc]
        rfl
      · rw [dif_neg hc']
  · obtain ⟨h1, h2⟩ := h.band m' j hj (cut z) hz (by
      show |(linkBandCoords N i.isLt).radial m' (padTo N' N z.1)| < W / 2
      rw [hrad]
      exact hband)
    have hc : cut ((linkBandCoords N' i.isLt).proj m' z.1, z.2) =
        ((linkBandCoords N i.isLt).proj m' (cut z).1, (cut z).2) := Prod.ext (hproj m' z.1) rfl
    refine ⟨show cut _ ∈ O m'.succ from hc ▸ h1, funext fun c => ?_⟩
    simp only [BandCoords.replace, Pi.add_apply, Pi.sub_apply, hF', hc]
    split_ifs with hlt
    · rw [h2]
      simp only [BandCoords.replace, Pi.add_apply, Pi.sub_apply]
      rw [show (linkBandCoords N i.isLt).proj m' (cut z).1 =
        padTo N' N ((linkBandCoords N' i.isLt).proj m' z.1) from (hproj m' z.1).symm]
      show (padTo N' N z.1) _ + (_ - padTo N' N _ _) = _
      simp only [padTo_apply, extendZero, c.isLt, dif_pos]
    · abel
  · have hc : (linkBandCoords N i.isLt).proj m' (cut z).1 = (cut z).1 := by
      show (linkBandCoords N i.isLt).proj m' (padTo N' N z.1) = padTo N' N z.1
      rw [← hproj m' z.1, hp]
    have h1 := h.support m' (cut z) hz hc
    funext c
    show keepCoords N' _ _ c = _
    rw [keepCoords_apply]
    split_ifs with hs
    · rfl
    rw [hF']
    split_ifs with hlt
    · have h2 := congrFun h1 ⟨c, hlt⟩
      change keepCoords N _ _ _ = _ at h2
      rw [keepCoords_apply, if_neg hs] at h2
      exact h2
    · have h2 := congrFun hp c
      change keepCoords N' _ _ c = _ at h2
      rw [keepCoords_apply, if_neg hs] at h2
      exact h2
  · obtain ⟨y, y', x, v, h1, h2, h3, h4, hO, hx₀⟩ := h.source j q hq
    have hpad := fun w : Fin N → ℝ => extendZero_padTo_of_le hN w
    let x' : Total N' n l := (padTo N N' x.1, x.2)
    have hcut : cut (padTo N N' y, x'.toAmbient) = (y, x.toAmbient) :=
      Prod.ext (padTo_padTo hN y) (Prod.ext (padTo_padTo hN x.1) rfl)
    have hval : F' j (padTo N N' y, x'.toAmbient) = padTo N N' (F j (y, x.toAmbient)) := by
      funext c
      rw [hF', hcut, padTo_apply, extendZero]
      split_ifs with hc
      · rfl
      · exact (padTo_apply y c).trans (dif_neg hc)
    refine ⟨padTo N N' y, padTo N N' y', x', padTo N N' v, (hpad y).trans h1, (hpad v).trans h2,
      (hpad y').trans h3, h4.trans (Prod.ext (hpad x.1).symm rfl), ?_, fun x₀ hx τ hτ => ?_⟩
    · show cut _ ∈ O j
      rw [hcut]
      exact hO
    obtain ⟨he, hr, hd⟩ := hx₀ x₀ hx τ hτ
    have heq : extendZero N' ((1 - τ) • padTo N N' y' + τ • F' j (padTo N N' y, x'.toAmbient)) =
        extendZero N ((1 - τ) • y' + τ • F j (y, x.toAmbient)) := by
      rw [hval, ← map_smul, ← map_smul, ← map_add, hpad]
    simp only [heq]
    refine ⟨he, fun m' hj hge => hr m' hj ?_, fun h0 hu => ?_⟩
    · have := hrad m' (padTo N N' y)
      rw [padTo_padTo hN] at this
      rwa [this]
    · have hfd : fderiv ℝ (F' j) (padTo N N' y, x'.toAmbient) (padTo N N' v, 0) =
          padTo N N' (fderiv ℝ (F j) (y, x.toAmbient) (v, 0)) := by
        have hd' : HasFDerivAt (F' j) ((padTo N N').comp
            ((fderiv ℝ (F j) (y, x.toAmbient)).comp cut) + keep) (padTo N N' y, x'.toAmbient) := by
          refine ((padTo N N').hasFDerivAt.comp _ (HasFDerivAt.comp _ ?_ cut.hasFDerivAt)).add
            keep.hasFDerivAt
          rw [hcut]
          exact (((h.contDiffOn j).contDiffAt ((h.isOpen j).mem_nhds hO)).differentiableAt
            (by simp)).hasFDerivAt
        rw [hd'.fderiv]
        show padTo N N' (fderiv ℝ (F j) (y, x.toAmbient) (padTo N' N (padTo N N' v),
          padTo N' N 0, 0)) + (padTo N N' v - padTo N N' (padTo N' N (padTo N N' v))) = _
        rw [padTo_padTo hN, sub_self, add_zero, map_zero]
        rfl
      simp only [hfd, hpad]
      exact hd h0 hu

/-- **An approximation composed with a map of extended simplices** approximates the inverses of
the walls of the pulled back bordism. -/
theorem IsWallApprox.comap {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
    (h : IsWallApprox X i R W p G) (φ : Fin (l' + 1) → Fin (l + 1)) :
    IsWallApprox X i R W (p.spatial φ) fun j β a b => G j β a (TotalInf.map φ b) := by
  intro β
  obtain ⟨N, O, F, hF⟩ := h β
  let mapAmb : (Fin N → ℝ) × Ambient N n l' →L[ℝ] (Fin N → ℝ) × Ambient N n l :=
    (ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ _).prodMap
      ((ContinuousLinearMap.id ℝ _).prodMap (ExtSimplex.pushforward φ)))
  refine ⟨N, fun j => mapAmb ⁻¹' O j, fun j z => F j (mapAmb z), hF.le,
    fun j => (hF.isOpen j).preimage mapAmb.continuous,
    fun j => (hF.contDiffOn j).comp mapAmb.contDiff.contDiffOn fun z hz => hz,
    fun j a b hb => hF.eq j a (TotalInf.map φ b) hb,
    fun m' j hj z hz hb => hF.band m' j hj (mapAmb z) hz hb,
    fun m' z hz hp => hF.support m' (mapAmb z) hz hp, fun j q hq => ?_⟩
  obtain ⟨y, y', x, v, h1, h2, h3, h4, hO, hx₀⟩ :=
    hF.source j _ ((mem_wallSource_spatial p φ).1 hq)
  rw [← wallFun_spatial p φ hq] at h1 h2
  let x' : Total N n l' := (x.1, q.1.1.2)
  have hx2 : x.2 = (q.1.1.2.1, ExtSimplex.map φ q.1.1.2.2) := (congrArg Prod.snd h4 :).symm
  have hmap : mapAmb (y, x'.toAmbient) = (y, x.toAmbient) :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext (congrArg (fun z => z.1) hx2).symm
      (congrArg (fun z => z.2.1) hx2).symm))
  refine ⟨y, y', x', v, h1, h2, h3, Prod.ext (congrArg Prod.fst h4 :) rfl, ?_,
    fun x₀ hx τ hτ => ?_⟩
  · show mapAmb _ ∈ O j
    rw [hmap]
    exact hO
  obtain ⟨he, hr, hd⟩ := hx₀ x₀ (by
    obtain ⟨zS, hS, hz1, hz2⟩ := hx
    exact ⟨GraphInf.map φ zS, hS,
      congrArg (fun w : FamilyVector n l' => (TotalInf.map φ w.1, w.2)) hz1, hz2⟩) τ hτ
  simp only [hmap]
  refine ⟨he, hr, fun h0 hu => ?_⟩
  have hd' : HasFDerivAt (fun z => F j (mapAmb z))
      ((fderiv ℝ (F j) (y, x.toAmbient)).comp mapAmb) (y, x'.toAmbient) := by
    refine HasFDerivAt.comp _ ?_ mapAmb.hasFDerivAt
    rw [hmap]
    exact (((hF.contDiffOn j).contDiffAt ((hF.isOpen j).mem_nhds hO)).differentiableAt
      (by simp)).hasFDerivAt
  have hz : mapAmb (v, 0) = (v, 0) :=
    Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (map_zero (ExtSimplex.pushforward φ))))
  simp only [hd'.fderiv, ContinuousLinearMap.comp_apply, hz]
  exact hd h0 hu

end CobordismSingularities.Extend
