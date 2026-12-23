import Canon.CobordismSingularities.Structured.Proofs.Extend.Approximation.Segment

/-!
# Approximations of the inverses of walls

A flat bordism with straight walls below has smooth approximations of the inverses of its walls,
and approximations given on the faces of an extended simplex, with the same values where faces
meet, extend to it.

## Main results

* `CobordismSingularities.Extend.exists_isWallApproxOn_rel`: relative to a closed set of points.
* `CobordismSingularities.Extend.exists_wallApprox`: existence.
* `CobordismSingularities.Extend.exists_wallApprox_extension`: extension from the faces.
-/

open Bundle Filter HigherBord Set Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {N : ℕ} {X : SingularityShape n k} {i : Fin k} {W : ℝ}
  {β : Fin m} {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}

/-- **Approximations relative to a closed set of points**: a family given near it whose segments
from the old inverse are good over it is extended by one that has good segments everywhere. -/
theorem exists_isWallApproxOn_rel {p : X.toStructured.Tuple m K l} (hflat : IsFlat W p)
    (hW : 0 < W) (hs : IsStraightBelow X i p) (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n)
    (hroom : IsWallRoom X p i β R N)
    {Pr : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → (Fin N → ℝ) →L[ℝ] Fin N → ℝ}
    {J : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l →
      (Fin N → ℝ) × ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ))}
    (hJ : IsWallJet p i W β N Pr J) {C O : Set (Ambient N n l)} (hC : IsClosed C) (hO : IsOpen O)
    (hCO : squashBox p N ∩ C ⊆ O)
    {Z : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l)}
    {e : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ}
    (he : (linkBandCoords N i.isLt).IsBandFamily (fun _ _ => 1) (W / 2) Z e)
    (hWZ : ∀ j, ∀ q ∈ memberSet p i W β N j, q.2 ∈ O → q ∈ Z j)
    (hgood : ∀ j, ∀ s ∈ srcPoints p i β j, (memberPoint p i W β N j s).2 ∈ C →
      ∀ τ ∈ Icc (0 : ℝ) 1,
        IsGoodJet X W R p β N j s (segmentJet (Pr j) (J j) (e j) τ (memberPoint p i W β N j s))) :
    ∃ (O' : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l))
      (F : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ),
      (∀ j, ∀ z ∈ O' j, z.2 ∈ C → z ∈ Z j ∧ F j z = e j z) ∧
      ∀ G : Fin ((i : ℕ) + 1) → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ,
        (∀ j (a : ℕ → ℝ) (b : TotalInf n l), (restrictSeq N a, restrictPoint N b) ∈ O' j →
          G j a b = extendMap N (F j) a b) → IsWallApproxOn X i R W p β G N O' F := by
  choose Ω hΩ hJΩ hiff using fun j => exists_jetCondition hflat hW hX hkn hroom hJ j
  let M := squashBox p N
  obtain ⟨O', F, hF, hmem, heq, hseg⟩ := exists_bandApproximation (linkBandCoords N i.isLt)
    (fun _ _ => 1) (W / 2) (isOpen_squashBox (p := p) N) (memberSet p i W β N)
    (fun j q hq => memberSet_subset_squashBox hq)
    (fun j C hC hCc => isCompact_memberSet hX hkn N j hC hCc) Pr hJ.continuousOn_proj J
    hJ.continuousOn_jet
    (fun u _ => exists_frozen hflat hW hs hX hkn hroom hJ u) Ω hΩ hJΩ (A := M ∩ C)
    inter_subset_left ⟨C, hC, inter_comm _ _⟩ hO hCO he hWZ
    (by
      rintro j _ ⟨s, hs', rfl⟩ hq τ hτ
      exact (hiff j s hs' _).2 (hgood j s hs' hq.2 τ hτ))
  let O'' := fun j => O' j ∩ Prod.snd ⁻¹' M
  have hF' : (linkBandCoords N i.isLt).IsBandFamily (fun _ _ => 1) (W / 2) O'' F := {
    isOpen := fun j => (hF.isOpen j).inter ((isOpen_squashBox N).preimage continuous_snd)
    contDiffOn := fun j => (hF.contDiffOn j).mono inter_subset_left
    band := fun m' j hj q hq hb =>
      ⟨⟨(hF.band m' j hj q hq.1 hb).1, hq.2⟩, (hF.band m' j hj q hq.1 hb).2⟩
    support := fun m' q hq hp => hF.support m' q hq.1 hp }
  refine ⟨O'', F, fun j z hz hzC => heq j z hz.1 ⟨hz.2, hzC⟩, fun G hG =>
    isWallApproxOn_of_good hX hkn hroom hJ hF'
      (fun j q hq => ⟨hmem j hq, memberSet_subset_squashBox hq⟩) (fun j s hs' τ hτ => ?_) hG⟩
  exact (hiff j s hs' _).1 (hseg j _ ⟨s, hs', rfl⟩ τ hτ)

variable (R) in
/-- **Approximations of the inverses of the walls exist.** -/
theorem exists_wallApprox {p : X.toStructured.Tuple m K l} (hflat : IsFlat W p) (hW : 0 < W)
    (hs : IsStraightBelow X i p) (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n) :
    ∃ G, IsWallApprox X i R W p G := by
  suffices h : ∀ β, ∃ (G : Fin ((i : ℕ) + 1) → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ) (N : ℕ)
      (O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n l))
      (F : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n l → Fin N → ℝ),
      IsWallApproxOn X i R W p β G N O F by
    choose G N O F h using h
    exact ⟨fun j β => G β j, fun β => ⟨N β, O β, F β, h β⟩⟩
  intro β
  obtain ⟨N₀, hN₀⟩ := exists_isWallRoom (p := p) (i := i) (β := β) (R := R) hX hkn
  obtain ⟨Pr, J, hJ⟩ := exists_memberJet hflat hW hX hkn (hN₀ N₀ le_rfl)
  obtain ⟨O, F, -, hF⟩ := exists_isWallApproxOn_rel hflat hW hs hX hkn (hN₀ N₀ le_rfl) hJ
    (C := ∅) (O := ∅) isClosed_empty isOpen_empty (fun _ h => h.2)
    (Z := fun _ => ∅) (e := fun _ z => z.1)
    ⟨fun _ => isOpen_empty, fun _ => contDiff_fst.contDiffOn, fun _ _ _ _ h => h.elim,
      fun _ _ h => h.elim⟩ (fun _ _ _ h => h.elim) (fun _ _ _ h => h.elim)
  exact ⟨fun j => extendMap N₀ (F j), N₀, O, F, hF _ fun _ _ _ _ => rfl⟩

/-- **Approximations given on all faces extend**: when they have the same values where faces
meet, an approximation over the simplex restricts to each of them. -/
theorem exists_wallApprox_extension {p : X.toStructured.Tuple m K (l + 1)} (hflat : IsFlat W p)
    (hW : 0 < W) (hs : IsStraightBelow X i p) (hX : ∀ i x, X.IsLink i x) (hkn : k ≤ n)
    {Gs : Fin (l + 2) → Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
    (hGs : ∀ a, IsWallApprox X i R W (p.spatial a.succAbove) (Gs a))
    (hcompat : ∀ a b (x x' : TotalInf n l),
      TotalInf.map a.succAbove x = TotalInf.map b.succAbove x' →
        ∀ j β v, Gs a j β v x = Gs b j β v x') :
    ∃ G, IsWallApprox X i R W p G ∧
      ∀ a j β v x, G j β v (TotalInf.map a.succAbove x) = Gs a j β v x := by
  classical
  suffices h : ∀ β, ∃ (G : Fin ((i : ℕ) + 1) → (ℕ → ℝ) → TotalInf n (l + 1) → ℕ → ℝ) (N : ℕ)
      (O : Fin ((i : ℕ) + 1) → Set ((Fin N → ℝ) × Ambient N n (l + 1)))
      (F : Fin ((i : ℕ) + 1) → (Fin N → ℝ) × Ambient N n (l + 1) → Fin N → ℝ),
      IsWallApproxOn X i R W p β G N O F ∧
        ∀ a j v x, G j v (TotalInf.map a.succAbove x) = Gs a j β v x by
    choose G N O F h hG using h
    exact ⟨fun j β => G β j, fun β => ⟨N β, O β, F β, h β⟩, fun a j β => hG β a j⟩
  intro β
  choose Na Oa Fa hFa using fun a => hGs a β
  obtain ⟨N₀, hN₀⟩ := exists_isWallRoom (p := p) (i := i) (β := β) (R := R) hX hkn
  let N := max N₀ (Finset.univ.sup Na)
  have hroom : IsWallRoom X p i β R N := hN₀ N (le_max_left _ _)
  choose Os Fs hFs using fun a => (hFa a).mono (N' := N)
    ((Finset.le_sup (f := Na) (Finset.mem_univ a)).trans (le_max_right _ _))
  obtain ⟨Of, Z, e, hOf, hfaceO, he, hWZ, hface⟩ := exists_faceFamily hX hkn hFs
    fun a b x x' h j v => hcompat a b x x' h j β v
  obtain ⟨Pr, J, hJ⟩ := exists_memberJet hflat hW hX hkn hroom
  obtain ⟨O, F, hOF, hF⟩ := exists_isWallApproxOn_rel hflat hW hs hX hkn hroom hJ
    (C := ⋃ a, faceSet a) (isClosed_iUnion_of_finite isClosed_faceSet) hOf hfaceO he hWZ
    (fun j s hs' hC τ hτ => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 hC
      have hZ : memberPoint p i W β N j s ∈ Z j := hWZ j _ ⟨s, hs', rfl⟩
        (hfaceO ⟨memberSet_subset_squashBox ⟨s, hs', rfl⟩, hC⟩)
      exact isGoodJet_segment_face hX hkn hroom hJ (hFs a) (he.isOpen j) (he.contDiffOn j)
        (fun z hz ha' => hface a j z hz ha') hs' hZ ha hτ)
  let G : Fin ((i : ℕ) + 1) → (ℕ → ℝ) → TotalInf n (l + 1) → ℕ → ℝ := fun j v b =>
    if h : ∃ (a : Fin (l + 2)) (x : TotalInf n l), TotalInf.map a.succAbove x = b then
      Gs h.choose j β v h.choose_spec.choose
    else extendMap N (F j) v b
  have hGeq : ∀ a j v x, G j v (TotalInf.map a.succAbove x) = Gs a j β v x := by
    intro a j v x
    have h : ∃ (a' : Fin (l + 2)) (x' : TotalInf n l),
        TotalInf.map a'.succAbove x' = TotalInf.map a.succAbove x := ⟨a, x, rfl⟩
    simp only [G, dif_pos h]
    exact hcompat _ a _ x h.choose_spec.choose_spec j β v
  refine ⟨G, N, O, F, hF G fun j v b hb => ?_, hGeq⟩
  by_cases h : ∃ (a : Fin (l + 2)) (x : TotalInf n l), TotalInf.map a.succAbove x = b
  swap
  · simp only [G, dif_neg h]
  obtain ⟨a, x, rfl⟩ := h
  obtain ⟨hx0, hxc⟩ := map_succAbove_apply a x.2.2
  have ha : restrictPoint N (TotalInf.map a.succAbove x) ∈ faceSet a := by
    show (boxParam _).2.1 a = 0
    rw [boxParam_restrictPoint]
    exact hx0
  have hpull : facePull a (restrictPoint N (TotalInf.map a.succAbove x)) = restrictPoint N x :=
    Prod.ext rfl (Prod.ext rfl (funext fun c => by
      show (boxParam (restrictPoint N (TotalInf.map a.succAbove x))).2.1 _ = _
      rw [boxParam_restrictPoint]
      exact hxc c))
  obtain ⟨hZ, hFe⟩ := hOF j _ hb (mem_iUnion.2 ⟨a, ha⟩)
  obtain ⟨hOa, hea⟩ := hface a j _ hZ ha
  rw [hpull] at hOa hea
  rw [hGeq, (hFs a).eq j v x hOa]
  funext c
  simp only [extendMap, hFe, hea]

end CobordismSingularities.Extend
