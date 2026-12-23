/-
The circle of a strand is no proper power.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Step
import Canon.Bridge.Proofs.Manifold3.TorsionFree.Indecomposable
import Canon.Lemmas.GroupTheory.TreeAction.QuotientIndicable

/-!
# The circle of a strand is no proper power

Filling a strand gives the tubed surface a group that splits in no tree with free edges in which
the loops at the other punctures are elliptic.  These loops lie in the boundary of the compact
side after the filling, so the group has no torsion, and the circle of the strand is no proper
power in the group of the tubed surface.

## Main results

* `CyclicSurgery.LevelSide.exponent_le_one_of_tube`
-/

noncomputable section

open Set Metric Function Topology Canon MulAction
open scoped Manifold ContDiff
open TreeSpelling

namespace CyclicSurgery.LevelSide

variable {C : ClosedOrientedManifold 2} [ConnectedSpace C.carrier]
  {T : ClosedOrientedManifold 2} [ConnectedSpace T.carrier] {Q : Set T.carrier}
  {P : Set C.carrier} {N N' : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']

/-- **The circle of a strand is no proper power.**  The hypotheses are those of the handle
addition; the side after the filling goes, injectively on groups, to a compact orientable manifold
with the surface in the boundary, and the surface has infinite image there. -/
theorem exponent_le_one_of_tube (L : LevelSide T Q N) (L' : LevelSide C P N') {a b : C.carrier}
    (ha : a ∉ P) (hb : b ∉ P) {R : Set C.carrier} (hRdef : R = insert a (insert b P))
    (hPR : P ⊆ R) (d : C.carrier → ℂ → C.carrier) (hd : ∀ p ∈ R, IsOpenEmbedding (d p))
    (hd0 : ∀ p ∈ R, d p 0 = p) (hdR : ∀ p ∈ R, range (d p) ∩ R ⊆ {p})
    (hdis : ∀ p ∈ R, ∀ p' ∈ R, p ≠ p' → Disjoint (range (d p)) (range (d p')))
    (e : C(({a, b}ᶜ : Set C.carrier), T.carrier))
    (heP : ∀ x : ({a, b}ᶜ : Set C.carrier), (x : C.carrier) ∈ P → e x ∈ Q)
    (hQ : ∀ q ∈ Q, ∃ x : ({a, b}ᶜ : Set C.carrier), (x : C.carrier) ∈ P ∧ e x = q)
    (eR : C((Rᶜ : Set C.carrier), (Qᶜ : Set T.carrier)))
    (heR : ∀ (x : (Rᶜ : Set C.carrier)) (hx : (x : C.carrier) ∈ ({a, b}ᶜ : Set C.carrier)),
      (eR x : T.carrier) = e ⟨x, hx⟩)
    (z₀ : (Rᶜ : Set C.carrier))
    (hβ : Injective ((FundamentalGroup.map L.inclusion (eR z₀)).comp
      (FundamentalGroup.map eR z₀)))
    (hnot : ¬ Injective (FundamentalGroup.map L.inclusion (eR z₀)))
    {va : Piece z₀ (Subtype.val ⁻¹' range (d a) : Set (Rᶜ : Set C.carrier))}
    {vb : Piece z₀ (Subtype.val ⁻¹' range (d b) : Set (Rᶜ : Set C.carrier))}
    {j j' : FundamentalGroup (Rᶜ : Set C.carrier) z₀}
    (hja : ∀ g, g • va = va → g ∈ Subgroup.zpowers j)
    (hjb : ∀ g, g • vb = vb → g ∈ Subgroup.zpowers j')
    {u : FundamentalGroup (Qᶜ : Set T.carrier) (eR z₀)}
    (hu : u * FundamentalGroup.map eR z₀ j' * u⁻¹ = FundamentalGroup.map eR z₀ j ∨
      u * FundamentalGroup.map eR z₀ j' * u⁻¹ = (FundamentalGroup.map eR z₀ j)⁻¹)
    (hgen : (FundamentalGroup.map eR z₀).range ⊔ Subgroup.zpowers u = ⊤)
    (π : FundamentalGroup L.side (L.inclusion (eR z₀)) →* FundamentalGroup L'.side
      (L'.inclusion (ContinuousMap.inclusion (compl_subset_compl.2 hPR) z₀)))
    (hπ : ∀ c, π (FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ c)) =
      FundamentalGroup.map L'.inclusion _
        (FundamentalGroup.map (ContinuousMap.inclusion (compl_subset_compl.2 hPR)) z₀ c))
    (hker : π.ker ≤ Subgroup.normalClosure
      {FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ j)})
    (hkill : π (FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ j)) = 1)
    (hr : FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ j) ≠ 1)
    (hcirc : ∀ p ∈ P, ∃ c : FundamentalGroup (Rᶜ : Set C.carrier) z₀,
      (∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)), c • v = v) ∧
        FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ c) ≠ 1)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (hX : Canon.IsOrientableManifold 3 X) (F : C(L'.side, X))
    (hF : Injective (FundamentalGroup.map F
      (L'.inclusion (ContinuousMap.inclusion (compl_subset_compl.2 hPR) z₀))))
    (hFb : ∀ x, F (L'.inclusion x) ∈ TopManifold.boundary 3 X)
    (hinf : Infinite (FundamentalGroup.map L'.inclusion
      (ContinuousMap.inclusion (compl_subset_compl.2 hPR) z₀)).range)
    (x : FundamentalGroup L.side (L.inclusion (eR z₀)))
    (hx : x ∈ (FundamentalGroup.map L.inclusion (eR z₀)).range) (k : ℕ)
    (hk : FundamentalGroup.map L.inclusion (eR z₀) (FundamentalGroup.map eR z₀ j) = x ^ k) :
    k ≤ 1 := by
  obtain ⟨V, _, Γ, W, A, B, hT, hWc, hGW, hAB, hA, hB, hone, hW, hfg, hloc, hmove, hPer⟩ :=
    L.exists_tubeTree ha hb hPR d hd hd0 hdR e heP hQ eR heR z₀ hnot hgen hcirc
  have hRfin : R.Finite := hRdef ▸ (L'.finite.insert b).insert a
  let jR : C((Rᶜ : Set C.carrier), (Pᶜ : Set C.carrier)) :=
    ContinuousMap.inclusion (compl_subset_compl.2 hPR)
  set β := (FundamentalGroup.map L.inclusion (eR z₀)).comp (FundamentalGroup.map eR z₀) with hβdef
  set t := FundamentalGroup.map L.inclusion (eR z₀) u with htdef
  have ht : t * β j' * t⁻¹ = β j ∨ t * β j' * t⁻¹ = (β j)⁻¹ := by
    rcases hu with h | h
    exacts [.inl (by simp only [t, β, MonoidHom.comp_apply, ← map_mul, ← map_inv, h]),
      .inr (by simp only [t, β, MonoidHom.comp_apply, ← map_mul, ← map_inv, h])]
  have hG : β.range ⊔ Subgroup.zpowers t = (FundamentalGroup.map L.inclusion (eR z₀)).range := by
    rw [MonoidHom.range_comp, ← MonoidHom.map_zpowers, ← Subgroup.map_sup, hgen,
      ← MonoidHom.range_eq_map]
  have hpiece := exists_forall_smul_eq_of_tube hRfin hRdef d hd hd0 hdR hdis z₀ hja hjb
  let w : ↥(β.range ⊔ Subgroup.zpowers t) := ⟨β j, Subgroup.mem_sup_left ⟨j, rfl⟩⟩
  -- the image is infinite
  have hle : (FundamentalGroup.map L'.inclusion (jR z₀)).range ≤
      (β.range ⊔ Subgroup.zpowers t).map π := by
    rintro _ ⟨c₀, rfl⟩
    obtain ⟨c, rfl⟩ := surjective_map_of_subset hRfin hPR z₀ c₀
    exact ⟨β c, Subgroup.mem_sup_left ⟨c, rfl⟩, hπ c⟩
  have : Infinite ↥((β.range ⊔ Subgroup.zpowers t).map π) :=
    Infinite.of_injective _ (Subgroup.inclusion_injective hle)
  -- so it has no torsion
  let ι := (FundamentalGroup.map F (L'.inclusion (jR z₀))).comp
    ((β.range ⊔ Subgroup.zpowers t).map π).subtype
  let Per : Set ↥((β.range ⊔ Subgroup.zpowers t).map π) :=
    {q | ∃ c, (∃ p ∈ P, ∃ v : Piece z₀ (Subtype.val ⁻¹' range (d p) : Set (Rᶜ : Set C.carrier)),
      c • v = v) ∧ (q : FundamentalGroup L'.side _) = π (β c)}
  have htf : ∀ q ∈ (β.range ⊔ Subgroup.zpowers t).map π, IsOfFinOrder q → q = 1 := by
    intro q hq hfin
    refine congrArg Subtype.val (Manifold3.eq_one_of_isOfFinOrder_of_indecomposable hX Per
      (fun Y _ S hS hell => TreeAction.exists_smul_eq_map_of_tube π hker hkill hr hβ j j' rfl ht _
        hpiece hT hWc hGW hAB hA hB hone hW hfg hloc hmove hPer hS
        fun c hc q hq => hell q ⟨c, hc, hq⟩)
      ι (hF.comp Subtype.val_injective) (fun q hq _ => ?_)
      (q := ⟨q, hq⟩) (Submonoid.isOfFinOrder_coe.1 hfin))
    obtain ⟨c, -, hc⟩ := hq
    induction c using Path.Homotopic.Quotient.ind with | mk γ =>
    refine ⟨_, γ.map ((F.comp (L'.inclusion.comp jR)).continuous), Path.refl _, ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact hFb _
    · show FundamentalGroup.map F _ (Subtype.val q) = _
      rw [hc, hβdef, MonoidHom.comp_apply, hπ, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
      rfl
  refine TreeAction.exponent_le_one_of_invariant (w := w) hT hGW ⟨A, hA⟩ hWc (fun y z h => ?_) hW
    hloc (fun v hv => TreeAction.smul_ne_of_tube hr hβ j j' rfl ht _ hpiece hT hWc hGW hmove hPer
      v hv) π hkill hker htf ⟨x, hG.ge hx⟩ k (Subtype.ext hk)
  obtain ⟨g, hg⟩ := hone h
  refine ⟨g⁻¹, ?_⟩
  rcases Sym2.eq_iff.1 hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [← h1, inv_smul_smul]; exact hA, by rw [← h2, inv_smul_smul]; exact hB⟩
  · exact ⟨by rw [← h2, inv_smul_smul]; exact hB, by rw [← h1, inv_smul_smul]; exact hA⟩

end CyclicSurgery.LevelSide

end
