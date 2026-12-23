/-
Two collared manifolds glued along a piece of their boundaries, with a smoothed crease.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.Completion
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CreaseSide
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# Gluing along a piece with a smooth crease

Two compact oriented manifolds `A`, `B` with collars of their boundaries `PA`, `PB` are glued
along a piece `F` of the boundaries.  Along the boundary `Y` of the piece the two right angles
are opened by `BordismPresentation.Signature.cornerUnfold`, so the result is a bounding manifold
of a given closed manifold `P`, made of the two free parts with bicollars of `Y`.

## Main definitions

* `BordismPresentation.Signature.CreaseData`: the boundary data.
* `BordismPresentation.Signature.pieceSide`: the collar of the piece on one side.
* `BordismPresentation.Signature.creaseBand`: the new collar over the two-sided collar of the
  crease.
* `BordismPresentation.Signature.IsCreaseCollar`: the values of the new collar.

## Main results

* `BordismPresentation.Signature.exists_bounding_isPieceGluing`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold
open _root_.BordismB (halfLine)

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H' PA] [IsManifold J ∞ PA]
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H' PB] [IsManifold J ∞ PB]
  {P : Type} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY] {K : ModelWithCorners ℝ EY HY}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]

/-- The data of the boundaries in a gluing with a crease: the piece `F` in `PA` and in `PB`,
preserving and reversing orientation, with two-sided collars `χA`, `χB` of its boundary, the
piece on the side `0 ≤ s`; the maps `jA`, `jB` of the free parts into `P`; and the two-sided
collar `χ` of the crease in `P`, made of the two free sides. -/
structure CreaseData (oF : Manifold.Orientation J F) (oPA : Manifold.Orientation J PA)
    (oPB : Manifold.Orientation J PB) (oP : Manifold.Orientation J P)
    (K : ModelWithCorners ℝ EY HY) (ιA : F → PA) (ιB : F → PB) (χA : ℝ × Y → PA)
    (χB : ℝ × Y → PB) (χ : ℝ × Y → P) (jA : PA → P) (jB : PB → P) : Prop where
  continuous_ιA : Continuous ιA
  continuous_ιB : Continuous ιB
  injective_ιA : Injective ιA
  injective_ιB : Injective ιB
  interior_ιA : ∀ z, z ∉ J.boundary F →
    IsLocalDiffeomorphAt J J ∞ ιA z ∧ oF.PreservesAt oPA ιA z
  interior_ιB : ∀ z, z ∉ J.boundary F →
    IsLocalDiffeomorphAt J J ∞ ιB z ∧ oF.PreservesAt (-oPB) ιB z
  isLocalDiffeomorph_χA : IsLocalDiffeomorph (𝓘(ℝ).prod K) J ∞ χA
  isLocalDiffeomorph_χB : IsLocalDiffeomorph (𝓘(ℝ).prod K) J ∞ χB
  isLocalDiffeomorph_χ : IsLocalDiffeomorph (𝓘(ℝ).prod K) J ∞ χ
  injective_χA : Injective χA
  injective_χB : Injective χB
  injective_χ : Injective χ
  mem_range_ιA_iff : ∀ s y, χA (s, y) ∈ range ιA ↔ 0 ≤ s
  mem_range_ιB_iff : ∀ s y, χB (s, y) ∈ range ιB ↔ 0 ≤ s
  exists_piece : ∀ s, 0 ≤ s → ∀ y, ∃ z, ιA z = χA (s, y) ∧ ιB z = χB (s, y)
  exists_of_mem_boundary : ∀ z ∈ J.boundary F, ∃ y, ιA z = χA (0, y)
  free_jA : ∀ q, q ∉ range ιA → IsLocalDiffeomorphAt J J ∞ jA q ∧ oPA.PreservesAt oP jA q
  free_jB : ∀ q, q ∉ range ιB → IsLocalDiffeomorphAt J J ∞ jB q ∧ oPB.PreservesAt oP jB q
  injOn_jA : InjOn jA (range ιA)ᶜ
  injOn_jB : InjOn jB (range ιB)ᶜ
  jA_ne_jB : ∀ q q', q ∉ range ιA → q' ∉ range ιB → jA q ≠ jB q'
  jA_ne_seam : ∀ q y, q ∉ range ιA → jA q ≠ χ (0, y)
  jB_ne_seam : ∀ q y, q ∉ range ιB → jB q ≠ χ (0, y)
  cover : ∀ p, (∃ q ∉ range ιA, jA q = p) ∨ (∃ q ∉ range ιB, jB q = p) ∨ ∃ y, χ (0, y) = p
  χ_of_neg : ∀ s, s < 0 → ∀ y, χ (s, y) = jA (χA (s, y))
  χ_of_pos : ∀ s, 0 < s → ∀ y, χ (s, y) = jB (χB (-s, y))

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ P] in
/-- The inverse of an injective local diffeomorphism, on its image. -/
theorem isLocalDiffeomorphAt_invFun_of_injective {EM : Type} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type}
    [TopologicalSpace M] [ChartedSpace HM M] [Nonempty M] {f : M → P}
    (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f) (z : M) :
    IsLocalDiffeomorphAt J I ∞ (invFun f) (f z) := by
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hf z).localInverse_isLocalDiffeomorphAt ?_
  filter_upwards [(hf z).localInverse_eventuallyEq_right] with w hw
  have hw' : f ((hf z).localInverse w) = w := hw
  conv_rhs => rw [← hw']
  exact (leftInverse_invFun hi _).symm

variable (K Y) in
/-- The reflection of the crease exchanging the two sides. -/
def creaseFlip : Diffeomorph (𝓘(ℝ).prod K) (𝓘(ℝ).prod K) (ℝ × Y) (ℝ × Y) ∞ where
  toEquiv := (Equiv.neg ℝ).prodCongr (Equiv.refl Y)
  contMDiff_toFun :=
    (((contDiff_neg (𝕜 := ℝ) (F := ℝ)).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun :=
    (((contDiff_neg (𝕜 := ℝ) (F := ℝ)).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd

variable (K Y) in
/-- The exchange of the two real coordinates at the crease. -/
def creaseSwap : Diffeomorph (𝓘(ℝ).prod (𝓘(ℝ).prod K)) (𝓘(ℝ).prod (𝓘(ℝ).prod K))
    (ℝ × (ℝ × Y)) (ℝ × (ℝ × Y)) ∞ where
  toFun q := (q.2.1, (q.1, q.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (contMDiff_fst.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))
  contMDiff_invFun := (contMDiff_fst.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd))

variable {A : Type} [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
  [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B]

/-- The collar of the piece on one side. -/
abbrev pieceSide (cA : EuclideanHalfSpace 1 × PA → A) (ιA : F → PA)
    (p : EuclideanHalfSpace 1 × F) : A :=
  cA (p.1, ιA p.2)

/-- The new collar over the two-sided collar of the crease: on either side the collar after the
right angle is opened. -/
def creaseBand (ιA : F → PA) (ιB : F → PB) (cA : EuclideanHalfSpace 1 × PA → A)
    (cB : EuclideanHalfSpace 1 × PB → B) (χA : ℝ × Y → PA) (χB : ℝ × Y → PB)
    (q : EuclideanHalfSpace 1 × (ℝ × Y)) : Seam (pieceSide cA ιA) (pieceSide cB ιB) :=
  if q.2.1 ≤ 0 then GluedSpace.inl _ _ (bandMap cA χA (unfoldChart q))
  else GluedSpace.inr _ _ (bandMap cB χB (unfoldChart (q.1, (-q.2.1, q.2.2))))

/-- The values of the new collar `G`: over the two-sided collar of the crease it is
`BordismPresentation.Signature.creaseBand`, and outside a compact neighbourhood of the crease the
collar of `A` or of `B`, the time being squeezed. -/
structure IsCreaseCollar (ιA : F → PA) (ιB : F → PB) (cA : EuclideanHalfSpace 1 × PA → A)
    (cB : EuclideanHalfSpace 1 × PB → B) (χA : ℝ × Y → PA) (χB : ℝ × Y → PB) (χ : ℝ × Y → P)
    (jA : PA → P) (jB : PB → P)
    (G : EuclideanHalfSpace 1 × P → Seam (pieceSide cA ιA) (pieceSide cB ιB)) : Prop where
  band : ∀ t z, G (t, χ z) = creaseBand ιA ιB cA cB χA χB (creaseTime t, z)
  farA : ∀ t q, q ∉ range ιA → q ∉ χA '' (Icc (-(1 / 2)) 0 ×ˢ univ) →
    G (t, jA q) = GluedSpace.inl _ _ (cA (creaseTime t, q))
  farB : ∀ t q, q ∉ range ιB → q ∉ χB '' (Icc (-(1 / 2)) 0 ×ˢ univ) →
    G (t, jB q) = GluedSpace.inr _ _ (cB (creaseTime t, q))

/-- The collar of a piece of a boundary, in a collar of the boundary which reverses
orientation. -/
theorem isPieceCollar_pieceSide {oF : Manifold.Orientation J F} {oPA : Manifold.Orientation J PA}
    {oA : Manifold.Orientation ((𝓡∂ 1).prod J) A} {cA : EuclideanHalfSpace 1 × PA → A}
    {ιA : F → PA} (hcA : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cA)
    (hiA : Injective cA) (hoA : (halfLine.prod oPA).Reverses oA cA) (hι : Continuous ιA)
    (hιi : Injective ιA)
    (hι' : ∀ y, y ∉ J.boundary F → IsLocalDiffeomorphAt J J ∞ ιA y ∧ oF.PreservesAt oPA ιA y) :
    IsPieceCollar oF (-oA) (pieceSide cA ιA) where
  continuous := hcA.contMDiff.continuous.comp (continuous_fst.prodMk (hι.comp continuous_snd))
  injective := fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hiA h)
    exact Prod.ext h1 (hιi h2)
  isLocalDiffeomorphAt := fun p hp => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod J) A
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.1)
      (hι' p.2 hp).1) (hcA (p.1, ιA p.2))
  preservesAt := fun p hp => by
    obtain ⟨hd, ho⟩ := hι' p.2 hp
    have hid : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) p.1 :=
      mdifferentiableAt_id
    exact Orientation.PreservesAt.comp (f := Prod.map id ιA) (g := cA) (hoA (p.1, ιA p.2))
      (Orientation.PreservesAt.prodMap (Orientation.preservesAt_id halfLine _) ho hid
        (hd.mdifferentiableAt (by simp))) ((hcA _).mdifferentiableAt (by simp))
      (hid.prodMap' (hd.mdifferentiableAt (by simp)))

section Proof

variable {oF : Manifold.Orientation J F} {oPA : Manifold.Orientation J PA}
  {oPB : Manifold.Orientation J PB} {oP : Manifold.Orientation J P} {ιA : F → PA} {ιB : F → PB}
  {χA : ℝ × Y → PA} {χB : ℝ × Y → PB} {χ : ℝ × Y → P} {jA : PA → P} {jB : PB → P}
  (D : CreaseData oF oPA oPB oP K ιA ιB χA χB χ jA jB)
  {oA : Manifold.Orientation ((𝓡∂ 1).prod J) A} {cA : EuclideanHalfSpace 1 × PA → A}
  (hcA : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cA) (hiA : Injective cA)
  (hoA : (halfLine.prod oPA).Reverses oA cA)
  {oB : Manifold.Orientation ((𝓡∂ 1).prod J) B} {cB : EuclideanHalfSpace 1 × PB → B}
  (hcB : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cB) (hiB : Injective cB)
  (hoB : (halfLine.prod oPB).Reverses oB cB)

include D

omit [FiniteDimensional ℝ E'] in
/-- A point of the piece on the collar of the crease is a boundary point at the crease alone. -/
theorem mem_boundary_iff_of_eq {z : F} {s : ℝ} {y : Y} (h : ιA z = χA (s, y)) :
    z ∈ J.boundary F ↔ s = 0 := by
  constructor
  · intro hz
    obtain ⟨y', hy'⟩ := D.exists_of_mem_boundary z hz
    exact congrArg Prod.fst (D.injective_χA (h.symm.trans hy'))
  · rintro rfl
    by_contra hz
    have hn : range ιA ∈ 𝓝 (χA (0, y)) := h ▸ (D.interior_ιA z hz).1.range_mem_nhds
    have hev : ∀ᶠ s : ℝ in 𝓝[<] 0, χA (s, y) ∈ range ιA :=
      ((D.isLocalDiffeomorph_χA.contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt.eventually hn).filter_mono
          nhdsWithin_le_nhds
    obtain ⟨s, hs, hs'⟩ := (hev.and self_mem_nhdsWithin).exists
    exact not_le.2 (show s < 0 from hs') ((D.mem_range_ιA_iff s y).1 hs)

omit [FiniteDimensional ℝ E'] in
/-- A free point of `PA` over the collar of the crease is on the negative side. -/
theorem jA_eq_χ {q : PA} (hq : q ∉ range ιA) {s : ℝ} {y : Y} (h : jA q = χ (s, y)) :
    s < 0 ∧ χA (s, y) = q := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine ⟨hs, D.injOn_jA ?_ hq ?_⟩
    · exact fun hc => not_le.2 hs ((D.mem_range_ιA_iff s y).1 hc)
    · rw [h, D.χ_of_neg s hs y]
  · exact absurd h (D.jA_ne_seam q y hq)
  · exact absurd (h.trans (D.χ_of_pos s hs y)) (D.jA_ne_jB q _ hq fun hc =>
      absurd ((D.mem_range_ιB_iff (-s) y).1 hc) (by linarith))

omit [FiniteDimensional ℝ E'] in
/-- A free point of `PB` over the collar of the crease is on the positive side. -/
theorem jB_eq_χ {q : PB} (hq : q ∉ range ιB) {s : ℝ} {y : Y} (h : jB q = χ (s, y)) :
    0 < s ∧ χB (-s, y) = q := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact absurd ((D.χ_of_neg s hs y).symm.trans h.symm) (D.jA_ne_jB _ q
      (fun hc => absurd ((D.mem_range_ιA_iff s y).1 hc) (by linarith)) hq)
  · exact absurd h (D.jB_ne_seam q y hq)
  · refine ⟨hs, D.injOn_jB ?_ hq ?_⟩
    · exact fun hc => absurd ((D.mem_range_ιB_iff (-s) y).1 hc) (by linarith)
    · rw [h, D.χ_of_pos s hs y]

omit [TopologicalSpace A] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A]
  [IsManifold ((𝓡∂ 1).prod J) ∞ A] [TopologicalSpace B]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B] [IsManifold ((𝓡∂ 1).prod J) ∞ B]
  [FiniteDimensional ℝ E'] in
/-- There is a new collar. -/
theorem exists_isCreaseCollar :
    ∃ G, IsCreaseCollar ιA ιB cA cB χA χB χ jA jB G := by
  have hex : ∀ p, ∃ g : EuclideanHalfSpace 1 → Seam (pieceSide cA ιA) (pieceSide cB ιB),
      (∀ t z, χ z = p → g t = creaseBand ιA ιB cA cB χA χB (creaseTime t, z)) ∧
      (∀ t q, q ∉ range ιA → q ∉ χA '' (Icc (-(1 / 2)) 0 ×ˢ univ) → jA q = p →
        g t = GluedSpace.inl _ _ (cA (creaseTime t, q))) ∧
      ∀ t q, q ∉ range ιB → q ∉ χB '' (Icc (-(1 / 2)) 0 ×ˢ univ) → jB q = p →
        g t = GluedSpace.inr _ _ (cB (creaseTime t, q)) := by
    intro p
    by_cases hp : p ∈ range χ
    · obtain ⟨⟨s, y⟩, rfl⟩ := hp
      refine ⟨fun t => creaseBand ιA ιB cA cB χA χB (creaseTime t, (s, y)), ?_, ?_, ?_⟩
      · intro t z hz
        rw [D.injective_χ hz]
      · intro t q hq hqS hj
        obtain ⟨hs, rfl⟩ := jA_eq_χ D hq hj
        have hs' : s < -(1 / 2) := by
          by_contra hc
          exact hqS ⟨(s, y), ⟨⟨not_lt.1 hc, hs.le⟩, trivial⟩, rfl⟩
        have ht := halfLineCoord_creaseTime_lt t
        dsimp only
        rw [creaseBand, if_pos (by exact hs.le), unfoldChart_of_le (q := (creaseTime t, (s, y)))
          (by dsimp only; linarith)]
        rfl
      · intro t q hq hqS hj
        obtain ⟨hs, rfl⟩ := jB_eq_χ D hq hj
        have hs' : -s < -(1 / 2) := by
          by_contra hc
          exact hqS ⟨(-s, y), ⟨⟨not_lt.1 hc, by linarith⟩, trivial⟩, rfl⟩
        have ht := halfLineCoord_creaseTime_lt t
        dsimp only
        rw [creaseBand, if_neg (by exact not_le.2 hs),
          unfoldChart_of_le (q := (creaseTime t, (-s, y)))
          (by dsimp only; linarith)]
        rfl
    · rcases D.cover p with ⟨q, hq, hj⟩ | ⟨q, hq, hj⟩ | ⟨y, hy⟩
      · refine ⟨fun t => GluedSpace.inl _ _ (cA (creaseTime t, q)),
          fun t z hz => absurd ⟨z, hz⟩ hp, ?_, ?_⟩
        · intro t q' hq' _ hj'
          rw [D.injOn_jA hq' hq (hj'.trans hj.symm)]
        · intro t q' hq' _ hj'
          exact absurd (hj.trans hj'.symm) (D.jA_ne_jB q q' hq hq')
      · refine ⟨fun t => GluedSpace.inr _ _ (cB (creaseTime t, q)),
          fun t z hz => absurd ⟨z, hz⟩ hp, ?_, ?_⟩
        · intro t q' hq' _ hj'
          exact absurd (hj'.trans hj.symm) (D.jA_ne_jB q' q hq' hq)
        · intro t q' hq' _ hj'
          rw [D.injOn_jB hq' hq (hj'.trans hj.symm)]
      · exact absurd ⟨_, hy⟩ hp
  choose g hg hgA hgB using hex
  exact ⟨fun w => g w.2 w.1, fun t z => hg _ t z rfl, fun t q h h' => hgA _ t q h h' rfl,
    fun t q h h' => hgB _ t q h h' rfl⟩

omit [FiniteDimensional ℝ E'] in
/-- A point of `P` lies on the collar of the crease or is a free point far from it. -/
theorem band_or_far (p : P) : p ∈ range χ ∨
    p ∉ range χ ∧ (∃ q ∉ range ιA, q ∉ χA '' (Icc (-(1 / 2)) 0 ×ˢ univ) ∧ jA q = p) ∨
    p ∉ range χ ∧ ∃ q ∉ range ιB, q ∉ χB '' (Icc (-(1 / 2)) 0 ×ˢ univ) ∧ jB q = p := by
  by_cases hp : p ∈ range χ
  · exact Or.inl hp
  right
  rcases D.cover p with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨y, rfl⟩
  · refine Or.inl ⟨hp, q, hq, ?_, rfl⟩
    rintro ⟨⟨s, y⟩, -, rfl⟩
    have hs : s < 0 := not_le.1 fun h => hq ((D.mem_range_ιA_iff s y).2 h)
    exact hp ⟨(s, y), D.χ_of_neg s hs y⟩
  · refine Or.inr ⟨hp, q, hq, ?_, rfl⟩
    rintro ⟨⟨s, y⟩, -, rfl⟩
    have hs : s < 0 := not_le.1 fun h => hq ((D.mem_range_ιB_iff s y).2 h)
    exact hp ⟨(-s, y), by rw [D.χ_of_pos (-s) (by linarith) y, neg_neg]⟩
  · exact absurd ⟨_, rfl⟩ hp

section Band

include hiA hiB

omit [FiniteDimensional ℝ E'] [TopologicalSpace A]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B] in
/-- On the nonnegative side the collar over the crease is the collar of `B`. -/
theorem creaseBand_of_nonneg {q : EuclideanHalfSpace 1 × (ℝ × Y)} (hq : 0 ≤ q.2.1) :
    creaseBand ιA ιB cA cB χA χB q =
      GluedSpace.inr _ _ (bandMap cB χB (unfoldChart (q.1, (-q.2.1, q.2.2)))) := by
  rcases hq.eq_or_lt with h | h
  · obtain ⟨t, s, y⟩ := q
    simp only at h
    subst h
    obtain ⟨z, hzA, hzB⟩ := D.exists_piece _ (halfLineCoord_nonneg t) y
    have hu : unfoldChart ((t, ((0 : ℝ), y)) : EuclideanHalfSpace 1 × (ℝ × Y)) =
        (halfLineMk 0, (halfLineCoord t, y)) := by
      rw [unfoldChart_of_le' (by simp [halfLineCoord_nonneg])]
      simp
    rw [creaseBand, if_pos le_rfl, neg_zero, hu]
    refine (GluedSpace.inl_eq_inr_iff ?_ ?_).2 ⟨z, ?_, ?_⟩
    · exact fun a b h => D.injective_ιA (congrArg Prod.snd (hiA h))
    · exact fun a b h => D.injective_ιB (congrArg Prod.snd (hiB h))
    · simp [bandMap, pieceEnd, pieceSide, hzA]
    · simp [bandMap, pieceEnd, pieceSide, hzB]
  · rw [creaseBand, if_neg (not_le.2 h)]

omit [FiniteDimensional ℝ E'] [TopologicalSpace A]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B] in
/-- A point of `A` lies over the crease exactly through the collar of `A`. -/
theorem inl_eq_creaseBand_iff {x : A} {q : EuclideanHalfSpace 1 × (ℝ × Y)} :
    GluedSpace.inl _ _ x = creaseBand ιA ιB cA cB χA χB q ↔
      q.2.1 ≤ 0 ∧ x = bandMap cA χA (unfoldChart q) := by
  have ha : Injective (pieceEnd (pieceSide cA ιA)) :=
    fun a b h => D.injective_ιA (congrArg Prod.snd (hiA h))
  have hb : Injective (pieceEnd (pieceSide cB ιB)) :=
    fun a b h => D.injective_ιB (congrArg Prod.snd (hiB h))
  refine ⟨fun h => ?_, fun ⟨hq, hx⟩ => by rw [creaseBand, if_pos hq, hx]⟩
  rcases le_or_gt q.2.1 0 with hq | hq
  · rw [creaseBand, if_pos hq] at h
    exact ⟨hq, GluedSpace.inl_injective ha hb h⟩
  · rw [creaseBand, if_neg (not_le.2 hq)] at h
    obtain ⟨z, -, hz⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 h
    exact absurd hz (bandMap_unfoldChart_ne hiB (fun s y => (D.mem_range_ιB_iff s y).1)
      (q := (q.1, (-q.2.1, q.2.2))) (neg_lt_zero.2 hq) (mem_range_self z))

omit [FiniteDimensional ℝ E'] [TopologicalSpace A]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B] in
/-- A point of `B` lies over the crease exactly through the collar of `B`. -/
theorem inr_eq_creaseBand_iff {x : B} {q : EuclideanHalfSpace 1 × (ℝ × Y)} :
    GluedSpace.inr _ _ x = creaseBand ιA ιB cA cB χA χB q ↔
      0 ≤ q.2.1 ∧ x = bandMap cB χB (unfoldChart (q.1, (-q.2.1, q.2.2))) := by
  have ha : Injective (pieceEnd (pieceSide cA ιA)) :=
    fun a b h => D.injective_ιA (congrArg Prod.snd (hiA h))
  have hb : Injective (pieceEnd (pieceSide cB ιB)) :=
    fun a b h => D.injective_ιB (congrArg Prod.snd (hiB h))
  refine ⟨fun h => ?_, fun ⟨hq, hx⟩ => by rw [creaseBand_of_nonneg D hiA hiB hq, hx]⟩
  rcases le_or_gt 0 q.2.1 with hq | hq
  · rw [creaseBand_of_nonneg D hiA hiB hq] at h
    exact ⟨hq, GluedSpace.inr_injective ha hb h⟩
  · rw [creaseBand, if_pos hq.le] at h
    obtain ⟨z, hz, -⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 h.symm
    exact absurd hz (bandMap_unfoldChart_ne hiA (fun s y => (D.mem_range_ιA_iff s y).1)
      hq (mem_range_self z))

omit [FiniteDimensional ℝ E'] [TopologicalSpace A]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B] in
/-- The collar over the crease is injective. -/
theorem injective_creaseBand : Injective (creaseBand ιA ιB cA cB χA χB) := by
  intro q q' h
  rcases le_or_gt q.2.1 0 with hq | hq
  · rw [creaseBand, if_pos hq] at h
    obtain ⟨hq', he⟩ := (inl_eq_creaseBand_iff D hiA hiB).1 h
    have := congrArg foldChart (injective_bandMap hiA D.injective_χA he)
    rwa [foldChart_unfoldChart hq, foldChart_unfoldChart hq'] at this
  · rw [creaseBand_of_nonneg D hiA hiB hq.le] at h
    obtain ⟨hq', he⟩ := (inr_eq_creaseBand_iff D hiA hiB).1 h
    have := congrArg foldChart (injective_bandMap hiB D.injective_χB he)
    rw [foldChart_unfoldChart (q := (q.1, (-q.2.1, q.2.2))) (neg_nonpos.2 hq.le),
      foldChart_unfoldChart (q := (q'.1, (-q'.2.1, q'.2.2))) (neg_nonpos.2 hq')] at this
    simp only [Prod.mk.injEq, neg_inj] at this
    exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)

include hcA hcB

omit [FiniteDimensional ℝ E'] [IsManifold ((𝓡∂ 1).prod J) ∞ A] [IsManifold ((𝓡∂ 1).prod J) ∞ B] in
/-- The collar over the crease is an open embedding. -/
theorem isOpenEmbedding_creaseBand :
    IsOpenEmbedding (creaseBand ιA ιB cA cB χA χB) := by
  have hbA := isLocalDiffeomorph_bandMap hcA D.isLocalDiffeomorph_χA
  have hbB := isLocalDiffeomorph_bandMap hcB D.isLocalDiffeomorph_χB
  have hflip : Continuous fun q : EuclideanHalfSpace 1 × (ℝ × Y) => (q.1, (-q.2.1, q.2.2)) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).neg.prodMk
      (continuous_snd.comp continuous_snd))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (injective_creaseBand D hiA hiB) ?_
  · refine continuous_if_le (continuous_fst.comp continuous_snd) continuous_const
      ((GluedSpace.continuous_inl.comp hbA.contMDiff.continuous).comp_continuousOn
        continuousOn_unfoldChart)
      ((GluedSpace.continuous_inr.comp hbB.contMDiff.continuous).comp_continuousOn
        (continuousOn_unfoldChart.comp hflip.continuousOn fun q hq => ?_)) fun q hq => ?_
    · exact neg_nonpos.2 (show (0 : ℝ) ≤ q.2.1 from hq)
    · have h := creaseBand_of_nonneg D hiA hiB (show (0 : ℝ) ≤ q.2.1 from ge_of_eq hq)
      rwa [creaseBand, if_pos (le_of_eq hq)] at h
  intro U hU
  rw [GluedSpace.isOpen_iff]
  constructor
  · have he : GluedSpace.inl _ _ ⁻¹' (creaseBand ιA ιB cA cB χA χB '' U) =
        bandMap cA χA '' (foldChart ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨q, hq, hx⟩
        obtain ⟨hs, rfl⟩ := (inl_eq_creaseBand_iff D hiA hiB).1 hx.symm
        exact ⟨unfoldChart q, by rwa [mem_preimage, foldChart_unfoldChart hs], rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨foldChart z, hz, ((inl_eq_creaseBand_iff D hiA hiB).2
          ⟨foldChart_nonpos z, by rw [unfoldChart_foldChart]⟩).symm⟩
    rw [he]
    exact hbA.isOpenMap _ (hU.preimage continuous_foldChart)
  · have he : GluedSpace.inr _ _ ⁻¹' (creaseBand ιA ιB cA cB χA χB '' U) = bandMap cB χB ''
        ((fun z => ((foldChart z).1, (-(foldChart z).2.1, (foldChart z).2.2))) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨q, hq, hx⟩
        obtain ⟨hs, rfl⟩ := (inr_eq_creaseBand_iff D hiA hiB).1 hx.symm
        refine ⟨unfoldChart (q.1, (-q.2.1, q.2.2)), ?_, rfl⟩
        rw [mem_preimage, foldChart_unfoldChart (q := (q.1, (-q.2.1, q.2.2))) (neg_nonpos.2 hs)]
        simpa using hq
      · rintro ⟨z, hz, rfl⟩
        refine ⟨_, hz, ((inr_eq_creaseBand_iff D hiA hiB).2
          ⟨neg_nonneg.2 (foldChart_nonpos z), ?_⟩).symm⟩
        simp only [neg_neg, Prod.mk.eta]
        rw [unfoldChart_foldChart]
    rw [he]
    exact hbB.isOpenMap _ (hU.preimage (hflip.comp continuous_foldChart))

end Band

include hcA hiA hoA in
/-- The collar of the piece in `A`. -/
theorem isPieceCollar_pieceSide_left : IsPieceCollar oF (-oA) (pieceSide cA ιA) :=
  isPieceCollar_pieceSide hcA hiA hoA D.continuous_ιA D.injective_ιA D.interior_ιA

include hcB hiB hoB in
/-- The collar of the piece in `B`. -/
theorem isPieceCollar_pieceSide_right : IsPieceCollar oF oB (pieceSide cB ιB) := by
  have ho : (halfLine.prod (-oPB)).Reverses (-oB) cB := fun p => by
    rw [Orientation.prod_neg]
    exact Orientation.PreservesAt.neg_neg (hoB p)
  have h := isPieceCollar_pieceSide hcB hiB ho D.continuous_ιB D.injective_ιB D.interior_ιB
  rwa [Orientation.neg_neg] at h

omit D in
/-- The smooth pieces miss the boundary of the piece. -/
theorem pieceEnd_notMem_range_smoothPart [CompactSpace F] [T2Space A] [T2Space B]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    (h₁ : IsPieceCollar oF (-oA) c₁) (h₂ : IsPieceCollar oF oB c₂) {z : F}
    (hz : z ∈ J.boundary F) :
    GluedSpace.inl _ _ (pieceEnd c₁ z) ∉ range (smoothPart h₁ h₂) := by
  have ha := h₁.isClosedEmbedding_pieceEnd.injective
  have hb := h₂.isClosedEmbedding_pieceEnd.injective
  rintro ⟨(u | v) | w, hw⟩
  · exact u.2 ⟨z, (GluedSpace.inl_injective ha hb hw).symm⟩
  · obtain ⟨y, -, hy⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 hw.symm
    exact v.2 ⟨y, hy.symm⟩
  · have : Nonempty (innerPiece J F) := ⟨(Classical.choose w.2).2⟩
    rw [smoothPart_inr h₁ h₂, eq_comm, inl_eq_innerBicollar_iff h₁ h₂] at hw
    have h := h₁.injective (show c₁ (halfLineMk 0, z) = _ from hw.2)
    simp only [Prod.mk.injEq] at h
    exact (h.2 ▸ (collarCoord (innerCollar J c₁) (fun t => 1 - t) w.1).2.2 :
      z ∈ (J.boundary F)ᶜ) hz

variable {G : EuclideanHalfSpace 1 × P → Seam (pieceSide cA ιA) (pieceSide cB ιB)}
  (hG : IsCreaseCollar ιA ιB cA cB χA χB χ jA jB G)
include hG

omit [FiniteDimensional ℝ E'] [TopologicalSpace A]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B] in
/-- Near a free point at time zero the new collar is the collar of `A`. -/
theorem eventually_eq_inl [CompactSpace Y] [T2Space PA] (hRA : IsClosed (range ιA))
    {q : PA} (hq : q ∉ range ιA) :
    ∀ᶠ z in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), q),
      G (z.1, jA z.2) = GluedSpace.inl _ _ (cA z) := by
  have hp0 : Tendsto (fun w : EuclideanHalfSpace 1 × PA => halfLineCoord w.1)
      (𝓝 (halfLineMk 0, q)) (𝓝 0) := by
    have h : Continuous fun w : EuclideanHalfSpace 1 × PA => halfLineCoord w.1 :=
      continuous_halfLineCoord.comp continuous_fst
    simpa using h.tendsto (halfLineMk 0, q)
  have ht := hp0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))
  by_cases hχ : q ∈ range χA
  · obtain ⟨⟨s, y⟩, rfl⟩ := hχ
    have hs : s < 0 := not_le.1 fun h => hq ((D.mem_range_ιA_iff s y).2 h)
    have hU : IsOpen (χA '' {u | u.1 < s / 2}) :=
      D.isLocalDiffeomorph_χA.isOpenMap _ (isOpen_lt continuous_fst continuous_const)
    filter_upwards [ht, hp0.eventually (ge_mem_nhds (show (0 : ℝ) < -s / 8 by linarith)),
      (continuous_snd.tendsto (halfLineMk 0, χA (s, y))).eventually
        (hU.mem_nhds ⟨(s, y), show s < s / 2 by linarith, rfl⟩)]
      with ⟨t, q'⟩ ht ht' hu
    obtain ⟨⟨s', y'⟩, hs', rfl⟩ := hu
    have hs'' : s' < s / 2 := hs'
    dsimp only at ht ht' ⊢
    rw [← D.χ_of_neg s' (by linarith) y', hG.band, creaseTime_of_le ht, creaseBand,
      if_pos (by dsimp only; linarith), unfoldChart_of_le (by dsimp only; linarith)]
    rfl
  · have hS : IsClosed (χA '' (Icc (-(1 / 2)) 0 ×ˢ univ)) :=
      ((isCompact_Icc.prod isCompact_univ).image
        D.isLocalDiffeomorph_χA.contMDiff.continuous).isClosed
    have hq' : q ∈ (range ιA)ᶜ ∩ (χA '' (Icc (-(1 / 2)) 0 ×ˢ univ))ᶜ :=
      ⟨hq, fun h => hχ (image_subset_range _ _ h)⟩
    filter_upwards [ht, (continuous_snd.tendsto (halfLineMk 0, q)).eventually
      ((hRA.isOpen_compl.inter hS.isOpen_compl).mem_nhds hq')] with ⟨t, q'⟩ ht hu
    rw [hG.farA t q' hu.1 hu.2, creaseTime_of_le ht]

omit [FiniteDimensional ℝ E'] [TopologicalSpace A]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B] in
/-- Near a free point at time zero the new collar is the collar of `B`. -/
theorem eventually_eq_inr [CompactSpace Y] [T2Space PB] (hiA : Injective cA) (hiB : Injective cB)
    (hRB : IsClosed (range ιB)) {q : PB} (hq : q ∉ range ιB) :
    ∀ᶠ z in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), q),
      G (z.1, jB z.2) = GluedSpace.inr _ _ (cB z) := by
  have hp0 : Tendsto (fun w : EuclideanHalfSpace 1 × PB => halfLineCoord w.1)
      (𝓝 (halfLineMk 0, q)) (𝓝 0) := by
    have h : Continuous fun w : EuclideanHalfSpace 1 × PB => halfLineCoord w.1 :=
      continuous_halfLineCoord.comp continuous_fst
    simpa using h.tendsto (halfLineMk 0, q)
  have ht := hp0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))
  by_cases hχ : q ∈ range χB
  · obtain ⟨⟨s, y⟩, rfl⟩ := hχ
    have hs : s < 0 := not_le.1 fun h => hq ((D.mem_range_ιB_iff s y).2 h)
    have hU : IsOpen (χB '' {u | u.1 < s / 2}) :=
      D.isLocalDiffeomorph_χB.isOpenMap _ (isOpen_lt continuous_fst continuous_const)
    filter_upwards [ht, hp0.eventually (ge_mem_nhds (show (0 : ℝ) < -s / 8 by linarith)),
      (continuous_snd.tendsto (halfLineMk 0, χB (s, y))).eventually
        (hU.mem_nhds ⟨(s, y), show s < s / 2 by linarith, rfl⟩)]
      with ⟨t, q'⟩ ht ht' hu
    obtain ⟨⟨s', y'⟩, hs', rfl⟩ := hu
    have hs'' : s' < s / 2 := hs'
    dsimp only at ht ht' ⊢
    have hj : jB (χB (s', y')) = χ (-s', y') := by
      rw [D.χ_of_pos (-s') (by linarith) y', neg_neg]
    rw [hj, hG.band, creaseTime_of_le ht,
      creaseBand_of_nonneg D hiA hiB (by dsimp only; linarith)]
    simp only [neg_neg]
    rw [unfoldChart_of_le (by dsimp only; linarith)]
    rfl
  · have hS : IsClosed (χB '' (Icc (-(1 / 2)) 0 ×ˢ univ)) :=
      ((isCompact_Icc.prod isCompact_univ).image
        D.isLocalDiffeomorph_χB.contMDiff.continuous).isClosed
    have hq' : q ∈ (range ιB)ᶜ ∩ (χB '' (Icc (-(1 / 2)) 0 ×ˢ univ))ᶜ :=
      ⟨hq, fun h => hχ (image_subset_range _ _ h)⟩
    filter_upwards [ht, (continuous_snd.tendsto (halfLineMk 0, q)).eventually
      ((hRB.isOpen_compl.inter hS.isOpen_compl).mem_nhds hq')] with ⟨t, q'⟩ ht hu
    rw [hG.farB t q' hu.1 hu.2, creaseTime_of_le ht]

omit [FiniteDimensional ℝ E'] [TopologicalSpace A]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B] in
/-- The new collar is injective. -/
theorem injective_creaseCollar (hiA : Injective cA) (hiB : Injective cB) : Injective G := by
  have ha : Injective (pieceEnd (pieceSide cA ιA)) :=
    fun a b h => D.injective_ιA (congrArg Prod.snd (hiA h))
  have hb : Injective (pieceEnd (pieceSide cB ιB)) :=
    fun a b h => D.injective_ιB (congrArg Prod.snd (hiB h))
  have bandA : ∀ t z t' q, q ∉ range ιA → jA q ∉ range χ →
      creaseBand ιA ιB cA cB χA χB (t, z) ≠ GluedSpace.inl _ _ (cA (t', q)) := by
    intro t z t' q hq hp h
    have he := hiA ((inl_eq_creaseBand_iff D hiA hiB).1 h.symm).2
    simp only [Prod.mk.injEq] at he
    have hs : (unfoldChart (t, z)).2.1 < 0 :=
      not_le.1 fun hc => hq (he.2 ▸ (D.mem_range_ιA_iff _ (unfoldChart (t, z)).2.2).2 hc)
    exact hp ⟨(unfoldChart (t, z)).2, by rw [he.2]; exact D.χ_of_neg _ hs _⟩
  have bandB : ∀ t z t' q, q ∉ range ιB → jB q ∉ range χ →
      creaseBand ιA ιB cA cB χA χB (t, z) ≠ GluedSpace.inr _ _ (cB (t', q)) := by
    intro t z t' q hq hp h
    have he := hiB ((inr_eq_creaseBand_iff D hiA hiB).1 h.symm).2
    simp only [Prod.mk.injEq] at he
    have hs : (unfoldChart (t, (-z.1, z.2))).2.1 < 0 := not_le.1 fun hc =>
      hq (he.2 ▸ (D.mem_range_ιB_iff _ (unfoldChart (t, (-z.1, z.2))).2.2).2 hc)
    refine hp ⟨(-(unfoldChart (t, (-z.1, z.2))).2.1, (unfoldChart (t, (-z.1, z.2))).2.2), ?_⟩
    rw [D.χ_of_pos _ (neg_pos.2 hs), neg_neg, he.2]
  have farAB : ∀ t q t' q', q ∉ range ιA →
      GluedSpace.inl _ _ (cA (t, q)) ≠
        GluedSpace.inr (pieceEnd (pieceSide cA ιA)) (pieceEnd (pieceSide cB ιB)) (cB (t', q')) := by
    intro t q t' q' hq h
    obtain ⟨z, hz, -⟩ := (GluedSpace.inl_eq_inr_iff ha hb).1 h
    exact hq ⟨z, (congrArg Prod.snd (hiA hz)).symm⟩
  rintro ⟨t, p⟩ ⟨t', p'⟩ h
  rcases band_or_far D p with ⟨z, rfl⟩ | ⟨hp, q, hq, hS, rfl⟩ | ⟨hp, q, hq, hS, rfl⟩ <;>
    rcases band_or_far D p' with ⟨z', rfl⟩ | ⟨hp', q', hq', hS', rfl⟩ | ⟨hp', q', hq', hS', rfl⟩
  · rw [hG.band, hG.band] at h
    have h' := injective_creaseBand D hiA hiB h
    simp only [Prod.mk.injEq] at h'
    rw [injective_creaseTime h'.1, h'.2]
  · rw [hG.band, hG.farA t' q' hq' hS'] at h
    exact absurd h (bandA _ _ _ _ hq' hp')
  · rw [hG.band, hG.farB t' q' hq' hS'] at h
    exact absurd h (bandB _ _ _ _ hq' hp')
  · rw [hG.band, hG.farA t q hq hS] at h
    exact absurd h.symm (bandA _ _ _ _ hq hp)
  · rw [hG.farA t q hq hS, hG.farA t' q' hq' hS'] at h
    have h' := hiA (GluedSpace.inl_injective ha hb h)
    simp only [Prod.mk.injEq] at h'
    rw [injective_creaseTime h'.1, h'.2]
  · rw [hG.farA t q hq hS, hG.farB t' q' hq' hS'] at h
    exact absurd h (farAB _ _ _ _ hq)
  · rw [hG.band, hG.farB t q hq hS] at h
    exact absurd h.symm (bandB _ _ _ _ hq hp)
  · rw [hG.farA t' q' hq' hS', hG.farB t q hq hS] at h
    exact absurd h.symm (farAB _ _ _ _ hq')
  · rw [hG.farB t q hq hS, hG.farB t' q' hq' hS'] at h
    have h' := hiB (GluedSpace.inr_injective ha hb h)
    simp only [Prod.mk.injEq] at h'
    rw [injective_creaseTime h'.1, h'.2]

section Links

variable [CompactSpace F] [T2Space A] [T2Space B] [CompactSpace Y]

include hcA hiA hoA hcB hiB hoB

/-- Far from the crease on the side of `A` the new collar is smooth on the smooth pieces. -/
theorem exists_link_farA [T2Space PA] (hRA : IsClosed (range ιA)) {t : EuclideanHalfSpace 1}
    {q : PA} (hq : q ∉ range ιA) (hS : q ∉ χA '' (Icc (-(1 / 2)) 0 ×ˢ univ)) :
    let h₁ := isPieceCollar_pieceSide_left D hcA hiA hoA
    let h₂ := isPieceCollar_pieceSide_right D hcB hiB hoB
    ∃ φ : _ → smoothPieces h₁ h₂,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ (t, jA q) ∧
      (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ (t, jA q) ∧
      ∀ᶠ z in 𝓝 (t, jA q), G z = smoothPart h₁ h₂ (φ z) := by
  intro h₁ h₂
  obtain ⟨hd, ho⟩ := D.free_jA q hq
  have hinv : hd.localInverse (jA q) = q :=
    hd.localInverse_left_inv hd.localInverse_mem_target
  refine exists_link_inl h₁ h₂ (isLocalDiffeomorphAt_farSide hcA hd t)
    (preservesAt_farSide hcA hd hoA ho t) ?_ ?_
  · rintro ⟨z, hz⟩
    have h := congrArg Prod.snd (hiA hz)
    simp only [Prod.map, hinv] at h
    exact hq ⟨z, h⟩
  · have hS' : IsClosed (χA '' (Icc (-(1 / 2)) 0 ×ˢ univ)) :=
      ((isCompact_Icc.prod isCompact_univ).image
        D.isLocalDiffeomorph_χA.contMDiff.continuous).isClosed
    have hc : Tendsto (fun w : EuclideanHalfSpace 1 × P => hd.localInverse w.2)
        (𝓝 (t, jA q)) (𝓝 q) := by
      have h := hd.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt.tendsto
      rw [hinv] at h
      exact h.comp (continuous_snd.tendsto _)
    filter_upwards [hc.eventually ((hRA.isOpen_compl.inter hS'.isOpen_compl).mem_nhds ⟨hq, hS⟩),
      (continuous_snd.tendsto (t, jA q)).eventually hd.localInverse_eventuallyEq_right]
      with ⟨t', p'⟩ hw hw'
    have hw'' : jA (hd.localInverse p') = p' := hw'
    conv_lhs => rw [← hw'']
    rw [hG.farA t' _ hw.1 hw.2]
    rfl

/-- Far from the crease on the side of `B` the new collar is smooth on the smooth pieces. -/
theorem exists_link_farB [T2Space PB] (hRB : IsClosed (range ιB)) {t : EuclideanHalfSpace 1}
    {q : PB} (hq : q ∉ range ιB) (hS : q ∉ χB '' (Icc (-(1 / 2)) 0 ×ˢ univ)) :
    let h₁ := isPieceCollar_pieceSide_left D hcA hiA hoA
    let h₂ := isPieceCollar_pieceSide_right D hcB hiB hoB
    ∃ φ : _ → smoothPieces h₁ h₂,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ (t, jB q) ∧
      (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ (t, jB q) ∧
      ∀ᶠ z in 𝓝 (t, jB q), G z = smoothPart h₁ h₂ (φ z) := by
  intro h₁ h₂
  obtain ⟨hd, ho⟩ := D.free_jB q hq
  have hinv : hd.localInverse (jB q) = q :=
    hd.localInverse_left_inv hd.localInverse_mem_target
  refine exists_link_inr h₁ h₂ (isLocalDiffeomorphAt_farSide hcB hd t)
    (preservesAt_farSide hcB hd hoB ho t) ?_ ?_
  · rintro ⟨z, hz⟩
    have h := congrArg Prod.snd (hiB hz)
    simp only [Prod.map, hinv] at h
    exact hq ⟨z, h⟩
  · have hS' : IsClosed (χB '' (Icc (-(1 / 2)) 0 ×ˢ univ)) :=
      ((isCompact_Icc.prod isCompact_univ).image
        D.isLocalDiffeomorph_χB.contMDiff.continuous).isClosed
    have hc : Tendsto (fun w : EuclideanHalfSpace 1 × P => hd.localInverse w.2)
        (𝓝 (t, jB q)) (𝓝 q) := by
      have h := hd.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt.tendsto
      rw [hinv] at h
      exact h.comp (continuous_snd.tendsto _)
    filter_upwards [hc.eventually ((hRB.isOpen_compl.inter hS'.isOpen_compl).mem_nhds ⟨hq, hS⟩),
      (continuous_snd.tendsto (t, jB q)).eventually hd.localInverse_eventuallyEq_right]
      with ⟨t', p'⟩ hw hw'
    have hw'' : jB (hd.localInverse p') = p' := hw'
    conv_lhs => rw [← hw'']
    rw [hG.farB t' _ hw.1 hw.2]
    rfl

omit [CompactSpace F] [T2Space A] [T2Space B] [CompactSpace Y] hcA hiA hoA hcB hiB hoB in
omit [FiniteDimensional ℝ E'] [TopologicalSpace A]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') A] [IsManifold ((𝓡∂ 1).prod J) ∞ A]
  [TopologicalSpace B] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H') B]
  [IsManifold ((𝓡∂ 1).prod J) ∞ B] in
/-- Near the crease the new collar is the collar over the crease in the coordinates of `χ`. -/
theorem eventually_eq_creaseBand [Nonempty (ℝ × Y)] (t : EuclideanHalfSpace 1) (z : ℝ × Y) :
    ∀ᶠ w in 𝓝 (t, χ z),
      G w = creaseBand ιA ιB cA cB χA χB (Prod.map creaseTime (invFun χ) w) := by
  filter_upwards [(continuous_snd.tendsto (t, χ z)).eventually
    (D.isLocalDiffeomorph_χ.isOpen_range.mem_nhds ⟨z, rfl⟩)] with ⟨t', p'⟩ hw
  obtain ⟨z', rfl⟩ := hw
  simp only [Prod.map, leftInverse_invFun D.injective_χ z']
  exact hG.band t' z'

omit [CompactSpace Y] in
/-- At the crease the new collar is smooth on the smooth pieces where it meets them. -/
theorem exists_link_band {t : EuclideanHalfSpace 1} {z : ℝ × Y}
    (hz : G (t, χ z) ∈ range (smoothPart (isPieceCollar_pieceSide_left D hcA hiA hoA)
      (isPieceCollar_pieceSide_right D hcB hiB hoB))) :
    let h₁ := isPieceCollar_pieceSide_left D hcA hiA hoA
    let h₂ := isPieceCollar_pieceSide_right D hcB hiB hoB
    ∃ φ : _ → smoothPieces h₁ h₂,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ (t, χ z) ∧
      (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ (t, χ z) ∧
      ∀ᶠ w in 𝓝 (t, χ z), G w = smoothPart h₁ h₂ (φ w) := by
  intro h₁ h₂
  obtain ⟨s, y⟩ := z
  have : Nonempty (ℝ × Y) := ⟨(s, y)⟩
  have hχr : ∀ u, invFun χ (χ u) = u := leftInverse_invFun D.injective_χ
  have hr : ∀ u, IsLocalDiffeomorphAt J (𝓘(ℝ).prod K) ∞ (invFun χ) (χ u) :=
    isLocalDiffeomorphAt_invFun_of_injective D.isLocalDiffeomorph_χ D.injective_χ
  have hev := eventually_eq_creaseBand D hG t (s, y)
  have hcont : Tendsto (fun w : EuclideanHalfSpace 1 × P => invFun χ w.2)
      (𝓝 (t, χ (s, y))) (𝓝 (s, y)) := by
    have h := (hr (s, y)).contMDiffAt.continuousAt.tendsto
    rw [hχr] at h
    exact h.comp (continuous_snd.tendsto _)
  have hst : Tendsto (fun w : EuclideanHalfSpace 1 × P => (invFun χ w.2).1)
      (𝓝 (t, χ (s, y))) (𝓝 s) := (continuous_fst.tendsto _).comp hcont
  have hA : ∀ s' y', s' < 0 → ∀ t',
      (-(halfLine.prod oP)).PreservesAt oA
        (bandMap cA χA ∘ unfoldChart ∘ Prod.map creaseTime (invFun χ)) (t', χ (s', y')) := by
    intro s' y' hs' t'
    have hq : χA (s', y') ∉ range ιA := fun h => not_le.2 hs' ((D.mem_range_ιA_iff s' y').1 h)
    refine preservesAt_bandSide hcA D.isLocalDiffeomorph_χA (hr _) (by rwa [hχr]) hoA
      (jA := jA) ?_ ?_ ?_ ?_ t'
    · rw [hχr]; exact (D.free_jA _ hq).1
    · rw [hχr]; exact (D.free_jA _ hq).2
    · rw [hχr, D.χ_of_neg s' hs' y']
    · rw [hχr]
      filter_upwards [(continuous_fst.tendsto (s', y')).eventually (eventually_lt_nhds hs')]
        with u hu
      rw [← D.χ_of_neg u.1 hu u.2, hχr]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine exists_link_inl h₁ h₂ (isLocalDiffeomorphAt_bandSide hcA D.isLocalDiffeomorph_χA
      (hr _) (by rwa [hχr]) t) (hA s y hs t) ?_ ?_
    · rintro ⟨x, hx⟩
      simp only [comp_apply, Prod.map, hχr] at hx
      exact bandMap_unfoldChart_ne hiA (fun a b => (D.mem_range_ιA_iff a b).1)
        (q := (creaseTime t, (s, y))) hs (mem_range_self x) hx.symm
    · filter_upwards [hev, hst.eventually (eventually_lt_nhds hs)] with w hw hw'
      rw [hw, creaseBand, if_pos (by exact hw'.le)]
      rfl
  · have ht : 0 < halfLineCoord (creaseTime t) := by
      rcases (halfLineCoord_nonneg (creaseTime t)).eq_or_lt with h | h
      · exfalso
        obtain ⟨x, hxA, -⟩ := D.exists_piece 0 le_rfl y
        refine pieceEnd_notMem_range_smoothPart h₁ h₂ ((mem_boundary_iff_of_eq D hxA).2 rfl) ?_
        have ht0 : creaseTime t = halfLineMk 0 := halfLine_ext (by simp [← h])
        rw [hG.band, creaseBand, if_pos le_rfl,
          unfoldChart_of_eq_zero le_rfl (by simp [← h]), ht0] at hz
        simpa [bandMap, pieceEnd, pieceSide, hxA] using hz
      · exact h
    obtain ⟨oR, hpos, hneg⟩ := exists_lineOrientation
    obtain ⟨x, hxA, -⟩ := D.exists_piece _ ht.le y
    have hx : x ∉ J.boundary F := fun hb => ht.ne' ((mem_boundary_iff_of_eq D hxA).1 hb)
    let x' : innerPiece J F := ⟨x, hx⟩
    have : Nonempty (innerPiece J F) := ⟨x'⟩
    have hι : IsLocalDiffeomorphAt J J ∞ (ιA ∘ Subtype.val) x' :=
      IsLocalDiffeomorphAt.comp J PA (Manifold.isLocalDiffeomorph_subtype_val (innerPiece J F) x')
        (D.interior_ιA x hx).1
    have hιx : (ιA ∘ Subtype.val) x' = χA (halfLineCoord (creaseTime t), y) := hxA
    have hρ : IsLocalDiffeomorphAt J J ∞ hι.localInverse (χA (halfLineCoord (creaseTime t), y)) :=
      hιx ▸ hι.localInverse_isLocalDiffeomorphAt
    have hρr : ∀ᶠ v in 𝓝 (χA (halfLineCoord (creaseTime t), y)),
        ιA (hι.localInverse v).1 = v := hιx ▸ hι.localInverse_eventuallyEq_right
    let g : EuclideanHalfSpace 1 × P → ℝ × innerPiece J F := fun w =>
      ((invFun χ w.2).1,
        hι.localInverse (χA (halfLineCoord (creaseTime w.1), (invFun χ w.2).2)))
    have hgd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) (𝓘(ℝ).prod J) ∞ g (t, χ (0, y)) := by
      have h1 := isLocalDiffeomorphAt_prodMap_creaseTime (hr (0, y)) t
      have h2 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ).prod K))
          (𝓘(ℝ).prod (𝓘(ℝ).prod K)) ∞
          (fun q : EuclideanHalfSpace 1 × (ℝ × Y) => (halfLineCoord q.1, q.2))
          (creaseTime t, invFun χ (χ (0, y))) :=
        isLocalDiffeomorphAt_prod_comp_halfLineCoord (κ := id) contDiff_id (fun u => by simp) ht
      have h3 := (creaseSwap K Y).isLocalDiffeomorph
        (halfLineCoord (creaseTime t), invFun χ (χ (0, y)))
      have h4 : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓘(ℝ).prod K)) (𝓘(ℝ).prod J) ∞
          (Prod.map id (hι.localInverse ∘ χA))
          (creaseSwap K Y (halfLineCoord (creaseTime t), invFun χ (χ (0, y)))) := by
        rw [hχr]
        exact IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)
          (IsLocalDiffeomorphAt.comp J (innerPiece J F) (D.isLocalDiffeomorph_χA _) hρ)
      exact IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod J) (ℝ × innerPiece J F)
        (IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod (𝓘(ℝ).prod K)) (ℝ × (ℝ × Y))
          (IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod (𝓘(ℝ).prod K)) (ℝ × (ℝ × Y)) h1 h2) h3) h4
    have hσ : Tendsto (fun w : EuclideanHalfSpace 1 × P => halfLineCoord (creaseTime w.1))
        (𝓝 (t, χ (0, y))) (𝓝 (halfLineCoord (creaseTime t))) :=
      ((continuous_halfLineCoord.comp continuous_creaseTime).comp continuous_fst).tendsto _
    have hnear : ∀ᶠ w in 𝓝 (t, χ (0, y)),
        G w = creaseBand ιA ιB cA cB χA χB (Prod.map creaseTime (invFun χ) w) ∧
        w.2 ∈ range χ ∧
        4 * |(invFun χ w.2).1| ≤ halfLineCoord (creaseTime w.1) ∧
        ιA (g w).2.1 = χA (halfLineCoord (creaseTime w.1), (invFun χ w.2).2) := by
      have h1 := (hst.abs.const_mul 4).eventually_lt hσ (by simpa using ht)
      have h2 : Tendsto (fun w : EuclideanHalfSpace 1 × P =>
          χA (halfLineCoord (creaseTime w.1), (invFun χ w.2).2)) (𝓝 (t, χ (0, y)))
          (𝓝 (χA (halfLineCoord (creaseTime t), y))) :=
        (D.isLocalDiffeomorph_χA.contMDiff.continuous.tendsto _).comp
          (hσ.prodMk_nhds ((continuous_snd.tendsto _).comp hcont))
      filter_upwards [hev, (continuous_snd.tendsto (t, χ (0, y))).eventually
        (D.isLocalDiffeomorph_χ.isOpen_range.mem_nhds ⟨(0, y), rfl⟩), h1, h2.eventually hρr]
        with w hw hw' hw'' hρ' using ⟨hw, hw', hw''.le, hρ'⟩
    refine exists_link_bicollar h₁ h₂ hpos hneg hgd ?_ (by simp [g, hχr]) ?_
    · refine Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp) hgd ?_
      have hlim : Tendsto (fun e : ℝ => ((t, χ (e, y)) : EuclideanHalfSpace 1 × P))
          (𝓝[<] 0) (𝓝 (t, χ (0, y))) :=
        ((continuous_const.prodMk (D.isLocalDiffeomorph_χ.contMDiff.continuous.comp
          (continuous_id.prodMk continuous_const))).tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [hlim.eventually hnear.eventually_nhds, self_mem_nhdsWithin] with e he he'
      have he0 : e < 0 := he'
      obtain ⟨-, -, hcone, hρe⟩ := he.self_of_nhds
      set gA := bandMap cA χA ∘ unfoldChart ∘ Prod.map creaseTime (invFun χ)
      have hgA : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ gA (t, χ (e, y)) :=
        isLocalDiffeomorphAt_bandSide hcA D.isLocalDiffeomorph_χA (hr _) (by rwa [hχr]) t
      have hgAv : ∀ w : EuclideanHalfSpace 1 × P,
          4 * |(invFun χ w.2).1| ≤ halfLineCoord (creaseTime w.1) →
          ιA (g w).2.1 = χA (halfLineCoord (creaseTime w.1), (invFun χ w.2).2) →
          gA w = innerCollar J (pieceSide cA ιA) (halfLineMk (-(invFun χ w.2).1), (g w).2) := by
        intro w hw hw'
        simp only [gA, comp_apply, Prod.map, bandMap, innerCollar, pieceSide, hw']
        rw [unfoldChart_of_le' (q := (creaseTime w.1, invFun χ w.2)) hw]
      have hpos' : 0 < halfLineCoord ((halfLineMk (-(invFun χ (χ (e, y))).1),
          (g (t, χ (e, y))).2) : EuclideanHalfSpace 1 × innerPiece J F).1 := by
        simp [hχr, he0]
      have hκ := isLocalDiffeomorphAt_collarCoord h₁.isLocalDiffeomorph_innerCollar
        h₁.injective_innerCollar (φ := fun u => (0 : ℝ) - u) (ψ := fun u => (0 : ℝ) - u)
        (by fun_prop) (by fun_prop) (fun u => by ring) (fun u => by ring) hpos'
      have hκo := (preservesAt_innerCoord h₁ h₂ hpos hneg hpos').1 0
      rw [← hgAv _ hcone hρe] at hκ hκo
      refine Orientation.PreservesAt.congr_of_eventuallyEq
        (hκo.comp (hA e y he0 t) (hκ.mdifferentiableAt (by simp))
          (hgA.mdifferentiableAt (by simp))) ?_
      have hneg' : ∀ᶠ w in 𝓝 (t, χ (e, y)), (invFun χ w.2).1 < 0 := by
        have h : Tendsto (fun w : EuclideanHalfSpace 1 × P => (invFun χ w.2).1)
            (𝓝 (t, χ (e, y))) (𝓝 e) := by
          have h' := ((continuous_fst.tendsto _).comp
            (hr (e, y)).contMDiffAt.continuousAt.tendsto).comp
              (continuous_snd.tendsto (t, χ (e, y)))
          simpa [hχr, comp_def] using h'
        exact h.eventually (eventually_lt_nhds he0)
      filter_upwards [he, hneg'] with w hw hw'
      rw [comp_apply, hgAv w hw.2.2.1 hw.2.2.2,
        collarCoord_apply h₁.injective_innerCollar]
      simp [g, max_eq_left (neg_nonneg.2 hw'.le)]
    · filter_upwards [hnear] with w ⟨hw, hwr, hcone, hρw⟩
      rw [hw]
      rcases le_total (invFun χ w.2).1 0 with h | h
      · rw [creaseBand, if_pos (by exact h), innerBicollar,
          glueBicollar_of_nonpos (show (g w).1 ≤ 0 from h)]
        simp only [bandMap, Prod.map, pieceSide, hρw]
        rw [unfoldChart_of_le' (q := (creaseTime w.1, invFun χ w.2)) hcone]
      · rw [creaseBand_of_nonneg D hiA hiB (by exact h), innerBicollar,
          glueBicollar_of_nonneg (a := pieceEnd (pieceSide cA ιA))
            (b := pieceEnd (pieceSide cB ιB)) (fun _ => rfl) (fun _ => rfl)
            (show 0 ≤ (g w).1 from h)]
        obtain ⟨x₂, hA₂, hB₂⟩ := D.exists_piece _ (halfLineCoord_nonneg (creaseTime w.1))
          (invFun χ w.2).2
        have hx₂ : x₂ = (g w).2.1 := D.injective_ιA (hA₂.trans hρw.symm)
        subst hx₂
        simp only [bandMap, Prod.map, pieceSide, hB₂]
        rw [unfoldChart_of_le' (q := (creaseTime w.1, (-(invFun χ w.2).1, (invFun χ w.2).2)))
          (by simpa using hcone)]
        simp [g]
  · have hrd : IsLocalDiffeomorphAt J (𝓘(ℝ).prod K) ∞ (creaseFlip K Y ∘ invFun χ) (χ (s, y)) :=
      IsLocalDiffeomorphAt.comp (𝓘(ℝ).prod K) (ℝ × Y) (hr _)
        ((creaseFlip K Y).isLocalDiffeomorph _)
    have hflip : ∀ u : ℝ × Y, (creaseFlip K Y ∘ invFun χ) (χ u) = (-u.1, u.2) := fun u => by
      rw [comp_apply, hχr]
      rfl
    have hneg : ((creaseFlip K Y ∘ invFun χ) (χ (s, y))).1 < 0 := by
      rw [hflip]
      exact neg_lt_zero.2 hs
    have hq : χB (-s, y) ∉ range ιB := fun h =>
      absurd ((D.mem_range_ιB_iff (-s) y).1 h) (by linarith)
    refine exists_link_inr h₁ h₂
      (isLocalDiffeomorphAt_bandSide hcB D.isLocalDiffeomorph_χB hrd hneg t)
      (preservesAt_bandSide hcB D.isLocalDiffeomorph_χB hrd hneg hoB (jA := jB) ?_ ?_ ?_ ?_ t)
      ?_ ?_
    · rw [hflip]; exact (D.free_jB _ hq).1
    · rw [hflip]; exact (D.free_jB _ hq).2
    · rw [hflip, D.χ_of_pos s hs y]
    · rw [hflip]
      filter_upwards [(continuous_fst.tendsto (-s, y)).eventually
        (eventually_lt_nhds (neg_lt_zero.2 hs))] with u hu
      have h : jB (χB u) = χ (-u.1, u.2) := by
        rw [D.χ_of_pos (-u.1) (neg_pos.2 hu) u.2, neg_neg]
      rw [h, hflip, neg_neg]
    · rintro ⟨x, hx⟩
      simp only [comp_apply, Prod.map] at hx
      exact bandMap_unfoldChart_ne hiB (fun a b => (D.mem_range_ιB_iff a b).1)
        (q := (creaseTime t, (creaseFlip K Y ∘ invFun χ) (χ (s, y)))) hneg (mem_range_self x)
        hx.symm
    · filter_upwards [hev, hst.eventually (eventually_gt_nhds hs)] with w hw hw'
      rw [hw, creaseBand_of_nonneg D hiA hiB (by exact hw'.le)]
      rfl

end Links

end Proof

/-- **Gluing along a piece, with the crease smoothed.**  The collar of the result is the collar of
`A` and of `B` near the free parts, and at the crease their collars after the corner is opened. -/
theorem exists_bounding_isPieceGluing [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B]
    [CompactSpace F] [T2Space F] [CompactSpace Y] [T2Space Y] [T2Space P] [BoundarylessManifold J P]
    {oF : Manifold.Orientation J F}
    {oPA : Manifold.Orientation J PA} {oPB : Manifold.Orientation J PB}
    {oP : Manifold.Orientation J P} {ιA : F → PA} {ιB : F → PB} {χA : ℝ × Y → PA}
    {χB : ℝ × Y → PB} {χ : ℝ × Y → P} {jA : PA → P} {jB : PB → P}
    (D : CreaseData oF oPA oPB oP K ιA ιB χA χB χ jA jB)
    {oA : Manifold.Orientation ((𝓡∂ 1).prod J) A} {cA : EuclideanHalfSpace 1 × PA → A}
    (hcA : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cA) (hiA : Injective cA)
    (hoA : (halfLine.prod oPA).Reverses oA cA)
    (hbA : ((𝓡∂ 1).prod J).boundary A = cA '' {p | p.1.1 0 = 0})
    {oB : Manifold.Orientation ((𝓡∂ 1).prod J) B} {cB : EuclideanHalfSpace 1 × PB → B}
    (hcB : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ cB) (hiB : Injective cB)
    (hoB : (halfLine.prod oPB).Reverses oB cB)
    (hbB : ((𝓡∂ 1).prod J).boundary B = cB '' {p | p.1.1 0 = 0}) :
    ∃ (W : BordismB.Bounding J P oP) (i₁ : A → W.carrier) (i₂ : B → W.carrier),
      BordismB.IsPieceGluing ((𝓡∂ 1).prod J) J (fun p => cA (p.1, ιA p.2))
        (fun p => cB (p.1, ιB p.2)) oA oB W.orientation i₁ i₂ ∧
      (∀ q ∉ range ιA, ∀ᶠ z in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), q),
        W.collar (z.1, jA z.2) = i₁ (cA z)) ∧
      (∀ q ∉ range ιB, ∀ᶠ z in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), q),
        W.collar (z.1, jB z.2) = i₂ (cB z)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : EuclideanHalfSpace 1, halfLineCoord t < ε → ∀ s : ℝ, ∀ y,
        (s ≤ 0 → W.collar (t, χ (s, y)) =
          i₁ (cA (halfLineMk (cornerUnfold (-s, halfLineCoord t)).2,
            χA (-(cornerUnfold (-s, halfLineCoord t)).1, y)))) ∧
        (0 ≤ s → W.collar (t, χ (s, y)) =
          i₂ (cB (halfLineMk (cornerUnfold (s, halfLineCoord t)).2,
            χB (-(cornerUnfold (s, halfLineCoord t)).1, y)))) := by
  have : T2Space PA := .of_injective_continuous (f := fun q => cA (halfLineMk 0, q))
    (fun a b h => congrArg Prod.snd (hiA h))
    (hcA.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
  have : T2Space PB := .of_injective_continuous (f := fun q => cB (halfLineMk 0, q))
    (fun a b h => congrArg Prod.snd (hiB h))
    (hcB.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
  have hRA : IsClosed (range ιA) := (isCompact_range D.continuous_ιA).isClosed
  have hRB : IsClosed (range ιB) := (isCompact_range D.continuous_ιB).isClosed
  have h₁ := isPieceCollar_pieceSide_left D hcA hiA hoA
  have h₂ := isPieceCollar_pieceSide_right D hcB hiB hoB
  obtain ⟨G, hG⟩ := exists_isCreaseCollar D (cA := cA) (cB := cB)
  have hlink : ∀ w, G w ∈ range (smoothPart h₁ h₂) → ∃ φ : _ → smoothPieces h₁ h₂,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ w ∧
      (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ w ∧
      ∀ᶠ z in 𝓝 w, G z = smoothPart h₁ h₂ (φ z) := by
    rintro ⟨t, p⟩ hw
    rcases band_or_far D p with ⟨z, rfl⟩ | ⟨-, q, hq, hS, rfl⟩ | ⟨-, q, hq, hS, rfl⟩
    · exact exists_link_band D hcA hiA hoA hcB hiB hoB hG hw
    · exact exists_link_farA D hcA hiA hoA hcB hiB hoB hG hRA hq hS
    · exact exists_link_farB D hcA hiA hoA hcB hiB hoB hG hRB hq hS
  have hnhds : ∀ w, map G (𝓝 w) = 𝓝 (G w) := by
    have hsmooth : ∀ w, (∃ φ : _ → smoothPieces h₁ h₂,
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ φ w ∧
        (-(halfLine.prod oP)).PreservesAt (smoothOrientation h₁ h₂) φ w ∧
        ∀ᶠ z in 𝓝 w, G z = smoothPart h₁ h₂ (φ z)) → map G (𝓝 w) = 𝓝 (G w) := by
      rintro w ⟨φ, hφ, -, he⟩
      rw [map_congr (m₂ := smoothPart h₁ h₂ ∘ φ) he, ← map_map, hφ.map_nhds_eq',
        (isLocalHomeomorph_smoothPart h₁ h₂).map_nhds_eq, he.self_of_nhds]
    rintro ⟨t, p⟩
    rcases band_or_far D p with ⟨z, rfl⟩ | ⟨-, q, hq, hS, rfl⟩ | ⟨-, q, hq, hS, rfl⟩
    · have : Nonempty (ℝ × Y) := ⟨z⟩
      have he := eventually_eq_creaseBand D hG t z
      have hm := isLocalDiffeomorphAt_prodMap_creaseTime
        (isLocalDiffeomorphAt_invFun_of_injective D.isLocalDiffeomorph_χ D.injective_χ z) t
      rw [map_congr (m₂ := creaseBand ιA ιB cA cB χA χB ∘ Prod.map creaseTime (invFun χ)) he,
        ← map_map, hm.map_nhds_eq',
        (isOpenEmbedding_creaseBand D hcA hiA hcB hiB).map_nhds_eq, he.self_of_nhds]
    · exact hsmooth _ (exists_link_farA D hcA hiA hoA hcB hiB hoB hG hRA hq hS)
    · exact hsmooth _ (exists_link_farB D hcA hiA hoA hcB hiB hoB hG hRB hq hS)
  have hopen : IsOpenEmbedding G := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun w => (hnhds w).le)
    (injective_creaseCollar D hG hiA hiB)
    (isOpenMap_iff_nhds_le.2 fun w => (hnhds w).ge)
  have hA0 : ∀ q ∉ range ιA,
      G (halfLineMk 0, jA q) = GluedSpace.inl _ _ (cA (halfLineMk 0, q)) := fun q hq =>
    (eventually_eq_inl D hG hRA hq).self_of_nhds
  have hB0 : ∀ q ∉ range ιB,
      G (halfLineMk 0, jB q) = GluedSpace.inr _ _ (cB (halfLineMk 0, q)) := fun q hq =>
    (eventually_eq_inr D hG hiA hiB hRB hq).self_of_nhds
  have hz0 : (halfLineMk 0 : EuclideanHalfSpace 1).1 0 = 0 :=
    halfLineCoord_mk_of_nonneg le_rfl
  have hzero : ∀ v : EuclideanHalfSpace 1, v.1 0 = 0 → v = halfLineMk 0 := fun v hv =>
    halfLine_ext (hv.trans hz0.symm)
  have hedge : ∀ x ∈ J.boundary F,
      GluedSpace.inl _ _ (pieceEnd (pieceSide cA ιA) x) ∈ range G := by
    intro x hx
    obtain ⟨y, hy⟩ := D.exists_of_mem_boundary x hx
    refine ⟨(halfLineMk 0, χ (0, y)), ?_⟩
    rw [hG.band, creaseTime_zero, creaseBand, if_pos le_rfl,
      unfoldChart_of_eq_zero le_rfl (by simp)]
    simp [bandMap, pieceEnd, pieceSide, hy]
  have hAend : ∀ a ∈ ((𝓡∂ 1).prod J).boundary A, a ∉ range (pieceEnd (pieceSide cA ιA)) →
      GluedSpace.inl _ _ a ∈ G '' {p | p.1.1 0 = 0} := by
    intro a ha ha'
    rw [hbA] at ha
    obtain ⟨⟨v, q⟩, hv, rfl⟩ := ha
    obtain rfl := hzero v hv
    have hq : q ∉ range ιA := fun ⟨z, hz⟩ => ha' ⟨z, by simp [pieceEnd, pieceSide, hz]⟩
    exact ⟨(halfLineMk 0, jA q), hz0, hA0 q hq⟩
  have hBend : ∀ b ∈ ((𝓡∂ 1).prod J).boundary B, b ∉ range (pieceEnd (pieceSide cB ιB)) →
      GluedSpace.inr _ _ b ∈ G '' {p | p.1.1 0 = 0} := by
    intro b hb hb'
    rw [hbB] at hb
    obtain ⟨⟨v, q⟩, hv, rfl⟩ := hb
    obtain rfl := hzero v hv
    have hq : q ∉ range ιB := fun ⟨z, hz⟩ => hb' ⟨z, by simp [pieceEnd, pieceSide, hz]⟩
    exact ⟨(halfLineMk 0, jB q), hz0, hB0 q hq⟩
  obtain ⟨W, e, hW, hWG⟩ := exists_bounding_of_completion h₁ h₂ hopen hlink hedge hAend hBend
  refine ⟨W, _, _, hW, fun q hq => ?_, fun q hq => ?_, 1 / 32, by norm_num,
    fun t ht s y => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · filter_upwards [eventually_eq_inl D hG hRA hq] with z hz
    rw [hWG, hz]
    rfl
  · filter_upwards [eventually_eq_inr D hG hiA hiB hRB hq] with z hz
    rw [hWG, hz]
    rfl
  · rw [hWG, hG.band, creaseTime_of_le ht.le, creaseBand, if_pos (by exact hs)]
    rfl
  · rw [hWG, hG.band, creaseTime_of_le ht.le, creaseBand_of_nonneg D hiA hiB (by exact hs)]
    simp [bandMap, unfoldChart]

end BordismPresentation.Signature

end
