/-
The rim data of a horizontal gluing.
-/
import Canon.Lemmas.Bordism.SideCollar
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.FreeSides
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.CornerShift

/-!
# The rim of the middle cylinder of a horizontal gluing

In a horizontal gluing with collared gluings of the sources and of the targets, the middle
cylinder has a rim with three kinds of parts: the two corners, the two ends and the side.  The
charts of the two closed-up 3-manifolds and of the glued one along these parts are one rim patch,
seen from its two sides, whose overlaps are compatible and whose rim is covered by a compact part.

## Main results

* `BordismB.CSig.IsJoinedClosedUp.exists_rimPatch`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Manifold (halfLineMk halfLineCoord halfLineCoord_mk_of_nonneg)
open BordismPresentation.Signature

noncomputable section

namespace BordismB.CSig

open ClosedOrientedManifold (empty)

variable {A B C : Obj}

/-- The point of a strip at the corner over `y`. -/
def stripMid {M : ClosedOrientedManifold 1} {η : ℝ} (hη : 0 < η) (y : M.carrier) : endStrip M η :=
  ⟨(cylinderDiffeomorph M).symm (⟨1 / 2, by norm_num, by norm_num⟩, y), by
    show |((cylinderDiffeomorph M ((cylinderDiffeomorph M).symm _)).1 : ℝ) - 1 / 2| < η
    rw [Diffeomorph.apply_symm_apply]
    simpa using hη⟩

/-- A point of a strip with height `0` is at the corner. -/
theorem eq_stripMid {M : ClosedOrientedManifold 1} {η : ℝ} (hη : 0 < η) {c : endStrip M η}
    (hc : (stripCoord M η c).1 = 0) : c = stripMid hη (stripCoord M η c).2 := by
  refine Subtype.ext ((cylinderDiffeomorph M).injective ?_)
  show cylinderDiffeomorph M c.1 = cylinderDiffeomorph M ((cylinderDiffeomorph M).symm _)
  rw [Diffeomorph.apply_symm_apply]
  exact Prod.ext (Subtype.ext (sub_eq_zero.1 hc)) rfl

/-- The rim of a patch at an end, over a corner. -/
theorem endRim_stripMid {F : Type} {η : ℝ} (hη : 0 < η)
    (ce : EuclideanHalfSpace 1 × B.bounding.carrier → F) (y : B.manifold.carrier) :
    endRim η ce (0, Sum.inl (stripMid hη y)) = ce (halfLineMk 0, B.bounding.outEnd y) := by
  have hs : stripCoord B.manifold η (stripMid hη y) = (0, y) := by
    show (((cylinderDiffeomorph B.manifold ((cylinderDiffeomorph B.manifold).symm _)).1 : ℝ) -
        1 / 2,
      (cylinderDiffeomorph B.manifold ((cylinderDiffeomorph B.manifold).symm _)).2) = _
    rw [Diffeomorph.apply_symm_apply]
    simp
  show cornerPart ce B.bounding.outCollar
    (turnPair ((0 : ℝ), stripCoord B.manifold η (stripMid hη y))) = _
  rw [hs]
  have h0 : cornerTurn ⟨0, 0⟩ = 0 := angleMap_zero _
  show ce (halfLineMk (cornerTurn ⟨0, 0⟩).re,
    B.bounding.outCollar (halfLineMk (cornerTurn ⟨0, 0⟩).im, y)) = _
  rw [h0]
  rfl

/-- The side of the cylinder off its two ends consists of interior points. -/
theorem isInteriorPoint_innerSidePart {M : ClosedOrientedManifold 1}
    {c : (BordismB.cylinder M).carrier} (hc : c ∈ innerSide M) :
    (𝓡∂ (1 + 1)).IsInteriorPoint c := by
  refine (((cylinderDiffeomorph M).isLocalDiffeomorph c).isInteriorPoint_iff (by simp)).2 ?_
  show cylinderDiffeomorph M c ∈ ((𝓡∂ 1).prod (𝓡 1)).interior _
  rw [ModelWithCorners.interior_prod]
  refine ⟨((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_,
    BoundarylessManifold.isInteriorPoint⟩
  have hb' : (cylinderDiffeomorph M c).1 ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := hb
  rw [boundary_Icc] at hb'
  exact hb'.elim hc.1 hc.2

variable {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier} {l₂ : g'.bounding.carrier → h'.bounding.carrier}
  {x : TwoHom f f'} {y : TwoHom g g'} {Z : TwoBordism h.bordism h'.bordism}
  {V : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
  {iS : h.bounding.carrier → V.carrier}
  {iIn : (TwoBordism.cylinder A.bounding).carrier → V.carrier} {iX : Z.carrier → V.carrier}
  {iOut : (TwoBordism.cylinder C.bounding.reverse).carrier → V.carrier}
  {iT : h'.bounding.carrier → V.carrier}
  {j : x.bordism.carrier → Z.carrier} {j' : y.bordism.carrier → Z.carrier}
  {β : x.closed.carrier → V.carrier} {γ : y.closed.carrier → V.carrier}

/-- **The rim data of a horizontal gluing.**  Along the rim of the middle cylinder the two
closed-up 3-manifolds are the two sides of one rim patch in the glued one, compatible over the
rim, with a compact part covering it. -/
theorem IsJoinedClosedUp.exists_rimPatch (hh : f.IsCollaredGluing g h a₁ a₂ k₁ k₂)
    (hh' : f'.IsCollaredGluing g' h' b₁ b₂ l₁ l₂)
    (hZ : TwoBordism.IsHorizontalGluing x.bordism y.bordism Z a₁ a₂ b₁ b₂ j j')
    (hV : IsClosedUpBordism Z V iS iIn iX iOut iT)
    (hJ : IsJoinedClosedUp x y V iS iIn iX iOut iT k₁ k₂ l₁ l₂ j j' β γ) :
    ∃ (R : Type) (_ : TopologicalSpace R) (_ : ChartedSpace (EuclideanHalfSpace (1 + 1)) R)
      (_ : IsManifold (𝓡∂ (1 + 1)) ∞ R) (D : Set (EuclideanHalfSpace 1 × (ℝ × R)))
      (χ : ℝ × R → V.carrier)
      (ΞA : EuclideanHalfSpace 1 × (ℝ × R) → EuclideanHalfSpace 1 × x.closed.carrier)
      (ΞB : EuclideanHalfSpace 1 × (ℝ × R) → EuclideanHalfSpace 1 × y.closed.carrier)
      (q : ℝ × R → (TwoBordism.cylinder B.bounding).carrier),
      (∀ z, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ χ (0, z)) ∧
      IsRimSide (J := ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) (𝓡∂ (1 + 1)) D
        (fun q : (TwoBordism.cylinder B.bounding).carrier => x.inclOut q) β χ ΞA q ∧
      IsRimSide (J := ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) (𝓡∂ (1 + 1)) D y.inclIn γ
        (fun p => χ (-p.1, p.2)) ΞB q ∧
      (∀ z z', q (0, z) = q (0, z') → IsRimOverlap χ ΞA ΞB z z') ∧
      ∃ R₀ : Set R, IsCompact R₀ ∧
        ∀ p ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (TwoBordism.cylinder B.bounding).carrier,
          ∃ z ∈ interior R₀, q (0, z) = p := by
  obtain ⟨hS, hS', hZs, -, -, ⟨εs, hεs, hsrc⟩, ⟨εt, hεt, htgt⟩⟩ := id hZ
  obtain ⟨σx, δ₁, hx, -⟩ := x.isClosedUp.exists_isEndChart_source
  obtain ⟨σx', δ₂, hx', -⟩ := x.isClosedUp.exists_isEndChart_target
  obtain ⟨σy, δ₃, -, hy⟩ := y.isClosedUp.exists_isEndChart_source
  obtain ⟨σy', δ₄, -, hy'⟩ := y.isClosedUp.exists_isEndChart_target
  obtain ⟨σv, δ₅, hv, -⟩ := hV.exists_isEndChart_source
  obtain ⟨σv', δ₆, hv', -⟩ := hV.exists_isEndChart_target
  obtain ⟨δ₇, hf⟩ := f.exists_isEdgeBicollar_out
  obtain ⟨δ₈, hg⟩ := g.exists_isEdgeBicollar_in
  obtain ⟨δ₉, hf'⟩ := f'.exists_isEdgeBicollar_out
  obtain ⟨δ₁₀, hg'⟩ := g'.exists_isEdgeBicollar_in
  obtain ⟨ε₁, hε₁, hcx⟩ := x.bordism.exists_sourceCollar_outCollar
  obtain ⟨ε₂, hε₂, hcx'⟩ := x.bordism.exists_targetCollar_outCollar
  obtain ⟨ε₃, hε₃, hcy⟩ := y.bordism.exists_sourceCollar_inCollar
  obtain ⟨ε₄, hε₄, hcy'⟩ := y.bordism.exists_targetCollar_inCollar
  obtain ⟨τx, εx, hτx⟩ := x.isClosedUp.exists_isSideChart_out
  obtain ⟨τy, εy, hτy⟩ := y.isClosedUp.exists_isSideChart_in
  have le : ∀ {a : ℝ}, 0 < a → ∀ᶠ d in 𝓝[>] (0 : ℝ), d ≤ a := fun ha =>
    (eventually_le_nhds ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀, e₁, e₂, e₃, e₄, es, et⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and <| (le hx.pos).and <|
      (le hx'.pos).and <| (le hy.pos).and <| (le hy'.pos).and <| (le hv.pos).and <|
      (le hv'.pos).and <| (le hf.pos).and <| (le hg.pos).and <| (le hf'.pos).and <|
      (le hg'.pos).and <| (le hε₁).and <| (le hε₂).and <| (le hε₃).and <| (le hε₄).and <|
      (le hεs).and (le hεt)).exists
  replace hδ : 0 < δ := hδ
  replace hx := hx.mono hδ d₁
  replace hx' := hx'.mono hδ d₂
  replace hy := hy.mono hδ d₃
  replace hy' := hy'.mono hδ d₄
  replace hv := hv.mono hδ d₅
  replace hv' := hv'.mono hδ d₆
  replace hf := hf.mono hδ d₇
  replace hg := hg.mono hδ d₈
  replace hf' := hf'.mono hδ d₉
  replace hg' := hg'.mono hδ d₁₀
  have hce : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (cylinderInCollar B.bounding.carrier) :=
    isLocalDiffeomorph_cylinderInCollar (I := 𝓡∂ (1 + 1))
  have hce' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (cylinderOutCollar B.bounding.carrier) :=
    isLocalDiffeomorph_cylinderOutCollar (I := 𝓡∂ (1 + 1))
  have hrim : ∀ {r : Icc (0 : ℝ) 1 × B.bounding.carrier}, InRim B r →
      r ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (Icc (0 : ℝ) 1 × B.bounding.carrier) := fun hr =>
    mem_boundary_cylinder_iff.2 hr
  have hint : ∀ {k : Hom A C} {p : k.bounding.carrier},
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint p →
      ∀ z, p ≠ k.bounding.targetCollar (halfLineMk 0, z) := fun {k p} hp z he => by
    refine (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).isInteriorPoint_iff_not_isBoundaryPoint p).1 hp ?_
    show p ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary k.bounding.carrier
    rw [k.bounding.boundary_eq, he]
    exact Or.inl (Or.inr ⟨(halfLineMk 0, z), by simp [Manifold.halfLineMk], rfl⟩)
  obtain ⟨ηS, hηS, hηSδ, hηS2, hχS, ⟨DA, hSA⟩, ⟨DB, hSB⟩⟩ := exists_endPatch
    (σ := σv) (iS := iS) (β := β) (γ := γ) (bord := iX ∘ Z.sourceCollar) hh hx hf hy hg
    hv.isLocalDiffeomorphAt hv.fill_eq hv.bord_eq
    (fun p hp => (hV.locally_source (hint hp)).1)
    (fun t z => hJ.left_source _) (fun t z => hJ.right_source _)
    (fun t p ht => (hJ.left_bordism _).trans
      (congrArg iX ((hsrc t (ht.trans_le es)).1 p)))
    (fun t p ht => (hJ.right_bordism _).trans
      (congrArg iX ((hsrc t (ht.trans_le es)).2 p)))
    hce (fun a => hrim (by rw [cylinderInCollar_zero]; exact Or.inl rfl))
    (fun t z => hrim (Or.inr (Or.inr ⟨z, rfl⟩)))
  obtain ⟨ηT, hηT, hηTδ, hηT2, hχT, ⟨DA', hTA⟩, ⟨DB', hTB⟩⟩ := exists_endPatch
    (σ := σv') (iS := iT) (β := β) (γ := γ) (bord := iX ∘ Z.targetCollar) hh' hx' hf' hy' hg'
    hv'.isLocalDiffeomorphAt hv'.fill_eq hv'.bord_eq
    (fun p hp => (hV.locally_target (hint hp)).1)
    (fun t z => hJ.left_target _) (fun t z => hJ.right_target _)
    (fun t p ht => (hJ.left_bordism _).trans
      (congrArg iX ((htgt t (ht.trans_le et)).1 p)))
    (fun t p ht => (hJ.right_bordism _).trans
      (congrArg iX ((htgt t (ht.trans_le et)).2 p)))
    hce' (fun a => hrim (by rw [cylinderOutCollar_zero]; exact Or.inr (Or.inl rfl)))
    (fun t z => hrim (Or.inr (Or.inr ⟨z, rfl⟩)))
  -- the side
  let sc : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier →
      Icc (0 : ℝ) 1 × B.bounding.carrier :=
    fun p => sideCollar B.bounding.outCollar (p.1, cylinderDiffeomorph B.manifold p.2)
  have hsc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ sc :=
    isLocalDiffeomorph_sideCollar_comp (cylinderDiffeomorph B.manifold)
      B.bounding.isLocalDiffeomorph_outCollar
  let χs : ℝ × innerSidePart B.manifold → V.carrier := fun r =>
    iX (seamBicollar x.bordism.outCollar y.bordism.inCollar j j'
      (r.1, (r.2 : (BordismB.cylinder B.manifold).carrier)))
  have hseam : ∀ c, j (x.bordism.outCollar (halfLineMk 0, c)) =
      j' (y.bordism.inCollar (halfLineMk 0, c)) := fun c => (hZs.2.2.1.2 _ _).2 ⟨c, rfl, rfl⟩
  have hUG : ∀ c ∈ innerSidePart B.manifold,
      c ∈ innerSide B.manifold ∧ (𝓡∂ (1 + 1)).IsInteriorPoint c :=
    fun c hc => ⟨hc, isInteriorPoint_innerSidePart hc⟩
  obtain ⟨DsA, hsA⟩ := hτx.isRimSide (β := β) (U := innerSidePart B.manifold) hsc hUG (χ := χs)
    (fun w c hw _ => (hJ.left_bordism _).trans (congrArg iX (if_pos hw).symm))
    (fun c => hrim (Or.inr (Or.inr ⟨_, rfl⟩)))
  obtain ⟨DsB, hsB⟩ := hτy.isRimSide (β := γ) (U := innerSidePart B.manifold) hsc hUG
    (χ := fun r => χs (-r.1, r.2))
    (fun w c hw _ => (hJ.right_bordism _).trans (congrArg iX (by
      rcases hw.eq_or_lt with rfl | hw
      · simp only [neg_zero]
        refine (hseam _).symm.trans ?_
        rw [seamBicollar, if_pos le_rfl, neg_zero]
      · exact (if_neg (not_le.2 (neg_pos.2 hw))).symm)))
    (fun c => hrim (Or.inr (Or.inr ⟨_, rfl⟩)))
  have hχs : ∀ c, IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      χs (0, c) := fun c => by
    have hd := (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)
      (FactorizationHomology.isLocalDiffeomorph_opens_val (I := 𝓡∂ (1 + 1))
        (innerSidePart B.manifold) c)).comp _ _ (hZs.2.2.2.2.2.1 c.1)
    have hi : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint
        (seamBicollar x.bordism.outCollar y.bordism.inCollar j j' (0, c.1)) := by
      refine ((hZs.2.2.2.2.2.1 c.1).isInteriorPoint_iff (by simp)).1 ?_
      show ((0 : ℝ), c.1) ∈ (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))).interior _
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, (hUG _ c.2).2⟩
    have hne : ∀ {p}, p ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Z.carrier →
        seamBicollar x.bordism.outCollar y.bordism.inCollar j j' (0, c.1) ≠ p :=
      fun hp he =>
        (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi (he ▸ hp)
    refine hd.comp _ _ (g := iX) (hV.locally_bordism ?_ ?_ ?_ ?_).1 <;> intro z <;>
      refine hne (Z.boundary_eq ▸ ?_)
    · exact Or.inl (Or.inl ⟨(halfLineMk 0, z), by simp [Manifold.halfLineMk], rfl⟩)
    · exact Or.inl (Or.inr ⟨(halfLineMk 0, z), by simp [Manifold.halfLineMk], rfl⟩)
    · exact Or.inr (Or.inl ⟨(halfLineMk 0, z), by simp [Manifold.halfLineMk], rfl⟩)
    · exact Or.inr (Or.inr ⟨(halfLineMk 0, z), by simp [Manifold.halfLineMk], rfl⟩)
  -- the whole patch
  have hA := (hSA.sum hTA).sum hsA
  have hB := (hSB.sum hTB).sum hsB
  set χ := Manifold.elimCollar (Manifold.elimCollar (endFree ηS σv iS a₁ a₂ k₁ k₂)
    (endFree ηT σv' iT b₁ b₂ l₁ l₂)) χs with hχ
  have hflip : (fun p => χ (-p.1, p.2)) = Manifold.elimCollar (Manifold.elimCollar
      (fun p => endFree ηS σv iS a₁ a₂ k₁ k₂ (-p.1, p.2))
      (fun p => endFree ηT σv' iT b₁ b₂ l₁ l₂ (-p.1, p.2))) fun p => χs (-p.1, p.2) :=
    funext fun ⟨w, z⟩ => by rcases z with (z | z) | z <;> rfl
  rw [← hflip] at hB
  let ρ : ((B.manifold.carrier ⊕ innerPart B) ⊕ (B.manifold.carrier ⊕ innerPart B)) ⊕
      innerSidePart B.manifold →
      ((endStrip B.manifold ηS ⊕ innerPart B) ⊕ (endStrip B.manifold ηT ⊕ innerPart B)) ⊕
        innerSidePart B.manifold :=
    Sum.map (Sum.map (Sum.map (stripMid hηS) id) (Sum.map (stripMid hηT) id)) id
  set q := Manifold.elimCollar (Manifold.elimCollar
    (endRim (B := B) ηS (cylinderInCollar B.bounding.carrier))
    (endRim (B := B) ηT (cylinderOutCollar B.bounding.carrier))) (endPart sc Subtype.val) with hq
  let Ψ : ((B.manifold.carrier ⊕ innerPart B) ⊕ (B.manifold.carrier ⊕ innerPart B)) ⊕
      innerSidePart B.manifold → Icc (0 : ℝ) 1 × B.bounding.carrier :=
    Sum.elim (Sum.elim
        (Sum.elim (fun z => (0, B.bounding.outEnd z)) fun z => (0, (z : B.bounding.carrier)))
        (Sum.elim (fun z => (1, B.bounding.outEnd z)) fun z => (1, (z : B.bounding.carrier))))
      fun s => ((cylinderDiffeomorph B.manifold s.1).1,
        B.bounding.outEnd (cylinderDiffeomorph B.manifold s.1).2)
  have hΨ : ∀ r, q (0, ρ r) = Ψ r := by
    rintro (((z | z) | (z | z)) | z)
    · exact (endRim_stripMid hηS _ z).trans (cylinderInCollar_zero _)
    · exact cylinderInCollar_zero _
    · exact (endRim_stripMid hηT _ z).trans (cylinderOutCollar_zero _)
    · exact cylinderOutCollar_zero _
    · rfl
  have hΨi : Injective Ψ := by
    have hone : ∀ z : innerPart B, ∀ w, (z : B.bounding.carrier) ≠ B.bounding.outEnd w :=
      fun z w he => z.2 ⟨w, he.symm⟩
    have hout : Injective B.bounding.outEnd := fun a b he =>
      (Prod.mk.inj (B.bounding.injective_outCollar he)).2
    have h01 : (0 : Icc (0 : ℝ) 1) ≠ 1 := zero_ne_one
    rintro (((z | z) | (z | z)) | z) (((z' | z') | (z' | z')) | z') he <;>
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
    all_goals first
      | exact absurd h1 h01
      | exact absurd h1.symm h01
      | exact absurd h1 z.2.1
      | exact absurd h1 z.2.2
      | exact absurd h1.symm z'.2.1
      | exact absurd h1.symm z'.2.2
      | exact absurd h2 (hone z z')
      | exact absurd h2.symm (hone z' z)
      | rw [hout h2]
      | rw [Subtype.ext h2]
      | exact congrArg Sum.inr (Subtype.ext
          ((cylinderDiffeomorph B.manifold).injective (Prod.ext h1 (hout h2))))
  have hinj : InjOn (fun z => q (0, z)) (range ρ) := by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ he
    rw [hΨi ((hΨ r).symm.trans (he.trans (hΨ r')))]
  have hsurj : ∀ p ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (TwoBordism.cylinder B.bounding).carrier,
      ∃ z, q (0, z) = p := by
    intro p hp
    suffices ∃ r, Ψ r = p by
      obtain ⟨r, hr⟩ := this
      exact ⟨ρ r, (hΨ r).trans hr⟩
    obtain ⟨u, z⟩ := p
    by_cases hz : z ∈ range B.bounding.outEnd
    · obtain ⟨w, rfl⟩ := hz
      by_cases h0 : u = 0
      · exact ⟨Sum.inl (Sum.inl (Sum.inl w)), by rw [h0]; rfl⟩
      by_cases h1 : u = 1
      · exact ⟨Sum.inl (Sum.inr (Sum.inl w)), by rw [h1]; rfl⟩
      refine ⟨Sum.inr ⟨(cylinderDiffeomorph B.manifold).symm (u, w), ?_⟩, ?_⟩
      · show _ ≠ 0 ∧ _ ≠ 1
        rw [Diffeomorph.apply_symm_apply]
        exact ⟨h0, h1⟩
      · show (_, _) = (u, B.bounding.outEnd w)
        rw [Diffeomorph.apply_symm_apply]
    · rcases mem_boundary_cylinder_iff.1 hp with hu | hu | hw
      · exact ⟨Sum.inl (Sum.inl (Sum.inr ⟨z, hz⟩)), Prod.ext hu.symm rfl⟩
      · exact ⟨Sum.inl (Sum.inr (Sum.inr ⟨z, hz⟩)), Prod.ext hu.symm rfl⟩
      · exact absurd hw hz
  have hcyl : ∀ (u : EuclideanHalfSpace 1) (y : B.manifold.carrier), 0 < halfLineCoord u →
      (BordismB.cylinder B.manifold).inCollar (u, y) ∈ innerSide B.manifold ∧
      (BordismB.cylinder B.manifold).outCollar (u, y) ∈ innerSide B.manifold := by
    intro u z hu
    have h1 : 0 < collarProfile (halfLineCoord u) ∧ collarProfile (halfLineCoord u) < 1 / 2 :=
      ⟨div_pos hu (by linarith), by
        show halfLineCoord u / (1 + 2 * halfLineCoord u) < 1 / 2
        rw [div_lt_div_iff₀ (by linarith) two_pos]
        linarith⟩
    constructor <;> constructor <;> intro he <;>
      have := congrArg Subtype.val he
    · change ((projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord u))) : ℝ) = 0 at this
      rw [projIcc_of_mem _ ⟨h1.1.le, by linarith⟩] at this
      exact h1.1.ne' this
    · change ((projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord u))) : ℝ) = 1 at this
      rw [projIcc_of_mem _ ⟨h1.1.le, by linarith⟩] at this
      linarith
    · change ((projIcc (0 : ℝ) 1 zero_le_one (1 - collarProfile (halfLineCoord u))) : ℝ) = 0
        at this
      rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩] at this
      linarith
    · change ((projIcc (0 : ℝ) 1 zero_le_one (1 - collarProfile (halfLineCoord u))) : ℝ) = 1
        at this
      rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩] at this
      linarith
  have hinl := fun {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (1 + 1)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (1 + 1)) N] (m : M) =>
    _root_.isLocalDiffeomorphAt_inl (I := 𝓡∂ (1 + 1)) (n := ∞) (M' := N) m
  let SA :=
    sumSide (sumSide (endSide ηS σx (bicollar f.bordism B.bounding.reverse f.inclBordism f.inclOut)
        f.inclOut)
      (endSide ηT σx' (bicollar f'.bordism B.bounding.reverse f'.inclBordism f'.inclOut)
        f'.inclOut)) fun p : EuclideanHalfSpace 1 × (ℝ × innerSidePart B.manifold) =>
          (p.1, τx (p.2.1, (p.2.2 : (BordismB.cylinder B.manifold).carrier)))
  let SB :=
    sumSide (sumSide (endSide ηS σy
        (fun p => bicollar B.bounding g.bordism g.inclIn g.inclBordism (-p.1, p.2)) g.inclIn)
      (endSide ηT σy'
        (fun p => bicollar B.bounding g'.bordism g'.inclIn g'.inclBordism (-p.1, p.2))
        g'.inclIn)) fun p : EuclideanHalfSpace 1 × (ℝ × innerSidePart B.manifold) =>
          (p.1, τy (p.2.1, (p.2.2 : (BordismB.cylinder B.manifold).carrier)))
  have hreps : ∀ z, ∃ z₀ ∈ range ρ, IsRimShift (𝓡∂ (1 + 1)) SA SB z z₀ := by
    rintro (((c | z) | (c | z)) | z)
    · rcases lt_trichotomy (stripCoord B.manifold ηS c).1 0 with hc | hc | hc
      · obtain ⟨z, hz⟩ := exists_isRimShift_inner (σA := σx) (σB := σy) hηS2 hf hg hc
        exact ⟨_, ⟨Sum.inl (Sum.inl (Sum.inr z)), rfl⟩, hz.inl.inl⟩
      · refine ⟨_, ⟨Sum.inl (Sum.inl (Sum.inl (stripCoord B.manifold ηS c).2)), ?_⟩,
          IsRimShift.refl _⟩
        show _ = Sum.inl (Sum.inl (Sum.inl c))
        rw [eq_stripMid hηS hc]
        rfl
      · obtain ⟨s, hs⟩ := exists_isRimShift_side hηS2 hηSδ hx hf hτx hy hg hτy
          (cy := (BordismB.cylinder B.manifold).inCollar) (fun _ _ _ => rfl)
          (fun u v z hu hv => congrArg x.inclBordism (hcx u v z (hu.trans_le e₁) (hv.trans_le e₁)))
          (fun u v z hu hv => congrArg y.inclBordism (hcy u v z (hu.trans_le e₃) (hv.trans_le e₃)))
          (BordismB.cylinder B.manifold).isLocalDiffeomorph_inCollar
          (fun u z hu => (hcyl u z hu).1)
          (ΞA := SA) (ΞB := SB) (i := fun c => Sum.inl (Sum.inl (Sum.inl c))) (k := Sum.inr)
          (fun c => ((hinl c).comp _ _ (hinl _)).comp _ _ (hinl _))
          (fun s => _root_.isLocalDiffeomorphAt_inr s)
          (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) hc
        exact ⟨_, ⟨Sum.inr s, rfl⟩, hs⟩
    · exact ⟨_, ⟨Sum.inl (Sum.inl (Sum.inr z)), rfl⟩, IsRimShift.refl _⟩
    · rcases lt_trichotomy (stripCoord B.manifold ηT c).1 0 with hc | hc | hc
      · obtain ⟨z, hz⟩ := exists_isRimShift_inner (σA := σx') (σB := σy') hηT2 hf' hg' hc
        exact ⟨_, ⟨Sum.inl (Sum.inr (Sum.inr z)), rfl⟩, hz.inr.inl⟩
      · refine ⟨_, ⟨Sum.inl (Sum.inr (Sum.inl (stripCoord B.manifold ηT c).2)), ?_⟩,
          IsRimShift.refl _⟩
        show _ = Sum.inl (Sum.inr (Sum.inl c))
        rw [eq_stripMid hηT hc]
        rfl
      · obtain ⟨s, hs⟩ := exists_isRimShift_side hηT2 hηTδ hx' hf' hτx hy' hg' hτy
          (cy := (BordismB.cylinder B.manifold).outCollar) (fun _ _ _ => rfl)
          (fun u v z hu hv => congrArg x.inclBordism (hcx' u v z (hu.trans_le e₂) (hv.trans_le e₂)))
          (fun u v z hu hv => congrArg y.inclBordism (hcy' u v z (hu.trans_le e₄) (hv.trans_le e₄)))
          (BordismB.cylinder B.manifold).isLocalDiffeomorph_outCollar
          (fun u z hu => (hcyl u z hu).2)
          (ΞA := SA) (ΞB := SB) (i := fun c => Sum.inl (Sum.inr (Sum.inl c))) (k := Sum.inr)
          (fun c => ((hinl c).comp _ _ (_root_.isLocalDiffeomorphAt_inr _)).comp _ _ (hinl _))
          (fun s => _root_.isLocalDiffeomorphAt_inr s)
          (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) hc
        exact ⟨_, ⟨Sum.inr s, rfl⟩, hs⟩
    · exact ⟨_, ⟨Sum.inl (Sum.inr (Sum.inr z)), rfl⟩, IsRimShift.refl _⟩
    · exact ⟨_, ⟨Sum.inr z, rfl⟩, IsRimShift.refl _⟩
  have hιi : Injective (fun q : (TwoBordism.cylinder B.bounding).carrier => x.inclOut q) :=
    x.isClosedUp.injective_out
  have hover := fun z z' => isRimOverlap_of_shift hA hB hιi hreps hinj
    (z := z) (z' := z')
  have hlc : LocallyCompactSpace (((endStrip B.manifold ηS ⊕ innerPart B) ⊕
      (endStrip B.manifold ηT ⊕ innerPart B)) ⊕ innerSidePart B.manifold) :=
    haveI : LocallyCompactSpace (EuclideanHalfSpace (1 + 1)) := (𝓡∂ (1 + 1)).locallyCompactSpace
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (1 + 1)) _
  have hclosed : IsCompact
      (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (TwoBordism.cylinder B.bounding).carrier) :=
    (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).isClosed_boundary (n := ∞) (by simp)).isCompact
  obtain ⟨R₀, hR₀, hcov⟩ := exists_compact_cover_rim hA x.isClosedUp.incl_props.2.1 hιi hclosed
    hsurj
  have hD := hA.isOpen.inter hB.isOpen
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, χ, _, _, q, ?_,
    hA.mono hD inter_subset_left fun z => ⟨hA.mem_zero z, hB.mem_zero z⟩,
    hB.mono hD inter_subset_right fun z => ⟨hA.mem_zero z, hB.mem_zero z⟩,
    hover, R₀, hR₀, hcov⟩
  rintro ((z | z) | z)
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map id fun a => Sum.inl (Sum.inl a)) (w := ((0 : ℝ), z))
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)
        ((hinl z).comp _ _ (hinl _))) (hχS z) (Eventually.of_forall fun _ => rfl)
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map id fun a => Sum.inl (Sum.inr a)) (w := ((0 : ℝ), z))
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)
        ((_root_.isLocalDiffeomorphAt_inr z).comp _ _ (hinl _))) (hχT z)
      (Eventually.of_forall fun _ => rfl)
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := Prod.map id Sum.inr) (w := ((0 : ℝ), z))
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)
        (_root_.isLocalDiffeomorphAt_inr z)) (hχs z) (Eventually.of_forall fun _ => rfl)

end BordismB.CSig

end
