/-
The smooth structure of a closed-up 3-manifold near its five pieces and their common faces.
-/
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Faces
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Local structure of closed-up 3-manifolds

Each of the five pieces of a closed-up 3-manifold goes in by an orientation-preserving local
diffeomorphism off the faces along which it meets the others, the target filling with its
orientation reversed.  Across those faces the collars of the pieces make charts: over the whole
closed-up surface of the source, over that of the target, and over the two sides.

## Main results

* `BordismB.CSig.IsClosedUpBordism.locally_source`, `locally_target`, `locally_in`,
  `locally_bordism`, `locally_out`: the pieces off their faces.
* `BordismB.CSig.IsClosedUpBordism.exists_source_chart`, `exists_target_chart`,
  `exists_in_chart`, `exists_out_chart`: the charts across the faces.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismPresentation.Signature

open BordismB (cylinderDiffeomorph)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]

/-- A composite of two orientation-preserving local diffeomorphisms is one. -/
theorem locally_comp {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N}
    {oP : Manifold.Orientation I P} {f : M → N} {g : N → P} {x : M}
    (hg : IsLocalDiffeomorphAt I I ∞ g (f x) ∧ oN.PreservesAt oP g (f x))
    (hf : IsLocalDiffeomorphAt I I ∞ f x ∧ oM.PreservesAt oN f x) :
    IsLocalDiffeomorphAt I I ∞ (g ∘ f) x ∧ oM.PreservesAt oP (g ∘ f) x :=
  ⟨IsLocalDiffeomorphAt.comp I P hf.1 hg.1,
    hg.2.comp hf.2 (hg.1.mdifferentiableAt (by simp)) (hf.1.mdifferentiableAt (by simp))⟩

variable {L L' : BordismB.ClosedOrientedManifold 1} {S T : BordismB L L'}

/-- The incoming side meets the source face only over the bottom of the segment. -/
theorem inCollar_ne_sourceCollar (W : BordismB.TwoBordism S T)
    {c : (BordismB.cylinder L).carrier} (hc : (cylinderDiffeomorph L c).1 ≠ 0) (p : S.carrier) :
    W.inCollar (halfLineMk 0, c) ≠ W.sourceCollar (halfLineMk 0, p) := fun h => by
  obtain ⟨ε, hε, k⟩ := W.forget.exists_of_inCollar_eq_sourceCollar_zero
  obtain ⟨x, rfl, -⟩ :=
    k _ c p (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε) h
  exact hc (congrArg Prod.fst (BordismB.CSig.cylinderInCollar_zero x))

/-- The incoming side meets the target face only over the top of the segment. -/
theorem inCollar_ne_targetCollar (W : BordismB.TwoBordism S T)
    {c : (BordismB.cylinder L).carrier} (hc : (cylinderDiffeomorph L c).1 ≠ 1) (p : T.carrier) :
    W.inCollar (halfLineMk 0, c) ≠ W.targetCollar (halfLineMk 0, p) := fun h => by
  obtain ⟨ε, hε, k⟩ := W.forget.exists_of_inCollar_eq_targetCollar_zero
  obtain ⟨x, rfl, -⟩ :=
    k _ c p (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε) h
  exact hc (congrArg Prod.fst (BordismB.CSig.cylinderOutCollar_zero x))

/-- The outgoing side meets the source face only over the bottom of the segment. -/
theorem outCollar_ne_sourceCollar (W : BordismB.TwoBordism S T)
    {c : (BordismB.cylinder L').carrier} (hc : (cylinderDiffeomorph L' c).1 ≠ 0) (p : S.carrier) :
    W.outCollar (halfLineMk 0, c) ≠ W.sourceCollar (halfLineMk 0, p) := fun h => by
  obtain ⟨ε, hε, k⟩ := W.forget.exists_of_outCollar_eq_sourceCollar_zero
  obtain ⟨x, rfl, -⟩ :=
    k _ c p (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε) h
  exact hc (congrArg Prod.fst (BordismB.CSig.cylinderInCollar_zero x))

/-- The outgoing side meets the target face only over the top of the segment. -/
theorem outCollar_ne_targetCollar (W : BordismB.TwoBordism S T)
    {c : (BordismB.cylinder L').carrier} (hc : (cylinderDiffeomorph L' c).1 ≠ 1) (p : T.carrier) :
    W.outCollar (halfLineMk 0, c) ≠ W.targetCollar (halfLineMk 0, p) := fun h => by
  obtain ⟨ε, hε, k⟩ := W.forget.exists_of_outCollar_eq_targetCollar_zero
  obtain ⟨x, rfl, -⟩ :=
    k _ c p (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε) h
  exact hc (congrArg Prod.fst (BordismB.CSig.cylinderOutCollar_zero x))

end BordismPresentation.Signature

namespace BordismB.CSig

open ClosedOrientedManifold (empty)
open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)
open BordismPresentation.Signature (locally_comp inCollar_ne_sourceCollar inCollar_ne_targetCollar
  outCollar_ne_sourceCollar outCollar_ne_targetCollar)

variable {A B : Obj} {f g : Hom A B} {X : TwoBordism f.bordism g.bordism}
  {C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))}
  {iS : f.bounding.carrier → C.carrier}
  {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier}
  {iX : X.carrier → C.carrier}
  {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
  {iT : g.bounding.carrier → C.carrier}

/-- The middle piece of a closed-up 3-manifold, off its source and target faces. -/
private theorem locally_middle {Q : TwoBordism f.closed g.closed}
    {R : TwoBordism (emptyBordism (empty 1) (empty 1)) g.closed}
    {l₁ : f.bounding.carrier → R.carrier} {l₂ : Q.carrier → R.carrier} {n : R.carrier → C.carrier}
    (hR : TwoBordism.IsVerticalGluing f.bounding Q R l₁ l₂)
    (hn : IsSeamGluing ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) R.targetCollar
        g.bounding.targetCollar R.orientation
      (-g.bounding.orientation) C.orientation n iT)
    {w : Q.carrier} (hw : ∀ z, w ≠ Q.sourceCollar (halfLineMk 0, z))
    (hw' : ∀ z, w ≠ Q.targetCollar (halfLineMk 0, z)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ (n ∘ l₂) w ∧
      Q.orientation.PreservesAt C.orientation (n ∘ l₂) w := by
  obtain ⟨hRs, -, ⟨ε, hε, hRT⟩, -⟩ := hR
  refine locally_comp (hn.2.2.2.1 _ ?_) (hRs.2.2.2.2.1 w ?_)
  · rintro ⟨p, hp, he⟩
    rw [eq_halfLineMk_zero_prod hp, ← hRT _ (halfLineMk_zero_lt hε p.2)] at he
    exact hw' _ (hRs.2.1.2 he).symm
  · rintro ⟨p, hp, rfl⟩
    exact hw p.2 (congrArg _ (eq_halfLineMk_zero_prod hp))

/-- The first horizontal composite in a closed-up 3-manifold, off its three outer faces. -/
private theorem locally_first {G G' : BordismB (empty 1) B.manifold} {P : TwoBordism G G'}
    {Q : TwoBordism f.closed g.closed}
    {R : TwoBordism (emptyBordism (empty 1) (empty 1)) g.closed}
    {c : G.carrier → f.closed.carrier} {d : G'.carrier → g.closed.carrier}
    {k₁ : P.carrier → Q.carrier}
    {k₂ : (TwoBordism.cylinder B.bounding.reverse).carrier → Q.carrier}
    {l₁ : f.bounding.carrier → R.carrier} {l₂ : Q.carrier → R.carrier} {n : R.carrier → C.carrier}
    (hQ : TwoBordism.IsHorizontalGluing P (TwoBordism.cylinder B.bounding.reverse) Q c f.inclOut
      d g.inclOut k₁ k₂)
    (hR : TwoBordism.IsVerticalGluing f.bounding Q R l₁ l₂)
    (hn : IsSeamGluing ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) R.targetCollar
        g.bounding.targetCollar R.orientation
      (-g.bounding.orientation) C.orientation n iT)
    {w : P.carrier} (hw : ∀ z, w ≠ P.sourceCollar (halfLineMk 0, z))
    (hw' : ∀ z, w ≠ P.targetCollar (halfLineMk 0, z))
    (hw'' : ∀ z, w ≠ P.outCollar (halfLineMk 0, z)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ (n ∘ l₂ ∘ k₁) w ∧
      P.orientation.PreservesAt C.orientation (n ∘ l₂ ∘ k₁) w := by
  obtain ⟨hcQ, hdQ, hQs, -, -, ⟨ε, hε, hQS⟩, ⟨ε', hε', hQT⟩⟩ := hQ
  refine locally_comp (f := k₁) (g := n ∘ l₂)
    (locally_middle hR hn (fun z he => ?_) fun z he => ?_) (hQs.2.2.2.1 w ?_)
  · rcases hcQ.exists_eq z with ⟨q, rfl⟩ | ⟨o, rfl⟩
    · exact hw q (hQs.2.1.1 (he.trans ((hQS _ (halfLineMk_zero_lt hε q)).1 q).symm))
    · obtain ⟨y, hy, -⟩ := (hQs.2.2.1.2 _ _).1
        (he.trans ((hQS _ (halfLineMk_zero_lt hε o)).2 o).symm)
      exact hw'' y hy
  · rcases hdQ.exists_eq z with ⟨q, rfl⟩ | ⟨o, rfl⟩
    · exact hw' q (hQs.2.1.1 (he.trans ((hQT _ (halfLineMk_zero_lt hε' q)).1 q).symm))
    · obtain ⟨y, hy, -⟩ := (hQs.2.2.1.2 _ _).1
        (he.trans ((hQT _ (halfLineMk_zero_lt hε' o)).2 o).symm)
      exact hw'' y hy
  · rintro ⟨p, hp, rfl⟩
    exact hw'' p.2 (congrArg _ (eq_halfLineMk_zero_prod hp))

namespace IsClosedUpBordism

/-- The source filling, off its boundary. -/
theorem locally_source (hC : IsClosedUpBordism X C iS iIn iX iOut iT) {p : f.bounding.carrier}
    (hp : ∀ q, p ≠ f.bounding.targetCollar (halfLineMk 0, q)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ iS p ∧
      f.bounding.orientation.PreservesAt C.orientation iS p := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, -, -, -,
    ⟨hRs, -, ⟨ε, hε, hRT⟩, -⟩, hn, rfl, -, -, -⟩ := hC
  refine locally_comp (hn.2.2.2.1 _ ?_) (hRs.2.2.2.1 p ?_)
  · rintro ⟨z, hz, he⟩
    rw [eq_halfLineMk_zero_prod hz, ← hRT _ (halfLineMk_zero_lt hε z.2)] at he
    obtain ⟨y, hy, -⟩ := (hRs.2.2.1.2 _ _).1 he.symm
    exact hp y hy
  · rintro ⟨z, hz, rfl⟩
    exact hp z.2 (congrArg _ (eq_halfLineMk_zero_prod hz))

/-- The target filling, reversed, off its boundary. -/
theorem locally_target (hC : IsClosedUpBordism X C iS iIn iX iOut iT) {p : g.bounding.carrier}
    (hp : ∀ q, p ≠ g.bounding.targetCollar (halfLineMk 0, q)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ iT p ∧
      (-g.bounding.orientation).PreservesAt C.orientation iT p := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, -, -, -, -, hn,
    -⟩ := hC
  refine hn.2.2.2.2.1 p ?_
  rintro ⟨z, hz, rfl⟩
  exact hp z.2 (congrArg _ (eq_halfLineMk_zero_prod hz))

/-- The cylinder over the bounding surface of `A`, inside. -/
theorem locally_in (hC : IsClosedUpBordism X C iS iIn iX iOut iT)
    {q : Icc (0 : ℝ) 1 × A.bounding.carrier} (h0 : q.1 ≠ 0) (h1 : q.1 ≠ 1)
    (h2 : q.2 ∉ range A.bounding.outEnd) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ iIn q ∧
      (TwoBordism.cylinder A.bounding).orientation.PreservesAt C.orientation iIn q := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    ⟨hG, hG', hPs, -, ⟨εo, hεo, hPo⟩, ⟨εp, hεp, hPS⟩, ⟨εp', hεp', hPT⟩⟩, hQ, -, hR, hn,
    -, rfl, -, -⟩ := hC
  have hface : ∀ y, q ≠ (TwoBordism.cylinder A.bounding).outCollar (halfLineMk 0, y) := fun y he =>
    h2 ⟨_, (congrArg Prod.snd he).symm⟩
  refine locally_comp (f := j₁) (g := n ∘ l₂ ∘ k₁) (locally_first hQ hR hn (fun z he => ?_)
    (fun z he => ?_) fun z he => ?_) (hPs.2.2.2.1 q ?_)
  · rcases hG.exists_eq z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact h0 (congrArg Prod.fst ((hPs.2.1.1 (he.trans
        ((hPS _ (halfLineMk_zero_lt hεp p)).1 p).symm)).trans (cylinderInCollar_zero p)))
    · obtain ⟨y, hy, -⟩ := (hPs.2.2.1.2 _ _).1
        (he.trans ((hPS _ (halfLineMk_zero_lt hεp p)).2 p).symm)
      exact hface y hy
  · rcases hG'.exists_eq z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact h1 (congrArg Prod.fst ((hPs.2.1.1 (he.trans
        ((hPT _ (halfLineMk_zero_lt hεp' p)).1 p).symm)).trans (cylinderOutCollar_zero p)))
    · obtain ⟨y, hy, -⟩ := (hPs.2.2.1.2 _ _).1
        (he.trans ((hPT _ (halfLineMk_zero_lt hεp' p)).2 p).symm)
      exact hface y hy
  · obtain ⟨y, hy, -⟩ := (hPs.2.2.1.2 _ _).1
      (he.trans (hPo (_, z) (halfLineMk_zero_lt hεo z)).symm)
    exact hface y hy
  · rintro ⟨z, hz, he⟩
    exact hface z.2 (he.symm.trans (congrArg _ (eq_halfLineMk_zero_prod hz)))

/-- The bordism, off its four faces. -/
theorem locally_bordism (hC : IsClosedUpBordism X C iS iIn iX iOut iT) {b : X.carrier}
    (hs : ∀ z, b ≠ X.sourceCollar (halfLineMk 0, z))
    (ht : ∀ z, b ≠ X.targetCollar (halfLineMk 0, z))
    (hi : ∀ z, b ≠ X.inCollar (halfLineMk 0, z)) (ho : ∀ z, b ≠ X.outCollar (halfLineMk 0, z)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ iX b ∧
        X.orientation.PreservesAt C.orientation iX b := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    ⟨hG, hG', hPs, -, ⟨εo, hεo, hPo⟩, ⟨εp, hεp, hPS⟩, ⟨εp', hεp', hPT⟩⟩, hQ, -, hR, hn,
    -, -, rfl, -⟩ := hC
  refine locally_comp (f := j₂) (g := n ∘ l₂ ∘ k₁) (locally_first hQ hR hn (fun z he => ?_)
    (fun z he => ?_) fun z he => ?_) (hPs.2.2.2.2.1 b ?_)
  · rcases hG.exists_eq z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨y, -, hy⟩ := (hPs.2.2.1.2 _ _).1
        ((hPS _ (halfLineMk_zero_lt hεp p)).1 p |>.trans he.symm)
      exact hi y hy
    · exact hs p (hPs.2.1.2 (he.trans ((hPS _ (halfLineMk_zero_lt hεp p)).2 p).symm))
  · rcases hG'.exists_eq z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨y, -, hy⟩ := (hPs.2.2.1.2 _ _).1
        ((hPT _ (halfLineMk_zero_lt hεp' p)).1 p |>.trans he.symm)
      exact hi y hy
    · exact ht p (hPs.2.1.2 (he.trans ((hPT _ (halfLineMk_zero_lt hεp' p)).2 p).symm))
  · exact ho z (hPs.2.1.2 (he.trans (hPo (_, z) (halfLineMk_zero_lt hεo z)).symm))
  · rintro ⟨z, hz, he⟩
    exact hi z.2 (he.symm.trans (congrArg _ (eq_halfLineMk_zero_prod hz)))

/-- The cylinder over the bounding surface of `B`, inside. -/
theorem locally_out (hC : IsClosedUpBordism X C iS iIn iX iOut iT)
    {q : Icc (0 : ℝ) 1 × B.bounding.carrier} (h0 : q.1 ≠ 0) (h1 : q.1 ≠ 1)
    (h2 : q.2 ∉ range B.bounding.outEnd) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ iOut q ∧
      (TwoBordism.cylinder B.bounding.reverse).orientation.PreservesAt C.orientation iOut q := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    -, ⟨hcQ, hdQ, hQs, -, -, ⟨ε, hε, hQS⟩, ⟨ε', hε', hQT⟩⟩, -, hR, hn, -, -, -, rfl⟩ := hC
  have hface : ∀ y, q ≠ (TwoBordism.cylinder B.bounding.reverse).inCollar (halfLineMk 0, y) :=
    fun y he => h2 ⟨_, (congrArg Prod.snd he).symm⟩
  refine locally_comp (f := k₂) (g := n ∘ l₂)
    (locally_middle hR hn (fun z he => ?_) fun z he => ?_) (hQs.2.2.2.2.1 q ?_)
  · rcases hcQ.exists_eq z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨y, -, hy⟩ := (hQs.2.2.1.2 _ _).1
        ((hQS _ (halfLineMk_zero_lt hε p)).1 p |>.trans he.symm)
      exact hface y hy
    · exact h0 (congrArg Prod.fst ((hQs.2.1.2 (he.trans
        ((hQS _ (halfLineMk_zero_lt hε p)).2 p).symm)).trans (cylinderInCollar_zero p)))
  · rcases hdQ.exists_eq z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · obtain ⟨y, -, hy⟩ := (hQs.2.2.1.2 _ _).1
        ((hQT _ (halfLineMk_zero_lt hε' p)).1 p |>.trans he.symm)
      exact hface y hy
    · exact h1 (congrArg Prod.fst ((hQs.2.1.2 (he.trans
        ((hQT _ (halfLineMk_zero_lt hε' p)).2 p).symm)).trans (cylinderOutCollar_zero p)))
  · rintro ⟨z, hz, he⟩
    exact hface z.2 (he.symm.trans (congrArg _ (eq_halfLineMk_zero_prod hz)))

/-- **The chart across the closed-up surface of the source**: on one side the collar of the
source filling, on the other the collars of the source in the two cylinders and in the bordism. -/
theorem exists_source_chart (hC : IsClosedUpBordism X C iS iIn iX iOut iT) :
    ∃ (χ : ℝ × f.closed.carrier → C.carrier) (ε : ℝ), 0 < ε ∧
      (∀ z, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ χ (0, z))
          ∧
      (∀ s z, s ≤ 0 → χ (s, z) = iS (f.bounding.targetCollar (halfLineMk (-s), z))) ∧
      ∀ s, 0 < s → s < ε →
        (∀ p, χ (s, f.inclIn p) = iIn (cylinderInCollar A.bounding.carrier (halfLineMk s, p))) ∧
        (∀ p, χ (s, f.inclBordism p) = iX (X.sourceCollar (halfLineMk s, p))) ∧
        ∀ p, χ (s, f.inclOut p) =
          iOut (cylinderInCollar B.bounding.carrier (halfLineMk s, p)) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    ⟨-, -, -, -, -, ⟨εp, hεp, hPS⟩, -⟩, ⟨-, -, -, -, -, ⟨εq, hεq, hQS⟩, -⟩, ⟨hcI, hcS, -, -⟩,
    ⟨hRs, -, ⟨εr, hεr, hRT⟩, -⟩, hn, rfl, rfl, rfl, rfl⟩ := hC
  refine ⟨n ∘ seamBicollar f.bounding.targetCollar Q.sourceCollar l₁ l₂, min εp εq,
    lt_min hεp hεq, fun z => ?_, fun s z hs => congrArg n (if_pos hs), fun s hs hsε => ?_⟩
  · refine IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) C.carrier (hRs.2.2.2.2.2.1 z)
      (hn.2.2.2.1 _ ?_).1
    rintro ⟨w, hw, he⟩
    rw [eq_halfLineMk_zero_prod hw, ← hRT _ (halfLineMk_zero_lt hεr w.2)] at he
    replace he := he.trans (if_pos le_rfl)
    rw [neg_zero] at he
    obtain ⟨y, -, hy⟩ := (hRs.2.2.1.2 _ _).1 he.symm
    exact disjoint_left.1 Q.disjoint_range_sourceCollar_targetCollar ⟨_, hy.symm⟩ ⟨_, rfl⟩
  · have hlt : ∀ {δ : ℝ}, min εp εq ≤ δ → (halfLineMk s).1 0 < δ := fun hδ => by
      have h := (halfLineCoord_mk_of_nonneg hs.le).trans_lt (hsε.trans_le hδ)
      exact h
    have hq := hQS _ (hlt (min_le_right _ _))
    have hp := hPS _ (hlt (min_le_left _ _))
    refine ⟨fun p => congrArg n ((if_neg hs.not_ge).trans (congrArg l₂ ?_)),
      fun p => congrArg n ((if_neg hs.not_ge).trans (congrArg l₂ ?_)),
      fun p => congrArg n ((if_neg hs.not_ge).trans (congrArg l₂ (hq.2 p).symm))⟩
    · exact (congrArg (fun r => Q.sourceCollar (halfLineMk s, r)) (congrFun hcI p).symm).trans
        ((hq.1 _).symm.trans (congrArg k₁ (hp.1 p).symm))
    · exact (congrArg (fun r => Q.sourceCollar (halfLineMk s, r)) (congrFun hcS p).symm).trans
        ((hq.1 _).symm.trans (congrArg k₁ (hp.2 p).symm))

/-- **The chart across the closed-up surface of the target**: on one side the collars of the
target in the two cylinders and in the bordism, on the other the collar of the target filling. -/
theorem exists_target_chart (hC : IsClosedUpBordism X C iS iIn iX iOut iT) :
    ∃ (χ : ℝ × g.closed.carrier → C.carrier) (ε : ℝ), 0 < ε ∧
      (∀ z, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ χ (0, z))
          ∧
      (∀ s z, 0 < s → χ (s, z) = iT (g.bounding.targetCollar (halfLineMk s, z))) ∧
      ∀ s, s ≤ 0 → -ε < s →
        (∀ p, χ (s, g.inclIn p) =
          iIn (cylinderOutCollar A.bounding.carrier (halfLineMk (-s), p))) ∧
        (∀ p, χ (s, g.inclBordism p) = iX (X.targetCollar (halfLineMk (-s), p))) ∧
        ∀ p, χ (s, g.inclOut p) =
          iOut (cylinderOutCollar B.bounding.carrier (halfLineMk (-s), p)) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    ⟨-, -, -, -, -, -, ⟨εp, hεp, hPT⟩⟩, ⟨-, -, -, -, -, -, ⟨εq, hεq, hQT⟩⟩, ⟨-, -, hdI, hdS⟩,
    ⟨-, -, ⟨εr, hεr, hRT⟩, -⟩, hn, rfl, rfl, rfl, rfl⟩ := hC
  refine ⟨seamBicollar R.targetCollar g.bounding.targetCollar n iT, min (min εp εq) εr,
    lt_min (lt_min hεp hεq) hεr, hn.2.2.2.2.2.1, fun s z hs => if_neg hs.not_ge,
    fun s hs hsε => ?_⟩
  have hlt : ∀ {δ : ℝ}, min (min εp εq) εr ≤ δ → (halfLineMk (-s)).1 0 < δ := fun hδ => by
    have h := (halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs)).trans_lt
      ((neg_lt.1 hsε).trans_le hδ)
    exact h
  have hr := hRT
  have hp := hPT _ (hlt ((min_le_left _ _).trans (min_le_left _ _)))
  have hq := hQT _ (hlt ((min_le_left _ _).trans (min_le_right _ _)))
  have key : ∀ z, seamBicollar R.targetCollar g.bounding.targetCollar n iT (s, z) =
      n (l₂ (Q.targetCollar (halfLineMk (-s), z))) := fun z =>
    (if_pos hs).trans (congrArg n (hr (_, z) (hlt (min_le_right _ _))).symm)
  refine ⟨fun p => (key _).trans (congrArg (n ∘ l₂) ?_),
    fun p => (key _).trans (congrArg (n ∘ l₂) ?_),
    fun p => (key _).trans (congrArg (n ∘ l₂) (hq.2 p).symm)⟩
  · exact (congrArg (fun r => Q.targetCollar (halfLineMk (-s), r)) (congrFun hdI p).symm).trans
      ((hq.1 _).symm.trans (congrArg k₁ (hp.1 p).symm))
  · exact (congrArg (fun r => Q.targetCollar (halfLineMk (-s), r)) (congrFun hdS p).symm).trans
      ((hq.1 _).symm.trans (congrArg k₁ (hp.2 p).symm))

/-- **The chart across the side over `A`**, inside the segment. -/
theorem exists_in_chart (hC : IsClosedUpBordism X C iS iIn iX iOut iT) :
    ∃ χ : ℝ × (BordismB.cylinder A.manifold).carrier → C.carrier,
      (∀ z, (cylinderDiffeomorph A.manifold z).1 ≠ 0 → (cylinderDiffeomorph A.manifold z).1 ≠ 1 →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ χ (0, z)) ∧
      (∀ s z, s ≤ 0 →
        χ (s, z) = iIn ((TwoBordism.cylinder A.bounding).outCollar (halfLineMk (-s), z))) ∧
      ∀ s z, 0 < s → χ (s, z) = iX (X.inCollar (halfLineMk s, z)) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    ⟨hG, hG', hPs, -, ⟨εo, hεo, hPo⟩, ⟨εp, hεp, hPS⟩, ⟨εp', hεp', hPT⟩⟩, hQ, -, hR, hn,
    -, rfl, rfl, -⟩ := hC
  refine ⟨(n ∘ l₂ ∘ k₁) ∘ seamBicollar (TwoBordism.cylinder A.bounding).outCollar X.inCollar j₁ j₂,
    fun z h0 h1 => ?_, fun s z hs => congrArg (n ∘ l₂ ∘ k₁) (if_pos hs),
    fun s z hs => congrArg (n ∘ l₂ ∘ k₁) (if_neg hs.not_ge)⟩
  have hl : seamBicollar (TwoBordism.cylinder A.bounding).outCollar X.inCollar j₁ j₂ (0, z) =
      j₁ ((TwoBordism.cylinder A.bounding).outCollar (halfLineMk 0, z)) :=
    (if_pos le_rfl).trans (by rw [neg_zero])
  have hr : j₁ ((TwoBordism.cylinder A.bounding).outCollar (halfLineMk 0, z)) =
      j₂ (X.inCollar (halfLineMk 0, z)) := (hPs.2.2.1.2 _ _).2 ⟨z, rfl, rfl⟩
  refine IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) C.carrier (hPs.2.2.2.2.2.1 z)
    (locally_first hQ hR hn (fun y he => ?_) (fun y he => ?_) fun y he => ?_).1
  · rcases hG.exists_eq y with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact outCollar_ne_sourceCollar _ h0 p (hPs.2.1.1
        (hl.symm.trans (he.trans ((hPS _ (halfLineMk_zero_lt hεp p)).1 p).symm)))
    · exact inCollar_ne_sourceCollar X h0 p (hPs.2.1.2
        ((hl.trans hr).symm.trans (he.trans ((hPS _ (halfLineMk_zero_lt hεp p)).2 p).symm)))
  · rcases hG'.exists_eq y with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact outCollar_ne_targetCollar _ h1 p (hPs.2.1.1
        (hl.symm.trans (he.trans ((hPT _ (halfLineMk_zero_lt hεp' p)).1 p).symm)))
    · exact inCollar_ne_targetCollar X h1 p (hPs.2.1.2
        ((hl.trans hr).symm.trans (he.trans ((hPT _ (halfLineMk_zero_lt hεp' p)).2 p).symm)))
  · exact disjoint_left.1 X.disjoint_range_inCollar_outCollar ⟨_, rfl⟩ ⟨_, (hPs.2.1.2
      ((hl.trans hr).symm.trans (he.trans (hPo (_, y) (halfLineMk_zero_lt hεo y)).symm))).symm⟩

/-- **The chart across the side over `B`**, inside the segment. -/
theorem exists_out_chart (hC : IsClosedUpBordism X C iS iIn iX iOut iT) :
    ∃ (χ : ℝ × (BordismB.cylinder B.manifold).carrier → C.carrier) (ε : ℝ), 0 < ε ∧
      (∀ z, (cylinderDiffeomorph B.manifold z).1 ≠ 0 → (cylinderDiffeomorph B.manifold z).1 ≠ 1 →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ χ (0, z)) ∧
      (∀ s z, s ≤ 0 → -ε < s → χ (s, z) = iX (X.outCollar (halfLineMk (-s), z))) ∧
      ∀ s z, 0 < s →
        χ (s, z) =
          iOut ((TwoBordism.cylinder B.bounding.reverse).inCollar (halfLineMk s, z)) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n,
    ⟨-, -, -, -, ⟨εo, hεo, hPo⟩, -, -⟩,
    ⟨hcQ, hdQ, hQs, -, -, ⟨ε, hε, hQS⟩, ⟨ε', hε', hQT⟩⟩, -, hR, hn, -, -, rfl, rfl⟩ := hC
  refine ⟨(n ∘ l₂) ∘ seamBicollar P.outCollar (TwoBordism.cylinder B.bounding.reverse).inCollar
    k₁ k₂, εo, hεo, fun z h0 h1 => ?_, fun s z hs hsε => ?_,
    fun s z hs => congrArg (n ∘ l₂) (if_neg hs.not_ge)⟩
  · have hl : seamBicollar P.outCollar (TwoBordism.cylinder B.bounding.reverse).inCollar k₁ k₂
        (0, z) = k₁ (P.outCollar (halfLineMk 0, z)) := (if_pos le_rfl).trans (by rw [neg_zero])
    have hr : k₁ (P.outCollar (halfLineMk 0, z)) =
        k₂ ((TwoBordism.cylinder B.bounding.reverse).inCollar (halfLineMk 0, z)) :=
      (hQs.2.2.1.2 _ _).2 ⟨z, rfl, rfl⟩
    refine IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) C.carrier (hQs.2.2.2.2.2.1 z)
      (locally_middle hR hn (fun y he => ?_) fun y he => ?_).1
    · rcases hcQ.exists_eq y with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact outCollar_ne_sourceCollar P h0 p (hQs.2.1.1
          (hl.symm.trans (he.trans ((hQS _ (halfLineMk_zero_lt hε p)).1 p).symm)))
      · exact inCollar_ne_sourceCollar _ h0 p (hQs.2.1.2
          ((hl.trans hr).symm.trans (he.trans ((hQS _ (halfLineMk_zero_lt hε p)).2 p).symm)))
    · rcases hdQ.exists_eq y with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact outCollar_ne_targetCollar P h1 p (hQs.2.1.1
          (hl.symm.trans (he.trans ((hQT _ (halfLineMk_zero_lt hε' p)).1 p).symm)))
      · exact inCollar_ne_targetCollar _ h1 p (hQs.2.1.2
          ((hl.trans hr).symm.trans (he.trans ((hQT _ (halfLineMk_zero_lt hε' p)).2 p).symm)))
  · have hlt : (halfLineMk (-s)).1 0 < εo := by
      have h := (halfLineCoord_mk_of_nonneg (neg_nonneg.2 hs)).trans_lt (neg_lt.1 hsε)
      exact h
    exact congrArg (n ∘ l₂) ((if_pos hs).trans (congrArg k₁ (hPo (_, z) hlt).symm))

end IsClosedUpBordism

end BordismB.CSig

end
