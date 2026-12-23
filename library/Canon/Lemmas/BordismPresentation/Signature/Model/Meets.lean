/-
Where the pieces of a closed-up 3-manifold meet.
-/
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Faces
import Canon.Lemmas.BordismPresentation.Signature.Model.Good
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningPieces

/-!
# Where the pieces of a closed-up 3-manifold meet

In the closed-up 3-manifold of a bordism the two cylinders over the bounding surfaces of the ends
are disjoint, and each meets the bounding 3-manifold of the source and that of the target only in
its bottom, respectively its top.

## Main results

* `BordismB.CSig.TwoHom.inclIn_ne_inclOut`.
* `BordismB.CSig.TwoHom.eq_of_inclTarget_eq_inclIn`, `eq_of_inclTarget_eq_inclOut`,
  `eq_of_inclSource_eq_inclIn`, `eq_of_inclSource_eq_inclOut`.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold BordismB BordismPresentation.Signature

noncomputable section

namespace BordismPresentation.Signature

/-- A point of the seam over an interior point of the face is an interior point of the gluing. -/
theorem notMem_boundary_seam {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {F : Type} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
    {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [T2Space P]
    {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]
    {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {c₁ : EuclideanHalfSpace 1 × F → P} {c₂ : EuclideanHalfSpace 1 × F → Q}
    {oP : Manifold.Orientation I P} {oQ : Manifold.Orientation I Q}
    {oX : Manifold.Orientation I X} {j₁ : P → X} {j₂ : Q → X}
    (h : IsSeamGluing I J c₁ c₂ oP oQ oX j₁ j₂) {y : F} (hy : y ∉ J.boundary F) :
    j₁ (c₁ (halfLineMk 0, y)) ∉ I.boundary X := by
  intro hb
  have he : j₁ (c₁ (halfLineMk 0, y)) = seamBicollar c₁ c₂ j₁ j₂ (0, y) := by
    simp [seamBicollar]
  rw [he] at hb
  have h' : ((0 : ℝ), y) ∈ (𝓘(ℝ, ℝ).prod J).boundary (ℝ × F) :=
    ((h.2.2.2.2.2.1 y).isBoundaryPoint_iff (by simp)).2 hb
  rw [ModelWithCorners.boundary_of_boundaryless_left] at h'
  exact hy h'.2

/-- A point of a cylinder over a manifold without boundary which is at neither end is not a
boundary point. -/
theorem notMem_boundary_cylinder {M : ClosedOrientedManifold 1} {c : (cylinder M).carrier}
    (h0 : (cylinderDiffeomorph M c).1 ≠ 0) (h1 : (cylinderDiffeomorph M c).1 ≠ 1) :
    c ∉ (𝓡∂ (1 + 1)).boundary (cylinder M).carrier := fun hc => by
  rw [(cylinder M).boundary_eq] at hc
  rcases hc with ⟨⟨s, a⟩, hs, rfl⟩ | ⟨⟨s, a⟩, hs, rfl⟩ <;>
    obtain rfl := (halfLine_coord_eq_zero_iff _).1 hs
  · exact h0 (congrArg Prod.fst (CSig.cylinderInCollar_zero a))
  · exact h1 (congrArg Prod.fst (CSig.cylinderOutCollar_zero a))

/-- A boundary point of the cylinder over a surface which is at neither end lies over an interior
point of the cylinder over an end of the surface. -/
theorem exists_notMem_boundary_of_mem_boundary_cylinder {M N : ClosedOrientedManifold 1}
    (S : BordismB M N) {t : Icc (0 : ℝ) 1} {p : S.carrier}
    (hp : (t, p) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (TwoBordism.cylinder S).carrier)
    (h0 : t ≠ 0) (h1 : t ≠ 1) :
    (∃ y, y ∉ (𝓡∂ (1 + 1)).boundary (cylinder M).carrier ∧
      (t, p) = (TwoBordism.cylinder S).inCollar (halfLineMk 0, y)) ∨
    ∃ y, y ∉ (𝓡∂ (1 + 1)).boundary (cylinder N).carrier ∧
      (t, p) = (TwoBordism.cylinder S).outCollar (halfLineMk 0, y) := by
  rw [(TwoBordism.cylinder S).boundary_eq] at hp
  rcases hp with (⟨⟨s, q⟩, hq, he⟩ | ⟨⟨s, q⟩, hq, he⟩) | ⟨⟨s, c⟩, hq, he⟩ | ⟨⟨s, c⟩, hq, he⟩ <;>
    obtain rfl := (halfLine_coord_eq_zero_iff _).1 hq
  · exact (h0 (congrArg Prod.fst (he.symm.trans (CSig.cylinderInCollar_zero q)))).elim
  · exact (h1 (congrArg Prod.fst (he.symm.trans (CSig.cylinderOutCollar_zero q)))).elim
  · have ht : (cylinderDiffeomorph M c).1 = t := congrArg Prod.fst he
    exact Or.inl ⟨c, notMem_boundary_cylinder (ht ▸ h0) (ht ▸ h1), he.symm⟩
  · have ht : (cylinderDiffeomorph N c).1 = t := congrArg Prod.fst he
    exact Or.inr ⟨c, notMem_boundary_cylinder (ht ▸ h0) (ht ▸ h1), he.symm⟩

end BordismPresentation.Signature

namespace BordismB.CSig.TwoHom

open Unoriented.BordismB.TwoBordism (halfLineMk_zero_lt)

variable {A B : Obj} {f g : Hom A B} (x : TwoHom f g)

/-- The two cylinders over the bounding surfaces of the ends are disjoint. -/
theorem inclIn_ne_inclOut (q : (TwoBordism.cylinder A.bounding).carrier)
    (q' : (TwoBordism.cylinder B.bounding.reverse).carrier) : x.inclIn q ≠ x.inclOut q' := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
    -, eI, -, eO⟩ := x.isClosedUp
  intro h
  rw [eI, eO] at h
  obtain ⟨y, hy, -⟩ := (hQ.2.2.1.2.2.1.2 _ _).1 (hR.1.2.1.2 (hC.2.1.1 h))
  obtain ⟨ε, hε, he⟩ := hP.2.2.2.2.1
  rw [← he _ (halfLineMk_zero_lt hε y)] at hy
  obtain ⟨z, -, hz⟩ := (hP.2.2.1.2.2.1.2 _ _).1 hy
  exact disjoint_left.1 x.bordism.disjoint_range_inCollar_outCollar ⟨_, hz.symm⟩ ⟨_, rfl⟩

/-- A boundary point of the middle part which comes from the cylinder over the bounding surface
of `A` is at one of its ends. -/
theorem eq_zero_or_one_of_mem_boundary_in {G G' : BordismB (ClosedOrientedManifold.empty 1)
    B.manifold} {P : TwoBordism G G'} {Q : TwoBordism f.closed g.closed}
    {a₁ : A.bounding.carrier → G.carrier} {a₂ : f.bordism.carrier → G.carrier}
    {b₁ : A.bounding.carrier → G'.carrier} {b₂ : g.bordism.carrier → G'.carrier}
    {c : G.carrier → f.closed.carrier} {d : G'.carrier → g.closed.carrier}
    {j₁ : (TwoBordism.cylinder A.bounding).carrier → P.carrier}
    {j₂ : x.bordism.carrier → P.carrier} {k₁ : P.carrier → Q.carrier}
    {k₂ : (TwoBordism.cylinder B.bounding.reverse).carrier → Q.carrier}
    (hP : TwoBordism.IsHorizontalGluing (TwoBordism.cylinder A.bounding) x.bordism P
      a₁ a₂ b₁ b₂ j₁ j₂)
    (hQ : TwoBordism.IsHorizontalGluing P (TwoBordism.cylinder B.bounding.reverse) Q c f.inclOut
      d g.inclOut k₁ k₂)
    {t : Icc (0 : ℝ) 1} {p : A.bounding.carrier}
    (hb : k₁ (j₁ (t, p)) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier) : t = 0 ∨ t = 1 := by
  by_contra ht
  obtain ⟨h0, h1⟩ := not_or.1 ht
  have hk := hQ.2.2.1.isRetractiblePiece_left
    (.of_continuous_injective_isOpenMap
      (TwoBordism.cylinder B.bounding.reverse).isLocalDiffeomorph_inCollar.contMDiff.continuous
      (TwoBordism.cylinder B.bounding.reverse).injective_inCollar
      (TwoBordism.cylinder B.bounding.reverse).isLocalDiffeomorph_inCollar.isOpenMap) fun y => by
        rw [P.boundary_eq]
        exact Or.inr (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  have hPb : j₁ (t, p) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary P.carrier := hk.2.1.le (Or.inr hb)
  have hj := hP.2.2.1.isRetractiblePiece_left
    (.of_continuous_injective_isOpenMap
      x.bordism.isLocalDiffeomorph_inCollar.contMDiff.continuous
      x.bordism.injective_inCollar x.bordism.isLocalDiffeomorph_inCollar.isOpenMap) fun y => by
        rw [(TwoBordism.cylinder A.bounding).boundary_eq]
        exact Or.inr (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  rcases exists_notMem_boundary_of_mem_boundary_cylinder A.bounding (hj.2.1.le (Or.inr hPb)) h0 h1
    with ⟨y, -, -⟩ | ⟨y, hy, he⟩
  · exact isEmptyElim (cylinderDiffeomorph (ClosedOrientedManifold.empty 1) y).2
  · exact notMem_boundary_seam hP.2.2.1 hy (he ▸ hPb)

/-- A boundary point of the middle part which comes from the cylinder over the bounding surface
of `B` is at one of its ends. -/
theorem eq_zero_or_one_of_mem_boundary_out {G G' : BordismB (ClosedOrientedManifold.empty 1)
    B.manifold} {P : TwoBordism G G'} {Q : TwoBordism f.closed g.closed}
    {c : G.carrier → f.closed.carrier} {d : G'.carrier → g.closed.carrier}
    {k₁ : P.carrier → Q.carrier}
    {k₂ : (TwoBordism.cylinder B.bounding.reverse).carrier → Q.carrier}
    (hQ : TwoBordism.IsHorizontalGluing P (TwoBordism.cylinder B.bounding.reverse) Q c f.inclOut
      d g.inclOut k₁ k₂)
    {t : Icc (0 : ℝ) 1} {p : B.bounding.reverse.carrier}
    (hb : k₂ (t, p) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier) : t = 0 ∨ t = 1 := by
  by_contra ht
  obtain ⟨h0, h1⟩ := not_or.1 ht
  have hk := hQ.2.2.1.isRetractiblePiece_right
    (.of_continuous_injective_isOpenMap P.isLocalDiffeomorph_outCollar.contMDiff.continuous
      P.injective_outCollar P.isLocalDiffeomorph_outCollar.isOpenMap) fun y => by
        rw [(TwoBordism.cylinder B.bounding.reverse).boundary_eq]
        exact Or.inr (Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  rcases exists_notMem_boundary_of_mem_boundary_cylinder B.bounding.reverse
    (hk.2.1.le (Or.inr hb)) h0 h1 with ⟨y, hy, he⟩ | ⟨y, -, -⟩
  · refine notMem_boundary_seam hQ.2.2.1 hy ?_
    rw [(hQ.2.2.1.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩, ← he]
    exact hb
  · exact isEmptyElim (cylinderDiffeomorph (ClosedOrientedManifold.empty 1) y).2

/-- The target meets the cylinder over the bounding surface of `A` only in its top. -/
theorem eq_of_inclTarget_eq_inclIn {w : g.bounding.carrier} {t : Icc (0 : ℝ) 1}
    {p : A.bounding.carrier} (h : x.inclTarget w = x.inclIn (t, p)) :
    w = g.boundaryIncl (g.inclIn p) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ,
    ⟨hcI, -, hdI, -⟩, hR, hC, -, eI, -, -⟩ := x.isClosedUp
  rw [eI] at h
  obtain ⟨z, hz, hw⟩ := (hC.2.2.1.2 _ _).1 h.symm
  obtain ⟨ε, hε, hRT⟩ := hR.2.2.1
  rw [← hRT _ (halfLineMk_zero_lt hε z)] at hz
  have hq : k₁ (j₁ (t, p)) = Q.targetCollar (halfLineMk 0, z) := hR.1.2.1.2 hz
  have hb : k₁ (j₁ (t, p)) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier := by
    rw [hq, Q.boundary_eq]
    exact Or.inl (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  obtain ⟨δ, hδ, hPS⟩ := hP.2.2.2.2.2.1
  obtain ⟨δ', hδ', hPT⟩ := hP.2.2.2.2.2.2
  obtain ⟨η, hη, hQS⟩ := hQ.2.2.2.2.2.1
  obtain ⟨η', hη', hQT⟩ := hQ.2.2.2.2.2.2
  rcases x.eq_zero_or_one_of_mem_boundary_in hP hQ hb with rfl | rfl
  · exfalso
    have hs : k₁ (j₁ (0, p)) = Q.sourceCollar (halfLineMk 0, c (a₁ p)) := by
      rw [← cylinderInCollar_zero p]
      exact (congrArg k₁ ((hPS _ (halfLineMk_zero_lt hδ p)).1 p)).trans
        ((hQS _ (halfLineMk_zero_lt hη _)).1 _)
    exact disjoint_left.1 Q.disjoint_range_sourceCollar_targetCollar ⟨_, hs.symm⟩ ⟨_, hq.symm⟩
  · have hs : k₁ (j₁ (1, p)) = Q.targetCollar (halfLineMk 0, d (b₁ p)) := by
      rw [← cylinderOutCollar_zero p]
      exact (congrArg k₁ ((hPT _ (halfLineMk_zero_lt hδ' p)).1 p)).trans
        ((hQT _ (halfLineMk_zero_lt hη' _)).1 _)
    obtain rfl : z = d (b₁ p) := congrArg Prod.snd (Q.injective_targetCollar (hq.symm.trans hs))
    rw [hw, show d (b₁ p) = g.inclIn p from congrFun hdI p]
    rfl

/-- The target meets the cylinder over the bounding surface of `B` only in its top. -/
theorem eq_of_inclTarget_eq_inclOut {w : g.bounding.carrier} {t : Icc (0 : ℝ) 1}
    {p : B.bounding.reverse.carrier} (h : x.inclTarget w = x.inclOut (t, p)) :
    w = g.boundaryIncl (g.inclOut p) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ,
    -, hR, hC, -, -, -, eO⟩ := x.isClosedUp
  rw [eO] at h
  obtain ⟨z, hz, hw⟩ := (hC.2.2.1.2 _ _).1 h.symm
  obtain ⟨ε, hε, hRT⟩ := hR.2.2.1
  rw [← hRT _ (halfLineMk_zero_lt hε z)] at hz
  have hq : k₂ (t, p) = Q.targetCollar (halfLineMk 0, z) := hR.1.2.1.2 hz
  have hb : k₂ (t, p) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier := by
    rw [hq, Q.boundary_eq]
    exact Or.inl (Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  obtain ⟨η, hη, hQS⟩ := hQ.2.2.2.2.2.1
  obtain ⟨η', hη', hQT⟩ := hQ.2.2.2.2.2.2
  rcases eq_zero_or_one_of_mem_boundary_out hQ hb with rfl | rfl
  · exfalso
    have hs : k₂ (0, p) = Q.sourceCollar (halfLineMk 0, f.inclOut p) := by
      rw [← cylinderInCollar_zero p]
      exact (hQS _ (halfLineMk_zero_lt hη p)).2 p
    exact disjoint_left.1 Q.disjoint_range_sourceCollar_targetCollar ⟨_, hs.symm⟩ ⟨_, hq.symm⟩
  · have hs : k₂ (1, p) = Q.targetCollar (halfLineMk 0, g.inclOut p) := by
      rw [← cylinderOutCollar_zero p]
      exact (hQT _ (halfLineMk_zero_lt hη' p)).2 p
    obtain rfl : z = g.inclOut p := congrArg Prod.snd (Q.injective_targetCollar (hq.symm.trans hs))
    exact hw

/-- The source meets the cylinder over the bounding surface of `A` only in its bottom. -/
theorem eq_of_inclSource_eq_inclIn {w : f.bounding.carrier} {t : Icc (0 : ℝ) 1}
    {p : A.bounding.carrier} (h : x.inclSource w = x.inclIn (t, p)) :
    w = f.boundaryIncl (f.inclIn p) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ,
    ⟨hcI, -, -, -⟩, hR, hC, eS, eI, -, -⟩ := x.isClosedUp
  rw [eS, eI] at h
  obtain ⟨z, hw, hz⟩ := (hR.1.2.2.1.2 _ _).1 (hC.2.1.1 h)
  change k₁ (j₁ (t, p)) = _ at hz
  have hb : k₁ (j₁ (t, p)) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier := by
    rw [hz, Q.boundary_eq]
    exact Or.inl (Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  obtain ⟨δ, hδ, hPS⟩ := hP.2.2.2.2.2.1
  obtain ⟨δ', hδ', hPT⟩ := hP.2.2.2.2.2.2
  obtain ⟨η, hη, hQS⟩ := hQ.2.2.2.2.2.1
  obtain ⟨η', hη', hQT⟩ := hQ.2.2.2.2.2.2
  rcases x.eq_zero_or_one_of_mem_boundary_in hP hQ hb with rfl | rfl
  · have hs : k₁ (j₁ (0, p)) = Q.sourceCollar (halfLineMk 0, c (a₁ p)) := by
      rw [← cylinderInCollar_zero p]
      exact (congrArg k₁ ((hPS _ (halfLineMk_zero_lt hδ p)).1 p)).trans
        ((hQS _ (halfLineMk_zero_lt hη _)).1 _)
    obtain rfl : z = c (a₁ p) := congrArg Prod.snd (Q.injective_sourceCollar (hz.symm.trans hs))
    rw [hw, show c (a₁ p) = f.inclIn p from congrFun hcI p]
    rfl
  · exfalso
    have hs : k₁ (j₁ (1, p)) = Q.targetCollar (halfLineMk 0, d (b₁ p)) := by
      rw [← cylinderOutCollar_zero p]
      exact (congrArg k₁ ((hPT _ (halfLineMk_zero_lt hδ' p)).1 p)).trans
        ((hQT _ (halfLineMk_zero_lt hη' _)).1 _)
    exact disjoint_left.1 Q.disjoint_range_sourceCollar_targetCollar ⟨_, hz.symm⟩ ⟨_, hs.symm⟩

/-- The source meets the cylinder over the bounding surface of `B` only in its bottom. -/
theorem eq_of_inclSource_eq_inclOut {w : f.bounding.carrier} {t : Icc (0 : ℝ) 1}
    {p : B.bounding.reverse.carrier} (h : x.inclSource w = x.inclOut (t, p)) :
    w = f.boundaryIncl (f.inclOut p) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ,
    -, hR, hC, eS, -, -, eO⟩ := x.isClosedUp
  rw [eS, eO] at h
  obtain ⟨z, hw, hz⟩ := (hR.1.2.2.1.2 _ _).1 (hC.2.1.1 h)
  have hb : k₂ (t, p) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary Q.carrier := by
    rw [hz, Q.boundary_eq]
    exact Or.inl (Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩)
  obtain ⟨η, hη, hQS⟩ := hQ.2.2.2.2.2.1
  obtain ⟨η', hη', hQT⟩ := hQ.2.2.2.2.2.2
  rcases eq_zero_or_one_of_mem_boundary_out hQ hb with rfl | rfl
  · have hs : k₂ (0, p) = Q.sourceCollar (halfLineMk 0, f.inclOut p) := by
      rw [← cylinderInCollar_zero p]
      exact (hQS _ (halfLineMk_zero_lt hη p)).2 p
    obtain rfl : z = f.inclOut p := congrArg Prod.snd (Q.injective_sourceCollar (hz.symm.trans hs))
    exact hw
  · exfalso
    have hs : k₂ (1, p) = Q.targetCollar (halfLineMk 0, g.inclOut p) := by
      rw [← cylinderOutCollar_zero p]
      exact (hQT _ (halfLineMk_zero_lt hη' p)).2 p
    exact disjoint_left.1 Q.disjoint_range_sourceCollar_targetCollar ⟨_, hz.symm⟩ ⟨_, hs.symm⟩

end BordismB.CSig.TwoHom
