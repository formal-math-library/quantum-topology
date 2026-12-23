/-
Uniqueness of the vertical and the horizontal composite of classes of oriented bordisms between
bordisms, and the laws of the two compositions as relations.
-/
import Canon.Bordism.TwoGluing
import Canon.Bordism.TwoCylinder
import Canon.Bordism.TwoMappingCylinder
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderStacking
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.SeamCollars
import Canon.Lemmas.Bordism.TwoCylinderGluing
import Canon.Lemmas.Bordism.TwoCylinderHUnit
import Canon.Lemmas.Bordism.TwoGluingSegments
import Canon.Lemmas.Bordism.TwoHGlue
import Canon.Lemmas.Bordism.TwoHGlueAssoc
import Canon.Lemmas.Bordism.TwoInterchange
import Canon.Lemmas.Bordism.TwoVGlue
import Canon.Lemmas.Bordism.TwoVGlueAssoc
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.SeamDiffeomorph
import Canon.Lemmas.Bordism.FaceCollar

/-!
# The compositions of classes of oriented bordisms between bordisms are single valued

The vertical and the horizontal composite of classes of oriented bordisms between bordisms are
given as relations (`BordismB.TwoBordism.Class.IsVComp`, `BordismB.TwoBordism.Class.IsHComp`).
This file proves that both relations are single valued and collects their laws in relational
form: units and associativity of the vertical composition, the interchange law, associativity of
the horizontal composition, and the compatibility of both with mapping cylinders.

## Main results

* `BordismB.IsSeamGluing.comp_of_collar_eq`, `BordismB.IsSeamGluing.exists_diffeomorph`: a
  gluing along a face may be read through diffeomorphisms of the pieces, and is unique.
* `BordismB.TwoBordism.Class.IsVComp.unique`, `BordismB.TwoBordism.Class.IsHComp.unique`.
* `BordismB.TwoBordism.Class.isVComp_id`, `BordismB.TwoBordism.Class.IsVComp.assoc_iff`.
* `BordismB.TwoBordism.Class.IsHComp.interchange_iff`, `BordismB.TwoBordism.Class.IsHComp.assoc`.
* `BordismB.TwoBordism.Class.isHComp_mk_mappingCylinder`.
-/

namespace BordismB

open scoped Manifold ContDiff Topology
open Set Function

/-- A gluing stays a gluing when the two pieces are replaced by diffeomorphic copies whose
collars of the face agree with the old ones near the face. -/
theorem IsSeamGluing.comp_of_collar_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
    {A A' B B' X : Type} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace A']
    [ChartedSpace H A'] [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace B']
    [ChartedSpace H B'] [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A]
        [IsManifold I ∞ A'] [T2Space A'] [IsManifold I ∞ B] [T2Space B]
    [IsManifold I ∞ B'] [T2Space B'] [IsManifold I ∞ X] {c₁ : EuclideanHalfSpace 1 × F → A}
    {c₂ : EuclideanHalfSpace 1 × F → B} {c₁' : EuclideanHalfSpace 1 × F → A'}
    {c₂' : EuclideanHalfSpace 1 × F → B'} {oA : Manifold.Orientation I A}
    {oA' : Manifold.Orientation I A'} {oB : Manifold.Orientation I B}
    {oB' : Manifold.Orientation I B'} {oX : Manifold.Orientation I X} {j₁ : A → X} {j₂ : B → X}
    (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂) (φ : A' ≃ₘ^∞⟮I, I⟯ A) (φ' : B' ≃ₘ^∞⟮I, I⟯ B)
    (hφ : oA'.Preserves oA φ) (hφ' : oB'.Preserves oB φ') {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ p : EuclideanHalfSpace 1 × F, p.1.1 0 < ε → φ (c₁' p) = c₁ p)
    (hc' : ∀ p : EuclideanHalfSpace 1 × F, p.1.1 0 < ε → φ' (c₂' p) = c₂ p) :
    IsSeamGluing I J c₁' c₂' oA' oB' oX (j₁ ∘ φ) (j₂ ∘ φ') := by
  obtain ⟨⟨hc1, hc2⟩, ⟨hi1, hi2⟩, ⟨hcov, hmeet⟩, hl1, hl2, hbi, hcol₁, hcol₂⟩ := h
  have h0 : ∀ p : EuclideanHalfSpace 1 × F, p.1.1 0 = 0 → p.1.1 0 < ε := fun p hp => by
    rw [hp]
    exact hε
  have hmk : ∀ {s : ℝ}, 0 ≤ s → s < ε → ∀ y : F,
      (Manifold.halfLineMk s, y).1.1 0 < ε := fun {s} hs hsε _ => by
    show Manifold.halfLineCoord (Manifold.halfLineMk s) < ε
    rw [Manifold.halfLineCoord_mk_of_nonneg hs]
    exact hsε
  refine ⟨⟨hc1.comp φ.continuous, hc2.comp φ'.continuous⟩,
    ⟨hi1.comp φ.injective, hi2.comp φ'.injective⟩, ⟨?_, fun a b => ?_⟩, fun a ha => ?_,
    fun b hb => ?_, fun y => ?_, hcol₁.of_comp_eq φ hε hc, hcol₂.of_comp_eq φ' hε hc'⟩
  · rw [Surjective.range_comp (f := (φ : A' → A)) φ.surjective,
      Surjective.range_comp (f := (φ' : B' → B)) φ'.surjective]
    exact hcov
  · rw [Function.comp_apply, Function.comp_apply, hmeet]
    constructor
    · rintro ⟨y, ha, hb⟩
      exact ⟨y, φ.injective (ha.trans (hc _ (hmk le_rfl hε y)).symm),
        φ'.injective (hb.trans (hc' _ (hmk le_rfl hε y)).symm)⟩
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨y, hc _ (hmk le_rfl hε y), hc' _ (hmk le_rfl hε y)⟩
  · have ha' : φ a ∉ c₁ '' {p | p.1.1 0 = 0} := fun ⟨p, hp, hpa⟩ =>
      ha ⟨p, hp, φ.injective ((hc p (h0 p hp)).trans hpa)⟩
    obtain ⟨hd, ho⟩ := hl1 (φ a) ha'
    exact ⟨φ.isLocalDiffeomorphAt_comp_diffeomorph_iff.2 hd,
      Manifold.Orientation.PreservesAt.comp (f := φ) (g := j₁) (x := a) ho (hφ a)
        (hd.mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) a)⟩
  · have hb' : φ' b ∉ c₂ '' {p | p.1.1 0 = 0} := fun ⟨p, hp, hpb⟩ =>
      hb ⟨p, hp, φ'.injective ((hc' p (h0 p hp)).trans hpb)⟩
    obtain ⟨hd, ho⟩ := hl2 (φ' b) hb'
    exact ⟨φ'.isLocalDiffeomorphAt_comp_diffeomorph_iff.2 hd,
      Manifold.Orientation.PreservesAt.comp (f := φ') (g := j₂) (x := b) ho (hφ' b)
        (hd.mdifferentiableAt (by simp)) (φ'.mdifferentiable (by simp) b)⟩
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hbi y) ?_
    have hopen : IsOpen {p : ℝ × F | |p.1| < ε} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have hmem : ((0 : ℝ), y) ∈ {p : ℝ × F | |p.1| < ε} := by
      show |(0 : ℝ)| < ε
      rw [abs_zero]
      exact hε
    filter_upwards [hopen.mem_nhds hmem] with p hp
    have hp' : -ε < p.1 ∧ p.1 < ε := abs_lt.1 hp
    simp only [seamBicollar, Function.comp_apply]
    split_ifs with hs
    · rw [hc _ (hmk (by linarith) (by linarith) p.2)]
    · rw [hc' _ (hmk (by linarith) (by linarith) p.2)]

/-- A gluing along a face is unique: two oriented manifolds glued from the same two pieces along
the same face, whose collar in the first piece is injective, are related by an
orientation-preserving diffeomorphism which matches the inclusions of the two pieces. -/
theorem IsSeamGluing.exists_diffeomorph {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H'] {F : Type} [TopologicalSpace F]
    [ChartedSpace H' F] {A B X X' : Type} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace X'] [ChartedSpace H X'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} [IsManifold J ∞ F] [IsManifold I ∞ A] [T2Space A]
        [IsManifold I ∞ B] [T2Space B] [IsManifold I ∞ X]
    [IsManifold I ∞ X'] {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B}
    {oX : Manifold.Orientation I X} {oX' : Manifold.Orientation I X'} {j₁ : A → X} {j₂ : B → X}
    {j₁' : A → X'} {j₂' : B → X'} (h : IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂)
    (h' : IsSeamGluing I J c₁ c₂ oA oB oX' j₁' j₂') (hc₁ : Injective c₁) :
    ∃ Φ : X ≃ₘ^∞⟮I, I⟯ X',
      oX.Preserves oX' Φ ∧ (∀ a, Φ (j₁ a) = j₁' a) ∧ ∀ b, Φ (j₂ b) = j₂' b := by
  obtain ⟨Φ, h₁, h₂⟩ := Manifold.exists_diffeomorph_of_seam (J := J) h.2.1 h.2.2.1.1 h.2.2.1.2
    (fun a ha => (h.2.2.2.1 a ha).1) (fun b hb => (h.2.2.2.2.1 b hb).1) h.2.2.2.2.2.1 h'.2.1
    h'.2.2.1.1 h'.2.2.1.2 (fun a ha => (h'.2.2.2.1 a ha).1) (fun b hb => (h'.2.2.2.2.1 b hb).1)
    h'.2.2.2.2.2.1
  exact ⟨Φ, Manifold.Orientation.preserves_of_seam (J := J) Φ.isLocalDiffeomorph h₁ h₂
    h.2.2.1.1 (fun y => (h.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩) hc₁ h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
    (fun a ha => (h'.2.2.2.1 a ha).2) (fun b hb => (h'.2.2.2.2.1 b hb).2), h₁, h₂⟩

/-- A vertical gluing stays one when its two pieces are replaced by equivalent bordisms. -/
theorem TwoBordism.IsVerticalGluing.exists_of_equiv {m : ℕ} {M N : ClosedOrientedManifold m}
    {S T U : BordismB M N} {W₁ V₁ : TwoBordism S T} {W₂ V₂ : TwoBordism T U}
    {X : TwoBordism S U} {k₁ : V₁.carrier → X.carrier} {k₂ : V₂.carrier → X.carrier}
    (h : TwoBordism.IsVerticalGluing V₁ V₂ X k₁ k₂) (hW₁ : W₁.Equiv V₁) (hW₂ : W₂.Equiv V₂) :
    ∃ (j₁ : W₁.carrier → X.carrier) (j₂ : W₂.carrier → X.carrier),
      TwoBordism.IsVerticalGluing W₁ W₂ X j₁ j₂ := by
  obtain ⟨ψ₁, hψ₁, ε₁, hε₁, hsrc₁, htgt₁, hin₁, hout₁⟩ := hW₁
  obtain ⟨ψ₂, hψ₂, ε₂, hε₂, hsrc₂, htgt₂, hin₂, hout₂⟩ := hW₂
  obtain ⟨hs, ⟨δ₁, hδ₁, ksrc⟩, ⟨δ₂, hδ₂, ktgt⟩, κ₁, κ₂, δ, hδ, kM, kN⟩ := h
  refine ⟨k₁ ∘ ψ₁, k₂ ∘ ψ₂, ?_, ⟨min ε₁ δ₁, lt_min hε₁ hδ₁, fun p hp => ?_⟩,
    ⟨min ε₂ δ₂, lt_min hε₂ hδ₂, fun p hp => ?_⟩, κ₁, κ₂, min (min ε₁ ε₂) δ,
    lt_min (lt_min hε₁ hε₂) hδ, fun t u x ht => ⟨?_, ?_⟩, fun t u y ht => ⟨?_, ?_⟩⟩
  · exact IsSeamGluing.comp_of_collar_eq hs ψ₁ ψ₂ hψ₁ hψ₂ (lt_min hε₁ hε₂)
      (fun p hp => htgt₁ p (hp.trans_le (min_le_left _ _)))
      (fun p hp => hsrc₂ p (hp.trans_le (min_le_right _ _)))
  · rw [Function.comp_apply, hsrc₁ p (hp.trans_le (min_le_left _ _)),
      ksrc p (hp.trans_le (min_le_right _ _))]
  · rw [Function.comp_apply, htgt₂ p (hp.trans_le (min_le_left _ _)),
      ktgt p (hp.trans_le (min_le_right _ _))]
  · rw [Function.comp_apply,
      hin₁ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
    exact (kM t u x (ht.trans_le (min_le_right _ _))).1
  · rw [Function.comp_apply,
      hin₂ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
    exact (kM t u x (ht.trans_le (min_le_right _ _))).2
  · rw [Function.comp_apply,
      hout₁ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)))]
    exact (kN t u y (ht.trans_le (min_le_right _ _))).1
  · rw [Function.comp_apply,
      hout₂ (t, _) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))]
    exact (kN t u y (ht.trans_le (min_le_right _ _))).2

/-- Vertical composition of classes is single-valued: two vertical composites of the same two
classes are equal. -/
theorem TwoBordism.Class.IsVComp.unique {m : ℕ} {M N : ClosedOrientedManifold m} {S T U : BordismB M
    N}
    {f : TwoBordism.Class S T} {g : TwoBordism.Class T U} {c c' : TwoBordism.Class S U}
    (h : TwoBordism.Class.IsVComp f g c) (h' : TwoBordism.Class.IsVComp f g c') : c = c' := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, rfl, hX⟩ := h
  obtain ⟨V₁, V₂, X', k₁, k₂, hV₁, hV₂, rfl, hX'⟩ := h'
  obtain ⟨l₁, l₂, hl⟩ := TwoBordism.IsVerticalGluing.exists_of_equiv hX'
    (TwoBordism.Class.mk_eq_mk_iff.1 hV₁.symm) (TwoBordism.Class.mk_eq_mk_iff.1 hV₂.symm)
  exact TwoBordism.Class.mk_eq_mk_iff.2 (hX.equiv hl)

/-- The class of a cylinder is a unit for the vertical composition of classes, on both sides:
every class `a` of bordisms from `S` to `T` is a vertical composite of `a` and the identity of
`T`, and of the identity of `S` and `a`. -/
theorem TwoBordism.Class.isVComp_id {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N}
    (a : TwoBordism.Class S T) :
    TwoBordism.Class.IsVComp a (TwoBordism.Class.id T) a ∧
      TwoBordism.Class.IsVComp (TwoBordism.Class.id S) a a := by
  obtain ⟨W, rfl⟩ := a.exists_rep
  obtain ⟨j₁, j₂, h⟩ := W.exists_isVerticalGluing_cylinder_right
  obtain ⟨i₁, i₂, h'⟩ := W.exists_isVerticalGluing_cylinder_left
  exact ⟨⟨W, TwoBordism.cylinder T, W, j₁, j₂, rfl, rfl, rfl, h⟩,
    ⟨TwoBordism.cylinder S, W, W, i₁, i₂, rfl, rfl, rfl, h'⟩⟩

/-- Vertical composition of classes is associative: if `fg` is the vertical composite of `f` and
`g`, and `gh` that of `g` and `h`, then the vertical composites of `fg` and `h` are the vertical
composites of `f` and `gh`. -/
theorem TwoBordism.Class.IsVComp.assoc_iff {m : ℕ} {M N : ClosedOrientedManifold m} {S T U V :
    BordismB M N}
    {f : TwoBordism.Class S T} {g : TwoBordism.Class T U} {h : TwoBordism.Class U V}
    {fg : TwoBordism.Class S U} {gh : TwoBordism.Class T V} {x : TwoBordism.Class S V}
    (hfg : TwoBordism.Class.IsVComp f g fg) (hgh : TwoBordism.Class.IsVComp g h gh) :
    TwoBordism.Class.IsVComp fg h x ↔ TwoBordism.Class.IsVComp f gh x := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₃, rfl⟩ := h.exists_rep
  obtain ⟨X₁₂, X₂₃, Z, i₁, i₂, l₂, l₃, k₁₂, k₃, d, h₁₂, h₂₃, hZ, hZ', -, -⟩ :=
    TwoBordism.exists_isVerticalGluing_assoc W₁ W₂ W₃
  have e₁ : TwoBordism.Class.mk X₁₂ = fg :=
    TwoBordism.Class.IsVComp.unique ⟨W₁, W₂, X₁₂, i₁, i₂, rfl, rfl, rfl, h₁₂⟩ hfg
  have e₂ : TwoBordism.Class.mk X₂₃ = gh :=
    TwoBordism.Class.IsVComp.unique ⟨W₂, W₃, X₂₃, l₂, l₃, rfl, rfl, rfl, h₂₃⟩ hgh
  have left : TwoBordism.Class.IsVComp fg (TwoBordism.Class.mk W₃) (TwoBordism.Class.mk Z) :=
    ⟨X₁₂, W₃, Z, k₁₂, k₃, e₁, rfl, rfl, hZ⟩
  have right : TwoBordism.Class.IsVComp (TwoBordism.Class.mk W₁) gh (TwoBordism.Class.mk Z) :=
    ⟨W₁, X₂₃, Z, _, d, rfl, e₂, rfl, hZ'⟩
  exact ⟨fun hx => TwoBordism.Class.IsVComp.unique left hx ▸ right, fun hx =>
      TwoBordism.Class.IsVComp.unique right hx ▸ left⟩

/-- A horizontal gluing is unique up to equivalence: two horizontal gluings of the same two
bordisms, over the same gluings of their sources and of their targets, are equivalent. -/
theorem TwoBordism.IsHorizontalGluing.equiv {m : ℕ}
    {M N P : ClosedOrientedManifold m} {S T : BordismB M N} {S' T' : BordismB N P}
    {A B : BordismB M P} {W : TwoBordism S T} {W' : TwoBordism S' T'} {X X' : TwoBordism A B}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}
    {k : W.carrier → X'.carrier} {k' : W'.carrier → X'.carrier}
    (h : TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j')
    (h' : TwoBordism.IsHorizontalGluing W W' X' a₁ a₂ b₁ b₂ k k') : X.Equiv X' := by
  obtain ⟨hA, hB, hs, ⟨ε₁, hε₁, hin⟩, ⟨ε₂, hε₂, hout⟩, ⟨ε₃, hε₃, hsrc⟩, ⟨ε₄, hε₄, htgt⟩⟩ := h
  obtain ⟨-, -, hs', ⟨δ₁, hδ₁, hin'⟩, ⟨δ₂, hδ₂, hout'⟩, ⟨δ₃, hδ₃, hsrc'⟩, ⟨δ₄, hδ₄, htgt'⟩⟩ := h'
  obtain ⟨ψ, hψ, h₁, h₂⟩ := IsSeamGluing.exists_diffeomorph hs hs' W.injective_outCollar
  obtain ⟨ε, hε, hle⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧ ε ≤ ε₄ ∧ ε ≤ δ₁ ∧ ε ≤ δ₂ ∧
      ε ≤ δ₃ ∧ ε ≤ δ₄ :=
    ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min (min δ₁ δ₂) (min δ₃ δ₄)),
      lt_min (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄))
        (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈⟩ := hle
  refine ⟨ψ, hψ, ε, hε, ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rintro ⟨t, q⟩ hp
    rcases hA.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [← (hsrc t (hp.trans_le l₃)).1 w, h₁, (hsrc' t (hp.trans_le l₇)).1 w]
    · rw [← (hsrc t (hp.trans_le l₃)).2 w, h₂, (hsrc' t (hp.trans_le l₇)).2 w]
  · rintro ⟨t, q⟩ hp
    rcases hB.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [← (htgt t (hp.trans_le l₄)).1 w, h₁, (htgt' t (hp.trans_le l₈)).1 w]
    · rw [← (htgt t (hp.trans_le l₄)).2 w, h₂, (htgt' t (hp.trans_le l₈)).2 w]
  · rw [← hin p (hp.trans_le l₁), h₁, hin' p (hp.trans_le l₅)]
  · rw [← hout p (hp.trans_le l₂), h₂, hout' p (hp.trans_le l₆)]

/-- A horizontal gluing stays one when its two pieces are replaced by equivalent bordisms. -/
theorem TwoBordism.IsHorizontalGluing.exists_of_equiv {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P} {W V : TwoBordism S T}
    {W' V' : TwoBordism S' T'} {X : TwoBordism A B} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    {k : V.carrier → X.carrier} {k' : V'.carrier → X.carrier}
    (h : TwoBordism.IsHorizontalGluing V V' X a₁ a₂ b₁ b₂ k k') (hW : W.Equiv V)
    (hW' : W'.Equiv V') :
    ∃ (j : W.carrier → X.carrier) (j' : W'.carrier → X.carrier),
      TwoBordism.IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j' := by
  obtain ⟨ψ, hψ, ε, hε, hsrc, htgt, hin, hout⟩ := hW
  obtain ⟨ψ', hψ', ε', hε', hsrc', htgt', hin', hout'⟩ := hW'
  obtain ⟨hA, hB, hs, ⟨ε₁, hε₁, kin⟩, ⟨ε₂, hε₂, kout⟩, ⟨ε₃, hε₃, ksrc⟩, ⟨ε₄, hε₄, ktgt⟩⟩ := h
  refine ⟨k ∘ ψ, k' ∘ ψ', hA, hB, ?_, ⟨min ε ε₁, lt_min hε hε₁, fun p hp => ?_⟩,
    ⟨min ε' ε₂, lt_min hε' hε₂, fun p hp => ?_⟩,
    ⟨min (min ε ε') ε₃, lt_min (lt_min hε hε') hε₃, fun t ht => ⟨fun p => ?_, fun p => ?_⟩⟩,
    ⟨min (min ε ε') ε₄, lt_min (lt_min hε hε') hε₄, fun t ht => ⟨fun p => ?_, fun p => ?_⟩⟩⟩
  · exact IsSeamGluing.comp_of_collar_eq hs ψ ψ' hψ hψ' (lt_min hε hε')
      (fun p hp => hout p (hp.trans_le (min_le_left _ _)))
      (fun p hp => hin' p (hp.trans_le (min_le_right _ _)))
  · rw [Function.comp_apply, hin p (hp.trans_le (min_le_left _ _)),
      kin p (hp.trans_le (min_le_right _ _))]
  · rw [Function.comp_apply, hout' p (hp.trans_le (min_le_left _ _)),
      kout p (hp.trans_le (min_le_right _ _))]
  · rw [Function.comp_apply,
      hsrc (t, p) (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      (ksrc t (ht.trans_le (min_le_right _ _))).1 p]
  · rw [Function.comp_apply,
      hsrc' (t, p) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
      (ksrc t (ht.trans_le (min_le_right _ _))).2 p]
  · rw [Function.comp_apply,
      htgt (t, p) (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      (ktgt t (ht.trans_le (min_le_right _ _))).1 p]
  · rw [Function.comp_apply,
      htgt' (t, p) (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
      (ktgt t (ht.trans_le (min_le_right _ _))).2 p]

/-- Horizontal composition of classes is single-valued: over given gluings of the sources and
of the targets, two horizontal composites of the same two classes are equal. -/
theorem TwoBordism.Class.IsHComp.unique {m : ℕ} {M N P : ClosedOrientedManifold m} {S T : BordismB M
    N}
    {S' T' : BordismB N P} {A B : BordismB M P} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    {f : TwoBordism.Class S T} {g : TwoBordism.Class S' T'} {c c' : TwoBordism.Class A B}
    (h : TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ f g c)
    (h' : TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ f g c') : c = c' := by
  obtain ⟨W, W', X, j, j', rfl, rfl, rfl, hX⟩ := h
  obtain ⟨V, V', X', k, k', hV, hV', rfl, hX'⟩ := h'
  obtain ⟨l, l', hl⟩ := TwoBordism.IsHorizontalGluing.exists_of_equiv hX'
    (TwoBordism.Class.mk_eq_mk_iff.1 hV.symm) (TwoBordism.Class.mk_eq_mk_iff.1 hV'.symm)
  exact TwoBordism.Class.mk_eq_mk_iff.2 (TwoBordism.IsHorizontalGluing.equiv hX hl)

/-- The mapping cylinder of a diffeomorphism `Ψ` from a gluing `A` of `S` and `S'` to a gluing
`B` of `T` and `T'`, which is `ψ` on `S` and `ψ'` on `S'`, is a horizontal gluing of the mapping
cylinders of `ψ` and of `ψ'`. -/
theorem TwoBordism.isHorizontalGluing_mappingCylinder {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hψ : S.orientation.Preserves T.orientation ψ)
    (hψin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hψout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p)
    (ψ' : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hψ' : S'.orientation.Preserves T'.orientation ψ')
    (hψin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ' (S'.inCollar p) = T'.inCollar p)
    (hψout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      ψ' (S'.outCollar p) = T'.outCollar p)
    (Ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier)
    (hΨ : A.orientation.Preserves B.orientation Ψ)
    (hΨin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      Ψ (A.inCollar p) = B.inCollar p)
    (hΨout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      Ψ (A.outCollar p) = B.outCollar p)
    (h₁ : ∀ p : S.carrier, Ψ (a₁ p) = b₁ (ψ p)) (h₂ : ∀ p : S'.carrier, Ψ (a₂ p) = b₂ (ψ' p)) :
    TwoBordism.IsHorizontalGluing (TwoBordism.mappingCylinder ψ hψ hψin hψout)
      (TwoBordism.mappingCylinder ψ' hψ' hψin' hψout') (TwoBordism.mappingCylinder Ψ hΨ hΨin hΨout)
      a₁ a₂ b₁ b₂ (Prod.map id a₁) (Prod.map id a₂) := by
  have h := hA
  have e₁ : ∀ p : T.carrier, Ψ.symm (b₁ p) = a₁ (ψ.symm p) := fun p => by
    rw [← ψ.apply_symm_apply p, ← h₁, Ψ.symm_apply_apply, ψ.apply_symm_apply]
  have e₂ : ∀ p : T'.carrier, Ψ.symm (b₂ p) = a₂ (ψ'.symm p) := fun p => by
    rw [← ψ'.apply_symm_apply p, ← h₂, Ψ.symm_apply_apply, ψ'.apply_symm_apply]
  exact ⟨hA, hB,
    ⟨⟨continuous_id.prodMap h.continuous_left, continuous_id.prodMap h.continuous_right⟩,
      ⟨injective_id.prodMap h.injective_left, injective_id.prodMap h.injective_right⟩,
      ⟨h.range_prodMap_union, h.prodMap_eq_prodMap_iff⟩,
      fun q hq => ⟨h.isLocalDiffeomorphAt_prodMap_left q hq, h.preservesAt_prodMap_left q hq⟩,
      fun q hq => ⟨h.isLocalDiffeomorphAt_prodMap_right q hq, h.preservesAt_prodMap_right q hq⟩,
      h.isLocalDiffeomorphAt_cylinder_bicollar,
      TwoBordism.isFaceCollar_outCollar _, TwoBordism.isFaceCollar_inCollar _⟩,
    h.exists_cylinder_inCollar, h.exists_cylinder_outCollar,
    ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩,
    ⟨1, one_pos, fun t _ => ⟨fun p => congrArg (fun z => cylinderOutCollar A.carrier (t, z))
      (e₁ p).symm, fun p => congrArg (fun z => cylinderOutCollar A.carrier (t, z)) (e₂ p).symm⟩⟩⟩

/-- The class of the mapping cylinder of a diffeomorphism `Ψ` from a gluing of `S` and `S'` to
a gluing of `T` and `T'`, which is `ψ` on `S` and `ψ'` on `S'`, is a horizontal composite of the
classes of the mapping cylinders of `ψ` and of `ψ'`. -/
theorem TwoBordism.Class.isHComp_mk_mappingCylinder {m : ℕ} {M N P : ClosedOrientedManifold m}
    {S T : BordismB M N} {S' T' : BordismB N P} {A B : BordismB M P}
    {a₁ : S.carrier → A.carrier} {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier}
    {b₂ : T'.carrier → B.carrier} (hA : IsGluing S S' A a₁ a₂) (hB : IsGluing T T' B b₁ b₂)
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hψ : S.orientation.Preserves T.orientation ψ)
    (hψin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hψout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p)
    (ψ' : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hψ' : S'.orientation.Preserves T'.orientation ψ')
    (hψin' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ' (S'.inCollar p) = T'.inCollar p)
    (hψout' : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      ψ' (S'.outCollar p) = T'.outCollar p)
    (Ψ : A.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ B.carrier)
    (hΨ : A.orientation.Preserves B.orientation Ψ)
    (hΨin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      Ψ (A.inCollar p) = B.inCollar p)
    (hΨout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × P.carrier, p.1.1 0 < ε →
      Ψ (A.outCollar p) = B.outCollar p)
    (h₁ : ∀ p : S.carrier, Ψ (a₁ p) = b₁ (ψ p)) (h₂ : ∀ p : S'.carrier, Ψ (a₂ p) = b₂ (ψ' p)) :
    TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ hψ hψin hψout))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder ψ' hψ' hψin' hψout'))
      (TwoBordism.Class.mk (TwoBordism.mappingCylinder Ψ hΨ hΨin hΨout)) :=
  ⟨_, _, _, _, _, rfl, rfl, rfl,
    TwoBordism.isHorizontalGluing_mappingCylinder hA hB ψ hψ hψin hψout ψ' hψ' hψin' hψout' Ψ hΨ
        hΨin hΨout
      h₁ h₂⟩

/-- The interchange law: if `x₁` is the horizontal composite of `f` and `f'`, `x₂` that of `g`
and `g'`, `y` the vertical composite of `f` and `g`, and `y'` that of `f'` and `g'`, then the
vertical composites of `x₁` and `x₂` are the horizontal composites of `y` and `y'`. -/
theorem TwoBordism.Class.IsHComp.interchange_iff {m : ℕ} {M N P : ClosedOrientedManifold m} {S T U :
    BordismB M N}
    {S' T' U' : BordismB N P} {A B C : BordismB M P} {a₁ : S.carrier → A.carrier}
    {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
    {c₁ : U.carrier → C.carrier} {c₂ : U'.carrier → C.carrier} {f : TwoBordism.Class S T}
    {g : TwoBordism.Class T U} {f' : TwoBordism.Class S' T'} {g' : TwoBordism.Class T' U'}
    {x₁ : TwoBordism.Class A B} {x₂ : TwoBordism.Class B C} {y : TwoBordism.Class S U}
    {y' : TwoBordism.Class S' U'} {z : TwoBordism.Class A C}
    (hx₁ : TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ f f' x₁)
    (hx₂ : TwoBordism.Class.IsHComp b₁ b₂ c₁ c₂ g g' x₂)
    (hy : TwoBordism.Class.IsVComp f g y) (hy' : TwoBordism.Class.IsVComp f' g' y') :
    TwoBordism.Class.IsVComp x₁ x₂ z ↔ TwoBordism.Class.IsHComp a₁ a₂ c₁ c₂ y y' z := by
  obtain ⟨W₁, W₁', X₁, h₁, h₁', rfl, rfl, rfl, hX₁⟩ := hx₁
  obtain ⟨W₂, W₂', X₂, h₂, h₂', rfl, rfl, rfl, hX₂⟩ := hx₂
  obtain ⟨Y, Y', Z, v₁, v₂, v₁', v₂', z₁, z₂, e, e', hY, hY', hZ, hH⟩ :=
    hX₁.exists_interchange hX₂
  have e₁ : TwoBordism.Class.mk Y = y :=
    TwoBordism.Class.IsVComp.unique ⟨W₁, W₂, Y, v₁, v₂, rfl, rfl, rfl, hY⟩ hy
  have e₂ : TwoBordism.Class.mk Y' = y' :=
    TwoBordism.Class.IsVComp.unique ⟨W₁', W₂', Y', v₁', v₂', rfl, rfl, rfl, hY'⟩ hy'
  have left : TwoBordism.Class.IsVComp (TwoBordism.Class.mk X₁) (TwoBordism.Class.mk X₂)
      (TwoBordism.Class.mk Z) := ⟨X₁, X₂, Z, z₁, z₂, rfl, rfl, rfl, hZ⟩
  have right : TwoBordism.Class.IsHComp a₁ a₂ c₁ c₂ y y' (TwoBordism.Class.mk Z) :=
    ⟨Y, Y', Z, e, e', e₁, e₂, rfl, hH⟩
  exact ⟨fun hz => TwoBordism.Class.IsVComp.unique left hz ▸ right, fun hz =>
      TwoBordism.Class.IsHComp.unique right hz ▸ left⟩

/-- Horizontal composition of classes is associative, for the presentations of the composite
bordisms as gluings of three bordisms: if `fg` is the horizontal composite of `f` and `g`, and
`gk` that of `g` and `k`, then every horizontal composite of `fg` and `k` is a horizontal
composite of `f` and `gk`, over the gluings of three bordisms bracketed to the right, in which
the second piece is included by the map which is the old inclusion on the middle bordism and on
the last one. -/
theorem TwoBordism.Class.IsHComp.assoc {m : ℕ} {M N P Q : ClosedOrientedManifold m} {S₁ T₁ :
    BordismB M N}
    {S₂ T₂ : BordismB N P} {S₃ T₃ : BordismB P Q} {A₁₂ B₁₂ : BordismB M P}
    {A₂₃ B₂₃ : BordismB N Q} {A B : BordismB M Q} {a₁ : S₁.carrier → A₁₂.carrier}
    {a₂ : S₂.carrier → A₁₂.carrier} {b₁ : T₁.carrier → B₁₂.carrier}
    {b₂ : T₂.carrier → B₁₂.carrier} {a₂' : S₂.carrier → A₂₃.carrier}
    {a₃' : S₃.carrier → A₂₃.carrier} {b₂' : T₂.carrier → B₂₃.carrier}
    {b₃' : T₃.carrier → B₂₃.carrier} {α₁₂ : A₁₂.carrier → A.carrier}
    {α₃ : S₃.carrier → A.carrier} {β₁₂ : B₁₂.carrier → B.carrier} {β₃ : T₃.carrier → B.carrier}
    {f : TwoBordism.Class S₁ T₁} {g : TwoBordism.Class S₂ T₂} {k : TwoBordism.Class S₃ T₃}
    {fg : TwoBordism.Class A₁₂ B₁₂} {gk : TwoBordism.Class A₂₃ B₂₃} {z : TwoBordism.Class A B}
    (hA : IsGluing S₂ S₃ A₂₃ a₂' a₃') (hB : IsGluing T₂ T₃ B₂₃ b₂' b₃')
    (hfg : TwoBordism.Class.IsHComp a₁ a₂ b₁ b₂ f g fg)
    (hgk : TwoBordism.Class.IsHComp a₂' a₃' b₂' b₃' g k gk)
    (hz : TwoBordism.Class.IsHComp α₁₂ α₃ β₁₂ β₃ fg k z) :
    TwoBordism.Class.IsHComp (α₁₂ ∘ a₁) (hA.desc (α₁₂ ∘ a₂) α₃) (β₁₂ ∘ b₁)
      (hB.desc (β₁₂ ∘ b₂) β₃) f gk z := by
  obtain ⟨W₁, W₂, X₁₂, i₁, i₂, rfl, rfl, rfl, h₁₂⟩ := hfg
  obtain ⟨V₂, W₃, X₂₃, l₂, l₃, hV₂, rfl, rfl, h₂₃⟩ := hgk
  obtain ⟨V₁₂, V₃, Z, k₁₂, k₃, hV₁₂, hV₃, rfl, hZ⟩ := hz
  obtain ⟨l₂', l₃', h₂₃'⟩ := TwoBordism.IsHorizontalGluing.exists_of_equiv h₂₃
    (TwoBordism.Class.mk_eq_mk_iff.1 hV₂.symm) (TwoBordism.Equiv.refl W₃)
  obtain ⟨k₁₂', k₃', hZ'⟩ := TwoBordism.IsHorizontalGluing.exists_of_equiv hZ
    (TwoBordism.Class.mk_eq_mk_iff.1 hV₁₂.symm) (TwoBordism.Class.mk_eq_mk_iff.1 hV₃.symm)
  obtain ⟨d, -, -, hd⟩ := h₁₂.exists_assoc h₂₃' hZ'
  exact ⟨W₁, X₂₃, Z, _, d, rfl, rfl, rfl, hd⟩

end BordismB
