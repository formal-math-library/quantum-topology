/-
Near a side, the collar of the side meets the collar of a face of the first kind only along the
collar of the end of that face.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoSideTwist

/-!
# The collars of adjacent faces meet only near the corners

A bordism `W` between bordisms `S` and `T` from `M` to `N` has collars of its four faces.  The
faces themselves meet only at the corners (`Canon.Lemmas.Bordism.Unoriented.TwoFaces`).  This
file shows the same for thin parts of the collars: if a point `W.inCollar (t, c)` of the collar
of the side over `M` is the point `W.targetCollar (s, q)` of the collar of the target, with `s`
and `t` small, then `c` is the point over some `x` of the collar of the end `{1} × M` of the
cylinder, at coordinate `s`, and `q` is the point over `x` of the collar of the end of `T`, at
coordinate `t`; likewise for the source and for the side over `N`.

## Main results

* `Unoriented.BordismB.exists_of_collar_eq_collar`: the topological argument, by compactness.
* `Unoriented.BordismB.TwoBordism.exists_of_inCollar_eq_targetCollar`,
  `exists_of_outCollar_eq_targetCollar`, `exists_of_inCollar_eq_sourceCollar`,
  `exists_of_outCollar_eq_sourceCollar`: the four cases.
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace Unoriented

noncomputable section

namespace BordismB

/-- Let `f` be an injective collar over a compact space `Y` and `h` a collar over a compact space
`A`, in a Hausdorff space.  Suppose that they fit together near a corner, `f (s, i (t, x)) =
h (t, o (s, x))` for small `s` and `t`, where `o` is an open map into `A`, and that, for small
`t`, a point `h (t, c)` lies on the bottom of `f` only at the corner: `h (t, c) = f (0, q)` only
if `c = o (0, x)` and `q = i (t, x)` for some `x`.  Then for small `s` and `t` the collars meet
only near the corner: `h (t, c) = f (s, q)` only if `c = o (s, x)` and `q = i (t, x)` for some
`x`. -/
theorem exists_of_collar_eq_collar {X Y A D : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace D] {f : EuclideanHalfSpace 1 × Y → X} (hf : Continuous f)
    (hfinj : Injective f) {h : EuclideanHalfSpace 1 × A → X} (hh : Continuous h)
    {o : EuclideanHalfSpace 1 × D → A} (ho : IsOpenMap o) {i : EuclideanHalfSpace 1 × D → Y}
    {a : ℝ} (ha : 0 < a)
    (hcorner : ∀ (s t : EuclideanHalfSpace 1) (x : D), s.1 0 < a → t.1 0 < a →
      f (s, i (t, x)) = h (t, o (s, x)))
    (hface : ∀ (t : EuclideanHalfSpace 1) (c : A) (q : Y), t.1 0 < a →
      h (t, c) = f (halfLineMk 0, q) → ∃ x : D, c = o (halfLineMk 0, x) ∧ q = i (t, x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (c : A) (q : Y), s.1 0 < δ → t.1 0 < δ →
      h (t, c) = f (s, q) → ∃ x : D, c = o (s, x) ∧ q = i (t, x) := by
  -- the points of `A` away from the image of the thin part of `o`
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × D | halfLineCoord p.1 < a / 2} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hKa : IsClosed (o '' {p : EuclideanHalfSpace 1 × D | halfLineCoord p.1 < a / 2})ᶜ :=
    (ho _ hopen).isClosed_compl
  -- their collar of height `a / 2` is compact, hence closed
  have hK : IsClosed (h '' ({t : EuclideanHalfSpace 1 | halfLineCoord t ≤ a / 2} ×ˢ
      (o '' {p : EuclideanHalfSpace 1 × D | halfLineCoord p.1 < a / 2})ᶜ)) :=
    (((isCompact_halfLineCoord_le (a / 2)).prod hKa.isCompact).image hh).isClosed
  have h0 : ∀ q : Y, f (halfLineMk 0, q) ∉ h '' ({t : EuclideanHalfSpace 1 |
      halfLineCoord t ≤ a / 2} ×ˢ
      (o '' {p : EuclideanHalfSpace 1 × D | halfLineCoord p.1 < a / 2})ᶜ) := by
    rintro q ⟨⟨t, c⟩, ⟨ht, hc⟩, he⟩
    have ht' : t.1 0 < a := lt_of_le_of_lt (show halfLineCoord t ≤ a / 2 from ht) (by linarith)
    obtain ⟨x, rfl, -⟩ := hface t c q ht' he
    refine hc ⟨(halfLineMk 0, x), ?_, rfl⟩
    show halfLineCoord (halfLineMk 0) < a / 2
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    linarith
  obtain ⟨δ', hδ', hmiss⟩ := exists_forall_coord_lt_notMem hf hK h0
  refine ⟨min δ' (a / 2), lt_min hδ' (by linarith), fun s t c q hs ht he => ?_⟩
  have hs' : s.1 0 < δ' := lt_of_lt_of_le hs (min_le_left _ _)
  have ht' : t.1 0 < a / 2 := lt_of_lt_of_le ht (min_le_right _ _)
  have hc : c ∈ o '' {p : EuclideanHalfSpace 1 × D | halfLineCoord p.1 < a / 2} := by
    by_contra hc
    exact hmiss (s, q) hs' ⟨(t, c), ⟨le_of_lt ht', hc⟩, he⟩
  obtain ⟨⟨s', x⟩, hs'', rfl⟩ := hc
  have hs''' : s'.1 0 < a := lt_trans (show halfLineCoord s' < a / 2 from hs'') (by linarith)
  rw [← hcorner s' t x hs''' (by linarith)] at he
  obtain ⟨h1, h2⟩ := Prod.mk.inj (hfinj he)
  exact ⟨x, by rw [h1], h2.symm⟩

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T : BordismB M N} (W : TwoBordism S T)

/-- Near the side over `M`, the collar of that side meets the thin part of the collar of the
target only along the collar of the end of the target: if `W.inCollar (t, c)` is the point
`W.targetCollar (s, q)`, with `s` and `t` small, then `c` is the point over some `x` of the
collar of the end `{1} × M` of the cylinder, at coordinate `s`, and `q = T.inCollar (t, x)`. -/
theorem exists_of_inCollar_eq_targetCollar :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (c : (BordismB.cylinder M).carrier)
        (q : T.carrier),
      s.1 0 < δ → t.1 0 < δ → W.inCollar (t, c) = W.targetCollar (s, q) →
      ∃ x : M.carrier, c = (BordismB.cylinder M).outCollar (s, x) ∧ q = T.inCollar (t, x) := by
  obtain ⟨a₁, ha₁, h₁⟩ := W.exists_targetCollar_inCollar
  obtain ⟨a₂, ha₂, h₂⟩ := W.exists_of_inCollar_eq_targetCollar_zero
  exact exists_of_collar_eq_collar W.continuous_targetCollar W.injective_targetCollar
    W.continuous_inCollar (BordismB.cylinder M).isLocalDiffeomorph_outCollar.isOpenMap
    (lt_min ha₁ ha₂)
    (fun s t x hs ht => h₁ s t x (lt_of_lt_of_le hs (min_le_left _ _))
      (lt_of_lt_of_le ht (min_le_left _ _)))
    (fun t c q ht he => h₂ t c q (lt_of_lt_of_le ht (min_le_right _ _)) he)

/-- Near the side over `N`, the collar of that side meets the thin part of the collar of the
target only along the collar of the end of the target: if `W.outCollar (t, c)` is the point
`W.targetCollar (s, q)`, with `s` and `t` small, then `c` is the point over some `y` of the
collar of the end `{1} × N` of the cylinder, at coordinate `s`, and `q = T.outCollar (t, y)`. -/
theorem exists_of_outCollar_eq_targetCollar :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (c : (BordismB.cylinder N).carrier)
        (q : T.carrier),
      s.1 0 < δ → t.1 0 < δ → W.outCollar (t, c) = W.targetCollar (s, q) →
      ∃ y : N.carrier, c = (BordismB.cylinder N).outCollar (s, y) ∧ q = T.outCollar (t, y) := by
  obtain ⟨a₁, ha₁, h₁⟩ := W.exists_targetCollar_outCollar
  obtain ⟨a₂, ha₂, h₂⟩ := W.exists_of_outCollar_eq_targetCollar_zero
  exact exists_of_collar_eq_collar W.continuous_targetCollar W.injective_targetCollar
    W.continuous_outCollar (BordismB.cylinder N).isLocalDiffeomorph_outCollar.isOpenMap
    (lt_min ha₁ ha₂)
    (fun s t y hs ht => h₁ s t y (lt_of_lt_of_le hs (min_le_left _ _))
      (lt_of_lt_of_le ht (min_le_left _ _)))
    (fun t c q ht he => h₂ t c q (lt_of_lt_of_le ht (min_le_right _ _)) he)

/-- Near the side over `M`, the collar of that side meets the thin part of the collar of the
source only along the collar of the end of the source: if `W.inCollar (t, c)` is the point
`W.sourceCollar (s, p)`, with `s` and `t` small, then `c` is the point over some `x` of the
collar of the end `{0} × M` of the cylinder, at coordinate `s`, and `p = S.inCollar (t, x)`. -/
theorem exists_of_inCollar_eq_sourceCollar :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (c : (BordismB.cylinder M).carrier)
        (p : S.carrier),
      s.1 0 < δ → t.1 0 < δ → W.inCollar (t, c) = W.sourceCollar (s, p) →
      ∃ x : M.carrier, c = (BordismB.cylinder M).inCollar (s, x) ∧ p = S.inCollar (t, x) := by
  obtain ⟨a₁, ha₁, h₁⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨a₂, ha₂, h₂⟩ := W.exists_of_inCollar_eq_sourceCollar_zero
  exact exists_of_collar_eq_collar W.continuous_sourceCollar W.injective_sourceCollar
    W.continuous_inCollar (BordismB.cylinder M).isLocalDiffeomorph_inCollar.isOpenMap
    (lt_min ha₁ ha₂)
    (fun s t x hs ht => h₁ s t x (lt_of_lt_of_le hs (min_le_left _ _))
      (lt_of_lt_of_le ht (min_le_left _ _)))
    (fun t c p ht he => h₂ t c p (lt_of_lt_of_le ht (min_le_right _ _)) he)

/-- Near the side over `N`, the collar of that side meets the thin part of the collar of the
source only along the collar of the end of the source: if `W.outCollar (t, c)` is the point
`W.sourceCollar (s, p)`, with `s` and `t` small, then `c` is the point over some `y` of the
collar of the end `{0} × N` of the cylinder, at coordinate `s`, and `p = S.outCollar (t, y)`. -/
theorem exists_of_outCollar_eq_sourceCollar :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : EuclideanHalfSpace 1) (c : (BordismB.cylinder N).carrier)
        (p : S.carrier),
      s.1 0 < δ → t.1 0 < δ → W.outCollar (t, c) = W.sourceCollar (s, p) →
      ∃ y : N.carrier, c = (BordismB.cylinder N).inCollar (s, y) ∧ p = S.outCollar (t, y) := by
  obtain ⟨a₁, ha₁, h₁⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨a₂, ha₂, h₂⟩ := W.exists_of_outCollar_eq_sourceCollar_zero
  exact exists_of_collar_eq_collar W.continuous_sourceCollar W.injective_sourceCollar
    W.continuous_outCollar (BordismB.cylinder N).isLocalDiffeomorph_inCollar.isOpenMap
    (lt_min ha₁ ha₂)
    (fun s t y hs ht => h₁ s t y (lt_of_lt_of_le hs (min_le_left _ _))
      (lt_of_lt_of_le ht (min_le_left _ _)))
    (fun t c p ht he => h₂ t c p (lt_of_lt_of_le ht (min_le_right _ _)) he)

end TwoBordism

end BordismB

end

end Unoriented
