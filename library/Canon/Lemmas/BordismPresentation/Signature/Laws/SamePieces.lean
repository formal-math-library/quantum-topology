/-
Two horizontal gluings of the same pieces.
-/
import Canon.Lemmas.Bordism.PieceCollar
import Canon.Lemmas.BordismPresentation.Signature.Laws.HorizontalAssoc

/-!
# Horizontal gluings of the same pieces

Two representatives made of the same two pieces glued along their middle sides, possibly between
different gluings of the ends, have bordisms which differ by a diffeomorphism matching the
pieces, and bounding 4-manifolds which differ by a map over it which transports the weights.

## Main results

* `BordismB.CSig.IsPieceGluing.comp_piece`.
* `BordismPresentation.Signature.exists_transports_of_pieces`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismB.CSig

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F F' : Type} [TopologicalSpace F] [ChartedSpace H' F] [TopologicalSpace F']
  [ChartedSpace H' F'] {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [ChartedSpace H A] [ChartedSpace H B] [ChartedSpace H X]
  [IsManifold I 1 A] [IsManifold I 1 B] [IsManifold I 1 X]
  {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {oX : Manifold.Orientation I X}
  {j₁ : A → X} {j₂ : B → X}

/-- A gluing along a piece is one along any piece diffeomorphic to it. -/
theorem IsPieceGluing.comp_piece
    (h : IsPieceGluing I J c₁ c₂ oA oB oX j₁ j₂) (e : F' ≃ₘ^∞⟮J, J⟯ F) :
    IsPieceGluing I J (c₁ ∘ Prod.map id e) (c₂ ∘ Prod.map id e) oA oB oX j₁ j₂ := by
  obtain ⟨hc, hi, ⟨hr, he⟩, hl₁, hl₂, hb, hcol₁, hcol₂⟩ := h
  have himg : ∀ {Y : Type} (c : EuclideanHalfSpace 1 × F → Y),
      (c ∘ Prod.map id e) '' {p | p.1.1 0 = 0} = c '' {p | p.1.1 0 = 0} := fun c => by
    refine subset_antisymm (image_subset_iff.2 fun p hp => ⟨_, hp, rfl⟩) ?_
    rintro _ ⟨⟨t, y⟩, ht, rfl⟩
    exact ⟨(t, e.symm y), ht, by simp [Prod.map]⟩
  refine ⟨hc, hi, ⟨hr, fun a b => (he a b).trans ?_⟩, himg c₁ ▸ hl₁, himg c₂ ▸ hl₂,
    fun y hy => ?_, hcol₁.comp_prodMap e, hcol₂.comp_prodMap e⟩
  · exact ⟨fun ⟨y, ha, hb⟩ => ⟨e.symm y, by simpa [Prod.map] using ha,
      by simpa [Prod.map] using hb⟩, fun ⟨y, ha, hb⟩ => ⟨e y, ha, hb⟩⟩
  · have hy' : e y ∉ J.boundary F := fun hm => hy (by
      rwa [← (Diffeomorph.isLocalDiffeomorph e).preimage_boundary (by simp), mem_preimage])
    have hfun : seamBicollar (c₁ ∘ Prod.map id e) (c₂ ∘ Prod.map id e) j₁ j₂ =
        seamBicollar c₁ c₂ j₁ j₂ ∘ (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr e :=
      funext fun _ => rfl
    rw [hfun]
    exact (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr e).isLocalDiffeomorph (0, y)).comp _ _
      (hb _ hy')

end BordismB.CSig

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

section Manifolds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A B L R : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace L]
  [TopologicalSpace R] [ChartedSpace H A] [ChartedSpace H B] [ChartedSpace H L]
  [ChartedSpace H R] [IsManifold I 1 A] [IsManifold I 1 B] [IsManifold I 1 L] [IsManifold I 1 R]
  {cA : EuclideanHalfSpace 1 × F → A} {cB : EuclideanHalfSpace 1 × F → B}
  {oA : Manifold.Orientation I A} {oB : Manifold.Orientation I B} {oL : Manifold.Orientation I L}
  {oR : Manifold.Orientation I R} {d₁ : A → L} {d₂ : B → L} {d₁' : A → R} {d₂' : B → R}

/-- Two gluings of the same compact manifolds along the same piece differ by a homeomorphism
which matches them and is an orientation preserving local diffeomorphism on a dense set. -/
theorem exists_homeomorph_of_isPieceGluing [CompactSpace A] [CompactSpace B] [T2Space L]
    [T2Space R] (hL : IsPieceGluing I J cA cB oA oB oL d₁ d₂)
    (hR : IsPieceGluing I J cA cB oA oB oR d₁' d₂')
    (hA₀ : ∀ y, cA (Manifold.halfLineMk 0, y) ∈ I.boundary A)
    (hB₀ : ∀ y, cB (Manifold.halfLineMk 0, y) ∈ I.boundary B) :
    ∃ Φ : L ≃ₜ R, (∀ a, Φ (d₁ a) = d₁' a) ∧ (∀ b, Φ (d₂ b) = d₂' b) ∧
      ∃ D : Set L, Dense D ∧
        ∀ x ∈ D, IsLocalDiffeomorphAt I I ∞ Φ x ∧ oL.PreservesAt oR Φ x := by
  obtain ⟨hc, hi, ⟨hcov, hiff⟩, hl₁, hl₂, -⟩ := hL
  obtain ⟨hc', hi', ⟨hcov', hiff'⟩, hl₁', hl₂', -⟩ := hR
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_apply_eq_iff (hc.1.sumElim hc.2) (hc'.1.sumElim hc'.2)
    (range_eq_univ.1 ((Sum.elim_range d₁ d₂).trans hcov))
    (range_eq_univ.1 ((Sum.elim_range d₁' d₂').trans hcov')) fun u v => by
      rcases u with a | b <;> rcases v with a' | b' <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [hi.1.eq_iff.trans hi'.1.eq_iff.symm, (hiff _ _).trans (hiff' _ _).symm,
        eq_comm.trans (((hiff _ _).trans (hiff' _ _).symm).trans eq_comm),
        hi.2.eq_iff.trans hi'.2.eq_iff.symm]
  refine ⟨Φ, fun a => hΦ (.inl a), fun b => hΦ (.inr b),
    d₁ '' I.interior A ∪ d₂ '' I.interior B, fun x => ?_, ?_⟩
  · rcases hcov.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact closure_mono subset_union_left
        (image_closure_subset_closure_image hc.1 ⟨a, I.dense_interior a, rfl⟩)
    · exact closure_mono subset_union_right
        (image_closure_subset_closure_image hc.2 ⟨b, I.dense_interior b, rfl⟩)
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
  · exact matched_of_comp (fun a => hΦ (.inl a)) (hl₁ a (notMem_zero_of_interior hA₀ ha))
      (hl₁' a (notMem_zero_of_interior hA₀ ha))
  · exact matched_of_comp (fun b => hΦ (.inr b)) (hl₂ b (notMem_zero_of_interior hB₀ hb))
      (hl₂' b (notMem_zero_of_interior hB₀ hb))

end Manifolds

variable {A B C : Obj} {f f' : Hom A B} {g g' : Hom B C} {h h' q q' : Hom A C}
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {p₁ : f.bordism.carrier → q.bordism.carrier} {p₂ : g.bordism.carrier → q.bordism.carrier}
  {r₁ : f'.bordism.carrier → q'.bordism.carrier} {r₂ : g'.bordism.carrier → q'.bordism.carrier}
  {k₁ : f.bounding.carrier → q.bounding.carrier} {k₂ : g.bounding.carrier → q.bounding.carrier}
  {l₁ : f'.bounding.carrier → q'.bounding.carrier}
  {l₂ : g'.bounding.carrier → q'.bounding.carrier}
  {x : TwoHom f f'} {y : TwoHom g g'} {z : TwoHom h h'} {w : TwoHom q q'}
  {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
  {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier}
  {s : x.bordism.carrier → w.bordism.carrier} {s' : y.bordism.carrier → w.bordism.carrier}
  {t : x.bounding.carrier → w.bounding.carrier} {t' : y.bounding.carrier → w.bounding.carrier}

/-- **A representative made of two pieces and a horizontal gluing of them** differ by a
diffeomorphism of bordisms, which carries the collar over a point of an end to the collar over
the corresponding point, and by a map of bounding 4-manifolds which transports the weights. -/
theorem exists_transports_of_pieces
    (hX : TwoBordism.IsHorizontalGluing x.bordism y.bordism z.bordism a₁ a₂ b₁ b₂ j j')
    (hp : IsPieceGluing ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1))))
      ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.collarOut y.collarIn x.bounding.orientation
      y.bounding.orientation z.bounding.orientation i i')
    (hj : ∀ p, z.boundaryIncl (z.inclBordism (j p)) = i (x.boundaryIncl (x.inclBordism p)))
    (hj' : ∀ p, z.boundaryIncl (z.inclBordism (j' p)) = i' (y.boundaryIncl (y.inclBordism p)))
    (hrange : range z.boundaryIncl = i '' (range (x.boundaryIncl ∘ x.inclIn) ∪ endFaces x) ∪
      i' '' (endFaces y ∪ range (y.boundaryIncl ∘ y.inclOut)))
    (hw : IsCollaredHGluing p₁ p₂ r₁ r₂ k₁ k₂ l₁ l₂ x y w s s' t t') :
    ∃ (ψ : z.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
        w.bordism.carrier) (Φ : z.bounding.carrier → w.bounding.carrier) (ε : ℝ),
      z.bordism.orientation.Preserves w.bordism.orientation ψ ∧ Transports z w ψ Φ ∧ 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
        ψ (z.bordism.inCollar p) = w.bordism.inCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder C.manifold).carrier, p.1.1 0 < ε →
        ψ (z.bordism.outCollar p) = w.bordism.outCollar p) ∧
      (∀ α : h.bordism.carrier → q.bordism.carrier, (∀ v, α (a₁ v) = p₁ v) →
        (∀ v, α (a₂ v) = p₂ v) → ∀ p : EuclideanHalfSpace 1 × h.bordism.carrier, p.1.1 0 < ε →
          ψ (z.bordism.sourceCollar p) = w.bordism.sourceCollar (p.1, α p.2)) ∧
      ∀ β : h'.bordism.carrier → q'.bordism.carrier, (∀ v, β (b₁ v) = r₁ v) →
        (∀ v, β (b₂ v) = r₂ v) → ∀ p : EuclideanHalfSpace 1 × h'.bordism.carrier, p.1.1 0 < ε →
          ψ (z.bordism.targetCollar p) = w.bordism.targetCollar (p.1, β p.2) := by
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := IsSeamGluing.exists_diffeomorph hX.2.2.1 hw.bordism.2.2.1
    x.bordism.injective_outCollar
  obtain ⟨Φ, e₁, e₂, D, hD, hΦ⟩ := exists_homeomorph_of_isPieceGluing hp hw.bounding
    (fun p => by rw [boundary_eq_range]; exact ⟨_, rfl⟩)
    (fun p => by rw [boundary_eq_range]; exact ⟨_, rfl⟩)
  have hΦr : Φ '' range z.boundaryIncl = range w.boundaryIncl := by
    rw [hrange, hw.range_boundaryIncl]
    simp only [image_union, image_image, e₁, e₂]
  have hjΦ : ∀ p, w.boundaryIncl (w.inclBordism (ψ p)) = Φ (z.boundaryIncl (z.inclBordism p)) := by
    intro p
    rcases hX.2.2.1.2.2.1.1.ge (mem_univ p) with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [hψ₁, hw.bordism_left, hj, e₁]
    · rw [hψ₂, hw.bordism_right, hj', e₂]
  obtain ⟨hH, hH', -, ⟨η₁, hη₁, zin⟩, ⟨η₂, hη₂, zout⟩, ⟨η₃, hη₃, zs⟩, η₄, hη₄, zt⟩ := hX
  obtain ⟨-, -, -, ⟨η₅, hη₅, win⟩, ⟨η₆, hη₆, wout⟩, ⟨η₇, hη₇, ws⟩, η₈, hη₈, wt⟩ := hw.bordism
  obtain ⟨ε, hε, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ η₁ ∧ ε ≤ η₂ ∧ ε ≤ η₃ ∧
      ε ≤ η₄ ∧ ε ≤ η₅ ∧ ε ≤ η₆ ∧ ε ≤ η₇ ∧ ε ≤ η₈ := by
    refine ⟨min (min (min η₁ η₂) (min η₃ η₄)) (min (min η₅ η₆) (min η₇ η₈)), ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨⟨⟨hη₁, hη₂⟩, hη₃, hη₄⟩, ⟨hη₅, hη₆⟩, hη₇, hη₈⟩
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨ψ, Φ, ε, hψ, ⟨Φ.continuous, hjΦ, fun U U₁ hU hU₁ n => ?_⟩, hε, fun p hp => ?_,
    fun p hp => ?_, fun α α₁ α₂ => ?_, fun β β₁ β₂ => ?_⟩
  · refine (z.bounding.isSignature_iff_of_homeomorph finrank_closedModel finrank_closedModel Φ
      (fun v => ?_) hD (fun v hv _ => hΦ v hv) ?_ (fun v => (hU₁ v).symm) n).symm
    · rw [boundary_eq_range, boundary_eq_range, ← hΦr, Φ.injective.mem_set_image]
    · rw [show (U₁ : Set z.bounding.carrier) = Φ ⁻¹' U from Set.ext hU₁]
      exact hU.preimage Φ.continuous
  · exact ((congrArg ψ (zin p (hp.trans_le m₁)).symm).trans (hψ₁ _)).trans
      (win p (hp.trans_le m₅))
  · exact ((congrArg ψ (zout p (hp.trans_le m₂)).symm).trans (hψ₂ _)).trans
      (wout p (hp.trans_le m₆))
  · rintro ⟨u, v⟩ hu
    have L := zs u (hu.trans_le m₃)
    have R := ws u (hu.trans_le m₇)
    rcases hH.exists_eq v with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · show _ = w.bordism.sourceCollar (u, α _)
      rw [α₁, ← R.1, ← L.1]
      exact hψ₁ _
    · show _ = w.bordism.sourceCollar (u, α _)
      rw [α₂, ← R.2, ← L.2]
      exact hψ₂ _
  · rintro ⟨u, v⟩ hu
    have L := zt u (hu.trans_le m₄)
    have R := wt u (hu.trans_le m₈)
    rcases hH'.exists_eq v with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · show _ = w.bordism.targetCollar (u, β _)
      rw [β₁, ← R.1, ← L.1]
      exact hψ₁ _
    · show _ = w.bordism.targetCollar (u, β _)
      rw [β₂, ← R.2, ← L.2]
      exact hψ₂ _

end BordismPresentation.Signature

end
