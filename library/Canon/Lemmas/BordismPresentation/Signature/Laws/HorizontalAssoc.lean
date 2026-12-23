/-
Associativity of collared horizontal gluings of representatives.
-/
import Canon.Lemmas.BordismPresentation.Signature.Laws.Assoc
import Canon.Lemmas.BordismPresentation.Signature.Laws.Horizontal

/-!
# Horizontal gluings are associative up to transport

Three representatives glued side by side in either grouping run between different 1-morphisms,
the two groupings of their ends.  Their bordisms differ by a diffeomorphism which matches the
three pieces and carries each collar to the collar, regrouped on the source and on the target;
their bounding 4-manifolds differ by a homeomorphism over it which keeps the signature of every
open and closed part (`BordismPresentation.Signature.Transports`).

## Main results

* `BordismPresentation.Signature.IsCollaredHGluing.range_boundaryIncl`.
* `BordismPresentation.Signature.exists_transports_assoc`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

section Boundary

variable {A B C : Obj} {f f' : Hom A B} {g g' : Hom B C} {h h' : Hom A C}

/-- The bordism and the bounding 3-manifolds of its two ends in the boundary of the bounding
4-manifold. -/
def endFaces (x : TwoHom f f') : Set x.bounding.carrier :=
  range (x.boundaryIncl ∘ x.inclSource) ∪
    (range (x.boundaryIncl ∘ x.inclBordism) ∪ range (x.boundaryIncl ∘ x.inclTarget))

variable
  {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
  {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier}
  {l₂ : g'.bounding.carrier → h'.bounding.carrier}
  {x : TwoHom f f'} {y : TwoHom g g'} {z : TwoHom h h'}
  {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
  {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier}

/-- The bordism and the ends of a horizontal gluing are those of the two pieces. -/
theorem IsCollaredHGluing.endFaces_eq
    (hz : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i') :
    endFaces z = i '' endFaces x ∪ i' '' endFaces y := by
  simp only [endFaces, image_union]
  rw [range_eq_union_image (k := z.boundaryIncl ∘ z.inclSource) (i := i) (j := i')
      (u := x.boundaryIncl ∘ x.inclSource) (v := y.boundaryIncl ∘ y.inclSource)
      hz.source.isGluing.2.1.2.2.1.1 hz.source_left hz.source_right,
    range_eq_union_image (k := z.boundaryIncl ∘ z.inclBordism) (i := i) (j := i')
      (u := x.boundaryIncl ∘ x.inclBordism) (v := y.boundaryIncl ∘ y.inclBordism)
      hz.bordism.2.2.1.2.2.1.1 hz.bordism_left hz.bordism_right,
    range_eq_union_image (k := z.boundaryIncl ∘ z.inclTarget) (i := i) (j := i')
      (u := x.boundaryIncl ∘ x.inclTarget) (v := y.boundaryIncl ∘ y.inclTarget)
      hz.target.isGluing.2.1.2.2.1.1 hz.target_left hz.target_right]
  ac_rfl

/-- The boundary of a horizontal gluing. -/
theorem IsCollaredHGluing.range_boundaryIncl
    (hz : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i') :
    range z.boundaryIncl = i '' (range (x.boundaryIncl ∘ x.inclIn) ∪ endFaces x) ∪
      i' '' (endFaces y ∪ range (y.boundaryIncl ∘ y.inclOut)) := by
  rw [range_boundaryIncl_eq, middleFaces,
    show z.boundaryIncl ∘ z.inclIn = i ∘ x.boundaryIncl ∘ x.inclIn from funext hz.side_in,
    show z.boundaryIncl ∘ z.inclOut = i' ∘ y.boundaryIncl ∘ y.inclOut from funext hz.side_out,
    range_comp i, range_comp i']
  have h := hz.endFaces_eq
  simp only [endFaces] at h
  simp only [endFaces, image_union] at h ⊢
  calc _ = i '' range (x.boundaryIncl ∘ x.inclIn) ∪
        (range (z.boundaryIncl ∘ z.inclSource) ∪ (range (z.boundaryIncl ∘ z.inclBordism) ∪
          range (z.boundaryIncl ∘ z.inclTarget))) ∪
        i' '' range (y.boundaryIncl ∘ y.inclOut) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

end Boundary

variable {A B C D : Obj} {f f' : Hom A B} {g g' : Hom B C} {e e' : Hom C D}
  {fg fg' : Hom A C} {ge ge' : Hom B D} {h h' q q' : Hom A D}
  {a₁ : f.bordism.carrier → fg.bordism.carrier} {a₂ : g.bordism.carrier → fg.bordism.carrier}
  {b₁ : f'.bordism.carrier → fg'.bordism.carrier}
  {b₂ : g'.bordism.carrier → fg'.bordism.carrier}
  {k₁ : f.bounding.carrier → fg.bounding.carrier} {k₂ : g.bounding.carrier → fg.bounding.carrier}
  {l₁ : f'.bounding.carrier → fg'.bounding.carrier}
  {l₂ : g'.bounding.carrier → fg'.bounding.carrier}
  {A₁ : fg.bordism.carrier → h.bordism.carrier} {A₂ : e.bordism.carrier → h.bordism.carrier}
  {B₁ : fg'.bordism.carrier → h'.bordism.carrier} {B₂ : e'.bordism.carrier → h'.bordism.carrier}
  {K₁ : fg.bounding.carrier → h.bounding.carrier} {K₂ : e.bounding.carrier → h.bounding.carrier}
  {L₁ : fg'.bounding.carrier → h'.bounding.carrier}
  {L₂ : e'.bounding.carrier → h'.bounding.carrier}
  {a₁' : g.bordism.carrier → ge.bordism.carrier} {a₂' : e.bordism.carrier → ge.bordism.carrier}
  {b₁' : g'.bordism.carrier → ge'.bordism.carrier}
  {b₂' : e'.bordism.carrier → ge'.bordism.carrier}
  {k₁' : g.bounding.carrier → ge.bounding.carrier} {k₂' : e.bounding.carrier → ge.bounding.carrier}
  {l₁' : g'.bounding.carrier → ge'.bounding.carrier}
  {l₂' : e'.bounding.carrier → ge'.bounding.carrier}
  {A₁' : f.bordism.carrier → q.bordism.carrier} {A₂' : ge.bordism.carrier → q.bordism.carrier}
  {B₁' : f'.bordism.carrier → q'.bordism.carrier} {B₂' : ge'.bordism.carrier → q'.bordism.carrier}
  {K₁' : f.bounding.carrier → q.bounding.carrier} {K₂' : ge.bounding.carrier → q.bounding.carrier}
  {L₁' : f'.bounding.carrier → q'.bounding.carrier}
  {L₂' : ge'.bounding.carrier → q'.bounding.carrier}
  {x : TwoHom f f'} {y : TwoHom g g'} {v : TwoHom e e'} {xy : TwoHom fg fg'} {l : TwoHom h h'}
  {yv : TwoHom ge ge'} {r : TwoHom q q'}
  {j₁ : x.bordism.carrier → xy.bordism.carrier} {j₂ : y.bordism.carrier → xy.bordism.carrier}
  {i₁ : x.bounding.carrier → xy.bounding.carrier} {i₂ : y.bounding.carrier → xy.bounding.carrier}
  {c₁ : xy.bordism.carrier → l.bordism.carrier} {c₂ : v.bordism.carrier → l.bordism.carrier}
  {d₁ : xy.bounding.carrier → l.bounding.carrier} {d₂ : v.bounding.carrier → l.bounding.carrier}
  {j₁' : y.bordism.carrier → yv.bordism.carrier} {j₂' : v.bordism.carrier → yv.bordism.carrier}
  {i₁' : y.bounding.carrier → yv.bounding.carrier} {i₂' : v.bounding.carrier → yv.bounding.carrier}
  {c₁' : x.bordism.carrier → r.bordism.carrier} {c₂' : yv.bordism.carrier → r.bordism.carrier}
  {d₁' : x.bounding.carrier → r.bounding.carrier} {d₂' : yv.bounding.carrier → r.bounding.carrier}

/-- **Collared horizontal gluings are associative up to transport**: the two groupings of three
representatives are matched by a diffeomorphism of bordisms, which carries the collar over a
point of the source or target to the collar over the regrouped point, and by maps of bounding
4-manifolds which transport the weights. -/
theorem exists_transports_assoc
    (hxy : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y xy j₁ j₂ i₁ i₂)
    (hl : IsCollaredHGluing A₁ A₂ B₁ B₂ K₁ K₂ L₁ L₂ xy v l c₁ c₂ d₁ d₂)
    (hyv : IsCollaredHGluing a₁' a₂' b₁' b₂' k₁' k₂' l₁' l₂' y v yv j₁' j₂' i₁' i₂')
    (hr : IsCollaredHGluing A₁' A₂' B₁' B₂' K₁' K₂' L₁' L₂' x yv r c₁' c₂' d₁' d₂') :
    ∃ (ψ : l.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
        r.bordism.carrier) (Φ : l.bounding.carrier → r.bounding.carrier) (ε : ℝ),
      l.bordism.orientation.Preserves r.bordism.orientation ψ ∧ Transports l r ψ Φ ∧
      (∀ w, ψ (c₁ (j₁ w)) = c₁' w) ∧ (∀ w, ψ (c₁ (j₂ w)) = c₂' (j₁' w)) ∧
      (∀ w, ψ (c₂ w) = c₂' (j₂' w)) ∧ 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
        ψ (l.bordism.inCollar p) = r.bordism.inCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder D.manifold).carrier, p.1.1 0 < ε →
        ψ (l.bordism.outCollar p) = r.bordism.outCollar p) ∧
      (∀ α : h.bordism.carrier → q.bordism.carrier, (∀ w, α (A₁ (a₁ w)) = A₁' w) →
        (∀ w, α (A₁ (a₂ w)) = A₂' (a₁' w)) → (∀ w, α (A₂ w) = A₂' (a₂' w)) →
        ∀ p : EuclideanHalfSpace 1 × h.bordism.carrier, p.1.1 0 < ε →
          ψ (l.bordism.sourceCollar p) = r.bordism.sourceCollar (p.1, α p.2)) ∧
      ∀ β : h'.bordism.carrier → q'.bordism.carrier, (∀ w, β (B₁ (b₁ w)) = B₁' w) →
        (∀ w, β (B₁ (b₂ w)) = B₂' (b₁' w)) → (∀ w, β (B₂ w) = B₂' (b₂' w)) →
        ∀ p : EuclideanHalfSpace 1 × h'.bordism.carrier, p.1.1 0 < ε →
          ψ (l.bordism.targetCollar p) = r.bordism.targetCollar (p.1, β p.2) := by
  -- the bordisms
  obtain ⟨d, hd₂, hd₃, hd⟩ := hxy.bordism.exists_assoc hyv.bordism hl.bordism
  obtain ⟨ψ, hψ, hψ₁, hψd⟩ := IsSeamGluing.exists_diffeomorph hd.2.2.1 hr.bordism.2.2.1
    x.bordism.injective_outCollar
  have hψ₂ : ∀ w, ψ (c₁ (j₂ w)) = c₂' (j₁' w) := fun w =>
    (congrArg ψ (hd₂ w).symm).trans (hψd _)
  have hψ₃ : ∀ w, ψ (c₂ w) = c₂' (j₂' w) := fun w => (congrArg ψ (hd₃ w).symm).trans (hψd _)
  -- the bounding 4-manifolds
  obtain ⟨Φ, e₁, e₂, e₃, S, hS, hΦ⟩ := exists_homeomorph_regroup (cA := x.collarOut)
    (cBF := y.collarIn) (cBG := y.collarOut) (cC := v.collarIn) (cAB := xy.collarOut)
    (cBC := yv.collarIn) hxy.bounding hl.bounding hyv.bounding hr.bounding hxy.side_out
    hyv.side_in
    (fun p => by rw [boundary_eq_range]; exact ⟨_, rfl⟩)
    (fun p => by rw [boundary_eq_range]; exact ⟨_, rfl⟩)
    (fun p => by rw [boundary_eq_range]; exact ⟨_, rfl⟩)
    (fun p => by rw [boundary_eq_range]; exact ⟨_, rfl⟩)
  have hrange : Φ '' range l.boundaryIncl = range r.boundaryIncl := by
    rw [hl.range_boundaryIncl, hr.range_boundaryIncl, hxy.endFaces_eq, hyv.endFaces_eq,
      show xy.boundaryIncl ∘ xy.inclIn = i₁ ∘ x.boundaryIncl ∘ x.inclIn from funext hxy.side_in,
      show yv.boundaryIncl ∘ yv.inclOut = i₂' ∘ v.boundaryIncl ∘ v.inclOut from
        funext hyv.side_out, range_comp i₁, range_comp i₂']
    simp only [image_union, image_image, e₁, e₂, e₃]
    ac_rfl
  have hj : ∀ p, r.boundaryIncl (r.inclBordism (ψ p)) = Φ (l.boundaryIncl (l.inclBordism p)) := by
    intro p
    rcases hl.bordism.2.2.1.2.2.1.1.ge (mem_univ p) with ⟨u, rfl⟩ | ⟨w, rfl⟩
    · rcases hxy.bordism.2.2.1.2.2.1.1.ge (mem_univ u) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · rw [← comp_apply (f := c₁) (g := j₁), hψ₁ w, hr.bordism_left, comp_apply,
          hl.bordism_left, hxy.bordism_left, e₁]
      · rw [hψ₂, hr.bordism_right, hyv.bordism_left, hl.bordism_left, hxy.bordism_right, e₂]
    · rw [hψ₃, hr.bordism_right, hyv.bordism_right, hl.bordism_right, e₃]
  have htr : Transports l r ψ Φ := by
    refine ⟨Φ.continuous, hj, fun U U₁ hU hU₁ s => ?_⟩
    refine (l.bounding.isSignature_iff_of_homeomorph finrank_closedModel finrank_closedModel Φ
      (fun w => ?_) hS (fun w hw _ => hΦ w hw) ?_ (fun w => (hU₁ w).symm) s).symm
    · rw [boundary_eq_range, boundary_eq_range, ← hrange, Φ.injective.mem_set_image]
    · rw [show (U₁ : Set l.bounding.carrier) = Φ ⁻¹' U from Set.ext hU₁]
      exact hU.preimage Φ.continuous
  -- the collars
  obtain ⟨hFG, hFG', -, ⟨η₁, hη₁, xin⟩, -, ⟨η₂, hη₂, xs⟩, η₃, hη₃, xt⟩ := hxy.bordism
  obtain ⟨hH, hH', -, ⟨η₄, hη₄, lin⟩, ⟨η₅, hη₅, lout⟩, ⟨η₆, hη₆, ls⟩, η₇, hη₇, lt⟩ := hl.bordism
  obtain ⟨-, -, -, -, ⟨η₈, hη₈, yout⟩, ⟨η₉, hη₉, ys⟩, η₁₀, hη₁₀, yt⟩ := hyv.bordism
  obtain ⟨-, -, -, ⟨η₁₁, hη₁₁, rin⟩, ⟨η₁₂, hη₁₂, rout⟩, ⟨η₁₃, hη₁₃, rs⟩, η₁₄, hη₁₄, rt⟩ :=
    hr.bordism
  obtain ⟨ε, hε, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀, m₁₁, m₁₂, m₁₃, m₁₄⟩ : ∃ ε : ℝ,
      0 < ε ∧ ε ≤ η₁ ∧ ε ≤ η₂ ∧ ε ≤ η₃ ∧ ε ≤ η₄ ∧ ε ≤ η₅ ∧ ε ≤ η₆ ∧ ε ≤ η₇ ∧ ε ≤ η₈ ∧ ε ≤ η₉ ∧
      ε ≤ η₁₀ ∧ ε ≤ η₁₁ ∧ ε ≤ η₁₂ ∧ ε ≤ η₁₃ ∧ ε ≤ η₁₄ := by
    refine ⟨min (min (min (min η₁ η₂) (min η₃ η₄)) (min (min η₅ η₆) (min η₇ η₈)))
      (min (min (min η₉ η₁₀) (min η₁₁ η₁₂)) (min η₁₃ η₁₄)), ?_, ?_⟩
    · simp only [lt_min_iff]
      exact ⟨⟨⟨⟨hη₁, hη₂⟩, hη₃, hη₄⟩, ⟨hη₅, hη₆⟩, hη₇, hη₈⟩, ⟨⟨hη₉, hη₁₀⟩, hη₁₁, hη₁₂⟩, hη₁₃,
        hη₁₄⟩
    · simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  refine ⟨ψ, Φ, ε, hψ, htr, hψ₁, hψ₂, hψ₃, hε, fun p hp => ?_, fun p hp => ?_,
    fun α α₁ α₂ α₃ => ?_, fun β β₁ β₂ β₃ => ?_⟩
  · exact ((congrArg ψ ((congrArg c₁ (xin p (hp.trans_le m₁))).trans
      (lin p (hp.trans_le m₄))).symm).trans (hψ₁ _)).trans (rin p (hp.trans_le m₁₁))
  · exact (((congrArg ψ (lout p (hp.trans_le m₅)).symm).trans (hψ₃ _)).trans
      (congrArg c₂' (yout p (hp.trans_le m₈)))).trans (rout p (hp.trans_le m₁₂))
  · rintro ⟨t, s⟩ ht
    have L := ls t (ht.trans_le m₆)
    have R := rs t (ht.trans_le m₁₃)
    have X := xs t (ht.trans_le m₂)
    have Y := ys t (ht.trans_le m₉)
    rcases hH.exists_eq s with ⟨u, rfl⟩ | ⟨w, rfl⟩
    · rcases hFG.exists_eq u with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · show _ = r.bordism.sourceCollar (t, α _)
        rw [α₁, ← R.1, ← L.1, ← X.1]
        exact hψ₁ _
      · show _ = r.bordism.sourceCollar (t, α _)
        rw [α₂, ← R.2, ← Y.1, ← L.1, ← X.2]
        exact hψ₂ _
    · show _ = r.bordism.sourceCollar (t, α _)
      rw [α₃, ← R.2, ← Y.2, ← L.2]
      exact hψ₃ _
  · rintro ⟨t, s⟩ ht
    have L := lt t (ht.trans_le m₇)
    have R := rt t (ht.trans_le m₁₄)
    have X := xt t (ht.trans_le m₃)
    have Y := yt t (ht.trans_le m₁₀)
    rcases hH'.exists_eq s with ⟨u, rfl⟩ | ⟨w, rfl⟩
    · rcases hFG'.exists_eq u with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · show _ = r.bordism.targetCollar (t, β _)
        rw [β₁, ← R.1, ← L.1, ← X.1]
        exact hψ₁ _
      · show _ = r.bordism.targetCollar (t, β _)
        rw [β₂, ← R.2, ← Y.1, ← L.1, ← X.2]
        exact hψ₂ _
    · show _ = r.bordism.targetCollar (t, β _)
      rw [β₃, ← R.2, ← Y.2, ← L.2]
      exact hψ₃ _

end BordismPresentation.Signature

end
