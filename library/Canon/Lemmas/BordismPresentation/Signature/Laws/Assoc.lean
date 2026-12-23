/-
Associativity of stacked gluings of representatives.
-/
import Canon.Lemmas.BordismPresentation.Signature.Laws.Regroup
import Canon.Lemmas.BordismPresentation.Signature.Stacked
import Canon.Lemmas.BordismPresentation.Signature.Transport

/-!
# Stacked gluings are associative

Three representatives stacked in either grouping have bounding 4-manifolds which differ by a
homeomorphism matching the pieces and bordisms which differ by a diffeomorphism respecting the
collars and matching the pieces up to components.  So where signatures determine the classes the
two gluings have one class.

## Main results

* `BordismPresentation.Signature.IsStackedGluing.range_boundaryIncl`.
* `BordismPresentation.Signature.stacked_assoc`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

variable {A B : Obj} {f g h k : Hom A B}

/-- The boundary of the bounding 4-manifold is the closed-up 3-manifold. -/
theorem boundary_eq_range (x : TwoHom f g) :
    ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))).boundary x.bounding.carrier =
      range x.boundaryIncl := by
  ext w
  refine ⟨fun hw => ?_, ?_⟩
  · rw [x.bounding.boundary_eq] at hw
    obtain ⟨⟨t, p⟩, ht, rfl⟩ := hw
    refine ⟨p, ?_⟩
    rw [← Manifold.halfLineMk_coord t, show Manifold.halfLineCoord t = 0 from ht]
    rfl
  · rintro ⟨p, rfl⟩
    exact (x.bounding.collar_mem_boundary_iff _ p).2
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl)

/-- The bordism and the two cylinders in the boundary of the bounding 4-manifold. -/
def middleFaces (x : TwoHom f g) : Set x.bounding.carrier :=
  range (x.boundaryIncl ∘ x.inclBordism) ∪
    (range (x.boundaryIncl ∘ x.inclIn) ∪ range (x.boundaryIncl ∘ x.inclOut))

/-- The boundary is made of the two bounding 3-manifolds and the middle faces. -/
theorem range_boundaryIncl_eq (x : TwoHom f g) :
    range x.boundaryIncl = range (x.boundaryIncl ∘ x.inclSource) ∪
      (middleFaces x ∪ range (x.boundaryIncl ∘ x.inclTarget)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, rfl⟩
    rcases x.continuous_incl_and_cover.2 q with
      ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [Or.inl ⟨w, rfl⟩, Or.inr (Or.inl (Or.inr (Or.inl ⟨w, rfl⟩))),
      Or.inr (Or.inl (Or.inl ⟨w, rfl⟩)), Or.inr (Or.inl (Or.inr (Or.inr ⟨w, rfl⟩))),
      Or.inr (Or.inr ⟨w, rfl⟩)]
  · rintro _ (⟨w, rfl⟩ | (⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩) | ⟨w, rfl⟩) <;> exact mem_range_self _

/-- The range of a map of a space covered by two others. -/
theorem range_eq_union_image {P Q R Z X Y : Type*} {k : P → Z} {a : Q → P} {b : R → P}
    (hab : range a ∪ range b = univ) {i : X → Z} {j : Y → Z} {u : Q → X} {v : R → Y}
    (ha : ∀ q, k (a q) = i (u q)) (hb : ∀ r, k (b r) = j (v r)) :
    range k = i '' range u ∪ j '' range v := by
  rw [← range_comp, ← range_comp, ← image_univ, ← hab, image_union, ← range_comp, ← range_comp,
    show k ∘ a = i ∘ u from funext ha, show k ∘ b = j ∘ v from funext hb]

section Stack

variable {x : TwoHom f g} {y : TwoHom g h} {z : TwoHom f h}
  {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
  {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}

/-- The middle faces of a stacked gluing are those of the two pieces. -/
theorem IsStackedGluing.middleFaces_eq (hz : IsStackedGluing x y z j₁ j₂ i₁ i₂) :
    middleFaces z = i₁ '' middleFaces x ∪ i₂ '' middleFaces y := by
  obtain ⟨hV, -, -, -, -, e₁, e₂, eI, eO⟩ := hz
  simp only [middleFaces, image_union]
  rw [range_eq_union_image (k := z.boundaryIncl ∘ z.inclBordism) (i := i₁) (j := i₂)
      (u := x.boundaryIncl ∘ x.inclBordism) (v := y.boundaryIncl ∘ y.inclBordism)
      hV.1.2.2.1.1 e₁ e₂,
    range_eq_union_image (k := z.boundaryIncl ∘ z.inclIn) (i := i₁) (j := i₂)
      (u := x.boundaryIncl ∘ x.inclIn) (v := y.boundaryIncl ∘ y.inclIn)
      (isVerticalGluing_stack A.bounding).1.1.2.2.1.1
      (fun q => (eI q.1 q.2).1) (fun q => (eI q.1 q.2).2),
    range_eq_union_image (k := z.boundaryIncl ∘ z.inclOut) (i := i₁) (j := i₂)
      (u := x.boundaryIncl ∘ x.inclOut) (v := y.boundaryIncl ∘ y.inclOut)
      (isVerticalGluing_stack B.bounding.reverse).1.1.2.2.1.1
      (fun q => (eO q.1 q.2).1) (fun q => (eO q.1 q.2).2)]
  ac_rfl

/-- The boundary of a stacked gluing. -/
theorem IsStackedGluing.range_boundaryIncl (hz : IsStackedGluing x y z j₁ j₂ i₁ i₂) :
    range z.boundaryIncl =
      i₁ '' (range (x.boundaryIncl ∘ x.inclSource) ∪ middleFaces x) ∪
        i₂ '' (middleFaces y ∪ range (y.boundaryIncl ∘ y.inclTarget)) := by
  rw [range_boundaryIncl_eq, hz.middleFaces_eq, image_union, image_union, ← range_comp,
    ← range_comp]
  obtain ⟨-, -, -, eS, eT, -⟩ := hz
  rw [show z.boundaryIncl ∘ z.inclSource = i₁ ∘ x.boundaryIncl ∘ x.inclSource from funext eS,
    show z.boundaryIncl ∘ z.inclTarget = i₂ ∘ y.boundaryIncl ∘ y.inclTarget from funext eT]
  ac_rfl

end Stack

/-- A diffeomorphism of the bordisms of the two groupings which respects the collars and carries
each piece to its copy up to components. -/
theorem exists_diffeomorph_regroup {x : TwoHom f g} {y : TwoHom g h} {v : TwoHom h k}
    {xy : TwoHom f h} {l : TwoHom f k} {yv : TwoHom g k} {r : TwoHom f k}
    {a₁ : x.bordism.carrier → xy.bordism.carrier} {a₂ : y.bordism.carrier → xy.bordism.carrier}
    {c₁ : xy.bordism.carrier → l.bordism.carrier} {c₂ : v.bordism.carrier → l.bordism.carrier}
    {a₁' : y.bordism.carrier → yv.bordism.carrier} {a₂' : v.bordism.carrier → yv.bordism.carrier}
    {c₁' : x.bordism.carrier → r.bordism.carrier} {c₂' : yv.bordism.carrier → r.bordism.carrier}
    (hxy : TwoBordism.IsVerticalGluing x.bordism y.bordism xy.bordism a₁ a₂)
    (gxy : Unoriented.BordismB.TwoBordism.IsVGluing stackLeft stackRight x.bordism.forget
      y.bordism.forget xy.bordism.forget a₁ a₂)
    (hl : TwoBordism.IsVerticalGluing xy.bordism v.bordism l.bordism c₁ c₂)
    (gl : Unoriented.BordismB.TwoBordism.IsVGluing stackLeft stackRight xy.bordism.forget
      v.bordism.forget l.bordism.forget c₁ c₂)
    (hyv : TwoBordism.IsVerticalGluing y.bordism v.bordism yv.bordism a₁' a₂')
    (gyv : Unoriented.BordismB.TwoBordism.IsVGluing stackLeft stackRight y.bordism.forget
      v.bordism.forget yv.bordism.forget a₁' a₂')
    (hr : TwoBordism.IsVerticalGluing x.bordism yv.bordism r.bordism c₁' c₂')
    (gr : Unoriented.BordismB.TwoBordism.IsVGluing stackLeft stackRight x.bordism.forget
      yv.bordism.forget r.bordism.forget c₁' c₂') :
    ∃ (ψ : l.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
        r.bordism.carrier) (ε : ℝ),
      l.bordism.orientation.Preserves r.bordism.orientation ψ ∧ 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × f.bordism.carrier, p.1.1 0 < ε →
        ψ (l.bordism.sourceCollar p) = r.bordism.sourceCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × k.bordism.carrier, p.1.1 0 < ε →
        ψ (l.bordism.targetCollar p) = r.bordism.targetCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A.manifold).carrier, p.1.1 0 < ε →
        ψ (l.bordism.inCollar p) = r.bordism.inCollar p) ∧
      (∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B.manifold).carrier, p.1.1 0 < ε →
        ψ (l.bordism.outCollar p) = r.bordism.outCollar p) ∧
      (∀ w, ψ (c₁ (a₁ w)) ∈ connectedComponent (c₁' w)) ∧
      (∀ w, ψ (c₁ (a₂ w)) ∈ connectedComponent (c₂' (a₁' w))) ∧
      ∀ w, ψ (c₂ w) ∈ connectedComponent (c₂' (a₂' w)) := by
  have hM := gxy.2.2.2.2.2.2.2.2.1
  have hN := gxy.2.2.2.2.2.2.2.2.2.1
  obtain ⟨d, hd₂, hd₃, gl'⟩ := gxy.exists_assoc gyv gl
    (Unoriented.BordismB.isGluing_cylinderMap_assocSegment hM)
    (Unoriented.BordismB.isGluing_cylinderMap_assocSegment hN)
    (Unoriented.BordismB.cylinderMap_assocSegment_left hM)
    (Unoriented.BordismB.cylinderMap_assocSegment_right hM)
    (Unoriented.BordismB.cylinderMap_assocSegment_left hN)
    (Unoriented.BordismB.cylinderMap_assocSegment_right hN)
  obtain ⟨d', hd₂', hd₃', hl'⟩ := hxy.exists_assoc hyv hl gxy gyv gl
  obtain rfl : d = d' := funext fun q => by
    rcases hyv.1.2.2.1.1.ge (mem_univ q) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [(hd₂ w).trans (hd₂' w).symm, (hd₃ w).trans (hd₃' w).symm]
  obtain ⟨ψ, a, b, s, ε, ⟨hψ₁, hψ₂⟩, ⟨haoff, hboff⟩, hε, hs, ht, hin, hout⟩ :=
    gl'.exists_diffeomorph_of_segments gr
  have hψ : l.bordism.orientation.Preserves r.bordism.orientation ψ :=
    Manifold.Orientation.preserves_of_seam (J := 𝓡∂ (1 + 1)) (A := x.bordism.carrier)
      (B := yv.bordism.carrier) (X := l.bordism.carrier) (X' := r.bordism.carrier)
      (F := g.bordism.carrier) (c₁ := x.bordism.targetCollar) (c₂ := yv.bordism.sourceCollar)
      (oA := x.bordism.orientation) (oB := yv.bordism.orientation) (j₁ := c₁ ∘ a₁) (j₂ := d)
      (j₁' := c₁') (j₂' := c₂') (Φ := ψ) ψ.isLocalDiffeomorph hψ₁ hψ₂
      hl'.1.2.2.1.1 (fun y => (hl'.1.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩)
      x.bordism.injective_targetCollar hl'.1.2.2.2.1 hl'.1.2.2.2.2.1 hl'.1.2.2.2.2.2.1
      (fun a ha => (hr.1.2.2.2.1 a ha).2) (fun b hb => (hr.1.2.2.2.2.1 b hb).2)
  have ha : r.bordism.orientation.Preserves r.bordism.orientation a :=
    r.bordism.orientation.preserves_of_eq_id_off_collar (n := ∞) (by simp) a.isLocalDiffeomorph
      r.bordism.forget.continuous_inCollar r.bordism.injective_inCollar haoff
  have hb : r.bordism.orientation.Preserves r.bordism.orientation b :=
    r.bordism.orientation.preserves_of_eq_id_off_collar (n := ∞) (by simp) b.isLocalDiffeomorph
      r.bordism.forget.continuous_outCollar r.bordism.injective_outCollar hboff
  have htwist : ∀ q, b (a q) ∈ connectedComponent q := fun q =>
    mem_connectedComponent_trans
      (mem_connectedComponent_of_eq_id_off_collar r.bordism.forget.continuous_outCollar
        r.bordism.injective_outCollar b.continuous hboff (a q))
      (mem_connectedComponent_of_eq_id_off_collar r.bordism.forget.continuous_inCollar
        r.bordism.injective_inCollar a.continuous haoff q)
  refine ⟨(ψ.trans a).trans b, ε, (hψ.diffeomorph_trans ha).diffeomorph_trans hb, hε, hs, ht,
    hin, hout, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [← hψ₁ w]
    exact htwist _
  · rw [← hψ₂ (a₁' w)]
    exact (hd₂ w) ▸ htwist _
  · rw [← hψ₂ (a₂' w)]
    exact (hd₃ w) ▸ htwist _

/-- **Stacked gluings are associative**, where signatures determine the classes. -/
theorem stacked_assoc (hdet : WeightsDetermine A B) {x : TwoHom f g} {y : TwoHom g h}
    {v : TwoHom h k} {xy : TwoHom f h} {l : TwoHom f k} {yv : TwoHom g k} {r : TwoHom f k}
    {a₁ : x.bordism.carrier → xy.bordism.carrier} {a₂ : y.bordism.carrier → xy.bordism.carrier}
    {b₁ : x.bounding.carrier → xy.bounding.carrier}
    {b₂ : y.bounding.carrier → xy.bounding.carrier}
    {c₁ : xy.bordism.carrier → l.bordism.carrier} {c₂ : v.bordism.carrier → l.bordism.carrier}
    {d₁ : xy.bounding.carrier → l.bounding.carrier} {d₂ : v.bounding.carrier → l.bounding.carrier}
    {a₁' : y.bordism.carrier → yv.bordism.carrier} {a₂' : v.bordism.carrier → yv.bordism.carrier}
    {b₁' : y.bounding.carrier → yv.bounding.carrier}
    {b₂' : v.bounding.carrier → yv.bounding.carrier}
    {c₁' : x.bordism.carrier → r.bordism.carrier} {c₂' : yv.bordism.carrier → r.bordism.carrier}
    {d₁' : x.bounding.carrier → r.bounding.carrier}
    {d₂' : yv.bounding.carrier → r.bounding.carrier}
    (hxy : IsStackedGluing x y xy a₁ a₂ b₁ b₂) (hl : IsStackedGluing xy v l c₁ c₂ d₁ d₂)
    (hyv : IsStackedGluing y v yv a₁' a₂' b₁' b₂')
    (hr : IsStackedGluing x yv r c₁' c₂' d₁' d₂') : TwoClass.mk l = TwoClass.mk r := by
  obtain ⟨ψ, ε, hψ, hε, hs, ht, hin, hout, hm₁, hm₂, hm₃⟩ :=
    exists_diffeomorph_regroup hxy.1 hxy.2.1 hl.1 hl.2.1 hyv.1 hyv.2.1 hr.1 hr.2.1
  obtain ⟨Φ, e₁, e₂, e₃, D, hD, hΦ⟩ := exists_homeomorph_regroup (cA := x.collarTarget)
    (cBF := y.collarSource) (cBG := y.collarTarget) (cC := v.collarSource) (cAB := xy.collarTarget)
    (cBC := yv.collarSource) hxy.2.2.1 hl.2.2.1 hyv.2.2.1 hr.2.2.1 hxy.2.2.2.2.1 hyv.2.2.2.1
    (fun p => by rw [boundary_eq_range]; exact ⟨_, rfl⟩)
    (fun p => by rw [boundary_eq_range]; exact ⟨_, rfl⟩)
    (fun p => by rw [boundary_eq_range]; exact ⟨_, rfl⟩)
    (fun p => by rw [boundary_eq_range]; exact ⟨_, rfl⟩)
  have hrange : Φ '' range l.boundaryIncl = range r.boundaryIncl := by
    rw [hl.range_boundaryIncl, hr.range_boundaryIncl, hxy.middleFaces_eq, hyv.middleFaces_eq,
      show xy.boundaryIncl ∘ xy.inclSource = b₁ ∘ x.boundaryIncl ∘ x.inclSource from
        funext hxy.2.2.2.1,
      show yv.boundaryIncl ∘ yv.inclTarget = b₂' ∘ v.boundaryIncl ∘ v.inclTarget from
        funext hyv.2.2.2.2.1, range_comp b₁, range_comp b₂']
    simp only [image_union, image_image, e₁, e₂, e₃]
    ac_rfl
  have hq : ∀ p, ∃ q, r.boundaryIncl (r.inclBordism q) = Φ (l.boundaryIncl (l.inclBordism p)) ∧
      ψ p ∈ connectedComponent q := by
    obtain ⟨hXY, -, -, -, -, exy₁, exy₂, -⟩ := hxy
    obtain ⟨hL, -, -, -, -, el₁, el₂, -⟩ := hl
    obtain ⟨-, -, -, -, -, eyv₁, eyv₂, -⟩ := hyv
    obtain ⟨-, -, -, -, -, er₁, er₂, -⟩ := hr
    intro p
    rcases hL.1.2.2.1.1.ge (mem_univ p) with ⟨u, rfl⟩ | ⟨w, rfl⟩
    · rcases hXY.1.2.2.1.1.ge (mem_univ u) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨c₁' w, by rw [er₁, el₁, exy₁, e₁], hm₁ w⟩
      · exact ⟨c₂' (a₁' w), by rw [er₂, eyv₁, el₁, exy₂, e₂], hm₂ w⟩
    · exact ⟨c₂' (a₂' w), by rw [er₂, eyv₂, el₂, e₃], hm₃ w⟩
  choose j hj hψj using hq
  refine (Transports.refl l).mk_eq_mk hdet (j' := j) (i' := Φ)
    ⟨Φ.continuous, hj, fun U U₁ hU hU₁ s => ?_⟩ ψ hψ hε hs ht hin hout hψj
  refine (l.bounding.isSignature_iff_of_homeomorph finrank_closedModel finrank_closedModel Φ
    (fun w => ?_) hD (fun w hw _ => hΦ w hw) ?_ (fun w => (hU₁ w).symm) s).symm
  · rw [boundary_eq_range, boundary_eq_range, ← hrange, Φ.injective.mem_set_image]
  · rw [show (U₁ : Set l.bounding.carrier) = Φ ⁻¹' U from Set.ext hU₁]
    exact hU.preimage Φ.continuous

end BordismPresentation.Signature

end
