/-
The product of three separated links is associative.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.MulComm
import Canon.Lasagna.KhovanovTheory.Proofs.Split.OpenCharts
import Canon.Lemmas.Knot.Beside.Union

/-!
# Associativity of the product of separated links

Three links in the three regions of two parallel planes have charts there.  The two groupings of
their drawn records show one diagram and differ in the numbering of the components alone, so a
product cobordism between the two groupings of the links is read as the identity, and the product
along unions of records is associative.

## Main results

* `Knot.LinkCobordism.IsTrack.product_stack_isotopicB`: a product slides past a track.
* `Lasagna.DrawnRecord.exists_isPlanarIsotopy_beside_assoc`: the two groupings.
* `Lasagna.GlTwo.SidePair.exists_map_mul_assoc`: associativity, read in pairs of charts.
-/

noncomputable section

open CategoryTheory Set
open BarNatan (OrientedTangleDiagram)
open scoped Manifold ContDiff TensorProduct

namespace Knot.LinkCobordism

variable {a a' b b' : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a}
  {A' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a'} {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b}
  {B' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) b'}

/-- **A product slides past a track**: a product over the first link followed by a cobordism with
the points of a track is isotopic to the track followed by a product over its last link. -/
theorem IsTrack.product_stack_isotopicB {T : LinkCobordism A B} (hT : T.IsTrack)
    {C : LinkCobordism A A'} (hC : ∀ t x, (x, t) ∈ C.carrier ↔ x ∈ A.carrier)
    {T' : LinkCobordism A' B'} (hT' : T'.carrier = T.carrier) {I : LinkCobordism B B'}
    (hI : ∀ t x, (x, t) ∈ I.carrier ↔ x ∈ B.carrier) :
    (C.stack T').IsotopicB (T.stack I) := by
  obtain ⟨e, g, hg⟩ := hT.exists_isotopy
  subst e
  obtain ⟨ε₁, hε₁, hs⟩ := g.start'
  obtain ⟨ε₂, hε₂, hf⟩ := g.finish'
  obtain ⟨δ, hδ, hle₁, hle₂⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε₁ ∧ δ ≤ ε₂ :=
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min_le_left _ _, min_le_right _ _⟩
  have hBc : B.carrier = (g.toFun 1).carrier := g.carrier_toFun_one.symm
  let H : ℝ → ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) _ := fun r t =>
    g.toFun (2 * t - 1 + Real.smoothTransition r)
  have hH : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 i q.2 := fun i =>
    (g.contDiff_apply i).comp ((((contDiff_const.mul (contDiff_snd.comp contDiff_fst)).sub
      contDiff_const).add (Real.smoothTransition.contDiff.comp
        (contDiff_fst.comp contDiff_fst))).prodMk contDiff_snd)
  have hH0 : ∀ r, ∀ t < δ / 2, H r t = A := fun r t ht =>
    hs _ (by linarith [Real.smoothTransition.le_one r])
  have hH1 : ∀ r, ∀ t > 1 - δ / 2, H r t = g.toFun 1 := fun r t ht =>
    hf _ (by linarith [Real.smoothTransition.nonneg r])
  refine isotopicB_of_homotopic_levels _ _ (H := H) hH (half_pos hδ) (fun r r' t ht => ?_) 0 1
    (fun t x => ?_) (fun t x => ?_) fun t ht i => ⟨i, fun s => by rw [hH0 0 t (by linarith)]⟩
  · rcases ht with ht | ht
    · rw [hH0 r t ht, hH0 r' t ht]
    · rw [hH1 r t ht, hH1 r' t ht]
  · show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ C.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ T'.carrier) ↔
      x ∈ (g.toFun (2 * t - 1 + Real.smoothTransition 0)).carrier
    rw [Real.smoothTransition.zero, add_zero, hT', hC, hg.2]
    rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · rw [hs _ (by linarith : 2 * t - 1 < ε₁)]
      simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
    · rw [hs _ (by linarith : 2 * t - 1 < ε₁)]
      simp only [ht.le, ht.ge, true_and, or_self]
    · simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]
  · show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ T.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ I.carrier) ↔
      x ∈ (g.toFun (2 * t - 1 + Real.smoothTransition 1)).carrier
    rw [Real.smoothTransition.one, sub_add_cancel, hI, hBc, hg.2]
    rcases lt_trichotomy t (1 / 2) with ht | ht | ht
    · simp only [ht.le, not_le.2 ht, true_and, false_and, or_false]
    · rw [hf _ (by linarith : 2 * t > 1 - ε₂)]
      simp only [ht.le, ht.ge, true_and, or_self]
    · rw [hf _ (by linarith : 2 * t > 1 - ε₂)]
      simp only [ht.le, not_le.2 ht, true_and, false_and, false_or]

end Knot.LinkCobordism

namespace Lasagna

/-- **The two groupings of three records side by side** show one diagram and are joined by a
planar isotopy in which nothing moves. -/
theorem DrawnRecord.exists_isPlanarIsotopy_beside_assoc {X Y W : DrawnRecord}
    {U V Z : OrientedTangleDiagram []} (v : U.Union W.diagram Z)
    (u₀ : X.diagram.Union Y.diagram U) (u' : Y.diagram.Union W.diagram V) (h₀ : X.IsLeftOf Y)
    (h : (X.beside Y u₀ h₀).IsLeftOf W) (h' : Y.IsLeftOf W)
    (h'' : X.IsLeftOf (Y.beside W u' h')) :
    ∃ I : Knot.LinkCobordism ((X.beside Y u₀ h₀).beside W v h).link
        (X.beside (Y.beside W u' h') (v.assoc u₀ u') h'').link,
      (∀ x t, (x, t) ∈ I.carrier ↔ x ∈ ((X.beside Y u₀ h₀).beside W v h).link.carrier) ∧
        Knot.IsPlanarIsotopy ((X.beside Y u₀ h₀).beside W v h).frame
          (X.beside (Y.beside W u' h') (v.assoc u₀ u') h'').frame I := by
  let F := ((X.beside Y u₀ h₀).beside W v h).frame
  let G := (X.beside (Y.beside W u' h') (v.assoc u₀ u') h'').frame
  let e : Fin F.n ≃ Fin G.n := finCongr (Nat.add_assoc X.frame.n Y.frame.n W.frame.n)
  have e₁ : ∀ i, e (Fin.castAdd W.frame.n (Fin.castAdd Y.frame.n i)) =
      Fin.castAdd (Y.frame.n + W.frame.n) i := fun i => Fin.ext rfl
  have e₂ : ∀ j, e (Fin.castAdd W.frame.n (Fin.natAdd X.frame.n j)) =
      Fin.natAdd X.frame.n (Fin.castAdd W.frame.n j) := fun j => Fin.ext rfl
  have e₃ : ∀ l, e (Fin.natAdd (X.frame.n + Y.frame.n) l) =
      Fin.natAdd X.frame.n (Fin.natAdd Y.frame.n l) := fun l => Fin.ext (Nat.add_assoc _ _ _)
  let u₁ := (v.assoc u₀ u').toCodeUnion
  let H := (Y.beside W u' h').frame
  have ha : ∀ a, u₁.crossing (.inl a) = v.crossing (.inl (u₀.crossing (.inl a))) := fun _ => rfl
  have hb : ∀ b, u₁.crossing (.inr (u'.crossing (.inl b))) =
      v.crossing (.inl (u₀.crossing (.inr b))) :=
    BarNatan.regroupEquiv_inr_inl u₀.crossing v.crossing u'.crossing
  have hc : ∀ c, u₁.crossing (.inr (u'.crossing (.inr c))) = v.crossing (.inr c) :=
    BarNatan.regroupEquiv_inr_inr u₀.crossing v.crossing u'.crossing
  refine Knot.Frame.exists_isPlanarIsotopy_of_link_eq F G e (fun k θ => ?_) ?_ ?_ ?_
  · have d₀ := Knot.Frame.disjoint_of_apart h₀.apart
    have d := Knot.Frame.disjoint_of_apart h.apart
    have d' := Knot.Frame.disjoint_of_apart h'.apart
    have d'' := Knot.Frame.disjoint_of_apart h''.apart
    refine Fin.addCases (fun i => ?_) (fun l => ?_) k
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · exact (congrArg (fun m => G.link m θ) (e₁ i)).trans
          ((Knot.Link.append_castAdd X.frame.link H.link d'' i θ).trans
            ((Knot.Link.append_castAdd (X.beside Y u₀ h₀).frame.link W.frame.link d _ θ).trans
              (Knot.Link.append_castAdd X.frame.link Y.frame.link d₀ i θ)).symm)
      · exact (congrArg (fun m => G.link m θ) (e₂ j)).trans
          (((Knot.Link.append_natAdd X.frame.link H.link d'' _ θ).trans
            (Knot.Link.append_castAdd Y.frame.link W.frame.link d' j θ)).trans
            ((Knot.Link.append_castAdd (X.beside Y u₀ h₀).frame.link W.frame.link d _ θ).trans
              (Knot.Link.append_natAdd X.frame.link Y.frame.link d₀ j θ)).symm)
    · exact (congrArg (fun m => G.link m θ) (e₃ l)).trans
        (((Knot.Link.append_natAdd X.frame.link H.link d'' _ θ).trans
          (Knot.Link.append_natAdd Y.frame.link W.frame.link d' l θ)).trans
          (Knot.Link.append_natAdd (X.beside Y u₀ h₀).frame.link W.frame.link d l θ).symm)
  · rintro ⟨w, i⟩
    obtain ⟨c | c, rfl⟩ := v.crossing.surjective w
    · obtain ⟨a | b, rfl⟩ := u₀.crossing.surjective c
      · exact (congrArg (fun w => G.comp (w, i)) (ha a)).symm.trans
          ((Knot.Frame.besideComp_inl u₁ X.frame H a i).trans ((congrArg e
            ((Knot.Frame.besideComp_inl v.toCodeUnion _ W.frame _ i).trans (congrArg
              (Fin.castAdd W.frame.n)
              (Knot.Frame.besideComp_inl u₀.toCodeUnion X.frame Y.frame a i)))).trans
            (e₁ _)).symm)
      · exact (congrArg (fun w => G.comp (w, i)) (hb b)).symm.trans
          (((Knot.Frame.besideComp_inr u₁ X.frame H _ i).trans (congrArg (Fin.natAdd X.frame.n)
            (Knot.Frame.besideComp_inl u'.toCodeUnion Y.frame W.frame b i))).trans ((congrArg e
            ((Knot.Frame.besideComp_inl v.toCodeUnion _ W.frame _ i).trans (congrArg
              (Fin.castAdd W.frame.n)
              (Knot.Frame.besideComp_inr u₀.toCodeUnion X.frame Y.frame b i)))).trans
            (e₂ _)).symm)
    · exact (congrArg (fun w => G.comp (w, i)) (hc c)).symm.trans
        (((Knot.Frame.besideComp_inr u₁ X.frame H _ i).trans (congrArg (Fin.natAdd X.frame.n)
          (Knot.Frame.besideComp_inr u'.toCodeUnion Y.frame W.frame c i))).trans ((congrArg e
          (Knot.Frame.besideComp_inr v.toCodeUnion _ W.frame c i)).trans (e₃ _)).symm)
  · rintro ⟨w, i⟩
    obtain ⟨c | c, rfl⟩ := v.crossing.surjective w
    · obtain ⟨a | b, rfl⟩ := u₀.crossing.surjective c
      · exact (congrArg (fun w => G.par (w, i)) (ha a)).symm.trans
          ((Knot.Frame.besidePar_inl u₁ X.frame H a i).trans
            ((Knot.Frame.besidePar_inl v.toCodeUnion _ W.frame _ i).trans
              (Knot.Frame.besidePar_inl u₀.toCodeUnion X.frame Y.frame a i)).symm)
      · exact (congrArg (fun w => G.par (w, i)) (hb b)).symm.trans
          (((Knot.Frame.besidePar_inr u₁ X.frame H _ i).trans
            (Knot.Frame.besidePar_inl u'.toCodeUnion Y.frame W.frame b i)).trans
            ((Knot.Frame.besidePar_inl v.toCodeUnion _ W.frame _ i).trans
              (Knot.Frame.besidePar_inr u₀.toCodeUnion X.frame Y.frame b i)).symm)
    · exact (congrArg (fun w => G.par (w, i)) (hc c)).symm.trans
        (((Knot.Frame.besidePar_inr u₁ X.frame H _ i).trans
          (Knot.Frame.besidePar_inr u'.toCodeUnion Y.frame W.frame c i)).trans
          (Knot.Frame.besidePar_inr v.toCodeUnion _ W.frame c i).symm)
  · intro j
    obtain ⟨c | c, rfl⟩ := v.loop.surjective j
    · obtain ⟨a | b, rfl⟩ := u₀.loop.surjective c
      · exact (Knot.Frame.beside_loop_inl u₁ X.frame H h''.apart a).trans ((congrArg e
          ((Knot.Frame.beside_loop_inl v.toCodeUnion _ W.frame h.apart _).trans (congrArg
            (Fin.castAdd W.frame.n)
            (Knot.Frame.beside_loop_inl u₀.toCodeUnion X.frame Y.frame h₀.apart a)))).trans
          (e₁ _)).symm
      · exact (congrArg (fun w => (G.loop w).1)
          (BarNatan.regroupEquiv_inr_inl u₀.loop v.loop u'.loop b)).symm.trans
          (((Knot.Frame.beside_loop_inr u₁ X.frame H h''.apart _).trans (congrArg
            (Fin.natAdd X.frame.n)
            (Knot.Frame.beside_loop_inl u'.toCodeUnion Y.frame W.frame h'.apart b))).trans
            ((congrArg e
            ((Knot.Frame.beside_loop_inl v.toCodeUnion _ W.frame h.apart _).trans (congrArg
              (Fin.castAdd W.frame.n)
              (Knot.Frame.beside_loop_inr u₀.toCodeUnion X.frame Y.frame h₀.apart b)))).trans
            (e₂ _)).symm)
    · exact (congrArg (fun w => (G.loop w).1)
        (BarNatan.regroupEquiv_inr_inr u₀.loop v.loop u'.loop c)).symm.trans
        (((Knot.Frame.beside_loop_inr u₁ X.frame H h''.apart _).trans (congrArg
          (Fin.natAdd X.frame.n)
          (Knot.Frame.beside_loop_inr u'.toCodeUnion Y.frame W.frame h'.apart c))).trans
          ((congrArg e
          (Knot.Frame.beside_loop_inr v.toCodeUnion _ W.frame h.apart c)).trans (e₃ _)).symm)

namespace GlTwo

variable (so : StateOrders)

/-- **A product is read as the identity** from a chart to one with a frame of the same record and
the same points, when a product of the drawn link is a planar isotopy of the frames. -/
theorem Chart.value_eq_id_of_product {L L' : SpaceLink} (c : Chart L)
    {C : Knot.LinkCobordism L.2 L'.2} (hC : IsProductOver C)
    {G : Knot.Frame c.record.diagram.toCode} (hG : c.record.diagram.IsPlaneRecord G)
    {T : Knot.LinkCobordism L'.2 G.link} (hT : T.IsTrack) (hTc : T.carrier = c.track.carrier)
    (I : Knot.LinkCobordism c.record.link G.link)
    (hI : ∀ t x, (x, t) ∈ I.carrier ↔ x ∈ c.record.link.carrier)
    (hIp : Knot.IsPlanarIsotopy c.record.frame G I) (r : ℤ) :
    c.value so ⟨⟨c.record.diagram, G, hG⟩, T, hT⟩ C r = LinearMap.id := by
  have e : (c.carried (⟨⟨c.record.diagram, G, hG⟩, T, hT⟩ : Chart L') C).toCollared.toHom =
      I.toCollared.toHom := by
    rw [toHom_carried, ← Knot.LinkCobordism.toHom_toCollared_stack C,
      Knot.LinkCobordism.toHom_toCollared_eq (c.isTrack'.product_stack_isotopicB hC hTc hI),
      Knot.LinkCobordism.toHom_toCollared_stack, ← Category.assoc,
      c.isTrack'.toHom_reverse_comp, Category.id_comp]
  exact (congrFun (DrawnRecord.value_eq_of_toHom so e) r).trans
    (congrFun ((DrawnRecord.isIntegralValue_value (X := c.record)
      (Y := ⟨c.record.diagram, G, hG⟩) so I).eq
      (.of_isPlanarIsotopy_frames c.record.shows' hG hIp)) r)

variable (k : Type) [Field k] [Module.Flat ℤ k]

/-- **The product is associative**, read in pairs of charts for the two groupings. -/
theorem SidePair.exists_map_mul_assoc {L K M : SpaceLink} (hLK : IsSeparated L K)
    (hKM : IsSeparated K M) (h₁ : IsSeparated (L.join K hLK) M)
    (h₂ : IsSeparated L (K.join M hKM))
    (C : Knot.LinkCobordism ((L.join K hLK).join M h₁).2 (L.join (K.join M hKM) h₂).2)
    (hC : IsProductOver C) {a b c ab bc n : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
    (h₃ : ab + c = n) (h₄ : a + bc = n) (x : (khovanovSpace so k).space L a)
    (y : (khovanovSpace so k).space K b) (z : (khovanovSpace so k).space M c) :
    ∃ (p q : ℝ) (P₀ : SidePair L K hLK p) (P₁ : SidePair (L.join K hLK) M h₁ q)
      (Q₀ : SidePair K M hKM q) (Q₁ : SidePair L (K.join M hKM) h₂ p),
      (khovanovSpace so k).map C n (P₁.mul so k h₃ (P₀.mul so k hab x y) z) =
        Q₁.mul so k h₄ x (Q₀.mul so k hbc y z) := by
  obtain ⟨p, hpL, hpKM⟩ := id h₂
  obtain ⟨q, hqLK, hqM⟩ := id h₁
  simp only [SpaceLink.mem_carrier_join] at hpKM hqLK
  -- charts in the three regions
  obtain ⟨cL, hcL, -⟩ := Chart.exists_lt (L := L) (c := min p q)
    (fun v hv => lt_min (hpL v hv) (hqLK v (.inl hv))) 0
  obtain ⟨cK, hcK⟩ := Chart.exists_mem_isOpen (L := K)
    (Ω := {v : R3 | min p q < v 0 ∧ v 0 < max p q})
    ((isOpen_lt (g := fun v : R3 => v 0) continuous_const (by fun_prop)).inter
      (isOpen_lt (f := fun v : R3 => v 0) (by fun_prop) continuous_const))
    fun v hv => ⟨(min_le_left p q).trans_lt (hpKM v (.inl hv)),
      (hqLK v (.inr hv)).trans_le (le_max_right p q)⟩
  obtain ⟨cM, hcM, -⟩ := Chart.exists_gt (L := M) (c := max p q)
    (fun v hv => max_lt (hpKM v (.inr hv)) (hqM v hv)) 0
  have hL₂ : ∀ v ∈ cL.track.carrier, v.1 0 < max p q := fun v hv =>
    (hcL v hv).trans_le min_le_max
  have hM₁ : ∀ v ∈ cM.track.carrier, min p q < v.1 0 := fun v hv =>
    min_le_max.trans_lt (hcM v hv)
  -- the inner pairs
  obtain ⟨U, ⟨u₀⟩⟩ := OrientedTangleDiagram.exists_union cL.record.diagram cK.record.diagram
  obtain ⟨V, ⟨u'⟩⟩ := OrientedTangleDiagram.exists_union cK.record.diagram cM.record.diagram
  obtain ⟨Z, ⟨v⟩⟩ := OrientedTangleDiagram.exists_union U cM.record.diagram
  obtain ⟨T₀, hT₀⟩ := exists_isUnionOf (L' := ⟨_, cL.record.link⟩) (K' := ⟨_, cK.record.link⟩)
    cL.track cK.track hcL (fun v hv => (hcK v hv).1) hLK
    (isSeparated_ends hcL fun v hv => (hcK v hv).1).2
  obtain ⟨T₀', hT₀'⟩ := exists_isUnionOf (L' := ⟨_, cK.record.link⟩) (K' := ⟨_, cM.record.link⟩)
    cK.track cM.track (fun v hv => (hcK v hv).2) hcM hKM
    (isSeparated_ends (fun v hv => (hcK v hv).2) hcM).2
  let P₀ : SidePair L K hLK (min p q) :=
    ⟨cL, cK, hcL, fun v hv => (hcK v hv).1, U, u₀, Chart.isLeftOf hcL fun v hv => (hcK v hv).1,
      T₀, hT₀⟩
  let Q₀ : SidePair K M hKM (max p q) :=
    ⟨cK, cM, fun v hv => (hcK v hv).2, hcM, V, u',
      Chart.isLeftOf (fun v hv => (hcK v hv).2) hcM, T₀', hT₀'⟩
  have hP₀ : ∀ v ∈ P₀.chart.track.carrier, v.1 0 < max p q := fun v hv =>
    (hT₀.1 ▸ hv : v ∈ cL.track.carrier ∪ cK.track.carrier).elim (hL₂ v) fun h => (hcK v h).2
  have hQ₀ : ∀ v ∈ Q₀.chart.track.carrier, min p q < v.1 0 := fun v hv =>
    (hT₀'.1 ▸ hv : v ∈ cK.track.carrier ∪ cM.track.carrier).elim (fun h => (hcK v h).1) (hM₁ v)
  -- the outer pairs
  obtain ⟨T₁, hT₁⟩ := exists_isUnionOf (L' := ⟨_, P₀.chart.record.link⟩)
    (K' := ⟨_, cM.record.link⟩) P₀.chart.track cM.track hP₀ hcM h₁ (isSeparated_ends hP₀ hcM).2
  obtain ⟨T₂, hT₂⟩ := exists_isUnionOf (L' := ⟨_, cL.record.link⟩)
    (K' := ⟨_, Q₀.chart.record.link⟩) cL.track Q₀.chart.track hcL hQ₀ h₂
    (isSeparated_ends hcL hQ₀).2
  let P₁ : SidePair (L.join K hLK) M h₁ (max p q) :=
    ⟨P₀.chart, cM, hP₀, hcM, Z, v, Chart.isLeftOf hP₀ hcM, T₁, hT₁⟩
  let Q₁ : SidePair L (K.join M hKM) h₂ (min p q) :=
    ⟨cL, Q₀.chart, hcL, hQ₀, Z, v.assoc u₀ u', Chart.isLeftOf hcL hQ₀, T₂, hT₂⟩
  obtain ⟨I, hI, hIp⟩ := DrawnRecord.exists_isPlanarIsotopy_beside_assoc v u₀ u' P₀.isLeftOf
    P₁.isLeftOf Q₀.isLeftOf Q₁.isLeftOf
  have hcar : Q₁.chart.track.carrier = P₁.chart.track.carrier := by
    show T₂.carrier = T₁.carrier
    rw [hT₂.1, hT₁.1, show Q₀.chart.track.carrier = _ from hT₀'.1,
      show P₀.chart.track.carrier = _ from hT₀.1, union_assoc]
  have hv := P₁.chart.value_eq_id_of_product so hC Q₁.chart.record.shows' Q₁.chart.isTrack' hcar I
    (fun t v => hI v t) hIp n
  refine ⟨_, _, P₀, P₁, Q₀, Q₁, ?_⟩
  refine (chartEquiv so k Q₁.chart n).injective ?_
  refine (chartEquiv_map_of_value_eq_id so k (c := P₁.chart) hv _).trans ?_
  refine (P₁.chartEquiv_mul so k h₃ _ _).trans (Eq.trans ?_ (Q₁.chartEquiv_mul so k h₄ _ _).symm)
  refine (congrArg (fun w => khProduct so k P₁.union ab c n h₃ w (chartEquiv so k P₁.right c z))
    (show chartEquiv so k P₁.left ab (P₀.mul so k hab x y) = _ from
      P₀.chartEquiv_mul so k hab x y)).trans ?_
  refine Eq.trans ?_ (congrArg (khProduct so k Q₁.union a bc n h₄ (chartEquiv so k Q₁.left a x))
    (show chartEquiv so k Q₁.right bc (Q₀.mul so k hbc y z) = _ from
      Q₀.chartEquiv_mul so k hbc y z)).symm
  apply khProduct_assoc so k P₁.union P₀.union Q₀.union

end GlTwo

end Lasagna

end
