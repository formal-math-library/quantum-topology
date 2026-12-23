/-
Born points of births and of their composites.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel.Translate
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Components

/-!
# Born points and linking

A point is born in a class when no point of the incoming surface is linked to it.  A birth has one
born component and separates, so linking through a birth is read off the second class, and what a
birth bears stays born after any class before it.

## Main results

* `BordismPresentation.Surgery.isBorn_iff_not_linked`: born points.
* `IsBirth.separated`, `Linked.of_comp`: linking through a separated class.
* `IsBirth.isBorn_comp`: born points of a composite.
* `IsBirth.sameCircle_of_carried`: a birth carries a circle to one circle.
* `IsBirth.isBorn_apply_iff`: maps carrying one born point to a born point carry all.
* `Piece.exists_linked_out`: pieces of positive index bear nothing.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open Manifold (halfLineMk)
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {L M N L' M' : ClosedOrientedManifold 2} {x : L ⟶ M}

/-- A point is born when no incoming point is linked to it. -/
theorem isBorn_iff_not_linked {w : M.carrier} : IsBorn x w ↔ ∀ z, ¬Linked x z w :=
  ⟨fun h z ⟨W, e, hW⟩ => h W e z hW, fun h W e z hW => h z ⟨W, e, hW⟩⟩

/-- A point linked to an incoming one is not born. -/
theorem Linked.not_isBorn {z : L.carrier} {w : M.carrier} (h : Linked x z w) : ¬IsBorn x w :=
  fun hb => isBorn_iff_not_linked.1 hb z h

/-- A point which is not born is linked to an incoming one. -/
theorem exists_linked_of_not_isBorn {w : M.carrier} (h : ¬IsBorn x w) : ∃ z, Linked x z w := by
  rwa [isBorn_iff_not_linked, not_forall_not] at h

/-- Reversal exchanges the two sides of linking. -/
theorem Linked.reverse {z : L.carrier} {w : M.carrier} (h : Linked x z w) :
    Linked (Hom.reverse x : M ⟶ L) w z := by
  obtain ⟨W, rfl, hW⟩ := h
  refine ⟨W.reverse, Hom.reverse_mk W, ?_⟩
  show W.outEnd w ∈ connectedComponent (W.inEnd z)
  exact connectedComponent_eq hW ▸ mem_connectedComponent

/-- Points are linked to the points of the components of linked ones. -/
theorem Linked.congr_left {z z' : L.carrier} {w : M.carrier} (h : Linked x z w)
    (hz : z' ∈ connectedComponent z) : Linked x z' w :=
  h.congr hz mem_connectedComponent

/-- Being born depends only on the component. -/
theorem IsBorn.congr {w w' : M.carrier} (h : IsBorn x w) (hw : w' ∈ connectedComponent w) :
    IsBorn x w' := by
  refine isBorn_iff_not_linked.2 fun z hz => isBorn_iff_not_linked.1 h z ?_
  exact hz.congr mem_connectedComponent (connectedComponent_eq hw ▸ mem_connectedComponent)

/-- **Linking through a separated class.** -/
theorem Linked.of_comp {y : M ⟶ N} {z : L.carrier} {w : M.carrier} {v : N.carrier}
    (hx : Separated x) (h : Linked x z w) (h' : Linked (x ≫ y) z v) : Linked y w v := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep x
  obtain ⟨W₂, rfl⟩ := Hom.exists_rep y
  obtain ⟨X, e⟩ := Hom.exists_rep (CategoryStruct.comp (X := L) (Y := M) (Z := N) (Hom.mk W₁)
    (Hom.mk W₂))
  obtain ⟨j₁, j₂, hX⟩ := Hom.mk_comp_mk_eq_mk_iff.1 e.symm
  obtain ⟨U, hU⟩ := hx W₁ rfl
  have hc : Continuous fun m => ConnectedComponents.mk (W₂.inEnd m) :=
    ConnectedComponents.continuous_coe.comp W₂.inEnd.continuous
  obtain ⟨R, hR₁, hR₂⟩ := exists_glue_map hX
    ((⟨hc.connectedComponentsLift, hc.connectedComponentsLift_continuous⟩ :
      C(ConnectedComponents M.carrier, ConnectedComponents W₂.carrier)).comp U)
    ⟨ConnectedComponents.mk, ConnectedComponents.continuous_coe⟩
    (ContinuousMap.ext fun m => by
      show hc.connectedComponentsLift (U (W₁.outEnd m)) = _
      rw [hU]
      exact hc.connectedComponentsLift_apply_coe m)
  have h0 : Manifold.halfLineCoord (halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hin : j₁ (W₁.inEnd z) = X.inEnd z := by
    obtain ⟨ε, hε, he⟩ := hX.exists_inCollar
    exact he (halfLineMk 0, z) (h0.trans_lt hε)
  have hout : j₂ (W₂.outEnd v) = X.outEnd v := by
    obtain ⟨ε, hε, he⟩ := hX.exists_outCollar
    exact he (halfLineMk 0, v) (h0.trans_lt hε)
  have k := apply_eq_of_mem_connectedComponent R (h'.mem_rep e.symm)
  rw [← hin, ← hout, hR₁, hR₂] at k
  change hc.connectedComponentsLift (U (W₁.inEnd z)) = _ at k
  rw [apply_eq_of_mem_connectedComponent U (h.mem_rep rfl), hU,
    hc.connectedComponentsLift_apply_coe] at k
  exact ⟨W₂, rfl, ConnectedComponents.coe_eq_coe'.1 k⟩

/-! ## Births -/

/-- A birth has a born point. -/
theorem IsBirth.exists_isBorn (hx : IsBirth x) : ∃ w, IsBorn x w := by
  obtain ⟨W, rfl, c, b, hc, hb, hbi, hcb⟩ := hx
  obtain ⟨S, -⟩ := exists_sphereHomeomorph hc hb hbi hcb
  exact ⟨_, (S ⟨EuclideanSpace.single 0 1, by simp⟩).2⟩

/-- The born points of a birth form one component. -/
theorem IsBirth.mem_connectedComponent_of_isBorn (hx : IsBirth x) {w w' : M.carrier}
    (h : IsBorn x w) (h' : IsBorn x w') : w' ∈ connectedComponent w :=
  (hx.isBorn_iff_mem_connectedComponent h w').1 h'

/-- **A homeomorphism which carries a born point of a birth to one of another carries born points
to born points.** -/
theorem IsBirth.isBorn_apply_iff (hx : IsBirth x) {x' : L' ⟶ M'} (hx' : IsBirth x')
    (g : M.carrier ≃ₜ M'.carrier) {w : M.carrier} (hw : IsBorn x w) (hw' : IsBorn x' (g w))
    (y : M.carrier) : IsBorn x' (g y) ↔ IsBorn x y := by
  refine ⟨fun hy => hw.congr ?_, fun hy => hw'.congr ?_⟩
  · have := g.symm.continuous.image_connectedComponent_subset (g w)
      (mem_image_of_mem _ (hx'.mem_connectedComponent_of_isBorn hw' hy))
    rwa [g.symm_apply_apply, g.symm_apply_apply] at this
  · exact g.continuous.image_connectedComponent_subset w
      (mem_image_of_mem _ (hx.mem_connectedComponent_of_isBorn hw hy))

/-- A birth separates the outgoing components. -/
theorem IsBirth.separated (hx : IsBirth x) : Separated x := by
  intro W' e'
  obtain ⟨W, e, c, b, hc, hb, hbi, hcb⟩ := hx
  obtain ⟨T, hT⟩ := exists_topHomeomorph hc hb hcb
  obtain ⟨S, hS⟩ := exists_sphereHomeomorph hc hb hbi hcb
  let v₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let P : (L.carrier × I) ⊕ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → W.carrier := Sum.elim c b
  let R : (L.carrier × I) ⊕ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      ConnectedComponents M.carrier :=
    Sum.elim (fun q => (T q.1 : M.carrier)) fun _ => (S v₀ : M.carrier)
  have hRc : Continuous R := (ConnectedComponents.continuous_coe.comp
    (continuous_subtype_val.comp (T.continuous.comp continuous_fst))).sumElim continuous_const
  have hPc : Continuous P := hc.continuous.sumElim hb
  have hne : ∀ p q, c p ≠ b q := fun p q h => disjoint_left.1 hcb.disjoint ⟨p, rfl⟩ ⟨q, h.symm⟩
  have hfac : R.FactorsThrough P := by
    rintro (a | a) (a' | a') h <;> simp only [P, Sum.elim_inl, Sum.elim_inr] at h
    · rw [hc.injective h]
    · exact (hne _ _ h).elim
    · exact (hne _ _ h.symm).elim
    · rfl
  have hPs : Surjective P := fun w => by
    rcases (hcb.sup_eq_top.ge (mem_univ w) : w ∈ range c ∪ range b) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
  have hv : ∀ a, extend P R (fun _ => ↑(S v₀ : M.carrier)) (P a) = R a := hfac.extend_apply _
  let U : C(W.carrier, ConnectedComponents M.carrier) := ⟨extend P R fun _ => ↑(S v₀ : M.carrier),
    (hPc.isClosedMap.isQuotientMap hPc hPs).continuous_iff.2 (hRc.congr fun a => (hv a).symm)⟩
  have hU : ∀ y, U (W.outEnd y) = ↑y := fun y => by
    by_cases hy : IsBorn (Hom.mk W : L ⟶ M) y
    · obtain ⟨v, hvy⟩ := S.surjective ⟨y, hy⟩
      obtain rfl : (S v : M.carrier) = y := congrArg Subtype.val hvy
      rw [hS]
      refine (hv (.inr _)).trans ?_
      exact ConnectedComponents.coe_eq_coe'.2
        (IsBirth.mem_connectedComponent_of_isBorn ⟨W, rfl, c, b, hc, hb, hbi, hcb⟩ hy (S v₀).2)
    · obtain ⟨z, hz⟩ := T.surjective ⟨y, hy⟩
      obtain rfl : (T z : M.carrier) = y := congrArg Subtype.val hz
      rw [hT]
      exact hv (.inl (z, 1))
  obtain ⟨ψ, hin, hout⟩ :=
    BordismB.Equiv.exists_homeomorph (Hom.mk_eq_mk_iff.1 (e'.symm.trans e))
  exact ⟨U.comp ⟨ψ, ψ.continuous⟩, fun w => (congrArg U (hout w)).trans (hU w)⟩

/-- **What a birth bears stays born** after any class before it. -/
theorem IsBirth.isBorn_comp {y : M ⟶ N} (hy : IsBirth y) {v : N.carrier} (hv : IsBorn y v) :
    IsBorn (x ≫ y) v := by
  obtain ⟨W₁, rfl⟩ := Hom.exists_rep x
  obtain ⟨W₂, rfl, c, b, hc, hb, hbi, hcb⟩ := hy
  refine isBorn_iff_not_linked.2 fun z hz => ?_
  obtain ⟨X, e⟩ := Hom.exists_rep (CategoryStruct.comp (X := L) (Y := M) (Z := N) (Hom.mk W₁)
    (Hom.mk W₂))
  obtain ⟨j₁, j₂, hX⟩ := Hom.mk_comp_mk_eq_mk_iff.1 e.symm
  classical
  let B : C(W₂.carrier, Bool) := ⟨fun w => decide (w ∈ range b),
    continuous_bool_rng true |>.2 (by
      convert isClopen_range_ball hc hb hcb using 1
      exact Set.ext fun w => decide_eq_true_iff)⟩
  obtain ⟨R, hR₁, hR₂⟩ := exists_glue_map hX (ContinuousMap.const _ false) B
    (ContinuousMap.ext fun m => (decide_eq_false fun hm => disjoint_right.1 hcb.disjoint hm
      ⟨(m, 0), hc.apply_zero m⟩).symm)
  have h0 : Manifold.halfLineCoord (halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hin : j₁ (W₁.inEnd z) = X.inEnd z := by
    obtain ⟨ε, hε, he⟩ := hX.exists_inCollar
    exact he (halfLineMk 0, z) (h0.trans_lt hε)
  have hout : j₂ (W₂.outEnd v) = X.outEnd v := by
    obtain ⟨ε, hε, he⟩ := hX.exists_outCollar
    exact he (halfLineMk 0, v) (h0.trans_lt hε)
  have k := apply_eq_of_mem_connectedComponent R (hz.mem_rep e.symm)
  rw [← hin, ← hout, hR₁, hR₂] at k
  exact Bool.false_ne_true (k.trans (decide_eq_true ((isBorn_mk_iff_mem_ball hc hb hcb v).1 hv)))

/-- Every incoming point of a birth is linked to an outgoing one. -/
theorem IsBirth.exists_linked (hx : IsBirth x) (z : L.carrier) : ∃ w, Linked x z w :=
  Surgery.exists_linked (fun _ e => hx.isAscending e) z

/-- **A birth carries a circle to one circle.** -/
theorem IsBirth.sameCircle_of_carried (hx : IsBirth x) {a : C(Circle, L.carrier)}
    {b b' : C(Circle, M.carrier)} (h : Carried x (some a) (some b))
    (h' : Carried x (some a) (some b')) : SameCircle b b' := by
  obtain ⟨W, rfl, c, d, hc, hd, hdi, hcd⟩ := hx
  obtain ⟨T, hT⟩ := exists_topHomeomorph hc hd hcd
  have : Nonempty L.carrier := ⟨a 1⟩
  let P : (L.carrier × I) ⊕ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → W.carrier := Sum.elim c d
  let R : (L.carrier × I) ⊕ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → L.carrier :=
    Sum.elim (fun q => q.1) fun _ => a 1
  have hPc : Continuous P := hc.continuous.sumElim hd
  have hne : ∀ p q, c p ≠ d q := fun p q h => disjoint_left.1 hcd.disjoint ⟨p, rfl⟩ ⟨q, h.symm⟩
  have hfac : R.FactorsThrough P := by
    rintro (u | u) (u' | u') he <;> simp only [P, Sum.elim_inl, Sum.elim_inr] at he
    · rw [hc.injective he]
    · exact (hne _ _ he).elim
    · exact (hne _ _ he.symm).elim
    · rfl
  have hPs : Surjective P := fun w => by
    rcases (hcd.sup_eq_top.ge (mem_univ w) : w ∈ range c ∪ range d) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    exacts [⟨.inl q, rfl⟩, ⟨.inr q, rfl⟩]
  have hv : ∀ u, extend P R (fun _ => a 1) (P u) = R u := hfac.extend_apply _
  let π : C(W.carrier, L.carrier) := ⟨extend P R fun _ => a 1,
    (hPc.isClosedMap.isQuotientMap hPc hPs).continuous_iff.2
      ((continuous_fst.sumElim continuous_const).congr fun u => (hv u).symm)⟩
  have key : ∀ {b : C(Circle, M.carrier)}, Carried (Hom.mk W : L ⟶ M) (some a) (some b) →
      SameCircle b ((⟨fun z => (T z : M.carrier), continuous_subtype_val.comp T.continuous⟩ :
        C(L.carrier, M.carrier)).comp a) := by
    intro b hb
    have hs := (hb.sameCircle rfl).map π
    have e₀ : π.comp (W.inEnd.comp a) = a := ContinuousMap.ext fun u => by
      show extend P R (fun _ => a 1) (W.inEnd (a u)) = a u
      rw [← hc.apply_zero]
      exact hv (.inl (a u, 0))
    -- the circle lies on the top
    have hnb : ∀ u, ¬IsBorn (Hom.mk W : L ⟶ M) (b u) := by
      intro u hu
      have h1 : IsBorn (Hom.mk W : L ⟶ M) (b 1) := hu.congr
        ((isPreconnected_range b.continuous).subset_connectedComponent ⟨u, rfl⟩ ⟨1, rfl⟩)
      have hB := (isBorn_mk_iff_mem_ball hc hd hcd _).1 h1
      have hγ : W.inEnd (a 1) ∈ connectedComponent (W.outEnd (b 1)) := by
        rcases hb.sameCircle rfl with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩ <;>
          simpa using (isPreconnected_range (f := fun t : I => H (t, 1))
            (H.continuous.comp (continuous_id.prodMk continuous_const))).subset_connectedComponent
              ⟨1, H.apply_one 1⟩ ⟨0, H.apply_zero 1⟩
      exact (isBorn_mk_iff W _).1 h1 _ hγ
    rw [e₀] at hs
    have e₁ : (⟨fun z => (T z : M.carrier), continuous_subtype_val.comp T.continuous⟩ :
        C(L.carrier, M.carrier)).comp (π.comp (W.outEnd.comp b)) = b :=
      ContinuousMap.ext fun u => by
        obtain ⟨z, hz⟩ := T.surjective ⟨b u, hnb u⟩
        have ez : (T z : M.carrier) = b u := congrArg Subtype.val hz
        show (T (extend P R (fun _ => a 1) (W.outEnd (b u))) : M.carrier) = b u
        rw [← ez, hT z]
        exact congrArg (fun z => (T z : M.carrier)) (hv (.inl (z, 1)))
    have := (hs.map (⟨fun z => (T z : M.carrier), continuous_subtype_val.comp T.continuous⟩ :
      C(L.carrier, M.carrier))).symm
    rwa [e₁] at this
  exact (key h).trans (key h').symm

/-- Circles carried by a class are carried by its translates. -/
theorem Carried.translate {x' : L' ⟶ M'} {s : Option C(Circle, L.carrier)}
    {t : Option C(Circle, M.carrier)} (h : Carried x s t)
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (hc : x ≫ Hom.ofDiffeo g hg = Hom.ofDiffeo f hf ≫ x') :
    Carried x' (s.map (f.toHomeomorph : C(L.carrier, L'.carrier)).comp)
      (t.map (g.toHomeomorph : C(M.carrier, M'.carrier)).comp) := by
  obtain ⟨W', e'⟩ := Hom.exists_rep x'
  cases h with
  | none => exact .none
  | some h =>
    obtain ⟨W, e, hab⟩ := h
    refine .some ⟨W', e'.symm, ?_⟩
    subst e e'
    obtain ⟨ψ, hin, hout⟩ := exists_homeomorph_of_comm hc
    have h' := hab.map ⟨ψ, ψ.continuous⟩
    convert h' using 1 <;> ext u
    · exact (hin _).symm
    · exact (hout _).symm

/-- Translations carry linking both ways. -/
theorem linked_iff_of_comm {x' : L' ⟶ M'}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (hc : x ≫ Hom.ofDiffeo g hg = Hom.ofDiffeo f hf ≫ x') (z : L.carrier) (w : M.carrier) :
    Linked x' (f z) (g w) ↔ Linked x z w := by
  refine ⟨fun h => ?_, fun h => h.translate hc⟩
  have hs : x' ≫ Hom.ofDiffeo g.symm (preserves_symm g hg) =
      Hom.ofDiffeo f.symm (preserves_symm f hf) ≫ x :=
    ((ClosedOrientedManifold.isoOfDiffeo g hg).comp_inv_eq).2
      (((ClosedOrientedManifold.isoOfDiffeo f hf).eq_inv_comp).2 hc.symm ▸
        (Category.assoc _ _ _).symm)
  simpa using h.translate hs

/-- **Pieces of positive index bear nothing.** -/
theorem Piece.exists_linked_out (p : Piece x) (hp : p.index ≠ 0) (w : M.carrier) :
    ∃ z, Linked x z w := by
  cases p with
  | zero h => exact absurd rfl hp
  | one γ h =>
    obtain ⟨W, d, e, k, rfl, H, -⟩ := h.exists_handlePieces
    rcases (H.cover.symm ▸ mem_univ (W.outEnd w) : W.outEnd w ∈ range e ∪ range k) with
      ⟨⟨z, t⟩, he⟩ | ⟨q, hq⟩
    · refine ⟨z, W, rfl, ?_⟩
      rw [← he]
      exact H.cylinder.inEnd_mem_connectedComponent (z, t)
    · refine ⟨d false 0, W, rfl, ?_⟩
      have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      have h1 : k (endPoint false, ⟨0, by simp⟩) ∈ connectedComponent (W.outEnd w) :=
        (isPreconnected_range H.continuous).subset_connectedComponent ⟨q, hq⟩ ⟨_, rfl⟩
      rw [connectedComponent_eq h1, H.apply_end]
      exact H.cylinder.inEnd_mem_connectedComponent (d false 0, 1)
  | two γ h =>
    obtain ⟨z, hz⟩ := Surgery.exists_linked (fun _ e => h.isAscending e) w
    exact ⟨z, by simpa only [Hom.reverse_reverse] using hz.reverse⟩
  | three h =>
    obtain ⟨z, hz⟩ := h.exists_linked w
    exact ⟨z, by simpa only [Hom.reverse_reverse] using hz.reverse⟩

end BordismPresentation.Surgery
