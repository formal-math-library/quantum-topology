/-
Dotted cobordisms are surfaces with marked points.
-/
import Canon.BarNatan.DottedCobordism
import Canon.Lemmas.Checks.AbstractCobordism.Realisation

/-!
# Dotted cobordisms are surfaces with marked points

A dotted cobordism between two smoothings is a surface on which finitely many points are marked; the
points may be moved within the components of the surface.

## Main definition

* `Checks.AbstractCobordism.IsMarkedRecord`: the dotted cobordism of a surface with marked points.

## Main results

* `Checks.AbstractCobordism.existsUnique_isMarkedRecord`: every surface with marked points has
  exactly one dotted cobordism.
* `Checks.AbstractCobordism.exists_isMarkedRecord`: every dotted cobordism is that of a surface with
  marked points.
* `Checks.AbstractCobordism.eq_iff_exists_diffeomorph`: two surfaces with marked points have the
  same dotted cobordism exactly when a diffeomorphism relative to the ends matches the numbers of
  marked points on the components.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Checks.AbstractCobordism

open BarNatan OpenClosedTFT

variable {k : ℕ} {O O' : Smoothing k} {X Y : CompactOrientedCurve} {P : Drawing O X}
  {Q : Drawing O' Y} {W W' : OpenClosedBordism X Y} {C C' : DottedCobordism O O'}

/-- The number of marked points on a component of a surface. -/
def markCount (Δ : Finset W.carrier) (p : ConnectedComponents W.carrier) : ℕ :=
  (↑Δ ∩ ConnectedComponents.mk ⁻¹' {p} : Set W.carrier).ncard

/-- **The dotted cobordism `C` describes the surface `W` on which the points of `Δ` are marked**:
two ports are related when they lie on one component, the genus and the number of dots at a port
are those of its component, and `closed` lists the components without boundary by their genera and
their numbers of marked points. -/
structure IsMarkedRecord (W : OpenClosedBordism X Y) (P : Drawing O X) (Q : Drawing O' Y)
    (Δ : Finset W.carrier) (C : DottedCobordism O O') : Prop where
  rel_iff : ∀ x y, C.rel.r x y ↔
    ConnectedComponents.mk (portPoint W P Q x) = ConnectedComponents.mk (portPoint W P Q y)
  genus : ∀ x, HasGenus W (ConnectedComponents.mk (portPoint W P Q x)) (C.genus x)
  dots : ∀ x, C.dots x = markCount Δ (ConnectedComponents.mk (portPoint W P Q x))
  closed : ∀ g n, C.closed.count (g, n) = Nat.card {p : ConnectedComponents W.carrier //
    (∀ w ∈ Manifold.quarterPlane.boundary W.carrier, ConnectedComponents.mk w ≠ p) ∧
      HasGenus W p g ∧ markCount Δ p = n}

/-- A surface with marked points has one dotted cobordism at most. -/
theorem IsMarkedRecord.unique {Δ : Finset W.carrier} (h : IsMarkedRecord W P Q Δ C)
    (h' : IsMarkedRecord W P Q Δ C') : C = C' :=
  DottedCobordism.ext' (fun x y => (h.rel_iff x y).trans (h'.rel_iff x y).symm)
    (fun x => (h.genus x).unique (h'.genus x)) (fun x => (h.dots x).trans (h'.dots x).symm)
    (Multiset.ext.2 fun p => (h.closed p.1 p.2).trans (h'.closed p.1 p.2).symm)

section Datum

variable {d : Datum O O'} {e : d.Comp ≃ ConnectedComponents W.carrier}
  (h : (MarkedSurface.ofBordism W P Q.reverse).HasNamedDatum d e) (h1 : d.succ = sideSucc O O')
  (h2 : ∀ p, d.windows p = 0) {Δ : Finset W.carrier}

include h h1 h2

/-- The dotted cobordism, read off from the datum of the surface and the numbers of marked points on
its components. -/
theorem isMarkedRecord_iff : IsMarkedRecord W P Q Δ C ↔
    (∀ x y, C.rel.r x y ↔ portComp d x = portComp d y) ∧
      (∀ x, d.genus (portComp d x) = C.genus x) ∧
      (∀ x, markCount Δ (e (portComp d x)) = C.dots x) ∧
      ∀ n, C.closed.count n = Nat.card {p : d.Comp // p ∉ range (portComp d) ∧
        (d.genus p, markCount Δ (e p)) = n} := by
  have hport := mk_portPoint h
  have hcount : ∀ g n, Nat.card {p : ConnectedComponents W.carrier //
      (∀ w ∈ Manifold.quarterPlane.boundary W.carrier, ConnectedComponents.mk w ≠ p) ∧
        HasGenus W p g ∧ markCount Δ p = n} = Nat.card {p : d.Comp // p ∉ range (portComp d) ∧
          (d.genus p, markCount Δ (e p)) = (g, n)} := fun g n =>
    (Nat.card_congr (e.subtypeEquiv fun p => (and_congr (forall_boundary_ne_iff h h1 h2 p)
      ((and_congr (hasGenus_iff h p g) Iff.rfl).trans Prod.mk_inj.symm)).symm)).symm
  constructor
  · rintro ⟨hr, hg, hd, hc⟩
    refine ⟨fun x y => (hr x y).trans ?_, fun x => (hasGenus_iff h _ _).1 (hport x ▸ hg x),
      fun x => ?_, fun n => (hc n.1 n.2).trans (hcount n.1 n.2)⟩
    · rw [hport, hport, e.apply_eq_iff_eq]
    · rw [hd, hport]
  · rintro ⟨hr, hg, hd, hc⟩
    refine ⟨fun x y => (hr x y).trans ?_, fun x => hport x ▸ (hasGenus_iff h _ _).2 (hg x),
      fun x => ?_, fun g n => (hc (g, n)).trans (hcount g n).symm⟩
    · rw [hport, hport, e.apply_eq_iff_eq]
    · rw [← hd, hport]

end Datum

/-- **Every surface with marked points has exactly one dotted cobordism.** -/
theorem existsUnique_isMarkedRecord (h : HasSides W P Q) (Δ : Finset W.carrier) :
    ∃! C, IsMarkedRecord W P Q Δ C := by
  classical
  obtain ⟨d, e, hd⟩ := (MarkedSurface.ofBordism W P Q.reverse).exists_hasDatum
  obtain ⟨h1, h2⟩ := (hasSides_iff ⟨e, hd⟩).1 h
  obtain ⟨C, hC⟩ := exists_describes_of_succ h1 h2
  have := Fintype.ofFinite d.Comp
  have hD : IsMarkedRecord W P Q Δ
      { C with
        dots := fun x => markCount Δ (e (portComp d x))
        dots_congr := fun x y hxy => congrArg (fun p => markCount Δ (e p)) ((hC.rel_iff x y).1 hxy)
        closed := (Finset.univ.filter fun p => p ∉ range (portComp d)).val.map fun p =>
          (d.genus p, markCount Δ (e p)) } := by
    refine (isMarkedRecord_iff hd h1 h2).2 ⟨hC.rel_iff, hC.genus_eq, fun _ => rfl, fun n => ?_⟩
    rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, Finset.filter_filter,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.filter_congr fun p _ => and_congr_right fun _ => eq_comm)
  exact ⟨_, hD, fun _ h' => h'.unique hD⟩

/-- In a manifold over a connected infinite model every nonempty open set is infinite. -/
theorem infinite_of_isOpen {H M : Type*} [TopologicalSpace H] [PreconnectedSpace H] [T1Space H]
    [Infinite H] [TopologicalSpace M] [ChartedSpace H M] {U : Set M} (hU : IsOpen U)
    (hne : U.Nonempty) : U.Infinite := by
  obtain ⟨x, hx⟩ := hne
  intro hfin
  have h := ((hfin.inter_of_right (chartAt H x).source).image (chartAt H x))
  have hopen : IsOpen (chartAt H x '' ((chartAt H x).source ∩ U)) :=
    (chartAt H x).isOpen_image_source_inter hU
  have := (IsClopen.eq_univ ⟨h.isClosed, hopen⟩ ⟨_, x, ⟨mem_chart_source H x, hx⟩, rfl⟩)
  exact infinite_univ (this ▸ h)

/-- A component of a surface has infinitely many points. -/
theorem infinite_component [Finite (ConnectedComponents W.carrier)]
    (p : ConnectedComponents W.carrier) :
    (ConnectedComponents.mk ⁻¹' {p} : Set W.carrier).Infinite := by
  have : PreconnectedSpace (EuclideanHalfSpace 1) :=
    Subtype.preconnectedSpace (EuclideanHalfSpace.convex.isPreconnected)
  have : Infinite (EuclideanHalfSpace 1) := Infinite.of_injective
    (fun n : ℕ => Manifold.halfLineMk n) fun m n h => by
      have := congrArg Manifold.halfLineCoord h
      simpa using this
  have : PreconnectedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (PreconnectedSpace (EuclideanHalfSpace 1 × EuclideanHalfSpace 1))
  have : Infinite (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (Infinite (EuclideanHalfSpace 1 × EuclideanHalfSpace 1))
  have : T1Space (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (T1Space (EuclideanHalfSpace 1 × EuclideanHalfSpace 1))
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe p
  exact infinite_of_isOpen (H := ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1))
    ((isOpen_discrete _).preimage ConnectedComponents.continuous_coe) ⟨w, rfl⟩

/-- **Every dotted cobordism is that of a surface with marked points**, between any two curves drawn
as the smoothings prescribe. -/
theorem exists_isMarkedRecord (P : Drawing O X) (Q : Drawing O' Y) (C : DottedCobordism O O') :
    ∃ (W : OpenClosedBordism X Y) (Δ : Finset W.carrier), HasSides W P Q ∧
      IsMarkedRecord W P Q Δ C := by
  classical
  obtain ⟨d, hd⟩ := exists_describes C.toCobordism
  obtain ⟨W, (e : d.Comp ≃ ConnectedComponents W.carrier), hW⟩ := exists_hasDatum P Q.reverse d
  have : Finite (ConnectedComponents W.carrier) := Finite.of_equiv _ e
  have := Fintype.ofFinite d.Comp
  -- the components of the dotted cobordism, with their genera and their dots
  let q : Port O O' → Quotient C.rel ⊕ C.closed.ToType := fun x => .inl (Quotient.mk _ x)
  let l : Quotient C.rel ⊕ C.closed.ToType → ℕ × ℕ := Sum.elim
    (fun x => (x.lift C.genus C.genus_congr, x.lift C.dots C.dots_congr)) fun b => b.1
  have hq : ∀ (p : ℕ × ℕ → Prop) [DecidablePred p], Nat.card {b // b ∉ range q ∧ p (l b)} =
      (C.closed.filter p).card := fun p _ => by
    have : Bijective fun x : {x : C.closed.ToType // p x.1} =>
        (⟨.inr x.1, fun ⟨_, h⟩ => Sum.inl_ne_inr h, x.2⟩ : {b // b ∉ range q ∧ p (l b)}) := by
      refine ⟨fun x y h => Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)), ?_⟩
      rintro ⟨x | x, h, hx⟩
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep x
        exact absurd ⟨x, rfl⟩ h
      · exact ⟨⟨x, hx⟩, rfl⟩
    conv_rhs => rw [← C.closed.map_univ_coe, Multiset.filter_map, Multiset.card_map]
    rw [← Nat.card_congr (Equiv.ofBijective _ this), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    rfl
  obtain ⟨E, hE, hg⟩ := exists_equiv_of_ports (p := portComp d) (q := q) (f := d.genus)
    (g := fun b => (l b).1) (fun x y => (hd.rel_iff x y).symm.trans
      ⟨fun h => congrArg Sum.inl (Quotient.sound h), fun h => Quotient.exact (Sum.inl.inj h)⟩)
    hd.genus_eq fun n => by
      rw [hq fun x => x.1 = n, ← hd.closed_eq]
      exact (Multiset.count_map _ _ _).trans
        (congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm))
  choose F hF hFc using fun p => (infinite_component (e p)).exists_subset_card_eq (l (E p)).2
  have hΔ : ∀ p, markCount (Finset.univ.biUnion F) (e p) = (l (E p)).2 := fun p => by
    rw [markCount, ← hFc, ← ncard_coe_finset]
    refine congrArg ncard (Set.ext fun w => ⟨?_, fun hw => ⟨?_, hF p hw⟩⟩)
    · rintro ⟨hw, hp⟩
      obtain ⟨p', -, hw⟩ := Finset.mem_biUnion.1 hw
      exact e.injective ((hF p' hw).symm.trans hp) ▸ hw
    · exact Finset.mem_biUnion.2 ⟨p, Finset.mem_univ p, hw⟩
  refine ⟨W, Finset.univ.biUnion F, (hasSides_iff ⟨e, hW⟩).2 ⟨hd.succ_eq, hd.windows_eq⟩,
    (isMarkedRecord_iff hW hd.succ_eq hd.windows_eq).2
      ⟨hd.rel_iff, hd.genus_eq, fun x => ?_, fun n => ?_⟩⟩
  · rw [hΔ, hE]
    rfl
  · have hl : ∀ p, (d.genus p, markCount (Finset.univ.biUnion F) (e p)) = l (E p) := fun p =>
      Prod.ext (hg p).symm (hΔ p)
    rw [Multiset.count_eq_card_filter_eq, Multiset.filter_congr fun _ _ => eq_comm,
      ← hq fun x => x = n]
    refine (Nat.card_congr (E.subtypeEquiv fun p => and_congr (not_congr ?_) (by rw [hl]))).symm
    exact exists_congr fun x => by rw [← hE, E.apply_eq_iff_eq]

/-- A diffeomorphism preserves the genera of the components. -/
theorem hasGenus_map_iff (ψ : W.carrier ≃ₘ^∞⟮Manifold.quarterPlane, Manifold.quarterPlane⟯
    W'.carrier) (p : ConnectedComponents W.carrier) (g : ℕ) :
    HasGenus W' (ψ.toHomeomorph.connectedComponentsEquiv p) g ↔ HasGenus W p g := by
  let E := ψ.toHomeomorph.connectedComponentsEquiv
  have hE : ∀ x, E (ConnectedComponents.mk x) = ConnectedComponents.mk (ψ x) :=
    ψ.toHomeomorph.connectedComponentsEquiv_mk
  let φ : Manifold.quarterPlane.boundary W.carrier ≃ₜ Manifold.quarterPlane.boundary W'.carrier :=
    ψ.toHomeomorph.subtype fun x => (ψ.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)
  refine (Iff.of_eq (congrArg₂ (fun (a : ℤ) (n : ℕ) => a = 2 - 2 * (g : ℤ) - n) ?_ ?_)).symm
  · refine AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (ψ.toHomeomorph.subtype fun x => ?_)
    show ConnectedComponents.mk x = p ↔ ConnectedComponents.mk (ψ x) = E p
    rw [← hE, E.apply_eq_iff_eq]
  · refine Nat.card_congr (φ.connectedComponentsEquiv.subtypeEquiv fun c => ?_)
    obtain ⟨c, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [φ.connectedComponentsEquiv_mk]
    exact E.apply_eq_iff_eq.symm.trans (Iff.of_eq (congrArg (· = E p) (hE c)))

/-- **Dotted cobordisms are surfaces with marked points, which may be moved within the components.**
Two surfaces with marked points between the same curves have the same dotted cobordism exactly when
some diffeomorphism relative to the ends, with orientations, matches the numbers of marked points on
the components. -/
theorem eq_iff_exists_diffeomorph {Δ : Finset W.carrier} {Δ' : Finset W'.carrier}
    (h : HasSides W P Q) (h' : HasSides W' P Q) (hC : IsMarkedRecord W P Q Δ C)
    (hC' : IsMarkedRecord W' P Q Δ' C') :
    C = C' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮Manifold.quarterPlane, Manifold.quarterPlane⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧ (∀ x, ψ (W.inEnd x) = W'.inEnd x) ∧
        (∀ y, ψ (W.outEnd y) = W'.outEnd y) ∧ ∀ w, markCount Δ' (ConnectedComponents.mk (ψ w)) =
          markCount Δ (ConnectedComponents.mk w) := by
  constructor
  · rintro rfl
    obtain ⟨d, (e : d.Comp ≃ ConnectedComponents W.carrier), hd⟩ :=
      (MarkedSurface.ofBordism W P Q.reverse).exists_hasDatum
    obtain ⟨d', (e' : d'.Comp ≃ ConnectedComponents W'.carrier), hd'⟩ :=
      (MarkedSurface.ofBordism W' P Q.reverse).exists_hasDatum
    obtain ⟨h1, h2⟩ := (hasSides_iff ⟨e, hd⟩).1 h
    obtain ⟨h1', h2'⟩ := (hasSides_iff ⟨e', hd'⟩).1 h'
    obtain ⟨hr, hg, hm, hc⟩ := (isMarkedRecord_iff hd h1 h2).1 hC
    obtain ⟨hr', hg', hm', hc'⟩ := (isMarkedRecord_iff hd' h1' h2').1 hC'
    obtain ⟨E, hE, hl⟩ := exists_equiv_of_ports (fun x y => (hr x y).symm.trans (hr' x y))
      (fun x => Prod.ext ((hg x).trans (hg' x).symm) ((hm x).trans (hm' x).symm))
      fun n => (hc n).symm.trans (hc' n)
    obtain ⟨ψ, ho, hψc, hψi, hψ⟩ := (hd.of_iso (isoOfPorts h1 h2 h1' h2' E hE fun p =>
      congrArg Prod.fst (hl p))).exists_diffeomorph hd'
    obtain ⟨hin, hout⟩ := MarkedSurface.apply_ends_of_marks hψc hψi
    refine ⟨ψ, ho, hin, hout, fun w => ?_⟩
    have h3 : ConnectedComponents.mk (ψ w) = e' (E (e.symm (ConnectedComponents.mk w))) :=
      e'.symm_apply_eq.1 (hψ w)
    exact (congrArg (markCount Δ') h3).trans ((congrArg Prod.snd (hl _)).trans
      (congrArg (markCount Δ) (e.apply_symm_apply _)))
  · rintro ⟨ψ, -, hin, hout, hψ⟩
    let E := ψ.toHomeomorph.connectedComponentsEquiv
    have hE : ∀ x, E (ConnectedComponents.mk x) = ConnectedComponents.mk (ψ x) :=
      ψ.toHomeomorph.connectedComponentsEquiv_mk
    have hport : ∀ x, ConnectedComponents.mk (portPoint W' P Q x) =
        E (ConnectedComponents.mk (portPoint W P Q x)) := by
      intro x
      rw [hE]
      rcases x with i | l | l
      exacts [congrArg _ (hin _).symm, congrArg _ (hin _).symm, congrArg _ (hout _).symm]
    have hcount : ∀ p, markCount Δ' (E p) = markCount Δ p := fun p => by
      obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe p
      exact (congrArg (markCount Δ') (hE w)).trans (hψ w)
    have hb : ∀ w, w ∈ Manifold.quarterPlane.boundary W.carrier ↔
        ψ w ∈ Manifold.quarterPlane.boundary W'.carrier := fun w =>
      (ψ.isLocalDiffeomorph w).isBoundaryPoint_iff (by simp)
    refine IsMarkedRecord.unique (W := W') (P := P) (Q := Q) (Δ := Δ') ⟨fun x y => ?_, fun x => ?_,
      fun x => ?_, fun g n => (hC.closed g n).trans
        (Nat.card_congr (E.subtypeEquiv fun p => ?_))⟩ hC'
    · rw [hport, hport, E.apply_eq_iff_eq, hC.rel_iff]
    · rw [hport, hasGenus_map_iff]
      exact hC.genus x
    · rw [hport, hcount, hC.dots]
    · refine and_congr ⟨fun h w' hw' he => ?_, fun h w hw he => h _ ((hb w).1 hw)
        ((hE w).symm.trans (congrArg E he))⟩
          (and_congr (hasGenus_map_iff ψ p g).symm (by rw [hcount]))
      obtain ⟨w, rfl⟩ := ψ.surjective w'
      exact h w ((hb w).2 hw') (E.injective ((hE w).trans he))

end Checks.AbstractCobordism
