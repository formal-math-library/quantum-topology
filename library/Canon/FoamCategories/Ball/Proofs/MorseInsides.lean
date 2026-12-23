/-
The insides of adapted drawings at the two ends of a Morse event.
-/
import Canon.FoamCategories.Ball.Proofs.MorseRigidity
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Collar
import Canon.Lemmas.FloerLinks.MoveStep.Placement.FlatInsides
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleDiagrams

/-!
# Insides at a Morse event

Where the tangle over the disc has no crossing and no end, a drawing does not reach the rim, and
with one circle its inside is one closed polygon.  Where it has four ends and no circle, the
inside is two arcs, with the ends of each joined in the tangle.

## Main results

* `FloerLinks.LocalMaps.mem_interior_of_isEmpty`: without ends nothing is on the rim.
* `FloerLinks.LocalMaps.reflTransGen_of_circle`: one closed polygon.
* `FloerLinks.LocalMaps.exists_arcIndex_of_ends`: two arcs and their ends.
* `FloerLinks.LocalMaps.exists_exchanged`: two such insides that are paired differently.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism FloerLinks.MovePlacement

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {L : Canon.Link} {A : Drawn L} {o c : ℝ × ℝ} {ρ r : ℝ} {m k : ℕ}
  {e : Fin k → Canon.PictureEnd} {T : Canon.VirtualTangleDiagram k}
  {point : Fin T.numCrossings → ℝ × ℝ} {ends : Fin T.numCrossings → Fin 4 → Canon.PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A point of the drawing in the disc is under a point over the disc. -/
theorem exists_overDisc_of_mem (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    {f : Fin A.diagram.numEdges} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (A.diagram.tail f) (A.diagram.head f)) (hxU : x ∈ Canon.roundDisc o ρ) :
    ∃ y ∈ L.overDisc c r, drawnPoint A y = x := by
  obtain ⟨-, -, comp, u, hseg, -⟩ := A.draws
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨Knot.Link.ofPeriodOne L (Equiv.refl _) (comp f) (u f v), ⟨?_, ?_⟩, ?_⟩
  · rw [Knot.Link.ofPeriodOne_apply]
    exact mem_iUnion.2 ⟨_, _, rfl⟩
  · show planeProj _ ∈ _
    rw [(hseg f).2.2 v hv, ← himg]
    exact mem_image_of_mem _ hxU
  · rw [drawnPoint, (hseg f).2.2 v hv, A.chart.symm_apply_apply]

/-- A point of the link over the rim is an end. -/
theorem exists_end_of_notMem_interior
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (h : L.IsFilling (.disc c r) e T point ends circle) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ L.overDisc c r) (hni : drawnPoint A y ∉ interior (Canon.roundDisc o ρ)) :
    ∃ j, (e j).1 = y := by
  obtain ⟨i, u, rfl⟩ : ∃ i u, L.curve i u = y := by simpa [Canon.Link.image] using hy.1
  have hr : r ≠ 0 := h.isPiece.proper.1.ne'
  have hp : A.chart (drawnPoint A (L.curve i u)) = planeProj (L.curve i u) :=
    A.chart.apply_symm_apply _
  have hmem : drawnPoint A (L.curve i u) ∈ Canon.roundDisc o ρ := by
    rw [← A.chart.injective.mem_set_image, himg, hp]
    exact hy.2
  have h0 := Adapted.discFun_map_eq_zero hr himg hmem hni
  rw [hp] at h0
  exact h.isPiece.isRimList.2.1 i u (sub_eq_zero.1 h0)

/-- **Without ends the drawing does not reach the rim.** -/
theorem mem_interior_of_isEmpty (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (h : L.IsFilling (.disc c r) e T point ends circle) [IsEmpty (Fin k)]
    {f : Fin A.diagram.numEdges} {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (A.diagram.tail f) (A.diagram.head f)) (hxU : x ∈ Canon.roundDisc o ρ) :
    x ∈ interior (Canon.roundDisc o ρ) := by
  by_contra hni
  obtain ⟨y, hy, rfl⟩ := exists_overDisc_of_mem himg hx hxU
  obtain ⟨j, -⟩ := exists_end_of_notMem_interior himg h hy hni
  exact isEmptyElim j

/-- Without ends the segments outside miss the closed disc. -/
theorem disjoint_of_isEmpty (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A.diagram (Canon.roundDisc o ρ) m)
    (h : L.IsFilling (.disc c r) e T point ends circle) [IsEmpty (Fin k)]
    {f : Fin A.diagram.numEdges} (hf : ¬InDisc A.diagram (Canon.roundDisc o ρ) f) :
    Disjoint (segment ℝ (A.diagram.tail f) (A.diagram.head f)) (Canon.roundDisc o ρ) :=
  disjoint_left.2 fun _ hx hxU =>
    hf (inDisc_of_mem_interior hfit hx (mem_interior_of_isEmpty himg h hx hxU))

/-- With nothing over the disc the drawing misses it. -/
theorem disjoint_of_overDisc_eq_empty
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (h0 : L.overDisc c r = ∅) (f : Fin A.diagram.numEdges) :
    Disjoint (segment ℝ (A.diagram.tail f) (A.diagram.head f)) (Canon.roundDisc o ρ) :=
  disjoint_left.2 fun _ hx hxU => by
    obtain ⟨y, hy, -⟩ := exists_overDisc_of_mem himg hx hxU
    exact (h0.subset hy).elim

/-- With a circle the inside is not empty. -/
theorem exists_inDisc_of_circle
    (hL : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A.diagram (Canon.roundDisc o ρ) m)
    (h : L.IsFilling (.disc c r) e T point ends circle) (h1 : 0 < T.numFreeCircles) :
    ∃ f, InDisc A.diagram (Canon.roundDisc o ρ) f := by
  obtain ⟨i, -, hin⟩ := h.isPiece.range_circle.subset
    (mem_range_self (f := circle) ⟨0, h1⟩)
  have hy : L.curve i 0 ∈ L.overDisc c r :=
    ⟨mem_iUnion.2 ⟨i, 0, rfl⟩, le_of_lt (α := ℝ) (hin 0).1⟩
  obtain ⟨f, hf, -⟩ := mem_iUnion₂.1 ((image_overDisc hL himg hfit).subset (mem_image_of_mem _ hy))
  exact ⟨f, hf⟩

/-- **With one circle the inside is one closed polygon.** -/
theorem reflTransGen_of_circle
    (hL : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A.diagram (Canon.roundDisc o ρ) m)
    (h : L.IsFilling (.disc c r) e T point ends circle) [IsEmpty (Fin T.numCrossings)]
    [IsEmpty (Fin k)] (h1 : T.numFreeCircles ≤ 1) {f f' : Fin A.diagram.numEdges}
    (hf : InDisc A.diagram (Canon.roundDisc o ρ) f)
    (hf' : InDisc A.diagram (Canon.roundDisc o ρ) f') :
    Relation.ReflTransGen (fun x y => A.diagram.tail y = A.diagram.head x) f f' := by
  have hsup := image_overDisc hL himg hfit
  have hS : _root_.IsPreconnected (Locality.insideSupport (Canon.roundDisc o ρ) A.diagram) :=
    hsup ▸ (isPreconnected_overDisc h h1).image _ (continuous_drawnPoint A).continuousOn
  have key := sameArc_of_isPreconnected (strictConvex_roundDisc o ρ) hfit
    (numCrossings_eq_of_crossingless himg hfit h) hS subset_rfl hf hf' (left_mem_segment ℝ _ _)
    (mem_biUnion hf (left_mem_segment ℝ _ _)) (left_mem_segment ℝ _ _)
    (mem_biUnion hf' (left_mem_segment ℝ _ _))
  induction key with
  | refl => exact .refl
  | @tail x y _ hstep ih =>
    refine (ih hstep.1).trans ?_
    rcases hstep.2.2 with hs | hs
    · exact .single hs
    · -- going round the polygon
      have hnext : nextEdge A.diagram y = x :=
        A.diagram.tail_injective ((tail_nextEdge y).trans hs.symm)
      obtain ⟨n, hn, hper⟩ :=
        Function.mem_periodicPts.1 (nextEdge_injective.mem_periodicPts (f := nextEdge A.diagram) y)
      obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
      have hl : (nextEdge A.diagram)^[l] x = y := by
        rw [← hnext, ← Function.iterate_succ_apply]
        exact hper
      rw [← hl]
      clear hl hper
      induction l with
      | zero => exact .refl
      | succ l ihl =>
        rw [Function.iterate_succ_apply']
        exact (ihl (by omega)).tail (tail_nextEdge _)

/-- The ends at the rim are different points of the plane. -/
theorem injective_drawnPoint_end (h : L.IsFilling (.disc c r) e T point ends circle) :
    Function.Injective fun j => drawnPoint A (e j).1 := by
  obtain ⟨-, -, θ, hθ, hθ', hθe⟩ := h.isPiece.isRimList
  have hr : r ≠ 0 := h.isPiece.proper.1.ne'
  intro i j hij
  have e₁ : planeProj (e i).1 = planeProj (e j).1 := A.chart.symm.injective hij
  have e₂ : ((e i).1 0, (e i).1 1) = ((e j).1 0, (e j).1 1) := e₁
  rw [hθe, hθe, Prod.mk.injEq, add_right_inj, add_right_inj, mul_right_inj' hr,
    mul_right_inj' hr] at e₂
  refine hθ.injective (sub_eq_zero.1 ((Real.cos_eq_one_iff_of_lt_of_lt (x := θ i - θ j)
    (by linarith [hθ' i j]) (by linarith [hθ' j i])).1 ?_))
  rw [Real.cos_sub, e₂.1, e₂.2]
  linear_combination Real.sin_sq_add_cos_sq (θ j)

/-- An end is a point of the rim under which the drawing runs in the disc. -/
theorem drawnPoint_end (hL : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A.diagram (Canon.roundDisc o ρ) m)
    (h : L.IsFilling (.disc c r) e T point ends circle) [IsEmpty (Fin T.numCrossings)] (j : Fin k) :
    drawnPoint A (e j).1 ∈ Locality.insideSupport (Canon.roundDisc o ρ) A.diagram ∧
      drawnPoint A (e j).1 ∉ interior (Canon.roundDisc o ρ) := by
  obtain ⟨S, -, hsub, hmem, -⟩ := h.exists_preconnected_join j
  refine ⟨(image_overDisc hL himg hfit).subset (mem_image_of_mem _ (hsub hmem)), ?_⟩
  obtain ⟨-, -, θ, -, -, hθe⟩ := h.isPiece.isRimList
  refine notMem_interior_symm h.isPiece.proper.1.ne' himg ?_
  show ¬ ((planeProj (e j).1).1 - c.1) ^ 2 + ((planeProj (e j).1).2 - c.2) ^ 2 < r ^ 2
  rw [show planeProj (e j).1 = ((e j).1 0, (e j).1 1) from rfl, hθe]
  simp [mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]

/-- **Four ends and no circle: two arcs, each from an end to the one joined with it.** -/
theorem exists_arcIndex_of_ends
    (hL : Adapted.CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    (himg : A.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (hfit : FitsDisc A.diagram (Canon.roundDisc o ρ) m)
    (ht : TouchesRimAtEnds A.diagram (Canon.roundDisc o ρ))
    (h : L.IsFilling (.disc c r) e T point ends circle) [IsEmpty (Fin T.numCrossings)]
    (h0 : T.numFreeCircles = 0) (hk : k = 4) :
    IsMoveShape A.diagram (Canon.roundDisc o ρ) m 2 0 ∧
    ∃ (Ls : Fin 2 → ℕ) (g : Fin 2 → ℕ → Fin A.diagram.numEdges)
      (hI : IsArcIndex A.diagram (Canon.roundDisc o ρ) Ls g),
      range hI.rimPoint = range (fun j => drawnPoint A (e j).1) ∧
      ∀ j x, hI.rimPoint x = drawnPoint A (e j).1 →
        hI.rimPoint (x.1, !x.2) = drawnPoint A (e (T.stateOtherEnd ∅ j)).1 := by
  set U := Canon.roundDisc o ρ
  set p := fun j => drawnPoint A (e j).1
  have hU := strictConvex_roundDisc o ρ
  have hn := numCrossings_eq_of_crossingless himg hfit h
  have hsup := image_overDisc hL himg hfit
  have hjoin : ∀ {S}, IsPreconnected S → S ⊆ L.overDisc c r → ∀ {f f'},
      InDisc A.diagram U f → InDisc A.diagram U f' → ∀ {y y'}, y ∈ S → y' ∈ S →
      drawnPoint A y ∈ segment ℝ (A.diagram.tail f) (A.diagram.head f) →
      drawnPoint A y' ∈ segment ℝ (A.diagram.tail f') (A.diagram.head f') →
      SameArc A.diagram U f f' := fun {S} hS hsub {f f'} hf hf' {y y'} hy hy' hs hs' =>
    sameArc_of_isPreconnected hU hfit hn (hS.image _ (continuous_drawnPoint A).continuousOn)
      ((image_mono hsub).trans hsup.subset) hf hf' hs (mem_image_of_mem _ hy) hs'
      (mem_image_of_mem _ hy')
  have hentry : ∀ f, InDisc A.diagram U f →
      ∃ x, IsEntry A.diagram U x ∧ SameArc A.diagram U x f := by
    intro f hf
    obtain ⟨y, hy, e'⟩ := exists_overDisc_of_mem himg (left_mem_segment ℝ _ _) hf.1
    obtain ⟨j, S, hS, hsub, hyS, hjS⟩ := exists_join_end h h0 hy
    obtain ⟨hmem, hni⟩ := drawnPoint_end hL himg hfit h j
    obtain ⟨f', hf', hs⟩ := mem_iUnion₂.1 hmem
    obtain ⟨x, hx, hxf⟩ := exists_entry_of_frontier hU ht hf' hs hni
    exact ⟨x, hx, hxf.trans (hjoin hS hsub hf' hf hjS hyS hs (e' ▸ left_mem_segment ℝ _ _))⟩
  set a := {f | IsEntry A.diagram U f}.ncard with ha
  have hnc : ∀ x : Fin A.diagram.numCrossings, ¬ m ≤ (x : ℕ) := fun x => by omega
  have hshape : IsMoveShape A.diagram U m a 0 :=
    ⟨hn, rfl, hentry, fun _ x hx => absurd hx (hnc x), fun _ x _ hx => absurd hx (hnc x)⟩
  obtain ⟨Ls, g, hI⟩ := exists_isArcIndex hshape
  have hrange : range hI.rimPoint = range p := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hseg : ∃ f, hI.rimPoint x ∈ segment ℝ (A.diagram.tail f) (A.diagram.head f) := by
        obtain ⟨i, _ | _⟩ := x
        exacts [⟨_, left_mem_segment ℝ _ _⟩, ⟨_, right_mem_segment ℝ _ _⟩]
      have hfr : hI.rimPoint x ∈ frontier U := by
        obtain ⟨i, _ | _⟩ := x
        exacts [mem_frontier_of_isEntry hfit (hI.isEntry i),
          mem_frontier_of_isExit hfit (hI.isExit i)]
      obtain ⟨y, hy, e'⟩ := exists_overDisc_of_mem himg hseg.choose_spec (hI.rimPoint_mem x)
      obtain ⟨j, rfl⟩ := exists_end_of_notMem_interior himg h hy (e' ▸ hfr.2)
      exact ⟨j, e'⟩
    · rintro _ ⟨j, rfl⟩
      obtain ⟨hmem, hni⟩ := drawnPoint_end hL himg hfit h j
      obtain ⟨f, hf, hs⟩ := mem_iUnion₂.1 hmem
      obtain ⟨i, l, hl, rfl⟩ := hI.cover f hf
      rcases eq_end_of_notMem_interior hU hf hs hni with e' | e'
      · obtain rfl := hI.eq_of_isEntry hl (isEntry_of_notMem_interior ht hf (e' ▸ hni))
        exact ⟨(i, false), e'.symm⟩
      · obtain rfl := hI.eq_of_isExit hl (isExit_of_notMem_interior ht hf (e' ▸ hni))
        exact ⟨(i, true), e'.symm⟩
  have hp : Function.Injective p := injective_drawnPoint_end h
  have hcard : a * 2 = 4 := by
    have := congrArg ncard hrange
    rwa [ncard_range_of_injective hI.rimPoint_injective, ncard_range_of_injective hp,
      Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_fin,
      hk] at this
  obtain rfl' : a = 2 := by omega
  refine ⟨rfl' ▸ hshape, ?_⟩
  clear_value a
  subst rfl'
  refine ⟨Ls, g, hI, hrange, fun j x hx => ?_⟩
  obtain ⟨S, hS, hsub, hjS, hjS'⟩ := h.exists_preconnected_join j
  obtain ⟨y, hy⟩ := hrange.symm.subset (mem_range_self (T.stateOtherEnd ∅ j))
  have hlast : ∀ x : Fin 2 × Bool, ∃ l < Ls x.1,
      hI.rimPoint x ∈ segment ℝ (A.diagram.tail (g x.1 l)) (A.diagram.head (g x.1 l)) := by
    rintro ⟨i, _ | _⟩
    exacts [⟨0, hI.length_pos i, left_mem_segment ℝ _ _⟩,
      ⟨_, Nat.sub_lt (hI.length_pos i) one_pos, right_mem_segment ℝ _ _⟩]
  obtain ⟨l, hl, hsx⟩ := hlast x
  obtain ⟨l', hl', hsy⟩ := hlast y
  have hxy : x.1 = y.1 := (hI.sameArc_iff hl hl').1
    (hjoin hS hsub (hI.inDisc _ _ hl) (hI.inDisc _ _ hl') hjS hjS' (hx ▸ hsx) (hy ▸ hsy : p _ ∈ _))
  have hne : x ≠ y := fun e' =>
    T.stateOtherEnd_ne ∅ j (hp (hy.symm.trans (e' ▸ hx)))
  rw [show (x.1, !x.2) = y from Prod.ext hxy (by
    have : x.2 ≠ y.2 := fun e' => hne (Prod.ext hxy e')
    revert this
    cases x.2 <;> cases y.2 <;> simp), hy]

/-- **Two such insides that agree outside and pair the ends differently** are numbered so that
the entries are the same and the exits exchanged. -/
theorem exists_exchanged {D D' : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {Ls Ls' : Fin 2 → ℕ}
    {g : Fin 2 → ℕ → Fin D.numEdges} {g' : Fin 2 → ℕ → Fin D'.numEdges}
    {hI : IsArcIndex D U Ls g} {hI' : IsArcIndex D' U Ls' g'} {ι : Type*} {p : ι → ℝ × ℝ}
    {σ σ' : ι → ι} {j₀ : ι} (hag : AgreeOutside D D' U m) (hne : σ' j₀ ≠ σ j₀)
    (hp : Function.Injective p) (hr : range hI.rimPoint = range p)
    (hr' : range hI'.rimPoint = range p)
    (hσ : ∀ j x, hI.rimPoint x = p j → hI.rimPoint (x.1, !x.2) = p (σ j))
    (hσ' : ∀ j x, hI'.rimPoint x = p j → hI'.rimPoint (x.1, !x.2) = p (σ' j)) :
    ∃ (Ls'' : Fin 2 → ℕ) (g'' : Fin 2 → ℕ → Fin D'.numEdges) (hI'' : IsArcIndex D' U Ls'' g''),
      ∀ x, hI''.rimPoint x = hI.rimPoint (MorseFlat.exchangeExits x) := by
  have hflag : ∀ x y, hI'.rimPoint y = hI.rimPoint x → y.2 = x.2 := by
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ e <;> try rfl
    · obtain ⟨e', hne', h'⟩ := hag.2.2.2.2.2.2.2.1.subset ⟨_, hI.not_inDisc_stub (i, false), rfl⟩
      have : D'.head e' = D'.head (g' j (Ls' j - 1)) :=
        ((Prod.mk.inj h').2.symm.trans (hI.head_stub_false i)).trans e.symm
      exact absurd (hI'.isExit j).1 (D'.head_injective this ▸ hne')
    · obtain ⟨e', hne', h'⟩ := hag.2.2.2.2.2.2.2.1.subset ⟨_, hI.not_inDisc_stub (i, true), rfl⟩
      have : D'.tail e' = D'.tail (g' j 0) :=
        ((Prod.mk.inj h').1.symm.trans (hI.tail_stub_true i)).trans e.symm
      exact absurd (hI'.isEntry j).1 (D'.tail_injective this ▸ hne')
  have hex : ∀ i, ∃ j, hI'.rimPoint (j, false) = hI.rimPoint (i, false) := fun i => by
    obtain ⟨⟨j, b⟩, hy⟩ := hr'.symm.subset (hr.subset (mem_range_self (i, false)))
    obtain rfl : b = false := hflag _ _ hy
    exact ⟨j, hy⟩
  choose f hf using hex
  have hfi : Function.Injective f := fun i i' h =>
    congrArg Prod.fst (hI.rimPoint_injective ((hf i).symm.trans ((congrArg _ (by rw [h])).trans
      (hf i'))))
  refine ⟨_, _, hI'.reindex (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)), ?_⟩
  rintro ⟨i, _ | _⟩
  · exact hf i
  show hI'.rimPoint (f i, true) = hI.rimPoint (1 - i, true)
  have hex : ∀ i, ∃ i', hI'.rimPoint (f i, true) = hI.rimPoint (i', true) := fun i => by
    obtain ⟨⟨i', b⟩, hy⟩ := hr.symm.subset (hr'.subset (mem_range_self (f i, true)))
    obtain rfl : true = b := hflag _ _ hy.symm
    exact ⟨i', hy.symm⟩
  choose t ht using hex
  rw [ht]
  suffices h : t i = 1 - i by rw [h]
  have hti : Function.Injective t := fun a b h => hfi (congrArg Prod.fst
    (hI'.rimPoint_injective ((ht a).trans
      ((congrArg (fun q => hI.rimPoint (q, true)) h).trans (ht b).symm))))
  -- equal exits would pair the ends alike
  by_contra hti'
  have hfix : ∀ l, t l = l := by
    have h01 := hti.ne (show (0 : Fin 2) ≠ 1 by decide)
    revert hti'
    generalize e₀ : t 0 = u₀ at h01
    generalize e₁ : t 1 = u₁ at h01
    fin_cases i <;> fin_cases u₀ <;> fin_cases u₁ <;> intro hti' <;>
      first
        | exact absurd rfl h01
        | exact absurd e₀ hti'
        | exact absurd e₁ hti'
        | (intro l; fin_cases l; exacts [e₀, e₁])
  have heq : ∀ x : Fin 2 × Bool, hI'.rimPoint (f x.1, x.2) = hI.rimPoint x := by
    rintro ⟨l, _ | _⟩
    exacts [hf l, (ht l).trans (by rw [hfix])]
  obtain ⟨x, hx⟩ := hr.symm.subset (mem_range_self j₀)
  refine hne (hp ((hσ' j₀ _ ((heq x).trans hx)).symm.trans ?_))
  exact (heq (x.1, !x.2)).trans (hσ j₀ x hx)

end FloerLinks.LocalMaps

end
