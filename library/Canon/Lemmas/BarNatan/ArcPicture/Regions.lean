/-
Strings in a disc with holes are determined by their ends and regions.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Connected
import Canon.Lemmas.BarNatan.ArcPicture.Surface
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.ArcStar
import Mathlib.Topology.Separation.Connected

/-!
# Strings in a disc with holes are determined by their ends and regions

Two systems of strings with the same ends are carried onto each other by a homeomorphism which fixes
the rim and matches the holes if their regions touch the circles in the same places.  When the
strings join all holes to the rim, this is a theorem on its own.  Otherwise some region touches two
circles which the strings do not join, and a string through this region, added to both systems,
changes no regions.

## Main results

* `Jordan.IsStrings.exists_places`: a region that touches circles not joined by the strings.
* `Jordan.IsStrings.mem_connectedComponentIn_cons_iff`: the added string cuts no region.
-/

open Set Metric Filter Topology

namespace Jordan

variable {κ ε : Type*} {g : Option κ → Circle → ℂ} {A : ε → Set ℂ} {a b : ε → Option κ × Circle}

/-- The holes and the rim with indices in `S`, and the strings that start there. -/
def stringPart (g : Option κ → Circle → ℂ) (A : ε → Set ℂ) (a : ε → Option κ × Circle)
    (S : Set (Option κ)) : Set ℂ :=
  (⋃ c ∈ S, rimHole g c) ∪ ⋃ e ∈ {e | (a e).1 ∈ S}, A e

theorem stringPart_union_compl (S : Set (Option κ)) :
    stringPart g A a S ∪ stringPart g A a Sᶜ = (⋃ c, rimHole g c) ∪ ⋃ e, A e := by
  refine Subset.antisymm (union_subset ?_ ?_) (union_subset ?_ ?_)
  · exact union_subset_union (iUnion₂_subset fun c _ => subset_iUnion _ c)
      (iUnion₂_subset fun e _ => subset_iUnion _ e)
  · exact union_subset_union (iUnion₂_subset fun c _ => subset_iUnion _ c)
      (iUnion₂_subset fun e _ => subset_iUnion _ e)
  · refine iUnion_subset fun c z hz => ?_
    by_cases hc : c ∈ S
    exacts [Or.inl (Or.inl (mem_iUnion₂.2 ⟨c, hc, hz⟩)),
      Or.inr (Or.inl (mem_iUnion₂.2 ⟨c, hc, hz⟩))]
  · refine iUnion_subset fun e z hz => ?_
    by_cases he : (a e).1 ∈ S
    exacts [Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, he, hz⟩)),
      Or.inr (Or.inr (mem_iUnion₂.2 ⟨e, he, hz⟩))]

namespace IsStrings

variable (h : IsStrings g A a b) {S : Set (Option κ)}

include h

theorem disjoint_stringPart (hS : ∀ e, (a e).1 ∈ S ↔ (b e).1 ∈ S) :
    Disjoint (stringPart g A a S) (stringPart g A a Sᶜ) := by
  refine disjoint_left.2 ?_
  rintro z (hz | hz) (hz' | hz') <;> obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz <;>
    obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 hz'
  · exact disjoint_left.1 (h.disjoint_rimHole fun e : c = d => hd (e ▸ hc)) hzc hzd
  · rcases h.eq_or_of_mem_rimHole hzd hzc with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hd hc, hd ((hS d).2 hc)]
  · rcases h.eq_or_of_mem_rimHole hzc hzd with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hd hc, hd ((hS c).1 hc)]
  · exact disjoint_left.1 (h.disjoint fun e : c = d => hd (e ▸ hc)) hzc hzd

theorem stringPart_subset_inside (hS : ∀ e, (a e).1 ∈ S ↔ (b e).1 ∈ S) (hn : none ∉ S) :
    stringPart g A a S ⊆ inside (range (g none)) := by
  have key : ∀ c ∈ S, rimHole g c ⊆ inside (range (g none)) := fun c hc => by
    cases c with
    | none => exact absurd hc hn
    | some i => exact h.cell_subset i
  refine union_subset (iUnion₂_subset key) (iUnion₂_subset fun e he z hz => ?_)
  by_cases hz' : z ∈ ({g (a e).1 (a e).2, g (b e).1 (b e).2} : Set ℂ)
  · rcases hz' with rfl | rfl
    exacts [key _ he (range_subset_rimHole g _ ⟨_, rfl⟩),
      key _ ((hS e).1 he) (range_subset_rimHole g _ ⟨_, rfl⟩)]
  · exact (h.inner_subset e ⟨hz, hz'⟩).1

/-- A string through one of the regions, added to the strings. -/
theorem cons {x y : Option κ × Circle} (hx : g x.1 x.2 ∉ ⋃ e, A e) (hy : g y.1 y.2 ∉ ⋃ e, A e)
    {L : Set ℂ} (hL : IsArc L (g x.1 x.2) (g y.1 y.2))
    (hLs : L ⊆ openStringSurface g A ∪ {g x.1 x.2, g y.1 y.2}) :
    IsStrings g (fun o : Option ε => o.elim L A) (fun o => o.elim x a) fun o => o.elim y b where
  continuous := h.continuous
  injective := h.injective
  cell_subset := h.cell_subset
  disjoint_cell := h.disjoint_cell
  isArc := by
    rintro (_ | e)
    exacts [hL, h.isArc e]
  inner := by
    rintro (_ | e)
    · intro z hz
      have hz' := (hLs hz.1).resolve_right hz.2
      exact ⟨hz'.1, fun h' => hz'.2 (Or.inl ((iUnion_subset fun i =>
        subset_iUnion (rimHole g) (some i)) h'))⟩
    · exact h.inner e
  disjoint := by
    have key : ∀ e, Disjoint L (A e) := fun e => disjoint_left.2 fun z hz hze => by
      rcases hLs hz with h' | rfl | rfl
      exacts [h'.2 (Or.inr (mem_iUnion.2 ⟨e, hze⟩)), hx (mem_iUnion.2 ⟨e, hze⟩),
        hy (mem_iUnion.2 ⟨e, hze⟩)]
    rintro (_ | e) (_ | f) hef
    exacts [absurd rfl hef, key f, (key e).symm, h.disjoint fun e => hef (congrArg some e)]

variable [Finite ε]

/-- Every circle has free points. -/
theorem exists_notMem (c : Option κ) : ∃ t, g c t ∉ ⋃ e, A e := by
  have : Nontrivial Circle := ⟨_, _, Circle.exp_pi_ne_one⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  have hfin : (range a ∪ range b).Finite := (finite_range a).union (finite_range b)
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := ((infinite_range_of_injective
    (Prod.mk_right_injective c : Function.Injective fun t : Circle => (c, t))).sdiff hfin).nonempty
  refine ⟨t, fun h' => ht ?_⟩
  obtain ⟨e, he | he⟩ := (h.place_mem_iff (x := (c, t))).1 h'
  exacts [Or.inl ⟨e, he⟩, Or.inr ⟨e, he⟩]

theorem isPreconnected_compl_iUnion : IsPreconnected (⋃ e, A e)ᶜ :=
  (FurtherProofs.ContactClass.isLogTrivial_iUnion (x := 0) (fun e => (h.isArc e).isLogTrivial)
    (fun e => (h.isArc e).isClosed) fun e f hef => by
      simp [(h.disjoint hef).inter_eq]).isPreconnected_compl h.isCompact_iUnion_strings

variable [Finite κ]

theorem isCompact_stringPart (S : Set (Option κ)) : IsCompact (stringPart g A a S) :=
  ((toFinite S).isCompact_biUnion fun c _ => h.isCompact_rimHole c).union
    ((toFinite _).isCompact_biUnion fun e _ => (h.isArc e).isCompact)

/-- **Regions between parts.**  If no string leaves the set `S` of holes, some region touches a hole
in `S` and a circle off `S`. -/
theorem exists_places (hS : ∀ e, (a e).1 ∈ S ↔ (b e).1 ∈ S) (hne : S.Nonempty) (hn : none ∉ S) :
    ∃ x y : Option κ × Circle, x.1 ∈ S ∧ y.1 ∉ S ∧ g x.1 x.2 ∉ ⋃ e, A e ∧ g y.1 y.2 ∉ ⋃ e, A e ∧
      g y.1 y.2 ∈ connectedComponentIn (stringSurface g A) (g x.1 x.2) := by
  have hne' : ∀ {S : Set (Option κ)}, S.Nonempty → (stringPart g A a S).Nonempty := fun ⟨c, hc⟩ =>
    ⟨g c 1, Or.inl (mem_iUnion₂.2 ⟨c, hc, range_subset_rimHole g c ⟨1, rfl⟩⟩)⟩
  have hd := h.disjoint_stringPart hS
  obtain ⟨z, hz, h1, h2⟩ := exists_connectedComponentIn_touching (h.isCompact_stringPart S)
    (h.isCompact_stringPart Sᶜ) hd (hne' hne) (hne' ⟨none, hn⟩)
  rw [stringPart_union_compl] at hz h1 h2
  set K := (⋃ c, rimHole g c) ∪ ⋃ e, A e
  set C := connectedComponentIn Kᶜ z
  have hCK : C ⊆ Kᶜ := connectedComponentIn_subset _ _
  have hJK : range (g none) ⊆ K := fun w hw => Or.inl (mem_iUnion.2 ⟨none, hw⟩)
  have hCU : C ⊆ openStringSurface g A := by
    obtain ⟨p, hpC, hp⟩ := h1
    obtain ⟨w, hw, hwC⟩ := mem_closure_iff.1 hpC _ (h.isJordanCurve none).isOpen_inside
      (h.stringPart_subset_inside hS hn hp)
    exact fun u hu => ⟨subset_inside_of_isPreconnected isPreconnected_connectedComponentIn
      (disjoint_left.2 fun v hv hv' => hCK hv (hJK hv')) hwC hw hu, hCK hu⟩
  have key : ∀ T : Set (Option κ), (∀ e, (a e).1 ∈ T ↔ (b e).1 ∈ T) →
      (closure C ∩ stringPart g A a T).Nonempty →
      ∃ x : Option κ × Circle, x.1 ∈ T ∧ g x.1 x.2 ∉ ⋃ e, A e ∧ g x.1 x.2 ∈ closure C := by
    intro T hT ⟨p, hpC, hpT⟩
    have hKX : K = ⋃ i, Sum.elim (rimHole g) A i := by
      rw [iUnion_sum]
      rfl
    have hKT : stringPart g A a T ∪ stringPart g A a Tᶜ = K := stringPart_union_compl T
    obtain ⟨P, Q, hP, hPc, hQ, hPQ, hun, hpP, hX⟩ := exists_isPreconnected_isCompact
      (X := Sum.elim (rimHole g) A) (p := p)
      (by rintro (c | e); exacts [h.isCompact_rimHole c, (h.isArc e).isCompact])
      (by rintro (c | e); exacts [h.isPreconnected_rimHole c, (h.isArc e).isPreconnected])
      (by rw [← hKX, ← hKT]; exact Or.inl hpT)
    rw [← hKX] at hun
    have hPT : Disjoint P (stringPart g A a Tᶜ) := by
      refine disjoint_left.2 fun w hw hwT => ?_
      obtain ⟨v, -, hv⟩ := isPreconnected_closed_iff.1 hPc _ _ (h.isCompact_stringPart T).isClosed
        (h.isCompact_stringPart Tᶜ).isClosed (hKT ▸ hun ▸ subset_union_left) ⟨p, hpP, hpT⟩
        ⟨w, hw, hwT⟩
      exact disjoint_left.1 (h.disjoint_stringPart hT) hv.1 hv.2
    have hPN : (P \ ⋃ e, A e).Nonempty := by
      obtain ⟨c, hc⟩ : ∃ c, rimHole g c ⊆ P := by
        have hpK : p ∈ K := hun ▸ Or.inl hpP
        rw [hKX] at hpK
        obtain ⟨c | e, hi⟩ := mem_iUnion.1 hpK
        · exact ⟨c, hX (Sum.inl c) ⟨p, hi, hpP⟩⟩
        · exact ⟨(a e).1, hX (Sum.inl _) ⟨_, range_subset_rimHole g _ ⟨(a e).2, rfl⟩,
            hX (Sum.inr e) ⟨p, hi, hpP⟩ (h.isArc e).left_mem⟩⟩
      obtain ⟨t, ht⟩ := h.exists_notMem c
      exact ⟨g c t, hc (range_subset_rimHole g c ⟨t, rfl⟩), ht⟩
    have hzK : z ∉ P ∪ Q := hun ▸ hz
    have hC : connectedComponentIn (P ∪ Q)ᶜ z = C := by rw [hun]
    obtain ⟨q, hqC, hqP, hqA⟩ := exists_mem_closure_diff hP hPc hQ hPQ h.isPreconnected_compl_iUnion
      hPN hzK (fun h' => hz (Or.inr h')) ⟨p, hC ▸ hpC, hpP⟩
    rw [hC] at hqC
    obtain ⟨c, hc⟩ := mem_iUnion.1 ((show q ∈ K from hun ▸ Or.inl hqP).resolve_right hqA)
    obtain ⟨t, rfl⟩ : q ∈ range (g c) := by
      cases c with
      | none => exact hc
      | some i =>
        refine hc.resolve_left fun h' => ?_
        obtain ⟨w, hw, hwC⟩ := mem_closure_iff.1 hqC _ (h.isJordanCurve _).isOpen_inside h'
        exact hCK hwC (Or.inl (mem_iUnion.2 ⟨some i, inside_subset_cell _ hw⟩))
    exact ⟨(c, t), by_contra fun hcT => disjoint_left.1 hPT hqP
      (Or.inl (mem_iUnion₂.2 ⟨c, hcT, hc⟩)), hqA, hqC⟩
  obtain ⟨x, hxS, hxA, hxC⟩ := key S hS h1
  obtain ⟨y, hyS, hyA, hyC⟩ := key Sᶜ (fun e => not_congr (hS e)) h2
  refine ⟨x, y, hxS, hyS, hxA, hyA, ?_⟩
  have hpre : IsPreconnected (insert (g x.1 x.2) (insert (g y.1 y.2) C)) :=
    isPreconnected_connectedComponentIn.subset_closure
      ((subset_insert _ _).trans (subset_insert _ _))
      (insert_subset hxC (insert_subset hyC subset_closure))
  exact hpre.subset_connectedComponentIn (mem_insert _ _)
    (insert_subset (h.mem_stringSurface hxA) (insert_subset (h.mem_stringSurface hyA)
      (hCU.trans openStringSurface_subset))) (mem_insert_of_mem _ (mem_insert _ _))

/-- **The added string cuts no region.**  A string between circles which the strings do not join
leaves the regions as they are. -/
theorem mem_connectedComponentIn_cons_iff (hS : ∀ e, (a e).1 ∈ S ↔ (b e).1 ∈ S)
    {x y : Option κ × Circle} (hxS : x.1 ∈ S) (hyS : y.1 ∉ S) (hx : g x.1 x.2 ∉ ⋃ e, A e)
    (hy : g y.1 y.2 ∉ ⋃ e, A e) {L : Set ℂ} (hL : IsArc L (g x.1 x.2) (g y.1 y.2))
    (hLs : L ⊆ openStringSurface g A ∪ {g x.1 x.2, g y.1 y.2}) {u v : Option κ × Circle}
    (hu : g u.1 u.2 ∉ ⋃ o : Option ε, o.elim L A) (hv : g v.1 v.2 ∉ ⋃ o : Option ε, o.elim L A) :
    g v.1 v.2 ∈ connectedComponentIn (stringSurface g fun o : Option ε => o.elim L A) (g u.1 u.2) ↔
      g v.1 v.2 ∈ connectedComponentIn (stringSurface g A) (g u.1 u.2) := by
  have h' := h.cons hx hy hL hLs
  have hun : (⋃ o : Option ε, o.elim L A) = L ∪ ⋃ e, A e := iUnion_option _
  have hsub : stringSurface g (fun o : Option ε => o.elim L A) ⊆ stringSurface g A := by
    refine sdiff_subset_sdiff_right (union_subset_union_right _ ?_)
    rw [hun]
    exact subset_union_right
  refine ⟨fun huv => connectedComponentIn_mono _ hsub huv, fun huv => ?_⟩
  obtain ⟨z, hz, hzu, -⟩ := h'.exists_mem_connectedComponentIn hu
  obtain ⟨w, hw, hwv, -⟩ := h'.exists_mem_connectedComponentIn hv
  set K := (⋃ c, rimHole g c) ∪ ⋃ e, A e
  have hK : stringPart g A a S ∪ stringPart g A a Sᶜ = K := stringPart_union_compl S
  have hU : openStringSurface g (fun o : Option ε => o.elim L A) =
      inside (range (g none)) \ (K ∪ L) := by
    rw [openStringSurface, hun, union_comm L, ← union_assoc]
  have hUA : openStringSurface g (fun o : Option ε => o.elim L A) ⊆ openStringSurface g A := by
    rw [hU]
    exact sdiff_subset_sdiff_right subset_union_left
  rw [hU] at hz hw
  have hzw : w ∈ connectedComponentIn (openStringSurface g A) z := by
    refine h.mem_connectedComponentIn_openStringSurface (hUA (hU ▸ hz)) (hUA (hU ▸ hw)) ?_
    rw [← connectedComponentIn_eq (connectedComponentIn_mono _ hsub hzu),
      connectedComponentIn_eq huv]
    exact connectedComponentIn_mono _ hsub hwv
  have hxK : g x.1 x.2 ∈ stringPart g A a S :=
    Or.inl (mem_iUnion₂.2 ⟨x.1, hxS, range_subset_rimHole g _ ⟨x.2, rfl⟩⟩)
  have hyK : g y.1 y.2 ∈ stringPart g A a Sᶜ :=
    Or.inl (mem_iUnion₂.2 ⟨y.1, hyS, range_subset_rimHole g _ ⟨y.2, rfl⟩⟩)
  have hd := h.disjoint_stringPart hS
  have hLK : ∀ p ∈ L, p ∈ K → p = g x.1 x.2 ∨ p = g y.1 y.2 := fun p hp hpK =>
    (hLs hp).resolve_left fun h' => h'.2 hpK
  have hw' := mem_connectedComponentIn_union_bridge (h.isCompact_stringPart S)
    (h.isCompact_stringPart Sᶜ) hd hL
    (Subset.antisymm (fun p hp => (hLK p hp.2 (hK ▸ Or.inl hp.1)).resolve_right fun e =>
      disjoint_left.1 hd hp.1 (e ▸ hyK)) (singleton_subset_iff.2 ⟨hxK, hL.left_mem⟩))
    (Subset.antisymm (fun p hp => (hLK p hp.2 (hK ▸ Or.inr hp.1)).resolve_left fun e =>
      disjoint_left.1 hd hxK (e ▸ hp.1)) (singleton_subset_iff.2 ⟨hyK, hL.right_mem⟩))
    (fun h' => hz.2 (Or.inr h')) (fun h' => hw.2 (Or.inr h'))
    (connectedComponentIn_mono _ (hK ▸ fun p hp => hp.2) hzw)
  rw [hK] at hw'
  have hCs : connectedComponentIn (K ∪ L)ᶜ z ⊆ stringSurface g fun o : Option ε => o.elim L A := by
    refine Subset.trans (fun p hp => ?_) openStringSurface_subset
    rw [hU]
    have hC := connectedComponentIn_subset (K ∪ L)ᶜ z
    exact ⟨subset_inside_of_isPreconnected isPreconnected_connectedComponentIn
      (disjoint_left.2 fun q hq hqJ => hC hq (Or.inl (Or.inl (mem_iUnion.2 ⟨none, hqJ⟩))))
      (mem_connectedComponentIn hz.2) hz.1 hp, hC hp⟩
  have hzw' : w ∈ connectedComponentIn (stringSurface g fun o : Option ε => o.elim L A) z :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz.2)
      hCs hw'
  rw [connectedComponentIn_eq hzu, connectedComponentIn_eq hzw', ← connectedComponentIn_eq hwv]
  exact mem_connectedComponentIn (h'.mem_stringSurface hv)

/-- **Strings are determined by their ends and regions.**  Two systems of strings with the same rim
and the same ends are carried onto each other by a homeomorphism which fixes the rim and matches the
holes, if points of the circles in one region of the first system are in one region of the second
one. -/
theorem exists_homeomorph_of_regions {g' : Option κ → Circle → ℂ} {A' : ε → Set ℂ}
    (h' : IsStrings g' A' a b) (hg : g none = g' none)
    (hor : ∀ i, ∃ H : ℂ ≃ₜ ℂ, (∀ z ∉ inside (range (g none)), H z = z) ∧
      ∀ t, H (g (some i) t) = g' (some i) t)
    (hreg : ∀ x y : Option κ × Circle,
      g y.1 y.2 ∈ connectedComponentIn (stringSurface g A) (g x.1 x.2) →
        g' y.1 y.2 ∈ connectedComponentIn (stringSurface g' A') (g' x.1 x.2)) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ z ∉ inside (range (g none)), F z = z) ∧
      (∀ i t, F (g (some i) t) = g' (some i) t) ∧ ∀ e, F '' A e = A' e := by
  induction hn : {S : Set (Option κ) | ∀ e, (a e).1 ∈ S ↔ (b e).1 ∈ S}.ncard using
    Nat.strong_induction_on generalizing ε A A' a b with
  | h n ih =>
    by_cases hc : ∀ S : Set (Option κ), S.Nonempty → none ∉ S → ∃ e, ¬((a e).1 ∈ S ↔ (b e).1 ∈ S)
    · exact h.exists_homeomorph h' hg hor hc
    · push Not at hc
      obtain ⟨S, hne, hnone, hS⟩ := hc
      obtain ⟨x, y, hxS, hyS, hx, hy, hxy⟩ := h.exists_places hS hne hnone
      have hx' : g' x.1 x.2 ∉ ⋃ e, A' e := by rwa [h'.place_mem_iff, ← h.place_mem_iff]
      have hy' : g' y.1 y.2 ∉ ⋃ e, A' e := by rwa [h'.place_mem_iff, ← h.place_mem_iff]
      have hxyne : x ≠ y := fun e => hyS (e ▸ hxS)
      obtain ⟨L, hL, hLs⟩ := h.exists_isArc hxyne hx hy hxy
      obtain ⟨L', hL', hLs'⟩ := h'.exists_isArc hxyne hx' hy' (hreg x y hxy)
      have k := h.cons hx hy hL hLs
      have k' := h'.cons hx' hy' hL' hLs'
      have hlt : {T : Set (Option κ) | ∀ o : Option ε,
          (o.elim x a).1 ∈ T ↔ (o.elim y b).1 ∈ T}.ncard < n := by
        rw [← hn]
        exact ncard_lt_ncard ⟨fun T hT e => hT (some e), fun hsub => hyS ((hsub hS none).1 hxS)⟩
          (toFinite _)
      obtain ⟨F, hF, hFg, hFA⟩ := ih _ hlt k k' (fun u v huv => by
        have hmem : ∀ {w : Option κ × Circle},
            g w.1 w.2 ∈ (stringSurface g fun o : Option ε => o.elim L A) →
            g w.1 w.2 ∉ ⋃ o : Option ε, o.elim L A := fun hw hw' => hw.2 (Or.inr hw')
        have hu := hmem (connectedComponentIn_nonempty_iff.1 ⟨_, huv⟩)
        have hv := hmem (connectedComponentIn_subset _ _ huv)
        rw [h'.mem_connectedComponentIn_cons_iff hS hxS hyS hx' hy' hL' hLs'
          (by rwa [k'.place_mem_iff, ← k.place_mem_iff])
          (by rwa [k'.place_mem_iff, ← k.place_mem_iff])]
        exact hreg u v
          ((h.mem_connectedComponentIn_cons_iff hS hxS hyS hx hy hL hLs hu hv).1 huv)) rfl
      exact ⟨F, hF, hFg, fun e => hFA (some e)⟩

end IsStrings

end Jordan
