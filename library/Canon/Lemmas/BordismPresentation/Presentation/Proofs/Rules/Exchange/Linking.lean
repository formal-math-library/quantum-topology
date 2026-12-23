/-
Components linked by a handle of index one and by a configuration.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Square

/-!
# Linking through handles and configurations

A handle of index one links the components of its two feet to that of its belt and is injective on
the others.  In a configuration the first pair of points lies on the components of the feet of the
first handle and the second pair is linked to those of the feet of the second.  A configuration
may be read with either order in each pair.

## Main results

* `BordismPresentation.Surgery.IsBelt.mem_of_linked`, `IsBelt.mem_or_mem`: the fibres.
* `BordismPresentation.Surgery.StandsOn.of_linked`: two linked components are those of the feet.
* `IsConfiguration.standsOn`, `IsConfiguration.exists_standsOn`: linking in configurations.
* `IsConfiguration.congr`: configurations depend on the pairs of components alone.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

section Components

variable {X : Type*} [TopologicalSpace X] {x y z : X}

/-- Lying in one component is transitive. -/
theorem mem_connectedComponent_trans (h : y ∈ connectedComponent x)
    (h' : z ∈ connectedComponent y) : z ∈ connectedComponent x :=
  connectedComponent_eq h ▸ h'

end Components

/-- Two pairs of components which are equal as sets correspond in one of the two orders. -/
theorem forall_mem_or_forall_mem_not {X : Type*} [TopologicalSpace X] {p q : Bool → X}
    (h₁ : ∀ i, ∃ j, q i ∈ connectedComponent (p j))
    (h₂ : ∀ j, ∃ i, q i ∈ connectedComponent (p j)) :
    (∀ i, q i ∈ connectedComponent (p i)) ∨ ∀ i, q i ∈ connectedComponent (p (!i)) := by
  have e : ∀ {i j k}, q i ∈ connectedComponent (p j) → q i ∈ connectedComponent (p k) →
      p k ∈ connectedComponent (p j) := fun h h' =>
    mem_connectedComponent_trans h (mem_connectedComponent_symm h')
  by_cases he : p true ∈ connectedComponent (p false)
  · refine .inl fun i => ?_
    obtain ⟨j, hj⟩ := h₁ i
    cases i <;> cases j
    exacts [hj, mem_connectedComponent_trans he hj,
      mem_connectedComponent_trans (mem_connectedComponent_symm he) hj, hj]
  · obtain ⟨j, hj⟩ := h₁ false
    obtain ⟨k, hk⟩ := h₁ true
    obtain ⟨i₀, hi₀⟩ := h₂ false
    obtain ⟨i₁, hi₁⟩ := h₂ true
    cases j <;> cases k
    · exfalso
      cases i₁
      exacts [he (e hj hi₁), he (e hk hi₁)]
    · exact .inl fun i => by cases i; exacts [hj, hk]
    · exact .inr fun i => by cases i; exacts [hj, hk]
    · exfalso
      cases i₀
      exacts [he (e hi₀ hj), he (e hi₀ hk)]

variable {K L M : ClosedOrientedManifold 2} {x : L ⟶ M} {γ : C(Circle, M.carrier)}
  {z z' z'' : L.carrier} {w w' : M.carrier}

/-- A handle links every incoming point. -/
theorem IsBelt.exists_linked (hx : IsBelt x γ) (z : L.carrier) : ∃ w, Linked x z w :=
  Surgery.exists_linked (fun _ e => hx.isAscending e) z

/-- A handle links every outgoing point. -/
theorem IsBelt.exists_linked_out (hx : IsBelt x γ) (w : M.carrier) : ∃ z, Linked x z w :=
  (Piece.one γ hx).exists_linked_out one_ne_zero w

/-- A component away from the belt is linked to one. -/
theorem IsBelt.mem_of_linked (hx : IsBelt x γ) (h : Linked x z w) (h' : Linked x z' w)
    (hz : ¬Linked x z (γ 1)) : z' ∈ connectedComponent z := by
  obtain ⟨W, d, e, k, rfl, H, hγ, hd, hfib⟩ := hx.exists_feet
  by_contra hne
  obtain ⟨i, hi, -⟩ := hfib h h' hne
  exact hz ((hd i).congr (mem_connectedComponent_symm hi) mem_connectedComponent)

/-- The belt is linked to at most two components. -/
theorem IsBelt.mem_or_mem (hx : IsBelt x γ) (h : Linked x z (γ 1)) (h' : Linked x z' (γ 1))
    (h'' : Linked x z'' (γ 1)) (hne : z' ∉ connectedComponent z) :
    z'' ∈ connectedComponent z ∨ z'' ∈ connectedComponent z' := by
  obtain ⟨W, d, e, k, rfl, H, hγ, hd, hfib⟩ := hx.exists_feet
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨i, hi, hi'⟩ := hfib h h' hne
  obtain ⟨j, hj, hj'⟩ := hfib h h'' hcon.1
  obtain rfl | rfl : j = i ∨ j = !i := by cases i <;> cases j <;> simp
  · exact hcon.2 (mem_connectedComponent_trans hi' (mem_connectedComponent_symm hj'))
  · exact hne (mem_connectedComponent_trans hj (mem_connectedComponent_symm hi'))

/-- **Two linked components are those of the feet.** -/
theorem StandsOn.of_linked (hx : IsBelt x γ) {p : Bool → L.carrier}
    (hp : ∀ i, Linked x (p i) (γ 1)) (hne : p true ∉ connectedComponent (p false)) :
    StandsOn x γ p := fun z => by
  refine ⟨fun hz => ?_, fun ⟨i, hi⟩ => (hp i).congr hi mem_connectedComponent⟩
  rcases hx.mem_or_mem (hp false) (hp true) hz hne with h | h
  exacts [⟨false, h⟩, ⟨true, h⟩]

/-- The points on which a handle stands are linked to the belt. -/
theorem StandsOn.linked {p : Bool → L.carrier} (h : StandsOn x γ p) (i : Bool) :
    Linked x (p i) (γ 1) :=
  (h (p i)).2 ⟨i, mem_connectedComponent⟩

/-- A handle on feet in one component is injective on components. -/
theorem StandsOn.mem {p : Bool → L.carrier} (h : StandsOn x γ p) (hx : IsBelt x γ)
    (he : p true ∈ connectedComponent (p false)) (hz : Linked x z w) (hz' : Linked x z' w) :
    z' ∈ connectedComponent z := by
  have key : ∀ {u}, Linked x u (γ 1) → u ∈ connectedComponent (p false) := fun {u} hu => by
    obtain ⟨i, hi⟩ := (h u).1 hu
    cases i
    exacts [hi, mem_connectedComponent_trans he hi]
  by_cases hb : Linked x z (γ 1)
  · have hw : Linked x z' (γ 1) :=
      hz'.congr mem_connectedComponent (hz.mem hx.separated hb)
    exact mem_connectedComponent_trans (mem_connectedComponent_symm (key hb)) (key hw)
  · exact hx.mem_of_linked hz hz' hb

end BordismPresentation.Surgery

namespace BordismPresentation.Handle.FeetParts

open BordismPresentation.Surgery

variable {L M : ClosedOrientedManifold 2}

/-- The middle of a solid cylinder is linked to the ends. -/
theorem linked {W : BordismB L M}
    {F : Bool → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L.carrier}
    {e : L.carrier × I → W.carrier}
    {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
    (A : FeetParts W F e h) {w : M.carrier} {q} (hw : W.outEnd w = h q) (i : Bool) (v) :
    Surgery.Linked (Hom.mk W : L ⟶ M) (F i v) w := by
  refine ⟨W, rfl, ?_⟩
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have hi : h (endPoint i, v) = e (F i v, 1) := by
    cases i
    exacts [A.apply_zero v, A.apply_one v]
  have h1 : h (endPoint i, v) ∈ connectedComponent (W.outEnd w) :=
    (isPreconnected_range A.continuous).subset_connectedComponent ⟨q, hw.symm⟩ ⟨_, rfl⟩
  rw [connectedComponent_eq h1, hi]
  exact A.isEndCylinder.inEnd_mem_connectedComponent (F i v, 1)

/-- The feet of a top handle may be read in the other order. -/
theorem swap {W : BordismB L M}
    {F : Bool → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → L.carrier}
    {e : L.carrier × I → W.carrier}
    {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
    (A : FeetParts W F e h) :
    FeetParts W (fun i => F (!i)) e fun q => h (σ q.1, q.2) where
  continuous_feet i := A.continuous_feet _
  injective_feet p q hpq := by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1
      (A.injective_feet (a₁ := (!p.1, p.2)) (a₂ := (!q.1, q.2)) hpq)
    exact Prod.ext (Bool.not_inj h₁) h₂
  isEndCylinder := A.isEndCylinder
  continuous := A.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  injective := A.injective.comp (unitInterval.symm_bijective.injective.prodMap injective_id)
  union := by
    rw [show (fun q : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => h (σ q.1, q.2)) =
      h ∘ Prod.map σ id from rfl,
      (unitInterval.symm_bijective.surjective.prodMap surjective_id).range_comp]
    exact A.union
  apply_zero z := by simpa using A.apply_one z
  apply_one z := by simpa using A.apply_zero z
  meet q hq := by
    rcases A.meet _ hq with h' | h'
    · exact .inr (unitInterval.symm_bijective.injective (h'.trans unitInterval.symm_one.symm))
    · exact .inl (unitInterval.symm_bijective.injective (h'.trans unitInterval.symm_zero.symm))

end BordismPresentation.Handle.FeetParts

namespace BordismPresentation.Surgery

variable {K L M : ClosedOrientedManifold 2}

/-! ## Configurations -/

section Configuration

variable {x : K ⟶ L} {y : L ⟶ M} {a : C(Circle, L.carrier)} {b a' : C(Circle, M.carrier)}
  {pts pts' : Bool × Bool → K.carrier}

/-- **The first pair of a configuration.** -/
theorem IsConfiguration.standsOn (h : IsConfiguration x y a b a' pts) :
    StandsOn x a fun i => pts (false, i) := by
  obtain ⟨W₁, W₂, d, D, F, e₁, h₁, e₂, h₂, a₀, b₀, a₀', rfl, rfl, S, ha, -, -, hd⟩ := h
  have hc : a 1 ∈ connectedComponent (a₀ 1) :=
    mem_connectedComponent_of_sameCircle ha.symm
  intro z
  have hl : ∀ i, Linked (Hom.mk W₁ : K ⟶ L) (pts (false, i)) (a 1) := fun i =>
    (S.first.feetParts.linked (S.belt₁ 1) i ⟨0, by simp⟩).congr
      (mem_connectedComponent_symm (hd (false, i))) hc
  refine ⟨fun hz => ?_, fun ⟨i, hi⟩ => (hl i).congr hi mem_connectedComponent⟩
  by_contra hno
  push Not at hno
  obtain ⟨i, hi⟩ := S.first.connectedComponent_inEnd
    (mem_connectedComponent_trans (mem_connectedComponent_symm (hz.mem_rep rfl))
      ((hl false).mem_rep rfl)) fun hm => hno false (mem_connectedComponent_symm hm)
  exact hno i (mem_connectedComponent_trans (hd (false, i)) (mem_connectedComponent_symm hi))

/-- **The second pair of a configuration.** -/
theorem IsConfiguration.exists_standsOn (h : IsConfiguration x y a b a' pts) (hy : IsBelt y b) :
    ∃ l : Bool → L.carrier, (∀ i, Linked x (pts (true, i)) (l i)) ∧ StandsOn y b l := by
  obtain ⟨W₁, W₂, d, D, F, e₁, h₁, e₂, h₂, a₀, b₀, a₀', rfl, rfl, S, -, hb, -, hd⟩ := h
  let o : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨0, by simp⟩
  refine ⟨fun i => F i o, fun i => ?_, ?_⟩
  · refine Linked.congr (z := D i 0) ⟨W₁, rfl, ?_⟩ (mem_connectedComponent_symm (hd (true, i)))
      mem_connectedComponent
    rw [S.outEnd_feet i o]
    exact S.first.cylinder.inEnd_mem_connectedComponent (D i 0, 1)
  have hc : b 1 ∈ connectedComponent (b₀ 1) := mem_connectedComponent_of_sameCircle hb.symm
  have hl : ∀ i, Linked (Hom.mk W₂ : L ⟶ M) (F i o) (b 1) := fun i =>
    (S.second.linked (S.belt₂ 1) i o).congr mem_connectedComponent hc
  intro z
  refine ⟨fun hz => ?_, fun ⟨i, hi⟩ => (hl i).congr hi mem_connectedComponent⟩
  by_contra hno
  push Not at hno
  obtain ⟨d₂, J, ⟨hd₂, c, k, hc₂, hk, hki, hu, h0, h1, hm⟩, -, hFJ⟩ := S.origin
  have H : IsHandlePieces W₂ d₂ c k :=
    ⟨hd₂, hc₂, hk, hki, hu, fun i v => by cases i <;> simp [h0, h1], hm⟩
  have key : ∀ {u u'}, Linked (Hom.mk W₂ : L ⟶ M) u (b 1) → Linked (Hom.mk W₂ : L ⟶ M) u' (b 1) →
      u' ∉ connectedComponent u → ∃ i, d₂ i 0 ∈ connectedComponent u := fun hu hu' hne =>
    H.connectedComponent_inEnd (mem_connectedComponent_trans
      (mem_connectedComponent_symm (hu.mem_rep rfl)) (hu'.mem_rep rfl)) hne
  have h1z : F false o ∉ connectedComponent z := fun hm =>
    hno false (mem_connectedComponent_symm hm)
  by_cases he : F true o ∈ connectedComponent (F false o)
  · obtain ⟨i, hi⟩ := key hz (hl false) h1z
    obtain ⟨j, hj⟩ := key (hl false) hz fun hm => hno false hm
    have hJ : d₂ true 0 ∈ connectedComponent (d₂ false 0) := by
      have := (apply_mem_connectedComponent J (x := d₂ false 0) (y := d₂ true 0)).1
      refine this ?_
      rwa [show F true o = J (d₂ true 0) from hFJ true o,
        show F false o = J (d₂ false 0) from hFJ false o] at he
    have hall : ∀ i, d₂ i 0 ∈ connectedComponent (d₂ false 0) := fun i => by
      cases i
      exacts [mem_connectedComponent, hJ]
    exact h1z (mem_connectedComponent_trans (mem_connectedComponent_trans hi
      (mem_connectedComponent_trans (mem_connectedComponent_symm (hall i)) (hall j)))
        (mem_connectedComponent_symm hj))
  · obtain ⟨i, hi⟩ := (StandsOn.of_linked hy hl he z).1 hz
    exact hno i hi

/-- A configuration may be read with the first pair in the other order. -/
theorem IsConfiguration.swap_first (h : IsConfiguration x y a b a' pts) :
    IsConfiguration x y a b a' fun p => pts (p.1, bif p.1 then p.2 else !p.2) := by
  obtain ⟨W₁, W₂, d, D, F, e₁, h₁, e₂, h₂, a₀, b₀, a₀', hx, hy, S, ha, hb, ha', hd⟩ := h
  refine ⟨W₁, W₂, fun i => d (!i), D, F, e₁, fun q => h₁ (σ q.1, q.2), e₂, h₂, a₀, b₀, a₀', hx,
    hy, ⟨S.first.swap, S.second, S.isLocalDiffeomorph, ?_, S.outEnd_feet, S.origin, fun u => ?_,
      S.belt₂, S.lift⟩, ha, hb, ha', ?_⟩
  · rintro ⟨⟨c, i⟩, v⟩ ⟨⟨c', i'⟩, v'⟩ heq
    have := S.injective (a₁ := ((c, bif c then i else !i), v))
      (a₂ := ((c', bif c' then i' else !i'), v')) (by cases c <;> cases c' <;> exact heq)
    cases c <;> cases c' <;> simp_all
  · rw [S.belt₁]
    exact congrArg h₁ (Prod.ext (Subtype.ext (by norm_num [unitInterval.coe_symm_eq])) rfl)
  · rintro ⟨c, i⟩
    cases c
    exacts [hd (false, !i), hd (true, i)]

/-- A configuration may be read with the second pair in the other order. -/
theorem IsConfiguration.swap_second (h : IsConfiguration x y a b a' pts) :
    IsConfiguration x y a b a' fun p => pts (p.1, bif p.1 then !p.2 else p.2) := by
  obtain ⟨W₁, W₂, d, D, F, e₁, h₁, e₂, h₂, a₀, b₀, a₀', hx, hy, S, ha, hb, ha', hd⟩ := h
  obtain ⟨d₂, J, ⟨hd₂, c, k, hc₂, hk, hki, hu, h0, h1, hm⟩, hJ, hFJ⟩ := S.origin
  refine ⟨W₁, W₂, d, fun i => D (!i), fun i => F (!i), e₁, h₁, e₂, fun q => h₂ (σ q.1, q.2), a₀,
    b₀, a₀', hx, hy, ⟨S.first, S.second.swap, fun i => S.isLocalDiffeomorph _, ?_,
      fun i => S.outEnd_feet _, ⟨fun i => d₂ (!i), J, (IsHandlePieces.swap
        (⟨hd₂, hc₂, hk, hki, hu, fun i v => by cases i <;> simp [h0, h1], hm⟩ :
          IsHandlePieces W₂ d₂ c k)).isOneHandle, hJ, fun i => hFJ _⟩, S.belt₁, fun u => ?_,
      S.lift⟩, ha, hb, ha', ?_⟩
  · rintro ⟨⟨c, i⟩, v⟩ ⟨⟨c', i'⟩, v'⟩ heq
    have := S.injective (a₁ := ((c, bif c then !i else i), v))
      (a₂ := ((c', bif c' then !i' else i'), v')) (by cases c <;> cases c' <;> exact heq)
    cases c <;> cases c' <;> simp_all
  · rw [S.belt₂]
    exact congrArg h₂ (Prod.ext (Subtype.ext (by norm_num [unitInterval.coe_symm_eq])) rfl)
  · rintro ⟨c, i⟩
    cases c
    exacts [hd (false, i), hd (true, !i)]

/-- **Configurations depend on the two pairs of components alone.** -/
theorem IsConfiguration.congr (h : IsConfiguration x y a b a' pts)
    (h₁ : ∀ c i, ∃ j, pts' (c, i) ∈ connectedComponent (pts (c, j)))
    (h₂ : ∀ c j, ∃ i, pts' (c, i) ∈ connectedComponent (pts (c, j))) :
    IsConfiguration x y a b a' pts' := by
  -- with either order in each pair the components correspond
  have key : ∀ c, (∀ i, pts' (c, i) ∈ connectedComponent (pts (c, i))) ∨
      ∀ i, pts' (c, i) ∈ connectedComponent (pts (c, !i)) := fun c =>
    forall_mem_or_forall_mem_not (h₁ c) (h₂ c)
  have hfin : ∀ {q : Bool × Bool → K.carrier}, IsConfiguration x y a b a' q →
      (∀ p, pts' p ∈ connectedComponent (q p)) → IsConfiguration x y a b a' pts' := by
    rintro q ⟨W₁, W₂, d, D, F, e₁, k₁, e₂, k₂, a₀, b₀, a₀', hx, hy, S, ha, hb, ha', hd⟩ hq
    exact ⟨W₁, W₂, d, D, F, e₁, k₁, e₂, k₂, a₀, b₀, a₀', hx, hy, S, ha, hb, ha', fun p =>
      mem_connectedComponent_trans (mem_connectedComponent_symm (hq p)) (hd p)⟩
  rcases key false with hf | hf <;> rcases key true with ht | ht
  · exact hfin h fun p => by obtain ⟨_ | _, i⟩ := p; exacts [hf i, ht i]
  · exact hfin h.swap_second fun p => by obtain ⟨_ | _, i⟩ := p; exacts [hf i, ht i]
  · exact hfin h.swap_first fun p => by obtain ⟨_ | _, i⟩ := p; exacts [hf i, ht i]
  · exact hfin h.swap_first.swap_second fun p => by obtain ⟨_ | _, i⟩ := p; exacts [hf i, ht i]

end Configuration

end BordismPresentation.Surgery
