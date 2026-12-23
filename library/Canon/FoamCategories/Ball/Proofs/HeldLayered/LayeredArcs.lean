/-
The arcs at the two times of a layered Morse window, with common slots for their legs.
-/
import Canon.FoamCategories.Ball.Proofs.HeldLayered.Slots
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.LayeredExtremum
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Listing

/-!
# The arcs of a layered window

At the two times of a layered Morse window the slices have descending arcs, with a circle on one
side of an extremum, through the numbered ends on the rim.  The ends carried along the rim keep
their layers, so that the arcs have common slots, and they pair the ends alike but for the four
ends of a saddle.

## Main definitions

* `FloerLinks.HeldLayered.IsSaddlePairing`: ends paired as on the two sides of a saddle.

## Main results

* `Canon.LinkCobordism.IsLayeredWindow.exists_saddleArcs`: the arcs about a saddle.
* `Canon.LinkCobordism.IsLayeredWindow.exists_extremumArcs`: the arcs about an extremum.
-/

noncomputable section

open Set

namespace FloerLinks.HeldLayered

variable {m m' n : ℕ}

/-- The arcs pair the ends alike outside the level `k`; of its four ends the first family joins
those on one side and the second those on different sides. -/
structure IsSaddlePairing (σ : Fin n ≃ Fin m × Bool) (σ' : Fin n ≃ Fin m' × Bool) (key : Fin n → ℕ)
    (k : ℕ) (side : Fin n → Bool) : Prop where
  /-- Four ends are in the level. -/
  card_level : (Finset.univ.filter fun i => key i = k).card = 4
  /-- Outside the level ends of one key are on one arc of either family. -/
  alike : ∀ i l, key i ≠ k → key l = key i → (σ l).1 = (σ i).1 ∧ (σ' l).1 = (σ' i).1
  /-- An arc of the first family stays in its level. -/
  key_eq : ∀ i l, (σ l).1 = (σ i).1 → key l = key i
  /-- An arc of the second family stays in its level. -/
  key_eq' : ∀ i l, (σ' l).1 = (σ' i).1 → key l = key i
  /-- The first family joins the ends on one side. -/
  side_iff : ∀ i l, key i = k → key l = k → (side i = side l ↔ (σ i).1 = (σ l).1)
  /-- The second family joins ends on different sides. -/
  side_ne : ∀ i l, key i = k → (σ' l).1 = (σ' i).1 → l ≠ i → side l ≠ side i

variable {L L' : Canon.Link} {c : ℝ × ℝ} {r : ℝ}

/-- Common slots serve the families in either order. -/
theorem CommonSlots.symm {A : L.DescendingArcs c r m} {A' : L'.DescendingArcs c r m'}
    {σ : Fin n ≃ Fin m × Bool} {σ' : Fin n ≃ Fin m' × Bool} {p : Equiv.Perm (Fin n)}
    (h : CommonSlots A A' σ σ' p) : CommonSlots A' A σ' σ p :=
  ⟨h.unlinked', h.unlinked, fun i l hne he => (h.below_eq i l hne he).symm⟩

end FloerLinks.HeldLayered

namespace Canon.LinkCobordism

open FloerLinks.HeldLayered Canon.Link.DescendingArcs

variable {L₀ L₁ U V : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b t : ℝ} {n : ℕ}
  {ℓ : Finset ℝ} {k : ℕ} {e e' : Fin n → PictureEnd}

/-- The pieces at one time of a window keep their layers. -/
private theorem layer_piece (ht : t ∈ Icc a b) (hℓ : ∀ q ∈ T.columnPiece c r a b, q.1 2 ∉ ℓ)
    {m : ℕ} {closed : Finset (Fin m)} {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : T.IsSteadyListing t c r closed γ) (i : Fin m) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    layer ℓ (γ i u 2) = layer ℓ (γ i 0 2) :=
  layer_eq_of_continuousOn isPreconnected_Icc (hγ.1.continuousOn i)
    (fun x hx => by
      have := hγ.1.cover.symm.subset (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
      exact hℓ (γ i x, t) ⟨this.1, this.2, ht⟩)
    hu (left_mem_Icc.2 zero_le_one)

/-- The arcs of a pair listing, with the layers of their ends and the points between. -/
private theorem IsPairListing.exists_levelArcs {m : ℕ}
    {γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)} {i₀ i₁ : Fin m}
    (h : T.IsPairListing t c r ℓ k γ i₀ i₁) (hw : T.IsWindow c r a b) (ht : t ∈ Icc a b)
    (hℓ : ∀ q ∈ T.columnPiece c r a b, q.1 2 ∉ ℓ) (hU : T.IsSliceAt t U)
    (he : U.IsRimList c r e) :
    ∃ (A : U.DescendingArcs c r m) (σ : Fin n ≃ Fin m × Bool),
      (∀ i, e i = (U.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2)) ∧
      (∀ i, layer ℓ ((e i).1 2) = layer ℓ (γ (σ i).1 0 2)) ∧
      (∀ i j, i < j → layer ℓ (γ i 0 2) < layer ℓ (γ j 0 2) ∨
        layer ℓ (γ i 0 2) = k ∧ layer ℓ (γ j 0 2) = k) ∧
      (∀ j, layer ℓ (γ j 0 2) = k ↔ j = i₀ ∨ j = i₁) ∧
      (∀ j, U.curve (A.comp j) '' Icc (A.lo j) (A.hi j) = γ j '' Icc 0 1) ∧
      ∀ i, (e i).1 = γ (σ i).1 0 ∨ (e i).1 = γ (σ i).1 1 := by
  obtain ⟨A, hA⟩ := IsSteadyListing.exists_descendingArcs h.steady hU hw.radius_pos
    (fun p hp hpt => hw.rim_transverse p hp (hpt.symm ▸ ht))
    (fun p hp q hq hpt => hw.rim_injective p hp q hq (hpt.symm ▸ ht))
  obtain ⟨σ, hσ⟩ := A.exists_endEquiv he
  have hend : ∀ i, (e i).1 = γ (σ i).1 0 ∨ (e i).1 = γ (σ i).1 1 := fun i => by
    rw [hσ i]
    rcases mem_insert_iff.1 (A.endParam_mem (σ i)) with g | g <;>
      rcases (hA (σ i).1).2 with ⟨f, f'⟩ | ⟨f, f'⟩ <;> rw [g]
    exacts [.inl f, .inr f, .inr f', .inl f']
  refine ⟨A, σ, hσ, fun i => ?_, fun i j hij => ?_, fun j => ⟨fun hj => ?_, ?_⟩,
    fun j => (hA j).1, hend⟩
  · rcases hend i with g | g <;> rw [g]
    exact layer_piece ht hℓ h.steady _ (right_mem_Icc.2 zero_le_one)
  · rcases h.layer_lt i j hij with g | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl g, .inr ⟨h.layer_fst, h.layer_snd⟩, .inr ⟨h.layer_snd, h.layer_fst⟩]
  · by_contra hne
    rw [not_or] at hne
    rcases lt_or_gt_of_ne hne.1 with g | g <;>
      rcases h.layer_lt _ _ g with f | ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩
    exacts [f.ne (hj.trans h.layer_fst.symm), hne.1 f₁, hne.2 f₁,
      f.ne (h.layer_fst.trans hj.symm), hne.2 f₂, hne.1 f₂]
  · rintro (rfl | rfl)
    exacts [h.layer_fst, h.layer_snd]

/-- The side of a saddle where its two arcs are apart and the side where they cross the line. -/
private theorem exists_saddleArcs_aux (hw : T.IsWindow c r a b)
    (hℓ : ∀ q ∈ T.columnPiece c r a b, q.1 2 ∉ ℓ) (v : ℝ × ℝ →L[ℝ] ℝ) (y : ℝ)
    {τ τ' : ℝ} (hτ : τ ∈ Icc a b) (hτ' : τ' ∈ Icc a b) (hU : T.IsSliceAt τ U)
    (hV : T.IsSliceAt τ' V) (he : U.IsRimList c r e) (he' : V.IsRimList c r e')
    (hkey : ∀ i, layer ℓ ((e i).1 2) = layer ℓ ((e' i).1 2))
    (hside : ∀ i, layer ℓ ((e i).1 2) = k →
      (y < v ((e i).1 0, (e i).1 1) ↔ y < v ((e' i).1 0, (e' i).1 1)))
    (hA : ∃ (m : ℕ) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (i₀ i₁ : Fin m),
      T.IsPairListing τ c r ℓ k γ i₀ i₁ ∧ (∀ s ∈ Icc (0 : ℝ) 1, y < v (γ i₀ s 0, γ i₀ s 1)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, v (γ i₁ s 0, γ i₁ s 1) < y)
    (hB : ∃ (m : ℕ) (γ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)) (i₀ i₁ : Fin m),
      T.IsPairListing τ' c r ℓ k γ i₀ i₁ ∧
        ∀ i, i = i₀ ∨ i = i₁ → InjOn (fun s => (γ i s 0, γ i s 1)) (Icc 0 1) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, T.HasNoVerticalTangent (γ i s, τ')) ∧
          (v (γ i 0 0, γ i 0 1) - y) * (v (γ i 1 0, γ i 1 1) - y) < 0) :
    ∃ (m m' : ℕ) (A : U.DescendingArcs c r m) (σ : Fin n ≃ Fin m × Bool)
      (A' : V.DescendingArcs c r m') (σ' : Fin n ≃ Fin m' × Bool) (p : Equiv.Perm (Fin n))
      (key : Fin n → ℕ) (side : Fin n → Bool),
      (∀ i, e i = (U.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2)) ∧
      (∀ i, e' i = (V.curve (A'.comp (σ' i).1) (A'.endParam (σ' i)), (σ' i).2)) ∧
      CommonSlots A A' σ σ' p ∧ IsSaddlePairing σ σ' key k side := by
  classical
  obtain ⟨m, γ, i₀, i₁, hγ, hpos, hneg⟩ := hA
  obtain ⟨m', γ', j₀, j₁, hγ', hcross⟩ := hB
  obtain ⟨A, σ, hσ, hμ, hlt, hk, himg, hend⟩ := hγ.exists_levelArcs hw hτ hℓ hU he
  obtain ⟨A', σ', hσ', hμ', hlt', hk', himg', hend'⟩ := hγ'.exists_levelArcs hw hτ' hℓ hV he'
  let key : Fin n → ℕ := fun i => layer ℓ ((e i).1 2)
  let side : Fin n → Bool := fun i => decide (y < v ((e i).1 0, (e i).1 1))
  have hkey' : ∀ i, key i = layer ℓ (γ' (σ' i).1 0 2) := fun i => (hkey i).trans (hμ' i)
  -- the side of an end is that of its arc
  have harc : ∀ i, key i = k → ((σ i).1 = i₀ ∧ y < v ((e i).1 0, (e i).1 1) ∨
      (σ i).1 = i₁ ∧ v ((e i).1 0, (e i).1 1) < y) := fun i hi => by
    have h0 := left_mem_Icc.2 (zero_le_one' ℝ)
    have h1 := right_mem_Icc.2 (zero_le_one' ℝ)
    rcases (hk _).1 ((hμ i).symm.trans hi) with g | g <;>
      rcases hend i with f | f <;> rw [f, g]
    exacts [.inl ⟨rfl, hpos 0 h0⟩, .inl ⟨rfl, hpos 1 h1⟩, .inr ⟨rfl, hneg 0 h0⟩,
      .inr ⟨rfl, hneg 1 h1⟩]
  have hsideA : ∀ i l, key i = k → key l = k → (side i = side l ↔ (σ i).1 = (σ l).1) :=
    fun i l hi hl => by
      rcases harc i hi with ⟨g, f⟩ | ⟨g, f⟩ <;> rcases harc l hl with ⟨g', f'⟩ | ⟨g', f'⟩ <;>
        simp [side, g, g', f, f', f.not_gt, f'.not_gt, hγ.ne, hγ.ne.symm]
  have hsideB : ∀ i l, key i = k → (σ' l).1 = (σ' i).1 → l ≠ i → side l ≠ side i :=
    fun i l hi hl hne => by
    have hj : layer ℓ (γ' (σ' i).1 0 2) = k := by rw [← hkey' i]; exact hi
    have hlk : key l = k := by rw [hkey', hl]; exact hj
    have hinj : (e' i).1 ≠ (e' l).1 := fun g => hne (he'.injective_shadow hw.radius_pos
      (congrArg (fun P : EuclideanSpace ℝ (Fin 3) => (P 0, P 1)) g)).symm
    have hneg' := (hcross _ ((hk' _).1 hj)).2.2
    simp only [side, ne_eq, decide_eq_decide]
    rw [hside i hi, hside l hlk]
    rcases hend' i with g | g <;> rcases hend' l with g' | g' <;> rw [g, g', hl] at hinj ⊢ <;>
      first | exact absurd rfl hinj | skip
    all_goals
      rcases mul_neg_iff.1 hneg' with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
        simp only [sub_pos, sub_neg] at f f' <;> simp [f, f', f.not_gt, f'.not_gt]
  obtain ⟨A₂, σ₂, A'₂, p, h₂, hp₂, h₂', hp⟩ := exists_commonSlots_of_pair A A'
    (key := key) (k := k) (μ := fun j => layer ℓ (γ j 0 2)) (μ' := fun j => layer ℓ (γ' j 0 2))
    (σ := σ) (σ' := σ') hμ hkey' hlt hlt' (a := i₀) (b := i₁) (a' := j₀) (b' := j₁) hγ.ne hk hk'
    (fun s hs u hu hsh => by
      obtain ⟨x, hx, hx'⟩ := (himg i₀).subset (mem_image_of_mem _ hs)
      obtain ⟨z, hz, hz'⟩ := (himg i₁).subset (mem_image_of_mem _ hu)
      simp only [Link.shadow, ← hx', ← hz'] at hsh
      exact ((hneg z hz).trans (hpos x hx)).ne (congrArg v hsh).symm)
    (fun j hj => by
      obtain ⟨hinj, hnv, -⟩ := hcross j ((hk' j).1 hj)
      refine ⟨fun s hs u hu hsh => ?_, fun s hs => ?_⟩
      · obtain ⟨x, hx, hx'⟩ := (himg' j).subset (mem_image_of_mem _ hs)
        obtain ⟨z, hz, hz'⟩ := (himg' j).subset (mem_image_of_mem _ hu)
        simp only [Link.shadow, ← hx', ← hz'] at hsh
        obtain rfl := hinj hx hz hsh
        exact (A'.inj j j s hs u hu (hx'.symm.trans hz')).2
      · obtain ⟨x, hx, hx'⟩ := (himg' j).subset (mem_image_of_mem _ hs)
        exact hV.deriv_shadow_ne_zero (hx' ▸ hnv x hx))
    side hsideA hsideB fun ι hι hιk => by
      refine he.not_alternating v y hι (s := fun x => side (ι x)) (fun x => ?_) fun x => by
        simp [side]
      rcases harc _ (hιk x) with ⟨-, g⟩ | ⟨-, g⟩
      exacts [g.ne', g.ne]
  refine ⟨m, m', A₂, σ₂, A'₂, σ', p, key, side, fun i => ?_, fun i => ?_, hp, ?_⟩
  · rw [(h₂ i).1, (h₂ i).2.1, (h₂ i).2.2]
    exact hσ i
  · rw [(h₂' i).1, (h₂' i).2]
    exact hσ' i
  refine ⟨?_, fun i l hik hl => ?_, fun i l hl => ?_, fun i l hl => ?_, fun i l hi hl => ?_, hsideB⟩
  · have hset : (Finset.univ.filter fun i => key i = k) =
        (({i₀, i₁} : Finset (Fin m)) ×ˢ (Finset.univ : Finset Bool)).image σ.symm := by
      ext i
      simp [key, hμ, hk, Equiv.symm_apply_eq]
    rw [hset, Finset.card_image_of_injective _ σ.symm.injective, Finset.card_product,
      Finset.card_pair hγ.ne]
    rfl
  · refine ⟨(hp₂ l i).2 ?_, ?_⟩ <;> by_contra hne
    · rcases lt_or_gt_of_ne hne with g | g <;>
        rcases hlt _ _ g with f | ⟨f, f'⟩ <;> simp only [← hμ] at *
      exacts [f.ne hl, hik f', f.ne hl.symm, hik f]
    · rcases lt_or_gt_of_ne hne with g | g <;>
        rcases hlt' _ _ g with f | ⟨f, f'⟩ <;> simp only [← hkey'] at *
      exacts [f.ne hl, hik f', f.ne hl.symm, hik f]
  · show layer ℓ ((e l).1 2) = layer ℓ ((e i).1 2)
    rw [hμ, hμ, (hp₂ l i).1 hl]
  · rw [hkey', hkey', hl]
  · rw [hsideA i l hi hl]
    exact (hp₂ i l).symm

/-- The two times of a layered window about a saddle, in the order in which the first family has
the two arcs of the saddle apart or in the other order. -/
theorem IsLayeredWindow.exists_saddleArcs (h : T.IsLayeredWindow c r a b)
    (hs : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      ¬ IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∧
        ¬ IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p)
    (hU : T.IsSliceAt a U) (hV : T.IsSliceAt b V) (he : U.IsRimList c r e)
    (he' : V.IsRimList c r e') (hrim : T.IsRimMotion c r a b e e') :
    ∃ (m m' : ℕ) (A : U.DescendingArcs c r m) (σ : Fin n ≃ Fin m × Bool)
      (A' : V.DescendingArcs c r m') (σ' : Fin n ≃ Fin m' × Bool) (p : Equiv.Perm (Fin n))
      (key : Fin n → ℕ) (k : ℕ) (side : Fin n → Bool),
      (∀ i, e i = (U.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2)) ∧
      (∀ i, e' i = (V.curve (A'.comp (σ' i).1) (A'.endParam (σ' i)), (σ' i).2)) ∧
      CommonSlots A A' σ σ' p ∧
      (IsSaddlePairing σ σ' key k side ∨ IsSaddlePairing σ' σ key k side) := by
  obtain ⟨ℓ, hℓ, hlay⟩ := h.exists_layers
  obtain ⟨p, hp, hnd, -⟩ := h.exists_critical
  obtain ⟨hmin, hmax⟩ := hs p hp hnd.1
  obtain ⟨-, -, k, v, y, hline, τ, τ', hτ, hA, hB⟩ :=
    ((hlay p hp hnd.1).resolve_left fun g => hmin g.1).resolve_left fun g => hmax g.1
  have hkey := hrim.layer_eq h.lt.le hℓ
  have hside := fun i (hi : layer ℓ ((e i).1 2) = k) => hrim.side_iff h.lt.le hℓ hline hi
  have ha : a ∈ Icc a b := left_mem_Icc.2 h.lt.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 h.lt.le
  rcases hτ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨m, m', A, σ, A', σ', q, key, side, e₁, e₂, hq, hpair⟩ :=
      exists_saddleArcs_aux h.toIsWindow hℓ v y ha hb hU hV he he' hkey hside hA hB
    exact ⟨m, m', A, σ, A', σ', q, key, k, side, e₁, e₂, hq, .inl hpair⟩
  · obtain ⟨m, m', A, σ, A', σ', q, key, side, e₁, e₂, hq, hpair⟩ :=
      exists_saddleArcs_aux h.toIsWindow hℓ v y hb ha hV hU he' he (fun i => (hkey i).symm)
        (fun i hi => (hside i ((hkey i).trans hi)).symm) hA hB
    exact ⟨m', m, A', σ', A, σ, q, key, k, side, e₂, e₁, hq.symm, .inr hpair⟩

/-- Arcs in separate layers at one time, and with a circle at the other. -/
private theorem exists_extremumArcs_aux {tU tV : ℝ} (h : T.IsWindow c r a b)
    (hℓ : ∀ q ∈ T.columnPiece c r a b, q.1 2 ∉ ℓ) (htU : tU ∈ Icc a b) (htV : tV ∈ Icc a b)
    (dU : T.HasSeparateLayers tU c r 0 ℓ) (dV : T.HasSeparateLayers tV c r 1 ℓ)
    (hU : T.IsSliceAt tU U) (hV : T.IsSliceAt tV V) (he : U.IsRimList c r e)
    (he' : V.IsRimList c r e') (hflag : ∀ i, (e i).2 = (e' i).2)
    (hlay : ∀ i, layer ℓ ((e i).1 2) = layer ℓ ((e' i).1 2)) :
    ∃ (m : ℕ) (A : U.DescendingArcs c r m) (C : V.CircledArcs c r m) (σ : Fin n ≃ Fin m × Bool)
      (p : Equiv.Perm (Fin n)), (V.without C.circle).IsRimList c r e' ∧
      (∀ i, e i = (U.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2)) ∧
      (∀ i, e' i = ((V.without C.circle).curve (C.arcs.comp (σ i).1) (C.arcs.endParam (σ i)),
        (σ i).2)) ∧ CommonSlots A C.arcs σ σ p := by
  obtain ⟨m, closed, γ, hn, hγ, hord⟩ := dU
  obtain rfl := Finset.card_eq_zero.1 hn
  obtain ⟨m', closed', γ', hn', hγ', hord'⟩ := dV
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.1 hn'
  obtain ⟨m', rfl⟩ : ∃ q, m' = q + 1 := ⟨m' - 1, (Nat.sub_add_cancel i₀.pos).symm⟩
  have htr : ∀ {t}, t ∈ Icc a b → ∀ p ∈ T.carrier, p.2 = t →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 → ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c.1) * v.1 0 + (p.1 1 - c.2) * v.1 1 = 0 → v = 0 :=
    fun {t} ht p hp hpt => h.rim_transverse p hp (hpt ▸ ht)
  have hinj : ∀ {t}, t ∈ Icc a b → ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, p.2 = t →
      (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 = r ^ 2 →
      p.2 = q.2 → shadowPoint p = shadowPoint q → p = q :=
    fun {t} ht p hp q hq hpt => h.rim_injective p hp q hq (hpt ▸ ht)
  obtain ⟨A, hA⟩ := hγ.exists_descendingArcs hU h.radius_pos (htr htU) (hinj htU)
  obtain ⟨C, hC⟩ := hγ'.exists_circledArcs hV h.radius_pos (htr htV) (hinj htV)
  have heC : (V.without C.circle).IsRimList c r e' := by
    obtain ⟨hends, hall, hθ⟩ := he'
    obtain ⟨θ, hθm, hθs, hθ'⟩ := hθ
    refine ⟨fun j => ?_, fun i s hs => hall _ s hs, θ, hθm, hθs, hθ'⟩
    obtain ⟨i, s, hs, hne, hfl⟩ := hends j
    obtain ⟨l, rfl⟩ := V.exists_withoutIndex (i := C.circle) (l := i) fun hi => by
      subst hi
      have hon : V.sqDist c C.circle s = r ^ 2 := by
        rw [Link.sqDist, show V.shadow C.circle s = circlePlanePoint c r (θ j) by
          rw [Link.shadow, hs]; exact hθ' j]
        exact sqDist_circlePlanePoint c r _
      exact (show V.sqDist c C.circle s < r ^ 2 from C.mem_open s).ne hon
    exact ⟨l, s, hs, hne, hfl⟩
  obtain ⟨hm, σ, hσ, hσ'⟩ := A.exists_endEquiv_both C.arcs (lay := fun x => layer ℓ (x 2))
    (w := fun j => layer ℓ (γ j 0 2)) (w' := fun j => layer ℓ (γ' (i₀.succAbove j) 0 2))
    (fun j s hs => by
      obtain ⟨u, hu, eu⟩ := (hA j).1.subset (mem_image_of_mem _ hs)
      show layer ℓ (U.curve (A.comp j) s 2) = _
      rw [← eu]
      exact layer_piece htU hℓ hγ j hu)
    (fun j s hs => by
      obtain ⟨u, hu, eu⟩ := (hC j).subset (mem_image_of_mem _ hs)
      show layer ℓ ((V.without C.circle).curve (C.arcs.comp j) s 2) = _
      rw [← eu]
      exact layer_piece htV hℓ hγ' _ hu)
    hord (hord'.comp (Fin.strictMono_succAbove i₀)) he heC hflag hlay
  subst hm
  obtain ⟨p, hp⟩ := exists_commonSlots_of_alike A C.arcs σ
  exact ⟨_, A, C, σ, p, heC, hσ, hσ', hp⟩

/-- **The arcs about an extremum**: one slice has arcs, the other arcs and a circle, through the
ends in one numbering, with common slots. -/
theorem IsLayeredWindow.exists_extremumArcs (h : T.IsLayeredWindow c r a b)
    (hext : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      IsLocalMinOn (fun q : SpaceTime => q.2) T.carrier p ∨
        IsLocalMaxOn (fun q : SpaceTime => q.2) T.carrier p)
    (hU : T.IsSliceAt a U) (hV : T.IsSliceAt b V) (he : U.IsRimList c r e)
    (he' : V.IsRimList c r e') (hrim : T.IsRimMotion c r a b e e') :
    ∃ (m : ℕ) (σ : Fin n ≃ Fin m × Bool) (p : Equiv.Perm (Fin n)),
      (∃ (A : U.DescendingArcs c r m) (C : V.CircledArcs c r m),
        (V.without C.circle).IsRimList c r e' ∧
        (∀ i, e i = (U.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2)) ∧
        (∀ i, e' i = ((V.without C.circle).curve (C.arcs.comp (σ i).1) (C.arcs.endParam (σ i)),
          (σ i).2)) ∧ CommonSlots A C.arcs σ σ p) ∨
      ∃ (C : U.CircledArcs c r m) (A : V.DescendingArcs c r m),
        (U.without C.circle).IsRimList c r e ∧
        (∀ i, e i = ((U.without C.circle).curve (C.arcs.comp (σ i).1) (C.arcs.endParam (σ i)),
          (σ i).2)) ∧
        (∀ i, e' i = (V.curve (A.comp (σ i).1) (A.endParam (σ i)), (σ i).2)) ∧
        CommonSlots C.arcs A σ σ p := by
  obtain ⟨p, hp, hnd, -⟩ := h.exists_critical
  obtain ⟨ℓ, hℓ, hkind⟩ := h.exists_layers
  have hab := h.lt.le
  have hlay := fun i => hrim.layer_eq hab hℓ i
  have hflag := fun i => (hrim i).1
  rcases hkind p hp hnd.1 with ⟨-, da, db⟩ | ⟨-, da, db⟩ | ⟨hmin, hmax, -⟩
  · obtain ⟨m, A, C, σ, q, hC, e₁, e₂, hq⟩ := exists_extremumArcs_aux h.toIsWindow hℓ
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) da db hU hV he he' hflag hlay
    exact ⟨m, σ, q, .inl ⟨A, C, hC, e₁, e₂, hq⟩⟩
  · obtain ⟨m, A, C, σ, q, hC, e₁, e₂, hq⟩ := exists_extremumArcs_aux h.toIsWindow hℓ
      (right_mem_Icc.2 hab) (left_mem_Icc.2 hab) db da hV hU he' he (fun i => (hflag i).symm)
      fun i => (hlay i).symm
    exact ⟨m, σ, q, .inr ⟨C, A, hC, e₂, e₁, hq.symm⟩⟩
  · exact absurd (hext p hp hnd.1) (not_or.2 ⟨hmin, hmax⟩)

end Canon.LinkCobordism

end
