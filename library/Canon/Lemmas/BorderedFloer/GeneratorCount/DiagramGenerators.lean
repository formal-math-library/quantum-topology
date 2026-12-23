/-
The generators of an analytic bordered diagram as sets of numbered crossings.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.BorderedFloer.BorderedDiagram

/-!
# Generators as sets of numbered crossings

When the puncture and the crossings of an analytic bordered diagram of genus one boundary are
numbered and their circles and arcs are named, the generators of the diagram are exactly the
generators of these data, and a generator occupies an arc when one of its crossings lies on it.

## Main results

* `BorderedFloer.GeneratorCount.exists_generatorEquiv_of_points`: the bijection.
-/

open Set BorderedFloer

noncomputable section

namespace BorderedFloer.GeneratorCount

open Classical in
/-- One point of an injective image has a property when one index has it. -/
theorem existsUnique_mem_image_iff {α M : Type*} {pt : α → M} (hinj : Function.Injective pt)
    (x : Finset α) {Q : M → Prop} {R : α → Prop} [DecidablePred R]
    (h : ∀ p ∈ x, Q (pt p) ↔ R p) :
    (∃! a, a ∈ pt '' x ∧ Q a) ↔ (x.filter R).card = 1 := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hQ⟩, huniq⟩
    refine ⟨p, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨hp, (h p hp).1 hQ⟩, fun q hq => ?_⟩⟩
    obtain ⟨hq, hR⟩ := Finset.mem_filter.1 hq
    exact hinj (huniq _ ⟨mem_image_of_mem _ hq, (h q hq).2 hR⟩)
  · rintro ⟨p, hp⟩
    obtain ⟨hp₁, huniq⟩ := Finset.eq_singleton_iff_unique_mem.1 hp
    obtain ⟨hpx, hR⟩ := Finset.mem_filter.1 hp₁
    refine ⟨pt p, ⟨mem_image_of_mem _ hpx, (h p hpx).2 hR⟩, ?_⟩
    rintro _ ⟨⟨q, hq, rfl⟩, hQ⟩
    exact congrArg pt (huniq q (Finset.mem_filter.2 ⟨hq, (h q hq).1 hQ⟩))

variable {W : PointedMatchedCircle 1} {H : AnalyticBorderedDiagram W} {m g : ℕ} {p₀ : Fin m}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {pt : Fin m → H.Surface}
  {α : Fin g ≃ Fin H.alphaCount} {β : Fin (g + 1) ≃ Fin (1 + H.alphaCount)}
  {σ : Fin 2 ≃ Fin (2 * 1)}

/-- **The generators of the diagram as sets of numbered crossings.** -/
theorem exists_generatorEquiv_of_points (hinj : Function.Injective pt) (hp₀ : pt p₀ = H.puncture)
    (hcross : ∀ y, y ∈ (H.alphaSet \ {H.puncture}) ∩ H.betaSet ↔ ∃ p ≠ p₀, pt p = y)
    (hup : ∀ p ≠ p₀, ∀ j, pt p ∈ range (H.beta (β j)) ↔ up p = j)
    (hlow : ∀ p ≠ p₀, (∀ i, pt p ∈ range (H.alpha (α i)) ↔ low p = Sum.inl i) ∧
      ∀ s, pt p ∈ range (H.arc (σ s)) ↔ low p = Sum.inr s) :
    ∃ φ : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x} ≃ H.Generator,
      (∀ x, (φ x).1 = pt '' x.1) ∧
        ∀ x s, σ s ∈ H.occupied (φ x) ↔ ∃ p ∈ x.1, low p = Sum.inr s := by
  classical
  have hcountUp : ∀ x : Finset (Fin m), p₀ ∉ x →
      ((∀ j, ∃! y, y ∈ pt '' x ∧ y ∈ range (H.beta j)) ↔
        ∀ j, (x.filter fun p => up p = j).card = 1) := fun x hx =>
    β.forall_congr_right.symm.trans (forall_congr' fun j => by
      simpa using existsUnique_mem_image_iff hinj x fun p hp => hup p (fun e => hx (e ▸ hp)) j)
  have hcountLow : ∀ x : Finset (Fin m), p₀ ∉ x →
      ((∀ i, ∃! y, y ∈ pt '' x ∧ y ∈ range (H.alpha i)) ↔
        ∀ i, (x.filter fun p => low p = Sum.inl i).card = 1) := fun x hx =>
    α.forall_congr_right.symm.trans (forall_congr' fun i => by
      simpa using existsUnique_mem_image_iff hinj x fun p hp =>
        (hlow p fun e => hx (e ▸ hp)).1 i)
  have hfwd : ∀ x : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x},
      H.IsGenerator (pt '' x.1) := by
    rintro ⟨x, hx, hu, hi, hr⟩
    refine ⟨?_, (hcountUp x hx).2 hu, (hcountLow x hx).2 hi, fun i => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (hcross _).2 ⟨p, fun e => hx (e ▸ hp), rfl⟩
    · rintro _ ⟨⟨p, hp, rfl⟩, hpi⟩ _ ⟨⟨q, hq, rfl⟩, hqi⟩
      obtain ⟨s, rfl⟩ := σ.surjective i
      obtain ⟨r, hr'⟩ := Finset.card_eq_one.1 hr
      have key : ∀ p ∈ x, pt p ∈ range (H.arc (σ s)) → p = r := fun p hp hps =>
        Finset.mem_singleton.1 (hr' ▸ Finset.mem_filter.2
          ⟨hp, s, ((hlow p fun e => hx (e ▸ hp)).2 s).1 hps⟩)
      rw [key p hp hpi, key q hq hqi]
  have himg : ∀ y : H.Generator, pt '' ↑(Finset.univ.filter fun p => pt p ∈ y.1) = y.1 := by
    refine fun y => Set.ext fun z => ⟨?_, fun hz => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact (Finset.mem_filter.1 hp).2
    · obtain ⟨p, -, rfl⟩ := (hcross z).1 (y.2.1 hz)
      exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, rfl⟩
  have hbwd : ∀ y : H.Generator,
      IsBorderedGenerator p₀ low up (Finset.univ.filter fun p => pt p ∈ y.1) := by
    intro y
    set x := Finset.univ.filter fun p => pt p ∈ y.1 with hxdef
    have hx : p₀ ∉ x := fun hp => (y.2.1 (Finset.mem_filter.1 hp).2).1.2 hp₀
    have hu : ∀ j, (x.filter fun p => up p = j).card = 1 :=
      (hcountUp x hx).1 (by rw [himg]; exact y.2.2.1)
    have hi : ∀ i, (x.filter fun p => low p = Sum.inl i).card = 1 :=
      (hcountLow x hx).1 (by rw [himg]; exact y.2.2.2.1)
    refine ⟨hx, hu, hi, ?_⟩
    have hcard : x.card = g + 1 := by
      rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := up) fun _ _ => by simp]
      simp [hu]
    have hl' : (x.filter fun p => ¬∃ s, low p = Sum.inr s).card = g := by
      rw [show (x.filter fun p => ¬∃ s, low p = Sum.inr s) =
          Finset.univ.biUnion fun i => x.filter fun p => low p = Sum.inl i from
        Finset.ext fun p => by
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hp, hn⟩
            cases hc : low p with
            | inl i => exact ⟨i, hp, rfl⟩
            | inr s => exact absurd ⟨s, hc⟩ hn
          · rintro ⟨i, hp, hi⟩
            exact ⟨hp, fun ⟨s, hs⟩ => Sum.inl_ne_inr (hi.symm.trans hs)⟩,
        Finset.card_biUnion fun i _ i' _ hne => Finset.disjoint_left.2 fun p hp hp' =>
          hne (Sum.inl.inj ((Finset.mem_filter.1 hp).2.symm.trans (Finset.mem_filter.1 hp').2))]
      simp [hi]
    have := Finset.card_filter_add_card_filter_not (s := x) fun p => ∃ s, low p = Sum.inr s
    omega
  let φ : {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x} ≃ H.Generator :=
    { toFun := fun x => ⟨pt '' x.1, hfwd x⟩
      invFun := fun y => ⟨_, hbwd y⟩
      left_inv := fun x => Subtype.ext (Finset.ext fun p => by
        simp [hinj.eq_iff])
      right_inv := fun y => Subtype.ext (himg y) }
  refine ⟨φ, fun _ => rfl, fun x s => ?_⟩
  have hx := x.2.1
  simp only [AnalyticBorderedDiagram.occupied, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hps⟩
    exact ⟨p, hp, ((hlow p fun e => hx (e ▸ hp)).2 s).1 hps⟩
  · rintro ⟨p, hp, hps⟩
    exact ⟨pt p, ⟨p, hp, rfl⟩, ((hlow p fun e => hx (e ▸ hp)).2 s).2 hps⟩

end BorderedFloer.GeneratorCount

end
