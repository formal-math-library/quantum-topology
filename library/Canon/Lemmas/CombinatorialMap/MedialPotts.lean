import Canon.Lemmas.CombinatorialMap.SubmapCount
import Canon.Lemmas.Graph.FortuinKasteleyn
import Canon.Lemmas.StateCircles.LoopExpansion

/-!
# The loop model of the corners of a map of genus zero is the Potts model of the map

Let `(σ, α)` be a finite map of genus zero. Its corners `D × Bool` form a diagram in the sense of
`StateCircles` whose crossings are the edges of the map
(`CombinatorialMapB.isSmoothingPair_medFlip`).

* `CombinatorialMapB.pow_mul_sum_pow_numCircles_medFlip_eq`: the sum over the states of this
  diagram, a closed curve counted by `ℓ`, is up to `ℓ ^ |V|` the Potts sum of the map with
  `ℓ ^ 2` colours (Fortuin and Kasteleyn's expansion and the count of the boundary cycles of a
  sub-map).
* `CombinatorialMapB.pow_mul_sum_colouring_medRot_eq`: hence the Potts sum with `q` colours of
  the graph on the corners that has an edge of weight `-q` for every corner and a 4-cycle for
  every edge of the map is, up to `(-q) ^ |D|` and `(q - 1) ^ |V|`, the Potts sum of the map with
  `(q - 1) ^ 2` colours.
* `CombinatorialMapB.pow_mul_sum_colouring_medRot_truncFlip_eq`: the same for the truncation of
  a map of genus zero, the Potts sum of the truncation written as a product over its edges.
-/

namespace CombinatorialMapB

variable {D C : Type*}

open Equiv

/-- **The loop model on the corners of a map of genus zero is the Potts model of the map.**
Let `(σ, α)` be a map of genus zero with vertices `V` (`base` sends a dart to its vertex) and
edges `C` (`cr` sends a dart to its edge, `s c` and `t c` are the ends of the edge `c`). On the
corner diagram of the map (`isSmoothingPair_medFlip`) give a state the weight `A c` for an edge
`c` along which it pairs, the weight `B c` for an edge across which it pairs, and the factor `ℓ`
for every closed curve. If a set `K` of colours has `ℓ ^ 2` elements, then `ℓ ^ |V|` times the
sum over the states is the sum over the colourings `τ : V → K` of the product over the edges of
`B c + ℓ * A c` when the two ends of `c` have the same colour and of `B c` otherwise. -/
theorem pow_mul_sum_pow_numCircles_medFlip_eq {V K R : Type*} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] [Fintype K] [DecidableEq K] [CommRing R] [Finite D]
    {σ α : Perm D} (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) (h : IsGenusZero σ α)
    {cr : D → C} (hcr : ∀ d, cr (α d) = cr d)
    (hfib : ∀ d d', cr d' = cr d → d' = d ∨ d' = α d) (hsurj : Function.Surjective cr)
    {base : D → V} (hbase : Function.Surjective base)
    (hσ : ∀ d d', base d = base d' ↔ σ.SameCycle d d') {s t : C → V}
    (hends : ∀ d, (base d = s (cr d) ∧ base (α d) = t (cr d)) ∨
      (base d = t (cr d) ∧ base (α d) = s (cr d)))
    (ℓ : R) (hℓ : (Fintype.card K : R) = ℓ ^ 2) (A B : C → R) :
    ℓ ^ Fintype.card V * ∑ T : Finset C,
        ℓ ^ StateCircles.numCircles (medFlip σ) (StateCircles.statePairing
          (fun x : D × Bool => (α x.1, !x.2)) (fun x : D × Bool => (x.1, !x.2))
          (fun x : D × Bool => cr x.1) T) * ((∏ c ∈ T, A c) * ∏ c ∈ Tᶜ, B c) =
      ∑ τ : V → K, ∏ c, (B c + if τ (s c) = τ (t c) then ℓ * A c else 0) := by
  rw [FortuinKasteleyn.sum_prod_add_eq_sum_finset_of_ends s t B fun c => ℓ * A c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hinv : Function.Involutive fun d => if cr d ∈ T then α d else d := fun d => by
    by_cases hd : cr d ∈ T
    · simp only [if_pos hd, hcr, hα]
    · simp only [if_neg hd]
  have hβ : ∀ d, Function.Involutive.toPerm _ hinv d = if cr d ∈ T then α d else d :=
    fun d => rfl
  have h2 := numCircles_medFlip_statePairing hα hα' h hcr hfib hsurj T hβ
  have h3 := numOrbits_pair_eq_card_quotient_ends hbase hσ hsurj hends T hβ
  have hv : numOrbits ({σ} : Set (Perm D)) = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact numOrbits_singleton_eq_card_of_classifier σ base
      (fun d => (hσ _ _).2 ⟨-1, by rw [zpow_neg_one]; exact σ.symm_apply_apply d⟩) hbase
      fun d d' hdd' => (hσ d d').1 hdd'
  rw [hv] at h2
  have hpow : ℓ ^ Fintype.card V * ℓ ^ StateCircles.numCircles (medFlip σ)
      (StateCircles.statePairing (fun x : D × Bool => (α x.1, !x.2))
        (fun x : D × Bool => (x.1, !x.2)) (fun x : D × Bool => cr x.1) T) =
      (ℓ ^ 2) ^ numOrbits ({σ, Function.Involutive.toPerm _ hinv} : Set (Perm D)) *
        ℓ ^ T.card := by
    rw [← pow_add, ← pow_mul, ← pow_add, add_comm, h2]
  rw [hℓ, ← h3, Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc, hpow]
  ring

/-- **Changing the number of colours on the medial graph.** Let `(σ, α)` be a map of genus zero
with vertices `V` and edges `C` (`base`, `cr`, `s`, `t` as in
`pow_mul_sum_pow_numCircles_medFlip_eq`; `e c` is a dart of the edge `c`). Its corners `D × Bool`
are the vertices of a graph: an edge of weight `-q` joins the two names `(d, true)`,
`(σ d, false)` of every corner, and every corner `x` is joined to the next corner `medRot α x`
around its edge by an edge of weight `w x`, so that the four corners of an edge of the map form a
4-cycle; the sum of the products of three of its four weights and of the product of the four is
zero. With `q` colours, the Potts sum of this graph times `(q - 1) ^ |V|` is `(-q) ^ |D|` times
the Potts sum of the map itself with `(q - 1) ^ 2` colours, an edge `c` having the weight
`w (d, true) * w (α d, true)` in general (`d = e c`; the two edges of the 4-cycle across `c`) and
`(q - 1) * (w (d, false) * w (α d, false))` more (the two edges along `c`) when its two ends have
the same colour. -/
theorem pow_mul_sum_colouring_medRot_eq {V K₁ K₂ R : Type*} [Fintype D] [DecidableEq D]
    [Fintype V] [DecidableEq V] [Fintype C] [Fintype K₁] [DecidableEq K₁]
    [Fintype K₂] [DecidableEq K₂] [CommRing R] {σ α : Perm D} (hα : ∀ d, α (α d) = d)
    (hα' : ∀ d, α d ≠ d) (h : IsGenusZero σ α) {cr : D → C} (hcr : ∀ d, cr (α d) = cr d)
    (hfib : ∀ d d', cr d' = cr d → d' = d ∨ d' = α d) {base : D → V}
    (hbase : Function.Surjective base) (hσ : ∀ d d', base d = base d' ↔ σ.SameCycle d d')
    {s t : C → V} (hends : ∀ d, (base d = s (cr d) ∧ base (α d) = t (cr d)) ∨
      (base d = t (cr d) ∧ base (α d) = s (cr d)))
    (e : C → D) (he : ∀ c, cr (e c) = c)
    (hK : (Fintype.card K₂ : R) = ((Fintype.card K₁ : R) - 1) ^ 2) (w : D × Bool → R)
    (hw : ∀ d, w (d, true) * w (d, false) * w (α d, true) +
      w (d, false) * w (α d, true) * w (α d, false) + w (α d, true) * w (α d, false) * w (d, true) +
      w (α d, false) * w (d, true) * w (d, false) +
      w (d, true) * w (d, false) * w (α d, true) * w (α d, false) = 0) :
    ((Fintype.card K₁ : R) - 1) ^ Fintype.card V *
        ∑ τ : D × Bool → K₁,
          (∏ d : D, (1 - if τ (d, true) = τ (σ d, false) then (Fintype.card K₁ : R) else 0)) *
            ∏ x : D × Bool, (1 + if τ x = τ (medRot α x) then w x else 0) =
      (-(Fintype.card K₁ : R)) ^ Fintype.card D *
        ∑ τ : V → K₂, ∏ c, (w (e c, true) * w (α (e c), true) +
          if τ (s c) = τ (t c) then
            ((Fintype.card K₁ : R) - 1) * (w (e c, false) * w (α (e c), false)) else 0) := by
  classical
  have hS := isSmoothingPair_medFlip σ hα hcr hfib
  have hne : ∀ x : D × Bool, (α x.1, !x.2) ≠ (x.1, !x.2) := fun x hx =>
    hα' x.1 (congrArg Prod.fst hx)
  have hsurj : Function.Surjective cr := fun c => ⟨e c, he c⟩
  have hP : ∀ x : D × Bool, x ∈ Finset.univ.map
      (⟨fun d => (d, true), fun _ _ h => congrArg Prod.fst h⟩ : D ↪ D × Bool) ↔
        medFlip σ x ∉ Finset.univ.map
          (⟨fun d => (d, true), fun _ _ h => congrArg Prod.fst h⟩ : D ↪ D × Bool) := by
    rintro ⟨d, _ | _⟩
    · refine iff_of_false (fun hx => ?_) fun hx => hx ?_
      · obtain ⟨d', -, hd'⟩ := Finset.mem_map.1 hx
        exact Bool.noConfusion (congrArg Prod.snd hd')
      · exact Finset.mem_map.2 ⟨σ⁻¹ d, Finset.mem_univ _, rfl⟩
    · refine iff_of_true (Finset.mem_map.2 ⟨d, Finset.mem_univ _, rfl⟩) fun hx => ?_
      obtain ⟨d', -, hd'⟩ := Finset.mem_map.1 hx
      exact Bool.noConfusion (congrArg Prod.snd hd')
  have hρ : ∀ x : D × Bool, medRot α x = (α x.1, !x.2) ∨ medRot α x = (x.1, !x.2) := by
    rintro ⟨d, _ | _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hρρ : ∀ x : D × Bool, medRot α (medRot α x) = (α (x.1, !x.2).1, !(x.1, !x.2).2) := by
    rintro ⟨d, _ | _⟩ <;> rfl
  have hw' : ∀ x : D × Bool, w x * w (medRot α x) * w (medRot α (medRot α x)) +
      w (medRot α x) * w (medRot α (medRot α x)) * w (medRot α (medRot α (medRot α x))) +
      w (medRot α (medRot α x)) * w (medRot α (medRot α (medRot α x))) * w x +
      w (medRot α (medRot α (medRot α x))) * w x * w (medRot α x) +
      w x * w (medRot α x) * w (medRot α (medRot α x)) *
        w (medRot α (medRot α (medRot α x))) = 0 := by
    rintro ⟨d, _ | _⟩
    · have h1 : medRot α (medRot α (medRot α (d, false))) = (d, true) :=
        Prod.ext (hα d) rfl
      have h2 : medRot α (medRot α (d, false)) = (α d, false) := rfl
      have h3 : medRot α (d, false) = (α d, true) := rfl
      rw [h1, h2, h3]
      linear_combination hw d
    · have h1 : medRot α (medRot α (medRot α (d, true))) = (α d, false) := rfl
      have h2 : medRot α (medRot α (d, true)) = (α d, true) := rfl
      have h3 : medRot α (d, true) = (d, false) := rfl
      rw [h1, h2, h3]
      linear_combination hw d
  have key := hS.sum_colouring_rot_eq_sum_states (K := K₁) (R := R) hne
    (fun c => ⟨(e c, true), he c⟩) hP hρ hρρ w hw'
  simp only [Finset.prod_map, Finset.card_map, Finset.card_univ] at key
  have h2 := pow_mul_sum_pow_numCircles_medFlip_eq hα hα' h hcr hfib hsurj hbase hσ hends
    ((Fintype.card K₁ : R) - 1) hK (fun c => w (e c, false) * w (α (e c), false))
    fun c => w (e c, true) * w (α (e c), true)
  have hprod : ∀ T : Finset C,
      (∏ x : D × Bool, if (cr x.1 ∈ T ↔ medRot α x = (α x.1, !x.2)) then w x else 1) =
        (∏ c ∈ T, w (e c, false) * w (α (e c), false)) *
          ∏ c ∈ Tᶜ, w (e c, true) * w (α (e c), true) := by
    intro T
    have hno : ∀ d : D, medRot α (d, true) ≠ (α d, false) := fun d hd =>
      hα' d (congrArg Prod.fst hd).symm
    have hft : ∀ d : D, (if (cr d ∈ T ↔ medRot α (d, true) = (α d, false)) then w (d, true)
        else 1) = if cr d ∈ T then 1 else w (d, true) := fun d => by
      rw [if_congr (iff_false_right (hno d)) rfl rfl, ite_not]
    have hff : ∀ d : D, (if (cr d ∈ T ↔ medRot α (d, false) = (α d, true)) then w (d, false)
        else 1) = if cr d ∈ T then w (d, false) else 1 := fun d => by
      have hyes : medRot α (d, false) = (α d, true) := rfl
      rw [if_congr (iff_true_right hyes) rfl rfl]
    have step : (∏ x : D × Bool,
        if (cr x.1 ∈ T ↔ medRot α x = (α x.1, !x.2)) then w x else 1) =
          ∏ c : C, ((if (cr (e c) ∈ T ↔ medRot α (e c, true) = (α (e c), false)) then
              w (e c, true) else 1) *
            (if (cr (α (e c)) ∈ T ↔ medRot α (α (e c), false) = (α (α (e c)), true)) then
              w (α (e c), false) else 1) *
            (if (cr (α (e c)) ∈ T ↔ medRot α (α (e c), true) = (α (α (e c)), false)) then
              w (α (e c), true) else 1) *
            (if (cr (e c) ∈ T ↔ medRot α (e c, false) = (α (e c), true)) then
              w (e c, false) else 1)) :=
      hS.prod_eq_prod_base hne (fun c => (e c, true)) he
        fun x => if (cr x.1 ∈ T ↔ medRot α x = (α x.1, !x.2)) then w x else 1
    rw [step, ← Finset.prod_mul_prod_compl T]
    congr 1
    · refine Finset.prod_congr rfl fun c hc => ?_
      rw [hft, hff, hft, hff, hcr, he, if_pos hc, if_pos hc, if_pos hc, if_pos hc]
      ring
    · refine Finset.prod_congr rfl fun c hc => ?_
      have hc0 : c ∉ T := Finset.mem_compl.1 hc
      rw [hft, hff, hft, hff, hcr, he, if_neg hc0, if_neg hc0, if_neg hc0, if_neg hc0]
      ring
  rw [← h2, ← mul_assoc, mul_comm _ (((Fintype.card K₁ : R) - 1) ^ Fintype.card V), mul_assoc]
  refine congrArg _ (Eq.trans ?_ (key.trans (congrArg _ (Finset.sum_congr rfl fun T _ => ?_))))
  · rfl
  · rw [hprod T]

/-- **Changing the number of colours on the medial graph of a truncation.** Let `(ρ, ε)` be a
map of genus zero on the darts `X`, `ε` an involution without fixed points, and `P` a set of
darts that holds one dart of every edge. The truncation of the map has the darts
`X ⊕ X × Bool`, the rotation `truncRot` and the flip `truncFlip ρ ε`; its vertices are the darts
`d` of the map, its edges are the edges of the map and, for every dart `d`, an edge from `d` to
`ρ d`. On the corners of the truncation take the graph of `pow_mul_sum_colouring_medRot_eq`
with the weights `w`. With `q` colours its Potts sum times `(q - 1) ^ |X|` is
`(-q) ^ (3 * |X|)` times the Potts sum of the truncation with `(q - 1) ^ 2` colours, written as
a product over the edges `d`, `ε d` with `d` in `P` and over the edges `d`, `ρ d`: an edge has
the product of the weights of the two edges across it in general, and `q - 1` times the
product of the weights of the two edges along it more when its ends have the same colour. -/
theorem pow_mul_sum_colouring_medRot_truncFlip_eq {X K₁ K₂ R : Type*} [Fintype X]
    [DecidableEq X] [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂] [CommRing R]
    {ρ ε : Perm X} (hε : ∀ d, ε (ε d) = d) (hε' : ∀ d, ε d ≠ d) (h : IsGenusZero ρ ε)
    {P : Finset X} (hP : ∀ d, d ∈ P ↔ ε d ∉ P)
    (hK : (Fintype.card K₂ : R) = ((Fintype.card K₁ : R) - 1) ^ 2)
    (w : (X ⊕ X × Bool) × Bool → R)
    (hw : ∀ y, w (y, true) * w (y, false) * w (truncFlip ρ ε y, true) +
      w (y, false) * w (truncFlip ρ ε y, true) * w (truncFlip ρ ε y, false) +
      w (truncFlip ρ ε y, true) * w (truncFlip ρ ε y, false) * w (y, true) +
      w (truncFlip ρ ε y, false) * w (y, true) * w (y, false) +
      w (y, true) * w (y, false) * w (truncFlip ρ ε y, true) * w (truncFlip ρ ε y, false) = 0) :
    ((Fintype.card K₁ : R) - 1) ^ Fintype.card X *
        ∑ τ : (X ⊕ X × Bool) × Bool → K₁,
          (∏ y : X ⊕ X × Bool,
            (1 - if τ (y, true) = τ (truncRot y, false) then (Fintype.card K₁ : R) else 0)) *
            ∏ x : (X ⊕ X × Bool) × Bool,
              (1 + if τ x = τ (medRot (truncFlip ρ ε) x) then w x else 0) =
      (-(Fintype.card K₁ : R)) ^ (3 * Fintype.card X) *
        ∑ τ : X → K₂,
          (∏ d ∈ P, (w (Sum.inl d, true) * w (Sum.inl (ε d), true) +
            if τ d = τ (ε d) then ((Fintype.card K₁ : R) - 1) *
              (w (Sum.inl d, false) * w (Sum.inl (ε d), false)) else 0)) *
            ∏ d : X, (w (Sum.inr (d, true), true) * w (Sum.inr (ρ d, false), true) +
              if τ d = τ (ρ d) then ((Fintype.card K₁ : R) - 1) *
                (w (Sum.inr (d, true), false) * w (Sum.inr (ρ d, false), false)) else 0) := by
  have hεP : ∀ d, d ∉ P → ε d ∈ P := fun d hd => by
    by_contra hc
    exact hd ((hP d).2 hc)
  have hα : ∀ y, truncFlip ρ ε (truncFlip ρ ε y) = y := by
    rintro (d | ⟨d, _ | _⟩)
    · exact congrArg Sum.inl (hε d)
    · exact congrArg (fun z => Sum.inr (z, false)) (ρ.apply_symm_apply d)
    · exact congrArg (fun z => Sum.inr (z, true)) (ρ.symm_apply_apply d)
  have hα' : ∀ y, truncFlip ρ ε y ≠ y := by
    rintro (d | ⟨d, _ | _⟩) hy
    · exact hε' d (Sum.inl.inj hy)
    · exact Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj hy))
    · exact Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj hy))
  let cr : X ⊕ X × Bool → ↥P ⊕ X := fun y =>
    match y with
    | Sum.inl d => if hd : d ∈ P then Sum.inl ⟨d, hd⟩ else Sum.inl ⟨ε d, hεP d hd⟩
    | Sum.inr (d, true) => Sum.inr d
    | Sum.inr (d, false) => Sum.inr (ρ⁻¹ d)
  have hcrl : ∀ d (hd : d ∈ P), cr (Sum.inl d) = Sum.inl ⟨d, hd⟩ := fun d hd => dif_pos hd
  have hcrl' : ∀ d (hd : d ∉ P), cr (Sum.inl d) = Sum.inl ⟨ε d, hεP d hd⟩ := fun d hd =>
    dif_neg hd
  have hcr : ∀ y, cr (truncFlip ρ ε y) = cr y := by
    rintro (d | ⟨d, _ | _⟩)
    · by_cases hd : d ∈ P
      · have hd' : ε d ∉ P := (hP d).1 hd
        change cr (Sum.inl (ε d)) = cr (Sum.inl d)
        rw [hcrl d hd, hcrl' (ε d) hd']
        exact congrArg Sum.inl (Subtype.ext (hε d))
      · change cr (Sum.inl (ε d)) = cr (Sum.inl d)
        rw [hcrl' d hd, hcrl (ε d) (hεP d hd)]
    · rfl
    · exact congrArg Sum.inr (ρ.symm_apply_apply d)
  have hfib : ∀ y y', cr y' = cr y → y' = y ∨ y' = truncFlip ρ ε y := by
    have hl : ∀ d d', cr (Sum.inl d') = cr (Sum.inl d) → d' = d ∨ d' = ε d := by
      intro d d' hdd'
      by_cases hd : d ∈ P <;> by_cases hd' : d' ∈ P
      · rw [hcrl d hd, hcrl d' hd'] at hdd'
        exact Or.inl (congrArg Subtype.val (Sum.inl.inj hdd'))
      · rw [hcrl d hd, hcrl' d' hd'] at hdd'
        have h1 : ε d' = d := congrArg Subtype.val (Sum.inl.inj hdd')
        exact Or.inr (by rw [← h1, hε])
      · rw [hcrl' d hd, hcrl d' hd'] at hdd'
        exact Or.inr (congrArg Subtype.val (Sum.inl.inj hdd'))
      · rw [hcrl' d hd, hcrl' d' hd'] at hdd'
        exact Or.inl (ε.injective (congrArg Subtype.val (Sum.inl.inj hdd')))
    have hlr : ∀ d (z : X × Bool), cr (Sum.inl d) ≠ cr (Sum.inr z) := by
      rintro d ⟨z, _ | _⟩ hh <;> by_cases hd : d ∈ P
      · rw [hcrl d hd] at hh
        exact Sum.inl_ne_inr hh
      · rw [hcrl' d hd] at hh
        exact Sum.inl_ne_inr hh
      · rw [hcrl d hd] at hh
        exact Sum.inl_ne_inr hh
      · rw [hcrl' d hd] at hh
        exact Sum.inl_ne_inr hh
    rintro (d | ⟨d, _ | _⟩) (d' | ⟨d', _ | _⟩) hyy'
    · rcases hl d d' hyy' with h1 | h1
      · exact Or.inl (congrArg Sum.inl h1)
      · exact Or.inr (congrArg Sum.inl h1)
    · exact absurd hyy'.symm (hlr d (d', false))
    · exact absurd hyy'.symm (hlr d (d', true))
    · exact absurd hyy' (hlr d' (d, false))
    · have h1 : ρ⁻¹ d' = ρ⁻¹ d := Sum.inr.inj hyy'
      exact Or.inl (by rw [ρ⁻¹.injective h1])
    · have h1 : d' = ρ⁻¹ d := Sum.inr.inj hyy'
      exact Or.inr (by rw [h1]; rfl)
    · exact absurd hyy' (hlr d' (d, true))
    · have h1 : ρ⁻¹ d' = d := Sum.inr.inj hyy'
      refine Or.inr ?_
      rw [← h1]
      exact congrArg (fun z => Sum.inr (z, false)) (ρ.apply_symm_apply d').symm
    · have h1 : d' = d := Sum.inr.inj hyy'
      exact Or.inl (by rw [h1])
  have hbase : Function.Surjective (Sum.elim id Prod.fst : X ⊕ X × Bool → X) := fun d =>
    ⟨Sum.inl d, rfl⟩
  have hrot : ∀ y : X ⊕ X × Bool,
      (Sum.elim id Prod.fst : X ⊕ X × Bool → X) (truncRot y) = Sum.elim id Prod.fst y := by
    rintro (d | ⟨d, _ | _⟩) <;> rfl
  have hσ : ∀ y y' : X ⊕ X × Bool,
      (Sum.elim id Prod.fst : X ⊕ X × Bool → X) y = Sum.elim id Prod.fst y' ↔
        (truncRot : Perm (X ⊕ X × Bool)).SameCycle y y' := by
    have hto : ∀ y : X ⊕ X × Bool, (truncRot : Perm (X ⊕ X × Bool)).SameCycle
        (Sum.inl ((Sum.elim id Prod.fst : X ⊕ X × Bool → X) y)) y := by
      rintro (d | ⟨d, _ | _⟩)
      · exact Perm.SameCycle.refl _ _
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    intro y y'
    constructor
    · intro hyy'
      have h1 := hto y
      rw [hyy'] at h1
      exact h1.symm.trans (hto y')
    · intro hyy'
      exact Perm.SameCycle.rel_of_forall_rel_apply
        (r := fun y y' : X ⊕ X × Bool =>
          (Sum.elim id Prod.fst : X ⊕ X × Bool → X) y = Sum.elim id Prod.fst y')
        ⟨fun _ => rfl, fun h1 => h1.symm, fun h1 h2 => h1.trans h2⟩ (fun y => (hrot y).symm) hyy'
  have hends : ∀ y : X ⊕ X × Bool,
      ((Sum.elim id Prod.fst : X ⊕ X × Bool → X) y =
          Sum.elim (fun c : ↥P => (c : X)) id (cr y) ∧
        (Sum.elim id Prod.fst : X ⊕ X × Bool → X) (truncFlip ρ ε y) =
          Sum.elim (fun c : ↥P => ε c) (fun d => ρ d) (cr y)) ∨
      ((Sum.elim id Prod.fst : X ⊕ X × Bool → X) y =
          Sum.elim (fun c : ↥P => ε c) (fun d => ρ d) (cr y) ∧
        (Sum.elim id Prod.fst : X ⊕ X × Bool → X) (truncFlip ρ ε y) =
          Sum.elim (fun c : ↥P => (c : X)) id (cr y)) := by
    rintro (d | ⟨d, _ | _⟩)
    · by_cases hd : d ∈ P
      · rw [hcrl d hd]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [hcrl' d hd]
        exact Or.inr ⟨(hε d).symm, rfl⟩
    · exact Or.inr ⟨(ρ.apply_symm_apply d).symm, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have key := pow_mul_sum_colouring_medRot_eq (K₁ := K₁) (K₂ := K₂) hα hα' h.truncation hcr hfib
    hbase hσ hends (Sum.elim (fun c : ↥P => Sum.inl (c : X)) fun d => Sum.inr (d, true))
    (by
      rintro (⟨d, hd⟩ | d)
      · exact hcrl d hd
      · rfl) hK w hw
  have hcard : Fintype.card (X ⊕ X × Bool) = 3 * Fintype.card X := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
    ring
  rw [key, hcard]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
  rw [Fintype.prod_sum_type, ← Finset.prod_coe_sort P]
  rfl

end CombinatorialMapB
