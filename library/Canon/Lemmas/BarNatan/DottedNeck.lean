/-
Neck cutting for the matrices of Khovanov's topological field theory on dotted cobordisms.
-/
import Canon.Lemmas.BarNatan.DottedMatrix

/-!
# Neck cutting for Khovanov's matrices on dotted cobordisms

The matrix of a tube is the sum of the matrices of the two pairs of disks, one of which carries
a dot: relation (d) of Section 11.2 of Bar-Natan, *Khovanov's homology for tangles and
cobordisms*, holds for the matrices of `BarNatan.DottedCobordism.dottedEntry`.

## Main results

* `BarNatan.DottedCobordism.dottedEntry_cap`: the matrix entries of a dotted cobordism from `O`
  to `O` with `n` further loops made of the product `O × I` and of genus-`0` components bounded
  by the new loops.
* `BarNatan.DottedCobordism.dottedEntry_neck_eq`: neck cutting for cobordisms given by their
  components.
* `BarNatan.DottedCobordism.dottedEntry_neck_comp`: neck cutting.
-/

namespace BarNatan

namespace DottedCobordism

open Finset

variable {O O' : Smoothing 0} {n : ℕ}

/-- The component through a port of a cobordism from `O` to `O` with `n` further loops, numbered
through `e`, that is made of the product `O × I` and of components bounded by the new loops, the
new loop `j` lying on the component named `lab j`. -/
def capLab (e : O'.Loop ≃ O.Loop ⊕ Fin n) (lab : Fin n → Fin n) : Port O O' → O.Loop ⊕ Fin n
  | Sum.inl i => i.elim0
  | Sum.inr (Sum.inl l) => Sum.inl l
  | Sum.inr (Sum.inr m) => Sum.map id lab (e m)

/-- The labelling that defines the tube and the disks is the labelling of the matrix
computation. -/
theorem capLabel_eq_inr_capLab (lab : Fin n → Fin n) (x : Port O (O.addLoops n)) :
    Cobordism.capLabel O lab x = Sum.inr (capLab (Equiv.refl (O.Loop ⊕ Fin n)) lab x) := by
  rcases x with i | l | m
  · exact i.elim0
  · rfl
  · rfl

/-- The contribution of the components bounded by the new loops to a matrix entry, when the
component named `j` carries `δ j` dots and `U` is the set of the new loops that carry `v₋`. -/
def capFactor (lab : Fin n → Fin n) (δ : Fin n → ℕ) (U : Finset (Fin n)) : ℤ :=
  ∏ j ∈ univ.image lab, dotFactor 0 (δ j) #{j' ∈ Uᶜ | lab j' = j}

/-- The labels in use: the loops of `O` and the names of the components bounded by the new
loops. -/
theorem image_capLab (e : O'.Loop ≃ O.Loop ⊕ Fin n) (lab : Fin n → Fin n) :
    univ.image (capLab e lab) = (univ : Finset O.Loop).disjSum (univ.image lab) := by
  ext c
  rcases c with l | j
  · simp only [mem_image, mem_univ, true_and, inl_mem_disjSum, iff_true]
    exact ⟨Sum.inr (Sum.inl l), rfl⟩
  · simp only [mem_image, mem_univ, true_and, inr_mem_disjSum]
    constructor
    · rintro ⟨x, hx⟩
      rcases x with i | l | m
      · exact i.elim0
      · exact absurd hx (by simp [capLab])
      · rcases hem : e m with l | j'
        · simp [capLab, hem] at hx
        · exact ⟨j', by simpa [capLab, hem] using hx⟩
    · rintro ⟨j', rfl⟩
      exact ⟨Sum.inr (Sum.inr (e.symm (Sum.inr j'))), by simp [capLab]⟩

/-- The matrix entries of a dotted cobordism made of a product and of genus-`0` components
bounded by `n` further loops: the loops of `O` contribute as in a product cobordism, and the
components bounded by the new loops contribute `capFactor`. -/
theorem dottedEntry_cap (e : O'.Loop ≃ O.Loop ⊕ Fin n) (lab : Fin n → Fin n) (δ : Fin n → ℕ)
    (C : DottedCobordism O O')
    (hrel : ∀ x y, C.rel.r x y ↔ capLab e lab x = capLab e lab y) (hgenus : ∀ x, C.genus x = 0)
    (hdots : ∀ x, C.dots x = Sum.elim (fun _ => 0) δ (capLab e lab x)) (hclosed : C.closed = 0)
    (S : Finset O.Loop) (T : Finset O'.Loop) :
    C.dottedEntry S T =
      (∏ l : O.Loop, dotFactor 0 0 (#{l' ∈ S | l' = l} + #{m ∈ Tᶜ | e m = Sum.inl l})) *
        capFactor lab δ (univ.filter fun j => e.symm (Sum.inr j) ∈ T) := by
  rw [dottedEntry_eq_prod_label C (capLab e lab) (fun _ => 0) (Sum.elim (fun _ => 0) δ) hrel
    hgenus hdots, hclosed, Multiset.map_zero, Multiset.prod_zero, mul_one, image_capLab,
    prod_disjSum, capFactor]
  congr 1
  · refine prod_congr rfl fun l _ => ?_
    congr 2
    · refine congrArg card (filter_congr fun l' _ => ?_)
      exact Sum.inl.injEq l' l ▸ Iff.rfl
    · refine congrArg card (filter_congr fun m _ => ?_)
      change Sum.map id lab (e m) = Sum.inl l ↔ e m = Sum.inl l
      rcases e m with l' | j' <;> simp
  · refine prod_congr rfl fun j _ => ?_
    have h1 : S.filter (fun l => capLab e lab (Sum.inr (Sum.inl l)) = Sum.inr j) = ∅ :=
      filter_eq_empty_iff.2 fun l _ h => by simp [capLab] at h
    have h2 : Tᶜ.filter (fun m => capLab e lab (Sum.inr (Sum.inr m)) = Sum.inr j) =
        ((univ.filter fun j => e.symm (Sum.inr j) ∈ T)ᶜ.filter fun j' => lab j' = j).map
          ⟨fun j' => e.symm (Sum.inr j'), fun _ _ h => Sum.inr_injective (e.symm.injective h)⟩ := by
      ext m
      simp only [mem_filter, mem_compl, mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨hm, h⟩
        rcases hem : e m with l | j'
        · simp [capLab, hem] at h
        · have hm' : e.symm (Sum.inr j') = m := by rw [← hem, e.symm_apply_apply]
          exact ⟨j', ⟨by rwa [hm'], by simpa [capLab, hem] using h⟩, hm'⟩
      · rintro ⟨j', ⟨hj', hσ⟩, rfl⟩
        refine ⟨hj', ?_⟩
        change Sum.map id lab (e (e.symm (Sum.inr j'))) = Sum.inr j
        rw [e.apply_symm_apply]
        exact congrArg Sum.inr hσ
    change dotFactor 0 (δ j) _ = _
    rw [h1, h2, card_empty, zero_add, card_map]

/-- Neck cutting for the contributions of the new loops: a tube contributes the sum of the
contributions of the two pairs of disks one of which carries a dot. -/
theorem capFactor_neck (U : Finset (Fin 2)) :
    capFactor (fun _ => 0) (fun _ => 0) U =
      capFactor id ![1, 0] U + capFactor id ![0, 1] U := by
  revert U
  decide

/-- Neck cutting for the matrices of three dotted cobordisms made of a product and of a tube
bounded by two further loops, respectively of two disks bounded by these loops, the first or the
second of which carries a dot. -/
theorem dottedEntry_neck_eq (e : O'.Loop ≃ O.Loop ⊕ Fin 2) (N C₁ C₂ : DottedCobordism O O')
    (hN : ∀ x y, N.rel.r x y ↔ capLab e (fun _ => 0) x = capLab e (fun _ => 0) y)
    (hNg : ∀ x, N.genus x = 0)
    (hNd : ∀ x, N.dots x = Sum.elim (fun _ => 0) (fun _ => 0) (capLab e (fun _ => 0) x))
    (hNc : N.closed = 0)
    (h₁ : ∀ x y, C₁.rel.r x y ↔ capLab e id x = capLab e id y) (h₁g : ∀ x, C₁.genus x = 0)
    (h₁d : ∀ x, C₁.dots x = Sum.elim (fun _ => 0) ![1, 0] (capLab e id x)) (h₁c : C₁.closed = 0)
    (h₂ : ∀ x y, C₂.rel.r x y ↔ capLab e id x = capLab e id y) (h₂g : ∀ x, C₂.genus x = 0)
    (h₂d : ∀ x, C₂.dots x = Sum.elim (fun _ => 0) ![0, 1] (capLab e id x)) (h₂c : C₂.closed = 0)
    (S : Finset O.Loop) (T : Finset O'.Loop) :
    N.dottedEntry S T = C₁.dottedEntry S T + C₂.dottedEntry S T := by
  rw [dottedEntry_cap e _ _ N hN hNg hNd hNc, dottedEntry_cap e _ _ C₁ h₁ h₁g h₁d h₁c,
    dottedEntry_cap e _ _ C₂ h₂ h₂g h₂d h₂c, ← mul_add, capFactor_neck]

/-- The components of the tube and of the dotted disks are the fibres of the labelling of the
matrix computation. -/
theorem capLabel_eq_iff (lab : Fin n → Fin n) (x y : Port O (O.addLoops n)) :
    Cobordism.capLabel O lab x = Cobordism.capLabel O lab y ↔
      capLab (Equiv.refl (O.Loop ⊕ Fin n)) lab x = capLab (Equiv.refl (O.Loop ⊕ Fin n)) lab y := by
  rw [capLabel_eq_inr_capLab, capLabel_eq_inr_capLab]
  exact Sum.inr_injective.eq_iff

/-- The dots of the dotted disks in terms of the labelling of the matrix computation. -/
theorem capDots_eq (d : Fin n → ℕ) (x : Port O (O.addLoops n)) :
    capDots O d x = Sum.elim (fun _ => 0) d (capLab (Equiv.refl (O.Loop ⊕ Fin n)) id x) := by
  rcases x with i | l | m
  · exact i.elim0
  · rfl
  · change Sum.elim (fun _ => 0) (fun j => d (id j)) (O.splitLoop m) =
      Sum.elim (fun _ => 0) d (Sum.map id id (O.splitLoop m))
    rcases O.splitLoop m with l | j <;> rfl

/-- **Neck cutting for Khovanov's matrices on dotted cobordisms**: the matrix of a tube followed
by a dotted cobordism is the sum of the matrices of the two pairs of disks, one of them dotted,
followed by that cobordism. -/
theorem dottedEntry_neck_comp (D : DottedCobordism (O.addLoops 2) O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    ((neck O).comp D).dottedEntry S S' =
      ((caps O ![1, 0]).comp D).dottedEntry S S' + ((caps O ![0, 1]).comp D).dottedEntry S S' := by
  rw [dottedEntry_comp, dottedEntry_comp, dottedEntry_comp, ← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [← add_mul]
  congr 1
  exact dottedEntry_neck_eq (O' := O.addLoops 2) (Equiv.refl (O.Loop ⊕ Fin 2)) (neck O)
    (caps O ![1, 0]) (caps O ![0, 1]) (capLabel_eq_iff _)
    (fun x => by
      rcases x with i | l | m
      · exact i.elim0
      · rfl
      · change Sum.elim (fun _ => 0) (fun _ => 0) (O.splitLoop m) = 0
        rcases O.splitLoop m with l | j <;> rfl)
    (fun x => by
      rcases x with i | l | m
      · exact i.elim0
      · rfl
      · change (0 : ℕ) =
          Sum.elim (fun _ => 0) (fun _ => 0) (Sum.map id (fun _ => 0) (O.splitLoop m))
        rcases O.splitLoop m with l | j <;> rfl)
    (Multiset.map_zero _)
    (capLabel_eq_iff _) (fun _ => rfl) (capDots_eq _) rfl
    (capLabel_eq_iff _) (fun _ => rfl) (capDots_eq _) rfl S T

end DottedCobordism

end BarNatan
