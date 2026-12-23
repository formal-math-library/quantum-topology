import Canon.Other.Proofs.Lemmas.FiniteType.LMO.AllPairings
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PartialPairing

/-!
# Sums over the pairings of coloured legs within each colour

The negative-dimensional integral of Bar-Natan, Garoufalidis, Rozansky and Thurston joins the legs
of a graph in all ways that pair legs of equal colours, a circle without vertices being worth a
fixed scalar `δ`. This file studies that sum, composed with a linear map `φ` of graphs without
legs.

## Main definitions

* `Canon.FiniteType.LeggedGraph.ColourPairing c`: the pairings that keep the colours `c`.
* `Canon.FiniteType.LeggedGraph.colourSum φ δ c`: the sum over these pairings of `φ` of the joined
  graph.
* `Canon.FiniteType.LeggedGraph.joinPair δ h`: two legs joined, the others keeping their names.

## Main results

* `Canon.FiniteType.LeggedGraph.colourSum_eq_zero`: the sum vanishes when one colour has `2n + 2`
  legs and `φ` kills the sums over all pairings of `2n + 2` legs.
* `Canon.FiniteType.LeggedGraph.colourSum_eq_sum_partner`: the sum split at the partner of a leg.
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

attribute [local instance] LegPairing.fintype

variable {L L' ι : Type}

/-- The pairings of coloured legs in which both legs of every pair have the same colour. -/
abbrev ColourPairing (c : L → ι) : Type :=
  {σ : LegPairing L // ∀ l, c (σ.1 l) = c l}

/-- Finitely many coloured legs have finitely many pairings within the colours. -/
@[implicit_reducible]
def ColourPairing.fintype [Fintype L] (c : L → ι) : Fintype (ColourPairing c) :=
  Fintype.ofFinite _

attribute [local instance] ColourPairing.fintype

/-- A pairing within the colours carried along a bijection of legs that keeps the colours. -/
def ColourPairing.congr {c : L → ι} {c' : L' → ι} (e : L ≃ L') (h : ∀ l, c' (e l) = c l) :
    ColourPairing c ≃ ColourPairing c' :=
  (LegPairing.congr e).subtypeEquiv fun σ => by
    simp [e.surjective.forall, h]

variable {R : Type} [CommRing R] [Fintype L] [Fintype L'] {M : Type*} [AddCommGroup M] [Module R M]
  (φ : LeggedSpace R Empty →ₗ[R] M) (δ : R)

/-- The sum, over the pairings of the legs within the colours `c`, of `φ` of the graph with the
legs joined along the pairing. -/
def colourSum (c : L → ι) : LeggedSpace R L →ₗ[R] M :=
  ∑ σ : ColourPairing c,
    φ ∘ₗ joinLegsCls R δ σ.1.2.1 σ.1.2.2 ∘ₗ mapLegsCls R (Equiv.sumEmpty L Empty).symm

/-- The value of the sum over pairings within colours. -/
theorem colourSum_apply (c : L → ι) (u : LeggedSpace R L) :
    colourSum φ δ c u = ∑ σ : ColourPairing c,
      φ (joinLegsCls R δ σ.1.2.1 σ.1.2.2 (mapLegsCls R (Equiv.sumEmpty L Empty).symm u)) :=
  LinearMap.sum_apply _ _ _

/-- The sum over pairings within colours does not see the names of the legs. -/
theorem colourSum_mapLegsCls {c : L → ι} {c' : L' → ι} (e : L ≃ L') (h : ∀ l, c' (e l) = c l)
    (u : LeggedSpace R L) :
    colourSum φ δ c' (mapLegsCls R e u) = colourSum φ δ c u := by
  rw [colourSum_apply, colourSum_apply]
  refine (Fintype.sum_equiv (ColourPairing.congr e h) _ _ fun σ => congrArg φ ?_).symm
  have key := (joinLegsCls_mapLegsCls δ σ.1.2.1 σ.1.2.2 (LegPairing.congr e σ.1).2.1
    (LegPairing.congr e σ.1).2.2 e (Equiv.refl Empty)
    (fun j => (LegPairing.congr_apply e σ.1 j).symm)
    (mapLegsCls R (Equiv.sumEmpty L Empty).symm u)).trans (mapLegsCls_refl _)
  rw [← key, mapLegsCls_trans]
  refine Eq.trans ?_ (congrArg _ (mapLegsCls_trans _ _ _).symm)
  refine congrArg (joinLegsCls R δ _ _)
    (LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext fun l => ?_)) u)
  rfl

section Split

variable [DecidableEq L]

/-- The legs other than two given ones, and these two. -/
def pairFirst {ℓ x : L} (h : ℓ ≠ x) : Fin 2 ⊕ {l : L // l ≠ ℓ ∧ l ≠ x} ≃ L where
  toFun := Sum.elim ![ℓ, x] Subtype.val
  invFun l := if h₁ : l = ℓ then .inl 0 else if h₂ : l = x then .inl 1 else .inr ⟨l, h₁, h₂⟩
  left_inv := by
    rintro (i | ⟨l, h₁, h₂⟩)
    · fin_cases i <;> simp [h.symm]
    · simp [h₁, h₂]
  right_inv l := by
    by_cases h₁ : l = ℓ
    · simp [h₁]
    · by_cases h₂ : l = x
      · simp [h₂, h.symm]
      · simp [h₁, h₂]

omit [Fintype L] in
/-- The first of the two legs. -/
@[simp] theorem pairFirst_inl_zero {ℓ x : L} (h : ℓ ≠ x) : pairFirst h (.inl 0) = ℓ := rfl

omit [Fintype L] in
/-- The second of the two legs. -/
@[simp] theorem pairFirst_inl_one {ℓ x : L} (h : ℓ ≠ x) : pairFirst h (.inl 1) = x := rfl

omit [Fintype L] in
/-- One of the other legs. -/
@[simp] theorem pairFirst_inr {ℓ x : L} (h : ℓ ≠ x) (l : {l : L // l ≠ ℓ ∧ l ≠ x}) :
    pairFirst h (.inr l) = l := rfl

/-- The legs `ℓ` and `x` joined, the other legs keeping their names. -/
def joinPair {ℓ x : L} (h : ℓ ≠ x) :
    LeggedSpace R L →ₗ[R] LeggedSpace R {l : L // l ≠ ℓ ∧ l ≠ x} :=
  joinLegsCls R δ swap_two_involutive swap_two_ne ∘ₗ mapLegsCls R (pairFirst h).symm

omit [Fintype L] in
/-- A pairing within colours in which `x` is the partner of `ℓ` is one of the other legs. -/
def partnerEquiv {c : L → ι} {ℓ x : L} (h : ℓ ≠ x) (hc : c x = c ℓ) :
    ColourPairing (fun l : {l : L // l ≠ ℓ ∧ l ≠ x} => c l) ≃
      {σ : ColourPairing c // σ.1.1 ℓ = x} where
  toFun τ := ⟨⟨LegPairing.congr (pairFirst h)
      ⟨(Equiv.swap (0 : Fin 2) 1).sumCongr τ.1.1, sumCongr_involutive.2 ⟨swap_two_involutive, τ.1.2.1⟩,
        sumCongr_ne swap_two_ne τ.1.2.2⟩, by
      rw [(pairFirst h).surjective.forall]
      intro y
      rw [LegPairing.congr_apply]
      rcases y with i | l
      · fin_cases i <;> simp [hc]
      · simp [τ.2]⟩, by
      simpa using LegPairing.congr_apply (pairFirst h)
        ⟨(Equiv.swap (0 : Fin 2) 1).sumCongr τ.1.1, sumCongr_involutive.2 ⟨swap_two_involutive, τ.1.2.1⟩,
          sumCongr_ne swap_two_ne τ.1.2.2⟩ (.inl 0)⟩
  invFun σ :=
    have hx : σ.1.1.1 x = ℓ := by
      exact (congrArg σ.1.1.1 σ.2).symm.trans (σ.1.1.2.1 ℓ)
    have hmem : ∀ l, (σ.1.1.1 l ≠ ℓ ∧ σ.1.1.1 l ≠ x) ↔ l ≠ ℓ ∧ l ≠ x := fun l => by
      have h₁ : σ.1.1.1 l = ℓ ↔ l = x :=
        (iff_of_eq (congrArg (σ.1.1.1 l = ·) hx.symm)).trans σ.1.1.1.apply_eq_iff_eq
      have h₂ : σ.1.1.1 l = x ↔ l = ℓ :=
        (iff_of_eq (congrArg (σ.1.1.1 l = ·) σ.2.symm)).trans σ.1.1.1.apply_eq_iff_eq
      rw [Ne, Ne, h₁, h₂, and_comm]
    ⟨⟨σ.1.1.1.subtypePerm hmem, fun l => Subtype.ext (σ.1.1.2.1 l),
      fun l e => σ.1.1.2.2 l (congrArg Subtype.val e)⟩, fun l => σ.1.2 l⟩
  left_inv τ := by
    refine Subtype.ext (Subtype.ext (Equiv.ext fun l => Subtype.ext ?_))
    simpa using LegPairing.congr_apply (pairFirst h)
      ⟨(Equiv.swap (0 : Fin 2) 1).sumCongr τ.1.1, sumCongr_involutive.2 ⟨swap_two_involutive, τ.1.2.1⟩,
        sumCongr_ne swap_two_ne τ.1.2.2⟩ (.inr l)
  right_inv σ := by
    have hx : σ.1.1.1 x = ℓ := by
      exact (congrArg σ.1.1.1 σ.2).symm.trans (σ.1.1.2.1 ℓ)
    refine Subtype.ext (Subtype.ext (Subtype.ext (Equiv.ext ?_)))
    rw [(pairFirst h).surjective.forall]
    intro y
    refine (LegPairing.congr_apply _ _ y).trans ?_
    rcases y with i | l
    · fin_cases i
      · exact σ.2.symm
      · exact hx.symm
    · rfl

omit [Fintype L] [DecidableEq L] in
/-- A pairing with two more legs, which are joined to each other. -/
def swapPairing {L : Type} (τ : LegPairing L) : LegPairing (Fin 2 ⊕ L) :=
  ⟨(Equiv.swap (0 : Fin 2) 1).sumCongr τ.1, sumCongr_involutive.2 ⟨swap_two_involutive, τ.2.1⟩,
    sumCongr_ne swap_two_ne τ.2.2⟩

/-- Joining along a pairing in which `ℓ` and `x` are partners is joining these two legs and then
the others. -/
theorem joinLegsCls_pairFirst {ℓ x : L} (h : ℓ ≠ x) (τ : LegPairing {l : L // l ≠ ℓ ∧ l ≠ x})
    (u : LeggedSpace R L) :
    joinLegsCls R δ (LegPairing.congr (pairFirst h) (swapPairing τ)).2.1
        (LegPairing.congr (pairFirst h) (swapPairing τ)).2.2
        (mapLegsCls R (Equiv.sumEmpty L Empty).symm u) =
      joinLegsCls R δ τ.2.1 τ.2.2
        (mapLegsCls R (Equiv.sumEmpty {l : L // l ≠ ℓ ∧ l ≠ x} Empty).symm (joinPair δ h u)) := by
  rw [joinPair, LinearMap.comp_apply]
  have h₁ := joinLegsCls_mapLegsCls δ swap_two_involutive swap_two_ne swap_two_involutive
    swap_two_ne (Equiv.refl (Fin 2)) (Equiv.sumEmpty {l : L // l ≠ ℓ ∧ l ≠ x} Empty).symm
    (fun _ => rfl) (mapLegsCls R (pairFirst h).symm u)
  rw [← h₁, joinLegsCls_compose, mapLegsCls_trans, mapLegsCls_trans]
  refine Eq.symm ((mapLegsCls_refl _).symm.trans ((joinLegsCls_mapLegsCls δ (swapPairing τ).2.1
    (swapPairing τ).2.2 (LegPairing.congr (pairFirst h) (swapPairing τ)).2.1
    (LegPairing.congr (pairFirst h) (swapPairing τ)).2.2 (pairFirst h) (Equiv.refl Empty)
    (fun j => (LegPairing.congr_apply _ _ j).symm) _).symm.trans ?_))
  refine congrArg (joinLegsCls R δ _ _) ?_
  rw [mapLegsCls_trans]
  refine LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext fun l => ?_)) u
  obtain ⟨y, rfl⟩ := (pairFirst h).surjective l
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases y with i | l <;> rfl

/-- The sum over pairings within colours, split at the partner of the leg `ℓ`. -/
theorem colourSum_eq_sum_partner [DecidableEq ι] (c : L → ι) (ℓ : L) (u : LeggedSpace R L) :
    colourSum φ δ c u = ∑ x : {x : L // ℓ ≠ x ∧ c x = c ℓ},
      colourSum φ δ (fun l : {l : L // l ≠ ℓ ∧ l ≠ (x : L)} => c l) (joinPair δ x.2.1 u) := by
  classical
  rw [colourSum_apply]
  set p : ColourPairing c → {x : L // ℓ ≠ x ∧ c x = c ℓ} := fun σ =>
    ⟨σ.1.1 ℓ, (σ.1.2.2 ℓ).symm, σ.2 ℓ⟩
  rw [← Finset.sum_fiberwise Finset.univ p]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [colourSum_apply,
    Finset.sum_subtype (p := fun σ : ColourPairing c => σ.1.1 ℓ = x) _ (fun σ => by
      simp [p, Subtype.ext_iff]) (fun σ : ColourPairing c =>
      φ (joinLegsCls R δ σ.1.2.1 σ.1.2.2 (mapLegsCls R (Equiv.sumEmpty L Empty).symm u)))]
  exact (Fintype.sum_equiv (partnerEquiv x.2.1 x.2.2) _ _ fun τ =>
    congrArg φ (joinLegsCls_pairFirst δ x.2.1 τ.1 u).symm).symm

end Split

section Vanish

/-- The legs not coloured `b`, and those coloured `b`. -/
def colourBlock [DecidableEq ι] (c : L → ι) (b : ι) :
    {l : L // c l ≠ b} ⊕ {l : L // c l = b} ≃ L :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl fun l => c l = b)

omit [Fintype L] in
/-- A pairing within colours is one of the legs coloured `b` and one of the others. -/
def blockEquiv [DecidableEq ι] (c : L → ι) (b : ι) :
    ColourPairing (fun l : {l : L // c l ≠ b} => c l) × LegPairing {l : L // c l = b} ≃
      ColourPairing c where
  toFun p := ⟨LegPairing.congr (colourBlock c b)
      ⟨p.1.1.1.sumCongr p.2.1, sumCongr_involutive.2 ⟨p.1.1.2.1, p.2.2.1⟩,
        sumCongr_ne p.1.1.2.2 p.2.2.2⟩, by
      rw [(colourBlock c b).surjective.forall]
      rintro (l | l)
      · rw [LegPairing.congr_apply]
        exact p.1.2 l
      · rw [LegPairing.congr_apply]
        exact (p.2.1 l).2.trans l.2.symm⟩
  invFun σ :=
    (⟨⟨σ.1.1.subtypePerm fun l => by rw [σ.2], fun l => Subtype.ext (σ.1.2.1 l),
      fun l e => σ.1.2.2 l (congrArg Subtype.val e)⟩, fun l => σ.2 l⟩,
     ⟨σ.1.1.subtypePerm fun l => by rw [σ.2], fun l => Subtype.ext (σ.1.2.1 l),
      fun l e => σ.1.2.2 l (congrArg Subtype.val e)⟩)
  left_inv p := by
    set σ' : LegPairing ({l : L // c l ≠ b} ⊕ {l : L // c l = b}) := ⟨p.1.1.1.sumCongr p.2.1,
      sumCongr_involutive.2 ⟨p.1.1.2.1, p.2.2.1⟩, sumCongr_ne p.1.1.2.2 p.2.2.2⟩
    refine Prod.ext (Subtype.ext (Subtype.ext (Equiv.ext fun l => Subtype.ext ?_)))
      (Subtype.ext (Equiv.ext fun l => Subtype.ext ?_))
    · exact (LegPairing.congr_apply (colourBlock c b) σ' (.inl l)).trans rfl
    · exact (LegPairing.congr_apply (colourBlock c b) σ' (.inr l)).trans rfl
  right_inv σ := by
    refine Subtype.ext (Subtype.ext (Equiv.ext ?_))
    rw [(colourBlock c b).surjective.forall]
    rintro (l | l) <;> exact (LegPairing.congr_apply _ _ _).trans rfl

/-- If `φ` kills the sums over all pairings of `2n + 2` legs and one colour has `2n + 2` legs, the
sum over the pairings within colours vanishes. -/
theorem colourSum_eq_zero [DecidableEq ι] {n : ℕ}
    (hφ : ∀ (J : Type) [Fintype J], Fintype.card J = 2 * n + 2 →
      ∀ v : LeggedSpace R (J ⊕ Empty), φ (joinAllPairings R J Empty δ v) = 0)
    (c : L → ι) {b : ι} (hb : Fintype.card {l : L // c l = b} = 2 * n + 2) (u : LeggedSpace R L) :
    colourSum φ δ c u = 0 := by
  set A := {l : L // c l ≠ b}
  set B := {l : L // c l = b}
  rw [colourSum_apply, ← (blockEquiv c b).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have key : ∀ σ : LegPairing B,
      φ (joinLegsCls R δ (blockEquiv c b (τ, σ)).1.2.1 (blockEquiv c b (τ, σ)).1.2.2
        (mapLegsCls R (Equiv.sumEmpty L Empty).symm u)) =
      φ (joinLegsCls R δ σ.2.1 σ.2.2 (joinLegsCls R δ τ.1.2.1 τ.1.2.2
        (mapLegsCls R ((colourBlock c b).symm.trans
          ((Equiv.refl A).sumCongr (Equiv.sumEmpty B Empty).symm)) u))) := by
    intro σ
    refine congrArg φ ?_
    rw [joinLegsCls_compose, mapLegsCls_trans]
    set σ' : LegPairing (A ⊕ B) := ⟨τ.1.1.sumCongr σ.1,
      sumCongr_involutive.2 ⟨τ.1.2.1, σ.2.1⟩, sumCongr_ne τ.1.2.2 σ.2.2⟩
    refine Eq.trans ?_ ((joinLegsCls_mapLegsCls δ σ'.2.1 σ'.2.2
      (LegPairing.congr (colourBlock c b) σ').2.1 (LegPairing.congr (colourBlock c b) σ').2.2
      (colourBlock c b) (Equiv.refl Empty) (fun j => (LegPairing.congr_apply _ σ' j).symm) _).trans
      (mapLegsCls_refl _))
    refine congrArg (joinLegsCls R δ _ _) ?_
    rw [mapLegsCls_trans]
    refine LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext fun l => ?_)) u
    obtain ⟨y, rfl⟩ := (colourBlock c b).surjective l
    rcases y with l | l
    · simp [colourBlock]
    · simp [colourBlock]
      rfl
  rw [Finset.sum_congr rfl fun σ _ => key σ, ← map_sum, ← joinAllPairings_apply]
  exact hφ B hb _

end Vanish

end Canon.FiniteType.LeggedGraph

end
