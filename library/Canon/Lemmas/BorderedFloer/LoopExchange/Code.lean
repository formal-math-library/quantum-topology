/-
The code of a bordered diagram with its two loops exchanged.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.CurveTwist.Duality
import Canon.Lemmas.HeegaardFloer.MirrorCode

/-!
# Exchanging the loops in a code

With the two loops exchanged, the code of a bordered diagram is read from the other side of the
surface.  At the crossings other than the extra point this is the mirror of the code; at the extra
point the ends are in addition turned by a quarter, so that the corner of the base point stays in
its place and the other two boundary corners `1` and `3` change names.  The polygons from `x` to
`y` become those from `y` to `x`, and the structure matrix becomes the dual one.

## Main definitions

* `BorderedFloer.LoopExchange.exchangeEdge`, `exchangeCorner`, `exchangeLow`: the new code.

## Main results

* `BorderedFloer.LoopExchange.hasSmallFaces_exchange`: small faces stay small.
* `BorderedFloer.LoopExchange.typeDMatrix_exchange`: the structure matrix is dualised.
-/

noncomputable section

namespace BorderedFloer.LoopExchange

open Finset Function HeegaardFloer CurveTwist

variable {m g : ℕ}

/-- The quarter by which the ends at a crossing are turned: one at `p₀`, none elsewhere. -/
def quarter (p₀ p : Fin m) : ZMod 4 :=
  if p = p₀ then 1 else 0

/-- Turning the ends, and with them the corners, at `p₀` by a quarter. -/
def turn (p₀ : Fin m) : Fin m × ZMod 4 ≃ Fin m × ZMod 4 where
  toFun d := (d.1, d.2 + quarter p₀ d.1)
  invFun d := (d.1, d.2 - quarter p₀ d.1)
  left_inv d := by simp
  right_inv d := by simp

/-- The name of an end after the exchange. -/
def exchangeEnd (p₀ : Fin m) (d : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  turn p₀ (mirrorEnd d)

/-- The name of a corner after the exchange. -/
def exchangeCorner (p₀ : Fin m) (d : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  turn p₀ (mirrorCorner d)

/-- The arcs with the ends turned at `p₀`. -/
def turnEdge (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (d : Fin m × ZMod 4) :
    Fin m × ZMod 4 :=
  turn p₀ (edge ((turn p₀).symm d))

/-- The arcs with their new names. -/
def exchangeEdge (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) :
    Fin m × ZMod 4 → Fin m × ZMod 4 :=
  turnEdge p₀ (mirrorEdge edge)

/-- The curves through the crossings with the loops exchanged. -/
def exchangeLow (low : Fin m → Fin g ⊕ Fin 2) (p : Fin m) : Fin g ⊕ Fin 2 :=
  Sum.map id Fin.rev (low p)

/-- The exchanged arcs are the conjugates of the arcs. -/
theorem exchangeEdge_exchangeEnd (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (d : Fin m × ZMod 4) :
    exchangeEdge p₀ edge (exchangeEnd p₀ d) = exchangeEnd p₀ (edge d) := by
  simp [exchangeEdge, exchangeEnd, turnEdge, mirrorEdge]

/-- Exchanging twice restores an end. -/
theorem exchangeEnd_exchangeEnd (p₀ : Fin m) (d : Fin m × ZMod 4) :
    exchangeEnd p₀ (exchangeEnd p₀ d) = d := by
  refine Prod.ext rfl ?_
  show -(-d.2 + quarter p₀ d.1) + quarter p₀ d.1 = d.2
  ring

/-- Exchanging twice restores a corner. -/
theorem exchangeCorner_exchangeCorner (p₀ : Fin m) (d : Fin m × ZMod 4) :
    exchangeCorner p₀ (exchangeCorner p₀ d) = d := by
  refine Prod.ext rfl ?_
  show -(-d.2 - 1 + quarter p₀ d.1) - 1 + quarter p₀ d.1 = d.2
  ring

/-- At `p₀` the corner `j` becomes the corner `-j`. -/
theorem exchangeCorner_self (p₀ : Fin m) (j : ZMod 4) :
    exchangeCorner p₀ (p₀, j) = (p₀, -j) := by
  refine Prod.ext rfl ?_
  show -j - 1 + quarter p₀ p₀ = -j
  simp [quarter]

/-- Elsewhere the corner `j` becomes the corner `-j - 1`. -/
theorem exchangeCorner_of_ne {p₀ p : Fin m} (h : p ≠ p₀) (j : ZMod 4) :
    exchangeCorner p₀ (p, j) = (p, -j - 1) := by
  refine Prod.ext rfl ?_
  show -j - 1 + quarter p₀ p = -j - 1
  simp [quarter, h]

/-- The exchanged arcs are an involution. -/
theorem exchangeEdge_involutive {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, edge (edge d) = d) (d : Fin m × ZMod 4) :
    exchangeEdge p₀ edge (exchangeEdge p₀ edge d) = d := by
  simp [exchangeEdge, turnEdge, mirrorEdge_involutive hedge]

/-! ### Turning -/

section Turn

variable (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)

/-- Turning commutes with passing to the next corner. -/
theorem faceNext_turn (d : Fin m × ZMod 4) :
    faceNext (turnEdge p₀ edge) (turn p₀ d) = turn p₀ (faceNext edge d) := by
  simp only [faceNext, turnEdge, Equiv.symm_apply_apply]
  refine Prod.ext rfl ?_
  show (edge d).2 + quarter p₀ (edge d).1 - 1 = (edge d).2 - 1 + quarter p₀ (edge d).1
  ring

/-- The boundary circuits are turned. -/
theorem faceOf_turn (d : Fin m × ZMod 4) :
    faceOf (turnEdge p₀ edge) (turn p₀ d) = (faceOf edge d).image (turn p₀) := by
  rw [faceOf, faceOf, Finset.image_image]
  refine Finset.image_congr fun n _ => ?_
  simp only [Function.comp_apply]
  exact ((Semiconj.iterate_right (f := turn p₀) (ga := faceNext edge)
    (gb := faceNext (turnEdge p₀ edge)) (fun x => (faceNext_turn p₀ edge x).symm) n) d).symm

/-- A step of the search is turned. -/
theorem grow_turn (S T : Finset (Fin m × ZMod 4)) :
    grow (turnEdge p₀ edge) (S.image (turn p₀)) (T.image (turn p₀)) =
      (grow edge S T).image (turn p₀) := by
  rw [grow, grow, Finset.filter_image]
  refine congrArg _ (Finset.filter_congr fun d _ => ?_)
  have h : ∀ (x : Fin m × ZMod 4) (k : ZMod 4),
      ((turn p₀ x).1, (turn p₀ x).2 + k) = turn p₀ (x.1, x.2 + k) := fun x k =>
    Prod.ext rfl (by show x.2 + quarter p₀ x.1 + k = x.2 + k + quarter p₀ x.1; ring)
  have hsub : ((turn p₀ d).1, (turn p₀ d).2 - 1) = turn p₀ (d.1, d.2 - 1) := by
    simpa [sub_eq_add_neg] using h d (-1)
  have hnext : (∃ e ∈ T.image (turn p₀), faceNext (turnEdge p₀ edge) e = turn p₀ d) ↔
      ∃ e ∈ T, faceNext edge e = d := by
    simp only [Finset.exists_mem_image, faceNext_turn, EmbeddingLike.apply_eq_iff_eq]
  rw [hnext, h, hsub]
  simp only [(turn p₀).injective.mem_finset_image]

/-- An embedded disc stays one when turned. -/
theorem isEmbeddedDisc_turn {S : Finset (Fin m × ZMod 4)} (h : IsEmbeddedDisc edge S) :
    IsEmbeddedDisc (turnEdge p₀ edge) (S.image (turn p₀)) := by
  obtain ⟨h1, h2, d, hd, h3⟩ := h
  have hmem : ∀ x k, (((turn p₀ x).1, (turn p₀ x).2 + k) ∈ S.image (turn p₀)) ↔
      (x.1, x.2 + k) ∈ S := fun x k => by
    rw [show ((turn p₀ x).1, (turn p₀ x).2 + k) = turn p₀ (x.1, x.2 + k) from
      Prod.ext rfl (by show x.2 + quarter p₀ x.1 + k = x.2 + k + quarter p₀ x.1; ring),
      (turn p₀).injective.mem_finset_image]
  refine ⟨?_, fun p j hj hj2 => ?_, turn p₀ d, Finset.mem_image_of_mem _ hd, ?_⟩
  · have e1 : (S.image (turn p₀)).image Prod.fst = S.image Prod.fst := by
      rw [Finset.image_image]
      rfl
    have e2 : (S.image (turn p₀)).image (faceOf (turnEdge p₀ edge)) =
        (S.image (faceOf edge)).image (Finset.image (turn p₀)) := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => faceOf_turn p₀ edge x
    have e3 : (Finset.univ.filter fun x : Fin m × ZMod 4 =>
        x ∈ S.image (turn p₀) ∨ (x.1, x.2 - 1) ∈ S.image (turn p₀)) =
        (Finset.univ.filter fun x : Fin m × ZMod 4 => x ∈ S ∨ (x.1, x.2 - 1) ∈ S).image
          (turn p₀) := by
      ext y
      obtain ⟨x, rfl⟩ := (turn p₀).surjective y
      have hsub := hmem x (-1)
      simp only [← sub_eq_add_neg] at hsub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub,
        (turn p₀).injective.mem_finset_image]
    rw [e1, e2, e3, Finset.card_image_of_injective _
      (Finset.image_injective (turn p₀).injective),
      Finset.card_image_of_injective _ (turn p₀).injective]
    exact h1
  · obtain ⟨⟨q, i⟩, hqi, e⟩ := Finset.mem_image.1 hj
    obtain ⟨rfl, rfl⟩ : q = p ∧ i + quarter p₀ q = j := ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    exact (h2 q i hqi ((hmem (q, i) 2).1 hj2)).imp (hmem (q, i) 1).2 (hmem (q, i) 3).2
  · rw [Finset.card_image_of_injective _ (turn p₀).injective]
    suffices ∀ n, (grow (turnEdge p₀ edge) (S.image (turn p₀)))^[n] {turn p₀ d} =
        ((grow edge S)^[n] {d}).image (turn p₀) by rw [this, h3]
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, grow_turn]

end Turn

/-! ### The exchanged code -/

variable {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}

/-- The boundary circuits of the exchanged code. -/
theorem faceOf_exchange (hedge : ∀ d, edge (edge d) = d) (d : Fin m × ZMod 4) :
    faceOf (exchangeEdge p₀ edge) (exchangeCorner p₀ d) =
      (faceOf edge d).image (exchangeCorner p₀) := by
  rw [exchangeEdge, exchangeCorner, faceOf_turn, faceOf_mirrorEdge hedge, Finset.image_image]
  rfl

/-- The exchange of corners is injective. -/
theorem exchangeCorner_injective (p₀ : Fin m) : Injective (exchangeCorner p₀) :=
  LeftInverse.injective (exchangeCorner_exchangeCorner p₀)

/-- A corner is exchanged into a set exactly when its exchange is in the set. -/
theorem mem_image_exchangeCorner {S : Finset (Fin m × ZMod 4)} {d : Fin m × ZMod 4} :
    d ∈ S.image (exchangeCorner p₀) ↔ exchangeCorner p₀ d ∈ S := by
  rw [← (exchangeCorner_injective p₀).mem_finset_image (s := S),
    exchangeCorner_exchangeCorner]

/-- **Small faces stay small.** -/
theorem hasSmallFaces_exchange (hedge : ∀ d, edge (edge d) = d) {P : Finset (Fin m × ZMod 4)}
    (h : HasSmallFaces p₀ edge P) :
    HasSmallFaces p₀ (exchangeEdge p₀ edge) (P.image (exchangeCorner p₀)) := fun d hd => by
  have hd' : exchangeCorner p₀ d ∉ P := fun h' => hd (mem_image_exchangeCorner.2 h')
  have h0 := h _ hd'
  have e : faceOf (exchangeEdge p₀ edge) d =
      (faceOf edge (exchangeCorner p₀ d)).image (exchangeCorner p₀) := by
    rw [← faceOf_exchange hedge, exchangeCorner_exchangeCorner]
  have e1 : (faceOf (exchangeEdge p₀ edge) d).image Prod.fst =
      (faceOf edge (exchangeCorner p₀ d)).image Prod.fst := by
    rw [e, Finset.image_image]
    rfl
  have e2 : ((faceOf (exchangeEdge p₀ edge) d).filter fun x => x.1 = p₀) =
      ((faceOf edge (exchangeCorner p₀ d)).filter fun x => x.1 = p₀).image (exchangeCorner p₀) := by
    rw [e, Finset.filter_image]
    rfl
  rw [e1, e2, e, Finset.card_image_of_injective _ (exchangeCorner_injective p₀),
    Finset.card_image_of_injective _ (exchangeCorner_injective p₀)]
  exact h0

/-- The exchange keeps the number of corners at every crossing. -/
theorem cornerCount_exchange (S : Finset (Fin m × ZMod 4)) (p : Fin m) :
    cornerCount (S.image (exchangeCorner p₀)) p = cornerCount S p := by
  rw [← cornerCount_image_mirrorCorner S p]
  unfold cornerCount exchangeCorner
  refine Finset.card_equiv (Equiv.subRight (quarter p₀ p)) fun j => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
  rw [show (fun x => turn p₀ (mirrorCorner x)) = turn p₀ ∘ mirrorCorner from rfl,
    ← Finset.image_image, ← (turn p₀).injective.mem_finset_image (s := S.image mirrorCorner)
      (a := (p, j - quarter p₀ p))]
  simp [turn]

/-- Unions of boundary circuits are closed under passing to the next corner. -/
theorem faceNext_mem_iff_of_faces (hedge : ∀ d, edge (edge d) = d)
    {P : Finset (Fin m × ZMod 4)} {F : Finset (Finset (Fin m × ZMod 4))} (hF : F ⊆ faces edge P)
    (d : Fin m × ZMod 4) : faceNext edge d ∈ F.biUnion id ↔ d ∈ F.biUnion id := by
  have hmem : ∀ f ∈ F, faceNext edge d ∈ f ↔ d ∈ f := fun f hf => by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (hF hf)
    rw [mem_faceOf_comm hedge, mem_faceOf_comm hedge (x := d), mem_faceOf_iff hedge,
      mem_faceOf_iff hedge]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by rwa [iterate_succ_apply]⟩
    · rintro ⟨n, hn⟩
      have hper := (faceNext_injective hedge).mem_periodicPts d
      refine ⟨n + (minimalPeriod (faceNext edge) d - 1), ?_⟩
      rw [← iterate_succ_apply, Nat.succ_eq_add_one, add_assoc,
        Nat.sub_add_cancel (minimalPeriod_pos_of_mem_periodicPts hper), iterate_add_apply,
        (isPeriodicPt_minimalPeriod _ d), hn]
  simp only [Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (hmem f hf).1 h⟩, fun ⟨f, hf, h⟩ => ⟨f, hf, (hmem f hf).2 h⟩⟩

/-- **A counted polygon from `x` to `y` becomes one from `y` to `x`.** -/
theorem isCountedPolygon_exchange (hedge : ∀ d, edge (edge d) = d)
    {S : Finset (Fin m × ZMod 4)} (hS : ∀ d, faceNext edge d ∈ S ↔ d ∈ S) {x y : Finset (Fin m)}
    (h : IsCountedPolygon p₀ edge S x y) :
    IsCountedPolygon p₀ (exchangeEdge p₀ edge) (S.image (exchangeCorner p₀)) y x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · have h := h1 p hp
    have e0 : -(0 : ZMod 4) - 1 = 3 := rfl
    have e1 : -(1 : ZMod 4) - 1 = 2 := rfl
    have e2 : -(2 : ZMod 4) - 1 = 1 := rfl
    have e3 : -(3 : ZMod 4) - 1 = 0 := rfl
    simp only [mem_image_exchangeCorner, exchangeCorner_of_ne hp, e0, e1, e2, e3]
    omega
  · rw [cornerCount_exchange]
    exact h2 p hp
  · rw [cornerCount_exchange]
    exact h3 p (by rwa [Finset.union_comm])
  · rw [show S.image (exchangeCorner p₀) = (S.image mirrorCorner).image (turn p₀) by
      rw [Finset.image_image]; rfl]
    exact isEmbeddedDisc_turn p₀ _ (h4.mirror hedge hS)
  · rwa [mem_image_exchangeCorner, exchangeCorner_self, neg_zero]
  · simp only [cornerCount_exchange]
    exact h6

/-- The faces of the exchanged code. -/
theorem faces_exchange (hedge : ∀ d, edge (edge d) = d) (P : Finset (Fin m × ZMod 4)) :
    faces (exchangeEdge p₀ edge) (P.image (exchangeCorner p₀)) =
      (faces edge P).image (Finset.image (exchangeCorner p₀)) := by
  ext F
  simp only [faces, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨_, ⟨exchangeCorner p₀ d,
      fun h => hd ⟨_, h, exchangeCorner_exchangeCorner p₀ d⟩, rfl⟩, ?_⟩
    rw [← faceOf_exchange hedge, exchangeCorner_exchangeCorner]
  · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨exchangeCorner p₀ d, fun ⟨e, he, h⟩ => hd ?_, faceOf_exchange hedge d⟩
    rwa [← exchangeCorner_injective p₀ h]

variable {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)}

/-- The exchanged loops carry the same generators. -/
theorem isBorderedGenerator_exchange {x : Finset (Fin m)} :
    IsBorderedGenerator p₀ (exchangeLow low) up x ↔ IsBorderedGenerator p₀ low up x := by
  have h1 : ∀ p i, exchangeLow low p = Sum.inl i ↔ low p = Sum.inl i := fun p i => by
    rcases hp : low p with j | s <;> simp [exchangeLow, hp]
  have h2 : ∀ p, (∃ s, exchangeLow low p = Sum.inr s) ↔ ∃ s, low p = Sum.inr s := fun p => by
    rcases hp : low p with j | s <;> simp [exchangeLow, hp]
  simp only [IsBorderedGenerator, h1, h2]

/-- The exchange flips the idempotent of a generator. -/
theorem generatorIdem_exchange {x : Finset (Fin m)} (hx : IsBorderedGenerator p₀ low up x) :
    generatorIdem (exchangeLow low) x = generatorIdem low x + 1 := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hx.2.2.2
  have hmem : ∀ q, (q ∈ x ∧ ∃ s, low q = Sum.inr s) ↔ q = p := fun q => by
    rw [← Finset.mem_singleton, ← hp, Finset.mem_filter]
  obtain ⟨hpx, s, hs⟩ := (hmem p).2 rfl
  have hiff : ∀ (low' : Fin m → Fin g ⊕ Fin 2) (t : Fin 2),
      (∀ q, (∃ u, low' q = Sum.inr u) → ∃ u, low q = Sum.inr u) → low' p = Sum.inr t →
        ((∃ q ∈ x, low' q = Sum.inr 0) ↔ t = 0) := fun low' t hsome ht => by
    refine ⟨fun ⟨q, hq, h⟩ => ?_, fun h => ⟨p, hpx, by rw [ht, h]⟩⟩
    have := (hmem q).1 ⟨hq, hsome q ⟨0, h⟩⟩
    subst this
    exact Sum.inr_injective (ht.symm.trans h)
  have h1 := hiff low s (fun q h => h) hs
  have h2 := hiff (exchangeLow low) (Fin.rev s) (fun q h => by
    rcases hq : low q with j | u
    · simp [exchangeLow, hq] at h
    · exact ⟨u, rfl⟩) (by simp [exchangeLow, hs])
  simp only [generatorIdem, h1, h2]
  fin_cases s <;> rfl

/-- The Reeb elements and idempotents of the exchanged labels. -/
theorem coe_ι_mul_ρ_mul_ι_exchange (i j : ZMod 2) (T : Finset (ZMod 4)) (a b : Fin 4) :
    ((TorusAlgebra.ι (j + 1) * TorusAlgebra.ρ (T.image Neg.neg) *
        TorusAlgebra.ι (i + 1) : TorusAlgebra).1 a b) =
      (TorusAlgebra.ι i * TorusAlgebra.ρ T * TorusAlgebra.ι j : TorusAlgebra).1
        (Fin.rev b) (Fin.rev a) := by
  have hdiag : ∀ i : ZMod 2, (TorusAlgebra.ι i).1 =
      Matrix.diagonal fun a => (TorusAlgebra.ι i).1 a a := by decide +kernel
  have hι : ∀ (i : ZMod 2) (a : Fin 4), (TorusAlgebra.ι (i + 1)).1 a a =
      (TorusAlgebra.ι i).1 a.rev a.rev := by decide +kernel
  have hρ : ∀ (a b : Fin 4) (T : Finset (ZMod 4)), (TorusAlgebra.ρ (T.image Neg.neg)).1 a b =
      (TorusAlgebra.ρ T).1 b.rev a.rev := by decide +kernel
  have hmul : ∀ (i j : ZMod 2) (x : TorusAlgebra) (a b : Fin 4),
      (TorusAlgebra.ι i * x * TorusAlgebra.ι j : TorusAlgebra).1 a b =
        (TorusAlgebra.ι i).1 a a * x.1 a b * (TorusAlgebra.ι j).1 b b := fun i j x a b => by
    show ((TorusAlgebra.ι i).1 * x.1 * (TorusAlgebra.ι j).1) a b = _
    rw [hdiag i, hdiag j, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq]
  rw [hmul, hmul, hι, hι, hρ]
  ring

/-- **The structure matrix of the exchanged code is the dual one.** -/
theorem typeDMatrix_exchange (hedge : ∀ d, edge (edge d) = d) (P : Finset (Fin m × ZMod 4))
    (x y : {x : Finset (Fin m) // IsBorderedGenerator p₀ (exchangeLow low) up x}) :
    typeDMatrix p₀ (exchangeEdge p₀ edge) (exchangeLow low) up
        (P.image (exchangeCorner p₀)) x y =
      dualMatrix (typeDMatrix p₀ edge low up P) ⟨x, isBorderedGenerator_exchange.1 x.2⟩
        ⟨y, isBorderedGenerator_exchange.1 y.2⟩ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  have hx' := isBorderedGenerator_exchange.1 hx
  have hy' := isBorderedGenerator_exchange.1 hy
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  have hblock := congrFun (congrFun (block_dualMatrix (typeDMatrix p₀ edge low up P) a b)
    ⟨x, hx'⟩) ⟨y, hy'⟩
  simp only [block, Matrix.map_apply, Matrix.transpose_apply] at hblock
  rw [hblock, typeDMatrix, typeDMatrix, generatorIdem_exchange hx', generatorIdem_exchange hy',
    faces_exchange hedge]
  simp only [Finset.mul_sum, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  have himage : Injective fun F : Finset (Finset (Fin m × ZMod 4)) =>
      F.image (Finset.image (exchangeCorner p₀)) :=
    Finset.image_injective (Finset.image_injective (exchangeCorner_injective p₀))
  have hunion : ∀ F : Finset (Finset (Fin m × ZMod 4)),
      (F.image (Finset.image (exchangeCorner p₀))).biUnion id =
        (F.biUnion id).image (exchangeCorner p₀) := fun F => by
    rw [Finset.image_biUnion, Finset.biUnion_image]
    rfl
  refine (Finset.sum_bij (fun F _ => F.image (Finset.image (exchangeCorner p₀)))
    (fun F hF => ?_) (fun F _ F' _ h => himage h) (fun F hF => ?_) fun F hF => ?_).symm
  · rw [Finset.mem_filter, Finset.mem_powerset] at hF ⊢
    exact ⟨Finset.image_subset_image hF.1, by
      rw [hunion]
      exact isCountedPolygon_exchange hedge (faceNext_mem_iff_of_faces hedge hF.1) hF.2⟩
  · rw [Finset.mem_filter, Finset.mem_powerset, Finset.subset_image_iff] at hF
    obtain ⟨⟨F, hF₀, rfl⟩, hc⟩ := hF
    refine ⟨F, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hF₀, ?_⟩, rfl⟩
    rw [hunion] at hc
    have hedge' := exchangeEdge_involutive (p₀ := p₀) hedge
    have hS' : ∀ d, faceNext (exchangeEdge p₀ edge) d ∈ (F.biUnion id).image (exchangeCorner p₀) ↔
        d ∈ (F.biUnion id).image (exchangeCorner p₀) := fun d => by
      rw [← hunion]
      exact faceNext_mem_iff_of_faces hedge'
        (by rw [faces_exchange hedge]; exact Finset.image_subset_image hF₀) d
    have h := isCountedPolygon_exchange (p₀ := p₀) hedge' hS' hc
    have he : exchangeEdge p₀ (exchangeEdge p₀ edge) = edge := funext fun d => by
      have h₁ := exchangeEdge_exchangeEnd p₀ (exchangeEdge p₀ edge) (exchangeEnd p₀ d)
      have h₂ := exchangeEdge_exchangeEnd p₀ edge d
      rw [exchangeEnd_exchangeEnd, h₂, exchangeEnd_exchangeEnd] at h₁
      exact h₁
    rwa [he, Finset.image_image, show exchangeCorner p₀ ∘ exchangeCorner p₀ = id from
      funext (exchangeCorner_exchangeCorner p₀), Finset.image_id] at h
  · have hlabels : (Finset.univ.filter fun j => (p₀, j) ∈
        (F.image (Finset.image (exchangeCorner p₀))).biUnion id) =
        (Finset.univ.filter fun j => (p₀, j) ∈ F.biUnion id).image Neg.neg := by
      ext j
      rw [hunion, Finset.mem_filter, mem_image_exchangeCorner, exchangeCorner_self,
        Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨-j, h, neg_neg j⟩, fun ⟨i, hi, h⟩ => by rwa [← h, neg_neg]⟩
    have hρ : ∀ S : Finset (Fin m × ZMod 4), (if cornerCount S p₀ = 0 then (1 : TorusAlgebra)
        else TorusAlgebra.ρ (Finset.univ.filter fun j => (p₀, j) ∈ S)) =
        TorusAlgebra.ρ (Finset.univ.filter fun j => (p₀, j) ∈ S) := fun S => by
      split_ifs with h
      · rw [Finset.card_eq_zero.1 h, TorusAlgebra.one_def, TorusAlgebra.ρ, if_pos rfl]
      · rfl
    rw [hρ, hρ, hlabels, coe_ι_mul_ρ_mul_ι_exchange]

end BorderedFloer.LoopExchange
