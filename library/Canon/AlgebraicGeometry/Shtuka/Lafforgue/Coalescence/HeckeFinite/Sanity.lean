import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Coalescence.HeckeFinite

noncomputable section

open AlgebraicGeometry Chtouca

namespace HeckeFiniteCoalescenceSanity

/-- The stalk `ℚ` at every point of `X^A = (A → Unit)` and every truncation. -/
abbrev QStalk (A : Type) : (A → Unit) → Unit → Type := fun _ _ => ℚ

/-- Identity transition maps between the truncations. -/
def idTr (A : Type) (x : A → Unit) (μ ν : Unit) (_ : μ ≤ ν) : QStalk A x μ →ₗ[ℚ] QStalk A x ν :=
  LinearMap.id

/-- The stalk isomorphism `χ x µ = 2 • -` along `ζ_∅ = Empty.elim : Empty → Unit`. -/
def twice (x : Unit → Unit) (μ : Unit) :
    QStalk Empty (coalescenceDiagonal (Empty.elim : Empty → Unit) x) μ ≃ₗ[ℚ] QStalk Unit x μ :=
  LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero

/-- `twice` commutes with the identity transition maps. -/
theorem twice_compat (x : Unit → Unit) (μ ν : Unit) (h : μ ≤ ν) :
    (twice x ν).toLinearMap ∘ₗ
        idTr Empty (coalescenceDiagonal (Empty.elim : Empty → Unit) x) μ ν h =
      idTr Unit x μ ν h ∘ₗ (twice x μ).toLinearMap :=
  LinearMap.ext fun _ => rfl

/-- With the identity as the only Hecke operator, every vector is Hecke-finite over `ℤ`: it
spans a finitely generated stable `ℤ`-submodule. -/
theorem mem_heckeFinitePart_id {V : Type*} [AddCommGroup V] [Module ℚ V] (v : V) :
    v ∈ heckeFinitePart ℤ (fun _ : Unit => (LinearMap.id : Module.End ℚ V)) :=
  ⟨Submodule.span ℤ {v}, Submodule.fg_span_singleton v, fun _ _ hm => hm,
    Submodule.mem_span_singleton_self v⟩

/-- With no Hecke operators (`ι` empty) every vector is Hecke-finite: it spans a finitely
generated `E`-submodule, stable under every one of the (no) operators. -/
theorem mem_heckeFinitePart_empty {E V : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    (v : V) : v ∈ heckeFinitePart E (Empty.elim : Empty → Module.End E V) :=
  ⟨Submodule.span E {v}, Submodule.fg_span_singleton v, fun i => i.elim,
    Submodule.mem_span_singleton_self v⟩

/-- Example: `ζ_∅ = Empty.elim : ∅ → {0}`, with the supplied stalk
isomorphism `χ = 2 • -` (deliberately NOT the (8.4) identification): the colimit sends the class
of `1` in `lim_µ H_{∅}` to the class of `2` in `lim_µ H_{{0}}`. -/
theorem stalkCoalescence_empty_unit :
    stalkCoalescence (QStalk Empty) (idTr Empty) (QStalk Unit) (idTr Unit)
        (Empty.elim : Empty → Unit) twice twice_compat (fun _ => ())
        (Module.DirectLimit.of ℚ Unit _ _ () (1 : ℚ)) =
      Module.DirectLimit.of ℚ Unit (QStalk Unit fun _ => ()) (idTr Unit fun _ => ()) ()
        (2 : ℚ) := by
  rw [stalkCoalescence, Module.DirectLimit.congr_apply_of]
  congr 1
  change (2 : ℚ) * 1 = 2
  rw [mul_one]

/-- Agreement with Mathlib's `Module.DirectLimit.congr`: on the `ζ_∅` example
`stalkCoalescence` is the colimit of the stalk isomorphisms, with no twist. -/
theorem stalkCoalescence_eq_congr_emptyUnit :
    stalkCoalescence (QStalk Empty) (idTr Empty) (QStalk Unit) (idTr Unit)
        (Empty.elim : Empty → Unit) twice twice_compat (fun _ => ()) =
      Module.DirectLimit.congr (twice fun _ => ()) (twice_compat fun _ => ()) :=
  rfl

section General

variable {E : Type*} [CommRing E] {X I J Λ : Type*} [Preorder Λ] [DecidableEq Λ]
  (HI : (I → X) → Λ → Type*) [∀ x μ, AddCommGroup (HI x μ)] [∀ x μ, Module E (HI x μ)]
  (trI : ∀ x μ ν, μ ≤ ν → HI x μ →ₗ[E] HI x ν)
  (HJ : (J → X) → Λ → Type*) [∀ x μ, AddCommGroup (HJ x μ)] [∀ x μ, Module E (HJ x μ)]
  (trJ : ∀ x μ ν, μ ≤ ν → HJ x μ →ₗ[E] HJ x ν)
  (ζ : I → J) (χ : ∀ x μ, HI (coalescenceDiagonal ζ x) μ ≃ₗ[E] HJ x μ)
  (hχ : ∀ x μ ν (h : μ ≤ ν),
    (χ x ν).toLinearMap ∘ₗ trI (coalescenceDiagonal ζ x) μ ν h = trJ x μ ν h ∘ₗ (χ x μ).toLinearMap)

/-- On stalk classes: `stalkCoalescence` sends the class of `v ∈ HI (Δ_ζ x) µ` to the class of
`χ x µ v ∈ HJ x µ`. -/
theorem stalkCoalescence_of (x : J → X) (μ : Λ) (v : HI (coalescenceDiagonal ζ x) μ) :
    stalkCoalescence HI trI HJ trJ ζ χ hχ x
        (Module.DirectLimit.of E Λ _ (trI (coalescenceDiagonal ζ x)) μ v) =
      Module.DirectLimit.of E Λ _ (trJ x) μ (χ x μ v) :=
  Module.DirectLimit.congr_apply_of _ _ _

/-- Degenerate case `ζ = id` with the identity stalk isomorphisms `χ x µ = refl`: the colimit
isomorphism is the identity of `lim_µ HI x µ`. -/
theorem stalkCoalescence_id_refl (x : I → X) :
    (stalkCoalescence HI trI HI trI id (fun x μ => LinearEquiv.refl E (HI x μ))
      (fun _ _ _ _ => LinearMap.ext fun _ => rfl) x).toLinearMap = LinearMap.id := by
  refine Module.DirectLimit.hom_ext fun μ => LinearMap.ext fun w => ?_
  exact Module.DirectLimit.congr_apply_of (G := HI (coalescenceDiagonal id x))
    (fun μ => LinearEquiv.refl E (HI x μ)) (fun _ _ _ => LinearMap.ext fun _ => rfl) w

end General

/-- For `ζ_∅ = Empty.elim : ∅ → {0}`, on the Hecke-finite
parts (`O_E = ℤ`, the identity as Hecke operator), with the supplied stalk isomorphism `χ = 2 • -`
(deliberately NOT the (8.4) identification): `χ_ζ` sends the Hecke-finite class of `1` in
`H_{∅,1}` to the class of `2` in `H_{{0},1}`. -/
theorem heckeFiniteCoalescence_empty_unit :
    (heckeFiniteCoalescence (QStalk Empty) (idTr Empty) (QStalk Unit) (idTr Unit)
        (Empty.elim : Empty → Unit) twice twice_compat ℤ () (fun _ : Unit => LinearMap.id)
        (fun _ : Unit => LinearMap.id) (fun _ _ => rfl)
        ⟨Module.DirectLimit.of ℚ Unit _ _ () (1 : ℚ), mem_heckeFinitePart_id _⟩ :
        Module.DirectLimit (QStalk Unit fun _ => ()) (idTr Unit fun _ => ())) =
      Module.DirectLimit.of ℚ Unit (QStalk Unit fun _ => ()) (idTr Unit fun _ => ()) () (2 : ℚ) :=
  stalkCoalescence_empty_unit

/-- `χ_ζ` is invertible on the Hecke-finite parts: on the `ζ_∅` example its inverse sends the
class of `2` in `H_{{0},1}` back to the class of `1` in `H_{∅,1}`. -/
theorem heckeFiniteCoalescence_symm_empty_unit :
    ((heckeFiniteCoalescence (QStalk Empty) (idTr Empty) (QStalk Unit) (idTr Unit)
        (Empty.elim : Empty → Unit) twice twice_compat ℤ () (fun _ : Unit => LinearMap.id)
        (fun _ : Unit => LinearMap.id) (fun _ _ => rfl)).symm
        ⟨Module.DirectLimit.of ℚ Unit _ _ () (2 : ℚ), mem_heckeFinitePart_id _⟩ :
        Module.DirectLimit (QStalk Empty fun _ => ()) (idTr Empty fun _ => ())) =
      Module.DirectLimit.of ℚ Unit (QStalk Empty fun _ => ()) (idTr Empty fun _ => ()) ()
        (1 : ℚ) := by
  set e := heckeFiniteCoalescence (QStalk Empty) (idTr Empty) (QStalk Unit) (idTr Unit)
    (Empty.elim : Empty → Unit) twice twice_compat ℤ () (fun _ : Unit => LinearMap.id)
    (fun _ : Unit => LinearMap.id) (fun _ _ => rfl)
  have h : (⟨Module.DirectLimit.of ℚ Unit _ _ () (2 : ℚ), mem_heckeFinitePart_id _⟩ :
      diagonalHeckeFinitePart ℤ (QStalk Unit) (idTr Unit) ()
        (fun _ : Unit => (LinearMap.id : Module.End ℚ _))) =
      e ⟨Module.DirectLimit.of ℚ Unit _ _ () (1 : ℚ), mem_heckeFinitePart_id _⟩ :=
    Subtype.ext heckeFiniteCoalescence_empty_unit.symm
  rw [h, LinearEquiv.symm_apply_apply]

section General

variable {E : Type*} [CommRing E] {X I J Λ : Type*} [Preorder Λ] [DecidableEq Λ]
  (HI : (I → X) → Λ → Type*) [∀ x μ, AddCommGroup (HI x μ)] [∀ x μ, Module E (HI x μ)]
  (trI : ∀ x μ ν, μ ≤ ν → HI x μ →ₗ[E] HI x ν)
  (HJ : (J → X) → Λ → Type*) [∀ x μ, AddCommGroup (HJ x μ)] [∀ x μ, Module E (HJ x μ)]
  (trJ : ∀ x μ ν, μ ≤ ν → HJ x μ →ₗ[E] HJ x ν)
  (ζ : I → J) (χ : ∀ x μ, HI (coalescenceDiagonal ζ x) μ ≃ₗ[E] HJ x μ)
  (hχ : ∀ x μ ν (h : μ ≤ ν),
    (χ x ν).toLinearMap ∘ₗ trI (coalescenceDiagonal ζ x) μ ν h = trJ x μ ν h ∘ₗ (χ x μ).toLinearMap)

/-- Degenerate case `ι` empty (no Hecke operators, `O_E = E`): every vector is Hecke-finite and
`χ_ζ` is the whole colimit isomorphism `stalkCoalescence` at `Δ(η̄)`. -/
theorem heckeFiniteCoalescence_isEmpty (η : X)
    (v : Module.DirectLimit (HI fun _ => η) (trI fun _ => η)) :
    (heckeFiniteCoalescence HI trI HJ trJ ζ χ hχ E η (ι := Empty) Empty.elim Empty.elim
        (fun i => i.elim) ⟨v, mem_heckeFinitePart_empty v⟩ :
        Module.DirectLimit (HJ fun _ => η) (trJ fun _ => η)) =
      stalkCoalescence HI trI HJ trJ ζ χ hχ (fun _ => η) v :=
  rfl

end General

end HeckeFiniteCoalescenceSanity

