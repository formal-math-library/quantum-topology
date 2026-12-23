/-
Strict symmetric monoidal homomorphism data between the double deloopings of `ℤ/4`.
-/
import Canon.Lemmas.Bicategory.DeloopFourData

/-!
# Strict homomorphism data in the double delooping of `ℤ/4`

In `Deloop` every coherence 2-cell is zero, so symmetric monoidal homomorphism data between two
of the structures `symmetricOver p m y` are strict exactly when their cells `ω`, `γ`, `δ`, `u`
are zero:

* `cells_of_isStrict`: the cells of strict data vanish;
* `syllepticData_isStrict_iff`: the data `(k; ω, γ, δ, u) = (k; w, g, d, v)` on multiplication
  by `k` are strict exactly when `w = g = d = v = 0`.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.DeloopFour

/-- The two halves of an invertible 2-cell of `Deloop` are opposite elements of `ℤ/4`. -/
theorem val_hom_add_val_inv {a b : Deloop} {x y : a ⟶ b} (e : x ≅ y) :
    val e.hom + val e.inv = 0 :=
  congrArg val e.hom_inv_id

/-- The cells `ω`, `γ`, `δ`, `u` of strict symmetric monoidal homomorphism data between double
deloopings of `ℤ/4` are zero: the canonical coherence cells of `Deloop` are zero. -/
theorem cells_of_isStrict (p m y p' m' y' : ZMod 4)
    (K : SymmetricMonoidalHomomorphismData (symmetricOver p m y) (symmetricOver p' m' y'))
    (h : K.IsStrict) :
    val (K.ω pt pt pt).hom = 0 ∧ val (K.γ pt).hom = 0 ∧ val (K.δ pt).hom = 0 ∧
      val (K.u pt pt).hom = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨_, hn⟩ := h.ω_eq pt pt pt
    have e := congrArg (fun i => val i.hom) hn
    have e₀ : val (K.ω pt pt pt).inv + 0 = 0 := e
    have e' := val_hom_add_val_inv (K.ω pt pt pt)
    rw [add_zero] at e₀
    rwa [e₀, add_zero] at e'
  · obtain ⟨_, hn⟩ := h.γ_eq pt
    have e := congrArg (fun i => val i.hom) hn
    have e₀ : (0 : ZMod 4) + (val (K.γ pt).hom + 0) = 0 := e
    rwa [zero_add, add_zero] at e₀
  · obtain ⟨_, hn⟩ := h.δ_eq pt
    have e := congrArg (fun i => val i.hom) hn
    have e₀ : (0 : ZMod 4) + (val (K.δ pt).inv + 0) = 0 := e
    have e' := val_hom_add_val_inv (K.δ pt)
    rw [zero_add, add_zero] at e₀
    rwa [e₀, add_zero] at e'
  · obtain ⟨_, hn⟩ := h.u_eq pt pt
    have e := congrArg (fun i => val i.hom) hn
    exact e

/-- The data on multiplication by `k` with zero cells are strict. -/
theorem syllepticData_zero_isStrict (p m y p' m' y' k : ZMod 4)
    (h : 2 * (0 : ZMod 4) = 2 * (k * (p + y) + p' + y')) :
    SymmetricMonoidalHomomorphismData.IsStrict (Sm := symmetricOver p m y)
      (Sm' := symmetricOver p' m' y') (syllepticData p m y p' m' y' k 0 0 0 0 h) where
  mapId_eq _ := ⟨rfl, Iso.ext rfl⟩
  mapComp_eq _ _ := ⟨rfl, Iso.ext rfl⟩
  tensor_obj _ _ := rfl
  χ_app _ _ := rfl
  χ_naturality _ _ := ⟨rfl, Iso.ext rfl⟩
  unit_obj := rfl
  ι_hom := rfl
  u_eq _ _ := ⟨rfl, Iso.ext rfl⟩
  ω_eq _ _ _ := ⟨rfl, Iso.ext rfl⟩
  γ_eq _ := ⟨rfl, Iso.ext rfl⟩
  δ_eq _ := ⟨rfl, Iso.ext rfl⟩

/-- Which of the data on multiplication by `k` are strict: those with `ω = γ = δ = u = 0`. -/
theorem syllepticData_isStrict_iff (p m y p' m' y' k w g d v : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) :
    SymmetricMonoidalHomomorphismData.IsStrict (Sm := symmetricOver p m y)
        (Sm' := symmetricOver p' m' y') (syllepticData p m y p' m' y' k w g d v h) ↔
      w = 0 ∧ g = 0 ∧ d = 0 ∧ v = 0 := by
  constructor
  · intro hs
    exact cells_of_isStrict p m y p' m' y' _ hs
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact syllepticData_zero_isStrict p m y p' m' y' k h

end CategoryTheory.Bicategory.DeloopFour
