/-
Tangles whose first strings are straight, in the presentations of one planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.SelfLabelled
import Canon.PlanarAlgebra.PlanarHom

/-!
# The algebras `P_{j,k}` do not depend on the presentation

In a general planar algebra the algebra `P_{j,k}` is the image of the tangles whose first `j`
strings are straight, for some presenting map.  Another presenting map gives the same algebra:
in the box of an element one may put tangles, and a straight string beside the box stays straight.

## Main results

* `Checks.PlanarAlgebra.straight_eq`: presentations of the same planar algebra give the same
  algebras `P_{j,k}`.
-/

universe u u' v w

open PlanarAlgebraB PlanarAlgebraB.Presentation

namespace Checks.PlanarAlgebra

variable {L : ℕ → Type u} {L' : ℕ → Type u'}

/-- A change of labels keeps the straight strings. -/
theorem passWord_map_relabel (f : ∀ j, L j → L' j) : ∀ (w : List (Slice L)) (p : ℕ),
    straight.passWord (w.map (Slice.relabel f)) p = straight.passWord w p
  | [], _ => rfl
  | (i, κ) :: w, p => by
    have h : straight.pass (Slice.relabel f (i, κ)) p = straight.pass ((i, κ) : Slice L) p := by
      rcases κ with (_ | _) | ⟨j, x⟩ <;> rfl
    rw [List.map_cons, straight.passWord, straight.passWord, h]
    exact congrArg _ (funext fun q => passWord_map_relabel f w q)

/-- A string passes two lists one after the other. -/
theorem passWord_append (w' : List (Slice L)) : ∀ (w : List (Slice L)) (p : ℕ),
    straight.passWord (w ++ w') p = (straight.passWord w p).bind (straight.passWord w')
  | [], _ => rfl
  | g :: w, p => by
    rw [List.cons_append, straight.passWord, straight.passWord, Option.bind_assoc]
    exact congrArg _ (funext fun q => passWord_append w' w q)

/-- A string beside a box passes everything that is put into the box. -/
theorem passWord_map_shift {s : Bool} {i : ℕ} : ∀ (w : List (Slice L)) {a b p : ℕ}, Valid s a w b →
    (p < i → straight.passWord (w.map (Slice.shift i)) p = some p) ∧
      (i + a ≤ p → straight.passWord (w.map (Slice.shift i)) p = some (p + b - a))
  | [], a, b, p, h => by
    obtain rfl : a = b := h
    exact ⟨fun _ => rfl, fun _ => congrArg some (by omega)⟩
  | g :: w, a, b, p, h => by
    have h1 := h.1.pos_add_top_le
    have h2 : (Slice.shift i g).pos = i + g.pos ∧ (Slice.shift i g).top = g.top ∧
        (Slice.shift i g).bot = g.bot := by
      obtain ⟨x, (_ | _) | ⟨j, y⟩⟩ := g <;> exact ⟨rfl, rfl, rfl⟩
    have h3 : ∀ q, straight.pass (Slice.shift i g) q = if q < i + g.pos then some q else
        if i + g.pos + g.top ≤ q then some (q + g.bot - g.top) else none := fun q => by
      rw [straight.pass, h2.1, h2.2.1, h2.2.2]
    rw [List.map_cons, straight.passWord, h3]
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · rw [if_pos (by omega)]
      exact (passWord_map_shift w h.2).1 hp
    · rw [if_neg (by omega), if_pos (by omega)]
      refine ((passWord_map_shift w h.2).2 (by omega)).trans (congrArg some ?_)
      omega

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The value of a list of slices in which the first strings are straight lies in `P_{j,k}`, also
if the boxes carry elements. -/
theorem expand_mem_straight (Φ : Presentation K L P incl) {j k : ℕ} :
    ∀ (v : List (Slice P)) {c : ℕ} {u : List (Slice L)}, Valid false k u c → Valid false c v k →
      (∀ p < j, (straight.passWord u p).bind (straight.passWord v) = some p) →
        Φ.expand k v u ∈ Φ.straight j k
  | [], c, u, hu, hv, h => by
    obtain rfl : c = k := hv
    rw [expand, Φ.wordValue_of_valid hu]
    refine Algebra.subset_adjoin ⟨u, hu, fun p hp => ?_, rfl⟩
    simpa [straight.passWord] using h p hp
  | (i, κ) :: v, c, u, hu, hv, h => by
    have hκ : Valid false c [((i, κ) : Slice P)] _ := ⟨hv.1, rfl⟩
    refine Subalgebra.sum_mem _ fun w hw => Subalgebra.smul_mem _
      (expand_mem_straight Φ v (hu.append (Φ.valid_shift_slotWords hw hκ)) hv.2 fun p hp => ?_) _
    obtain ⟨q, hq, h1⟩ := Option.bind_eq_some_iff.1 (h p hp)
    obtain ⟨q', hq', h2⟩ := Option.bind_eq_some_iff.1 h1
    rw [passWord_append, hq, Option.bind_some]
    have h3 : straight.passWord (w.map (Slice.shift i)) q = some q' := by
      have h4 := passWord_map_shift (i := i) (p := q) w (Φ.valid_slotWords hw hκ)
      have h5 : Slice.top ((i, κ) : Slice P) = kindTop κ ∧
          Slice.bot ((i, κ) : Slice P) = kindBot κ := by
        rcases κ with (_ | _) | ⟨j, x⟩ <;> exact ⟨rfl, rfl⟩
      rw [straight.pass, h5.1, h5.2] at hq'
      split_ifs at hq' with h6 h7
      exacts [(h4.1 h6).trans hq', (h4.2 h7).trans hq']
    rw [h3]
    exact h2

/-- A presentation has the same elements with `j` straight strings as its extension to the elements
of the planar algebra. -/
theorem straight_eq_canonical {Φ : Presentation K L P incl} {Ψ : Presentation K P P incl}
    (h : Φ.IsPlanarHom Ψ fun _ => LinearMap.id) (j k : ℕ) : Φ.straight j k = Ψ.straight j k := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨w, hw, hp, rfl⟩
    refine Algebra.subset_adjoin ⟨_, (valid_map_relabel _).2 hw, fun p hpj => ?_,
      (h.2 k (TangleB.ofWord w hw)).symm⟩
    rw [passWord_map_relabel]
    exact hp p hpj
  · rintro _ ⟨v, hv, hp, rfl⟩
    have e := Φ.wordValue_map_eq_expand (Γ := fun _ => LinearMap.id) h.1 h.2 v (u := []) rfl hv
    have e' : v.map (Slice.relabel fun _ (x : P _) => x) = v := by
      rw [List.map_congr_left fun g _ => Slice.relabel_id g, List.map_id']
    simp only [List.map_nil, List.nil_append, LinearMap.id_apply, e'] at e
    rw [Ψ.wordValue_of_valid hv] at e
    rw [e]
    exact expand_mem_straight Φ v rfl hv hp

/-- **Presentations of the same planar algebra have the same elements with `j` straight
strings.** -/
theorem straight_eq {Φ : Presentation K L P incl} {Φ' : Presentation K L' P incl}
    {Ψ : Presentation K P P incl} (h : Φ.IsPlanarHom Ψ fun _ => LinearMap.id)
    (h' : Φ'.IsPlanarHom Ψ fun _ => LinearMap.id) (j k : ℕ) :
    Φ.straight j k = Φ'.straight j k :=
  (straight_eq_canonical h j k).trans (straight_eq_canonical h' j k).symm

end Checks.PlanarAlgebra
