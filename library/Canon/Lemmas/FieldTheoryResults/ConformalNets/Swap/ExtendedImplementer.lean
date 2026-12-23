/-
An implementer on an interval inside a larger one.
-/
import Canon.Lemmas.ConformalNet.Gluing
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.CommutatorImplementer

/-!
# Implementers inside a larger interval

In a conformal net an implementer of a diffeomorphism of an interval implements, in any larger
interval, the continuation by the identity: it commutes with what lies outside by locality, and
strong additivity does the rest.

## Main results

* `FieldTheoryResults.ConformalNets.IsImplementer.extend`: the continuation.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A : Net} {J K L : Interval} {r : ℝ}

/-- An element that moves two covering pieces of an interval moves the interval. -/
theorem move_of_pieces (hA : A.IsConformal) {U : (A.alg J).Elements} {θ : Interval.Emb J J}
    (hθ : θ.IsPreserving) {I₁ I₂ : Interval} (k : Interval.Emb L J) (hk : k.IsPreserving)
    (f₁ : Interval.Emb I₁ L) (f₂ : Interval.Emb I₂ L) (hf : f₁.range ∪ f₂.range = L.carrier)
    (h₁ : ∀ x, U * A.map (k.comp f₁) x = A.map (θ.comp (k.comp f₁)) x * U)
    (h₂ : ∀ x, U * A.map (k.comp f₂) x = A.map (θ.comp (k.comp f₂)) x * U)
    (x : (A.alg L).Elements) : U * A.map k x = A.map (θ.comp k) x * U := by
  have hθk : (θ.comp k).IsPreserving := fun s t h => hθ (hk h)
  refine Subtype.ext (Sector.comp_eq_of_generated (f₁ := A.map f₁) (f₂ := A.map f₂)
    (π := (A.normalMapHom k hk).rep) (π' := (A.normalMapHom (θ.comp k) hθk).rep)
    (A.normalMapHom k hk).isNormalMap_rep (A.normalMapHom (θ.comp k) hθk).isNormalMap_rep
    (A.map_star f₁) (A.map_star f₂) (hA.strongAdditivity f₁ f₂ hf) U.1 (fun y => ?_)
    (fun y => ?_) x)
  · have e := congrArg Subtype.val (h₁ y)
    rw [A.map_comp, A.map_comp θ, A.map_comp k, ← A.map_comp θ] at e
    exact e
  · have e := congrArg Subtype.val (h₂ y)
    rw [A.map_comp, A.map_comp θ, A.map_comp k, ← A.map_comp θ] at e
    exact e

/-- **An implementer implements the continuation by the identity** in a larger interval. -/
theorem IsImplementer.extend (hA : A.IsConformal) (hlo : J.lo < K.lo + r) (hhi : K.hi + r < J.hi)
    {i : Interval.Emb K J} (hi : ∀ t, (i t : ℝ) = t + r) {g : Interval.Emb K K}
    {u : (A.alg K).Elements} (hu : IsImplementer A g u) {θ : ℝ → ℝ} (hs : ContDiff ℝ ∞ θ)
    (hd : ∀ x, 0 < deriv θ x) (hg : ∀ x : K.carrier, (g x : ℝ) + r = θ ((x : ℝ) + r))
    (hfix : ∀ x : ℝ, x ≤ K.lo + r ∨ K.hi + r ≤ x → θ x = x) (e e' : Interval.Emb L J)
    (he : ∀ t, (e' t : ℝ) = θ (e t : ℝ)) (x : (A.alg L).Elements) :
    A.map i u * A.map e x = A.map e' x * A.map i u := by
  have hm : StrictMono θ := strictMono_of_deriv_pos hd
  have hJ : ∀ t ∈ J.carrier, θ t ∈ J.carrier := fun t ht => by
    have h₁ := hm.monotone ht.1
    have h₂ := hm.monotone ht.2
    rw [hfix _ (Or.inl hlo.le)] at h₁
    rw [hfix _ (Or.inr hhi.le)] at h₂
    exact ⟨h₁, h₂⟩
  let Θ : Interval.Emb J J := Interval.Emb.ofFun θ hs (fun t _ => (hd t).ne') hJ
  have hΘ : Θ.IsPreserving := fun s t h => hm h
  suffices hall : ∀ y, A.map i u * y = A.map Θ y * A.map i u by
    rw [hall, A.map_map_eq Θ e e' fun t => (he t).symm]
  have hip : i.IsPreserving := fun s t h => show (i s : ℝ) < i t by
    rw [hi, hi]; exact add_lt_add_left (show (s : ℝ) < t from h) r
  -- the piece inside
  have inside : ∀ y, A.map i u * A.map i y = A.map (Θ.comp i) y * A.map i u := fun y => by
    have e₀ : Θ.comp i = i.comp g := Interval.Emb.ext (funext fun t => Subtype.ext (by
      show θ (i t : ℝ) = (i (g t) : ℝ)
      rw [hi, hi, hg]))
    rw [e₀, A.map_comp, ← A.map_mul i hip,
      ← A.map_mul i hip, hu.mul_eq]
  -- the pieces outside
  have outside : ∀ {I : Interval} (k : Interval.Emb I J),
      (∀ t, (k t : ℝ) ≤ K.lo + r) ∨ (∀ t, K.hi + r ≤ (k t : ℝ)) →
        ∀ y, A.map i u * A.map k y = A.map (Θ.comp k) y * A.map i u := fun {I} k hk y => by
    have e₀ : Θ.comp k = k := Interval.Emb.ext (funext fun t => Subtype.ext (by
      show θ (k t : ℝ) = k t
      exact hfix _ (hk.imp (fun h => h t) fun h => h t)))
    rw [e₀]
    refine hA.locality i k (disjoint_left.2 fun t h h' => ?_) u y
    have h₁ : t ∈ interior (Icc (K.lo + r) (K.hi + r)) := interior_mono (by
      rintro _ ⟨s, rfl⟩
      show (i s : ℝ) ∈ Icc (K.lo + r) (K.hi + r)
      rw [hi]
      exact ⟨by linarith [s.2.1], by linarith [s.2.2]⟩) h
    rw [interior_Icc] at h₁
    rcases hk with hk | hk
    · have h₂ : t ∈ interior (Iic (K.lo + r)) := interior_mono (by rintro _ ⟨s, rfl⟩; exact hk s) h'
      rw [interior_Iic] at h₂
      exact lt_asymm h₁.1 h₂
    · have h₂ : t ∈ interior (Ici (K.hi + r)) := interior_mono (by rintro _ ⟨s, rfl⟩; exact hk s) h'
      rw [interior_Ici] at h₂
      exact lt_asymm h₁.2 h₂
  have hK : K.lo + r < K.hi + r := add_lt_add_left K.lt r
  let J₁ : Interval := ⟨J.lo, K.lo + r, hlo⟩
  let J₂ : Interval := ⟨K.hi + r, J.hi, hhi⟩
  let M : Interval := ⟨J.lo, K.hi + r, hlo.trans hK⟩
  let a : Interval.Emb J₁ M := Interval.Emb.incl le_rfl hK.le
  let b : Interval.Emb K M := Interval.Emb.shift (J := M) r hlo.le le_rfl
  let m : Interval.Emb M J := Interval.Emb.incl le_rfl hhi.le
  let n : Interval.Emb J₂ J := Interval.Emb.incl (hlo.trans hK).le le_rfl
  have hM : ∀ y, A.map i u * A.map m y = A.map (Θ.comp m) y * A.map i u := by
    refine move_of_pieces hA hΘ m (fun _ _ h => h) a b ?_ (outside _ (Or.inl fun t => t.2.2))
      fun y => ?_
    · refine Subset.antisymm (union_subset ?_ ?_) fun t ht => ?_
      · rintro _ ⟨s, rfl⟩
        exact (a s).2
      · rintro _ ⟨s, rfl⟩
        exact (b s).2
      · rcases le_total t (K.lo + r) with h | h
        · exact Or.inl ⟨⟨t, ht.1, h⟩, rfl⟩
        · exact Or.inr ⟨⟨t - r, by linarith, by linarith [show t ≤ K.hi + r from ht.2]⟩,
            sub_add_cancel t r⟩
    · have e₁ : m.comp b = i := Interval.Emb.ext (funext fun t => Subtype.ext (hi t).symm)
      rw [e₁]
      exact inside y
  intro y
  have h := move_of_pieces hA hΘ (Interval.Emb.id J) (fun _ _ h => h) m n ?_ hM
    (outside _ (Or.inr fun t => t.2.1)) y
  · rwa [A.map_id, show Θ.comp (Interval.Emb.id J) = Θ from rfl] at h
  · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
    exact Icc_union_Icc_eq_Icc (hlo.trans hK).le hhi.le

end FieldTheoryResults.ConformalNets

end
