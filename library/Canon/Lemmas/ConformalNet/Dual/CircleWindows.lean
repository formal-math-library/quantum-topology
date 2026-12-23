/-
Representations on the circle from four overlapping arcs.
-/
import Canon.Lemmas.ConformalNet.Dual.CirclePairs

/-!
# A representation on the circle from four windows

Normal representations of the four arcs `[i - 1, i + 1]` that agree where neighbours overlap and
commute for opposite ones are the restrictions of a representation on the circle of length four:
a short interval lies in one window, and longer ones are glued from two shorter ones.

## Main definitions

* `ConformalNet.Net.window`: the arc `[i - 1, i + 1]`.

## Main results

* `ConformalNet.Net.IsConformal.exists_circleRep_of_windows`: the representation on the circle.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The window around the point `i` of the circle. -/
def window (i : Fin 4) : Interval := ⟨(i : ℕ) - 1, (i : ℕ) + 1, by linarith⟩

/-- A window is shorter than the circle. -/
theorem window_length (i : Fin 4) : (window i).hi - (window i).lo < 4 := by
  show (((i : ℕ) : ℝ) + 1) - (((i : ℕ) : ℝ) - 1) < 4
  linarith

namespace Windows

/-- The window of an integer on the circle. -/
def index (j : ℤ) : Fin 4 := ⟨(j % 4).toNat, by omega⟩

/-- The index of an integer is congruent to it. -/
theorem coe_index (j : ℤ) : ((index j : ℕ) : ℝ) = ((j - 4 * (j / 4) : ℤ) : ℝ) := by
  have h : ((index j : ℕ) : ℤ) = j - 4 * (j / 4) := by
    show ((j % 4).toNat : ℤ) = _
    omega
  exact_mod_cast h

variable (r : ∀ i : Fin 4, (A.alg (window i)).Elements →⋆ₐ[ℂ] (E →L[ℂ] E))
  {J K L : Interval} {j : ℤ}

/-- An interval around an integer, moved into its window. -/
def toWindow (h₁ : (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ (j : ℝ) + 1) :
    Interval.Emb K (window (index j)) :=
  Interval.Emb.shift (-(4 * ((j / 4 : ℤ) : ℝ)))
    (by
      show ((index j : ℕ) : ℝ) - 1 ≤ _
      rw [coe_index]; push_cast; linarith)
    (by
      show _ ≤ ((index j : ℕ) : ℝ) + 1
      rw [coe_index]; push_cast; linarith)

/-- The action of an interval around an integer. -/
def place (j : ℤ) (h₁ : (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ (j : ℝ) + 1) :
    (A.alg K).Elements →⋆ₐ[ℂ] (E →L[ℂ] E) :=
  (r (index j)).comp (A.mapHom (toWindow h₁ h₂) (Interval.Emb.isPreserving_shift _ _ _))

variable {r}

/-- Moved by multiples of four into the window of the same index, an interval acts as placed. -/
theorem place_eq {i : Fin 4} {k : ℤ} (hi : ((i : ℕ) : ℤ) = j + 4 * k)
    (h₁ : (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ (j : ℝ) + 1) (g : Interval.Emb K (window i))
    (hg : ∀ t, (g t : ℝ) = t + 4 * (k : ℝ)) (x : (A.alg K).Elements) :
    place r j h₁ h₂ x = r i (A.map g x) := by
  have hk : k = -(j / 4) := by have := i.2; omega
  have e : index j = i := Fin.ext (by show (j % 4).toNat = (i : ℕ); omega)
  subst e
  refine congrArg (r (index j)) (A.map_congr (fun t => ?_) x)
  rw [hg, hk]
  show (t : ℝ) + -(4 * ((j / 4 : ℤ) : ℝ)) = _
  push_cast
  ring

/-- Placing is compatible with inclusions and with translations by turns. -/
theorem place_map (j' : ℤ) (k : ℤ) (hj : j' = j + 4 * k) (h₁ : (j : ℝ) - 1 ≤ K.lo)
    (h₂ : K.hi ≤ (j : ℝ) + 1) (h₁' : (j' : ℝ) - 1 ≤ L.lo) (h₂' : L.hi ≤ (j' : ℝ) + 1)
    (f : Interval.Emb K L) (hf : ∀ t, (f t : ℝ) = t + 4 * (k : ℝ)) (x : (A.alg K).Elements) :
    place r j' h₁' h₂' (A.map f x) = place r j h₁ h₂ x := by
  refine Eq.trans ?_ (place_eq (i := index j') (k := -(j' / 4) + k) ?_ h₁ h₂
    ((toWindow h₁' h₂').comp f) (fun t => ?_) x).symm
  · exact congrArg (r (index j')) (A.map_comp _ _ x).symm
  · show ((j' % 4).toNat : ℤ) = _
    omega
  · show (f t : ℝ) + -(4 * ((j' / 4 : ℤ) : ℝ)) = _
    rw [hf]
    push_cast
    ring

/-- A representation of an interval that is the placed action on the pieces inside windows. -/
structure IsCompatible (r : ∀ i : Fin 4, (A.alg (window i)).Elements →⋆ₐ[ℂ] (E →L[ℂ] E))
    (J : Interval) (π : (A.alg J).Elements →⋆ₐ[ℂ] (E →L[ℂ] E)) : Prop where
  /-- It is normal. -/
  normal : IsNormalMap fun x => π x
  /-- Its restriction to a piece inside a window. -/
  map_piece : ∀ (K : Interval) (j : ℤ) (h₁ : (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ (j : ℝ) + 1)
    (f : Interval.Emb K J), (∀ t, (f t : ℝ) = t) → ∀ x, π (A.map f x) = place r j h₁ h₂ x

/-- The restriction of a compatible representation is compatible. -/
theorem IsCompatible.restrict {π : (A.alg K).Elements →⋆ₐ[ℂ] (E →L[ℂ] E)}
    (hπ : IsCompatible r K π) (f : Interval.Emb J K) (hf : ∀ t, (f t : ℝ) = t) :
    IsCompatible r J (π.comp (A.mapHom f (isPreserving_of_forall_eq hf))) :=
  ⟨hπ.normal.comp (A.normalMapHom f (isPreserving_of_forall_eq hf)), fun L j h₁ h₂ g hg x => by
    show π (A.map f (A.map g x)) = _
    rw [← A.map_comp]
    exact hπ.map_piece L j h₁ h₂ _ (fun t => (hf _).trans (hg t)) x⟩

/-- The translate by four of a compatible representation is compatible. -/
theorem IsCompatible.translate {π : (A.alg K).Elements →⋆ₐ[ℂ] (E →L[ℂ] E)}
    (hπ : IsCompatible r K π) (f : Interval.Emb J K) (hf : ∀ t, (f t : ℝ) = t + 4) :
    ∃ π', IsCompatible r J π' ∧ ∀ x, π' x = π (A.map f x) := by
  have hfp : f.IsPreserving := fun a b hab => by
    show (f a : ℝ) < f b
    rw [hf, hf]; linarith [show (a : ℝ) < b from hab]
  refine ⟨π.comp (A.mapHom f hfp), ⟨hπ.normal.comp (A.normalMapHom f hfp),
    fun L j h₁ h₂ g hg x => ?_⟩, fun x => rfl⟩
  show π (A.map f (A.map g x)) = _
  let L' : Interval := ⟨L.lo + 4, L.hi + 4, by linarith [L.lt]⟩
  have hl := (f (g ⟨L.lo, L.lo_mem⟩)).2.1
  have hh := (f (g ⟨L.hi, L.hi_mem⟩)).2.2
  rw [hf, hg] at hl hh
  let s : Interval.Emb L L' := Interval.Emb.shift 4 le_rfl le_rfl
  let e : Interval.Emb L' K := Interval.Emb.incl hl hh
  have a₁ : ((j + 4 : ℤ) : ℝ) - 1 ≤ L'.lo := by
    show _ ≤ L.lo + 4
    push_cast; linarith
  have a₂ : L'.hi ≤ ((j + 4 : ℤ) : ℝ) + 1 := by
    show L.hi + 4 ≤ _
    push_cast; linarith
  rw [← A.map_comp, A.map_congr (g := e.comp s) (fun t => by
      show (f (g t) : ℝ) = (t : ℝ) + 4
      rw [hf, hg]) x, A.map_comp, hπ.map_piece L' (j + 4) a₁ a₂ e (fun _ => rfl)]
  exact place_map (j + 4) 1 (by ring) h₁ h₂ a₁ a₂ s (fun t => by
    show (t : ℝ) + 4 = _
    push_cast; ring) x

/-- A property of intervals that holds between neighbouring integers and passes to a union of two
neighbours holds of every interval. -/
theorem induction_units (J : Interval) {P : Interval → Prop}
    (base : ∀ (K : Interval) (m : ℤ), J.lo ≤ K.lo → K.hi ≤ J.hi → (m : ℝ) ≤ K.lo →
      K.hi ≤ (m : ℝ) + 1 → P K)
    (step : ∀ (K : Interval) (m : ℝ) (h₁ : K.lo < m) (h₂ : m < K.hi),
      J.lo ≤ K.lo → K.hi ≤ J.hi → P (K.initial h₁) → P (K.final h₂) → P K) : P J := by
  refine induction_halves J (fun K j hl hr h₁ h₂ => ?_) step
  rcases le_or_gt K.hi (2 * (j : ℝ)) with h | h
  · exact base K (2 * j - 1) hl hr (by push_cast; linarith) (by push_cast; linarith)
  rcases le_or_gt (2 * (j : ℝ)) K.lo with h' | h'
  · exact base K (2 * j) hl hr (by push_cast; linarith) (by push_cast; linarith)
  refine step K _ h' h hl hr (base _ (2 * j - 1) hl (le_trans h.le hr) ?_ ?_)
    (base _ (2 * j) (hl.trans h'.le) hr ?_ ?_)
  · show ((2 * j - 1 : ℤ) : ℝ) ≤ K.lo
    push_cast; linarith
  · show 2 * (j : ℝ) ≤ _
    push_cast; linarith
  · show ((2 * j : ℤ) : ℝ) ≤ 2 * (j : ℝ)
    push_cast; linarith
  · show K.hi ≤ _
    push_cast; linarith

/-- Compatible representations of an interval are equal. -/
theorem IsCompatible.eq (hA : A.IsConformal) {π π' : (A.alg J).Elements →⋆ₐ[ℂ] (E →L[ℂ] E)}
    (h : IsCompatible r J π) (h' : IsCompatible r J π') : π = π' := by
  suffices key : ∀ (f : Interval.Emb J J), (∀ t, (f t : ℝ) = t) →
      ∀ x, π (A.map f x) = π' (A.map f x) by
    refine StarAlgHom.ext fun x => ?_
    have := key (Interval.Emb.id J) (fun _ => rfl) x
    rwa [A.map_id] at this
  refine induction_units J (P := fun K => ∀ (f : Interval.Emb K J), (∀ t, (f t : ℝ) = t) →
    ∀ x, π (A.map f x) = π' (A.map f x)) (fun K m _ _ h₁ h₂ f hf x => ?_)
    fun K m h₁ h₂ _ _ hl hr f hf x => ?_
  · rw [h.map_piece K m (by linarith) h₂ f hf, h'.map_piece K m (by linarith) h₂ f hf]
  · have hfp := isPreserving_of_forall_eq hf
    refine congrFun (congrArg DFunLike.coe (hA.rep_ext
      (Interval.Emb.incl (I := K.initial h₁) (J := K) (le_refl K.lo) h₂.le)
      (Interval.Emb.incl (I := K.final h₂) (J := K) h₁.le (le_refl K.hi)) ?_
      (π.comp (A.mapHom f hfp)) (π'.comp (A.mapHom f hfp)) (h.normal.comp (A.normalMapHom f hfp))
      (h'.normal.comp (A.normalMapHom f hfp)) (fun y => ?_) fun y => ?_)) x
    · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h₁.le h₂.le
    · show π (A.map f (A.map _ y)) = π' (A.map f (A.map _ y))
      rw [← A.map_comp]
      exact hl _ (fun t => hf _) y
    · show π (A.map f (A.map _ y)) = π' (A.map f (A.map _ y))
      rw [← A.map_comp]
      exact hr _ (fun t => hf _) y

/-- What commutes with a compatible representation on the pieces between integers commutes with
all of it. -/
theorem IsCompatible.commute_of_units (hA : A.IsConformal)
    {π : (A.alg J).Elements →⋆ₐ[ℂ] (E →L[ℂ] E)} (h : IsCompatible r J π)
    {T : Set (E →L[ℂ] E)} (hT : ∀ t ∈ T, star t ∈ T)
    (hc : ∀ (K : Interval) (m : ℤ) (h₁ : (m : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ (m : ℝ) + 1),
      (m : ℝ) ≤ K.lo → J.lo ≤ K.lo → K.hi ≤ J.hi → ∀ x, ∀ t ∈ T,
        Commute t (place r m h₁ h₂ x))
    (x : (A.alg J).Elements) : ∀ t ∈ T, Commute t (π x) := by
  suffices key : ∀ (f : Interval.Emb J J), (∀ t, (f t : ℝ) = t) →
      ∀ x, ∀ t ∈ T, Commute t (π (A.map f x)) by
    intro t ht
    have := key (Interval.Emb.id J) (fun _ => rfl) x t ht
    rwa [A.map_id] at this
  refine induction_units J (P := fun K => ∀ (f : Interval.Emb K J), (∀ t, (f t : ℝ) = t) →
    ∀ x, ∀ t ∈ T, Commute t (π (A.map f x))) (fun K m hl hr h₁ h₂ f hf x t ht => ?_)
    fun K m h₁ h₂ _ _ hl hr f hf x t ht => ?_
  · rw [h.map_piece K m (by linarith) h₂ f hf]
    exact hc K m _ h₂ h₁ hl hr x t ht
  · have hfp := isPreserving_of_forall_eq hf
    refine hA.commute_of_pieces
      (Interval.Emb.incl (I := K.initial h₁) (J := K) (le_refl K.lo) h₂.le)
      (Interval.Emb.incl (I := K.final h₂) (J := K) h₁.le (le_refl K.hi)) ?_
      (π.comp (A.mapHom f hfp)) (h.normal.comp (A.normalMapHom f hfp)) hT (fun y s hs => ?_)
      (fun y s hs => ?_) x t ht
    · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc h₁.le h₂.le
    · show Commute s (π (A.map f (A.map _ y)))
      rw [← A.map_comp]
      exact hl _ (fun t => hf _) y s hs
    · show Commute s (π (A.map f (A.map _ y)))
      rw [← A.map_comp]
      exact hr _ (fun t => hf _) y s hs

variable (hn : ∀ i, IsNormalMap fun x => r i x)
  (hag : ∀ (i : Fin 4) {O : Interval} (f : Interval.Emb O (window i))
    (g : Interval.Emb O (window (i + 1))), O.lo = (i : ℕ) → O.hi = (i : ℕ) + 1 →
      (∀ t, (f t : ℝ) = t) →
      (∀ t, (g t : ℝ) = t + (((i + 1 : Fin 4) : ℕ) - ((i : ℕ) + 1 : ℝ))) →
        ∀ x, r i (A.map f x) = r (i + 1) (A.map g x))
  (hcomm : ∀ (i : Fin 4) x y, Commute (r i x) (r (i + 2) y))

include hn in
/-- Placed actions are normal. -/
theorem isNormalMap_place (h₁ : (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ (j : ℝ) + 1) :
    IsNormalMap fun x => place r j h₁ h₂ x :=
  (hn _).comp (A.normalMapHom _ (Interval.Emb.isPreserving_shift _ _ _))

include hag in
/-- Neighbouring windows agree on what they share. -/
theorem place_succ (h₁ : (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ (j : ℝ) + 1)
    (h₃ : ((j + 1 : ℤ) : ℝ) - 1 ≤ K.lo) (h₄ : K.hi ≤ ((j + 1 : ℤ) : ℝ) + 1)
    (x : (A.alg K).Elements) : place r j h₁ h₂ x = place r (j + 1) h₃ h₄ x := by
  push_cast at h₃ h₄
  set i := index j
  have hi : ((i : ℕ) : ℝ) = (j : ℝ) - 4 * ((j / 4 : ℤ) : ℝ) := by
    rw [coe_index]; push_cast; ring
  have hiw : (((i + 1 : Fin 4)) : ℕ) = ((i : ℕ) + 1) % 4 := by
    rw [Fin.val_add]; rfl
  let O : Interval := ⟨(i : ℕ), (i : ℕ) + 1, by linarith⟩
  let f : Interval.Emb O (window i) := Interval.Emb.incl
    (show ((i : ℕ) : ℝ) - 1 ≤ (i : ℕ) by linarith) le_rfl
  let g : Interval.Emb O (window (i + 1)) := Interval.Emb.shift
    (((i + 1 : Fin 4) : ℕ) - ((i : ℕ) + 1 : ℝ))
    (show (((i + 1 : Fin 4) : ℕ) : ℝ) - 1 ≤ (i : ℕ) + _ by linarith)
    (show ((i : ℕ) : ℝ) + 1 + _ ≤ (((i + 1 : Fin 4) : ℕ) : ℝ) + 1 by linarith)
  let s : Interval.Emb K O := Interval.Emb.shift (-(4 * ((j / 4 : ℤ) : ℝ)))
    (show ((i : ℕ) : ℝ) ≤ _ by rw [hi]; linarith) (show _ ≤ ((i : ℕ) : ℝ) + 1 by rw [hi]; linarith)
  rw [place_eq (i := i) (k := -(j / 4))
      (by show ((j % 4).toNat : ℤ) = _; omega) h₁ h₂ (f.comp s) (fun t => by
        show (t : ℝ) + -(4 * ((j / 4 : ℤ) : ℝ)) = _
        push_cast; ring) x,
    place_eq (i := i + 1) (j := j + 1)
      (k := -(j / 4) - if (i : ℕ) = 3 then 1 else 0) ?_ _ _ (g.comp s) (fun t => ?_) x,
    A.map_comp, A.map_comp]
  · exact hag i f g rfl rfl (fun _ => rfl) (fun _ => rfl) _
  · have := i.2
    have hv : ((i : ℕ) : ℤ) = j - 4 * (j / 4) := by
      show ((j % 4).toNat : ℤ) = _; omega
    split_ifs <;> omega
  · show (t : ℝ) + -(4 * ((j / 4 : ℤ) : ℝ)) + _ = _
    have := i.2
    split_ifs with h
    · rw [show ((i + 1 : Fin 4) : ℕ) = 0 by omega, h]
      push_cast; ring
    · rw [show ((i + 1 : Fin 4) : ℕ) = (i : ℕ) + 1 by omega]
      push_cast; ring

include hag in
/-- Windows that share an interval agree on it. -/
theorem place_congr (j' : ℤ) (h₁ : (j : ℝ) - 1 ≤ K.lo) (h₂ : K.hi ≤ (j : ℝ) + 1)
    (h₁' : (j' : ℝ) - 1 ≤ K.lo) (h₂' : K.hi ≤ (j' : ℝ) + 1) (x : (A.alg K).Elements) :
    place r j h₁ h₂ x = place r j' h₁' h₂' x := by
  have e₁ : (j : ℝ) < ((j' + 2 : ℤ) : ℝ) := by push_cast; linarith [K.lt]
  have e₂ : (j' : ℝ) < ((j + 2 : ℤ) : ℝ) := by push_cast; linarith [K.lt]
  have := Int.cast_lt.1 e₁
  have := Int.cast_lt.1 e₂
  rcases (show j' = j ∨ j' = j + 1 ∨ j = j' + 1 by omega) with h | h | h
  · subst h; rfl
  · subst h; exact place_succ hag h₁ h₂ h₁' h₂' x
  · subst h; exact (place_succ hag h₁' h₂' h₁ h₂ x).symm

/-- Disjoint intervals of one window commute. -/
theorem commute_place_self (hA : A.IsConformal) (h₁ : (j : ℝ) - 1 ≤ K.lo)
    (h₂ : K.hi ≤ (j : ℝ) + 1) (h₃ : (j : ℝ) - 1 ≤ L.lo) (h₄ : L.hi ≤ (j : ℝ) + 1)
    (h : K.hi ≤ L.lo) (x : (A.alg K).Elements) (y : (A.alg L).Elements) :
    Commute (place r j h₁ h₂ x) (place r j h₃ h₄ y) := by
  refine Commute.map (hA.locality (toWindow h₁ h₂) (toWindow h₃ h₄) ?_ x y) (r (index j))
  have e : ∀ {N : Interval} (g₁ : (j : ℝ) - 1 ≤ N.lo) (g₂ : N.hi ≤ (j : ℝ) + 1),
      (toWindow g₁ g₂).range =
        Icc (N.lo + -(4 * ((j / 4 : ℤ) : ℝ))) (N.hi + -(4 * ((j / 4 : ℤ) : ℝ))) := fun g₁ g₂ => by
    refine Set.ext fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨t, rfl⟩
      exact ⟨add_le_add_left t.2.1 _ , add_le_add_left t.2.2 _⟩
    · exact ⟨⟨y + 4 * ((j / 4 : ℤ) : ℝ), by linarith [hy.1], by linarith [hy.2]⟩,
        add_neg_cancel_right y _⟩
  rw [e, e]
  exact Set.disjoint_left.2 fun t ht ht' => by
    simp only [interior_Icc, mem_Ioo] at ht ht'
    linarith

include hag hcomm in
/-- Pieces between integers with disjoint interiors on the circle commute. -/
theorem commute_place (hA : A.IsConformal) {m n : ℤ} (h₁ : (m : ℝ) - 1 ≤ K.lo)
    (h₂ : K.hi ≤ (m : ℝ) + 1) (hm : (m : ℝ) ≤ K.lo) (h₃ : (n : ℝ) - 1 ≤ L.lo)
    (h₄ : L.hi ≤ (n : ℝ) + 1) (hn' : (n : ℝ) ≤ L.lo) (hKL : K.hi ≤ L.lo)
    (hLK : L.hi ≤ K.lo + 4) (x : (A.alg K).Elements) (y : (A.alg L).Elements) :
    Commute (place r m h₁ h₂ x) (place r n h₃ h₄ y) := by
  have e₁ : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith [K.lt, L.lt]
  have e₂ : (n : ℝ) < ((m + 5 : ℤ) : ℝ) := by push_cast; linarith [K.lt, L.lt]
  have := Int.cast_lt.1 e₁
  have := Int.cast_lt.1 e₂
  let K' : Interval := K.shifted 4
  let s : Interval.Emb K K' := K.toShifted 4
  have hK' : K'.lo = K.lo + 4 ∧ K'.hi = K.hi + 4 := ⟨rfl, rfl⟩
  have a₁ : ((m + 4 : ℤ) : ℝ) - 1 ≤ K'.lo := by rw [hK'.1]; push_cast; linarith
  have a₂ : K'.hi ≤ ((m + 4 : ℤ) : ℝ) + 1 := by rw [hK'.2]; push_cast; linarith
  have hs : place r m h₁ h₂ x = place r (m + 4) a₁ a₂ (A.map s x) :=
    (place_map (m + 4) 1 (by ring) h₁ h₂ a₁ a₂ s (fun t => by
      show (t : ℝ) + 4 = _
      push_cast; ring) x).symm
  rcases (show n = m ∨ n = m + 1 ∨ n = m + 2 ∨ n = m + 3 ∨ n = m + 4 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · exact commute_place_self hA h₁ h₂ h₃ h₄ hKL x y
  · push_cast at hn' h₄
    rw [place_congr hag (m + 1) h₁ h₂ (by push_cast; linarith) (by push_cast; linarith) x]
    exact commute_place_self hA _ _ h₃ (by push_cast; linarith) hKL x y
  · push_cast at hn' h₄
    rw [place_congr hag (m + 1) h₁ h₂ (by push_cast; linarith) (by push_cast; linarith) x,
      place_congr hag (m + 3) h₃ (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith) y]
    have e : index (m + 3) = index (m + 1) + 2 := Fin.ext (by
      rw [Fin.val_add]
      show ((m + 3) % 4).toNat = (((m + 1) % 4).toNat + 2) % 4
      omega)
    have key : ∀ (i : Fin 4), i = index (m + 1) + 2 → ∀ z,
        Commute (place r (m + 1) (by push_cast; linarith) (by push_cast; linarith) x) (r i z) := by
      rintro i rfl z
      exact hcomm _ _ z
    exact key _ e _
  · push_cast at hn' h₄
    rw [hs, place_congr hag (m + 4) h₃ (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) y]
    exact (commute_place_self hA _ _ a₁ a₂ (by rw [hK'.1]; linarith) y (A.map s x)).symm
  · push_cast at hn' h₄
    rw [hs]
    exact (commute_place_self hA h₃ (by push_cast; linarith) a₁ a₂ (by rw [hK'.1]; linarith) y
      (A.map s x)).symm

include hag hcomm in
/-- Compatible representations of intervals with disjoint interiors on the circle commute. -/
theorem IsCompatible.commute (hA : A.IsConformal)
    {π : (A.alg J).Elements →⋆ₐ[ℂ] (E →L[ℂ] E)} {π' : (A.alg K).Elements →⋆ₐ[ℂ] (E →L[ℂ] E)}
    (h : IsCompatible r J π) (h' : IsCompatible r K π') (hJK : J.hi ≤ K.lo)
    (hKJ : K.hi ≤ J.lo + 4) (x : (A.alg J).Elements) (y : (A.alg K).Elements) :
    Commute (π x) (π' y) := by
  refine (h.commute_of_units hA (T := Set.range fun y => π' y) ?_
    (fun J₁ m h₁ h₂ hm hl hr z => ?_) x _ ⟨y, rfl⟩).symm
  · rintro _ ⟨w, rfl⟩
    exact ⟨star w, StarHomClass.map_star π' w⟩
  rintro _ ⟨w, rfl⟩
  exact (h'.commute_of_units hA (T := Set.range fun z => place r m h₁ h₂ z)
    (by rintro _ ⟨z, rfl⟩; exact ⟨star z, StarHomClass.map_star (place r m h₁ h₂) z⟩)
    (fun K₁ n h₃ h₄ hn₁ hl' hr' u t ht => by
      obtain ⟨z, rfl⟩ := ht
      exact commute_place hag hcomm hA h₁ h₂ hm h₃ h₄ hn₁ (by linarith) (by linarith) z u)
    w _ ⟨z, rfl⟩).symm

include hn hag in
/-- An interval of length at most one has a compatible representation. -/
theorem exists_compatible_short (hJ : J.hi - J.lo ≤ 1) : ∃ π, IsCompatible r J π := by
  have h₁ : ((⌊J.lo⌋ + 1 : ℤ) : ℝ) - 1 ≤ J.lo := by
    push_cast; linarith [Int.floor_le J.lo]
  have h₂ : J.hi ≤ ((⌊J.lo⌋ + 1 : ℤ) : ℝ) + 1 := by
    push_cast; linarith [Int.lt_floor_add_one J.lo]
  refine ⟨place r _ h₁ h₂, isNormalMap_place hn h₁ h₂, fun K j g₁ g₂ f hf x => ?_⟩
  have hK := bounds_of_forall_eq hf
  rw [place_congr hag (⌊J.lo⌋ + 1) g₁ g₂ (by linarith) (by linarith) x]
  exact place_map _ 0 (by ring) _ _ h₁ h₂ f (fun t => by rw [hf]; push_cast; ring) x

include hn hag hcomm in
/-- If intervals shorter than `l ≤ 2` have compatible representations then so do those shorter
than `2 l`. -/
theorem exists_compatible_double (hA : A.IsConformal) {l : ℝ} (hl : l ≤ 2)
    (hsh : ∀ I : Interval, I.hi - I.lo < l → ∃ π, IsCompatible r I π)
    (hJ : J.hi - J.lo < 2 * l) : ∃ π, IsCompatible r J π := by
  have hlt := J.lt
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ (J.hi - J.lo) / 4 ∧
      ε ≤ (2 * l - (J.hi - J.lo)) / 2 :=
    ⟨min ((J.hi - J.lo) / 4) ((2 * l - (J.hi - J.lo)) / 2),
      lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  set c := (J.lo + J.hi + ε) / 2
  have hc : c = (J.lo + J.hi + ε) / 2 := rfl
  let I₁ : Interval := ⟨J.lo, c + ε / 4, by linarith⟩
  let I₂ : Interval := ⟨c - ε / 4, J.hi + ε, by linarith⟩
  let L : Interval := ⟨J.lo, c - ε / 4, by linarith⟩
  let M : Interval := ⟨c - ε / 4, c + ε / 4, by linarith⟩
  obtain ⟨π₁, hπ₁⟩ := hsh I₁ (show c + ε / 4 - J.lo < l by linarith)
  obtain ⟨π₂, hπ₂⟩ := hsh I₂ (show J.hi + ε - (c - ε / 4) < l by linarith)
  let i₁ : Interval.Emb L I₁ := Interval.Emb.incl le_rfl (show c - ε / 4 ≤ c + ε / 4 by linarith)
  let m₁ : Interval.Emb M I₁ := Interval.Emb.incl (show J.lo ≤ c - ε / 4 by linarith) le_rfl
  let m₂ : Interval.Emb M I₂ := Interval.Emb.incl le_rfl (show c + ε / 4 ≤ J.hi + ε by linarith)
  obtain ⟨π, hπn, hπl, hπr⟩ := hA.exists_glue_right (I₁ := I₁) (I₂ := I₂) (K := J) (L := L)
    (M := M) π₁ hπ₁.normal π₂ (show J.lo < c - ε / 4 by linarith)
    (show c - ε / 4 < c + ε / 4 by linarith) rfl (show c + ε / 4 ≤ J.hi by linarith)
    (show J.hi < J.hi + ε by linarith) rfl rfl rfl rfl i₁ (fun _ => rfl) m₁ (fun _ => rfl) m₂
    (fun _ => rfl)
    (fun z => congrFun (congrArg DFunLike.coe
      ((hπ₁.restrict m₁ fun _ => rfl).eq hA (hπ₂.restrict m₂ fun _ => rfl))) z)
    (fun x y => IsCompatible.commute hag hcomm hA (hπ₁.restrict i₁ fun _ => rfl) hπ₂
      (le_refl (c - ε / 4)) (show J.hi + ε ≤ J.lo + 4 by linarith) x y)
  let k : Interval.Emb I₁ J := Interval.Emb.incl le_rfl (show c + ε / 4 ≤ J.hi by linarith)
  refine ⟨π, hπn, fun K j h₁ h₂ g hg x => ?_⟩
  have hK := bounds_of_forall_eq hg
  have left : ∀ (K' : Interval) (h₁' : (j : ℝ) - 1 ≤ K'.lo) (h₂' : K'.hi ≤ (j : ℝ) + 1)
      (g' : Interval.Emb K' J), (∀ t, (g' t : ℝ) = t) → J.lo ≤ K'.lo → K'.hi ≤ c + ε / 4 →
      ∀ y, π (A.map g' y) = place r j h₁' h₂' y := by
    intro K' h₁' h₂' g' hg' hlo hhi y
    let e : Interval.Emb K' I₁ := Interval.Emb.incl hlo hhi
    rw [A.map_congr (g := k.comp e) (fun t => hg' t) y, A.map_comp, hπl k (fun _ => rfl)]
    exact hπ₁.map_piece K' j h₁' h₂' e (fun _ => rfl) y
  have right : ∀ (K' : Interval) (h₁' : (j : ℝ) - 1 ≤ K'.lo) (h₂' : K'.hi ≤ (j : ℝ) + 1)
      (g' : Interval.Emb K' J), (∀ t, (g' t : ℝ) = t) → c - ε / 4 ≤ K'.lo → K'.hi ≤ J.hi →
      ∀ y, π (A.map g' y) = place r j h₁' h₂' y := by
    intro K' h₁' h₂' g' hg' hlo hhi y
    let e : Interval.Emb K' I₂ :=
      Interval.Emb.incl hlo (hhi.trans (by show J.hi ≤ J.hi + ε; linarith))
    rw [hπr K' g' e hg' (fun _ => rfl) y]
    exact hπ₂.map_piece K' j h₁' h₂' e (fun _ => rfl) y
  rcases le_or_gt K.hi (c + ε / 4) with h | h
  · exact left K h₁ h₂ g hg hK.1 h x
  rcases le_or_gt (c - ε / 4) K.lo with h' | h'
  · exact right K h₁ h₂ g hg h' hK.2 x
  have hm : c - ε / 4 < K.hi := by linarith
  set e₁ : Interval.Emb (K.initial h') K := Interval.Emb.incl (le_refl K.lo) hm.le
  set e₂ : Interval.Emb (K.final hm) K := Interval.Emb.incl h'.le (le_refl K.hi)
  have hgp := isPreserving_of_forall_eq hg
  refine congrFun (congrArg DFunLike.coe (hA.rep_ext e₁ e₂ ?_ (π.comp (A.mapHom g hgp))
    (place r j h₁ h₂) (hπn.comp (A.normalMapHom g hgp)) (isNormalMap_place hn h₁ h₂)
    (fun y => ?_) fun y => ?_)) x
  · rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
    exact Icc_union_Icc_eq_Icc h'.le hm.le
  · show π (A.map g (A.map e₁ y)) = place r j h₁ h₂ (A.map e₁ y)
    have a₁ : (j : ℝ) - 1 ≤ (K.initial h').lo := h₁
    have a₂ : (K.initial h').hi ≤ (j : ℝ) + 1 := hm.le.trans h₂
    rw [← A.map_comp, left _ a₁ a₂ _ (fun t => hg _) hK.1
      (show c - ε / 4 ≤ c + ε / 4 by linarith) y]
    exact (place_map j 0 (by ring) a₁ a₂ h₁ h₂ e₁
      (fun t => by simp [e₁, Interval.Emb.incl]) y).symm
  · show π (A.map g (A.map e₂ y)) = place r j h₁ h₂ (A.map e₂ y)
    have a₁ : (j : ℝ) - 1 ≤ (K.final hm).lo := h₁.trans h'.le
    have a₂ : (K.final hm).hi ≤ (j : ℝ) + 1 := h₂
    rw [← A.map_comp, right _ a₁ a₂ _ (fun t => hg _) le_rfl hK.2 y]
    exact (place_map j 0 (by ring) a₁ a₂ h₁ h₂ e₂
      (fun t => by simp [e₂, Interval.Emb.incl]) y).symm

include hn hag hcomm in
/-- Every arc has a compatible representation. -/
theorem exists_compatible (hA : A.IsConformal) (hJ : J.hi - J.lo < 4) :
    ∃ π, IsCompatible r J π :=
  exists_compatible_double hn hag hcomm hA le_rfl (fun _I hI =>
    exists_compatible_double hn hag hcomm hA (l := 1) one_le_two
      (fun _ h => exists_compatible_short hn hag h.le) (by linarith)) (by linarith)

end Windows

/-- **Four overlapping windows give a representation on the circle.** -/
theorem IsConformal.exists_circleRep_of_windows (hA : A.IsConformal)
    (r : ∀ i : Fin 4, (A.alg (window i)).Elements →⋆ₐ[ℂ] (E →L[ℂ] E))
    (hn : ∀ i, IsNormalMap fun x => r i x)
    (hag : ∀ (i : Fin 4) {O : Interval} (f : Interval.Emb O (window i))
      (g : Interval.Emb O (window (i + 1))), O.lo = (i : ℕ) → O.hi = (i : ℕ) + 1 →
        (∀ t, (f t : ℝ) = t) →
        (∀ t, (g t : ℝ) = t + (((i + 1 : Fin 4) : ℕ) - ((i : ℕ) + 1 : ℝ))) →
          ∀ x, r i (A.map f x) = r (i + 1) (A.map g x))
    (hcomm : ∀ (i : Fin 4) x y, Commute (r i x) (r (i + 2) y)) :
    ∃ (D : CircleRep A) (U : D.space ≃ₗᵢ[ℂ] E),
      ∀ i x, U.conjStarAlgEquiv (D.act (window i) (window_length i) x) = r i x := by
  choose act hact using fun (J : Interval) (h : J.hi - J.lo < 4) =>
    Windows.exists_compatible hn hag hcomm hA h
  let D : CircleRep A :=
    { space := E
      act := act
      act_normal := fun J h => (hact J h).normal
      act_incl := fun {J K} hJ hK f hf x => congrFun (congrArg DFunLike.coe
        (((hact K hK).restrict f hf).eq hA (hact J hJ))) x
      act_translate := fun {J K} hJ hK f hf x => by
        obtain ⟨π', hπ', hx⟩ := (hact K hK).translate f hf
        rw [← hx, hπ'.eq hA (hact J hJ)]
      act_comm := fun {J K} hJ hK h₁ h₂ x y =>
        Windows.IsCompatible.commute hag hcomm hA (hact J hJ) (hact K hK) h₁ h₂ x y }
  refine ⟨D, LinearIsometryEquiv.refl ℂ E, fun i x => ?_⟩
  have h₁ : (((i : ℕ) : ℤ) : ℝ) - 1 ≤ (window i).lo := by
    show _ ≤ ((i : ℕ) : ℝ) - 1
    push_cast; exact le_rfl
  have h₂ : (window i).hi ≤ (((i : ℕ) : ℤ) : ℝ) + 1 := by
    show ((i : ℕ) : ℝ) + 1 ≤ _
    push_cast; exact le_rfl
  have h := (hact (window i) (window_length i)).map_piece (window i) (i : ℕ) h₁ h₂
    (Interval.Emb.id _) (fun _ => rfl) x
  have e : Windows.place r ((i : ℕ) : ℤ) h₁ h₂ x = r i (A.map (Interval.Emb.id _) x) :=
    Windows.place_eq (i := i) (k := 0) (by simp) h₁ h₂ (Interval.Emb.id _)
      (fun t => by simp [Interval.Emb.id]) x
  refine Eq.trans ?_ ((h.trans e).trans (congrArg (r i) (A.map_id _ x)))
  exact ContinuousLinearMap.ext fun v =>
    congrArg (fun z => act (window i) (window_length i) z v) (A.map_id _ x).symm

end Net

end ConformalNet
