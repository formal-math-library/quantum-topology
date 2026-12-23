/-
Places of leaves one or two of which are doubled.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CableDoubling
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.FormTrees

/-!
# Places of doubled leaves

A leaf may be doubled, with places for the two copies; two free leaves may be doubled into a
positive and a negative clasped pair. Restricted to one copy of each leaf these places are the
old ones with the place of that copy.

## Main definitions

* `CylinderLie.LeafSite.flip`, `CylinderLie.LeafSite.IsRing`.
* `CylinderLie.doubleLeaf`, `CylinderLie.doublePair`.

## Main results

* `CylinderLie.restrict_doubleLeaf_fst`, `CylinderLie.restrict_doubleLeaf_snd`.
* `CylinderLie.restrict_doublePair`.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g n m : ℕ}

/-- The place with the other sign. -/
def LeafSite.flip : LeafSite g n → LeafSite g n
  | .bottom i σ => .bottom i !σ
  | .top i σ => .top i !σ
  | .pair b σ => .pair b !σ
  | .free t => .free t

/-- The place is a ring round a leg of the product. -/
def LeafSite.IsRing : LeafSite g n → Prop
  | .bottom _ _ => True
  | .top _ _ => True
  | .pair _ _ => False
  | .free _ => False

/-- A ring is no pair. -/
theorem LeafSite.IsRing.ne_pair {w : LeafSite g n} (h : w.IsRing) (b : Fin n) (σ : Bool) :
    w ≠ .pair b σ := fun e => by
  rw [e] at h
  exact h

/-- A ring on some of the leaves is the same ring. -/
theorem LeafSite.IsRing.restrict_move {w : LeafSite g n} (h : w.IsRing) {p : ℕ}
    (e : Fin n → Fin m) (f : Fin p → Fin m) :
    ∃ w' : LeafSite g p, w'.IsRing ∧ (w.move e).restrict f = w' := by
  cases w with
  | bottom i σ => exact ⟨.bottom i σ, trivial, rfl⟩
  | top i σ => exact ⟨.top i σ, trivial, rfl⟩
  | pair b σ => exact h.elim
  | free t => exact h.elim

/-- A partner among the leaves stays the partner. -/
theorem restrict_pair_apply {f : Fin n → Fin m} (hf : Function.Injective f) (j : Fin n)
    (σ : Bool) : (LeafSite.pair (g := g) (f j) σ).restrict f = .pair j σ := by
  have h : ∃ i, f i = f j := ⟨j, rfl⟩
  simp only [LeafSite.restrict, dif_pos h, hf h.choose_spec]

/-- A partner outside the leaves is deleted. -/
theorem restrict_pair_of_forall_ne {f : Fin n → Fin m} {b : Fin m} (h : ∀ j, f j ≠ b)
    (σ : Bool) : (LeafSite.pair (g := g) b σ).restrict f = .free 0 :=
  dif_neg fun ⟨j, hj⟩ => h j hj

/-- Renumbering and restricting by maps that agree on the partner gives the place back. -/
theorem restrict_move {f e : Fin n → Fin m} (hf : Function.Injective f) {w : LeafSite g n}
    (h : ∀ b σ, w = .pair b σ → f b = e b) : (w.move e).restrict f = w := by
  cases w with
  | bottom i σ => rfl
  | top i σ => rfl
  | pair b σ =>
    show (LeafSite.pair (e b) σ).restrict f = _
    rw [← h b σ rfl, restrict_pair_apply hf]
  | free t => rfl

/-- Changing one place to one without a partner keeps consistent places consistent. -/
theorem IsFramePlaces.update {col : Fin n → LeafSite g n} (h : IsFramePlaces col) {i : Fin n}
    (hi : ∀ b σ, col i ≠ .pair b σ) {w : LeafSite g n} (hw : ∀ b σ, w ≠ .pair b σ) :
    IsFramePlaces (Function.update col i w) := by
  intro a b σ e
  rcases eq_or_ne a i with rfl | ha
  · rw [Function.update_self] at e
    exact absurd e (hw b σ)
  · rw [Function.update_of_ne ha] at e
    obtain ⟨hne, hb⟩ := h a b σ e
    refine ⟨hne, ?_⟩
    rw [Function.update_of_ne fun e' : b = i => hi a σ (e' ▸ hb)]
    exact hb

/-- The places where the leaf `i` is doubled: `u` at its old number and `v` at the new last. -/
def doubleLeaf (col : Fin n → LeafSite g n) (i : Fin n) (u v : LeafSite g (n + 1)) :
    Fin (n + 1) → LeafSite g (n + 1) :=
  Fin.lastCases v (Function.update (fun a => (col a).move Fin.castSucc) i u)

/-- Doubled places are consistent: the copies have no partners or are each other's. -/
theorem IsFramePlaces.doubleLeaf {col : Fin n → LeafSite g n} (h : IsFramePlaces col) {i : Fin n}
    (hi : ∀ b σ, col i ≠ .pair b σ) {u v : LeafSite g (n + 1)}
    (huv : ((∀ b σ, u ≠ .pair b σ) ∧ ∀ b σ, v ≠ .pair b σ) ∨
      ∃ σ, u = .pair (Fin.last n) σ ∧ v = .pair i.castSucc σ) :
    IsFramePlaces (doubleLeaf col i u v) := by
  intro a b σ e
  cases a using Fin.lastCases with
  | last =>
    rw [CylinderLie.doubleLeaf, Fin.lastCases_last] at e
    rcases huv with huv | ⟨τ, hu, hv⟩
    · exact absurd e (huv.2 b σ)
    obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj (hv.symm.trans e)
    exact ⟨(Fin.castSucc_lt_last i).ne, by simp [CylinderLie.doubleLeaf, hu]⟩
  | cast a =>
    rw [CylinderLie.doubleLeaf, Fin.lastCases_castSucc] at e
    rcases eq_or_ne a i with rfl | ha
    · rw [Function.update_self] at e
      rcases huv with huv | ⟨τ, hu, hv⟩
      · exact absurd e (huv.1 b σ)
      obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj (hu.symm.trans e)
      exact ⟨(Fin.castSucc_lt_last a).ne', by simp [CylinderLie.doubleLeaf, hv]⟩
    · rw [Function.update_of_ne ha] at e
      rcases hw : col a with ⟨j, τ⟩ | ⟨j, τ⟩ | ⟨b₀, τ⟩ | t <;>
        simp only [hw, LeafSite.move, reduceCtorEq] at e
      obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj e
      obtain ⟨hne, hb⟩ := h a b₀ τ hw
      refine ⟨fun e' => hne (Fin.castSucc_injective _ e'), ?_⟩
      rw [CylinderLie.doubleLeaf, Fin.lastCases_castSucc,
        Function.update_of_ne fun e' : b₀ = i => hi a τ (e' ▸ hb), hb]
      rfl

/-- Restricted to the first copy. -/
theorem restrict_doubleLeaf_fst (col : Fin n → LeafSite g n) (i : Fin n)
    (u v : LeafSite g (n + 1)) :
    (fun a => (doubleLeaf col i u v (Fin.castSucc a)).restrict Fin.castSucc) =
      Function.update col i (u.restrict Fin.castSucc) := by
  funext a
  rw [doubleLeaf, Fin.lastCases_castSucc]
  rcases eq_or_ne a i with rfl | ha
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne ha, Function.update_of_ne ha]
    exact restrict_move (Fin.castSucc_injective _) fun _ _ _ => rfl

/-- The second copy in the place of the first is injective. -/
theorem injective_update_castSucc (i : Fin n) :
    Function.Injective (Function.update Fin.castSucc i (Fin.last n)) := fun a b e => by
  rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b a with rfl | hb
  · rfl
  · rw [Function.update_self, Function.update_of_ne hb] at e
    exact absurd e.symm (Fin.castSucc_lt_last b).ne
  · rfl
  · rcases eq_or_ne b i with rfl | hb'
    · rw [Function.update_self, Function.update_of_ne ha] at e
      exact absurd e (Fin.castSucc_lt_last a).ne
    · rw [Function.update_of_ne ha, Function.update_of_ne hb'] at e
      exact Fin.castSucc_injective _ e

/-- Restricted to the second copy. -/
theorem restrict_doubleLeaf_snd {col : Fin n → LeafSite g n} (h : IsFramePlaces col) {i : Fin n}
    (hi : ∀ b σ, col i ≠ .pair b σ) (u v : LeafSite g (n + 1)) :
    (fun a => (doubleLeaf col i u v (Function.update Fin.castSucc i (Fin.last n) a)).restrict
        (Function.update Fin.castSucc i (Fin.last n))) =
      Function.update col i (v.restrict (Function.update Fin.castSucc i (Fin.last n))) := by
  funext a
  rcases eq_or_ne a i with rfl | ha
  · rw [Function.update_self, Function.update_self, doubleLeaf, Fin.lastCases_last]
  · rw [Function.update_of_ne ha, Function.update_of_ne ha, doubleLeaf, Fin.lastCases_castSucc,
      Function.update_of_ne ha]
    refine restrict_move (injective_update_castSucc i) fun b σ e => ?_
    exact Function.update_of_ne (fun e' : b = i => hi a σ (e' ▸ (h a b σ e).2)) _ _

/-- The places where the leaves `a` and `b` are doubled into a positive pair at their old numbers
and a negative one at the two new last. -/
def doublePair (col : Fin n → LeafSite g n) (a b : Fin n) :
    Fin (n + 1 + 1) → LeafSite g (n + 1 + 1) :=
  Fin.lastCases (.pair (Fin.last n).castSucc false) <|
    Fin.lastCases (.pair (Fin.last (n + 1)) false) <|
      Function.update (Function.update (fun x => (col x).move fun y => y.castSucc.castSucc) a
        (.pair b.castSucc.castSucc true)) b (.pair a.castSucc.castSucc true)

/-- The places of a doubled pair are consistent. -/
theorem IsFramePlaces.doublePair {col : Fin n → LeafSite g n} (h : IsFramePlaces col)
    {a b : Fin n} (hab : a ≠ b) (ha : ∀ c σ, col a ≠ .pair c σ) (hb : ∀ c σ, col b ≠ .pair c σ) :
    IsFramePlaces (doublePair col a b) := by
  intro x y σ e
  cases x using Fin.lastCases with
  | last =>
    rw [CylinderLie.doublePair, Fin.lastCases_last] at e
    obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj e
    exact ⟨(Fin.castSucc_lt_last _).ne, by simp [CylinderLie.doublePair]⟩
  | cast x =>
    cases x using Fin.lastCases with
    | last =>
      rw [CylinderLie.doublePair, Fin.lastCases_castSucc, Fin.lastCases_last] at e
      obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj e
      exact ⟨(Fin.castSucc_lt_last _).ne', by simp [CylinderLie.doublePair]⟩
    | cast x =>
      rw [CylinderLie.doublePair, Fin.lastCases_castSucc, Fin.lastCases_castSucc] at e
      have hinj : Function.Injective fun z : Fin n => z.castSucc.castSucc :=
        (Fin.castSucc_injective _).comp (Fin.castSucc_injective _)
      rcases eq_or_ne x b with rfl | hxb
      · rw [Function.update_self] at e
        obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj e
        exact ⟨fun e' => hab (hinj e'), by simp [CylinderLie.doublePair, hab]⟩
      rw [Function.update_of_ne hxb] at e
      rcases eq_or_ne x a with rfl | hxa
      · rw [Function.update_self] at e
        obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj e
        exact ⟨fun e' => hab (hinj e').symm, by simp [CylinderLie.doublePair]⟩
      rw [Function.update_of_ne hxa] at e
      rcases hw : col x with ⟨j, τ⟩ | ⟨j, τ⟩ | ⟨y₀, τ⟩ | t <;>
        simp only [hw, LeafSite.move, reduceCtorEq] at e
      obtain ⟨rfl, rfl⟩ := LeafSite.pair.inj e
      obtain ⟨hne, hy⟩ := h x y₀ τ hw
      refine ⟨fun e' => hne (hinj e'), ?_⟩
      rw [CylinderLie.doublePair, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
        Function.update_of_ne fun e' : y₀ = b => hb x τ (e' ▸ hy),
        Function.update_of_ne fun e' : y₀ = a => ha x τ (e' ▸ hy), hy]
      rfl

/-- Restricted to one copy of each leaf. -/
theorem restrict_doublePair {col : Fin n → LeafSite g n} (h : IsFramePlaces col) {a b : Fin n}
    (hab : a ≠ b) (ha : ∀ c σ, col a ≠ .pair c σ) (hb : ∀ c σ, col b ≠ .pair c σ)
    {f : Fin n → Fin (n + 1 + 1)} (hf : Function.Injective f)
    (hother : ∀ x, x ≠ a → x ≠ b → f x = x.castSucc.castSucc) :
    (fun x => (doublePair col a b (f x)).restrict f) =
      Function.update (Function.update col a ((doublePair col a b (f a)).restrict f)) b
        ((doublePair col a b (f b)).restrict f) := by
  funext x
  rcases eq_or_ne x b with rfl | hxb
  · rw [Function.update_self]
  rcases eq_or_ne x a with rfl | hxa
  · rw [Function.update_of_ne hab, Function.update_self]
  rw [Function.update_of_ne hxb, Function.update_of_ne hxa, hother x hxa hxb, doublePair,
    Fin.lastCases_castSucc, Fin.lastCases_castSucc, Function.update_of_ne hxb,
    Function.update_of_ne hxa]
  exact restrict_move hf fun c σ e => hother c (fun e' => ha x σ (e' ▸ (h x c σ e).2))
    fun e' => hb x σ (e' ▸ (h x c σ e).2)

end FiniteTypeFoundations.CylinderLie
