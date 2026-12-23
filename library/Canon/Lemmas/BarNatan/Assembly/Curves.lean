/-
Curves as a set, and sets put together along seams.
-/
import Canon.Lemmas.BarNatan.PlanarAssoc

/-!
# Curves put together along seams

A pairing of points and some closed curves form a set of curves.  When diagrams are placed into
the holes of a diagram, the curves of the result are the curves of the diagrams, identified along
the seams.

## Main definitions and results

* `BarNatan.Curves`: the curves of a pairing and of some closed curves.
* `BarNatan.IsGlued`: a set is put together from two sets along identified elements.
* `BarNatan.IsGlued.assoc`: putting together in two stages.
* `BarNatan.ArcDiagram.Joint`: the curves of a picture in whose holes there are pictures.
* `BarNatan.ArcDiagram.Joint.isGlued`: they are put together from those of the pictures.
-/

namespace BarNatan

/-! ### The curves of a pairing -/

/-- The curves formed by a pairing `a` of points, each curve being named by either of its ends,
and by closed curves with the names `L`. -/
def Curves {X : Type} (a : X → X) (L : Type) : Type :=
  Quot fun x y : X ⊕ L => ∃ z, x = Sum.inl z ∧ y = Sum.inl (a z)

namespace Curves

variable {X L S : Type} {a : X → X}

/-- The curve that ends at a point. -/
def thru (x : X) : Curves a L := Quot.mk _ (Sum.inl x)

/-- A closed curve. -/
def closed (l : L) : Curves a L := Quot.mk _ (Sum.inr l)

theorem thru_apply (x : X) : (thru (a x) : Curves a L) = thru x :=
  (Quot.sound ⟨x, rfl, rfl⟩).symm

/-- A function on the curves, from a function of the ends that agrees at the two ends of every
curve and a function of the closed curves. -/
def lift (f : X → S) (g : L → S) (h : ∀ x, f (a x) = f x) : Curves a L → S :=
  Quot.lift (Sum.elim f g) (by rintro _ _ ⟨z, rfl, rfl⟩; exact (h z).symm)

theorem ind {q : Curves a L → Prop} (h : ∀ x, q (thru x)) (h' : ∀ l, q (closed l)) :
    ∀ c, q c := by
  rintro ⟨x | l⟩
  · exact h x
  · exact h' l

theorem exists_rep (c : Curves a L) : (∃ x, thru x = c) ∨ ∃ l, closed l = c := by
  induction c using ind with
  | h x => exact Or.inl ⟨x, rfl⟩
  | h' l => exact Or.inr ⟨l, rfl⟩

theorem closed_injective : Function.Injective (closed : L → Curves a L) := fun _ _ h =>
  Option.some_injective _ (congrArg (lift (a := a) (fun _ => none) some fun _ => rfl) h)

theorem closed_ne_thru (l : L) (x : X) : (closed l : Curves a L) ≠ thru x := fun h =>
  Option.some_ne_none _ (congrArg (lift (a := a) (fun _ => none) some fun _ => rfl) h)

/-- A curve has at most two ends. -/
theorem eq_or_eq_of_thru (ha : Function.Involutive a) {x y : X}
    (h : (thru x : Curves a L) = thru y) : y = x ∨ y = a x := by
  have h' := congrArg (lift (a := a) (L := L) (fun x => s(x, a x)) (fun _ => s(x, x)) fun x => by
    rw [ha x, Sym2.eq_swap]) h
  rcases Sym2.eq_iff.1 (show s(x, a x) = s(y, a y) from h') with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm

variable {X' L' : Type} {a' : X' → X'} {f : Curves a L → Curves a' L'} {φ : X → X'}

/-- A bijection of curves that carries ends to ends carries closed curves to closed curves. -/
theorem exists_equiv (hf : Function.Bijective f) (hφ : ∀ x, f (thru x) = thru (φ x))
    (hs : Function.Surjective φ) : ∃ π : L ≃ L', ∀ l, f (closed l) = closed (π l) := by
  have h1 : ∀ l, ∃ l', f (closed l) = closed l' := by
    intro l
    rcases (f (closed l)).exists_rep with ⟨x, h⟩ | ⟨l', h⟩
    · obtain ⟨x, rfl⟩ := hs x
      exact absurd (hf.1 (h.symm.trans (hφ x).symm)) (closed_ne_thru l x)
    · exact ⟨l', h.symm⟩
  choose π hπ using h1
  refine ⟨Equiv.ofBijective π ⟨fun l m h => closed_injective (hf.1 ?_), fun l' => ?_⟩, hπ⟩
  · rw [hπ, hπ, h]
  · obtain ⟨c, hc⟩ := hf.2 (closed l')
    rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
    · exact absurd (hc.symm.trans (hφ x)) (closed_ne_thru l' _)
    · exact ⟨l, closed_injective ((hπ l).symm.trans hc)⟩

/-- A map of curves that carries ends to ends carries the two ends of a curve to the two ends of
its image. -/
theorem map_pair (hφ : ∀ x, f (thru x) = thru (φ x)) (ha' : Function.Involutive a')
    (hi : Function.Injective φ) (hne : ∀ x, a x ≠ x) (x : X) : φ (a x) = a' (φ x) := by
  have h : (thru (φ x) : Curves a' L') = thru (φ (a x)) := by
    rw [← hφ, ← hφ, thru_apply]
  exact (eq_or_eq_of_thru ha' h).resolve_left fun h => hne x (hi h)

end Curves

/-! ### Sets put together along seams -/

/-- The set `C` is put together from the sets `A` and `B`, included by `f` and `g`: the elements
`u x` of `A` and `v x` of `B` become one element of `C`, and elements are identified only as these
seams require. -/
structure IsGlued {σ A B C : Type} (u : σ → A) (v : σ → B) (f : A → C) (g : B → C) : Prop where
  seam : ∀ x, f (u x) = g (v x)
  cover : ∀ c, (∃ x, f x = c) ∨ ∃ y, g y = c
  desc : ∀ {S : Type} (f' : A → S) (g' : B → S), (∀ x, f' (u x) = g' (v x)) →
    ∃ h : C → S, (∀ x, h (f x) = f' x) ∧ ∀ y, h (g y) = g' y

namespace IsGlued

variable {σ A B C S : Type} {u : σ → A} {v : σ → B} {f : A → C} {g : B → C}

/-- Functions that agree on the two parts are equal. -/
theorem ext (H : IsGlued u v f g) {h h' : C → S} (hf : ∀ x, h (f x) = h' (f x))
    (hg : ∀ y, h (g y) = h' (g y)) (c : C) : h c = h' c := by
  rcases H.cover c with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hf x
  · exact hg y

/-- **Putting together in two stages.**  Let the sets `V i` be put together from `E i` and `P i`,
and let `U` be put together from `D` and the `V i` along seams of `D` with the `E i`.  If `F` is put
together from `D` and the `E i`, then `U` is put together from `F` and the `P i`. -/
theorem assoc {ι D F U τ : Type} {E P V σ : ι → Type} {w : τ → D} {j : τ → Σ i, E i}
    {u : ∀ i, σ i → E i} {v : ∀ i, σ i → P i} {e : ∀ i, E i → V i} {q : ∀ i, P i → V i}
    {d : D → U} {t : (Σ i, V i) → U} {d' : D → F} {e' : (Σ i, E i) → F}
    (hV : ∀ i, IsGlued (u i) (v i) (e i) (q i))
    (hU : IsGlued w (fun x => ⟨(j x).1, e _ (j x).2⟩) d t) (hF : IsGlued w j d' e') :
    ∃ f : F → U, (∀ x, f (d' x) = d x) ∧ (∀ y, f (e' y) = t ⟨y.1, e _ y.2⟩) ∧
      IsGlued (fun x : Σ i, σ i => e' ⟨x.1, u _ x.2⟩) (fun x => (⟨x.1, v _ x.2⟩ : Σ i, P i)) f
        fun y => t ⟨y.1, q _ y.2⟩ := by
  obtain ⟨f, hd, he⟩ := hF.desc d (fun y => t ⟨y.1, e _ y.2⟩) hU.seam
  refine ⟨f, hd, he, fun x => ?_, fun c => ?_, fun {S} f' g' h => ?_⟩
  · rw [he]
    exact congrArg (fun y => t ⟨x.1, y⟩) ((hV x.1).seam x.2)
  · rcases hU.cover c with ⟨x, rfl⟩ | ⟨⟨i, y⟩, rfl⟩
    · exact Or.inl ⟨d' x, hd x⟩
    · rcases (hV i).cover y with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · exact Or.inl ⟨e' ⟨i, x⟩, he ⟨i, x⟩⟩
      · exact Or.inr ⟨⟨i, z⟩, rfl⟩
  · choose r hr hr' using fun i => (hV i).desc (fun x => f' (e' ⟨i, x⟩)) (fun y => g' ⟨i, y⟩)
      fun x => h ⟨i, x⟩
    obtain ⟨k, hk, hk'⟩ := hU.desc (fun x => f' (d' x)) (fun y => r y.1 y.2) fun x =>
      (congrArg f' (hF.seam x)).trans (hr _ _).symm
    refine ⟨k, fun x => ?_, fun y => (hk' _).trans (hr' _ _)⟩
    rcases hF.cover x with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hd, hk]
    · rw [he, hk', hr]

/-- The second part and the seams may be renamed. -/
theorem rename {σ' B' : Type} (H : IsGlued u v f g) {a : σ' → σ} (ha : Function.Surjective a)
    {b : B' → B} (hb : Function.Bijective b) {u' : σ' → A} {v' : σ' → B'} (hu : ∀ x, u' x = u (a x))
    (hv : ∀ x, b (v' x) = v (a x)) : IsGlued u' v' f fun y => g (b y) := by
  refine ⟨fun x => by rw [hu, hv, H.seam], fun c => ?_, fun {S} f' g' h => ?_⟩
  · rcases H.cover c with hx | ⟨y, rfl⟩
    · exact Or.inl hx
    · obtain ⟨y, rfl⟩ := hb.2 y
      exact Or.inr ⟨y, rfl⟩
  · have hg : ∀ y, g' ((Equiv.ofBijective b hb).symm (b y)) = g' y := fun y =>
      congrArg g' ((Equiv.ofBijective b hb).symm_apply_apply y)
    obtain ⟨k, hk, hk'⟩ := H.desc f' (fun y => g' ((Equiv.ofBijective b hb).symm y)) fun x => by
      obtain ⟨x, rfl⟩ := ha x
      rw [← hu, h, ← hv, hg]
    exact ⟨k, hk, fun y => (hk' _).trans (hg y)⟩

/-- Sets put together in the same way are in bijection. -/
theorem exists_bijective {B' C' : Type} {v' : σ → B'} {f' : A → C'} {g' : B' → C'}
    (H : IsGlued u v f g) (H' : IsGlued u v' f' g') {b : B → B'} (hb : Function.Bijective b)
    (hv : ∀ x, b (v x) = v' x) :
    ∃ h : C → C', Function.Bijective h ∧ (∀ x, h (f x) = f' x) ∧ ∀ y, h (g y) = g' (b y) := by
  have H₂ : IsGlued u v f' fun y => g' (b y) :=
    H'.rename Function.surjective_id hb (fun _ => rfl) hv
  obtain ⟨h, hf, hg⟩ := H.desc f' (fun y => g' (b y)) H₂.seam
  obtain ⟨k, kf, kg⟩ := H₂.desc f g H.seam
  refine ⟨h, Function.bijective_iff_has_inverse.2 ⟨k, fun c => ?_, fun c => ?_⟩, hf, hg⟩
  · exact H.ext (h := fun c => k (h c)) (h' := id) (fun x => by rw [hf, kf]; rfl)
      (fun y => by rw [hg, kg]; rfl) c
  · exact H₂.ext (h := fun c => h (k c)) (h' := id) (fun x => by rw [kf, hf]; rfl)
      (fun y => by rw [kg, hg]; rfl) c

/-- A set is put together from two sets along identified elements as soon as two colours are enough
to tell apart elements that are not identified. -/
theorem of_forall_bool {J : A ⊕ B → C} (hJ : Function.Surjective J)
    (hs : ∀ x, J (Sum.inl (u x)) = J (Sum.inr (v x)))
    (hb : ∀ k : A ⊕ B → Bool, (∀ x, k (Sum.inl (u x)) = k (Sum.inr (v x))) →
      ∀ a b, J a = J b → k a = k b) :
    IsGlued u v (fun a => J (Sum.inl a)) fun b => J (Sum.inr b) := by
  classical
  refine ⟨hs, fun c => ?_, fun {S} f' g' h => ?_⟩
  · obtain ⟨a | b, rfl⟩ := hJ c
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  · have key : ∀ a, Sum.elim f' g' (Function.surjInv hJ (J a)) = Sum.elim f' g' a := fun a =>
      of_decide_eq_true (hb (fun b => decide (Sum.elim f' g' b = Sum.elim f' g' a))
        (fun x => congrArg (fun y => decide (y = Sum.elim f' g' a)) (h x)) _ a
        (Function.surjInv_eq hJ (J a)) |>.trans (decide_eq_true rfl))
    exact ⟨fun c => Sum.elim f' g' (Function.surjInv hJ c), fun a => key (Sum.inl a),
      fun b => key (Sum.inr b)⟩

end IsGlued

/-! ### The curves of pictures in the holes of a picture -/

namespace ArcDiagram

variable {k : ℕ} {ι : Type} {ks : ι → ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- A way to read the pairing `p` of the points `X` and the names `M` of closed curves as the
curves of the picture obtained by placing `E i`, with further closed curves `L i`, into the holes
of `D`. -/
structure Joint (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (L : ι → Type)
    {X : Type} (p : X → X) (M : Type) where
  /-- The free ends among all marked points. -/
  inc : X → SubstEnd ι ks k κ ls
  inc_injective : Function.Injective inc
  seam_inc : ∀ x, substSeam (inc x) = inc x
  exists_inc : ∀ z, substSeam z = z → ∃ x, inc x = z
  inc_pair : ∀ x, inc (p x) = through (substArc D E) substSeam (inc x)
  /-- The names of the closed curves. -/
  label : (Fin D.loops ⊕ Σ i, L i) ⊕ SubstLoop D E ≃ M

namespace Joint

variable {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)} {L : ι → Type}
  {X M : Type} {p : X → X} (J : Joint D E L p M)

/-- The curve through a marked point. -/
noncomputable def curveAt (z : SubstEnd ι ks k κ ls) : Curves p M :=
  Sum.elim Curves.thru (fun γ => Curves.closed (J.label (Sum.inr γ)))
    (curveEnd (substArc_involutive D E) substSeam_involutive J.inc J.exists_inc z)

theorem curveAt_inc (x : X) : J.curveAt (J.inc x) = Curves.thru x := by
  unfold curveAt
  rcases curveEnd_inc (substArc_involutive D E) substSeam_involutive J.inc J.exists_inc
    J.inc_injective J.seam_inc p J.inc_pair x with h | h
  · rw [h]
    rfl
  · rw [h]
    exact Curves.thru_apply x

theorem curveAt_of_mk_eq {z : SubstEnd ι ks k κ ls} {γ : SubstLoop D E}
    (h : Quotient.mk _ z = γ.1) : J.curveAt z = Curves.closed (J.label (Sum.inr γ)) := by
  unfold curveAt
  rw [(curveEnd_eq_inr_iff (substArc_involutive D E) substSeam_involutive J.inc J.exists_inc
    J.seam_inc).2 h]
  rfl

theorem curveAt_congr {z z' : SubstEnd ι ks k κ ls}
    (h : (curveSetoid (substArc_involutive D E) substSeam_involutive).r z z') :
    J.curveAt z' = J.curveAt z := by
  unfold curveAt
  rcases curveEnd_congr (substArc_involutive D E) substSeam_involutive J.inc J.exists_inc
    J.inc_injective J.seam_inc p J.inc_pair h with h1 | ⟨x, h1, h2⟩
  · rw [h1]
  · rw [h1, h2]
    exact Curves.thru_apply x

theorem curveAt_arc (z : SubstEnd ι ks k κ ls) : J.curveAt (substArc D E z) = J.curveAt z :=
  J.curveAt_congr (curveSetoid_apply_a _ _ z)

theorem curveAt_seam (z : SubstEnd ι ks k κ ls) : J.curveAt (substSeam z) = J.curveAt z :=
  J.curveAt_congr (curveSetoid_apply_b _ _ z)

/-- The curves of the outer diagram. -/
noncomputable def outer : Curves D.pair (Fin D.loops) → Curves p M :=
  Curves.lift (fun x => J.curveAt (Sum.inl x)) (fun l => Curves.closed (J.label (.inl (.inl l))))
    fun x => J.curveAt_arc (Sum.inl x)

/-- The curves of the pictures in the holes. -/
noncomputable def inner (y : Σ i, Curves (E i).pair (L i)) : Curves p M :=
  Curves.lift (fun x => J.curveAt (Sum.inr ⟨y.1, x⟩))
    (fun l => Curves.closed (J.label (.inl (.inr ⟨y.1, l⟩))))
    (fun x => J.curveAt_arc (Sum.inr ⟨y.1, x⟩)) y.2

/-- **The curves of pictures in the holes of a picture** are the curves of all the pictures,
identified along the seams. -/
theorem isGlued : IsGlued (fun x : Σ i, Fin (ks i) => Curves.thru (Sum.inr x))
    (fun x => ⟨x.1, Curves.thru (Sum.inl x.2)⟩) J.outer J.inner := by
  refine ⟨fun x => (J.curveAt_seam (Sum.inl (Sum.inr x))).symm, fun c => ?_,
    fun {S} f' g' h => ?_⟩
  · have key : ∀ z, (∃ x, J.outer x = J.curveAt z) ∨ ∃ y, J.inner y = J.curveAt z := by
      rintro (x | ⟨i, x⟩)
      · exact Or.inl ⟨Curves.thru x, rfl⟩
      · exact Or.inr ⟨⟨i, Curves.thru x⟩, rfl⟩
    induction c using Curves.ind with
    | h x => exact J.curveAt_inc x ▸ key _
    | h' m =>
      obtain ⟨(l | ⟨i, l⟩) | γ, rfl⟩ := J.label.surjective m
      · exact Or.inl ⟨Curves.closed l, rfl⟩
      · exact Or.inr ⟨⟨i, Curves.closed l⟩, rfl⟩
      · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
        exact J.curveAt_of_mk_eq hz ▸ key z
  · let φ : SubstEnd ι ks k κ ls → S := Sum.elim (fun x => f' (Curves.thru x))
      fun x => g' ⟨x.1, Curves.thru x.2⟩
    have hφ : ∀ {z z'}, (curveSetoid (substArc_involutive D E) substSeam_involutive).r z z' →
        φ z = φ z' := fun {z z'} hz =>
      curveSetoid_eq_of_forall (substArc_involutive D E) substSeam_involutive φ
        (by
          rintro (x | ⟨i, x⟩)
          · exact congrArg f' (Curves.thru_apply x)
          · exact congrArg (fun c => g' ⟨i, c⟩) (Curves.thru_apply x))
        (by
          rintro ((q | x) | ⟨i, q | x⟩)
          · rfl
          · exact (h x).symm
          · exact h ⟨i, q⟩
          · rfl) hz
    let r : Curves p M → S := Curves.lift (fun x => φ (J.inc x))
      (fun m => Sum.elim (Sum.elim (fun l => f' (Curves.closed l))
        fun y => g' ⟨y.1, Curves.closed y.2⟩)
        (fun γ => Quotient.lift φ (fun _ _ => hφ) γ.1) (J.label.symm m)) fun x => by
        rw [J.inc_pair]
        exact (hφ (curveSetoid_through _ _ (J.seam_inc x))).symm
    have hr : ∀ z, r (J.curveAt z) = φ z := by
      intro z
      unfold curveAt
      rcases hz : curveEnd (substArc_involutive D E) substSeam_involutive J.inc J.exists_inc z
        with x | γ
      · exact (hφ (curveSetoid_of_curveEnd_eq_inl _ _ _ _ hz)).symm
      · rw [curveEnd_eq_inr_iff _ _ _ _ J.seam_inc] at hz
        show Sum.elim _ _ (J.label.symm (J.label (Sum.inr γ))) = _
        rw [Equiv.symm_apply_apply]
        show Quotient.lift φ _ γ.1 = _
        rw [← hz]
        rfl
    refine ⟨r, fun c => ?_, fun ⟨i, c⟩ => ?_⟩
    · induction c using Curves.ind with
      | h x => exact hr (Sum.inl x)
      | h' l =>
        show Sum.elim _ _ (J.label.symm (J.label (.inl (.inl l)))) = _
        rw [Equiv.symm_apply_apply]
        rfl
    · induction c using Curves.ind with
      | h x => exact hr (Sum.inr ⟨i, x⟩)
      | h' l =>
        show Sum.elim _ _ (J.label.symm (J.label (.inl (.inr ⟨i, l⟩)))) = _
        rw [Equiv.symm_apply_apply]
        rfl

end Joint

end ArcDiagram

end BarNatan
