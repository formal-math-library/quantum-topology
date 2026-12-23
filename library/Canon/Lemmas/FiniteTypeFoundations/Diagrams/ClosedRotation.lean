import Canon.Lemmas.FiniteTypeFoundations.QTangle.GlueJoin
import Canon.Lemmas.FiniteTypeFoundations.QTangle.GluedChord
import Canon.Lemmas.StrandChord.GluePull

/-!
# Gluing onto circles

When all components are closed, a gluing of chord series only depends on the cyclic order of the
pieces. So the series of Jacobi diagrams of a product does not see the order of its two factors,
also after some strands are turned.

## Main results

* `FiniteTypeFoundations.glue_mul_of_below`: a gluing is multiplicative on factors supported on
  pieces of which the lower ones lie below.
* `FiniteTypeFoundations.completedChordsToJacobi_glue_rotate`: only the cyclic orders count.
* `FiniteTypeFoundations.completedChordsToJacobi_turn_mul_comm`: the factors may be exchanged.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull glue SupportedOn supportedOn_pull)

variable {R : Type*} [CommRing R] {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- A gluing is multiplicative on two series if on every glued strand the pieces carrying the
lower one lie below those carrying the upper one. -/
theorem glue_mul_of_below {p : ι → κ × ℕ} (hp : Function.Injective p) (r : ι → Bool)
    {S T : Set ι} (h : ∀ a ∈ S, ∀ b ∈ T, (p a).1 = (p b).1 → (p b).2 < (p a).2)
    {x y : CompletedChordAlgebra R ι} (hx : SupportedOn R S x) (hy : SupportedOn R T y) :
    glue R p r (x * y) = glue R p r x * glue R p r y := by
  refine GradedCompletion.ext fun d => ?_
  rw [CompletedChordAlgebra.component_glue, GradedCompletion.component_mul,
    GradedCompletion.component_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [CompletedChordAlgebra.component_glue, CompletedChordAlgebra.component_glue]
  exact ChordAlgebra.glue_mul_of_forall (S := {D | ∀ a, D.count a ≠ 0 → a ∈ S})
    (T := {E | ∀ b, E.count b ≠ 0 → b ∈ T}) (fun D hD E hE =>
      ChordAlgebra.glue_of_mul_of_of_below hp r fun a b ha hb hab =>
        Or.inl (h a (hD a ha) b (hE b hb) hab)) (hx q.1) (hy q.2)

/-- **On circles only the cyclic order of the pieces counts.** -/
theorem completedChordsToJacobi_glue_rotate [Fintype ι] {closed : κ → Bool}
    (hclosed : ∀ x, closed x = true) {p q : ι → κ × ℕ} (hp : Function.Injective p)
    (hq : Function.Injective q) (c c' : κ → List ι) (hnd : ∀ x, (c x).Nodup)
    (hmem : ∀ x a, a ∈ c x ↔ (p a).1 = x) (hqp : ∀ a, (q a).1 = (p a).1)
    (hc : ∀ x, (c x).Pairwise fun a b => (p a).2 < (p b).2)
    (hc' : ∀ x, (c' x).Pairwise fun a b => (q a).2 < (q b).2)
    (hrot : ∀ x, (c x).IsRotated (c' x)) (r : ι → Bool) (u : CompletedChordAlgebra R ι) :
    completedChordsToJacobi R closed (glue R p r u) =
      completedChordsToJacobi R closed (glue R q r u) := by
  have hid : Function.Injective fun a : ι => (a, 0) := fun a b h => (Prod.mk.inj h).1
  have hκ : ∀ x, skeletonKinds closed x = SiteKind.circle := fun x => by
    simp [skeletonKinds, hclosed x]
  have hj : IsJoining (skeletonKinds fun _ : ι => false) (skeletonKinds closed) c :=
    ⟨⟨hnd, fun x y hxy a ha hb => hxy (((hmem x a).mp ha).symm.trans ((hmem y a).mp hb)),
      fun a => ⟨_, (hmem _ a).mpr rfl⟩⟩, fun x => Or.inr ⟨fun _ _ => rfl, Or.inr (hκ x)⟩⟩
  have key : ∀ {p : ι → κ × ℕ}, Function.Injective p →
      glue R p r u = glue R p (fun _ => false) (glue R (fun a => (a, 0)) r u) := fun {p} hp =>
    (CompletedChordAlgebra.glue_glue R hid hp r (fun _ => false) hp (fun _ => rfl)
      (fun _ _ _ h => Or.inl h) (fun a => (Bool.xor_false _).symm) u).symm
  refine Subtype.ext (funext fun d => ?_)
  rw [key hp, key hq,
    completedChordsToJacobi_glue hp hj (fun x a ha => (hmem x a).mp ha)
      (fun x => ⟨c x, by rw [hκ x]; exact List.IsRotated.refl _, hc x⟩),
    completedChordsToJacobi_glue hq hj (fun x a ha => (hqp a).trans ((hmem x a).mp ha))
      (fun x => ⟨c' x, by rw [hκ x]; exact hrot x, hc' x⟩)]

/-- The gluing that puts the first copy of every strand above the second. -/
def stackPieces : κ ⊕ κ → κ × ℕ :=
  Sum.elim (fun a => (a, 1)) fun a => (a, 0)

omit [DecidableEq κ] in
theorem stackPieces_injective : Function.Injective (stackPieces (κ := κ)) := by
  rintro (a | a) (b | b) h <;> simp_all [stackPieces]

variable [Fintype κ]

/-- A product is the gluing of the two factors placed on the two copies of the strands. -/
theorem glue_stackPieces_mul (x y : CompletedChordAlgebra R κ) :
    glue R stackPieces (fun _ => false) (pull R Sum.getLeft? x * pull R Sum.getRight? y) =
      x * y := by
  rw [glue_mul_of_below stackPieces_injective _ (S := Set.range Sum.inl) (T := Set.range Sum.inr)
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -; exact Nat.zero_lt_one)
      ((supportedOn_pull _ x).mono ?_) ((supportedOn_pull _ y).mono ?_)]
  · exact congrArg₂ (· * ·)
      (glue_pull_eq_self R stackPieces_injective _ (e := Sum.inl)
        (by rintro (a | a) k <;> simp [eq_comm]) (fun _ => rfl) (fun _ => rfl) x)
      (glue_pull_eq_self R stackPieces_injective _ (e := Sum.inr)
        (by rintro (a | a) k <;> simp [eq_comm]) (fun _ => rfl) (fun _ => rfl) y)
  · rintro (a | a) h
    exacts [⟨a, rfl⟩, absurd rfl h]
  · rintro (a | a) h
    exacts [absurd rfl h, ⟨a, rfl⟩]

/-- **The factors may be exchanged on circles**, also when some strands are turned. -/
theorem completedChordsToJacobi_turn_mul_comm {closed : κ → Bool}
    (hclosed : ∀ x, closed x = true) (r : κ → Bool) (a b : CompletedChordAlgebra R κ) :
    completedChordsToJacobi R closed (glue R (fun x => (x, 0)) r (a * b)) =
      completedChordsToJacobi R closed (glue R (fun x => (x, 0)) r (b * a)) := by
  let P : κ ⊕ κ → κ × ℕ :=
    Sum.elim (fun x => (x, if r x then 0 else 1)) fun x => (x, if r x then 1 else 0)
  have hP : Function.Injective P := by
    rintro (x | x) (y | y) h <;> simp only [P, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, h⟩ := h <;> cases hx : r x <;> simp_all
  have hid : Function.Injective fun x : κ => (x, 0) := fun x y h => (Prod.mk.inj h).1
  have key : ∀ u v : CompletedChordAlgebra R κ, glue R (fun x => (x, 0)) r (u * v) =
      glue R P (fun z => r (stackPieces z).1) (pull R Sum.getLeft? u * pull R Sum.getRight? v) :=
      fun u v => by
    conv_lhs => rw [← glue_stackPieces_mul u v]
    refine CompletedChordAlgebra.glue_glue R stackPieces_injective hid _ r hP
      (by rintro (x | x) <;> rfl) ?_ (fun z => (Bool.false_xor _).symm) _
    rintro (x | x) (y | y) hxy hlt <;> simp only [P, Sum.elim_inl, Sum.elim_inr] at hxy hlt <;>
      subst hxy <;> cases hx : r x <;>
      simp_all [stackPieces]
  have hswap : ∀ (z k : κ ⊕ κ), (fun w : κ ⊕ κ => some w.swap) z = some k ↔ k.swap = z :=
    fun z k => ⟨fun h => by rw [← Option.some.inj h, Sum.swap_swap],
      fun h => by rw [← h]; simp⟩
  have hswapb : pull R (fun w : κ ⊕ κ => some w.swap)
      (pull R Sum.getLeft? b * pull R Sum.getRight? a) =
      pull R Sum.getLeft? a * pull R Sum.getRight? b := by
    rw [map_mul, CompletedChordAlgebra.pull_pull, CompletedChordAlgebra.pull_pull]
    refine Eq.trans ?_ (CompletedChordAlgebra.commute_pull_pull_of_disjoint R
      (Sum.getRight? : κ ⊕ κ → Option κ) Sum.getLeft?
      (by rintro (x | x) <;> simp) b a).eq
    exact congrArg₂ (fun f g => pull R f b * pull R g a)
      (funext fun w => by cases w <;> rfl) (funext fun w => by cases w <;> rfl)
  rw [key a b, key b a, ← hswapb, CompletedChordAlgebra.glue_pull_of_injective hswap hP,
    show (fun z : κ ⊕ κ => r (stackPieces z.swap).1) = fun z => r (stackPieces z).1 from
      funext fun z => by cases z <;> rfl]
  let c : κ → List (κ ⊕ κ) := fun x => if r x then [.inl x, .inr x] else [.inr x, .inl x]
  refine (completedChordsToJacobi_glue_rotate hclosed hP (hP.comp fun z w h => by
      simpa using congrArg Sum.swap h) c
    (fun x => if r x then [.inr x, .inl x] else [.inl x, .inr x]) ?_ ?_ ?_ ?_ ?_ ?_ _ _).symm
  all_goals intro x
  · cases hx : r x <;> simp [c, hx]
  · intro z
    rcases z with y | y
    all_goals
      constructor
      · intro h
        cases hx : r x <;> simp [c, hx] at h <;> simp [P, h]
      · intro h
        simp only [P, Sum.elim_inl, Sum.elim_inr] at h
        subst h
        cases hx : r y <;> simp [c, hx]
  · rcases x with x | x <;> rfl
  · cases hx : r x <;> simp [c, P, hx]
  · cases hx : r x <;> simp [P, hx]
  · cases hx : r x <;> simpa [c, hx] using List.isRotated_append (l := [_]) (l' := [_])

omit [Fintype κ] in
/-- Closing some intervals first and then more gives the series closed at once. -/
theorem closeStrands_completedChordsToJacobi_of_closed {closed closed' : κ → Bool}
    (h : ∀ x, skeletonKinds closed' x = skeletonKinds closed x ∨
      (skeletonKinds closed x = SiteKind.interval ∧ skeletonKinds closed' x = SiteKind.circle))
    (a : CompletedChordAlgebra R κ) (d : ℕ) :
    TangleSpace.closeStrands R (skeletonKinds closed) (skeletonKinds closed') h
        ((completedChordsToJacobi R closed a).1 d) =
      (completedChordsToJacobi R closed' a).1 d := by
  rw [completedChordsToJacobi_apply, completedChordsToJacobi_apply]
  generalize GradedCompletion.component (ChordAlgebra.degreePart R κ) d a = w
  induction w using ChordAlgebra.induction_smul_of with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | smul_of s D => simp only [map_smul, chordsToJacobi_of, TangleSpace.closeStrands_of]

end FiniteTypeFoundations

end
