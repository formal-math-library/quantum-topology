/-
Chains through guards.
-/
import Canon.Lemmas.InfinityCat.NullSplitting

/-!
# Chains without null arrows, with guards

Let every object outside a class `Z` that receives an arrow from `Z` have a guard, a monomorphism
from an object of `Z` through which each such arrow factors, and let the arrows between objects outside `Z` which do
not factor through `Z` contain the identities and be closed under composition.  Then the chains
without a null arrow between two objects outside `Z` include into the nerve by an inner anodyne
extension.

In a chain with such an arrow either some step into an object outside `Z` is null and no guard,
where the guard is inserted, or a guard starts inside the chain, where it is deleted; the first of
these places pairs the chains.  Unlike in `InfinityCat.NullSplit.Splits`, arrows within `Z` are
arbitrary.

## Main results

* `FieldTheoryResults.DefectTriple.innerAnodyneExtensions_free_of_guards`.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite

namespace FieldTheoryResults.DefectTriple.GuardedChains

open InfinityCat InfinityCat.NullSplit InfinityCat.NerveChain InfinityCat.LevelPush

variable {E : Type u} [Category.{v} E] {m : ℕ} {Z : E → Prop}

/-- A chosen arrow to each object, which is a guard when the object is outside the class and
receives an arrow from it: a monomorphism from an object of the class through which the arrows
from the class factor. -/
structure Guards (Z : E → Prop) where
  /-- The source of the guard. -/
  obj : E → E
  /-- The guard. -/
  hom (b : E) : obj b ⟶ b
  /-- Its source is in the class. -/
  mem {a b : E} : ¬ Z b → Z a → (a ⟶ b) → Z (obj b)
  /-- It is a monomorphism. -/
  mono {a b : E} : ¬ Z b → Z a → (a ⟶ b) → Mono (hom b)
  /-- The arrows from the class factor through it. -/
  lift {a b : E} : ¬ Z b → Z a → ∀ g : a ⟶ b, ∃ k : a ⟶ obj b, k ≫ hom b = g

variable (G : Guards Z)

/-- The arrow is the guard of an object outside the class. -/
def IsGuard (f : Arrow E) : Prop :=
  ¬ Z f.right ∧ Z f.left ∧ f = Arrow.mk (G.hom f.right)

/-- The arrow is null, into an object outside the class, and is no guard. -/
def IsEvent (f : Arrow E) : Prop :=
  ¬ Z f.right ∧ IsNull Z f ∧ ¬ IsGuard G f

/-- The step from a position. -/
abbrev step (x : ComposableArrows E m) (k : Fin m) : Arrow E :=
  arr x k.castSucc k.succ k.castSucc_le_succ

/-- No guard starts inside the chain up to the position `q` and no step before it is an event. -/
def IsClean (x : ComposableArrows E m) (q : ℕ) : Prop :=
  (∀ k : Fin m, 0 < (k : ℕ) → (k : ℕ) ≤ q → ¬ IsGuard G (step x k)) ∧
    ∀ k : Fin m, (k : ℕ) < q → ¬ IsEvent G (step x k)

variable {G}

/-- The source of a guard is in the class. -/
theorem IsGuard.zero {f : Arrow E} (h : IsGuard G f) : Z f.left :=
  h.2.1

/-- The chosen arrow to the end of a null arrow outside the class is a guard. -/
theorem isGuard_of_eq {f : Arrow E} {b : E} (hb : ¬ Z b) {a : E} (ha : Z a) (g : a ⟶ b)
    (h : f = Arrow.mk (G.hom b)) : IsGuard G f := by
  subst h
  exact ⟨hb, G.mem hb ha g, rfl⟩

/-- A guard is a monomorphism. -/
theorem IsGuard.mono {f : Arrow E} (h : IsGuard G f) : Mono f.hom := by
  obtain ⟨h₁, ha, h₂⟩ := h
  have := G.mono h₁ ha f.hom
  rw [h₂]
  exact this

/-- The steps of a face before the removed position. -/
theorem step_δ_of_lt (x : ComposableArrows E (m + 1)) (i : Fin (m + 2)) (k : Fin m)
    (h : (k : ℕ) + 1 < i) :
    step ((nerve E).δ i x : ComposableArrows E m) k = step x k.castSucc :=
  (arr_δ x i k.castSucc k.succ k.castSucc_le_succ).trans <| arr_congr x
    (Fin.ext (succAbove_val_of_lt (by simp; omega)))
    (Fin.ext ((succAbove_val_of_lt (by simp; omega)).trans (by simp))) _ _

/-- The steps of a face after the removed position. -/
theorem step_δ_of_le (x : ComposableArrows E (m + 1)) (i : Fin (m + 2)) (k : Fin m)
    (h : (i : ℕ) ≤ k) :
    step ((nerve E).δ i x : ComposableArrows E m) k = step x k.succ :=
  (arr_δ x i k.castSucc k.succ k.castSucc_le_succ).trans <| arr_congr x
    (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp)))
    (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp))) _ _

/-- The step of a face over the removed position is the composite. -/
theorem step_δ_of_eq (x : ComposableArrows E (m + 1)) (i : Fin (m + 2)) (k : Fin m)
    (h : (i : ℕ) = k + 1) :
    step ((nerve E).δ i x : ComposableArrows E m) k =
      Arrow.mk (x.map (homOfLE k.castSucc.castSucc_le_succ) ≫
        x.map (homOfLE (show k.castSucc.succ ≤ k.succ.succ from
          Fin.succ_le_succ_iff.2 k.castSucc_le_succ))) := by
  rw [← arr_eq_comp]
  exact (arr_δ x i k.castSucc k.succ k.castSucc_le_succ).trans <| arr_congr x
    (Fin.ext (succAbove_val_of_lt (by simp; omega)))
    (Fin.ext ((succAbove_val_of_le (by simp; omega)).trans (by simp))) _ _

/-- A first event and a guard which starts inside are not both first. -/
theorem not_isGuard_of_isEvent {x : ComposableArrows E m} {k : Fin m}
    (hk : IsEvent G (step x k)) (hk₀ : IsClean G x k) {p : Fin m} {q : ℕ} (hp : (p : ℕ) = q + 1)
    (hq : IsClean G x q) : ¬ IsGuard G (step x p) := by
  intro hg
  rcases lt_trichotomy q (k : ℕ) with h | h | h
  · exact hk₀.1 p (by omega) (by omega) hg
  · refine hk.1 ?_
    have e : p.castSucc = k.succ := Fin.ext (by simp; omega)
    exact (congrArg (fun a ↦ Z (x.obj a)) e).mp hg.zero
  · exact hq.2 k h hk

/-- A first event is the only one. -/
theorem eq_of_isEvent {x : ComposableArrows E m} {k k' : Fin m} (hk : IsEvent G (step x k))
    (hk₀ : IsClean G x k) (hk' : IsEvent G (step x k')) (hk'₀ : IsClean G x k') : k = k' := by
  rcases lt_trichotomy (k : ℕ) k' with h | h | h
  exacts [absurd hk (hk'₀.2 k h), Fin.ext h, absurd hk' (hk₀.2 k' h)]

/-- An arrow into the source of a monomorphism is determined by the composite. -/
theorem mk_eq_of_comp {a a' b b' c c' : E} (g : a ⟶ b) (f : b ⟶ c) (g' : a' ⟶ b') (f' : b' ⟶ c')
    (hf : Arrow.mk f = Arrow.mk f') [Mono f] (h : Arrow.mk (g ≫ f) = Arrow.mk (g' ≫ f')) :
    Arrow.mk g = Arrow.mk g' := by
  obtain rfl : b = b' := congrArg Comma.left hf
  obtain rfl : c = c' := congrArg Comma.right hf
  obtain rfl : a = a' := congrArg Comma.left h
  obtain rfl := Arrow.mk_injective _ _ hf
  exact congrArg Arrow.mk ((cancel_mono f).1 (Arrow.mk_injective _ _ h))

/-- An identity does not change a composite. -/
theorem mk_comp_of_eq_id {a b c : E} (u : a ⟶ b) (f : b ⟶ c) (h : Arrow.mk u = Arrow.mk (𝟙 a)) :
    Arrow.mk (u ≫ f) = Arrow.mk f := by
  obtain rfl : b = a := congrArg Comma.right h
  rw [Arrow.mk_injective _ _ h, Category.id_comp]

variable (G)

/-- A nondegenerate chain which is not free, with a guard starting inside, before which nothing
happens. -/
structure Cell where
  /-- The dimension of the face, less one. -/
  m : ℕ
  /-- The chain. -/
  y : ComposableArrows E (m + 2)
  /-- The position before the guard. -/
  q : Fin (m + 1)
  /-- The chain is nondegenerate. -/
  nonDegenerate : (y : (nerve E) _⦋m + 2⦌) ∈ (nerve E).nonDegenerate (m + 2)
  /-- The step after the next position is a guard. -/
  guard : IsGuard G (step y q.succ)
  /-- Nothing happens before it. -/
  clean : IsClean G y q
  /-- The chain is not free. -/
  notFree : ¬ IsFree Z y

variable {G}

namespace Cell

variable (s : Cell G)

/-- The chain without the source of the guard. -/
def face : ComposableArrows E (s.m + 1) := (nerve E).δ s.q.succ.castSucc s.y

/-- The removed object is in the class. -/
theorem zero : Z (s.y.obj s.q.succ.castSucc) := s.guard.zero

/-- The step of the face at the removed position factors through the guard. -/
theorem step_face_q :
    step s.face s.q = Arrow.mk (s.y.map (homOfLE s.q.castSucc.castSucc_le_succ) ≫
      s.y.map (homOfLE s.q.succ.castSucc_le_succ)) :=
  (step_δ_of_eq s.y s.q.succ.castSucc s.q (by simp)).trans rfl

/-- The step of the face at the removed position is an event. -/
theorem isEvent_face : IsEvent G (step s.face s.q) := by
  rw [s.step_face_q]
  refine ⟨s.guard.1, ⟨_, _, _, s.zero, rfl⟩, fun hg ↦ ?_⟩
  have : Mono (s.y.map (homOfLE s.q.succ.castSucc_le_succ)) := s.guard.mono
  refine (nonDegenerate_iff _).1 s.nonDegenerate s.q.castSucc ?_
  have e : Arrow.mk (s.y.map (homOfLE s.q.castSucc.castSucc_le_succ) ≫
      s.y.map (homOfLE s.q.succ.castSucc_le_succ)) =
      Arrow.mk (𝟙 _ ≫ s.y.map (homOfLE s.q.succ.castSucc_le_succ)) := by
    rw [Category.id_comp]
    exact hg.2.2.trans s.guard.2.2.symm
  have e' : s.y.obj s.q.castSucc.castSucc = s.y.obj s.q.succ.castSucc := congrArg Comma.left e
  exact (mk_eq_of_comp _ _ _ _ rfl e).trans (congrArg (fun a ↦ Arrow.mk (𝟙 a)) e'.symm)

/-- Nothing happens in the face before the removed position. -/
theorem clean_face : IsClean G s.face s.q := by
  refine ⟨fun k hk hkq hg ↦ ?_, fun k hk he ↦ ?_⟩
  · rcases hkq.lt_or_eq with h | h
    · rw [face, step_δ_of_lt _ _ _ (by simp; omega)] at hg
      exact s.clean.1 k.castSucc hk (by simp; omega) hg
    · obtain rfl : k = s.q := Fin.ext h
      exact s.isEvent_face.2.2 hg
  · rw [face, step_δ_of_lt _ _ _ (by simp; omega)] at he
    exact s.clean.2 k.castSucc hk he

/-- The face is not free. -/
theorem not_isFree_face : ¬ IsFree Z s.face := fun h ↦ s.notFree fun a b hab ha hb hn ↦ by
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq
    (show a ≠ s.q.succ.castSucc from fun e ↦ ha (e ▸ s.zero))
  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq
    (show b ≠ s.q.succ.castSucc from fun e ↦ hb (e ▸ s.zero))
  exact h a' b' ((Fin.strictMono_succAbove _).le_iff_le.1 hab) ha hb
    ((congrArg (IsNull Z) (arr_δ s.y _ a' b' _)).mpr hn)

/-- The face is nondegenerate. -/
theorem nonDegenerate_face (hid : ∀ {a : E}, ¬ Z a → ¬ IsNull Z (Arrow.mk (𝟙 a))) :
    (s.face : (nerve E) _⦋s.m + 1⦌) ∈ (nerve E).nonDegenerate (s.m + 1) := by
  refine (nonDegenerate_iff _).2 fun k hk ↦ ?_
  change step s.face k = _ at hk
  rcases lt_trichotomy (k : ℕ) s.q with h | h | h
  · rw [face, step_δ_of_lt _ _ _ (by simp; omega)] at hk
    exact (nonDegenerate_iff _).1 s.nonDegenerate k.castSucc
      (hk.trans (congrArg (fun a ↦ Arrow.mk (𝟙 a)) (congrArg Comma.left hk).symm))
  · obtain rfl : k = s.q := Fin.ext h
    obtain ⟨h₁, h₂, -⟩ := s.isEvent_face
    rw [hk] at h₁ h₂
    exact hid h₁ h₂
  · rw [face, step_δ_of_le _ _ _ (by simp; omega)] at hk
    exact (nonDegenerate_iff _).1 s.nonDegenerate k.succ
      (hk.trans (congrArg (fun a ↦ Arrow.mk (𝟙 a)) (congrArg Comma.left hk).symm))

/-- Cells with the same chain are equal. -/
theorem eq_of_y {s s' : Cell G}
    (h : (S.mk (s.y : (nerve E) _⦋s.m + 2⦌) : (nerve E).S) =
      S.mk (s'.y : (nerve E) _⦋s'.m + 2⦌)) : s = s' := by
  obtain ⟨m, y, q, hd, hg, hc, hf⟩ := s
  obtain ⟨m', y', q', hd', hg', hc', hf'⟩ := s'
  obtain rfl : m = m' := by simpa using S.dim_eq_of_eq h
  obtain rfl : y = y' := (S.ext_iff _ _).1 h
  obtain rfl : q = q' := Fin.ext (by
    rcases lt_trichotomy (q : ℕ) q' with h | h | h
    · exact absurd hg (hc'.1 _ (by simp) (by simp; omega))
    · exact h
    · exact absurd hg' (hc.1 _ (by simp) (by simp; omega)))
  rfl

/-- Cells with the same face are equal. -/
theorem eq_of_face {s s' : Cell G}
    (h : (S.mk (s.face : (nerve E) _⦋s.m + 1⦌) : (nerve E).S) =
      S.mk (s'.face : (nerve E) _⦋s'.m + 1⦌)) : s = s' := by
  obtain ⟨m, y, q, hd, hg, hc, hn⟩ := s
  obtain ⟨m', y', q', hd', hg', hc', hn'⟩ := s'
  obtain rfl : m = m' := by simpa using S.dim_eq_of_eq h
  let s : Cell G := ⟨m, y, q, hd, hg, hc, hn⟩
  let s' : Cell G := ⟨m, y', q', hd', hg', hc', hn'⟩
  have hf : s.face = s'.face := (S.ext_iff _ _).1 h
  obtain rfl : q = q' := eq_of_isEvent s.isEvent_face s.clean_face
    (hf ▸ s'.isEvent_face) (hf ▸ s'.clean_face)
  suffices y = y' by subst this; rfl
  have key := (s.step_face_q.symm.trans (congrArg (fun x ↦ step x q) hf)).trans s'.step_face_q
  have hb : y.obj q.succ.succ = y'.obj q.succ.succ := congrArg Comma.right key
  have h₂ : step y q.succ = step y' q.succ :=
    (hg.2.2.trans (congrArg (fun b ↦ Arrow.mk (G.hom b)) hb)).trans hg'.2.2.symm
  have : Mono (y.map (homOfLE q.succ.castSucc_le_succ)) := hg.mono
  exact eq_of_face_eq q hf (mk_eq_of_comp _ _ _ _ h₂ key) h₂

/-- A cell is no face of a cell. -/
theorem y_ne_face (s s' : Cell G) :
    (S.mk (s.y : (nerve E) _⦋s.m + 2⦌) : (nerve E).S) ≠
      S.mk (s'.face : (nerve E) _⦋s'.m + 1⦌) := by
  obtain ⟨m, y, q, hd, hg, hc, hn⟩ := s
  intro h
  obtain ⟨m', y', q', hd', hg', hc', hn'⟩ := s'
  obtain rfl : m' = m + 1 := by simpa using (S.dim_eq_of_eq h).symm
  let s' : Cell G := ⟨m + 1, y', q', hd', hg', hc', hn'⟩
  obtain rfl : y = s'.face := (S.ext_iff _ _).1 h
  exact not_isGuard_of_isEvent s'.isEvent_face s'.clean_face (by simp) hc hg

end Cell

/-- A chain without guards starting inside and without events is free. -/
theorem isFree_of_clean (hid : ∀ {a : E}, ¬ Z a → ¬ IsNull Z (Arrow.mk (𝟙 a)))
    (hcomp : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c), ¬ Z a → ¬ Z b → ¬ Z c →
      ¬ IsNull Z (Arrow.mk f) → ¬ IsNull Z (Arrow.mk g) → ¬ IsNull Z (Arrow.mk (f ≫ g)))
    (x : ComposableArrows E m) (h₀ : ∀ k : Fin m, 0 < (k : ℕ) → ¬ IsGuard G (step x k))
    (h₁ : ∀ k, ¬ IsEvent G (step x k)) : IsFree Z x := by
  intro a b h ha hb
  obtain ⟨d, hd⟩ : ∃ d, (b : ℕ) = a + d := ⟨b - a, by omega⟩
  induction d generalizing b with
  | zero =>
    obtain rfl : b = a := Fin.ext (by omega)
    rw [arr_self]
    exact hid ha
  | succ d ih =>
    obtain ⟨k, hk⟩ : ∃ k : Fin m, (k : ℕ) = a + d := ⟨⟨a + d, by omega⟩, rfl⟩
    obtain rfl : b = k.succ := Fin.ext (by simp; omega)
    have hak : a ≤ k.castSucc := Fin.le_def.2 (by simp; omega)
    have hc : ¬ Z (x.obj k.castSucc) := fun hz ↦ by
      by_cases hg : IsGuard G (step x k)
      · refine h₀ k (Nat.pos_of_ne_zero fun e ↦ ha ?_) hg
        rwa [show a = k.castSucc from Fin.ext (by simp; omega)]
      · exact h₁ k ⟨hb, ⟨_, 𝟙 _, x.map (homOfLE k.castSucc_le_succ), hz, Category.id_comp _⟩, hg⟩
    rw [arr_eq_comp x hak k.castSucc_le_succ]
    refine hcomp _ _ ha hc hb (ih k.castSucc hak hc (by simpa using hk)) fun hn ↦ ?_
    exact h₁ k ⟨hb, hn, fun hg ↦ hc hg.zero⟩

/-- A chain with a first event, not free, is the face of a cell. -/
theorem exists_cell_of_isEvent {x : ComposableArrows E (m + 1)}
    (hxd : (x : (nerve E) _⦋m + 1⦌) ∈ (nerve E).nonDegenerate (m + 1)) (hx : ¬ IsFree Z x)
    {k : Fin (m + 1)} (hk : IsEvent G (step x k)) (hk₀ : IsClean G x k) :
    ∃ s : Cell G, (S.mk (x : (nerve E) _⦋m + 1⦌) : (nerve E).S) =
      S.mk (s.face : (nerve E) _⦋s.m + 1⦌) := by
  obtain ⟨hb, hnull, hng⟩ := hk
  change ¬ Z (x.obj k.succ) at hb
  obtain ⟨z₀, -, g₀, hz₀, -⟩ := id hnull
  obtain ⟨u, hu⟩ : ∃ u : x.obj k.castSucc ⟶ G.obj (x.obj k.succ),
      u ≫ G.hom _ = x.map (homOfLE k.castSucc_le_succ) := by
    obtain ⟨z, g, h, hz, hgh⟩ := hnull
    obtain ⟨l, hl⟩ := G.lift hb hz h
    exact ⟨g ≫ l, (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hl).trans hgh)⟩
  obtain ⟨y, hy, hy₁, hy₂⟩ := exists_insert x k u (G.hom _) hu
  have hy' : step y k.castSucc = Arrow.mk u := hy₁
  have hy'' : step y k.succ = Arrow.mk (G.hom (x.obj k.succ)) := hy₂
  have hr : y.obj k.succ.succ = x.obj k.succ := congrArg Comma.right hy''
  have hguard : IsGuard G (step y k.succ) := isGuard_of_eq hb hz₀ g₀ hy''
  have hlt : ∀ p : Fin (m + 2), (p : ℕ) < k →
      ∃ p' : Fin (m + 1), (p' : ℕ) = p ∧ step y p = step x p' := fun p hp ↦ by
    refine ⟨⟨p, by omega⟩, rfl, ?_⟩
    rw [← hy, step_δ_of_lt _ _ _ (by simp; omega)]
    rfl
  refine ⟨⟨m, y, k, (nonDegenerate_iff _).2 fun p e ↦ ?_, hguard,
    ⟨fun p hp hpk hg ↦ ?_, fun p hp he ↦ ?_⟩, fun hf ↦ ?_⟩,
    congrArg (fun w : (nerve E) _⦋m + 1⦌ ↦ (S.mk w : (nerve E).S)) hy.symm⟩
  · change step y p = _ at e
    rcases lt_trichotomy (p : ℕ) k with h' | h' | h'
    · obtain ⟨p', -, hp⟩ := hlt p h'
      exact (nonDegenerate_iff _).1 hxd p' ((hp.symm.trans e).trans
        (congrArg (fun a ↦ Arrow.mk (𝟙 a)) (congrArg Comma.left (hp.symm.trans e)).symm))
    · obtain rfl : p = k.castSucc := Fin.ext h'
      refine hng (isGuard_of_eq hb hz₀ g₀ ?_)
      have e₀ := (hy'.symm.trans e).trans
        (congrArg (fun a ↦ Arrow.mk (𝟙 a)) (congrArg Comma.left (hy'.symm.trans e)).symm)
      exact (congrArg Arrow.mk hu).symm.trans (mk_comp_of_eq_id u _ e₀)
    · rcases Nat.lt_or_ge (k + 1) p with h'' | h''
      · obtain ⟨p', rfl⟩ := Fin.eq_succ_of_ne_zero (i := p) (fun e ↦ by simp [e] at h')
        have hp : step y p'.succ = step x p' := by
          rw [← hy, step_δ_of_le _ _ _ (by simp at h'' ⊢; omega)]
        exact (nonDegenerate_iff _).1 hxd p' ((hp.symm.trans e).trans
          (congrArg (fun a ↦ Arrow.mk (𝟙 a)) (congrArg Comma.left (hp.symm.trans e)).symm))
      · obtain rfl : p = k.succ := Fin.ext (by simp; omega)
        refine hguard.1 ?_
        have he := (congrArg Comma.right e).trans (congrArg Comma.left e).symm
        exact (congrArg Z he.symm).mp hguard.zero
  · rcases hpk.lt_or_eq with h' | h'
    · obtain ⟨p', hp', e⟩ := hlt p h'
      exact hk₀.1 p' (by omega) (by omega) (e ▸ hg)
    · obtain rfl : p = k.castSucc := Fin.ext h'
      exact hg.1 hguard.zero
  · obtain ⟨p', hp', e⟩ := hlt p hp
    exact hk₀.2 p' (by omega) (e ▸ he)
  · exact hx (hy ▸ (free Z).map (SimplexCategory.δ k.succ.castSucc).op hf)

/-- A chain which is not free is a cell or the face of one. -/
theorem exists_cell (hid : ∀ {a : E}, ¬ Z a → ¬ IsNull Z (Arrow.mk (𝟙 a)))
    (hcomp : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c), ¬ Z a → ¬ Z b → ¬ Z c →
      ¬ IsNull Z (Arrow.mk f) → ¬ IsNull Z (Arrow.mk g) → ¬ IsNull Z (Arrow.mk (f ≫ g)))
    (x : ComposableArrows E m) (hxd : (x : (nerve E) _⦋m⦌) ∈ (nerve E).nonDegenerate m)
    (hx : ¬ IsFree Z x) :
    ∃ s : Cell G, (S.mk (x : (nerve E) _⦋m⦌) : (nerve E).S) =
        S.mk (s.y : (nerve E) _⦋s.m + 2⦌) ∨
      (S.mk (x : (nerve E) _⦋m⦌) : (nerve E).S) = S.mk (s.face : (nerve E) _⦋s.m + 1⦌) := by
  classical
  let P : ℕ → Prop := fun q ↦ (∃ k : Fin m, (k : ℕ) = q ∧ IsEvent G (step x k)) ∨
    ∃ p : Fin m, (p : ℕ) = q + 1 ∧ IsGuard G (step x p)
  have hP : ∃ q, P q := by
    by_contra h
    rw [not_exists] at h
    exact hx (isFree_of_clean hid hcomp x (fun k hk hg ↦ h (k - 1) (Or.inr ⟨k, by omega, hg⟩))
      fun k hk ↦ h k (Or.inl ⟨k, rfl, hk⟩))
  have hclean : IsClean G x (Nat.find hP) :=
    ⟨fun k hk hkq hg ↦ Nat.find_min hP (m := k - 1) (by omega) (Or.inr ⟨k, by omega, hg⟩),
      fun k hk h ↦ Nat.find_min hP hk (Or.inl ⟨k, rfl, h⟩)⟩
  rcases Nat.find_spec hP with ⟨k, hk, hev⟩ | ⟨p, hp, hg⟩
  · obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by have := k.isLt; omega⟩
    rw [← hk] at hclean
    obtain ⟨s, hs⟩ := exists_cell_of_isEvent hxd hx hev hclean
    exact ⟨s, Or.inr hs⟩
  · obtain ⟨m, rfl⟩ : ∃ l, m = l + 2 := ⟨m - 2, by omega⟩
    refine ⟨⟨m, x, ⟨Nat.find hP, by omega⟩, hxd, ?_, hclean, hx⟩, Or.inl rfl⟩
    rwa [show (⟨Nat.find hP, by omega⟩ : Fin (m + 1)).succ = p from Fin.ext (by simp [hp])]

variable (G)

/-- The cells and their faces pair the chains which are not free. -/
def pairingCore (hid : ∀ {a : E}, ¬ Z a → ¬ IsNull Z (Arrow.mk (𝟙 a)))
    (hcomp : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c), ¬ Z a → ¬ Z b → ¬ Z c →
      ¬ IsNull Z (Arrow.mk f) → ¬ IsNull Z (Arrow.mk g) → ¬ IsNull Z (Arrow.mk (f ≫ g))) :
    (free Z).PairingCore where
  ι := Cell G
  dim s := s.m + 1
  simplex s := s.y
  index s := s.q.succ.castSucc
  nonDegenerate₁ s := s.nonDegenerate
  nonDegenerate₂ s := s.nonDegenerate_face hid
  notMem₁ s := s.notFree
  notMem₂ s := s.not_isFree_face
  injective_type₁' h := Cell.eq_of_y h
  injective_type₂' h := Cell.eq_of_face h
  type₁_ne_type₂' s t := Cell.y_ne_face s t
  surjective' x := exists_cell hid hcomp x.simplex x.nonDegenerate x.notMem

variable {G}

/-- The distinguished face of a cell occurs once among its faces. -/
theorem Cell.eq_index (s : Cell G) (i : Fin (s.m + 3))
    (hi : (nerve E).δ i s.y = (s.face : (nerve E) _⦋s.m + 1⦌)) : i = s.q.succ.castSucc := by
  obtain ⟨h₁, -, h₃⟩ := s.isEvent_face
  have he : step ((nerve E).δ i s.y : ComposableArrows E (s.m + 1)) s.q = step s.face s.q :=
    congrArg (fun x : ComposableArrows E (s.m + 1) ↦ step x s.q) hi
  rcases lt_trichotomy (i : ℕ) (s.q + 1) with h | h | h
  · rw [step_δ_of_le _ _ _ (by omega)] at he
    exact absurd (he ▸ s.guard) h₃
  · exact Fin.ext (by simpa using h)
  · rw [step_δ_of_lt _ _ _ h] at he
    refine absurd ?_ h₁
    rw [← he]
    exact s.zero

/-- At a face whose removed object is in the class the first event is later. -/
theorem Cell.lt_of_isEvent_δ (s : Cell G) (i : Fin (s.m + 3)) (hi : i ≠ s.q.succ.castSucc)
    (hz : Z (s.y.obj i)) {k : Fin (s.m + 1)}
    (hk : IsEvent G (step ((nerve E).δ i s.y : ComposableArrows E (s.m + 1)) k)) :
    (s.q : ℕ) < k := by
  have hne : (i : ℕ) ≠ s.q + 1 := fun e ↦ hi (Fin.ext (by simpa using e))
  have hne' : (i : ℕ) ≠ s.q + 2 := fun e ↦ s.guard.1
    ((congrArg (fun a ↦ Z (s.y.obj a)) (Fin.ext (by simpa using e))).mp hz)
  by_contra hle
  -- a step of the chain up to the guard is no event
  have hno : ∀ p : Fin (s.m + 2), (p : ℕ) ≤ s.q + 1 → ¬ IsEvent G (step s.y p) := fun p hp he ↦ by
    rcases lt_trichotomy (p : ℕ) s.q with h | h | h
    · exact s.clean.2 p h he
    · obtain rfl : p = s.q.castSucc := Fin.ext h
      exact he.1 s.zero
    · obtain rfl : p = s.q.succ := Fin.ext (by simp; omega)
      exact he.2.2 s.guard
  rcases lt_trichotomy (i : ℕ) (k + 1) with h | h | h
  · rw [step_δ_of_le _ _ _ (by omega)] at hk
    exact hno _ (by simp; omega) hk
  · have hiq : (i : ℕ) ≤ s.q := by omega
    rw [step_δ_of_eq _ _ _ h] at hk
    obtain rfl : i = k.succ.castSucc := Fin.ext (by simpa using h)
    refine hno k.succ (by simp; omega) ⟨hk.1, ⟨_, 𝟙 _, _, hz, Category.id_comp _⟩, fun hg ↦ ?_⟩
    exact s.clean.1 k.succ (by simp) (by simpa using hiq) hg
  · rw [step_δ_of_lt _ _ _ h] at hk
    exact hno _ (by simp; omega) hk

/-- The pairing is proper. -/
theorem isProper_pairingCore (hid : ∀ {a : E}, ¬ Z a → ¬ IsNull Z (Arrow.mk (𝟙 a)))
    (hcomp : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c), ¬ Z a → ¬ Z b → ¬ Z c →
      ¬ IsNull Z (Arrow.mk f) → ¬ IsNull Z (Arrow.mk g) → ¬ IsNull Z (Arrow.mk (f ≫ g))) :
    (pairingCore G hid hcomp).IsProper where
  isUniquelyCodimOneFace s :=
    (S.IsUniquelyCodimOneFace.iff _ _).2 ⟨_, rfl, fun i hi ↦ s.eq_index i hi⟩

/-- The pairing is regular: an ancestor has fewer objects outside the class, or as many and a
later place. -/
theorem isRegular_pairingCore (hid : ∀ {a : E}, ¬ Z a → ¬ IsNull Z (Arrow.mk (𝟙 a)))
    (hcomp : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c), ¬ Z a → ¬ Z b → ¬ Z c →
      ¬ IsNull Z (Arrow.mk f) → ¬ IsNull Z (Arrow.mk g) → ¬ IsNull Z (Arrow.mk (f ≫ g))) :
    (pairingCore G hid hcomp).IsRegular := by
  have := isProper_pairingCore (G := G) hid hcomp
  refine SSet.Subcomplex.PairingCore.WeakRankFunction.isRegular
    (α := ℕ ×ₗ ℕ) ⟨fun s ↦ toLex (weight Z s.y, s.m + 1 - s.q), ?_⟩
  intro s s' ⟨hne, hlt⟩ hdim
  obtain ⟨m, y, q, hd, hg, hc, hn⟩ := s
  obtain ⟨m', y', q', hd', hg', hc', hn'⟩ := s'
  obtain rfl : m = m' := by simpa [pairingCore] using hdim
  let s : Cell G := ⟨m, y, q, hd, hg, hc, hn⟩
  let s' : Cell G := ⟨m, y', q', hd', hg', hc', hn'⟩
  obtain ⟨f, hf, hfx⟩ := (SSet.N.le_iff_exists_mono
    (x := ((pairingCore G hid hcomp).type₂ s).toN)
    (y := ((pairingCore G hid hcomp).type₁ s').toN)).1 hlt.le
  obtain ⟨i, rfl⟩ := @SimplexCategory.eq_δ_of_mono (m + 1) f hf
  have hfx' : (nerve E).δ i y' = (s.face : (nerve E) _⦋m + 1⦌) := hfx
  have hiq : i ≠ q'.succ.castSucc := fun e ↦ hne (Cell.eq_of_face (s' := s')
    (congrArg (fun z : (nerve E) _⦋m + 1⦌ ↦ (S.mk z : (nerve E).S))
      (hfx'.symm.trans (congrArg (fun a ↦ (nerve E).δ a y') e))))
  rw [Prod.Lex.toLex_lt_toLex, weight_eq y q.succ.castSucc, weight_eq y' i,
    if_pos (show Z (y.obj q.succ.castSucc) from hg.zero), Nat.zero_add]
  rw [show ((nerve E).δ i y' : ComposableArrows E (m + 1)) =
    (nerve E).δ q.succ.castSucc y from hfx']
  split_ifs with hzi
  · have h : (q' : ℕ) < q := s'.lt_of_isEvent_δ i hiq hzi (k := q)
      ((congrArg (fun x : ComposableArrows E (m + 1) ↦ IsEvent G (step x q)) hfx').mpr
        s.isEvent_face)
    right
    exact ⟨(Nat.zero_add _).symm, show m + 1 - (q : ℕ) < m + 1 - q' by omega⟩
  · left
    omega

end GuardedChains

open InfinityCat GuardedChains in
/-- **Chains without null arrows, with guards.**  If each object outside `Z` which receives an
arrow from `Z` has a guard and the
arrows which are not null between objects outside `Z` contain the identities and are closed under
composition, the chains without a null arrow between objects outside `Z` include into the nerve
by an inner anodyne extension. -/
theorem innerAnodyneExtensions_free_of_guards {E : Type u} [Category.{v} E] {Z : E → Prop}
    (hguard : ∀ {a b : E}, Z a → ¬ Z b → (a ⟶ b) → ∃ (z : E) (f : z ⟶ b), Z z ∧ Mono f ∧
      ∀ {a : E}, Z a → ∀ g : a ⟶ b, ∃ k : a ⟶ z, k ≫ f = g)
    (hid : ∀ {a : E}, ¬ Z a → ¬ NullSplit.IsNull Z (Arrow.mk (𝟙 a)))
    (hcomp : ∀ {a b c : E} (f : a ⟶ b) (g : b ⟶ c), ¬ Z a → ¬ Z b → ¬ Z c →
      ¬ NullSplit.IsNull Z (Arrow.mk f) → ¬ NullSplit.IsNull Z (Arrow.mk g) →
        ¬ NullSplit.IsNull Z (Arrow.mk (f ≫ g))) :
    innerAnodyneExtensions (NullSplit.free Z).ι := by
  classical
  have hall : ∀ b, ∃ p : (z : E) × (z ⟶ b), ∀ {a : E}, ¬ Z b → Z a → (a ⟶ b) → Z p.1 ∧ Mono p.2 ∧
      ∀ {a : E}, Z a → ∀ g : a ⟶ b, ∃ k : a ⟶ p.1, k ≫ p.2 = g := fun b ↦ by
    by_cases h : ¬ Z b ∧ ∃ a, Z a ∧ Nonempty (a ⟶ b)
    · obtain ⟨hb, a, ha, ⟨g⟩⟩ := h
      obtain ⟨z, f, hf⟩ := hguard ha hb g
      exact ⟨⟨z, f⟩, fun _ _ _ ↦ hf⟩
    · exact ⟨⟨b, 𝟙 b⟩, fun hb ha g ↦ absurd ⟨hb, _, ha, ⟨g⟩⟩ h⟩
  choose p hp using hall
  let G : Guards Z :=
    { obj := fun b ↦ (p b).1
      hom := fun b ↦ (p b).2
      mem := fun h ha g ↦ (hp _ h ha g).1
      mono := fun h ha g ↦ (hp _ h ha g).2.1
      lift := fun h ha g ↦ (hp _ h ha g).2.2 ha g }
  have := isRegular_pairingCore (G := G) hid hcomp
  have : (pairingCore G hid hcomp).IsInner :=
    { ne_zero := fun s h ↦ by
        have := congrArg Fin.val h
        simp [pairingCore] at this
      ne_last := fun _ ↦ Fin.castSucc_ne_last _ }
  exact (pairingCore G hid hcomp).pairing.innerAnodyneExtensions

end FieldTheoryResults.DefectTriple
