import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareCalculus

/-!
# Gluing up to paths

A weak calculus of squares is a calculus of squares in which chains are glued only up to a class
of invertible arrows, the paths: two chains whose faces on the common face of a cover are joined
by a path have a common extension up to paths.  This is what the Segal condition gives.

## Main definitions

* `HigherCat.PointedMorita.WeakCalculus`: the structure.
* `HigherCat.PointedMorita.SquareData.Commutes`: commutative squares of arrows.
* `HigherCat.PointedMorita.WeakCalculus.symmPath`: the inverse of a path.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

/-- Categories of vertical arrows with gluing up to paths. -/
structure WeakCalculus : Type (u + 1) extends SquareData.{u} where
  /-- The paths. -/
  IsPath {n : ℕ} : Mor n → Prop
  isPath_one {n : ℕ} (x : Ob n) : IsPath (one x)
  isPath_comp {n : ℕ} {f g : Mor n} (h : tgt f = src g) :
    IsPath f → IsPath g → IsPath (comp f g h)
  exists_symm {n : ℕ} {f : Mor n} : IsPath f →
    ∃ (g : Mor n) (h : tgt f = src g) (h' : tgt g = src f),
      IsPath g ∧ comp f g h = one (src f) ∧ comp g f h' = one (tgt f)
  isPath_resM {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) {f : Mor n} : IsPath f → IsPath (resM θ f)
  isPath_tenM {n : ℕ} {f g : Mor n} : IsPath f → IsPath g → IsPath (tenM f g)
  /-- Chains joined by a path on the common face have a common extension up to paths. -/
  exists_glue {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌} :
    IsCover θ φ γ δ → ∀ (x : Ob a) (y : Ob b) (f : Mor c),
      IsPath f → src f = res γ x → tgt f = res δ y →
      ∃ (z : Ob n) (i : Mor a) (j : Mor b), IsPath i ∧ IsPath j ∧ src i = res θ z ∧ tgt i = x ∧
        src j = res φ z ∧ tgt j = y ∧
        ∃ h : tgt (resM γ i) = src f, comp (resM γ i) f h = resM δ j
  /-- Arrows between the faces of two chains which agree on the common face are the faces of an
  arrow. -/
  exists_lift {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌} :
    IsCover θ φ γ δ → ∀ (x y : Ob n) (f : Mor a) (g : Mor b),
      src f = res θ x → tgt f = res θ y → src g = res φ x → tgt g = res φ y →
      resM γ f = resM δ g →
      ∃ w : Mor n, src w = x ∧ tgt w = y ∧ resM θ w = f ∧ resM φ w = g
  /-- An arrow with invertible faces is invertible. -/
  isIso_of_cover {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌}
    {δ : ⦋c⦌ ⟶ ⦋b⦌} : IsCover θ φ γ δ → ∀ w : Mor n, toSquareData.IsIso (resM θ w) →
      toSquareData.IsIso (resM φ w) → toSquareData.IsIso w
  /-- Endomorphisms of a degenerate edge with identity first sides and the second side of the
  first invertible: the first is invertible when the composite is. -/
  isIso_of_globular (x : Ob 0) (f g : Mor 1) (h : tgt f = src g) :
    src f = res (vtx ![0, 0]) x → tgt f = res (vtx ![0, 0]) x →
    tgt g = res (vtx ![0, 0]) x →
    resM (vtx ![0]) f = one x → resM (vtx ![0]) g = one x →
    toSquareData.IsIso (resM (vtx ![1]) f) →
    toSquareData.IsIso (comp f g h) → toSquareData.IsIso f

namespace SquareData

variable (C : SquareData.{u}) {m n : ℕ}

/-- The composite of `p` and `a` is that of `b` and `q`. -/
def Commutes (p a b q : C.Mor n) : Prop :=
  ∃ (h : C.tgt p = C.src a) (k : C.tgt b = C.src q), C.comp p a h = C.comp b q k

variable {C}

/-- Commutative squares stack along composition. -/
theorem Commutes.comp {p a b q a' b' r : C.Mor n} (h₁ : C.Commutes p a b q)
    (h₂ : C.Commutes q a' b' r) (ha : C.tgt a = C.src a') (hb : C.tgt b = C.src b') :
    C.Commutes p (C.comp a a' ha) (C.comp b b' hb) r := by
  obtain ⟨h, k, e⟩ := h₁
  obtain ⟨h', k', e'⟩ := h₂
  refine ⟨h.trans (C.src_comp a a' ha).symm, (C.tgt_comp b b' hb).trans k', ?_⟩
  rw [← C.assoc p a a' h ha, C.assoc b b' r hb k', C.comp_congr e rfl, C.assoc b q a' k h',
    C.comp_congr rfl e']

/-- Commutative squares paste side by side. -/
theorem Commutes.paste {p a b q p' c q' : C.Mor n} (h₁ : C.Commutes p a b q)
    (h₂ : C.Commutes p' c a q') (hp : C.tgt p = C.src p') (hq : C.tgt q = C.src q') :
    C.Commutes (C.comp p p' hp) c b (C.comp q q' hq) := by
  obtain ⟨h, k, e⟩ := h₁
  obtain ⟨h', k', e'⟩ := h₂
  refine ⟨(C.tgt_comp p p' hp).trans h', k.trans (C.src_comp q q' hq).symm, ?_⟩
  rw [C.assoc p p' c hp h', ← C.assoc b q q' k hq, C.comp_congr rfl e', ← C.assoc p a q' h k',
    C.comp_congr e rfl]

/-- Restrictions of commutative squares commute. -/
theorem Commutes.resM (θ : ⦋m⦌ ⟶ ⦋n⦌) {p a b q : C.Mor n} (h₁ : C.Commutes p a b q) :
    C.Commutes (C.resM θ p) (C.resM θ a) (C.resM θ b) (C.resM θ q) := by
  obtain ⟨h, k, e⟩ := h₁
  exact ⟨by rw [C.tgt_resM, C.src_resM, h], by rw [C.tgt_resM, C.src_resM, k],
    (C.resM_comp θ p a h).symm.trans ((congrArg _ e).trans (C.resM_comp θ b q k))⟩

/-- Tensor products of commutative squares commute. -/
theorem Commutes.tenM {p a b q p' a' b' q' : C.Mor n} (h₁ : C.Commutes p a b q)
    (h₂ : C.Commutes p' a' b' q') :
    C.Commutes (C.tenM p p') (C.tenM a a') (C.tenM b b') (C.tenM q q') := by
  obtain ⟨h, k, e⟩ := h₁
  obtain ⟨h', k', e'⟩ := h₂
  exact ⟨by rw [C.tgt_tenM, C.src_tenM, h, h'], by rw [C.tgt_tenM, C.src_tenM, k, k'],
    (C.tenM_comp p a p' a' h h').symm.trans ((congrArg₂ C.tenM e e').trans
      (C.tenM_comp b q b' q' k k'))⟩

/-- An arrow between identities commutes with itself. -/
theorem commutes_one {a : C.Mor n} {x y : C.Ob n} (hx : C.src a = x) (hy : C.tgt a = y) :
    C.Commutes (C.one x) a a (C.one y) :=
  ⟨(C.tgt_one x).trans hx.symm, hy.trans (C.src_one y).symm,
    (C.one_comp' _).trans (C.comp_one' _).symm⟩

/-- An identity beside an arrow. -/
theorem commutes_one_self {p : C.Mor n} {x y : C.Ob n} (hx : C.src p = x) (hy : C.tgt p = y) :
    C.Commutes p (C.one y) (C.one x) p :=
  ⟨hy.trans (C.src_one y).symm, (C.tgt_one x).trans hx.symm,
    (C.comp_one' _).trans (C.one_comp' _).symm⟩

end SquareData

namespace WeakCalculus

variable (E : WeakCalculus.{u}) {n : ℕ}

/-- The inverse of a path. -/
noncomputable def symmPath {f : E.Mor n} (hf : E.IsPath f) : E.Mor n :=
  (E.exists_symm hf).choose

variable {E}

/-- The defining properties of the inverse of a path. -/
theorem symmPath_spec {f : E.Mor n} (hf : E.IsPath f) :
    ∃ (h : E.tgt f = E.src (E.symmPath hf)) (h' : E.tgt (E.symmPath hf) = E.src f),
      E.IsPath (E.symmPath hf) ∧ E.comp f (E.symmPath hf) h = E.one (E.src f) ∧
        E.comp (E.symmPath hf) f h' = E.one (E.tgt f) :=
  (E.exists_symm hf).choose_spec

/-- The source of the inverse of a path. -/
theorem src_symmPath {f : E.Mor n} (hf : E.IsPath f) : E.src (E.symmPath hf) = E.tgt f :=
  (symmPath_spec hf).choose.symm

/-- The target of the inverse of a path. -/
theorem tgt_symmPath {f : E.Mor n} (hf : E.IsPath f) : E.tgt (E.symmPath hf) = E.src f :=
  (symmPath_spec hf).choose_spec.choose

/-- The inverse of a path is a path. -/
theorem isPath_symmPath {f : E.Mor n} (hf : E.IsPath f) : E.IsPath (E.symmPath hf) :=
  (symmPath_spec hf).choose_spec.choose_spec.1

/-- A path followed by its inverse. -/
theorem comp_symmPath {f : E.Mor n} (hf : E.IsPath f) (h : E.tgt f = E.src (E.symmPath hf)) :
    E.comp f (E.symmPath hf) h = E.one (E.src f) :=
  (symmPath_spec hf).choose_spec.choose_spec.2.1

/-- The inverse of a path followed by the path. -/
theorem symmPath_comp {f : E.Mor n} (hf : E.IsPath f) (h : E.tgt (E.symmPath hf) = E.src f) :
    E.comp (E.symmPath hf) f h = E.one (E.tgt f) :=
  (symmPath_spec hf).choose_spec.choose_spec.2.2

/-- A path is invertible. -/
theorem isIso_of_isPath {f : E.Mor n} (hf : E.IsPath f) : E.IsIso f :=
  ⟨E.symmPath hf, (symmPath_spec hf).choose, tgt_symmPath hf, comp_symmPath hf _,
    symmPath_comp hf _⟩

/-- A path can be cancelled before arrows. -/
theorem cancel_left {p a a' : E.Mor n} (hp : E.IsPath p) {h : E.tgt p = E.src a}
    {h' : E.tgt p = E.src a'} (e : E.comp p a h = E.comp p a' h') : a = a' := by
  have key : ∀ (b : E.Mor n) (k : E.tgt p = E.src b),
      E.comp (E.symmPath hp) (E.comp p b k)
        ((tgt_symmPath hp).trans (E.src_comp p b k).symm) = b := fun b k => by
    rw [← E.assoc _ p b (tgt_symmPath hp) k, E.comp_congr (symmPath_comp hp _) rfl, E.one_comp']
  exact (key a h).symm.trans ((E.comp_congr rfl e _).trans (key a' h'))

/-- A path can be cancelled after arrows. -/
theorem cancel_right {b b' q : E.Mor n} (hq : E.IsPath q) {h : E.tgt b = E.src q}
    {h' : E.tgt b' = E.src q} (e : E.comp b q h = E.comp b' q h') : b = b' := by
  have key : ∀ (c : E.Mor n) (k : E.tgt c = E.src q),
      E.comp (E.comp c q k) (E.symmPath hq)
        ((E.tgt_comp c q k).trans (src_symmPath hq).symm) = c := fun c k => by
    rw [E.assoc c q _ k (src_symmPath hq).symm, E.comp_congr rfl (comp_symmPath hq _),
      E.comp_one']
  exact (key b h).symm.trans ((E.comp_congr e rfl _).trans (key b' h'))

/-- The conjugate of an arrow by two paths completes a commutative square, uniquely. -/
theorem existsUnique_commutes {p b q : E.Mor n} (hp : E.IsPath p) (hs : E.src p = E.src b)
    (hq : E.tgt b = E.src q) : ∃! a, E.Commutes p a b q := by
  have k : E.tgt (E.symmPath hp) = E.src (E.comp b q hq) := by
    rw [tgt_symmPath hp, E.src_comp, hs]
  refine ⟨E.comp (E.symmPath hp) (E.comp b q hq) k,
    ⟨(src_symmPath hp).symm.trans (E.src_comp _ _ k).symm, hq, ?_⟩, fun a ⟨h, k', e⟩ => ?_⟩
  · rw [← E.assoc p _ _ (src_symmPath hp).symm k, E.comp_congr (comp_symmPath hp _) rfl,
      E.one_comp']
  · refine cancel_left hp (h' := (src_symmPath hp).symm.trans (E.src_comp _ _ k).symm)
      (e.trans ?_)
    rw [← E.assoc p _ _ (src_symmPath hp).symm k, E.comp_congr (comp_symmPath hp _) rfl,
      E.one_comp']

/-- An arrow followed by paths completes a commutative square on the other side. -/
theorem exists_commutes {p a q : E.Mor n} (hq : E.IsPath q) (h : E.tgt p = E.src a)
    (h' : E.tgt a = E.tgt q) :
    ∃ b, E.src b = E.src p ∧ E.tgt b = E.src q ∧ E.Commutes p a b q := by
  have k : E.tgt (E.comp p a h) = E.src (E.symmPath hq) := by
    rw [E.tgt_comp, src_symmPath, h']
  have k' : E.tgt (E.comp (E.comp p a h) (E.symmPath hq) k) = E.src q := by
    rw [E.tgt_comp, tgt_symmPath]
  refine ⟨_, by rw [E.src_comp, E.src_comp], k', h, k', ?_⟩
  rw [E.assoc _ _ _ k (tgt_symmPath _), E.comp_congr rfl (symmPath_comp _ _), E.comp_one']

/-- The left side of a commutative square is determined by the others. -/
theorem commutes_unique_right {p a a' b q : E.Mor n} (hp : E.IsPath p)
    (h₁ : E.Commutes p a b q) (h₂ : E.Commutes p a' b q) : a = a' := by
  obtain ⟨_, _, e⟩ := h₁
  obtain ⟨_, _, e'⟩ := h₂
  exact cancel_left hp (e.trans e'.symm)

/-- The right side of a commutative square is determined by the others. -/
theorem commutes_unique_left {p a b b' q : E.Mor n} (hq : E.IsPath q)
    (h₁ : E.Commutes p a b q) (h₂ : E.Commutes p a b' q) : b = b' := by
  obtain ⟨_, _, e⟩ := h₁
  obtain ⟨_, _, e'⟩ := h₂
  exact cancel_right hq (e.symm.trans e')

/-- In a commutative square with paths, one arrow is invertible when the other is. -/
theorem isIso_iff_of_commutes {p a b q : E.Mor n} (hp : E.IsPath p) (hq : E.IsPath q)
    (h₁ : E.Commutes p a b q) : E.IsIso a ↔ E.IsIso b := by
  obtain ⟨h, k, e⟩ := h₁
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · exact SquareData.IsIso.of_comp_right (isIso_of_isPath hq)
      (e ▸ (isIso_of_isPath hp).comp ha h)
  · exact SquareData.IsIso.of_comp_left (isIso_of_isPath hp)
      (e.symm ▸ hb.comp (isIso_of_isPath hq) k)

end WeakCalculus

end HigherCat.PointedMorita
