import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# A calculus of squares with a tensor product

The cells of the first two directions of an n-uple Segal space with a symmetric monoidal
structure are used, in the proof that the pointed Morita category has adjoints, only through the
following data: for every `n` the vertical homotopy category of the space of horizontal chains of
length `n`, written with its arrows as a set; the strict restrictions along the operators of the
simplex category; a strictly natural, associative and unital tensor product; and, for two kinds of
covers of a simplex by two faces, the existence of objects and of arrows with given faces and the
detection of invertible arrows on the faces.  Arrows with given faces are not unique, so no
horizontal composition is part of the data.  Endomorphisms of an identity with identity sides
obey the Eckmann–Hilton principle.

## Main definitions

* `HigherCat.PointedMorita.SquareData`: the categories, restrictions and tensor product.
* `HigherCat.PointedMorita.IsCover`: the two kinds of covers of a simplex.
* `HigherCat.PointedMorita.SquareCalculus`: the data with gluing.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

/-- The operator with the given increasing vertices. -/
def vtx {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (h : ∀ i j, i ≤ j → f i ≤ f j := by decide) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨f, fun i j => h i j⟩

/-- The vertices of a composite. -/
theorem vtx_comp_vtx {l m n : ℕ} (g : Fin (l + 1) → Fin (m + 1)) (f : Fin (m + 1) → Fin (n + 1))
    (hg : ∀ i j, i ≤ j → g i ≤ g j) (hf : ∀ i j, i ≤ j → f i ≤ f j) :
    vtx g hg ≫ vtx f hf = vtx (f ∘ g) fun i j h => hf _ _ (hg i j h) :=
  rfl

/-- Categories of vertical arrows between horizontal chains, with strict restrictions and a
strictly natural, associative and unital tensor product. -/
structure SquareData : Type (u + 1) where
  /-- The horizontal chains of a length. -/
  Ob : ℕ → Type u
  /-- The vertical arrows between chains of a length. -/
  Mor : ℕ → Type u
  /-- The source of an arrow. -/
  src {n : ℕ} : Mor n → Ob n
  /-- The target of an arrow. -/
  tgt {n : ℕ} : Mor n → Ob n
  /-- The identity arrow. -/
  one {n : ℕ} : Ob n → Mor n
  /-- The composite, the first arrow first. -/
  comp {n : ℕ} (f g : Mor n) : tgt f = src g → Mor n
  src_one {n : ℕ} (x : Ob n) : src (one x) = x
  tgt_one {n : ℕ} (x : Ob n) : tgt (one x) = x
  src_comp {n : ℕ} (f g : Mor n) (h : tgt f = src g) : src (comp f g h) = src f
  tgt_comp {n : ℕ} (f g : Mor n) (h : tgt f = src g) : tgt (comp f g h) = tgt g
  one_comp {n : ℕ} (f : Mor n) : comp (one (src f)) f (tgt_one _) = f
  comp_one {n : ℕ} (f : Mor n) : comp f (one (tgt f)) (src_one _).symm = f
  assoc {n : ℕ} (f g k : Mor n) (h : tgt f = src g) (h' : tgt g = src k) :
    comp (comp f g h) k ((tgt_comp f g h).trans h') =
      comp f (comp g k h') (h.trans (src_comp g k h').symm)
  /-- Restriction of chains. -/
  res {m n : ℕ} : (⦋m⦌ ⟶ ⦋n⦌) → Ob n → Ob m
  /-- Restriction of arrows. -/
  resM {m n : ℕ} : (⦋m⦌ ⟶ ⦋n⦌) → Mor n → Mor m
  res_id {n : ℕ} (x : Ob n) : res (𝟙 ⦋n⦌) x = x
  res_res {l m n : ℕ} (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Ob n) :
    res ψ (res θ x) = res (ψ ≫ θ) x
  resM_id {n : ℕ} (f : Mor n) : resM (𝟙 ⦋n⦌) f = f
  resM_resM {l m n : ℕ} (ψ : ⦋l⦌ ⟶ ⦋m⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : Mor n) :
    resM ψ (resM θ f) = resM (ψ ≫ θ) f
  src_resM {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : Mor n) : src (resM θ f) = res θ (src f)
  tgt_resM {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : Mor n) : tgt (resM θ f) = res θ (tgt f)
  resM_one {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Ob n) : resM θ (one x) = one (res θ x)
  resM_comp {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (f g : Mor n) (h : tgt f = src g) :
    resM θ (comp f g h) = comp (resM θ f) (resM θ g)
      ((tgt_resM θ f).trans ((congrArg (res θ) h).trans (src_resM θ g).symm))
  /-- The unit chain. -/
  unit (n : ℕ) : Ob n
  /-- The tensor product of chains. -/
  ten {n : ℕ} : Ob n → Ob n → Ob n
  /-- The tensor product of arrows. -/
  tenM {n : ℕ} : Mor n → Mor n → Mor n
  ten_assoc {n : ℕ} (x y z : Ob n) : ten (ten x y) z = ten x (ten y z)
  unit_ten {n : ℕ} (x : Ob n) : ten (unit n) x = x
  ten_unit {n : ℕ} (x : Ob n) : ten x (unit n) = x
  tenM_assoc {n : ℕ} (f g k : Mor n) : tenM (tenM f g) k = tenM f (tenM g k)
  unit_tenM {n : ℕ} (f : Mor n) : tenM (one (unit n)) f = f
  tenM_unit {n : ℕ} (f : Mor n) : tenM f (one (unit n)) = f
  src_tenM {n : ℕ} (f g : Mor n) : src (tenM f g) = ten (src f) (src g)
  tgt_tenM {n : ℕ} (f g : Mor n) : tgt (tenM f g) = ten (tgt f) (tgt g)
  tenM_one {n : ℕ} (x y : Ob n) : tenM (one x) (one y) = one (ten x y)
  tenM_comp {n : ℕ} (f g f' g' : Mor n) (h : tgt f = src g) (h' : tgt f' = src g') :
    tenM (comp f g h) (comp f' g' h') = comp (tenM f f') (tenM g g')
      ((tgt_tenM f f').trans ((congrArg₂ ten h h').trans (src_tenM g g').symm))
  res_ten {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x y : Ob n) : res θ (ten x y) = ten (res θ x) (res θ y)
  res_unit {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : res θ (unit n) = unit m
  resM_tenM {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (f g : Mor n) :
    resM θ (tenM f g) = tenM (resM θ f) (resM θ g)

/-- An arrow with an inverse. -/
def SquareData.IsIso (C : SquareData.{u}) {n : ℕ} (f : C.Mor n) : Prop :=
  ∃ (g : C.Mor n) (h : C.tgt f = C.src g) (h' : C.tgt g = C.src f),
    C.comp f g h = C.one (C.src f) ∧ C.comp g f h' = C.one (C.tgt f)

/-- The covers of a simplex by two faces along their common face: two overlapping intervals, the
face opposite to an inner vertex with the triangle on that vertex and its neighbours, and those
following from these by exchanging the two faces and by cancelling a face that occurs in two
covers. -/
inductive IsCover : ∀ {a b c n : ℕ},
    (⦋a⦌ ⟶ ⦋n⦌) → (⦋b⦌ ⟶ ⦋n⦌) → (⦋c⦌ ⟶ ⦋a⦌) → (⦋c⦌ ⟶ ⦋b⦌) → Prop
  | interval (p q r : ℕ) : IsCover (a := p + q) (b := q + r) (c := q) (n := p + q + r)
      (SimplexCategory.subinterval 0 (p + q) (by omega))
      (SimplexCategory.subinterval p (q + r) (by omega))
      (SimplexCategory.subinterval p q (by omega)) (SimplexCategory.subinterval 0 q (by omega))
  | insert {n : ℕ} (i : Fin n) : IsCover (a := n) (b := 2) (c := 1) (n := n + 1)
      (SimplexCategory.δ i.castSucc.succ)
      (SimplexCategory.mkOfLeComp i.castSucc.castSucc i.castSucc.succ i.succ.succ
        i.castSucc.castSucc_le_succ (by simp [Fin.le_def]))
      (SimplexCategory.mkOfLe i.castSucc i.succ i.castSucc_le_succ)
      (SimplexCategory.δ 1)
  | symm {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌} :
      IsCover θ φ γ δ → IsCover φ θ δ γ
  | cancel {a b c e t n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {ψ : ⦋t⦌ ⟶ ⦋n⦌} {γ' : ⦋e⦌ ⟶ ⦋a⦌}
      {δ' : ⦋e⦌ ⟶ ⦋t⦌} {α : ⦋c⦌ ⟶ ⦋b⦌} {β : ⦋t⦌ ⟶ ⦋b⦌} {ε : ⦋e⦌ ⟶ ⦋c⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌}
      {γ : ⦋c⦌ ⟶ ⦋a⦌} : IsCover θ ψ γ' δ' → IsCover α β ε δ' → β ≫ φ = ψ → γ ≫ θ = α ≫ φ →
      ε ≫ γ = γ' → Function.Injective γ.toOrderHom → IsCover θ φ γ α

/-- A calculus of squares: gluing along covers, and the Eckmann–Hilton principle. -/
structure SquareCalculus : Type (u + 1) extends SquareData.{u} where
  /-- Chains which agree on the common face have a common extension. -/
  exists_glue {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌} :
    IsCover θ φ γ δ → ∀ (x : Ob a) (y : Ob b), res γ x = res δ y →
      ∃ z : Ob n, res θ z = x ∧ res φ z = y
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

/-- Composites of equal arrows are equal. -/
theorem comp_congr {f f' g g' : C.Mor n} (hf : f = f') (hg : g = g') (h : C.tgt f = C.src g) :
    C.comp f g h = C.comp f' g' (hf ▸ hg ▸ h) := by
  subst hf hg
  rfl

/-- An identity before an arrow can be left out. -/
theorem one_comp' {x : C.Ob n} {f : C.Mor n} (h : C.tgt (C.one x) = C.src f) :
    C.comp (C.one x) f h = f := by
  obtain rfl : x = C.src f := (C.tgt_one x).symm.trans h
  exact C.one_comp f

/-- An identity after an arrow can be left out. -/
theorem comp_one' {x : C.Ob n} {f : C.Mor n} (h : C.tgt f = C.src (C.one x)) :
    C.comp f (C.one x) h = f := by
  obtain rfl : C.tgt f = x := h.trans (C.src_one x)
  exact C.comp_one f

/-- Identity arrows are invertible. -/
theorem isIso_one (x : C.Ob n) : C.IsIso (C.one x) :=
  ⟨C.one x, by rw [C.tgt_one, C.src_one], by rw [C.tgt_one, C.src_one],
    by rw [C.one_comp', C.src_one], by rw [C.one_comp', C.tgt_one]⟩

variable {C}

/-- A composite of invertible arrows is invertible. -/
theorem IsIso.comp {f g : C.Mor n} (hf : C.IsIso f) (hg : C.IsIso g) (h : C.tgt f = C.src g) :
    C.IsIso (C.comp f g h) := by
  obtain ⟨f', f₁, f₂, e₁, e₂⟩ := hf
  obtain ⟨g', g₁, g₂, d₁, d₂⟩ := hg
  have k : C.tgt g' = C.src f' := g₂.trans (h.symm.trans f₁)
  refine ⟨C.comp g' f' k, ?_, ?_, ?_, ?_⟩
  · rw [C.tgt_comp, C.src_comp, g₁]
  · rw [C.tgt_comp, C.src_comp, f₂]
  · refine Eq.trans ?_ (e₁.trans (congrArg C.one (C.src_comp f g h).symm))
    rw [C.assoc f g _ h (g₁.trans (C.src_comp g' f' k).symm)]
    refine C.comp_congr rfl ?_ _
    rw [← C.assoc g g' f' g₁ k]
    exact (C.comp_congr d₁ rfl _).trans (C.one_comp' _)
  · refine Eq.trans ?_ (d₂.trans (congrArg C.one (C.tgt_comp f g h).symm))
    rw [C.assoc g' f' _ k (f₂.trans (C.src_comp f g h).symm)]
    refine C.comp_congr rfl ?_ _
    rw [← C.assoc f' f g f₂ h]
    exact (C.comp_congr e₂ rfl _).trans (C.one_comp' _)

/-- The restriction of an invertible arrow is invertible. -/
theorem IsIso.resM (θ : ⦋m⦌ ⟶ ⦋n⦌) {f : C.Mor n} (hf : C.IsIso f) : C.IsIso (C.resM θ f) := by
  obtain ⟨g, h, h', e, e'⟩ := hf
  refine ⟨C.resM θ g, by rw [C.tgt_resM, C.src_resM, h], by rw [C.tgt_resM, C.src_resM, h'],
    ?_, ?_⟩
  · exact (C.resM_comp θ f g h).symm.trans ((congrArg (C.resM θ) e).trans
      ((C.resM_one θ _).trans (congrArg C.one (C.src_resM θ f).symm)))
  · exact (C.resM_comp θ g f h').symm.trans ((congrArg (C.resM θ) e').trans
      ((C.resM_one θ _).trans (congrArg C.one (C.tgt_resM θ f).symm)))

/-- The tensor product of invertible arrows is invertible. -/
theorem IsIso.tenM {f g : C.Mor n} (hf : C.IsIso f) (hg : C.IsIso g) : C.IsIso (C.tenM f g) := by
  obtain ⟨f', f₁, f₂, e₁, e₂⟩ := hf
  obtain ⟨g', g₁, g₂, d₁, d₂⟩ := hg
  refine ⟨C.tenM f' g', by rw [C.tgt_tenM, C.src_tenM, f₁, g₁],
    by rw [C.tgt_tenM, C.src_tenM, f₂, g₂], ?_, ?_⟩
  · exact (C.tenM_comp f f' g g' f₁ g₁).symm.trans ((congrArg₂ C.tenM e₁ d₁).trans
      ((C.tenM_one _ _).trans (congrArg C.one (C.src_tenM f g).symm)))
  · exact (C.tenM_comp f' f g' g f₂ g₂).symm.trans ((congrArg₂ C.tenM e₂ d₂).trans
      ((C.tenM_one _ _).trans (congrArg C.one (C.tgt_tenM f g).symm)))

/-- The second of two arrows is invertible if the first and the composite are. -/
theorem IsIso.of_comp_left {f g : C.Mor n} {h : C.tgt f = C.src g} (hf : C.IsIso f)
    (hfg : C.IsIso (C.comp f g h)) : C.IsIso g := by
  obtain ⟨f', f₁, f₂, e₁, e₂⟩ := hf
  have k : C.tgt f' = C.src (C.comp f g h) := f₂.trans (C.src_comp f g h).symm
  have e : C.comp f' (C.comp f g h) k = g := by
    rw [← C.assoc f' f g f₂ h]
    exact (C.comp_congr e₂ rfl _).trans (C.one_comp' _)
  exact e ▸ IsIso.comp ⟨f, f₂, f₁, by rw [e₂, f₁], by rw [e₁, f₂]⟩ hfg k

/-- The first of two arrows is invertible if the second and the composite are. -/
theorem IsIso.of_comp_right {f g : C.Mor n} {h : C.tgt f = C.src g} (hg : C.IsIso g)
    (hfg : C.IsIso (C.comp f g h)) : C.IsIso f := by
  obtain ⟨g', g₁, g₂, e₁, e₂⟩ := hg
  have k : C.tgt (C.comp f g h) = C.src g' := (C.tgt_comp f g h).trans g₁
  have e : C.comp (C.comp f g h) g' k = f := by
    rw [C.assoc f g g' h g₁]
    exact (C.comp_congr rfl e₁ _).trans (C.comp_one' _)
  exact e ▸ IsIso.comp hfg ⟨g, g₂, g₁, by rw [e₂, g₁], by rw [e₁, g₂]⟩ k

variable (C)

/-- The degenerate chain on a point. -/
def deg (n : ℕ) (x : C.Ob 0) : C.Ob n :=
  C.res (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) x

/-- The degenerate arrow on a vertical arrow. -/
def degM (n : ℕ) (f : C.Mor 0) : C.Mor n :=
  C.resM (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) f

/-- Restrictions of degenerate chains are degenerate. -/
theorem res_deg (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : C.Ob 0) : C.res θ (C.deg n x) = C.deg m x := by
  rw [deg, deg, C.res_res]
  exact congrArg (C.res · x) (Subsingleton.elim _ _)

/-- Restrictions of degenerate arrows are degenerate. -/
theorem resM_degM (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : C.Mor 0) : C.resM θ (C.degM n f) = C.degM m f := by
  rw [degM, degM, C.resM_resM]
  exact congrArg (C.resM · f) (Subsingleton.elim _ _)

/-- A point is its degenerate chain of length zero. -/
theorem deg_zero (x : C.Ob 0) : C.deg 0 x = x := by
  rw [deg, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, C.res_id]

/-- A vertical arrow is its degenerate arrow of length zero. -/
theorem degM_zero (f : C.Mor 0) : C.degM 0 f = f := by
  rw [degM, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, C.resM_id]

/-- The source of a degenerate arrow. -/
theorem src_degM (f : C.Mor 0) : C.src (C.degM n f) = C.deg n (C.src f) :=
  C.src_resM _ f

/-- The target of a degenerate arrow. -/
theorem tgt_degM (f : C.Mor 0) : C.tgt (C.degM n f) = C.deg n (C.tgt f) :=
  C.tgt_resM _ f

/-- The degenerate chain on the unit point is the unit chain. -/
theorem deg_unit : C.deg n (C.unit 0) = C.unit n :=
  C.res_unit _

/-- The degenerate chain on a tensor product. -/
theorem deg_ten (x y : C.Ob 0) : C.deg n (C.ten x y) = C.ten (C.deg n x) (C.deg n y) :=
  C.res_ten _ x y

end SquareData

end HigherCat.PointedMorita
