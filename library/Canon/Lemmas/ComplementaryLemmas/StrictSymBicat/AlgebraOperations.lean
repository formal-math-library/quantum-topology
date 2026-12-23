/-
The symmetric monoidal bicategory of an algebra of the symmetric monoidal bicategory monad.
-/
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.AlgebraCells
import Canon.Lemmas.ComplementaryLemmas.StrictSymBicat.SoundAxioms

/-!
# The symmetric monoidal bicategory of an algebra

* `ComplementaryLemmas.StrictSymBicat.ops`: the operations that an algebra of the monad of free symmetric
  monoidal bicategories carries.
* `ComplementaryLemmas.StrictSymBicat.ofAlgebra`: they give a symmetric monoidal bicategory.
-/

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.StrictSymBicat

open CellTypes

variable (A : adjunction.toMonad.Algebra)

/-- The value of a class of formal composites of 2-cells, between given 1-cells. -/
noncomputable def mk₂ {v w : (gens A).free.carrier} {p q : v ⟶ w} (x : p ⟶ q) :
    (gens A).Hom₂ (value₁ A p) (value₁ A q) :=
  ⟨act₂ A x, (map_act₂ A x).1.trans (act₁_eq A p), (map_act₂ A x).2.trans (act₁_eq A q)⟩

/-- A structure 2-cell of an algebra, at generating cells. -/
noncomputable def formalCell {a b : (ops₁ A).Obj} {f g : (ops₁ A).Hom a b}
    (x : SymCell (ops₁ A) f g) :
    Σ (v w : (gens A).Word) (p q : (gens A).Path₁ v w), SymCell (gens A).ops₁ p q :=
  x.letters (Z := gens A) (fun a => a) (fun f => f)

theorem value₁_formalCell {a b : (ops₁ A).Obj} {f g : (ops₁ A).Hom a b}
    (x : SymCell (ops₁ A) f g) :
    (value₁ A (formalCell A x).2.2.1).1 = (show (gens A).Hom a b from f).1 ∧
      (value₁ A (formalCell A x).2.2.2.1).1 = (show (gens A).Hom a b from g).1 := by
  cases x <;> exact ⟨rfl, rfl⟩

/-- The operations that an algebra carries. -/
noncomputable def ops : SymOps where
  toSymOps₁ := ops₁ A
  Hom₂ := (gens A).Hom₂
  id₂ f := (mk₂ A (free₂ (.id (.of f))) :)
  vcomp η θ := (mk₂ A (free₂ (.vcomp (.of η) (.of θ))) :)
  whiskerLeft f _ _ η := (mk₂ A (free₂ (.whiskerLeft (.of f) (.of η))) :)
  whiskerRight η g := (mk₂ A (free₂ (.whiskerRight (.of η) (.of g))) :)
  tensor₂ η θ := (mk₂ A (free₂ (.tensor (.of η) (.of θ))) :)
  cell x := ⟨act₂ A (free₂ (.cell (formalCell A x).2.2.2.2)),
    (mk₂ A _).2.1.trans (value₁_formalCell A x).1, (mk₂ A _).2.2.trans (value₁_formalCell A x).2⟩
  cellInv x := ⟨act₂ A (free₂ (.cellInv (formalCell A x).2.2.2.2)),
    (mk₂ A _).2.1.trans (value₁_formalCell A x).2, (mk₂ A _).2.2.trans (value₁_formalCell A x).1⟩

/-- The cells of an algebra as their own values. -/
noncomputable def self : (gens A).Map (ops A) := ⟨fun a => a, fun f => f, fun η => η⟩

/-- A cell of dimension 2 determines its boundary. -/
theorem hom₂_ext {Q : GlobularSet 2} {a b a' b' : Q.obj globe₀} {f g : (ofGlobular Q).Hom a b}
    {f' g' : (ofGlobular Q).Hom a' b'} {η : (ofGlobular Q).Hom₂ f g}
    {η' : (ofGlobular Q).Hom₂ f' g'} (h : η.1 = η'.1) :
    (⟨a, b, f, g, η⟩ : Σ (a b : Q.obj globe₀) (f g : (ofGlobular Q).Hom a b),
      (ofGlobular Q).Hom₂ f g) = ⟨a', b', f', g', η'⟩ := by
  have hf : f.1 = f'.1 := η.2.1.symm.trans ((congrArg _ h).trans η'.2.1)
  have hg : g.1 = g'.1 := η.2.2.symm.trans ((congrArg _ h).trans η'.2.2)
  cases hom_ext hf
  obtain rfl : g = g' := Subtype.ext hg
  obtain rfl : η = η' := Subtype.ext h
  rfl

section Congr

variable {A} {a b c d a' b' c' d' : A.A.obj globe₀}

theorem id_congr {f : (gens A).Hom a b} {f' : (gens A).Hom a' b'} (hf : f.1 = f'.1) :
    act₂ A (free₂ (.id (.of f))) = act₂ A (free₂ (.id (.of f'))) := by
  cases hom_ext hf
  rfl

theorem vcomp_congr {f g k : (gens A).Hom a b} {f' g' k' : (gens A).Hom a' b'}
    {η : (gens A).Hom₂ f g} {θ : (gens A).Hom₂ g k} {η' : (gens A).Hom₂ f' g'}
    {θ' : (gens A).Hom₂ g' k'} (hη : η.1 = η'.1) (hθ : θ.1 = θ'.1) :
    act₂ A (free₂ (.vcomp (.of η) (.of θ))) = act₂ A (free₂ (.vcomp (.of η') (.of θ'))) := by
  cases hom₂_ext hη
  cases hom₂_ext hθ
  rfl

theorem whiskerLeft_congr {f : (gens A).Hom a b} {g k : (gens A).Hom b c} {f' : (gens A).Hom a' b'}
    {g' k' : (gens A).Hom b' c'} {η : (gens A).Hom₂ g k} {η' : (gens A).Hom₂ g' k'}
    (hf : f.1 = f'.1) (hη : η.1 = η'.1) :
    act₂ A (free₂ (.whiskerLeft (.of f) (.of η))) =
      act₂ A (free₂ (.whiskerLeft (.of f') (.of η'))) := by
  cases hom_ext hf
  cases hom₂_ext hη
  rfl

theorem whiskerRight_congr {f g : (gens A).Hom a b} {k : (gens A).Hom b c}
    {f' g' : (gens A).Hom a' b'} {k' : (gens A).Hom b' c'} {η : (gens A).Hom₂ f g}
    {η' : (gens A).Hom₂ f' g'} (hη : η.1 = η'.1) (hk : k.1 = k'.1) :
    act₂ A (free₂ (.whiskerRight (.of η) (.of k))) =
      act₂ A (free₂ (.whiskerRight (.of η') (.of k'))) := by
  cases hom_ext hk
  cases hom₂_ext hη
  rfl

theorem tensor₂_congr {f g : (gens A).Hom a b} {k l : (gens A).Hom c d} {f' g' : (gens A).Hom a' b'}
    {k' l' : (gens A).Hom c' d'} {η : (gens A).Hom₂ f g} {θ : (gens A).Hom₂ k l}
    {η' : (gens A).Hom₂ f' g'} {θ' : (gens A).Hom₂ k' l'} (hη : η.1 = η'.1) (hθ : θ.1 = θ'.1) :
    act₂ A (free₂ (.tensor (.of η) (.of θ))) = act₂ A (free₂ (.tensor (.of η') (.of θ'))) := by
  cases hom₂_ext hη
  cases hom₂_ext hθ
  rfl

end Congr

section Cells

variable {v w : (gens A).ops₁.Obj} {p q : (gens A).ops₁.Hom v w} (x : SymCell (gens A).ops₁ p q)

/-- The structure 2-cell at the values of its arguments does not depend on how these are
computed. -/
theorem formalCell_evalCell : formalCell A ((self A).evalCell x) =
    x.letters (Z := gens A) (act₀ A) fun f => actHom A (free₁ f) := by
  have e (F₀ : (gens A).Word → A.A.obj globe₀)
      (F₁ : ∀ {v w : (gens A).Word}, (gens A).Path₁ v w → (gens A).Hom (F₀ v) (F₀ w))
      (k₀ : act₀ A = F₀)
      (k₁ : ∀ {v w : (gens A).Word} (p : (gens A).Path₁ v w), act₁ A (free₁ p) = (F₁ p).1) :
      (x.letters (Z := gens A) (act₀ A) fun f => actHom A (free₁ f)) =
        x.letters (Z := gens A) F₀ F₁ := by
    subst k₀
    have : (@fun v w (f : (gens A).Path₁ v w) => actHom A (free₁ f)) = @F₁ := by
      funext v w p
      exact Subtype.ext (k₁ p)
    subst this
    rfl
  rw [e (value₀ A) (value₁ A) (funext (act₀_eq A)) (act₁_eq A)]
  cases x <;> rfl

theorem act₂_cell : act₂ A (free₂ (.cell x)) = act₂ A (free₂ (.cell
    (x.letters (Z := gens A) (act₀ A) fun f => actHom A (free₁ f)).2.2.2.2)) := by
  have e := act₂_own A (.cell (x.letters (Z := cells (gens A).free) (fun w => w)
    fun f => ⟨cell₁ (free₁ f), rfl, rfl⟩).2.2.2.2)
  cases x <;> exact e

theorem act₂_cellInv : act₂ A (free₂ (.cellInv x)) = act₂ A (free₂ (.cellInv
    (x.letters (Z := gens A) (act₀ A) fun f => actHom A (free₁ f)).2.2.2.2)) := by
  have e := act₂_own A (.cellInv (x.letters (Z := cells (gens A).free) (fun w => w)
    fun f => ⟨cell₁ (free₁ f), rfl, rfl⟩).2.2.2.2)
  cases x <;> exact e

end Cells

/-- The value of a formal composite of 2-cells can be computed one operation at a time. -/
theorem act₂_eq {v w : (gens A).Word} {p q : (gens A).Path₁ v w} (x : (gens A).Path₂ p q) :
    act₂ A (free₂ x) =
      (show (gens A).Hom₂ (value₁ A p) (value₁ A q) from (self A).eval₂ x).1 := by
  induction x with
  | of η => exact act₂_of A η
  | id p =>
    exact (act₂_own A (.id (gen₁ (free₁ p)))).trans
      (id_congr (f := actHom A p) (f' := value₁ A p) (act₁_eq A p))
  | vcomp x y hx hy =>
    exact (act₂_own A (.vcomp (gen₂ (free₂ x)) (gen₂ (free₂ y)))).trans
      (vcomp_congr (η := actHom₂ A (free₂ x)) (θ := actHom₂ A (free₂ y)) (η' := (self A).eval₂ x)
        (θ' := (self A).eval₂ y) hx hy)
  | whiskerLeft f x hx =>
    exact (act₂_own A (.whiskerLeft (gen₁ (free₁ f)) (gen₂ (free₂ x)))).trans
      (whiskerLeft_congr (f := actHom A f) (f' := value₁ A f) (η := actHom₂ A (free₂ x))
        (η' := (self A).eval₂ x) (act₁_eq A f) hx)
  | whiskerRight x k hx =>
    exact (act₂_own A (.whiskerRight (gen₂ (free₂ x)) (gen₁ (free₁ k)))).trans
      (whiskerRight_congr (k := actHom A k) (k' := value₁ A k) (η := actHom₂ A (free₂ x))
        (η' := (self A).eval₂ x) hx (act₁_eq A k))
  | tensor x y hx hy =>
    exact (act₂_own A (.tensor (gen₂ (free₂ x)) (gen₂ (free₂ y)))).trans
      (tensor₂_congr (η := actHom₂ A (free₂ x)) (θ := actHom₂ A (free₂ y))
        (η' := (self A).eval₂ x) (θ' := (self A).eval₂ y) hx hy)
  | cell x =>
    exact (act₂_cell A x).trans (congrArg (fun s => act₂ A (free₂ (.cell s.2.2.2.2)))
      (formalCell_evalCell A x).symm)
  | cellInv x =>
    exact (act₂_cellInv A x).trans (congrArg (fun s => act₂ A (free₂ (.cellInv s.2.2.2.2)))
      (formalCell_evalCell A x).symm)

/-- The operations of an algebra satisfy every equation that holds in all symmetric monoidal
bicategories. -/
theorem isSound_ops : (ops A).IsSound := fun _ _ _ _ x y r => by
  refine Subtype.ext ((act₂_eq A x).symm.trans (Eq.trans ?_ (act₂_eq A y)))
  exact congrArg (act₂ A) (Quot.sound r)

/-- **The symmetric monoidal bicategory of an algebra.** -/
noncomputable def ofAlgebra : StrictSymBicat := ⟨(ops A).toBicat (isSound_ops A).isLawful⟩

end ComplementaryLemmas.StrictSymBicat
