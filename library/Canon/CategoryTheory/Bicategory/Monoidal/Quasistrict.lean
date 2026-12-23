import Mathlib.Data.Quot
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Sum

universe u

noncomputable section

namespace CategoryTheory.Bicategory

/-- A quasistrict symmetric monoidal 1-computad `(G₁, G₀)`: a set `G₀` and a set `G₁` of
generators with source and target objects of Fqs(G₀) = ΣG₀, i.e. words in `G₀` (possibly
empty), recorded as the family `G₁ a b` of generators from `a` to `b`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.12.2, prose,
unnumbered.
Catalogue: qt-def-quasistrict-symmetric-monoidal-1-computad. -/
structure QuasistrictComputad₁ where
  /-- The generating objects `G₀`. -/
  gen₀ : Type u
  /-- The generating 1-morphisms with source word `a` and target word `b`. -/
  gen₁ : List gen₀ → List gen₀ → Type u

/-- A morphism `a ⟶ b` of the permutative category ΣG₀ of words in `G₀`: a permutation `σ` of
positions with `b = a_{σ(1)} ⋯ a_{σ(n)}`, so position `i` of `b` carries the letter at position
`σ i` of `a`.

See more: schommer-pries-thesis-2d-extended-tqft p.185
Convention: the pair of a word and a permutation, typed by source and target: `σ` runs from the positions of the target to those of the source, as in `w_σ(i)`. -/
structure WordPerm {α : Type u} (a b : List α) where
  /-- The permutation `σ`, on positions. -/
  toEquiv : Fin b.length ≃ Fin a.length
  /-- Letters are preserved. -/
  get_eq (i : Fin b.length) : b.get i = a.get (toEquiv i)

namespace WordPerm

variable {α : Type u}

/-- The identity of the word `a` in ΣG₀: the identity permutation of its positions.

See more: schommer-pries-thesis-2d-extended-tqft p.185 -/
def id (a : List α) : WordPerm a a := ⟨Equiv.refl _, fun _ => rfl⟩

/-- Composition in ΣG₀ in diagrammatic order: `σ.comp τ` is `σ`, then `τ`.

See more: schommer-pries-thesis-2d-extended-tqft p.185
Convention: diagrammatic order; on positions the composite is `σ ∘ τ`, since these maps run from target to source. -/
def comp {a b c : List α} (σ : WordPerm a b) (τ : WordPerm b c) : WordPerm a c :=
  ⟨τ.toEquiv.trans σ.toEquiv, fun i => (τ.get_eq i).trans (σ.get_eq _)⟩

/-- The identity of ΣG₀ between two words that are equal, such as the two ways to bracket a
concatenation: every position is kept.

See more: schommer-pries-thesis-2d-extended-tqft p.185
Convention: an auxiliary form of the identity; concatenation being strictly associative, it stands for that strict equality. -/
def ofEq {a b : List α} (h : a = b) : WordPerm a b := h ▸ id a

/-- The positions of `a ++ b` are those of `a` followed by those of `b`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.12.2, prose
(p. 159).
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
def splitEquiv (a b : List α) : Fin (a ++ b).length ≃ Fin a.length ⊕ Fin b.length :=
  (⟨Fin.cast List.length_append, Fin.cast List.length_append.symm, fun _ => rfl, fun _ => rfl⟩ :
    Fin (a ++ b).length ≃ Fin (a.length + b.length)).trans finSumFinEquiv.symm

/-- The morphism `a ++ b ⟶ c ++ d` of ΣG₀ given by a letter-preserving bijection from the positions
of `c` and of `d` to those of `a` and of `b`, the positions of a concatenation being those of the
first word followed by those of the second.

See more: schommer-pries-thesis-2d-extended-tqft p.185
Convention: an auxiliary way to give the permutation of a morphism between concatenations, used for the tensor product and the braiding. -/
def ofSplit {a b c d : List α}
    (e : Fin c.length ⊕ Fin d.length ≃ Fin a.length ⊕ Fin b.length)
    (h : ∀ x, Sum.elim c.get d.get x = Sum.elim a.get b.get (e x)) :
    WordPerm (a ++ b) (c ++ d) :=
  ⟨(splitEquiv c d).trans (e.trans (splitEquiv a b).symm), by
    have key : ∀ (l m : List α) x,
        (l ++ m).get ((splitEquiv l m).symm x) = Sum.elim l.get m.get x := by
      rintro l m (i | i) <;>
        simp only [splitEquiv, Equiv.symm_trans, Equiv.symm_symm, Equiv.symm_mk,
          Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Equiv.coe_fn_mk, List.get_eq_getElem, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
          Fin.is_lt, Nat.le_add_right, List.getElem_append_left, List.getElem_append_right,
          Nat.add_sub_cancel_left, Sum.elim_inl, Sum.elim_inr]
    intro i
    obtain ⟨x, rfl⟩ := (splitEquiv c d).symm.surjective i
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [key, key]
    exact h x⟩

/-- The tensor product of morphisms of ΣG₀: the block sum of the two permutations, between the
concatenations of the sources and of the targets.

See more: schommer-pries-thesis-2d-extended-tqft p.185 -/
def tensor {a b c d : List α} (σ : WordPerm a c) (τ : WordPerm b d) :
    WordPerm (a ++ b) (c ++ d) :=
  ofSplit (Equiv.sumCongr σ.toEquiv τ.toEquiv)
    (by rintro (i | i); exacts [σ.get_eq i, τ.get_eq i])

/-- The braiding `β_{a,b} : a ++ b ⟶ b ++ a` of ΣG₀: it moves the block `b` before the block `a`
and keeps the order inside each block.

See more: schommer-pries-thesis-2d-extended-tqft p.185 -/
def braid (a b : List α) : WordPerm (a ++ b) (b ++ a) :=
  ofSplit (Equiv.sumComm _ _) (by rintro (i | i) <;> rfl)

/-- `id_u ⊗ β_{x,y}`, reassociated: `(u ⊗ x) ⊗ y → (u ⊗ y) ⊗ x`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.12.2, Lemma 2.86.
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
def reassocBraid (u x y : List α) : WordPerm ((u ++ x) ++ y) ((u ++ y) ++ x) :=
  (ofEq (List.append_assoc u x y)).comp
    (((id u).tensor (braid x y)).comp (ofEq (List.append_assoc u y x).symm))

end WordPerm

namespace QuasistrictComputad₁

variable (G : QuasistrictComputad₁.{u})

/-- A decomposition of a 1-morphism of Fqs(G₁, G₀): a composite of morphisms of ΣG₀ and of
generators tensored with identities on the left. `nil α` is `α`, and `cons α f p` is `α`, then
`id_u ⊗ f`, then `p`.

See more: schommer-pries-thesis-2d-extended-tqft p.186
See more: schommer-pries-thesis-2d-extended-tqft p.185
Convention: the form of Corollary 2.85 in diagrammatic order. Identities stand only on the left of a generator: `f ⊗ id_x` is `id_x ⊗ f` between two braidings by Lemma 2.84, and tensors of generators are composites by Lemma 2.81. -/
inductive Path : List G.gen₀ → List G.gen₀ → Type u
  | nil {a b : List G.gen₀} (α : WordPerm a b) : Path a b
  | cons {a b u s t : List G.gen₀} (α : WordPerm a (u ++ s)) (f : G.gen₁ s t)
      (p : Path (u ++ t) b) : Path a b

variable {G}

/-- Precomposition of a decomposition with a morphism `σ` of ΣG₀: `σ` is composed into the first
permutation, so the generators are unchanged.

See more: schommer-pries-thesis-2d-extended-tqft p.187
See more: schommer-pries-thesis-2d-extended-tqft p.186
Convention: diagrammatic order; this is the simplification step of horizontal composition of normal forms. -/
def Path.precomp {a a' b : List G.gen₀} (σ : WordPerm a' a) : G.Path a b → G.Path a' b
  | .nil α => .nil (σ.comp α)
  | .cons α f p => .cons (σ.comp α) f p

/-- Horizontal composition of decompositions in diagrammatic order: concatenation, where the two
permutations that meet are composed into one.

See more: schommer-pries-thesis-2d-extended-tqft p.187
See more: schommer-pries-thesis-2d-extended-tqft p.186
Convention: diagrammatic order, `p.append q` is `p`, then `q`; on decompositions, before their identification. -/
def Path.append {a b c : List G.gen₀} : G.Path a b → G.Path b c → G.Path a c
  | .nil α, q => q.precomp α
  | .cons α f p, q => .cons α f (p.append q)

/-- Tensoring a decomposition with the identity of the word `w` on the left, `id_w ⊗ p`: each
permutation is extended by the identity of `w` and each generator keeps its place.

See more: schommer-pries-thesis-2d-extended-tqft p.187
See more: schommer-pries-thesis-2d-extended-tqft p.186
Convention: on decompositions, before their identification; on the right one conjugates by braidings, as in Lemma 2.84. -/
def Path.tensorLeft (w : List G.gen₀) :
    {a b : List G.gen₀} → G.Path a b → G.Path (w ++ a) (w ++ b)
  | _, _, .nil α => .nil ((WordPerm.id w).tensor α)
  | _, _, .cons (u := u) (s := s) (t := t) α f p =>
    .cons (((WordPerm.id w).tensor α).comp (.ofEq (List.append_assoc w u s).symm)) f
      ((p.tensorLeft w).precomp (.ofEq (List.append_assoc w u t)))

/-- One step of the identification of decompositions in Corollary 2.85: a morphism `φ : u ⟶ v` of
ΣG₀ on the letters beside a generator `f : s ⟶ t` passes it,
`(φ ⊗ id_t) ∘ (id_u ⊗ f) = (id_v ⊗ f) ∘ (φ ⊗ id_s)`, at any place of the decomposition.

See more: schommer-pries-thesis-2d-extended-tqft p.187
See more: schommer-pries-thesis-2d-extended-tqft p.186
Convention: a single step; `Hom₁` divides by the equivalence it generates. The step is an equality of 1-morphisms, not only a 2-isomorphism: an interchanger with a symmetry as a factor is an identity in a quasistrict category. -/
inductive Slide : {a b : List G.gen₀} → G.Path a b → G.Path a b → Prop
  | slide {a b u v s t : List G.gen₀} (α : WordPerm a (u ++ s)) (f : G.gen₁ s t)
      (φ : WordPerm u v) (p : G.Path (v ++ t) b) :
      Slide (.cons α f (p.precomp (φ.tensor (.id t)))) (.cons (α.comp (φ.tensor (.id s))) f p)
  | cons {a b u s t : List G.gen₀} (α : WordPerm a (u ++ s)) (f : G.gen₁ s t)
      {p q : G.Path (u ++ t) b} : Slide p q → Slide (.cons α f p) (.cons α f q)

variable (G) in
/-- The 1-morphisms `a ⟶ b` of Fqs(G₁, G₀): decompositions modulo the equivalence relation
generated by `Slide`, the normal form of Corollary 2.85 of Schommer-Pries. -/
def Hom₁ (a b : List G.gen₀) : Type u := Quot (@Slide G a b)

/-- Horizontal composition of 1-morphisms of Fqs(G₁, G₀) in diagrammatic order, the concatenation
of decompositions on classes.

See more: schommer-pries-thesis-2d-extended-tqft p.187
See more: schommer-pries-thesis-2d-extended-tqft p.186
Convention: diagrammatic order; 1-morphisms are the normal forms of Corollary 2.85, with the slides of permutations past generators as identifications. -/
def Hom₁.comp {a b c : List G.gen₀} : G.Hom₁ a b → G.Hom₁ b c → G.Hom₁ a c :=
  Quot.map₂ Path.append
    (fun p q q' h => by
      induction p with
      | nil α => cases h with
        | slide β f φ r => exact .slide (α.comp β) f φ r
        | cons β f h => exact .cons (α.comp β) f h
      | cons α f p ih => exact .cons α f (ih q q' h))
    (fun p p' q h => by
      induction h with
      | slide α f φ r =>
        have e : ∀ {x y z w} (σ : WordPerm x y) (r : G.Path y z) (q : G.Path z w),
            (r.precomp σ).append q = (r.append q).precomp σ := by
          intro _ _ _ _ σ r q; cases r with
          | nil β => cases q <;> rfl
          | cons β g r => rfl
        simp only [Path.append]; rw [e]; exact .slide α f φ (r.append q)
      | cons α f _ ih => exact .cons α f (ih q))

/-- The source of the interchanger cell `φ⊗_{(f,id),(id,g)}` of Lemma 2.86, tensored with the
identity of `u` on the left: the composite `(id_{b'} ⊗ f) ∘ β_{a,b'} ∘ (id_a ⊗ g) ∘ β_{b,a}`, in
which `g` is applied first and then `f`, permutations moving each generator to the right end.

See more: schommer-pries-thesis-2d-extended-tqft p.187
Convention: the cited cell is invertible, its direction left by the page to that of the interchanger of a cubical tensor product; here the composite with `g` first is the source and `interchangerTgt`, with `f` first, the target; the opposite choice gives the inverse cell. -/
def interchangerSrc (u : List G.gen₀) {a a' b b' : List G.gen₀} (f : G.gen₁ a a')
    (g : G.gen₁ b b') : G.Path (u ++ (b ++ a)) (u ++ (b' ++ a')) :=
  .cons ((WordPerm.ofEq (List.append_assoc u b a).symm).comp (.reassocBraid u b a)) g
    (.cons (.reassocBraid u a b') f (.nil (.ofEq (List.append_assoc u b' a'))))

/-- The target `β_{a',b'} ∘ (id_{a'} ⊗ g) ∘ β_{b,a'} ∘ (id_b ⊗ f)` of the interchanger cell
`φ⊗_{(f,id),(id,g)}` of Lemma 2.86, tensored with the identity of `u` on the left: `f` first,
then `g`.

See more: schommer-pries-thesis-2d-extended-tqft p.187
Convention: with `interchangerSrc`, where `g` comes first, the two ends of the cell, written as decompositions and tensored on the left with `id_u`. -/
def interchangerTgt (u : List G.gen₀) {a a' b b' : List G.gen₀} (f : G.gen₁ a a')
    (g : G.gen₁ b b') : G.Path (u ++ (b ++ a)) (u ++ (b' ++ a')) :=
  .cons (.ofEq (List.append_assoc u b a).symm) f
    (.cons (.reassocBraid u b a') g
      (.nil ((WordPerm.reassocBraid u a' b').comp (.ofEq (List.append_assoc u b' a')))))

end QuasistrictComputad₁

/-- A quasistrict symmetric monoidal 2-computad `(G₂, G₁, G₀)`: a 1-computad and generating
2-morphisms between parallel 1-morphisms of Fqs(G₁, G₀).

See more: schommer-pries-thesis-2d-extended-tqft p.187
See more: schommer-pries-thesis-2d-extended-tqft p.186
Convention: `G₂` is sorted by a chosen decomposition of each source and target, which names their classes; the 1-morphisms are the normal forms of Corollary 2.85. -/
structure QuasistrictComputad₂ extends QuasistrictComputad₁.{u} where
  /-- The generating 2-morphisms from `p` to `q`. -/
  gen₂ {a b : List gen₀} : QuasistrictComputad₁.Path ⟨gen₀, gen₁⟩ a b →
    QuasistrictComputad₁.Path ⟨gen₀, gen₁⟩ a b → Type u

/-- The formal composites of which the 2-morphisms of Fqs(P) are the classes: identities, the
interchangers of two generators and the generators `α ∈ G₂`, both tensored with identities on the
left, closed under vertical composition and under whiskering by 1-morphisms, hence under
horizontal composition.

See more: schommer-pries-thesis-2d-extended-tqft p.187
See more: schommer-pries-thesis-2d-extended-tqft p.188
Convention: composites before the equations of quasistrict 2-categories and `R`. By Lemma 2.86 these generators suffice: `β_{f,g}` and the other interchangers are composites of them, and tensors on the right are whiskerings by braidings. -/
inductive QuasistrictComputad₂.Cell₂ (P : QuasistrictComputad₂.{u}) :
    {a b : List P.gen₀} → P.Hom₁ a b → P.Hom₁ a b → Type u
  | id {a b : List P.gen₀} (f : P.Hom₁ a b) : Cell₂ P f f
  | vcomp {a b : List P.gen₀} {f g h : P.Hom₁ a b} :
      Cell₂ P f g → Cell₂ P g h → Cell₂ P f h
  | whiskerLeft {a b c : List P.gen₀} (f : P.Hom₁ a b) {g h : P.Hom₁ b c} :
      Cell₂ P g h → Cell₂ P (f.comp g) (f.comp h)
  | whiskerRight {a b c : List P.gen₀} {f g : P.Hom₁ a b} (η : Cell₂ P f g)
      (h : P.Hom₁ b c) : Cell₂ P (f.comp h) (g.comp h)
  | interchanger (u : List P.gen₀) {a a' b b' : List P.gen₀} (f : P.gen₁ a a')
      (g : P.gen₁ b b') :
      Cell₂ P (Quot.mk _ (P.interchangerSrc u f g)) (Quot.mk _ (P.interchangerTgt u f g))
  | gen (u : List P.gen₀) {a b : List P.gen₀} {p q : P.Path a b} (α : P.gen₂ p q) :
      Cell₂ P (Quot.mk _ (p.tensorLeft u)) (Quot.mk _ (q.tensorLeft u))

/-- A quasistrict symmetric monoidal 3-computad `P = (R, G₂, G₁, G₀)`: a 2-computad with a set
`R` of relations, each between two parallel composites of generating 2-morphisms.

See more: schommer-pries-thesis-2d-extended-tqft p.187
See more: schommer-pries-thesis-2d-extended-tqft p.188
Convention: `R` is a relation on the formal composites `Cell₂`, whose classes are the 2-morphisms; imposing `R` with the quasistrict equations is Fqs(P), apart from this datum. -/
structure QuasistrictComputad₃ where
  /-- The underlying 2-computad `(G₂, G₁, G₀)`. -/
  toComputad₂ : QuasistrictComputad₂.{u}
  /-- The additional relations `R`. -/
  rel {a b : List toComputad₂.gen₀} {f g : toComputad₂.Hom₁ a b} :
    toComputad₂.Cell₂ f g → toComputad₂.Cell₂ f g → Prop

end CategoryTheory.Bicategory
