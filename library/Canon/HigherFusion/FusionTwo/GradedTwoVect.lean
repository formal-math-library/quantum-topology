import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.GroupCohomology.Cocycle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.TransferInstance
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Graded 2-vector spaces

The linear 2-category of finite semisimple 2-vector spaces graded by a set `G`, in coordinates:
an object is a finite set of simple summands with a degree for each, a 1-morphism is a finite
family of basis vectors, each between two summands of one degree, and a 2-morphism is a matrix
supported on basis vectors with the same ends.

## Main definitions

* `HigherFusion.GradedTwoVect k G`: the 2-category of `G`-graded 2-vector spaces over `k`.
-/

universe u v

open CategoryTheory Bicategory
open scoped Classical

namespace HigherFusion

/-- A *`G`-graded 2-vector space* over `k`, in coordinates: the finite semisimple category
`⊕ₓ Vect` on a finite set `ι` of simple summands, the summand `x` of degree `deg x`. These are the
objects of the 2-category of `G`-graded finite semisimple categories, grading-preserving linear
functors and natural transformations: a 1-morphism is given by finite-dimensional vector spaces
indexed by the pairs of summands of one degree, here through chosen bases, and a 2-morphism by
linear maps between them, here matrices.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.34
Convention: finite semisimple categories are taken in coordinates, by a finite set of simple summands, and finite-dimensional vector spaces by a finite basis; the degree set `G` need not be finite. -/
structure GradedTwoVect (k : Type u) (G : Type v) where
  /-- The simple summands. -/
  ι : Type
  /-- There are finitely many summands. -/
  [fintype : Fintype ι]
  /-- The degree of a summand. -/
  deg : ι → G

namespace GradedTwoVect

variable {k : Type u} {G : Type v}

instance instFintype (X : GradedTwoVect k G) : Fintype X.ι := X.fintype

/-- A grading-preserving linear functor between graded 2-vector spaces: a finite family of basis
vectors, each from a summand of the source to a summand of the target of the same degree. The
vectors from `x` to `y` are a basis of the vector space of `y` in the image of `x`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.34
Convention: a functor between finite semisimple categories is given in coordinates by its matrix of finite-dimensional vector spaces, each through a finite basis. -/
structure Hom (X Y : GradedTwoVect k G) where
  /-- The basis vectors of all the matrix entries together. -/
  basis : Type
  /-- The matrix entries are finite-dimensional. -/
  [fintype : Fintype basis]
  /-- The row of a basis vector. -/
  src : basis → X.ι
  /-- The column of a basis vector. -/
  tgt : basis → Y.ι
  /-- The functor preserves degrees. -/
  deg_tgt : ∀ b, Y.deg (tgt b) = X.deg (src b)

instance Hom.instFintype {X Y : GradedTwoVect k G} (f : Hom X Y) : Fintype f.basis := f.fintype

/-- The basis vectors of a composite: a basis vector of each factor, which meet, that is the
fibre product of the bases. -/
abbrev Meet {X Y Z : GradedTwoVect k G} (f : Hom X Y) (g : Hom Y Z) : Type :=
  Function.Pullback f.tgt g.src

/-- A pair of basis vectors that meet. -/
abbrev Meet.mk {X Y Z : GradedTwoVect k G} {f : Hom X Y} {g : Hom Y Z} (a : f.basis) (b : g.basis)
    (h : f.tgt a = g.src b) : Meet f g :=
  ⟨(a, b), h⟩

/-- The vector of the first factor. -/
abbrev Meet.fst {X Y Z : GradedTwoVect k G} {f : Hom X Y} {g : Hom Y Z} (p : Meet f g) : f.basis :=
  p.1.1

/-- The vector of the second factor. -/
abbrev Meet.snd {X Y Z : GradedTwoVect k G} {f : Hom X Y} {g : Hom Y Z} (p : Meet f g) : g.basis :=
  p.1.2

theorem Meet.meet {X Y Z : GradedTwoVect k G} {f : Hom X Y} {g : Hom Y Z} (p : Meet f g) :
    f.tgt p.fst = g.src p.snd :=
  p.2

theorem Meet.ext {X Y Z : GradedTwoVect k G} {f : Hom X Y} {g : Hom Y Z} {p q : Meet f g}
    (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem Meet.ext_iff {X Y Z : GradedTwoVect k G} {f : Hom X Y} {g : Hom Y Z} {p q : Meet f g} :
    p = q ↔ p.fst = q.fst ∧ p.snd = q.snd :=
  ⟨fun h => ⟨h ▸ rfl, h ▸ rfl⟩, fun h => Meet.ext h.1 h.2⟩

@[simp]
theorem Meet.mk_fst {X Y Z : GradedTwoVect k G} {f : Hom X Y} {g : Hom Y Z} (a : f.basis)
    (b : g.basis) (h : f.tgt a = g.src b) : (Meet.mk a b h).fst = a :=
  rfl

@[simp]
theorem Meet.mk_snd {X Y Z : GradedTwoVect k G} {f : Hom X Y} {g : Hom Y Z} (a : f.basis)
    (b : g.basis) (h : f.tgt a = g.src b) : (Meet.mk a b h).snd = b :=
  rfl

noncomputable instance Meet.instFintype {X Y Z : GradedTwoVect k G} (f : Hom X Y) (g : Hom Y Z) :
    Fintype (Meet f g) :=
  Fintype.ofFinite _

theorem Meet.deg_eq {X Y Z : GradedTwoVect k G} {f : Hom X Y} {g : Hom Y Z} (p : Meet f g) :
    Z.deg (g.tgt p.snd) = X.deg (f.src p.fst) := by
  rw [g.deg_tgt, ← p.meet, f.deg_tgt]

/-- The composite of two graded functors: pairs of basis vectors that meet. -/
@[implicit_reducible]
noncomputable def Hom.comp {X Y Z : GradedTwoVect k G} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  basis := Meet f g
  fintype := Meet.instFintype f g
  src p := f.src p.fst
  tgt p := g.tgt p.snd
  deg_tgt p := p.deg_eq

noncomputable instance : CategoryStruct (GradedTwoVect k G) where
  Hom := Hom
  id X := ⟨X.ι, id, id, fun _ => rfl⟩
  comp f g := f.comp g

/-- The identity reindexed along a bijection of summands that preserves degrees. -/
def reindex {X Y : GradedTwoVect k G} (e : X.ι ≃ Y.ι) (he : ∀ x, Y.deg (e x) = X.deg x) : X ⟶ Y :=
  ⟨X.ι, id, e, he⟩

variable [Field k] {X Y Z W : GradedTwoVect k G}

/-- A basis vector of `f` and one of `g` lie in the same entry of the two matrices. -/
abbrev SameEnds (f g : X ⟶ Y) (b : f.basis) (c : g.basis) : Prop :=
  f.src b = g.src c ∧ f.tgt b = g.tgt c

omit [Field k] in
theorem SameEnds.refl {f : X ⟶ Y} (b : f.basis) : SameEnds f f b b :=
  ⟨rfl, rfl⟩

omit [Field k] in
theorem SameEnds.trans {f g h : X ⟶ Y} {b : f.basis} {c : g.basis} {d : h.basis}
    (h₁ : SameEnds f g b c) (h₂ : SameEnds g h c d) : SameEnds f h b d :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

omit [Field k] in
theorem SameEnds.of_equiv {f g : X ⟶ Y} (e : f.basis ≃ g.basis)
    (hs : ∀ b, g.src (e b) = f.src b) (ht : ∀ b, g.tgt (e b) = f.tgt b) (b : f.basis) :
    SameEnds f g b (e b) :=
  ⟨(hs b).symm, (ht b).symm⟩

/-- A natural transformation of graded functors: a matrix on the bases that vanishes between
basis vectors with different ends, that is a family of linear maps between the entries of the two
matrices of vector spaces. -/
abbrev Hom₂ (f g : X ⟶ Y) : Type u :=
  {m : f.basis → g.basis → k // ∀ b c, ¬SameEnds f g b c → m b c = 0}

/-- The matrix of a natural transformation. -/
abbrev Hom₂.mat {f g : X ⟶ Y} (η : Hom₂ f g) : f.basis → g.basis → k :=
  η.1

theorem Hom₂.mat_eq_zero {f g : X ⟶ Y} (η : Hom₂ f g) (b : f.basis) (c : g.basis)
    (h : ¬SameEnds f g b c) : η.mat b c = 0 :=
  η.2 b c h

@[simp]
theorem Hom₂.mat_mk {f g : X ⟶ Y} (m : f.basis → g.basis → k)
    (h : ∀ b c, ¬SameEnds f g b c → m b c = 0) :
    Hom₂.mat ⟨m, h⟩ = m :=
  rfl

theorem Hom₂.sameEnds {f g : X ⟶ Y} (η : Hom₂ f g) {b : f.basis} {c : g.basis}
    (h : η.mat b c ≠ 0) : SameEnds f g b c :=
  not_not.1 fun hne => h (η.mat_eq_zero b c hne)

theorem Hom₂.ends {f g : X ⟶ Y} (η : Hom₂ f g) {b : f.basis} {c : g.basis}
    (h : η.mat b c ≠ 0) : f.src b = g.src c ∧ f.tgt b = g.tgt c :=
  η.sameEnds h

noncomputable instance homCategory (X Y : GradedTwoVect k G) : Category (X ⟶ Y) where
  Hom := Hom₂
  id f :=
    ⟨fun b c => if b = c then 1 else 0,
      fun b c h => if_neg fun e : b = c => h (by subst e; exact SameEnds.refl b)⟩
  comp {f g h} η θ :=
    ⟨fun b d => ∑ c, η.mat b c * θ.mat c d,
      fun b d hne => Finset.sum_eq_zero fun c _ => by
        by_contra hc
        exact hne ((η.sameEnds (left_ne_zero_of_mul hc)).trans
          (θ.sameEnds (right_ne_zero_of_mul hc)))⟩
  id_comp η := by
    obtain ⟨m, _⟩ := η
    congr 1
    funext b d
    simp
  comp_id η := by
    obtain ⟨m, _⟩ := η
    congr 1
    funext b d
    simp
  assoc η θ κ := by
    congr 1
    funext b d
    simp only [Hom₂.mat, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Two 2-morphisms with the same matrix are equal. -/
@[ext]
theorem hom₂_ext {f g : X ⟶ Y} {η θ : f ⟶ g} (h : ∀ b c, η.mat b c = θ.mat b c) : η = θ := by
  obtain ⟨m, _⟩ := η
  obtain ⟨m', _⟩ := θ
  obtain rfl : m = m' := funext fun b => funext (h b)
  rfl

theorem id_mat (f : X ⟶ Y) (b c : f.basis) :
    (𝟙 f : f ⟶ f).mat b c = if b = c then (1 : k) else 0 :=
  rfl

theorem comp_mat {f g h : X ⟶ Y} (η : f ⟶ g) (θ : g ⟶ h) (b : f.basis) (d : h.basis) :
    (η ≫ θ).mat b d = ∑ c, η.mat b c * θ.mat c d :=
  rfl

omit [Field k] in
theorem deg_eq (f : X ⟶ Y) (b : f.basis) : Y.deg (f.tgt b) = X.deg (f.src b) :=
  f.deg_tgt b

/-! ### Linear structure -/

section Linear

variable {f g : X ⟶ Y}

instance : Zero (f ⟶ g) := ⟨⟨fun _ _ => 0, fun _ _ _ => rfl⟩⟩

instance : Add (f ⟶ g) :=
  ⟨fun η θ => ⟨fun b c => η.mat b c + θ.mat b c, fun b c h => by
    simp [η.mat_eq_zero b c h, θ.mat_eq_zero b c h]⟩⟩

instance : Neg (f ⟶ g) :=
  ⟨fun η => ⟨fun b c => -η.mat b c, fun b c h => by simp [η.mat_eq_zero b c h]⟩⟩

instance : Sub (f ⟶ g) :=
  ⟨fun η θ => ⟨fun b c => η.mat b c - θ.mat b c, fun b c h => by
    simp [η.mat_eq_zero b c h, θ.mat_eq_zero b c h]⟩⟩

instance {S : Type*} [SMulZeroClass S k] : SMul S (f ⟶ g) :=
  ⟨fun r η => ⟨fun b c => r • η.mat b c, fun b c h => by simp [η.mat_eq_zero b c h]⟩⟩

theorem mat_injective : Function.Injective (fun η : f ⟶ g => η.mat) :=
  fun _ _ h => hom₂_ext fun b c => congrFun (congrFun h b) c

instance homAddCommGroup : AddCommGroup (f ⟶ g) :=
  mat_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance homModule : Module k (f ⟶ g) :=
  mat_injective.module k
    { toFun := fun η : f ⟶ g => η.mat, map_zero' := rfl, map_add' := fun _ _ => rfl }
    fun _ _ => rfl

@[simp] theorem zero_mat (b : f.basis) (c : g.basis) : (0 : f ⟶ g).mat b c = 0 := rfl

@[simp] theorem add_mat (η θ : f ⟶ g) (b : f.basis) (c : g.basis) :
    (η + θ).mat b c = η.mat b c + θ.mat b c := rfl

@[simp] theorem smul_mat (r : k) (η : f ⟶ g) (b : f.basis) (c : g.basis) :
    (r • η).mat b c = r * η.mat b c := rfl

end Linear

noncomputable instance : Preadditive (X ⟶ Y) where
  homGroup _ _ := homAddCommGroup
  add_comp _ _ _ η η' θ := by ext b d; simp [comp_mat, add_mul, Finset.sum_add_distrib]
  comp_add _ _ _ η θ θ' := by ext b d; simp [comp_mat, mul_add, Finset.sum_add_distrib]

noncomputable instance : Linear k (X ⟶ Y) where
  homModule _ _ := homModule
  smul_comp _ _ _ r η θ := by ext b d; simp [comp_mat, Finset.mul_sum, mul_assoc]
  comp_smul _ _ _ η r θ := by ext b d; simp [comp_mat, Finset.mul_sum, mul_left_comm]

/-! ### Monomial 2-morphisms -/

section Monomial

variable {f g h : X ⟶ Y}

/-- The monomial matrix of a bijection of bases that keeps the ends, with coefficients `c`. -/
noncomputable def monoHom (e : f.basis ≃ g.basis) (c : f.basis → k)
    (hs : ∀ b, g.src (e b) = f.src b) (ht : ∀ b, g.tgt (e b) = f.tgt b) : f ⟶ g :=
  ⟨fun b d => if e b = d then c b else 0,
    fun b d hne => if_neg fun h : e b = d => hne (by subst h; exact SameEnds.of_equiv e hs ht b)⟩

theorem monoHom_mat_apply (e : f.basis ≃ g.basis) (c : f.basis → k) (hs ht) (b : f.basis) :
    (monoHom e c hs ht).mat b (e b) = c b :=
  if_pos rfl

theorem monoHom_congr {e e' : f.basis ≃ g.basis} {c c' : f.basis → k} {hs ht hs' ht'}
    (he : ∀ b, e b = e' b) (hc : ∀ b, c b = c' b) :
    monoHom e c hs ht = monoHom e' c' hs' ht' := by
  obtain rfl : e = e' := Equiv.ext he
  obtain rfl : c = c' := funext hc
  rfl

omit [Field k] in
theorem refl_src (f : X ⟶ Y) : ∀ b, f.src (Equiv.refl f.basis b) = f.src b := fun _ => rfl

omit [Field k] in
theorem refl_tgt (f : X ⟶ Y) : ∀ b, f.tgt (Equiv.refl f.basis b) = f.tgt b := fun _ => rfl

theorem id_eq_monoHom (f : X ⟶ Y) :
    𝟙 f = monoHom (Equiv.refl _) (fun _ => 1) (refl_src f) (refl_tgt f) := by
  ext b c
  rw [id_mat]
  change _ = ite _ _ _
  congr

theorem monoHom_comp_mat (e : f.basis ≃ g.basis) (c : f.basis → k) (hs ht) (θ : g ⟶ h)
    (b : f.basis) (d : h.basis) : (monoHom e c hs ht ≫ θ).mat b d = c b * θ.mat (e b) d := by
  rw [comp_mat, Finset.sum_eq_single (e b)]
  · rw [monoHom_mat_apply]
  · intro x _ hx
    simp only [monoHom, Hom₂.mat]
    rw [if_neg (Ne.symm hx), zero_mul]
  · simp

theorem comp_monoHom_mat (η : f ⟶ g) (e : g.basis ≃ h.basis) (c : g.basis → k) (hs ht)
    (b : f.basis) (d : h.basis) :
    (η ≫ monoHom e c hs ht).mat b d = η.mat b (e.symm d) * c (e.symm d) := by
  rw [comp_mat, Finset.sum_eq_single (e.symm d)]
  · simp [monoHom, Hom₂.mat]
  · intro x _ hx
    simp only [monoHom, Hom₂.mat]
    rw [if_neg fun hd => hx (by simp [← hd]), mul_zero]
  · simp

section
omit [Field k]

theorem trans_src (e : f.basis ≃ g.basis) (hs : ∀ b, g.src (e b) = f.src b)
    (e' : g.basis ≃ h.basis) (hs' : ∀ b, h.src (e' b) = g.src b) :
    ∀ b, h.src (e.trans e' b) = f.src b :=
  fun b => (hs' _).trans (hs b)

theorem trans_tgt (e : f.basis ≃ g.basis) (ht : ∀ b, g.tgt (e b) = f.tgt b)
    (e' : g.basis ≃ h.basis) (ht' : ∀ b, h.tgt (e' b) = g.tgt b) :
    ∀ b, h.tgt (e.trans e' b) = f.tgt b :=
  fun b => (ht' _).trans (ht b)

theorem symm_src (e : f.basis ≃ g.basis) (hs : ∀ b, g.src (e b) = f.src b) :
    ∀ d, f.src (e.symm d) = g.src d :=
  fun d => by rw [← hs (e.symm d), e.apply_symm_apply]

theorem symm_tgt (e : f.basis ≃ g.basis) (ht : ∀ b, g.tgt (e b) = f.tgt b) :
    ∀ d, f.tgt (e.symm d) = g.tgt d :=
  fun d => by rw [← ht (e.symm d), e.apply_symm_apply]

end

@[simp]
theorem monoHom_comp (e : f.basis ≃ g.basis) (c : f.basis → k) (hs ht)
    (e' : g.basis ≃ h.basis) (c' : g.basis → k) (hs' ht') :
    monoHom e c hs ht ≫ monoHom e' c' hs' ht' =
      monoHom (e.trans e') (fun b => c b * c' (e b)) (trans_src e hs e' hs')
        (trans_tgt e ht e' ht') := by
  ext b d
  rw [monoHom_comp_mat]
  change c b * ite _ _ _ = ite _ _ _
  simp only [mul_ite, mul_zero]
  congr

/-- The invertible monomial 2-morphism of a bijection of bases that keeps the ends, with
invertible coefficients `c`. -/
@[simps]
noncomputable def monoIso (e : f.basis ≃ g.basis) (c : f.basis → kˣ)
    (hs : ∀ b, g.src (e b) = f.src b) (ht : ∀ b, g.tgt (e b) = f.tgt b) : f ≅ g where
  hom := monoHom e (fun b => c b) hs ht
  inv := monoHom e.symm (fun d => ↑(c (e.symm d))⁻¹)
    (symm_src e hs) (symm_tgt e ht)
  hom_inv_id := by
    rw [monoHom_comp, id_eq_monoHom]
    exact monoHom_congr (by simp) (by simp)
  inv_hom_id := by
    rw [monoHom_comp, id_eq_monoHom]
    exact monoHom_congr (by simp) (by simp)

/-- The invertible 2-morphism of a bijection of bases that keeps the ends. -/
noncomputable abbrev relabel (e : f.basis ≃ g.basis) (hs : ∀ b, g.src (e b) = f.src b)
    (ht : ∀ b, g.tgt (e b) = f.tgt b) : f ≅ g :=
  monoIso (k := k) e (fun _ => 1) hs ht

end Monomial

/-! ### The bicategory -/

/-- Relabelling the second vectors of a composite. -/
def whiskerLeftEquiv (f : X ⟶ Y) {g g' : Y ⟶ Z} (e : g.basis ≃ g'.basis)
    (hs : ∀ b, g'.src (e b) = g.src b) : (f ≫ g).basis ≃ (f ≫ g').basis where
  toFun p := Meet.mk p.fst (e p.snd) (p.meet.trans (hs _).symm)
  invFun q := Meet.mk q.fst (e.symm q.snd)
    (q.meet.trans (by rw [← hs (e.symm q.snd), e.apply_symm_apply]))
  left_inv _ := Meet.ext rfl (e.symm_apply_apply _)
  right_inv _ := Meet.ext rfl (e.apply_symm_apply _)

/-- Relabelling the first vectors of a composite. -/
def whiskerRightEquiv {f f' : X ⟶ Y} (e : f.basis ≃ f'.basis)
    (ht : ∀ b, f'.tgt (e b) = f.tgt b) (g : Y ⟶ Z) : (f ≫ g).basis ≃ (f' ≫ g).basis where
  toFun p := Meet.mk (e p.fst) p.snd ((ht _).trans p.meet)
  invFun q := Meet.mk (e.symm q.fst) q.snd
    (by rw [← ht (e.symm q.fst), e.apply_symm_apply]; exact q.meet)
  left_inv _ := Meet.ext (e.symm_apply_apply _) rfl
  right_inv _ := Meet.ext (e.apply_symm_apply _) rfl

omit [Field k] in
theorem SameEnds.whiskerLeft {g g' : Y ⟶ Z} {b : g.basis} {c : g'.basis}
    (h : SameEnds g g' b c) (f : X ⟶ Y) (p : (f ≫ g).basis) (q : (f ≫ g').basis)
    (hb : p.snd = b) (hc : q.snd = c) (e : p.fst = q.fst) : SameEnds (f ≫ g) (f ≫ g') p q := by
  subst hb hc
  exact ⟨congrArg f.src e, h.2⟩

omit [Field k] in
theorem SameEnds.whiskerRight {f f' : X ⟶ Y} {b : f.basis} {c : f'.basis}
    (h : SameEnds f f' b c) (g : Y ⟶ Z) (p : (f ≫ g).basis) (q : (f' ≫ g).basis)
    (hb : p.fst = b) (hc : q.fst = c) (e : p.snd = q.snd) : SameEnds (f ≫ g) (f' ≫ g) p q := by
  subst hb hc
  exact ⟨h.1, congrArg g.tgt e⟩

/-- The matrix `1 ⊗ η` on pairs of basis vectors that meet. -/
noncomputable def whiskerLeftHom (f : X ⟶ Y) {g g' : Y ⟶ Z} (η : g ⟶ g') : f ≫ g ⟶ f ≫ g' :=
  ⟨fun p q => if p.fst = q.fst then η.mat p.snd q.snd else 0,
    fun p q h => ite_eq_right_iff.2 fun e => by
      by_contra hη
      exact h ((η.sameEnds hη).whiskerLeft f p q rfl rfl e)⟩

/-- The matrix `η ⊗ 1` on pairs of basis vectors that meet. -/
noncomputable def whiskerRightHom {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) : f ≫ g ⟶ f' ≫ g :=
  ⟨fun p q => if p.snd = q.snd then η.mat p.fst q.fst else 0,
    fun p q h => ite_eq_right_iff.2 fun e => by
      by_contra hη
      exact h ((η.sameEnds hη).whiskerRight g p q rfl rfl e)⟩

/-- Reassociation of triples of basis vectors that meet. -/
noncomputable def assocEquiv (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    ((f ≫ g) ≫ h).basis ≃ (f ≫ g ≫ h).basis where
  toFun p := Meet.mk p.fst.fst (Meet.mk p.fst.snd p.snd p.meet) p.fst.meet
  invFun q := Meet.mk (Meet.mk q.fst q.snd.fst q.meet) q.snd.snd q.snd.meet
  left_inv _ := rfl
  right_inv _ := rfl

/-- A pair with an identity vector on the left is a basis vector. -/
noncomputable def idCompEquiv (f : X ⟶ Y) : (𝟙 X ≫ f).basis ≃ f.basis where
  toFun p := p.snd
  invFun b := Meet.mk (f.src b) b rfl
  left_inv p := (Meet.ext p.meet.symm rfl)
  right_inv _ := rfl

/-- A pair with an identity vector on the right is a basis vector. -/
noncomputable def compIdEquiv (f : X ⟶ Y) : (f ≫ 𝟙 Y).basis ≃ f.basis where
  toFun p := p.fst
  invFun b := Meet.mk b (f.tgt b) rfl
  left_inv p := (Meet.ext rfl p.meet)
  right_inv _ := rfl

section
omit [Field k]

theorem assocEquiv_src (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    ∀ p, (f ≫ g ≫ h).src (assocEquiv f g h p) = ((f ≫ g) ≫ h).src p :=
  fun _ => rfl

theorem assocEquiv_tgt (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    ∀ p, (f ≫ g ≫ h).tgt (assocEquiv f g h p) = ((f ≫ g) ≫ h).tgt p :=
  fun _ => rfl

theorem idCompEquiv_src (f : X ⟶ Y) : ∀ p, f.src (idCompEquiv f p) = (𝟙 X ≫ f).src p :=
  fun p => p.meet.symm

theorem idCompEquiv_tgt (f : X ⟶ Y) : ∀ p, f.tgt (idCompEquiv f p) = (𝟙 X ≫ f).tgt p :=
  fun _ => rfl

theorem compIdEquiv_src (f : X ⟶ Y) : ∀ p, f.src (compIdEquiv f p) = (f ≫ 𝟙 Y).src p :=
  fun _ => rfl

theorem compIdEquiv_tgt (f : X ⟶ Y) : ∀ p, f.tgt (compIdEquiv f p) = (f ≫ 𝟙 Y).tgt p :=
  fun p => p.meet

end

theorem sum_whisker {f f' : X ⟶ Y} {g g' : Y ⟶ Z} (p : (f ≫ g).basis) (q : (f' ≫ g').basis)
    (η : f ⟶ f') (θ : g ⟶ g') :
    (whiskerLeftHom f θ ≫ whiskerRightHom η g').mat p q = η.mat p.fst q.fst * θ.mat p.snd q.snd ∧
    (whiskerRightHom η g ≫ whiskerLeftHom f' θ).mat p q = η.mat p.fst q.fst * θ.mat p.snd q.snd := by
  constructor
  · rw [comp_mat]
    by_cases h : θ.mat p.snd q.snd = 0
    · rw [h, mul_zero]
      refine Finset.sum_eq_zero fun c _ => ?_
      change (if p.fst = c.fst then θ.mat p.snd c.snd else 0) *
        (if c.snd = q.snd then η.mat c.fst q.fst else 0) = 0
      split_ifs with h₁ h₂ <;> simp [*]
    · refine (Finset.sum_eq_single (Meet.mk p.fst q.snd (p.meet.trans (θ.ends h).1) : (f ≫ g').basis)
        (fun c _ hc => ?_) (fun hn => absurd (Finset.mem_univ _) hn)).trans
          (by simp [whiskerLeftHom, Hom₂.mat, whiskerRightHom, mul_comm])
      ·
        change (if p.fst = c.fst then θ.mat p.snd c.snd else 0) *
          (if c.snd = q.snd then η.mat c.fst q.fst else 0) = 0
        split_ifs with h₁ h₂
        · exact absurd ((Meet.ext h₁.symm h₂)) hc
        all_goals simp
  · rw [comp_mat]
    by_cases h : η.mat p.fst q.fst = 0
    · rw [h, zero_mul]
      refine Finset.sum_eq_zero fun c _ => ?_
      change (if p.snd = c.snd then η.mat p.fst c.fst else 0) *
        (if c.fst = q.fst then θ.mat c.snd q.snd else 0) = 0
      split_ifs with h₁ h₂ <;> simp [*]
    · refine (Finset.sum_eq_single (Meet.mk q.fst p.snd ((η.ends h).2.symm.trans p.meet) : (f' ≫ g).basis)
        (fun c _ hc => ?_) (fun hn => absurd (Finset.mem_univ _) hn)).trans
          (by simp [whiskerLeftHom, Hom₂.mat, whiskerRightHom])
      ·
        change (if p.snd = c.snd then η.mat p.fst c.fst else 0) *
          (if c.fst = q.fst then θ.mat c.snd q.snd else 0) = 0
        split_ifs with h₁ h₂
        · exact absurd ((Meet.ext h₂ h₁.symm)) hc
        all_goals simp

section
omit [Field k]

theorem whiskerLeftEquiv_src (f : X ⟶ Y) {g g' : Y ⟶ Z} (e : g.basis ≃ g'.basis)
    (hs : ∀ b, g'.src (e b) = g.src b) :
    ∀ p, (f ≫ g').src (whiskerLeftEquiv f e hs p) = (f ≫ g).src p :=
  fun _ => rfl

theorem whiskerLeftEquiv_tgt (f : X ⟶ Y) {g g' : Y ⟶ Z} (e : g.basis ≃ g'.basis)
    (hs : ∀ b, g'.src (e b) = g.src b) (ht : ∀ b, g'.tgt (e b) = g.tgt b) :
    ∀ p, (f ≫ g').tgt (whiskerLeftEquiv f e hs p) = (f ≫ g).tgt p :=
  fun p => ht p.snd

theorem whiskerRightEquiv_src {f f' : X ⟶ Y} (e : f.basis ≃ f'.basis)
    (hs : ∀ b, f'.src (e b) = f.src b) (ht : ∀ b, f'.tgt (e b) = f.tgt b) (g : Y ⟶ Z) :
    ∀ p, (f' ≫ g).src (whiskerRightEquiv e ht g p) = (f ≫ g).src p :=
  fun p => hs p.fst

theorem whiskerRightEquiv_tgt {f f' : X ⟶ Y} (e : f.basis ≃ f'.basis)
    (ht : ∀ b, f'.tgt (e b) = f.tgt b) (g : Y ⟶ Z) :
    ∀ p, (f' ≫ g).tgt (whiskerRightEquiv e ht g p) = (f ≫ g).tgt p :=
  fun _ => rfl

end

theorem whiskerLeftHom_monoHom (f : X ⟶ Y) {g g' : Y ⟶ Z} (e : g.basis ≃ g'.basis)
    (c : g.basis → k) (hs ht) :
    whiskerLeftHom f (monoHom e c hs ht) =
      monoHom (whiskerLeftEquiv f e hs) (fun p => c p.snd) (whiskerLeftEquiv_src f e hs)
        (whiskerLeftEquiv_tgt f e hs ht) := by
  ext p q
  change (if p.fst = q.fst then (if e p.snd = q.snd then c p.snd else 0) else 0) =
    @ite k ((⟨(p.fst, e p.snd), _⟩ : Meet f g') = q) (Classical.propDecidable _) (c p.snd) 0
  by_cases h₁ : p.fst = q.fst <;> by_cases h₂ : e p.snd = q.snd <;> simp [h₁, h₂, Meet.ext_iff]

theorem whiskerRightHom_monoHom {f f' : X ⟶ Y} (e : f.basis ≃ f'.basis) (c : f.basis → k) (hs ht)
    (g : Y ⟶ Z) :
    whiskerRightHom (monoHom e c hs ht) g =
      monoHom (whiskerRightEquiv e ht g) (fun p => c p.fst) (whiskerRightEquiv_src e hs ht g)
        (whiskerRightEquiv_tgt e ht g) := by
  ext p q
  change (if p.snd = q.snd then (if e p.fst = q.fst then c p.fst else 0) else 0) =
    @ite k ((⟨(e p.fst, p.snd), _⟩ : Meet f' g) = q) (Classical.propDecidable _) (c p.fst) 0
  by_cases h₁ : p.snd = q.snd <;> by_cases h₂ : e p.fst = q.fst <;> simp [h₁, h₂, Meet.ext_iff]

/-- The 2-category of `G`-graded finite semisimple categories, grading-preserving linear functors
and natural transformations, in coordinates: functors compose by multiplying matrices of vector
spaces, natural transformations by multiplying scalar matrices.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.34
Convention: composites are written in diagrammatic order, and the associator and unitors relabel bases. -/
noncomputable instance bicategory : Bicategory (GradedTwoVect k G) where
  homCategory := homCategory
  whiskerLeft f _ _ η := whiskerLeftHom f η
  whiskerRight η g := whiskerRightHom η g
  associator f g h := relabel (assocEquiv f g h) (assocEquiv_src f g h) (assocEquiv_tgt f g h)
  leftUnitor f := relabel (idCompEquiv f) (idCompEquiv_src f) (idCompEquiv_tgt f)
  rightUnitor f := relabel (compIdEquiv f) (compIdEquiv_src f) (compIdEquiv_tgt f)
  whiskerLeft_id f g := by
    rw [id_eq_monoHom, id_eq_monoHom, whiskerLeftHom_monoHom]
    exact monoHom_congr (fun _ => rfl) (fun _ => rfl)
  whiskerLeft_comp f _ _ _ η θ := by
    ext p q
    simp only [whiskerLeftHom, Hom₂.mat, comp_mat]
    by_cases hp : p.fst = q.fst
    · rw [if_pos hp]
      refine Finset.sum_bij_ne_zero (fun c _ hne => Meet.mk p.fst c (p.meet.trans
          (η.ends (left_ne_zero_of_mul hne)).1)) (by simp) ?_ ?_ ?_
      · intro a _ _ b _ _ hab
        exact congrArg Meet.snd hab
      · intro c _ hc
        have h₁ : p.fst = c.fst := by by_contra h₁; simp [h₁] at hc
        have h₂ : c.fst = q.fst := h₁.symm.trans hp
        refine ⟨c.snd, Finset.mem_univ _, by simpa [h₁, h₂] using hc, ?_⟩
        exact (Meet.ext h₁ rfl)
      · intro c _ _
        simp [hp]
    · rw [if_neg hp]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      split_ifs <;> simp_all
  id_whiskerLeft η := by
    ext p q
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one, Equiv.symm_symm, whiskerLeftHom, Hom₂.mat]
    split_ifs with hpq
    · rfl
    · by_contra hne
      exact hpq (p.meet.trans ((η.ends (Ne.symm hne)).1.trans q.meet.symm))
  comp_whiskerLeft f g _ _ η := by
    ext p q
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one, Equiv.symm_symm, whiskerLeftHom, Hom₂.mat, assocEquiv, Equiv.coe_fn_mk]
    by_cases hp : p.fst = q.fst
    · simp [hp]
    · rw [if_neg hp]
      by_cases h₁ : p.fst.fst = q.fst.fst
      · rw [if_pos h₁, if_neg fun h₂ => hp (Meet.ext h₁ h₂)]
      · rw [if_neg h₁]
  id_whiskerRight f g := by
    rw [id_eq_monoHom, id_eq_monoHom, whiskerRightHom_monoHom]
    exact monoHom_congr (fun _ => rfl) (fun _ => rfl)
  comp_whiskerRight η θ i := by
    ext p q
    simp only [whiskerRightHom, Hom₂.mat, comp_mat]
    by_cases hp : p.snd = q.snd
    · rw [if_pos hp]
      refine Finset.sum_bij_ne_zero (fun d _ hne => Meet.mk d p.snd
          ((η.ends (left_ne_zero_of_mul hne)).2.symm.trans p.meet)) (by simp) ?_ ?_ ?_
      · intro a _ _ b _ _ hab
        exact congrArg Meet.fst hab
      · intro d _ hd
        have h₁ : p.snd = d.snd := by by_contra h₁; simp [h₁] at hd
        have h₂ : d.snd = q.snd := h₁.symm.trans hp
        refine ⟨d.fst, Finset.mem_univ _, by simpa [h₁, h₂] using hd, ?_⟩
        exact (Meet.ext rfl h₁)
      · intro d _ _
        simp [hp]
    · rw [if_neg hp]
      refine (Finset.sum_eq_zero fun d _ => ?_).symm
      split_ifs <;> simp_all
  whiskerRight_id η := by
    ext p q
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one, Equiv.symm_symm, whiskerRightHom, Hom₂.mat]
    split_ifs with hpq
    · rfl
    · by_contra hne
      exact hpq (p.meet.symm.trans ((η.ends (Ne.symm hne)).2.trans q.meet))
  whiskerRight_comp η g h := by
    ext p q
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one, whiskerRightHom, Hom₂.mat, assocEquiv,
      Equiv.coe_fn_symm_mk]
    by_cases hp : p.snd = q.snd
    · simp [hp]
    · rw [if_neg hp]
      by_cases h₁ : p.snd.snd = q.snd.snd
      · rw [if_pos h₁, if_neg fun h₂ => hp (Meet.ext h₂ h₁)]
      · rw [if_neg h₁]
  whisker_assoc f _ _ η h := by
    ext p q
    simp only [monoIso_hom, monoIso_inv, Units.val_one, inv_one]
    rw [monoHom_comp_mat, comp_monoHom_mat]
    simp only [one_mul, mul_one, Equiv.symm_symm, whiskerLeftHom, Hom₂.mat, whiskerRightHom, assocEquiv,
      Equiv.coe_fn_mk]
    split_ifs <;> rfl
  whisker_exchange η θ := by
    ext p q
    exact (sum_whisker p q η θ).1.trans (sum_whisker p q η θ).2.symm
  pentagon f g h i := by
    simp only [monoIso_hom, Units.val_one, whiskerLeftHom_monoHom, whiskerRightHom_monoHom,
      monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)
  triangle f g := by
    simp only [monoIso_hom, Units.val_one, whiskerLeftHom_monoHom, whiskerRightHom_monoHom,
      monoHom_comp]
    exact monoHom_congr (fun _ => rfl) (fun _ => by simp)

/-! ### The rules of calculation with monomial 2-morphisms -/

section Rules

variable {f g h : X ⟶ Y}

@[simp]
theorem whiskerLeft_monoHom (f : X ⟶ Y) {g g' : Y ⟶ Z} (e : g.basis ≃ g'.basis)
    (c : g.basis → k) (hs ht) :
    f ◁ monoHom e c hs ht =
      monoHom (whiskerLeftEquiv f e hs) (fun p => c p.snd) (whiskerLeftEquiv_src f e hs)
        (whiskerLeftEquiv_tgt f e hs ht) :=
  whiskerLeftHom_monoHom f e c hs ht

@[simp]
theorem monoHom_whiskerRight {f f' : X ⟶ Y} (e : f.basis ≃ f'.basis) (c : f.basis → k) (hs ht)
    (g : Y ⟶ Z) :
    monoHom e c hs ht ▷ g =
      monoHom (whiskerRightEquiv e ht g) (fun p => c p.fst) (whiskerRightEquiv_src e hs ht g)
        (whiskerRightEquiv_tgt e ht g) :=
  whiskerRightHom_monoHom e c hs ht g

theorem associator_eq (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    α_ f g h = relabel (assocEquiv f g h) (assocEquiv_src f g h) (assocEquiv_tgt f g h) :=
  rfl

theorem leftUnitor_eq (f : X ⟶ Y) :
    λ_ f = relabel (idCompEquiv f) (idCompEquiv_src f) (idCompEquiv_tgt f) :=
  rfl

theorem rightUnitor_eq (f : X ⟶ Y) :
    ρ_ f = relabel (compIdEquiv f) (compIdEquiv_src f) (compIdEquiv_tgt f) :=
  rfl

theorem whiskerLeft_mat (f : X ⟶ Y) {g g' : Y ⟶ Z} (η : g ⟶ g') (p : (f ≫ g).basis)
    (q : (f ≫ g').basis) :
    (f ◁ η).mat p q = if p.fst = q.fst then η.mat p.snd q.snd else 0 :=
  rfl

theorem whiskerRight_mat {f f' : X ⟶ Y} (η : f ⟶ f') (g : Y ⟶ Z) (p : (f ≫ g).basis)
    (q : (f' ≫ g).basis) :
    (η ▷ g).mat p q = if p.snd = q.snd then η.mat p.fst q.fst else 0 :=
  rfl

end Rules

instance : LocallyLinear k (GradedTwoVect k G) where
  homFinite X Y :=
    ⟨fun f g => Module.Finite.of_injective
      ({ toFun := fun η : f ⟶ g => η.mat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        (f ⟶ g) →ₗ[k] f.basis → g.basis → k) mat_injective⟩
  whiskerLeft_add f _ _ η θ := by
    ext p q
    simp only [whiskerLeft_mat, add_mat]
    split_ifs <;> simp
  whiskerLeft_smul f _ _ r η := by
    ext p q
    simp only [whiskerLeft_mat, smul_mat]
    split_ifs <;> simp
  add_whiskerRight η θ h := by
    ext p q
    simp only [whiskerRight_mat, add_mat]
    split_ifs <;> simp
  smul_whiskerRight r η h := by
    ext p q
    simp only [whiskerRight_mat, smul_mat]
    split_ifs <;> simp

end GradedTwoVect

end HigherFusion
