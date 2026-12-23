/-
Functor models that lift to categories of graded modules.
-/
import Canon.Bicategory.Presented.Graded
import Canon.Lemmas.Bicategory.PresentedEval
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerGradedEvaluation
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Functor models on categories of graded modules

A functor model of a presented 2-category on the modules of an algebra lifts to graded modules
when every weight has a class of graded modules, every letter carries such a module to one of
the weight that it reaches and every generator has its degree. Words with shifts then give
functors between the categories of graded modules of the weights, and homogeneous combinations
of diagrams give maps that raise degrees by their degree.

## Main definitions

* `PresentedBicategory.FunctorModel.GradedLift`: the data.
* `PresentedBicategory.FunctorModel.GradedLift.Modules`: the category of a weight.
* `PresentedBicategory.FunctorModel.GradedLift.wordFunctor`: the functor of a shifted word.

## Main statements

* `PresentedBicategory.FunctorModel.GradedLift.isHomogeneous_eval`: degrees are kept.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra
open Canon.TwoKacMoody.Tower.Grading (IsHomogeneous isHomogeneous_id isHomogeneous_zero)

namespace PresentedBicategory.FunctorModel

universe u₁ u₂ u₃ u₄ v

variable {k : Type u₄} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {X : Type u₁}
  {L : Type u₂} {G : Type u₃} {dom cod : G → List L}
  (E : FunctorModel k dom cod (ModuleCat.{v} B))

/-- The pieces of the image of a module under a word, given those of the letters. -/
def wordPiece (act : L → X → X)
    (piece : ∀ (l : L), X → ∀ {M : ModuleCat.{v} B}, (ℤ → Submodule k M) →
      ℤ → Submodule k ((E.map l).obj M : ModuleCat.{v} B)) :
    ∀ (u : List L), X → ∀ {M : ModuleCat.{v} B}, (ℤ → Submodule k M) →
      ℤ → Submodule k (wordObj E.map u M : ModuleCat.{v} B)
  | [], _, _, P => P
  | l :: u, x, _, P => piece l (wordAct act u x) (wordPiece act piece u x P)

/-- Graded modules of every weight, kept by the letters, on which the generators have the
degrees `gdeg`. -/
structure GradedLift (act : L → X → X) (reg : G → X) (gdeg : G → ℤ) where
  /-- The graded modules of a weight. -/
  IsGraded : X → ∀ M : ModuleCat.{v} B, (ℤ → Submodule k M) → Prop
  /-- The pieces of the image under a letter of a graded module of a weight. -/
  piece : ∀ (l : L), X → ∀ {M : ModuleCat.{v} B}, (ℤ → Submodule k M) →
    ℤ → Submodule k ((E.map l).obj M : ModuleCat.{v} B)
  isGraded_sub : ∀ {x : X} {M : ModuleCat.{v} B} {P : ℤ → Submodule k M}, IsGraded x M P →
    ∀ t : ℤ, IsGraded x M fun p => P (p - t)
  piece_sub : ∀ (l : L) (x : X) {M : ModuleCat.{v} B} (P : ℤ → Submodule k M) (t : ℤ),
    piece l x (fun p => P (p - t)) = fun p => piece l x P (p - t)
  isGraded_piece : ∀ (l : L) {x : X} {M : ModuleCat.{v} B} {P : ℤ → Submodule k M},
    IsGraded x M P → IsGraded (act l x) ((E.map l).obj M) (piece l x P)
  isHomogeneous_map : ∀ (l : L) (x : X) {M N : ModuleCat.{v} B} {P : ℤ → Submodule k M}
    {P' : ℤ → Submodule k N} {d : ℤ} {f : M ⟶ N}, IsHomogeneous P P' d f →
    IsHomogeneous (piece l x P) (piece l x P') d ((E.map l).map f)
  isHomogeneous_app : ∀ (g : G) {M : ModuleCat.{v} B} {P : ℤ → Submodule k M},
    IsGraded (reg g) M P →
    IsHomogeneous (E.wordPiece act piece (dom g) (reg g) P)
      (E.wordPiece act piece (cod g) (reg g) P) (gdeg g) (E.app g M)

namespace GradedLift

variable {E} {act : L → X → X} {reg : G → X} {gdeg : G → ℤ} (S : E.GradedLift act reg gdeg)
  {x y z : X} {M N : ModuleCat.{v} B} {P : ℤ → Submodule k M} {P' : ℤ → Submodule k N}

/-- The pieces of the image under a word. -/
abbrev pieces (u : List L) (x : X) (P : ℤ → Submodule k M) :
    ℤ → Submodule k (wordObj E.map u M : ModuleCat.{v} B) :=
  E.wordPiece act S.piece u x P

/-- Pieces moved by `t` travel along a word. -/
theorem pieces_sub (u : List L) (x : X) (P : ℤ → Submodule k M) (t : ℤ) :
    S.pieces u x (fun p => P (p - t)) = fun p => S.pieces u x P (p - t) := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    show S.piece l _ (S.pieces u x fun p => P (p - t)) = _
    rw [ih, S.piece_sub]
    rfl

/-- The image under a word is graded of the weight it reaches. -/
theorem isGraded_pieces (h : S.IsGraded x M P) :
    ∀ u : List L, S.IsGraded (wordAct act u x) (wordObj E.map u M) (S.pieces u x P)
  | [] => h
  | l :: u => S.isGraded_piece l (isGraded_pieces h u)

/-- Words keep homogeneous maps. -/
theorem isHomogeneous_wordMap {d : ℤ} {f : M ⟶ N} (hf : IsHomogeneous P P' d f) :
    ∀ (u : List L) (x : X), IsHomogeneous (S.pieces u x P) (S.pieces u x P') d (E.wordMap u f)
  | [], _ => hf
  | l :: u, x => S.isHomogeneous_map l _ (isHomogeneous_wordMap hf u x)

/-- The cast between a concatenation and the composite keeps degrees. -/
theorem isHomogeneous_append (u v : List L) (x : X) (P : ℤ → Submodule k M) :
    IsHomogeneous (S.pieces (u ++ v) x P)
        (S.pieces u (wordAct act v x) (S.pieces v x P)) 0
        (eqToHom (E.wordObj_append u v M)) ∧
      IsHomogeneous (S.pieces u (wordAct act v x) (S.pieces v x P))
        (S.pieces (u ++ v) x P) 0 (eqToHom (E.wordObj_append u v M).symm) := by
  induction u with
  | nil => exact ⟨isHomogeneous_id, isHomogeneous_id⟩
  | cons l u ih =>
    have h₁ := S.isHomogeneous_map l (wordAct act (u ++ v) x) ih.1
    have h₂ := S.isHomogeneous_map l (wordAct act (u ++ v) x) ih.2
    rw [eqToHom_map] at h₁ h₂
    simp only [List.cons_append, pieces, wordPiece]
    rw [wordAct_append] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩

section eval

variable (h : S.IsGraded x M P)
include h

/-- A layer has the degree of its generator. -/
theorem isHomogeneous_layerApp {l : Layer L G} (hreg : reg l.2.1 = wordAct act l.2.2 x)
    (hw : wordAct act (dom l.2.1) (reg l.2.1) = wordAct act (cod l.2.1) (reg l.2.1)) :
    IsHomogeneous (S.pieces (l.1 ++ dom l.2.1 ++ l.2.2) x P)
      (S.pieces (l.1 ++ cod l.2.1 ++ l.2.2) x P) (gdeg l.2.1) (E.layerApp M l) := by
  obtain ⟨u, g, v⟩ := l
  dsimp only at hreg hw ⊢
  have hg := S.isHomogeneous_app g (M := wordObj E.map v M) (P := S.pieces v x P)
    (hreg ▸ S.isGraded_pieces h v)
  rw [hreg] at hg hw
  have cast : ∀ {a b : List L} (e : a = b), IsHomogeneous (S.pieces a x P) (S.pieces b x P) 0
      (eqToHom (congrArg (wordObj E.map · M) e)) := by
    rintro a b rfl
    exact isHomogeneous_id
  have key : ∀ c : List L,
      IsHomogeneous (S.pieces (u ++ c ++ v) x P)
          (S.pieces u (wordAct act (c ++ v) x) (S.pieces c (wordAct act v x) (S.pieces v x P))) 0
          (eqToHom (by rw [E.wordObj_append, E.wordObj_append])) ∧
        IsHomogeneous
          (S.pieces u (wordAct act (c ++ v) x) (S.pieces c (wordAct act v x) (S.pieces v x P)))
          (S.pieces (u ++ c ++ v) x P) 0
          (eqToHom (by rw [E.wordObj_append, E.wordObj_append])) := by
    intro c
    obtain ⟨h₁, h₂⟩ := S.isHomogeneous_append u (c ++ v) x P
    obtain ⟨h₃, h₄⟩ := S.isHomogeneous_append c v x P
    have h₃' := S.isHomogeneous_wordMap h₃ u (wordAct act (c ++ v) x)
    have h₄' := S.isHomogeneous_wordMap h₄ u (wordAct act (c ++ v) x)
    rw [E.wordMap_eqToHom] at h₃' h₄'
    have e₁ := (cast (List.append_assoc u c v)).comp (h₁.comp h₃' (add_zero 0)) (add_zero 0)
    have e₂ := (h₄'.comp h₂ (add_zero 0)).comp (cast (List.append_assoc u c v).symm) (add_zero 0)
    simp only [eqToHom_trans] at e₁ e₂
    exact ⟨e₁, e₂⟩
  refine (key (dom g)).1.comp ((S.isHomogeneous_wordMap hg u _).comp ?_ (add_zero _)) (zero_add _)
  rw [show wordAct act (dom g ++ v) x = wordAct act (cod g ++ v) x by
    rw [wordAct_append, wordAct_append, hw]]
  exact (key (cod g)).2

/-- A diagram has the sum of the degrees of its layers. -/
theorem isHomogeneous_evalList {b : List L} :
    ∀ {a : List L} {d : List (Layer L G)}, IsDiag act reg dom cod x a b d →
      IsHomogeneous (S.pieces a x P) (S.pieces b x P) (layersDeg gdeg d) (E.evalList M b a d)
  | _, [], hd => by
    cases hd
    rw [evalList_nil, layersDeg_nil]
    exact isHomogeneous_id
  | _, (u, g, v) :: d, hd => by
    obtain ⟨hreg, hw, rfl, hd⟩ := hd
    rw [evalList_cons]
    exact (S.isHomogeneous_layerApp h (l := (u, g, v)) hreg hw).comp (isHomogeneous_evalList hd)
      (by simp)

/-- Homogeneous combinations of diagrams have their degree. -/
theorem isHomogeneous_eval {a b : List L} {m : PreCell k L G} {n : ℤ}
    (hm : m ∈ cells k act reg dom cod x a b) (hn : m ∈ PreCell.homogeneousPart k gdeg n) :
    IsHomogeneous (S.pieces a x P) (S.pieces b x P) n (E.eval M a b m) := by
  rw [show m = proj k gdeg n m by rw [proj_of_mem hn, if_pos rfl]]
  clear hn
  induction hm using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]; exact isHomogeneous_zero n
  | add m m' _ _ h₁ h₂ => rw [map_add, map_add]; exact h₁.add h₂
  | smul c m _ h₁ => rw [map_smul, map_smul]; exact h₁.smul c
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [proj_of_mem (prod_mem_homogeneousPart d)]
    split_ifs with hn
    · subst hn
      rw [eval_prod]
      exact S.isHomogeneous_evalList h hd
    · rw [map_zero]; exact isHomogeneous_zero n

end eval

/-- A graded module of weight `x`. -/
structure Modules (x : X) where
  /-- The module. -/
  module : ModuleCat.{v} B
  /-- The elements of each degree. -/
  grade : ℤ → Submodule k module
  isGraded : S.IsGraded x module grade

namespace Modules

variable {S}

/-- A module map that keeps degrees. -/
@[ext]
structure Hom (M N : S.Modules x) : Type v where
  /-- The map of modules. -/
  hom : M.module ⟶ N.module
  isHomogeneous : IsHomogeneous M.grade N.grade 0 hom

instance : Category.{v} (S.Modules x) where
  Hom := Hom
  id M := ⟨𝟙 M.module, isHomogeneous_id⟩
  comp f g := ⟨f.hom ≫ g.hom, f.isHomogeneous.comp g.isHomogeneous (add_zero 0)⟩

variable {M N P : S.Modules x}

/-- Maps are equal when their maps of modules are. -/
@[ext] theorem hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

/-- The map of modules of an identity. -/
@[simp] theorem id_hom (M : S.Modules x) : (𝟙 M : M ⟶ M).hom = 𝟙 M.module := rfl

/-- The map of modules of a composite. -/
@[simp] theorem comp_hom (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

variable (M N) in
/-- The maps that keep degrees as a submodule of all maps. -/
def homSubmodule : Submodule k (M.module ⟶ N.module) where
  carrier := {f | IsHomogeneous M.grade N.grade 0 f}
  add_mem' hf hg := hf.add hg
  zero_mem' := isHomogeneous_zero 0
  smul_mem' c _ hf := hf.smul c

/-- A map as a member of the submodule. -/
def homEquiv : (M ⟶ N) ≃ homSubmodule M N where
  toFun f := ⟨f.hom, f.isHomogeneous⟩
  invFun f := ⟨f.1, f.2⟩

instance : AddCommGroup (M ⟶ N) := homEquiv.addCommGroup

instance : Module k (M ⟶ N) := homEquiv.module k

/-- The map of modules of a sum. -/
@[simp] theorem add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

/-- The map of modules of a multiple. -/
@[simp] theorem smul_hom (c : k) (f : M ⟶ N) : (c • f).hom = c • f.hom := rfl

/-- The map of modules of zero. -/
@[simp] theorem zero_hom : (0 : M ⟶ N).hom = 0 := rfl

instance : Preadditive (S.Modules x) where
  add_comp _ _ _ f f' g := hom_ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

instance : Linear k (S.Modules x) where
  smul_comp _ _ _ c f g := hom_ext (Linear.smul_comp _ _ _ c f.hom g.hom)
  comp_smul _ _ _ f c g := hom_ext (Linear.comp_smul _ _ _ f.hom c g.hom)

/-- An isomorphism of modules that keeps degrees both ways gives an isomorphism. -/
def isoMk (e : M.module ≅ N.module) (h : IsHomogeneous M.grade N.grade 0 e.hom)
    (h' : IsHomogeneous N.grade M.grade 0 e.inv) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, h'⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

end Modules

/-- The functor of a word that raises degrees by `t`. -/
def wordFunctor (u : List L) (hu : wordAct act u x = y) (t : ℤ) : S.Modules x ⥤ S.Modules y where
  obj M := ⟨wordObj E.map u M.module, fun p => S.pieces u x M.grade (p - t),
    hu ▸ S.isGraded_sub (S.isGraded_pieces M.isGraded u) t⟩
  map f := ⟨E.wordMap u f.hom, fun p m hm => by
    have := S.isHomogeneous_wordMap f.isHomogeneous u x (p - t) m hm
    rw [add_zero] at this
    show _ ∈ S.pieces u x _ (p + 0 - t)
    rwa [add_zero]⟩
  map_id _ := Modules.hom_ext (E.wordMap_id u _)
  map_comp _ _ := Modules.hom_ext (E.wordMap_comp u _ _)

instance (u : List L) (hu : wordAct act u x = y) (t : ℤ) :
    (S.wordFunctor u hu t).Additive where
  map_add := Modules.hom_ext (E.wordMap_add u _ _)

instance (u : List L) (hu : wordAct act u x = y) (t : ℤ) :
    (S.wordFunctor u hu t).Linear k where
  map_smul _ _ := Modules.hom_ext (E.wordMap_smul u _ _)

/-- The empty word without shift is the identity. -/
def wordFunctorNilIso (hu : wordAct act [] x = x) :
    S.wordFunctor [] hu 0 ≅ 𝟭 (S.Modules x) :=
  NatIso.ofComponents
    (fun M => Modules.isoMk (Iso.refl M.module) (fun p m hm => by
      show m ∈ M.grade (p + 0)
      rw [add_zero, ← sub_zero p]
      exact hm) fun p m hm => by
      show m ∈ S.pieces [] x M.grade (p + 0 - 0)
      rw [sub_zero, add_zero]
      exact hm)
    fun f => Modules.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- A word that follows another one is the concatenation, and the shifts add. -/
def wordFunctorCompIso (u v : List L) (hv : wordAct act v x = y) (hu : wordAct act u y = z)
    (huv : wordAct act (u ++ v) x = z) (s t : ℤ) :
    S.wordFunctor (u ++ v) huv (t + s) ≅ S.wordFunctor v hv t ⋙ S.wordFunctor u hu s :=
  NatIso.ofComponents
    (fun M => Modules.isoMk (eqToIso (E.wordObj_append u v M.module))
      (fun p m hm => by
        have h := (S.isHomogeneous_append u v x M.grade).1 (p - (t + s)) m hm
        subst hv
        show _ ∈ S.pieces u _ (fun q => S.pieces v x M.grade (q - t)) (p + 0 - s)
        rw [S.pieces_sub]
        show _ ∈ S.pieces u _ _ (p + 0 - s - t)
        rwa [add_zero, sub_sub, add_comm s t, ← add_zero (p - (t + s))])
      fun p m hm => by
        subst hv
        change m ∈ S.pieces u _ (fun q => S.pieces v x M.grade (q - t)) (p - s) at hm
        rw [S.pieces_sub] at hm
        have h := (S.isHomogeneous_append u v x M.grade).2 (p - s - t) m hm
        show _ ∈ S.pieces (u ++ v) x M.grade (p + 0 - (t + s))
        rwa [add_zero, add_comm t s, ← sub_sub, ← add_zero (p - s - t)])
    fun {M N} f => Modules.hom_ext (by
      show E.wordMap (u ++ v) f.hom ≫ eqToHom (E.wordObj_append u v N.module) =
        eqToHom (E.wordObj_append u v M.module) ≫ E.wordMap u (E.wordMap v f.hom)
      exact eq_of_heq (((comp_eqToHom_heq_iff _ _ _).2 (E.wordMap_append u v f.hom)).trans
        ((eqToHom_comp_heq_iff _ _ _).2 HEq.rfl).symm))

end GradedLift

end PresentedBicategory.FunctorModel
