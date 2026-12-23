import Canon.Lemmas.Blob.StrictChains
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Loops of composable morphisms

The cyclic nerve of a category: a loop is a chain of composable morphisms with a morphism back
from its end to its start. Monotone maps act by composition, so the simplicial identities are those
of the simplex category. The faces are numbered from the end of the chain, as the Hochschild
differential numbers them.

## Main results

* `Blob.Loop.pull_pull`: functoriality in monotone maps.
* `Blob.Loop.faceData`: a simplicial module spanned by loops, with linear faces and degeneracies
  extending those of loops, satisfies the identities of `StrictChains.FaceData`.
-/

open CategoryTheory

namespace Blob

universe v u

variable (C : Type u) [Category.{v} C]

/-- A chain of `n` composable morphisms and a morphism from its end to its start. -/
structure Loop (n : ℕ) where
  /-- The chain of morphisms. -/
  chain : ComposableArrows C n
  /-- The closing morphism. -/
  back : chain.obj (Fin.last n) ⟶ chain.obj 0

namespace Loop

variable {C}

/-- The action of a monotone map; the two cut off ends are composed into the closing
morphism. -/
def pull {n m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (x : Loop C n) : Loop C m where
  chain := θ.monotone.functor ⋙ x.chain
  back := x.chain.map (homOfLE (Fin.le_last (θ (Fin.last m)))) ≫ x.back ≫
    x.chain.map (homOfLE (Fin.zero_le (θ 0)))

theorem pull_id {n : ℕ} (x : Loop C n) : pull OrderHom.id x = x := by
  obtain ⟨c, b⟩ := x
  simp only [pull, Loop.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  have h1 : ∀ {p : Fin (n + 1)} (f : p ⟶ p), c.map f = 𝟙 _ := fun {p} f => by
    rw [Subsingleton.elim f (𝟙 p), c.map_id]
  exact (congrArg₂ (fun f g => f ≫ b ≫ g) (h1 (p := Fin.last n) _) (h1 (p := 0) _)).trans
    ((Category.id_comp _).trans (Category.comp_id _))

theorem pull_pull {n m l : ℕ} (η : Fin (m + 1) →o Fin (n + 1)) (θ : Fin (l + 1) →o Fin (m + 1))
    (x : Loop C n) : pull θ (pull η x) = pull (η.comp θ) x := by
  simp only [pull, Loop.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp]
  rfl

/-- A monotone map read from the other end. -/
def conjRev {n m : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 1) →o Fin (n + 1) where
  toFun i := (θ i.rev).rev
  monotone' _ _ h := Fin.rev_le_rev.2 (θ.monotone (Fin.rev_le_rev.2 h))

theorem conjRev_comp {n m l : ℕ} (η : Fin (m + 1) →o Fin (n + 1))
    (θ : Fin (l + 1) →o Fin (m + 1)) : (conjRev η).comp (conjRev θ) = conjRev (η.comp θ) := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  show (η ((θ i.rev).rev).rev).rev = (η (θ i.rev)).rev
  rw [Fin.rev_rev]

theorem conjRev_id (n : ℕ) : conjRev (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = OrderHom.id := by
  ext i
  simp [conjRev]

/-- The action of a morphism of the simplex category, read from the other end. -/
def act {n m : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (x : Loop C n) : Loop C m :=
  pull (conjRev f.toOrderHom) x

theorem act_act {n m l : ℕ} (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (f : SimplexCategory.mk l ⟶ SimplexCategory.mk m) (x : Loop C n) :
    act f (act g x) = act (f ≫ g) x := by
  simp only [act, pull_pull, conjRev_comp]
  rfl

theorem act_id {n : ℕ} (x : Loop C n) : act (𝟙 (SimplexCategory.mk n)) x = x := by
  simp [act, conjRev_id, pull_id]

/-- Deleting the vertex numbered `i` from the end. -/
def face {n : ℕ} (i : Fin (n + 2)) (x : Loop C (n + 1)) : Loop C n :=
  act (SimplexCategory.δ i) x

/-- Doubling the vertex numbered `i` from the end by an identity. -/
def degeneracy {n : ℕ} (i : Fin (n + 1)) (x : Loop C n) : Loop C (n + 1) :=
  act (SimplexCategory.σ i) x

variable {k : Type*} [CommRing k] {X : ℕ → Type*} [∀ n, AddCommGroup (X n)]
  [∀ n, Module k (X n)]

/-- A simplicial module spanned by loops, from linear maps extending the faces and
degeneracies of loops. -/
def faceData (ι : ∀ n, Loop C n → X n) (hspan : ∀ n, Submodule.span k (Set.range (ι n)) = ⊤)
    (d : ∀ n, Fin (n + 2) → X (n + 1) →ₗ[k] X n)
    (hd : ∀ n i x, d n i (ι (n + 1) x) = ι n (face i x))
    (s : ∀ n, Fin (n + 1) → X n →ₗ[k] X (n + 1))
    (hs : ∀ n i x, s n i (ι n x) = ι (n + 1) (degeneracy i x)) :
    StrictChains.FaceData k X where
  d := d
  s := s
  d_d n i j h x := LinearMap.congr_fun (LinearMap.ext_on_range (v := ι (n + 2))
    (f := (d n i).comp (d (n + 1) j.succ)) (g := (d n j).comp (d (n + 1) i.castSucc))
    (hspan _) fun y => by
      simp only [LinearMap.comp_apply, hd, face, act_act, SimplexCategory.δ_comp_δ h]) x
  d_s_self n i x := LinearMap.congr_fun (LinearMap.ext_on_range (v := ι n)
    (f := (d n i.castSucc).comp (s n i)) (g := LinearMap.id) (hspan _) fun y => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hd, hs, face, degeneracy, act_act,
        SimplexCategory.δ_comp_σ_self, act_id]) x
  d_s_succ n i x := LinearMap.congr_fun (LinearMap.ext_on_range (v := ι n)
    (f := (d n i.succ).comp (s n i)) (g := LinearMap.id) (hspan _) fun y => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, hd, hs, face, degeneracy, act_act,
        SimplexCategory.δ_comp_σ_succ, act_id]) x
  d_s_of_le n i j h x := LinearMap.congr_fun (LinearMap.ext_on_range (v := ι (n + 1))
    (f := (d (n + 1) i.castSucc).comp (s (n + 1) j.succ)) (g := (s n j).comp (d n i))
    (hspan _) fun y => by
      simp only [LinearMap.comp_apply, hd, hs, face, degeneracy, act_act,
        SimplexCategory.δ_comp_σ_of_le h]) x
  d_s_of_lt n i j h x := LinearMap.congr_fun (LinearMap.ext_on_range (v := ι (n + 1))
    (f := (d (n + 1) i.succ).comp (s (n + 1) j.castSucc)) (g := (s n j).comp (d n i))
    (hspan _) fun y => by
      simp only [LinearMap.comp_apply, hd, hs, face, degeneracy, act_act,
        SimplexCategory.δ_comp_σ_of_gt h]) x

end Loop

end Blob
