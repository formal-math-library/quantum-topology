import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Exact
import Canon.Lemmas.TangleGeneral.BaseChangeFibres

/-!
# Descent of complete n-fold Segal spaces

Weak homotopy equivalences, homotopy pullback squares and the conditions of a complete n-fold Segal
space may be tested after a homotopy base change along a map that meets every path component.

## Main results

* `AdditionalLemmas.Completion.isWeakEquivalence_of_isHomotopyPullback`
* `AdditionalLemmas.Completion.isNFoldSegal_of_cover`
* `AdditionalLemmas.Completion.isCompleteNFoldSegal_of_cover`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace AdditionalLemmas.Completion

section Spaces

variable {W X Y Z W' X' Y' Z' : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {ω : W ⟶ W'} {α : X ⟶ X'}
  {β : Y ⟶ Y'} {γ : Z ⟶ Z'}

/-- **Descent of weak homotopy equivalences.** Let a homotopy pullback square of Kan complexes map
to another one. If the map of the bases and its base change along a map that meets every path
component are weak homotopy equivalences, so is the map of the spaces over the bases. -/
theorem isWeakEquivalence_of_isHomotopyPullback [SSet.KanComplex W] [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] [SSet.KanComplex W'] [SSet.KanComplex X']
    [SSet.KanComplex Y'] [SSet.KanComplex Z'] (h : IsHomotopyPullback a b f g)
    (h' : IsHomotopyPullback a' b' f' g') (hs : Function.Surjective (SSet.mapπ₀ g))
    (hω : IsWeakEquivalence ω) (hβ : IsWeakEquivalence β) (hγ : IsWeakEquivalence γ)
    (ha : a ≫ α = ω ≫ a') (hb : b ≫ β = ω ≫ b') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    IsWeakEquivalence α := by
  have := kanComplex_stdSimplex_zero.{u}
  refine isWeakEquivalence_of_hoFibres hγ hf fun c => ?_
  obtain ⟨y, hy⟩ := hs (SSet.π₀.mk c)
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  rw [SSet.mapπ₀_mk] at hy
  refine ⟨g.app (op ⦋0⦌) y, hy.symm, SSet.const y ≫ g, SSet.const y ≫ g ≫ γ, by simp,
    SSet.const_comp _ _, ?_⟩
  have hu := TangleGeneral.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback h
    (m := (SSet.const y : Δ[0] ⟶ Y)) (Category.id_comp _).symm
  have hu' := TangleGeneral.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback h'
    (m := (SSet.const y : Δ[0] ⟶ Y) ≫ β) (m' := SSet.const y ≫ g ≫ γ) (by simp [hg])
  have hv := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hω (isWeakEquivalence_id Δ[0])
    hβ hb (g := SSet.const y) (g' := SSet.const y ≫ β) (by simp)
  refine hu.of_comp_left ?_
  have e := hv.comp hu'
  rw [hoPullback.map_comp] at e ⊢
  rwa [hoPullback.map_congr _ _ ha rfl hg]

end Spaces

section Diagrams

variable {J : Type*} [Category J] {E' E B' B : J ⥤ SSet.{u}} {p : E' ⟶ E} {q : E' ⟶ B'}
  {r : E ⟶ B} {s : B' ⟶ B}
  (h : ∀ j, IsHomotopyPullback (p.app j) (q.app j) (r.app j) (s.app j))
  (hs : ∀ j, Function.Surjective (SSet.mapπ₀ (s.app j))) (kE' : ∀ j, SSet.KanComplex (E'.obj j))
  (kE : ∀ j, SSet.KanComplex (E.obj j)) (kB' : ∀ j, SSet.KanComplex (B'.obj j))
  (kB : ∀ j, SSet.KanComplex (B.obj j))

include h hs kE' kE kB' kB

/-- A structure map of a diagram over a base is a weak homotopy equivalence when those of the base,
of a cover of the base and of the base change to it are. -/
theorem isWeakEquivalence_map_of_cover {x y : J} (i : x ⟶ y) (hE' : IsWeakEquivalence (E'.map i))
    (hB' : IsWeakEquivalence (B'.map i)) (hB : IsWeakEquivalence (B.map i)) :
    IsWeakEquivalence (E.map i) := by
  have := kE' x
  have := kE x
  have := kB' x
  have := kB x
  have := kE' y
  have := kE y
  have := kB' y
  have := kB y
  exact isWeakEquivalence_of_isHomotopyPullback (h x) (h y) (hs x) hE' hB' hB
    (p.naturality i).symm (q.naturality i).symm (r.naturality i).symm (s.naturality i).symm

/-- A square of a diagram over a base is a homotopy pullback square when those of the base, of a
cover of the base and of the base change to it are. -/
theorem isHomotopyPullback_map_of_cover {v x y z : J} {i : v ⟶ x} {j : v ⟶ y} {k : x ⟶ z}
    {l : y ⟶ z} (w : E.map i ≫ E.map k = E.map j ≫ E.map l)
    (hE' : IsHomotopyPullback (E'.map i) (E'.map j) (E'.map k) (E'.map l))
    (hB' : IsHomotopyPullback (B'.map i) (B'.map j) (B'.map k) (B'.map l))
    (hB : IsHomotopyPullback (B.map i) (B.map j) (B.map k) (B.map l)) :
    IsHomotopyPullback (E.map i) (E.map j) (E.map k) (E.map l) := by
  have := kE' v
  have := kE v
  have := kB' v
  have := kB v
  have := kE' x
  have := kE x
  have := kB' x
  have := kB x
  have := kE' y
  have := kE y
  have := kB' y
  have := kB y
  have := kE' z
  have := kE z
  have := kB' z
  have := kB z
  have := kanComplex_hoPullback (E'.map k) (E'.map l)
  have := kanComplex_hoPullback (E.map k) (E.map l)
  have := kanComplex_hoPullback (B'.map k) (B'.map l)
  have := kanComplex_hoPullback (B.map k) (B.map l)
  refine IsHomotopyPullback.of_isWeakEquivalence_lift w
    (isWeakEquivalence_of_isHomotopyPullback (h v) ((h x).hoPullback_map (h y) (h z)
      (p.naturality k) (q.naturality k) (r.naturality k) (s.naturality k) (p.naturality l)
      (q.naturality l) (r.naturality l) (s.naturality l)) (hs v) hE'.isWeakEquivalence_lift
      hB'.isWeakEquivalence_lift hB.isWeakEquivalence_lift ?_ ?_ ?_ ?_)
  all_goals
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    refine hoPullback.lift_congr _ ?_ ?_
    all_goals exact (NatTrans.naturality _ _).symm

end Diagrams

section NFold

variable {n : ℕ} {E' E B' B : NUpleSimplicialSpace.{u} n} {p : E' ⟶ E} {q : E' ⟶ B'}
  {r : E ⟶ B} {s : B' ⟶ B}
  (h : ∀ K, IsHomotopyPullback (p.app K) (q.app K) (r.app K) (s.app K))
  (hs : ∀ K, Function.Surjective (SSet.mapπ₀ (s.app K))) (kE : ∀ K, SSet.KanComplex (E.obj K))

include h hs kE

/-- An n-uple simplicial space over an n-fold Segal space is an n-fold Segal space when its base
change to a cover of the base by an n-fold Segal space is one. -/
theorem isNFoldSegal_of_cover (kE' : ∀ K, SSet.KanComplex (E'.obj K))
    (kB' : ∀ K, SSet.KanComplex (B'.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (hE' : IsNFoldSegal E') (hB' : IsNFoldSegal B') (hB : IsNFoldSegal B) : IsNFoldSegal E :=
  ⟨fun i k => ⟨fun _ => kE _, fun m l => isHomotopyPullback_map_of_cover h hs kE' kE kB' kB
      (map_subinterval_comp_map_const (E.slice i k) m l) ((hE'.1 i k).2 m l) ((hB'.1 i k).2 m l)
      ((hB.1 i k).2 m l)⟩,
    fun i k l => isWeakEquivalence_map_of_cover h hs kE' kE kB' kB _ (hE'.2 i k l) (hB'.2 i k l)
      (hB.2 i k l)⟩

/-- **Descent of complete n-fold Segal spaces.** Let n-fold Segal spaces have functorial
completions. An n-uple simplicial space over a complete n-fold Segal space is a complete n-fold
Segal space when its base change to a cover of the base by a complete n-fold Segal space is one. -/
theorem isCompleteNFoldSegal_of_cover
    {L : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} n} {η : 𝟭 _ ⟶ L}
    (hη : ∀ X, IsNFoldSegal X → IsCompletion (η.app X)) (hE' : IsCompleteNFoldSegal E')
    (hB' : IsCompleteNFoldSegal B') (hB : IsCompleteNFoldSegal B) : IsCompleteNFoldSegal E := by
  have kE' : ∀ K, SSet.KanComplex (E'.obj K) := fun K => hE'.2.1 K.unop
  have kB' : ∀ K, SSet.KanComplex (B'.obj K) := fun K => hB'.2.1 K.unop
  have kB : ∀ K, SSet.KanComplex (B.obj K) := fun K => hB.2.1 K.unop
  have sE := isNFoldSegal_of_cover h hs kE kE' kB' kB hE'.1 hB'.1 hB.1
  have w : p ≫ r = q ≫ s := NatTrans.ext (funext fun K => (h K).w)
  have hη' : ∀ X, IsCompleteNFoldSegal X → ∀ K, IsWeakEquivalence ((η.app X).app K) :=
    fun X hX => (hη X hX.1).2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal hX (hη X hX.1).2.1
  refine (isCompleteNFoldSegal_iff_of_levelwise (η.app E) kE (fun K => (hη E sE).2.1.2.1 K.unop)
    fun K => ?_).2 (hη E sE).2.1
  have := kE' K
  have := kE K
  have := kB' K
  have := kB K
  have := (hη E' hE'.1).2.1.2.1 K.unop
  have := (hη E sE).2.1.2.1 K.unop
  have := (hη B' hB'.1).2.1.2.1 K.unop
  have := (hη B hB.1).2.1.2.1 K.unop
  exact isWeakEquivalence_of_isHomotopyPullback (X := E.obj K) (h K)
    (isHomotopyPullback_app_of_isCompletion h (by rw [← L.map_comp, w, L.map_comp])
      (η.naturality p) (η.naturality q) (η.naturality r) (η.naturality s) kE' kE kB' hB
      (hη E' hE'.1) (hη E sE) (hη B' hB'.1) (hη B hB.1) K) (hs K)
    (hη' E' hE' K) (hη' B' hB' K) (hη' B hB K) (NatTrans.congr_app (η.naturality p) K)
    (NatTrans.congr_app (η.naturality q) K) (NatTrans.congr_app (η.naturality r) K)
    (NatTrans.congr_app (η.naturality s) K)

end NFold

end AdditionalLemmas.Completion
