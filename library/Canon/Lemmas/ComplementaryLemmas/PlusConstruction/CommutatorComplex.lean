/-
Two-dimensional complexes whose loops are commutators of one another.
-/
import Canon.Lemmas.ComplementaryLemmas.PlusConstruction.CommutatorLoop
import Canon.Lemmas.Topology.PathSquare
import Mathlib.Topology.Homotopy.Contractible

/-!
# Complexes of commutators

For two maps `a` and `b` of a set to itself there is a space with a loop `x i` for every element of
the set and a square for every element, which deforms the loop `x i` to the commutator of the loops
`x (a i)` and `x (b i)`.

A map from this space to any space that takes every loop `x i` to a null-homotopic loop is
null-homotopic (`ComplementaryLemmas.CommutatorComplex.nullhomotopic_of_loop`).  The squares turn null
homotopies of the loops `x (a i)` and `x (b i)` into one of `x i`, and the outcome does not depend
on the null homotopies, so doing this twice gives null homotopies that fit together.
-/

open scoped unitInterval
open Set

universe u

namespace ComplementaryLemmas

variable {ι : Type u} (a b : ι → ι)

/-- The identifications of the squares: the two sides are one point, and the top edge is the
commutator of two of the bottom edges. -/
inductive CommutatorComplex.Rel : (Σ _ : ι, I × I) → (Σ _ : ι, I × I) → Prop
  | side (i j : ι) (s s' t t' : I) (h : s = 0 ∨ s = 1) (h' : s' = 0 ∨ s' = 1) :
    Rel ⟨i, s, t⟩ ⟨j, s', t'⟩
  | fst (i : ι) (s : I) (h : roundSnd s = 0 ∨ roundSnd s = 1) :
    Rel ⟨i, s, 1⟩ ⟨a i, roundFst s, 0⟩
  | snd (i : ι) (s : I) (h : roundFst s = 0 ∨ roundFst s = 1) :
    Rel ⟨i, s, 1⟩ ⟨b i, roundSnd s, 0⟩

/-- The space with a loop for every `i` and a square that deforms it to the commutator of the loops
of `a i` and `b i`. -/
def CommutatorComplex : Type u :=
  Quot (CommutatorComplex.Rel a b)

namespace CommutatorComplex

/-- The quotient topology. -/
instance : TopologicalSpace (CommutatorComplex a b) :=
  inferInstanceAs (TopologicalSpace (Quot (Rel a b)))

/-- The points of the squares. -/
def mk (i : ι) (s t : I) : CommutatorComplex a b :=
  Quot.mk _ ⟨i, s, t⟩

/-- The points of a square depend continuously on their coordinates. -/
theorem continuous_mk (i : ι) : Continuous fun p : I × I => mk a b i p.1 p.2 :=
  continuous_quot_mk.comp (@continuous_sigmaMk ι (fun _ => I × I) _ i)

/-- All points on the sides of the squares agree. -/
theorem mk_side (i j : ι) {s s' : I} (t t' : I) (h : s = 0 ∨ s = 1) (h' : s' = 0 ∨ s' = 1) :
    mk a b i s t = mk a b j s' t' :=
  Quot.sound (.side i j s s' t t' h h')

/-- **Maps out of the complex**: maps of the squares that respect the identifications. -/
theorem exists_continuousMap {Z : Type*} [TopologicalSpace Z] (g : ι → C(I × I, Z))
    (hside : ∀ i j s s' t t', (s = 0 ∨ s = 1) → (s' = 0 ∨ s' = 1) → g i (s, t) = g j (s', t'))
    (hfst : ∀ i s, (roundSnd s = 0 ∨ roundSnd s = 1) → g i (s, 1) = g (a i) (roundFst s, 0))
    (hsnd : ∀ i s, (roundFst s = 0 ∨ roundFst s = 1) → g i (s, 1) = g (b i) (roundSnd s, 0)) :
    ∃ f : C(CommutatorComplex a b, Z), ∀ i s t, f (mk a b i s t) = g i (s, t) := by
  refine ⟨⟨Quot.lift (fun p => g p.1 p.2) ?_, ?_⟩, fun i s t => rfl⟩
  · rintro _ _ (⟨i, j, s, s', t, t', h, h'⟩ | ⟨i, s, h⟩ | ⟨i, s, h⟩)
    · exact hside i j s s' t t' h h'
    · exact hfst i s h
    · exact hsnd i s h
  · exact continuous_quot_lift _ (continuous_sigma_iff.2 fun i => (g i).continuous)

/-- The loop of an element of the set. -/
def loop (i₀ i : ι) : Path (mk a b i₀ 0 0) (mk a b i₀ 0 0) where
  toFun s := mk a b i s 0
  continuous_toFun := (continuous_mk a b i).comp (continuous_id.prodMk continuous_const)
  source' := mk_side a b i i₀ 0 0 (.inl rfl) (.inl rfl)
  target' := mk_side a b i i₀ 0 0 (.inr rfl) (.inl rfl)

/-- The square of an element of the set, as a family of loops. -/
def levelLoop (i₀ i : ι) (t : I) : Path (mk a b i₀ 0 0) (mk a b i₀ 0 0) where
  toFun s := mk a b i s t
  continuous_toFun := (continuous_mk a b i).comp (continuous_id.prodMk continuous_const)
  source' := mk_side a b i i₀ t 0 (.inl rfl) (.inl rfl)
  target' := mk_side a b i i₀ t 0 (.inr rfl) (.inl rfl)

/-- The upper edge of a square is a commutator. -/
theorem levelLoop_one (i₀ i : ι) :
    levelLoop a b i₀ i 1 = commutatorLoop (loop a b i₀ (a i)) (loop a b i₀ (b i)) := by
  ext s
  rcases roundFst_or_roundSnd s with h | h
  · rw [commutatorLoop_eq_fst _ _ h]
    exact Quot.sound (.fst i s h)
  · rw [commutatorLoop_eq_snd _ _ h]
    exact Quot.sound (.snd i s h)

/-- The image of a commutator is the commutator of the images. -/
theorem map_commutatorLoop {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {x : X}
    (α β : Path x x) {f : X → Z} (hf : Continuous f) :
    (commutatorLoop α β).map hf = commutatorLoop (α.map hf) (β.map hf) := by
  simp [commutatorLoop, Path.map_trans]

/-- The square deforms a loop to the commutator of two loops. -/
def square (i₀ i : ι) : Path (loop a b i₀ i)
    (commutatorLoop (loop a b i₀ (a i)) (loop a b i₀ (b i))) where
  toFun := levelLoop a b i₀ i
  continuous_toFun := Path.continuous_uncurry_iff.1
    ((continuous_mk a b i).comp continuous_swap)
  source' := rfl
  target' := levelLoop_one a b i₀ i

variable {a b} {Z : Type*} [TopologicalSpace Z]

/-- **A map that is trivial on the loops is null-homotopic.** -/
theorem nullhomotopic_of_loop (f : C(CommutatorComplex a b, Z)) (i₀ : ι)
    (hf : ∀ i, ((loop a b i₀ i).map f.continuous).Homotopic (Path.refl _)) :
    f.Nullhomotopic := by
  set z : Z := f (mk a b i₀ 0 0)
  let α : ι → Path z z := fun i => (loop a b i₀ i).map f.continuous
  let H : ∀ i, Path (α i) (commutatorLoop (α (a i)) (α (b i))) := fun i =>
    { toFun := fun t => (levelLoop a b i₀ i t).map f.continuous
      continuous_toFun := Path.continuous_uncurry_iff.1
        (f.continuous.comp ((continuous_mk a b i).comp continuous_swap))
      source' := rfl
      target' := by
        rw [levelLoop_one, map_commutatorLoop] }
  let F := fun i => (hf i).some
  let N₀ : ∀ i, Path (α i) (Path.refl z) := fun i =>
    { toFun := (F i).eval
      continuous_toFun := Path.continuous_uncurry_iff.1 (F i).continuous
      source' := (F i).eval_zero
      target' := (F i).eval_one }
  let R : (∀ i, Path (α i) (Path.refl z)) → ∀ i,
      Path (commutatorLoop (α (a i)) (α (b i))) (Path.refl z) := fun N i =>
    (((N (a i)).prod (N (b i))).map (commutatorMap z).continuous).cast rfl
      commutatorLoop_refl_refl.symm
  let N₁ : ∀ i, Path (α i) (Path.refl z) := fun i => (H i).trans (R N₀ i)
  have hR : ∀ i, (R N₁ i).Homotopic (R N₀ i) := fun i =>
    (commutatorMap_homotopic _ _ _ _).pathCast _ _
  choose K hK0 hK1 hKl hKr using fun i => Path.Homotopic.exists_square (bot := H i)
    (right := R N₁ i) (left := N₁ i) (top := Path.refl (Path.refl z))
    (((Path.Homotopic.refl (H i)).hcomp (hR i)).trans (Path.Homotopic.trans_refl (N₁ i)).symm)
  let g : ι → C(I × I, C(I, Z)) := fun i => ContinuousMap.curry
    ⟨fun p => K i (p.1.2, p.2) p.1.1, continuous_eval.comp (((K i).continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_fst.comp continuous_fst))⟩
  have hg : ∀ i s t u, g i (s, t) u = K i (t, u) s := fun i s t u => rfl
  have hend : ∀ i s t, (s = 0 ∨ s = 1) → g i (s, t) = ContinuousMap.const I z := by
    intro i s t h
    ext u
    rw [hg]
    rcases h with rfl | rfl
    · exact (K i (t, u)).source
    · exact (K i (t, u)).target
  obtain ⟨G, hG⟩ := exists_continuousMap a b g
    (fun i j s s' t t' h h' => (hend i s t h).trans (hend j s' t' h').symm)
    (fun i s h => by
      ext u
      rw [hg, hg, hKr, hKl]
      exact commutatorLoop_eq_fst _ _ h)
    (fun i s h => by
      ext u
      rw [hg, hg, hKr, hKl]
      exact commutatorLoop_eq_snd _ _ h)
  refine ⟨z, ⟨⟨⟨fun p => G p.2 p.1, by fun_prop⟩, fun x => ?_, fun x => ?_⟩⟩⟩
  · obtain ⟨⟨i, s, t⟩, rfl⟩ := Quot.exists_rep x
    change G (mk a b i s t) 0 = f (mk a b i s t)
    rw [hG, hg, hK0]
    rfl
  · obtain ⟨⟨i, s, t⟩, rfl⟩ := Quot.exists_rep x
    change G (mk a b i s t) 1 = z
    rw [hG, hg, hK1]
    rfl

end CommutatorComplex

end ComplementaryLemmas
