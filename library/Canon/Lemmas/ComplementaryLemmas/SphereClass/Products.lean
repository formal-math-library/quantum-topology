import Canon.Lemmas.ComplementaryLemmas.SphereClass.Basic

/-!
# Products of classes on spheres

Let `ι` and `ι'` be sphere classes on `S` and `S'`, for instance on spheres. The classes on `S × S'`
that vanish on both axes are the products of `ι'`, `ι` and a unique class of the point, and the
product of the classes of degree zero on `S` and `S'` that belong to the classes `x` and `y` of the
point is the one that belongs to `x y`.

* `ComplementaryLemmas.SphereClass.IsSphereClass.existsUnique_cross_cross`
* `ComplementaryLemmas.SphereClass.mul_cross`
-/

universe u

open CategoryTheory Opposite TopPair

namespace ComplementaryLemmas.SphereClass

variable {E : MultiplicativeCohomologyTheory.{u}} {S S' : Type} [TopologicalSpace S]
  [TopologicalSpace S']

/-- Products with a class on `S` are natural in the other factor. -/
theorem pull_timesMap_cross {Y Y' : TopCat.{u}} (t : Y ⟶ Y') {n k m : ℤ} (h : n + k = m)
    (ι : (incl.op ⋙ E.A n).obj (op (times pt S))) (x : (incl.op ⋙ E.A k).obj (op Y')) :
    pull E.toCohomologyTheory m (timesMap t S) (cross E Y' h ι x) =
      cross E Y h ι (pull E.toCohomologyTheory k t x) := by
  have e₁ : timesMap t S ≫ timesMap (toPt Y') S = timesMap (toPt Y) S := rfl
  have e₂ : timesMap t S ≫ proj Y' S = proj Y S ≫ t := rfl
  refine (E.map_mul (timesMap t S) h _ _).trans ?_
  refine congrArg₂ (fun q q' => E.mul (times Y S) h q q') ?_ ?_
  · exact (pull_pull E.toCohomologyTheory n _ _ ι).trans
      (congrArg (fun f => pull E.toCohomologyTheory n f ι) e₁)
  · rw [pull_pull, e₂, ← pull_pull]

/-- The product with a sphere class is injective. -/
theorem IsSphereClass.injective_cross {s : S} {n k m : ℤ}
    {ι : (incl.op ⋙ E.A n).obj (op (times pt S))} (hι : IsSphereClass E s ι) (Y : TopCat.{u})
    (h : n + k = m) : Function.Injective (cross E Y h ι) := fun _ y hxy =>
  (hι.existsUnique Y h _ (pull_slice_cross Y h hι.pull_slice y)).unique hxy rfl

/-- The classes on `S × S'` that vanish on `S × s'` and on `s × S'` are the products of the two
sphere classes and a unique class of the point. -/
theorem IsSphereClass.existsUnique_cross_cross {s : S} {s' : S'} {n n' : ℤ}
    {ι : (incl.op ⋙ E.A n).obj (op (times pt S))} {ι' : (incl.op ⋙ E.A n').obj (op (times pt S'))}
    (hι : IsSphereClass E s ι) (hι' : IsSphereClass E s' ι') {i j k : ℤ} (h : n + i = j)
    (h' : n' + j = k) (c : (incl.op ⋙ E.A k).obj (op (times (times pt S) S')))
    (hc : pull E.toCohomologyTheory k (slice (times pt S) s') c = 0)
    (hc' : pull E.toCohomologyTheory k (timesMap (slice pt s) S') c = 0) :
    ∃! z, cross E (times pt S) h' ι' (cross E pt h ι z) = c := by
  obtain ⟨w, rfl, hw⟩ := hι'.existsUnique (times pt S) h' c hc
  have h₀ : pull E.toCohomologyTheory j (slice pt s) w = 0 :=
    (hι'.existsUnique pt h' 0 (map_zero _)).unique ((pull_timesMap_cross _ h' ι' w).symm.trans hc')
      (map_zero _)
  obtain ⟨z, rfl, hz⟩ := hι.existsUnique pt h w h₀
  exact ⟨z, rfl, fun y hy => hz y (hw _ hy)⟩

/-- The product of the classes of degree zero on `S` and `S'` that belong to the classes `x` and `y`
of the point belongs to the class `x y`. -/
theorem mul_cross {n n' k k' l : ℤ} (h : n + k = 0) (h' : n' + k' = 0) (hl : k + k' = l)
    (e : n + l = k') (ι : (incl.op ⋙ E.A n).obj (op (times pt S)))
    (ι' : (incl.op ⋙ E.A n').obj (op (times pt S'))) (x : (incl.op ⋙ E.A k).obj (op pt))
    (y : (incl.op ⋙ E.A k').obj (op pt)) :
    E.mul (times (times pt S) S') (add_zero 0)
        (pull E.toCohomologyTheory 0 (proj (times pt S) S') (cross E pt h ι x))
        (pull E.toCohomologyTheory 0 (timesMap (proj pt S) S') (cross E pt h' ι' y)) =
      cross E (times pt S) h' ι' (cross E pt e ι (E.mul pt hl x y)) := by
  rw [pull_timesMap_cross]
  let Z : TopCat.{u} := times (times pt S) S'
  obtain ⟨a, ha⟩ : ∃ a, pull E.toCohomologyTheory 0 (proj (times pt S) S') (cross E pt h ι x) = a :=
    ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, pull E.toCohomologyTheory n' (timesMap (toPt (times pt S)) S') ι' = b :=
    ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, pull E.toCohomologyTheory k' (proj (times pt S) S')
      (pull E.toCohomologyTheory k' (proj pt S) y) = c := ⟨_, rfl⟩
  have hab : E.mul Z (zero_add n') a b = E.mul Z (add_zero n') b a := by
    rw [E.mul_comm Z (zero_add n') (add_zero n') a b, zero_mul, Int.negOnePow_zero, Units.val_one,
      one_smul]
  have hac : E.mul Z (zero_add k') a c = pull E.toCohomologyTheory k' (proj (times pt S) S')
      (cross E pt e ι (E.mul pt hl x y)) := by
    rw [← ha, ← hc]
    refine (E.map_mul (proj (times pt S) S') (zero_add k') _ _).symm.trans (congrArg _ ?_)
    refine (E.mul_assoc (times pt S) h (zero_add k') hl e _ _ _).trans ?_
    exact congrArg (E.mul (times pt S) e _) (E.map_mul (proj pt S) hl x y).symm
  calc E.mul Z (add_zero 0) _ (E.mul Z h' _ _)
      = E.mul Z (add_zero 0) a (E.mul Z h' b c) := by rw [ha, hb, hc]
    _ = E.mul Z h' (E.mul Z (zero_add n') a b) c := (E.mul_assoc Z _ _ _ _ a b c).symm
    _ = E.mul Z h' (E.mul Z (add_zero n') b a) c := by rw [hab]
    _ = E.mul Z h' b (E.mul Z (zero_add k') a c) := E.mul_assoc Z _ _ _ _ b a c
    _ = _ := by
      rw [hac, ← hb]
      rfl

end ComplementaryLemmas.SphereClass
