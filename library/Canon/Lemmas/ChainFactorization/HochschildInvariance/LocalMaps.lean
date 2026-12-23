/-
Maps of morphisms that respect the ends, on tensors of paths.
-/
import Canon.Lemmas.ChainFactorization.HochschildInvariance.HomotopyInverse

/-!
# Local maps on Hochschild chains

Maps of morphisms that respect the ends and shift degrees act on Hochschild chains, through tensors
of arrows; so does the map of an A∞ functor.

* `ChainFactorization.lettersMap_mem_hochschildChains`,
  `ChainFactorization.letterMap_mem_hochschildChains`: local maps on Hochschild chains.
* `ChainFactorization.loopMap_mem`: the map of an A∞ functor.
-/

universe w u u'

open CategoryTheory GradedLinearQuiver Quiver TensorAlgebra

namespace ChainFactorization

noncomputable section

variable {K : Type w} [CommRing K] {Q : GradedLinearQuiver.{w, u} K}
  {R : GradedLinearQuiver.{w, u'} K}

variable (Q) in
/-- The combinations of paths from `X` to `Y` whose suspended degree is `m`. -/
def pathChains (X Y : Q.Obj) (m : ℤ) : Submodule K (TensorAlgebra K (Arrows Q)) :=
  Submodule.span K {w | ∃ t : Path X Y, shiftedSign t = m ∧ w = pathWord t}

theorem pathWord_mem_pathChains {X Y : Q.Obj} (t : Path X Y) :
    pathWord t ∈ pathChains Q X Y (shiftedSign t) :=
  Submodule.subset_span ⟨t, rfl, rfl⟩

theorem mul_ι_mem_pathChains {X Y Z : Q.Obj} {m n : ℤ} {x : TensorAlgebra K (Arrows Q)}
    (hx : x ∈ pathChains Q X Y m) {y : Arrows Q} (hy : y ∈ arrowsDeg Q Y Z n) :
    x * ι K y ∈ pathChains Q X Z (m + n - 1) := by
  obtain ⟨y, hy, rfl⟩ := hy
  refine (Submodule.span_le.2 ?_ : pathChains Q X Y m ≤
    (pathChains Q X Z (m + n - 1)).comap (LinearMap.mulRight K (ι K (arrowsIncl Q Y Z y)))) hx
  rintro _ ⟨t, rfl, rfl⟩
  refine Submodule.subset_span ⟨t.cons ⟨n, y, hy⟩, ?_, rfl⟩
  simp only [shiftedSign, pathDeg, Path.length_cons, Nat.cast_add, Nat.cast_one]
  ring

theorem ι_mul_mem_hochschildChains {X Y : Q.Obj} {m n : ℤ} {x : TensorAlgebra K (Arrows Q)}
    (hx : x ∈ pathChains Q Y X m) {y : Arrows Q} (hy : y ∈ arrowsDeg Q X Y n) :
    ι K y * x ∈ hochschildChains Q (-(m + n)) := by
  obtain ⟨y, hy, rfl⟩ := hy
  refine (Submodule.span_le.2 ?_ : pathChains Q Y X m ≤
    (hochschildChains Q (-(m + n))).comap (LinearMap.mulLeft K (ι K (arrowsIncl Q X Y y)))) hx
  rintro _ ⟨t, rfl, rfl⟩
  refine Submodule.subset_span ⟨X, (Path.nil.cons (⟨n, y, hy⟩ : X ⟶ Y)).comp t, ?_, ?_, ?_⟩
  · rw [Path.length_comp, Path.length_cons]
    omega
  · simp only [shiftedSign, pathDeg, pathDeg_comp, Path.length_comp, Path.length_cons,
      Path.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    ring
  · rw [pathWord_comp, pathWord, pathWord, one_mul]
    rfl

theorem shiftedSign_cons {X Y Z : Q.Obj} (t : Path X Y) (e : Y ⟶ Z) :
    shiftedSign (t.cons e) = shiftedSign t + e.1 - 1 := by
  simp only [shiftedSign, pathDeg, Path.length_cons, Nat.cast_add, Nat.cast_one]
  ring

variable {a b h : Arrows Q →ₗ[K] Arrows R} {τ : Q.Obj → R.Obj} {j : ℤ}

theorem lettersMap_mem_pathChains (ha : RespectsEnds a τ 0) {X Y : Q.Obj} (t : Path X Y) :
    lettersMap a (pathWord t) ∈ pathChains R (τ X) (τ Y) (shiftedSign t) := by
  induction t with
  | nil => exact (map_one (lettersMap a)).symm ▸ pathWord_mem_pathChains (.nil : Path (τ X) (τ X))
  | cons t e ih =>
    rw [pathWord, map_mul, letter, LinearMap.comp_apply, lettersMap_ι, shiftedSign_cons]
    simpa only [add_zero] using mul_ι_mem_pathChains ih (ha _ _ _ _ (arrowsIncl_mem e))

theorem letterMap_mem_pathChains (ha : RespectsEnds a τ 0) (hb : RespectsEnds b τ 0)
    (hh : RespectsEnds h τ j) {X Y : Q.Obj} (t : Path X Y) :
    letterMap a b h (pathWord t) ∈ pathChains R (τ X) (τ Y) (shiftedSign t + j) := by
  induction t with
  | nil => exact (letterMap_one a b h).symm ▸ zero_mem _
  | cons t e ih =>
    rw [pathWord, letterMap_mul, letter, LinearMap.comp_apply, lettersMap_ι, letterMap_ι,
      shiftedSign_cons]
    refine add_mem ?_ ?_
    · convert mul_ι_mem_pathChains (lettersMap_mem_pathChains ha t)
        (hh _ _ _ _ (arrowsIncl_mem e)) using 2
      ring
    · convert mul_ι_mem_pathChains ih (hb _ _ _ _ (arrowsIncl_mem e)) using 2
      ring

/-- A property of Hochschild chains, checked on closed paths that begin with an arrow. -/
theorem hochschildChains_le {m : ℤ} {S : Submodule K (TensorAlgebra K (Arrows Q))}
    (h : ∀ (X Y : Q.Obj) (e : X ⟶ Y) (t : Path Y X), -(shiftedSign t + e.1) = m →
      pathWord ((Path.nil.cons e).comp t) ∈ S) : hochschildChains Q m ≤ S := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨X, t, ht, hm, rfl⟩
  obtain ⟨Z, e, t, rfl⟩ := exists_eq_cons_comp t ht
  refine h _ _ e t ?_
  rw [← hm]
  simp only [shiftedSign, pathDeg, pathDeg_comp, Path.length_comp, Path.length_cons,
    Path.length_nil, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  ring

theorem lettersMap_mem_hochschildChains (ha : RespectsEnds a τ 0) {m : ℤ}
    {x : TensorAlgebra K (Arrows Q)} (hx : x ∈ hochschildChains Q m) :
    lettersMap a x ∈ hochschildChains R m := by
  refine (hochschildChains_le fun X Y e t hm => ?_ : hochschildChains Q m ≤
    (hochschildChains R m).comap (lettersMap a).toLinearMap) hx
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, pathWord_comp, map_mul, pathWord, pathWord,
    one_mul, letter, LinearMap.comp_apply, lettersMap_ι, ← hm]
  simpa only [add_zero] using ι_mul_mem_hochschildChains (lettersMap_mem_pathChains ha t)
    (ha _ _ _ _ (arrowsIncl_mem e))

theorem letterMap_mem_hochschildChains (ha : RespectsEnds a τ 0) (hb : RespectsEnds b τ 0)
    (hh : RespectsEnds h τ j) {m : ℤ} {x : TensorAlgebra K (Arrows Q)}
    (hx : x ∈ hochschildChains Q m) : letterMap a b h x ∈ hochschildChains R (m - j) := by
  refine (hochschildChains_le fun X Y e t hm => ?_ : hochschildChains Q m ≤
    (hochschildChains R (m - j)).comap (letterMap a b h)) hx
  rw [Submodule.mem_comap, pathWord_comp, letterMap_mul, pathWord, pathWord, one_mul, letter,
    LinearMap.comp_apply, lettersMap_ι, letterMap_ι, ← hm]
  refine add_mem ?_ ?_
  · convert ι_mul_mem_hochschildChains (letterMap_mem_pathChains ha hb hh t)
      (ha _ _ _ _ (arrowsIncl_mem e)) using 2
    ring
  · convert ι_mul_mem_hochschildChains (lettersMap_mem_pathChains hb t)
      (hh _ _ _ _ (arrowsIncl_mem e)) using 2
    ring

variable {A : AInfinityCategory Q} {B : AInfinityCategory R} (F : AInfinityFunctor A B)

theorem mapArrow_mem {X Y : Q.Obj} (t : Path X Y) : arrowsIncl R _ _ (F.map t) ∈
    arrowsDeg R (F.obj X) (F.obj Y) (shiftedSign t + 1) := by
  convert arrowsIncl_mem (mapArrow F t) using 2
  simp only [shiftedSign]
  ring

theorem blockWord_mem_pathChains {X Y : Q.Obj} (t : Path X Y) :
    blockWord F t ∈ pathChains R (F.obj X) (F.obj Y) (shiftedSign t) := by
  refine path_induction (P := fun Y t =>
    blockWord F t ∈ pathChains R (F.obj X) (F.obj Y) (shiftedSign t)) ?_ (fun Y Z t e ih => ?_) t
  · exact pathWord_mem_pathChains .nil
  · rw [blockWord_cons]
    refine splitSum_mem _ t fun U a b hab => ?_
    have hd : shiftedSign (t.cons e) = shiftedSign a + (shiftedSign (b.cons e) + 1) - 1 := by
      rw [shiftedSign_cons, shiftedSign_cons, ← hab, shiftedSign_comp]
      ring
    rw [hd]
    exact mul_ι_mem_pathChains (ih U a (length_le_of_comp_eq hab)) (mapArrow_mem F (b.cons e))

/-- **The map of an A∞ functor** respects the degrees of Hochschild chains. -/
theorem loopMap_mem {m : ℤ} {x : TensorAlgebra K (Arrows Q)} (hx : x ∈ hochschildChains Q m) :
    loopMap F x ∈ hochschildChains R m := by
  refine (hochschildChains_le fun X Y e t hm => ?_ : hochschildChains Q m ≤
    (hochschildChains R m).comap (loopMap F)) hx
  rw [Submodule.mem_comap, loopMap_pathWord F _ (by rw [Path.length_comp, Path.length_cons]; omega),
    loopImage]
  refine splitSum_mem _ _ fun Z P x h₁ => splitSum_mem _ P fun W u v h₂ => ?_
  rw [loopTerm]
  split_ifs
  · exact zero_mem _
  · have hd : m = -(shiftedSign v + (shiftedSign (x.comp u) + 1)) := by
      have h := congrArg shiftedSign h₁
      rw [← h₂, shiftedSign_comp, shiftedSign_comp, shiftedSign_comp, shiftedSign_single] at h
      rw [← hm, shiftedSign_comp]
      omega
    rw [hd]
    exact zsmul_mem (ι_mul_mem_hochschildChains (blockWord_mem_pathChains F v)
      (mapArrow_mem F (x.comp u))) _

end

end ChainFactorization
