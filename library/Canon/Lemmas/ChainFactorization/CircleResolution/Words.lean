/-
The cyclic bar complex of a dg functor on open surfaces.
-/
import Canon.ChainFactorization.TCFT.ExtendedCategory
import Canon.Lemmas.ChainFactorization.CircleResolution.Comap
import Canon.Lemmas.ChainFactorization.CircleResolution.Cone
import Canon.Lemmas.ChainFactorization.ClosedSector.WordCyclicBar

/-!
# The cyclic bar complex of a dg functor

The rotations of based cyclic words, the discs that merge consecutive letters and the discs that
put in a unit are morphisms of open surfaces.  So the values of every dg functor on open surfaces at
the cyclic words form a cyclic bar complex with units; no comparison maps are needed.

* `ChainFactorization.CircleResolution.wordBar`, `ChainFactorization.CircleResolution.wordBarUnits`.
-/

universe u

open scoped DirectSum

noncomputable section

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The intervals of a based cyclic word. -/
abbrev wordObject (W : ClosedWord L) : Open K d L := openObject (arcs W.1)

/-- A disc between the intervals `A` and `C`. -/
def placeHom (g : Disc L) (A C : List (L × L)) :
    (openObject ((A ++ g.source) ++ C) : Open K d L) ⟶ openObject ((A ++ g.target) ++ C) :=
  permHom (IntervalPerm.swapLast A g.source C) ≫ ((g.weight : K) • discHom g (A ++ C)) ≫
    permHom (IntervalPerm.swapLast A C g.target)

/-- Moving the last interval to the front. -/
def rotHom (W : ClosedWord L) : (wordObject W : Open K d L) ⟶ wordObject W.rot :=
  ((((W.size : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • permHom
    ((IntervalPerm.ofEq W.arcs_eq_dropLast).trans
      ((IntervalPerm.swap _ _).trans (IntervalPerm.ofEq W.arcs_rot.symm)))

/-- Merging the `s` intervals from position `i`. -/
def mergeHom (W : ClosedWord L) (i s : ℕ) (h : 2 ≤ s ∧ i + s ≤ W.size) :
    (wordObject W : Open K d L) ⟶ wordObject (W.merge i s h.2) :=
  ((((i : ℤ) + s * ((W.size : ℤ) - i - s)).negOnePow : ℤˣ) : ℤ) •
    (permHom (IntervalPerm.ofEq (arcs_eq_block W.1 i s (by have := W.length_eq; omega))) ≫
      placeHom (.mult (block W.1 i s)
          (length_block W.1 i s (by have := W.length_eq; omega) h.1))
        (arcs (W.1.take (i + 1))) (arcs (W.1.drop (i + s))) ≫
      permHom (IntervalPerm.ofEq (W.arcs_merge i s h.2)))

/-- Putting in the unit at place `p`. -/
def unitHom (W : ClosedWord L) (p : ℕ) (h : p ≤ W.size) :
    (wordObject W : Open K d L) ⟶ wordObject (W.insertUnit p h) :=
  (((p : ℤ).negOnePow : ℤˣ) : ℤ) •
    (permHom (IntervalPerm.ofEq (show arcs W.1 =
        (arcs (W.1.take (p + 1)) ++ []) ++ arcs (W.1.drop p) by
        rw [List.append_nil, arcs_append_drop W.1 p (by have := W.length_eq; omega)])) ≫
      placeHom (.unit (W.1[p]'(by have := W.length_eq; omega)))
        (arcs (W.1.take (p + 1))) (arcs (W.1.drop p)) ≫
      permHom (IntervalPerm.ofEq (W.arcs_insertUnit p h)))

variable (N : LeftModule.{u, u, u, u} K (Open K d L))

/-- The values at all based cyclic words. -/
abbrev Words : Type u := ⨁ W : ClosedWord L, N.obj (wordObject W)

open Classical in
/-- The summand of a word. -/
def incl (W : ClosedWord L) : N.obj (wordObject W) →ₗ[K] Words N :=
  DirectSum.lof K _ (fun W : ClosedWord L => N.obj (wordObject W)) W

open Classical in
/-- A linear map given on every summand. -/
def onWords {M : Type*} [AddCommGroup M] [Module K M]
    (f : ∀ W : ClosedWord L, N.obj (wordObject W) →ₗ[K] M) : Words N →ₗ[K] M :=
  DirectSum.toModule K _ M f

theorem onWords_incl {M : Type*} [AddCommGroup M] [Module K M]
    (f : ∀ W : ClosedWord L, N.obj (wordObject W) →ₗ[K] M) (W : ClosedWord L)
    (x : N.obj (wordObject W)) : onWords N f (incl N W x) = f W x := by
  classical
  rw [onWords, incl, DirectSum.toModule_lof]

variable {N} in
/-- Two linear maps agree if they do on every summand. -/
theorem words_ext {M : Type*} [AddCommGroup M] [Module K M] {f g : Words N →ₗ[K] M}
    (h : ∀ W x, f (incl N W x) = g (incl N W x)) : f = g := by
  classical
  exact DirectSum.linearMap_ext K fun W => LinearMap.ext (h W)

/-- The internal differential, with the sign of the suspension. -/
def innerD : Module.End K (Words N) :=
  onWords N fun W => ((((W.size : ℤ) - 1).negOnePow : ℤˣ) : ℤ) • (incl N W ∘ₗ N.d (wordObject W))

/-- Moving the last interval to the front. -/
def rotate : Module.End K (Words N) := onWords N fun W => incl N W.rot ∘ₗ N.act (rotHom W)

/-- Merging the `s` intervals from position `i`. -/
def mergeAt (i s : ℕ) : Module.End K (Words N) :=
  onWords N fun W => if h : 2 ≤ s ∧ i + s ≤ W.size then
    incl N (W.merge i s h.2) ∘ₗ N.act (mergeHom W i s h) else 0

/-- Putting in the unit at place `p`. -/
def unitAt (p : ℕ) : Module.End K (Words N) :=
  onWords N fun W => if h : p ≤ W.size then
    incl N (W.insertUnit p h) ∘ₗ N.act (unitHom W p h) else 0

/-- The extended category of the cone of the identity. -/
def coneTheory : UnitalExtendedCalabiYau.{u, u, u} K L d :=
  (extendedCategory K d L).obj ⟨coneModule N, isHSplit_coneModule N⟩

/-- A value in those of the cone. -/
def coneIncl (α : List (L × L)) : N.obj (openObject α) →ₗ[K] (coneTheory N).obj α :=
  LinearMap.inl K (N.obj (openObject α)) (N.obj (openObject α))

theorem coneIncl_injective (α : List (L × L)) : Function.Injective (coneIncl N α) :=
  LinearMap.inl_injective

theorem d_coneIncl (α : List (L × L)) (x : N.obj (openObject α)) :
    (coneTheory N).d α (coneIncl N α x) = coneIncl N α (N.d _ x) :=
  Prod.ext ((congrArg (N.d _ x + ·) (map_zero (degreeSign N.toComplexFamily _))).trans
    (add_zero _)) (map_zero (N.d _))

/-- A morphism acts on the values of the cone as on those in it. -/
theorem coneModule_act {α β : List (L × L)} (φ : (openObject α : Open K d L) ⟶ openObject β)
    (x : N.obj (openObject α)) :
    (coneModule N).act φ (coneIncl N α x) = coneIncl N β (N.act φ x) :=
  Prod.ext rfl (map_zero (N.act φ))

theorem perm_coneIncl {α β : List (L × L)} (σ : IntervalPerm α β) (x : N.obj (openObject α)) :
    (coneTheory N).perm σ (coneIncl N α x) = coneIncl N β (N.act (permHom σ) x) :=
  coneModule_act N (permHom σ) x

theorem place_coneIncl (g : Disc L) (A C : List (L × L))
    (x : N.obj (openObject ((A ++ g.source) ++ C))) :
    (coneTheory N).place g A C (coneIncl N _ x) = coneIncl N _ (N.act (placeHom g A C) x) := by
  have h : ∀ y : N.obj (openObject ((A ++ C) ++ g.source)),
      (coneTheory N).act g (A ++ C) (coneIncl N _ y) =
        coneIncl N _ (N.act ((g.weight : K) • discHom g (A ++ C)) y) := fun y => by
    rw [LinearMap.map_smul₂, map_smul, ← coneModule_act]
    rfl
  rw [UnitalExtendedCalabiYau.place_apply, perm_coneIncl, h, perm_coneIncl, placeHom, N.act_comp,
    N.act_comp]

theorem perm_place_coneIncl (g : Disc L) (A C : List (L × L)) {X Y : List (L × L)}
    (σ : IntervalPerm X ((A ++ g.source) ++ C)) (τ : IntervalPerm ((A ++ g.target) ++ C) Y)
    (x : N.obj (openObject X)) :
    (coneTheory N).perm τ ((coneTheory N).place g A C ((coneTheory N).perm σ (coneIncl N _ x))) =
      coneIncl N _ (N.act (permHom σ ≫ placeHom g A C ≫ permHom τ) x) := by
  rw [perm_coneIncl, place_coneIncl, perm_coneIncl, N.act_comp, N.act_comp]

open Classical in
/-- The values at all words in those of the cone. -/
def toCone : Words N →ₗ[K] (coneTheory N).WordValues :=
  DirectSum.lmap fun W => coneIncl N (arcs W.1)

theorem toCone_incl (W : ClosedWord L) (x : N.obj (wordObject W)) :
    toCone N (incl N W x) = (coneTheory N).wordIncl W (coneIncl N _ x) := by
  classical
  exact DirectSum.lmap_lof _ _ _

theorem toCone_injective : Function.Injective (toCone N) := by
  classical
  exact (DirectSum.lmap_injective _).2 fun W => coneIncl_injective N _

theorem toCone_innerD (x : Words N) :
    toCone N (innerD N x) = (coneTheory N).wordD (toCone N x) := by
  refine LinearMap.congr_fun (f := toCone N ∘ₗ innerD N) (g := (coneTheory N).wordD ∘ₗ toCone N)
    (words_ext fun W x => ?_) x
  simp only [LinearMap.comp_apply, innerD, onWords_incl, toCone_incl,
    UnitalExtendedCalabiYau.wordD_incl, LinearMap.smul_apply, map_zsmul, d_coneIncl]

theorem toCone_rotate (x : Words N) :
    toCone N (rotate N x) = (coneTheory N).wordRot (toCone N x) := by
  refine LinearMap.congr_fun (f := toCone N ∘ₗ rotate N) (g := (coneTheory N).wordRot ∘ₗ toCone N)
    (words_ext fun W x => ?_) x
  simp only [LinearMap.comp_apply, rotate, onWords_incl, toCone_incl,
    UnitalExtendedCalabiYau.wordRot, UnitalExtendedCalabiYau.onWords_incl, LinearMap.smul_apply,
    perm_coneIncl, rotHom, map_zsmul]

theorem toCone_mergeAt (i s : ℕ) (x : Words N) :
    toCone N (mergeAt N i s x) = (coneTheory N).wordOp i s (toCone N x) := by
  refine LinearMap.congr_fun (f := toCone N ∘ₗ mergeAt N i s)
    (g := (coneTheory N).wordOp i s ∘ₗ toCone N) (words_ext fun W x => ?_) x
  simp only [LinearMap.comp_apply, mergeAt, onWords_incl, toCone_incl,
    UnitalExtendedCalabiYau.wordOp, UnitalExtendedCalabiYau.onWords_incl]
  split_ifs with h
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, toCone_incl, mergeHom,
      LinearMap.map_smul_of_tower]
    exact congrArg (fun y => _ • (coneTheory N).wordIncl _ y)
      (perm_place_coneIncl N (.mult _ _) _ _ _ _ x).symm
  · simp

theorem toCone_unitAt (p : ℕ) (x : Words N) :
    toCone N (unitAt N p x) = (coneTheory N).wordUnit p (toCone N x) := by
  refine LinearMap.congr_fun (f := toCone N ∘ₗ unitAt N p)
    (g := (coneTheory N).wordUnit p ∘ₗ toCone N) (words_ext fun W x => ?_) x
  simp only [LinearMap.comp_apply, unitAt, onWords_incl, toCone_incl,
    UnitalExtendedCalabiYau.wordUnit, UnitalExtendedCalabiYau.onWords_incl]
  split_ifs with h
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, toCone_incl, unitHom,
      LinearMap.map_smul_of_tower]
    exact congrArg (fun y => _ • (coneTheory N).wordIncl _ y)
      (perm_place_coneIncl N (.unit _) _ _ _ _ x).symm
  · simp

open Classical in
/-- The component at a word. -/
def component (W : ClosedWord L) : Words N →ₗ[K] N.obj (wordObject W) :=
  DirectSum.component K _ (fun W : ClosedWord L => N.obj (wordObject W)) W

variable {N} in
theorem ext_component {x y : Words N} (h : ∀ W, component N W x = component N W y) : x = y := by
  classical
  exact DFinsupp.ext h

theorem component_toCone (W : ClosedWord L) (x : Words N) :
    DirectSum.component K _ (fun W : ClosedWord L => (coneTheory N).obj (arcs W.1)) W
      (toCone N x) = coneIncl N _ (component N W x) := by
  classical
  exact DirectSum.lmap_apply (fun W : ClosedWord L => coneIncl N (arcs W.1)) x W

/-- The values at words of `n` intervals. -/
def wordLength (n : ℕ) : Submodule K (Words N) :=
  ⨅ W : ClosedWord L, ⨅ (_ : W.size ≠ n), LinearMap.ker (component N W)

theorem comap_wordLength (n : ℕ) :
    ((coneTheory N).wordLength n).comap (toCone N) = wordLength N n := by
  ext x
  simp only [wordLength, UnitalExtendedCalabiYau.wordLength, Submodule.mem_comap,
    Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall₂_congr fun W _ => ?_
  rw [component_toCone]
  exact map_eq_zero_iff _ (coneIncl_injective N _)

theorem incl_mem (W : ClosedWord L) (x : N.obj (wordObject W)) :
    incl N W x ∈ wordLength N W.size := by
  rw [← comap_wordLength, Submodule.mem_comap, toCone_incl]
  exact (coneTheory N).wordIncl_mem W _

theorem isInternal_wordLength : DirectSum.IsInternal (wordLength N) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun n => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    refine ext_component fun W => ?_
    simp only [wordLength, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    rw [map_zero]
    by_cases h : W.size = n
    · have : (⨆ (m) (_ : m ≠ n), wordLength N m) ≤ LinearMap.ker (component N W) :=
        iSup₂_le fun m hm => iInf₂_le W (h ▸ fun e => hm e.symm)
      exact this hx'
    · exact hx W h
  · induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of W y => exact Submodule.mem_iSup_of_mem W.size (incl_mem N W y)
    | add y z hy hz => exact add_mem (hy trivial) (hz trivial)

/-- **The cyclic bar complex of a dg functor on open surfaces.** -/
def wordBar : CyclicBar K (Words N) :=
  (coneTheory N).wordCyclicBar.comap (toCone N) (toCone_injective N)
    (by
      have h : (fun n => ((coneTheory N).wordCyclicBar.V n).comap (toCone N)) = wordLength N :=
        funext (comap_wordLength N)
      rw [h]
      exact isInternal_wordLength N)
    (toCone_innerD N) (toCone_rotate N) (toCone_mergeAt N)

/-- Its units. -/
def wordBarUnits : (wordBar N).Units :=
  (coneTheory N).wordUnits.comap (toCone_unitAt N)

end ChainFactorization.CircleResolution
