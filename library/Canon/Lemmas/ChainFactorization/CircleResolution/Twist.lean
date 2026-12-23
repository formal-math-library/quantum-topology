/-
The part of the cyclic bar differential that merges letters, and its naturality.
-/
import Canon.Lemmas.ChainFactorization.CircleResolution.Words

/-!
# The twist of the cyclic bar complex of a dg functor

The part of the cyclic bar differential that merges letters is natural in the dg functor on open
surfaces.  So its values on identities, in the representable functors, determine it: they are a
matrix of morphisms of open surfaces between the intervals of cyclic words.

* `ChainFactorization.CircleResolution.mergeSum`: the part that merges letters.
* `ChainFactorization.CircleResolution.mapWords_mergeSum`: it is natural.
* `ChainFactorization.CircleResolution.mergeSum_mem`: it lowers the total degree by one.
-/

universe w v₁ v₂ u₁ u₂ u

open scoped DirectSum

noncomputable section

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau

section HomModule

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] [Linear R D] [ChainDGCategory R D]

/-- The dg functor `X ↦ D(c, G X)`, with comparison maps zero. -/
def homModule (c : D) (G : A → D) (map : ∀ X Y : A, (X ⟶ Y) →ₗ[R] (G X ⟶ G Y))
    (map_id : ∀ X, map X X (𝟙 X) = 𝟙 (G X))
    (map_comp : ∀ {X Y Z} (φ : X ⟶ Y) (ψ : Y ⟶ Z), map X Z (φ ≫ ψ) = map X Y φ ≫ map Y Z ψ)
    (map_mem : ∀ {X Y : A} {p : ℤ} {φ : X ⟶ Y}, φ ∈ homDeg X Y p → map X Y φ ∈ homDeg _ _ p)
    (map_d : ∀ {X Y : A} (φ : X ⟶ Y), map X Y (d X Y φ) = d _ _ (map X Y φ)) :
    LeftModule.{w, v₁, u₁, v₂} R A where
  obj X := ModuleCat.of R (c ⟶ G X)
  deg X := homDeg c (G X)
  decomposition X := ChainDGCategory.decomposition c (G X)
  d X := ChainDGCategory.d c (G X)
  d_mem h := ChainDGCategory.d_mem h
  d_d := ChainDGCategory.d_d
  act {X Y} := (Linear.comp (S := R) c (G X) (G Y)).flip ∘ₗ map X Y
  act_mem hφ hx := comp_mem hx (map_mem hφ)
  d_act {X Y p φ} x hφ := by
    change d _ _ (x ≫ map X Y φ) = x ≫ map X Y (d X Y φ) + p.negOnePow • (d _ _ x ≫ map X Y φ)
    rw [d_comp _ (map_mem hφ), map_d]
  act_id x := (congrArg (x ≫ ·) (map_id _)).trans (Category.comp_id x)
  act_comp φ ψ x := (congrArg (x ≫ ·) (map_comp φ ψ)).trans (Category.assoc x _ _).symm
  μ _ _ := 0
  μ_mem _ _ := zero_mem _
  d_μ _ _ := by simp
  μ_act _ _ _ _ := by simp
  μ_assoc _ _ _ := by simp
  μ_braiding _ _ := by simp

/-- The representable functor `Y ↦ A(X, Y)`. -/
def representable (X : A) : LeftModule.{w, v₁, u₁, v₁} R A :=
  homModule X id (fun _ _ => LinearMap.id) (fun _ => rfl) (fun _ _ => rfl) (fun h => h) fun _ => rfl

/-- The identity as a value of the representable functor. -/
def reprId (X : A) : (representable (R := R) X).obj X := 𝟙 X

end HomModule

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}
  (N : LeftModule.{u, u, u, u} K (Open K d L)) {N' : LeftModule.{u, u, u, u} K (Open K d L)}

/-- The part of the cyclic bar differential that merges letters, on words of `n` intervals. -/
def mergeSum (n : ℕ) : Module.End K (Words N) :=
  ∑ s ∈ Finset.Icc 2 n, (wordBar N).slotSum n s 0

theorem boundary_incl_eq (W : ClosedWord L) (x : N.obj (wordObject W)) :
    (wordBar N).boundary (incl N W x) =
      innerD N (incl N W x) + mergeSum N W.size (incl N W x) :=
  (wordBar N).boundary_apply ((comap_wordLength N _).ge (incl_mem N W x))

variable {N}

open Classical in
/-- A family of linear maps on the values at all words. -/
def mapWords (T : ∀ X, N.obj X →ₗ[K] N'.obj X) : Words N →ₗ[K] Words N' :=
  DirectSum.lmap fun W => T (wordObject W)

theorem mapWords_incl (T : ∀ X, N.obj X →ₗ[K] N'.obj X) (W : ClosedWord L)
    (x : N.obj (wordObject W)) : mapWords T (incl N W x) = incl N' W (T _ x) := by
  classical
  exact DirectSum.lmap_lof _ _ _

section Natural

variable {T : ∀ X, N.obj X →ₗ[K] N'.obj X}
  (hT : ∀ {X Y} (φ : X ⟶ Y) (x : N.obj X), T Y (N.act φ x) = N'.act φ (T X x))

include hT

theorem mapWords_rotate (x : Words N) : mapWords T (rotate N x) = rotate N' (mapWords T x) :=
  LinearMap.congr_fun (f := mapWords T ∘ₗ rotate N) (g := rotate N' ∘ₗ mapWords T)
    (words_ext fun W x => by
      simp only [LinearMap.comp_apply, rotate, onWords_incl, mapWords_incl, hT]) x

theorem mapWords_mergeAt (i s : ℕ) (x : Words N) :
    mapWords T (mergeAt N i s x) = mergeAt N' i s (mapWords T x) :=
  LinearMap.congr_fun (f := mapWords T ∘ₗ mergeAt N i s) (g := mergeAt N' i s ∘ₗ mapWords T)
    (words_ext fun W x => by
      simp only [LinearMap.comp_apply, mergeAt, onWords_incl, mapWords_incl]
      split_ifs
      · simp only [LinearMap.comp_apply, mapWords_incl, hT]
      · simp) x

theorem mapWords_rotate_pow (x : Words N) :
    ∀ j : ℕ, mapWords T ((rotate N ^ j) x) = (rotate N' ^ j) (mapWords T x)
  | 0 => rfl
  | j + 1 => by
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, mapWords_rotate hT,
      mapWords_rotate_pow x j]

/-- The merging part of the cyclic bar differential is natural. -/
theorem mapWords_mergeSum (n : ℕ) (x : Words N) :
    mapWords T (mergeSum N n x) = mergeSum N' n (mapWords T x) := by
  simp only [mergeSum, LinearMap.sum_apply, CyclicBar.slotSum_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ =>
    (mapWords_mergeAt hT _ _ _).trans (congrArg _ (mapWords_rotate_pow hT x _))

end Natural

section Degrees

theorem placeHom_mem (g : Disc L) (A C : List (L × L)) :
    (placeHom g A C : (openObject _ : Open K d L) ⟶ _) ∈ homDeg _ _ (g.deg d) := by
  have h := comp_mem (closedDegZero_permHom (IntervalPerm.swapLast A g.source C)).1
    (comp_mem (Submodule.smul_mem _ (g.weight : K) (discHom_mem (K := K) (d := d) g (A ++ C)))
      (closedDegZero_permHom (IntervalPerm.swapLast A C g.target)).1)
  rwa [zero_add, add_zero] at h

theorem rotHom_mem (W : ClosedWord L) :
    (rotHom W : (wordObject W : Open K d L) ⟶ _) ∈ homDeg _ _ 0 :=
  zsmul_mem (closedDegZero_permHom _).1 _

theorem mergeHom_mem (W : ClosedWord L) (i s : ℕ) (h : 2 ≤ s ∧ i + s ≤ W.size) :
    (mergeHom W i s h : (wordObject W : Open K d L) ⟶ _) ∈ homDeg _ _ ((s : ℤ) - 2) := by
  have hl := W.length_eq
  refine zsmul_mem ?_ _
  have h' := comp_mem (closedDegZero_permHom (K := K) (d := d) (IntervalPerm.ofEq
      (arcs_eq_block W.1 i s (by omega)))).1
    (comp_mem (placeHom_mem (K := K) (d := d) (.mult (block W.1 i s)
        (length_block W.1 i s (by omega) h.1)) (arcs (W.1.take (i + 1))) (arcs (W.1.drop (i + s))))
      (closedDegZero_permHom (IntervalPerm.ofEq (W.arcs_merge i s h.2))).1)
  have e : (block W.1 i s).length = s + 1 := by
    rw [block, List.length_take, List.length_drop]
    omega
  rw [Disc.deg, e, zero_add, add_zero, Nat.cast_succ, add_sub_assoc] at h'
  exact h'

variable (N) in
/-- The values of total degree `q`, a word of `n` intervals having degree `n - 1`. -/
def totalDeg (q : ℤ) : Submodule K (Words N) :=
  ⨅ W : ClosedWord L, (N.deg (wordObject W) (q + 1 - W.size)).comap (component N W)

theorem mem_totalDeg {q : ℤ} {x : Words N} :
    x ∈ totalDeg N q ↔ ∀ W, component N W x ∈ N.deg (wordObject W) (q + 1 - W.size) := by
  simp only [totalDeg, Submodule.mem_iInf, Submodule.mem_comap]

variable (N) in
theorem component_incl_self (W : ClosedWord L) (x : N.obj (wordObject W)) :
    component N W (incl N W x) = x := by
  classical
  exact DirectSum.lof_apply (M := fun W : ClosedWord L => N.obj (wordObject W)) K W x

variable (N) in
theorem component_incl_of_ne {V W : ClosedWord L} (h : V ≠ W) (x : N.obj (wordObject V)) :
    component N W (incl N V x) = 0 := by
  classical
  exact DirectSum.of_eq_of_ne (β := fun W : ClosedWord L => N.obj (wordObject W)) _ _ _ h.symm

theorem incl_mem_totalDeg {q : ℤ} {W : ClosedWord L} {x : N.obj (wordObject W)}
    (hx : x ∈ N.deg (wordObject W) (q + 1 - W.size)) : incl N W x ∈ totalDeg N q :=
  mem_totalDeg.2 fun V => by
    rcases eq_or_ne W V with rfl | h
    · rwa [component_incl_self]
    · rw [component_incl_of_ne N h]
      exact zero_mem _

/-- A linear map shifts total degrees if it does on the summands. -/
theorem map_totalDeg {q p : ℤ} {F : Words N →ₗ[K] Words N'}
    (h : ∀ W, ∀ x ∈ N.deg (wordObject W) (q + 1 - W.size), F (incl N W x) ∈ totalDeg N' p)
    {x : Words N} (hx : x ∈ totalDeg N q) : F x ∈ totalDeg N' p := by
  classical
  rw [← DirectSum.sum_support_of x, map_sum]
  exact sum_mem fun W _ => h W _ (mem_totalDeg.1 hx W)

theorem rotate_mem {q : ℤ} {x : Words N} (hx : x ∈ totalDeg N q) : rotate N x ∈ totalDeg N q :=
  map_totalDeg (fun W x hx => by
    rw [rotate, onWords_incl]
    refine incl_mem_totalDeg ?_
    have h := N.act_mem (rotHom_mem W) hx
    rwa [add_zero, ← W.size_rot] at h) hx

theorem mergeAt_mem {q : ℤ} {x : Words N} (i s : ℕ) (hx : x ∈ totalDeg N q) :
    mergeAt N i s x ∈ totalDeg N (q - 1) :=
  map_totalDeg (fun W x hx => by
    rw [mergeAt, onWords_incl]
    split_ifs with h
    · refine incl_mem_totalDeg ?_
      have h' := N.act_mem (mergeHom_mem W i s h) hx
      have e := W.size_merge (by omega) h.2
      have e' : q - 1 + 1 - ((W.merge i s h.2).size : ℤ) = q + 1 - W.size + (s - 2) := by omega
      rwa [e']
    · exact zero_mem _) hx

theorem mergeSum_mem {q : ℤ} {x : Words N} (n : ℕ) (hx : x ∈ totalDeg N q) :
    mergeSum N n x ∈ totalDeg N (q - 1) := by
  have hr : ∀ j : ℕ, (rotate N ^ j) x ∈ totalDeg N q := fun j => by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact rotate_mem ih
  simp only [mergeSum, LinearMap.sum_apply, CyclicBar.slotSum_apply]
  exact sum_mem fun s _ => sum_mem fun p _ => mergeAt_mem _ _ (hr _)

end Degrees

end ChainFactorization.CircleResolution
