import Canon.AlgebraicTopology.CellularHomology.Basic
import Canon.AlgebraicTopology.Spectrum.Symmetric.NaiveHomotopyGroups
import Canon.Lemmas.ComplementaryLemmas.SymmetricProducts.Iterate

/-!
# The unstable homotopy groups of a symmetric spectrum

The groups `π_{k+n}(Xₙ)` of a symmetric spectrum of spaces, with the stabilisation maps and the
actions of the symmetric groups, form a system in the sense of `LevelHomotopy`.

## Main results

* `ComplementaryLemmas.SymmetricProducts.levelHomotopy`: the system of the groups `π_{k+n}(Xₙ)`.
-/

universe u

open CategoryTheory OnePoint SymmetricSpectrum ComplementaryLemmas.LoopRep Equiv.Perm

noncomputable section

namespace ComplementaryLemmas.SymmetricProducts

variable (X : SymmetricSpectrum.{u}) (k : ℤ)

/-- The group `π_{k+n}(Xₙ)`, the trivial group if `k + n < 2`. -/
abbrev LevelGroup (n : ℕ) : Type u :=
  ∀ d : {d : ℕ // (d : ℤ) + 2 = k + n}, Additive (HomotopyGroup (Fin (d.1 + 2)) (X.X n) (X.base n))

/-- The stabilisation `π_{k+n}(Xₙ) → π_{k+n+1}(Xₙ₊₁)`. -/
def levelStep (n : ℕ) : LevelGroup X k n →+ LevelGroup X k (n + 1) where
  toFun x
    | ⟨0, _⟩ => 0
    | ⟨d + 1, h⟩ => (stabilizationHom X.base X.σ X.kcont_σ X.σ_base X.σ_infty d n).toAdditive
        (x ⟨d, by push_cast at h; omega⟩)
  map_zero' := funext fun d => by
    obtain ⟨_ | d, h⟩ := d
    · rfl
    · exact map_zero _
  map_add' x y := funext fun d => by
    obtain ⟨_ | d, h⟩ := d
    · exact (add_zero _).symm
    · exact map_add _ _ _

/-- The element of `π_{d+2}(Xₙ)` of a loop, written additively. -/
abbrev ofLoop {d n : ℕ} (p : GenLoop (Fin (d + 2)) (X.X n) (X.base n)) :
    Additive (HomotopyGroup (Fin (d + 2)) (X.X n) (X.base n)) :=
  Additive.ofMul (loopClass p)

/-- A permutation of the level as an endomorphism of `π_{d+2}(Xₙ)`. -/
def actHom {n : ℕ} (g : Equiv.Perm (Fin n)) (d : ℕ) :
    Additive (HomotopyGroup (Fin (d + 2)) (X.X n) (X.base n)) →+
      Additive (HomotopyGroup (Fin (d + 2)) (X.X n) (X.base n)) :=
  (HomotopyGroup.mapHom (X.act n g : C(X.X n, X.X n)) (X.act_base n g) (d + 1)).toAdditive

theorem actHom_ofLoop {n d : ℕ} (g : Equiv.Perm (Fin n))
    (p : GenLoop (Fin (d + 2)) (X.X n) (X.base n)) :
    actHom X g d (ofLoop X p) = ofLoop X (actLoop X g p) :=
  rfl

theorem exists_ofLoop {n d : ℕ} (a : Additive (HomotopyGroup (Fin (d + 2)) (X.X n) (X.base n))) :
    ∃ p, ofLoop X p = a :=
  Quotient.exists_rep a

/-- The symmetric group acts on `π_{k+n}(Xₙ)` through the level. -/
def levelAct (n : ℕ) : Representation ℤ (Equiv.Perm (Fin n)) (LevelGroup X k n) where
  toFun g := (AddMonoidHom.mk' (fun (x : LevelGroup X k n) d => actHom X g d.1 (x d)) fun x y =>
    funext fun d => map_add _ _ _).toIntLinearMap
  map_one' := LinearMap.ext fun x => funext fun d => by
    change actHom X 1 d.1 (x d) = x d
    obtain ⟨p, hp⟩ := exists_ofLoop X (x d)
    rw [← hp, actHom_ofLoop]
    refine congrArg (ofLoop X) (GenLoop.ext _ _ fun t => ?_)
    change X.act n 1 (p t) = p t
    rw [map_one]
    rfl
  map_mul' g h := LinearMap.ext fun x => funext fun d => by
    change actHom X (g * h) d.1 (x d) = actHom X g d.1 (actHom X h d.1 (x d))
    obtain ⟨p, hp⟩ := exists_ofLoop X (x d)
    rw [← hp, actHom_ofLoop, actHom_ofLoop, actHom_ofLoop]
    refine congrArg (ofLoop X) (GenLoop.ext _ _ fun t => ?_)
    change X.act n (g * h) (p t) = X.act n g (X.act n h (p t))
    rw [map_mul]
    rfl

/-- The functor `n ↦ π_{k+n}(Xₙ)`. -/
def levelFunctor : ℕ ⥤ AddCommGrpCat.{u} :=
  Functor.ofSequence (X := fun n => AddCommGrpCat.of (LevelGroup X k n)) fun n =>
    AddCommGrpCat.ofHom (levelStep X k n)

/-- The iterated stabilisation of a loop, with the new coordinates of the cube before the two last
places of its dimension. -/
def iterLevel {d n : ℕ} (p : GenLoop (Fin (d + 2)) (X.X n) (X.base n)) :
    ∀ j, GenLoop (Fin (d + j + 2)) (X.X (n + j)) (X.base (n + j))
  | 0 => p
  | j + 1 => stabLoop (iterLevel p j)

theorem iterLevel_apply {d n : ℕ} (p : GenLoop (Fin (d + 2)) (X.X n) (X.base n)) (j : ℕ)
    (t : Fin (d + j + 2) → unitInterval) :
    iterLevel X p j t = stabLoops p j (t ∘ Fin.cast (Nat.add_right_comm d 2 j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : Fin.last (d + j + 2) =
        Fin.cast (Nat.add_right_comm d 2 (j + 1)) (Fin.last (d + 2 + j)) :=
      Fin.ext (Nat.add_right_comm d j 2)
    exact congrArg₂ (fun w s => X.σ (n + j) w (circleCoord.1 (t s))) (ih (Fin.init t)) h

/-- The transition maps of the functor are the iterated stabilisations. -/
theorem levelFunctor_map_apply {n d : ℕ} (j : ℕ) (hd : (d : ℤ) + 2 = k + n) (x : LevelGroup X k n)
    (p : GenLoop (Fin (d + 2)) (X.X n) (X.base n)) (hp : x ⟨d, hd⟩ = ofLoop X p)
    (hj : ((d + j : ℕ) : ℤ) + 2 = k + (n + j : ℕ)) :
    ((levelFunctor X k).map (homOfLE (Nat.le_add_right n j)) x : LevelGroup X k (n + j))
      ⟨d + j, hj⟩ = ofLoop X (iterLevel X p j) := by
  induction j with
  | zero =>
    have h := congrArg (fun f : AddCommGrpCat.of (LevelGroup X k n) ⟶
      AddCommGrpCat.of (LevelGroup X k n) => f x) ((levelFunctor X k).map_id n)
    exact (congrFun h ⟨d, hd⟩).trans hp
  | succ j ih =>
    have hj' : ((d + j : ℕ) : ℤ) + 2 = k + (n + j : ℕ) := by push_cast at hj ⊢; omega
    have h : (levelFunctor X k).map (homOfLE (Nat.le_add_right n (j + 1))) =
        (levelFunctor X k).map (homOfLE (Nat.le_add_right n j)) ≫
          AddCommGrpCat.ofHom (levelStep X k (n + j)) := by
      rw [← Functor.ofSequence_map_homOfLE_succ (X := fun n => AddCommGrpCat.of (LevelGroup X k n))
        (fun n => AddCommGrpCat.ofHom (levelStep X k n)) (n + j)]
      exact (levelFunctor X k).map_comp (homOfLE (Nat.le_add_right n j))
        (homOfLE (Nat.le_succ (n + j)))
    rw [h]
    exact congrArg (stabilizationHom X.base X.σ X.kcont_σ X.σ_base X.σ_infty (d + j)
      (n + j)).toAdditive (ih hj')

theorem levelAct_apply {n d : ℕ} (hd : (d : ℤ) + 2 = k + n) (g : Equiv.Perm (Fin n))
    (x : LevelGroup X k n) (p : GenLoop (Fin (d + 2)) (X.X n) (X.base n))
    (hp : x ⟨d, hd⟩ = ofLoop X p) : levelAct X k n g x ⟨d, hd⟩ = ofLoop X (actLoop X g p) :=
  congrArg (actHom X g d) hp

/-- **The unstable homotopy groups of a symmetric spectrum of spaces.** The groups `π_{k+n}(Xₙ)`,
trivial for `k + n < 2`, with stabilisation and the actions of the symmetric groups on the levels,
obey the sign law `g_* ι x = sgn(g) sgn(s) ι s_* x` for `g` extending `s`. -/
def levelHomotopy : LevelHomotopy.{u} where
  levels := levelFunctor X k
  act := levelAct X k
  act_map {n m} h s g hg x := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    by_cases hk : k + n < 2
    · have hx : x = 0 := funext fun d => absurd d.2 (by omega)
      rw [hx, map_zero, map_zero, map_zero, map_zero, smul_zero]
    obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) + 2 = k + n := ⟨(k + n - 2).toNat, by omega⟩
    refine funext fun ⟨e, he⟩ => ?_
    obtain rfl : e = d + j := by push_cast at he; omega
    obtain ⟨p, hp⟩ := exists_ofLoop X ((x : LevelGroup X k n) ⟨d, hd⟩)
    refine (levelAct_apply X k he g _ _ (levelFunctor_map_apply X k j hd x p hp.symm he)).trans ?_
    have h' := levelFunctor_map_apply X k j hd _ _ (levelAct_apply X k hd s x p hp.symm) he
    refine Eq.trans ?_ (congrArg (((sign g * sign s : ℤˣ) : ℤ) • ·) h').symm
    exact congrArg Additive.ofMul (loopClass_actLoop X (Nat.add_right_comm d 2 j) p s g hg _ _
      (iterLevel_apply X p j) (iterLevel_apply X _ j))

end ComplementaryLemmas.SymmetricProducts
