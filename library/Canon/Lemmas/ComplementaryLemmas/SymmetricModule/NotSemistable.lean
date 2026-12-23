import Canon.Lemmas.ComplementaryLemmas.SymmetricModule.SphereSemistable
import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Universal

/-!
# A symmetric spectrum that is not semistable

The products `Sⁿ × ⋯ × Sⁿ` of `n` spheres of dimension `n`, permuted with their coordinates, form a
symmetric spectrum. It is not semistable: an injection moves the class of the circle in the first
factor of level one to another factor.

## Main definitions and results

* `ComplementaryLemmas.powerSpectrum`: the spectrum.
* `ComplementaryLemmas.not_isSemistable_powerSpectrum`
-/

open CategoryTheory OnePoint SymmetricRingSpectrum SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas

namespace PowerSpectrum

/-- The sphere spectrum. -/
abbrev S : SymmetricSpectrum.{0} := forgetToSpectrum.obj sphereSpectrum

/-- A coordinate of a point of `Sⁿ × ⋯ × Sⁿ`, the basepoint beyond the last one. -/
def coord (i : ℕ) {n : ℕ} (x : Fin n → S.X n) : S.X n :=
  if h : i < n then x ⟨i, h⟩ else S.base n

/-- The structure map, the basepoint in the new factor. -/
def str (n : ℕ) (x : Fin n → S.X n) (t : sphere 1) : Fin (n + 1) → S.X (n + 1) :=
  fun i => S.σ n (coord i x) t

theorem coord_str (i n : ℕ) (x : Fin n → S.X n) (t : sphere 1) :
    coord i (str n x t) = S.σ n (coord i x) t := by
  by_cases h : i < n + 1
  · exact dif_pos h
  · refine (dif_neg h).trans ?_
    rw [coord, dif_neg (by omega)]
    exact (S.σ_base n t).symm

theorem ext_coord {n : ℕ} {x y : Fin n → S.X n} (h : ∀ i, coord i x = coord i y) : x = y :=
  funext fun i => (dif_pos i.2).symm.trans ((h i).trans (dif_pos i.2))

instance (n : ℕ) : CompactSpace (S.X n) := inferInstanceAs (CompactSpace (sphere n))

instance (n : ℕ) : T2Space (S.X n) := inferInstanceAs (T2Space (sphere n))

theorem continuous_coord (i n : ℕ) : Continuous fun x : Fin n → S.X n => coord i x := by
  by_cases h : i < n
  · simp only [coord, dif_pos h]
    exact continuous_apply _
  · simp only [coord, dif_neg h]
    exact continuous_const

/-- The permutations of the factors and of the coordinates of the spheres. -/
def permute {n : ℕ} (γ : Equiv.Perm (Fin n)) (x : Fin n → S.X n) : Fin n → S.X n :=
  fun i => S.act n γ (x (γ.symm i))

theorem continuous_permute {n : ℕ} (γ : Equiv.Perm (Fin n)) : Continuous (permute γ) :=
  continuous_pi fun _ => (S.act n γ).continuous.comp (continuous_apply _)

theorem permute_mul {n : ℕ} (γ τ : Equiv.Perm (Fin n)) (x : Fin n → S.X n) :
    permute (γ * τ) x = permute γ (permute τ x) := by
  funext i
  change S.act n (γ * τ) _ = S.act n γ (S.act n τ _)
  rw [map_mul]
  rfl

theorem permute_one {n : ℕ} (x : Fin n → S.X n) : permute 1 x = x := by
  funext i
  change S.act n 1 _ = _
  rw [map_one]
  rfl

theorem coord_base (i n : ℕ) : coord i (fun _ : Fin n => S.base n) = S.base n := by
  simp only [coord, dite_eq_ite, ite_self]

theorem coord_of_le {i n : ℕ} (h : n ≤ i) (x : Fin n → S.X n) : coord i x = S.base n :=
  dif_neg (not_lt.2 h)

theorem coord_permute {n : ℕ} (γ : Equiv.Perm (Fin n)) (x : Fin n → S.X n) (i : Fin n) :
    coord i (permute γ x) = S.act n γ (coord (γ.symm i) x) :=
  (dif_pos i.2).trans (congrArg (S.act n γ)
    (dif_pos (t := fun h => x ⟨γ.symm i, h⟩) (γ.symm i).2).symm)

theorem iterStructureMap_base (n m : ℕ) (p : sphere m) :
    iterStructureMap S.base S.σ n m (S.base n) p = S.base (n + m) :=
  (map_iterStructureMap (A := fun _ => PUnit) (a := fun _ => ⟨⟩) (σ := fun _ _ _ => ⟨⟩)
    (fun j _ => S.base j) (fun _ => rfl) (fun j _ t => (S.σ_base j t).symm) n m ⟨⟩ p).symm

theorem coord_iterStructureMap (i n m : ℕ) (x : Fin n → S.X n) (p : sphere m) :
    coord i (iterStructureMap (fun _ _ => S.base _) str n m x p) =
      iterStructureMap S.base S.σ n m (coord i x) p :=
  map_iterStructureMap (A := fun n => Fin n → S.X n) (fun _ => coord i)
    (coord_base i) (fun n => coord_str i n) n m x p

theorem equivariant (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)) (x : Fin n → S.X n)
    (p : sphere m) : iterStructureMap (fun _ _ => S.base _) str n m (permute γ x)
      (sphereAct m τ p) = permute (Equiv.Perm.blockSum n m (γ, τ))
        (iterStructureMap (fun _ _ => S.base _) str n m x p) :=
  ext_coord fun i => by
    rw [coord_iterStructureMap]
    by_cases hi : i < n + m
    · obtain ⟨i, rfl⟩ : ∃ j : Fin (n + m), (j : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
      rw [coord_permute, coord_iterStructureMap]
      induction i using Fin.addCases with
      | left i =>
        have h : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.castAdd m i) =
            Fin.castAdd m (γ.symm i) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.blockSum]
        rw [h]
        exact (congrArg (fun y => iterStructureMap S.base S.σ n m y _) (coord_permute γ x i)).trans
          (S.equivariant n m γ τ _ p)
      | right i =>
        have h : (Equiv.Perm.blockSum n m (γ, τ)).symm (Fin.natAdd n i) =
            Fin.natAdd n (τ.symm i) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.blockSum]
        rw [h]
        rw [coord_of_le (by simp), coord_of_le (by simp), iterStructureMap_base,
          iterStructureMap_base]
        exact (S.act_base _ _).symm
    · rw [coord_of_le (by omega), iterStructureMap_base, coord_of_le (not_lt.1 hi)]

end PowerSpectrum

open PowerSpectrum in
/-- **The symmetric spectrum** with the levels `Sⁿ × ⋯ × Sⁿ`, `n` factors. -/
def powerSpectrum : SymmetricSpectrum.{0} where
  X n := Fin n → S.X n
  cg n := inferInstance
  wh _ _ f := (isCompact_range f.continuous).isClosed
  base n _ := S.base n
  act n :=
    { toFun γ :=
        { toFun := permute γ
          invFun := permute γ⁻¹
          left_inv x := by rw [← permute_mul, inv_mul_cancel, permute_one]
          right_inv x := by rw [← permute_mul, mul_inv_cancel, permute_one]
          continuous_toFun := continuous_permute γ
          continuous_invFun := continuous_permute γ⁻¹ }
      map_one' := Homeomorph.ext permute_one
      map_mul' γ τ := Homeomorph.ext (permute_mul γ τ) }
  act_base n γ := funext fun _ => S.act_base n γ
  σ := str
  kcont_σ n K f := continuous_pi fun i => S.kcont_σ n ⟨fun l => (coord i (f l).1, (f l).2),
    ((continuous_coord i n).comp (continuous_fst.comp f.continuous)).prodMk
      (continuous_snd.comp f.continuous)⟩
  σ_base n t := ext_coord fun i => by
    rw [coord_str, coord_base, coord_base]
    exact S.σ_base n t
  σ_infty n x := funext fun i => S.σ_infty n _
  equivariant := equivariant

namespace PowerSpectrum

variable {k : ℤ}

/-- A coordinate of a loop. -/
def coordRep (i : ℕ) (p : LoopRep powerSpectrum k) : LoopRep S k where
  level := p.level
  dim := p.dim
  dim_eq := p.dim_eq
  loop := ⟨(ContinuousMap.mk (coord i) (continuous_coord i p.level)).comp p.loop.1, fun t ht =>
    (congrArg (coord i) (p.loop.2 t ht)).trans (coord_base i _)⟩

theorem coordRep_stab (i : ℕ) (p : LoopRep powerSpectrum k) (m : ℕ) :
    coordRep i (p.stab m) = (coordRep i p).stab m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine Eq.trans ?_ (congrArg (fun q => q.stab 1) ih)
    exact congrArg (fun q => ((coordRep i p).stab (m + 1)).withLoop q) (GenLoop.ext _ _ fun t =>
      coord_str i _ _ _)

theorem cls_coordRep_congr (i : ℕ) {p q : LoopRep powerSpectrum k} (h : p.cls = q.cls) :
    (coordRep i p).cls = (coordRep i q).cls :=
  LoopRep.eq_of_cls_eq (fun p => (coordRep i p).cls) (fun p =>
    (congrArg LoopRep.cls (coordRep_stab i p 1)).trans (LoopRep.cls_stab _ _))
    (fun _ _ ⟨r, ⟨H⟩, h⟩ => by
      subst h
      exact LoopRep.cls_eq_of_homotopic ⟨(coordRep i (LoopRep.withLoop _ r)).loop,
        ⟨H.compContinuousMap ⟨_, continuous_coord i _⟩⟩, rfl⟩) h

/-- The circle in the one factor of level one. -/
def circleRep : LoopRep powerSpectrum 0 where
  level := 1
  dim := 1
  dim_eq := rfl
  loop := ⟨ContinuousMap.pi fun _ => ((unitLoop sphereSpectrum).stab 1).loop.1, fun t ht =>
    funext fun _ => ((unitLoop sphereSpectrum).stab 1).loop.2 t ht⟩

end PowerSpectrum

open PowerSpectrum in
/-- **A class that is not fixed:** the successor moves the circle in the first factor to the
second. -/
theorem injectionRep_successor_ne :
    injectionRep powerSpectrum 0 successor circleRep.cls ≠ circleRep.cls := fun h => by
  have hs : Equiv.Perm.sign (finRotate 3) = 1 := (sign_finRotate 3).trans neg_one_sq
  have e : ((circleRep.stab 2).perm (finRotate 3)).cls = circleRep.cls :=
    (((injectionRep_cls successor circleRep 2 (finRotate 3) fun j => by fin_cases j; rfl).trans
      (congrArg (fun s : ℤˣ => (s : ℤ) • _) hs)).trans (one_smul ℤ _)).symm.trans h
  have h' := cls_coordRep_congr 0 e
  rw [LoopRep.cls_eq_zero _ (Nat.succ_pos 2) fun t => ?_] at h'
  · refine ringOne_sphere_ne_zero (Eq.trans ?_ h'.symm)
    exact (LoopRep.cls_stab _ 1).symm
  · have h₂ : ∀ t, (coordRep 2 (circleRep.stab 2)).loop t =
        S.base (coordRep 2 (circleRep.stab 2)).level := by
      rw [coordRep_stab]
      exact LoopRep.stab_loop_eq (coordRep 2 circleRep)
        (fun t => coord_of_le one_le_two (circleRep.loop t)) 2
    exact (coord_permute (n := 3) (finRotate 3) ((circleRep.stab 2).loop t) 0).trans
      ((congrArg (S.act 3 (finRotate 3)) (h₂ t)).trans (S.act_base _ _))

/-- **The spectrum is not semistable.** -/
theorem not_isSemistable_powerSpectrum : ¬ powerSpectrum.IsSemistable := fun h =>
  injectionRep_successor_ne (injectionRep_of_isSemistable h 0 successor _)

end ComplementaryLemmas
