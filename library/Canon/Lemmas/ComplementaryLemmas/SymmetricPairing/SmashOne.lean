import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.Universal

/-!
# The smash product of one symmetric spectrum

The smash product of a single symmetric spectrum of spaces is that spectrum.

## Main results

* `ComplementaryLemmas.Multimorphism.smashOneIso`: the isomorphism.
-/

open CategoryTheory OnePoint Topology

noncomputable section

universe u

namespace ComplementaryLemmas.Multimorphism

variable (A : SymmetricSpectrum.{u})

/-- A point of a level, at an equal level. -/
def atLevel {a b : ℕ} (h : a = b) (x : A.X a) : A.X b := h ▸ x

/-- One block is the whole. -/
theorem blocks_one {a : ℕ} (h : ∑ _ : Fin 1, a = a) (i : Fin 1) (j : Fin a) :
    blocks (fun _ => a) h ⟨i, j⟩ = j := by
  obtain rfl := Subsingleton.elim 0 i
  refine Fin.ext ?_
  simp [blocks]

/-- One block is the whole. -/
theorem blocks_one_symm {a : ℕ} (h : ∑ _ : Fin 1, a = a) (j : Fin a) :
    (blocks (fun _ => a) h).symm j = ⟨0, j⟩ :=
  (Equiv.symm_apply_eq _).2 (blocks_one h 0 j).symm

/-- Nothing has to be moved behind the only block. -/
theorem blockInsert_one {a c : ℕ} (h : ∑ _ : Fin 1, a = a) (h' : ∑ _ : Fin 1, c = c) :
    blockInsert (fun _ => a) (fun _ => c) h h' = 1 := by
  refine Equiv.ext fun j => ?_
  induction j using Fin.addCases with
  | left j =>
    simp only [blockInsert, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl, blocks_one_symm]
    exact blocks_one _ 0 _
  | right j =>
    simp only [blockInsert, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, blocks_one_symm]
    exact blocks_one _ 0 _

/-- One number, given as a family. -/
theorem exists_eq_const (d : Fin 1 → ℕ) {n : ℕ} (h : ∑ i, d i = n) : d = fun _ => n :=
  funext fun i => by
    rw [← h, Fin.sum_univ_one]
    exact congrArg d (Subsingleton.elim i 0)

/-- The multimorphism `A → A`. -/
def single : Multimorphism (fun _ : Fin 1 => A) A where
  map d n h x := atLevel A (by rwa [Fin.sum_univ_one] at h) (x 0)
  kcont_map d n h := by
    obtain rfl := exists_eq_const d h
    exact (continuous_apply 0).continuousGeneratedBy
  map_base d n h x i hx := by
    obtain rfl := exists_eq_const d h
    obtain rfl := Subsingleton.elim 0 i
    exact hx
  map_act d n h x γ := by
    obtain rfl := exists_eq_const d h
    refine congrArg (fun g => A.act n g (x 0)) (Equiv.ext fun j => ?_)
    rw [Equiv.permCongr_apply, blocks_one_symm]
    exact (blocks_one h 0 _).symm
  map_σ d m n k h h' x v := by
    obtain rfl := exists_eq_const d h
    obtain rfl := exists_eq_const m h'
    rw [blockInsert_one, map_one]
    refine congrArg (fun w : Fin k → ℝ =>
      SymmetricSpectrum.iterStructureMap A.base A.σ n k (x 0) (w : sphere k)) (funext fun t => ?_)
    exact congrArg v (blocks_one h' 0 t)

variable {A}

/-- The map of symmetric spectra that a multimorphism out of one of them gives. -/
def ofSingle {Z : SymmetricSpectrum.{u}} (b : Multimorphism (fun _ : Fin 1 => A) Z) : A ⟶ Z where
  app n := ⟨fun x => b.map (fun _ => n) n (Fin.sum_univ_one _) fun _ => x,
    have := A.cg n
    continuous_from_uCompactlyGeneratedSpace _ fun K f => b.kcont_map (fun _ => n) n _
      ⟨fun k _ => f k, continuous_pi fun _ => f.continuous⟩⟩
  base n := b.map_base _ _ _ _ 0 rfl
  act n γ x := by
    refine (b.map_act (fun _ => n) n _ (fun _ => x) fun _ => γ).trans
      (congrArg (fun g => Z.act n g _) (Equiv.ext fun j => ?_))
    rw [Equiv.permCongr_apply, blocks_one_symm]
    exact blocks_one _ 0 _
  σ n x t := by
    induction t using OnePoint.rec with
    | infty =>
      exact (b.map_base (fun _ => n + 1) (n + 1) _ _ 0 (A.σ_infty n x)).trans (Z.σ_infty n _).symm
    | coe v =>
      have h := b.map_σ (fun _ => n) (fun _ => 1) n 1 (Fin.sum_univ_one _) (Fin.sum_univ_one _)
        (fun _ => x) v
      rw [blockInsert_one, map_one] at h
      have e : (fun _ => v (Fin.last 0)) = v := funext fun i => congrArg v (Subsingleton.elim _ i)
      have e' (B : SymmetricSpectrum.{u}) (y : B.X n) :
          SymmetricSpectrum.iterStructureMap B.base B.σ n 1 y (v : sphere 1) = B.σ n y v :=
        congrArg (fun w : Fin 1 → ℝ => B.σ n y (w : sphere 1)) e
      refine Eq.trans (congrArg (b.map (fun _ => n + 1) (n + 1) _) (funext fun i => ?_))
        (h.trans (e' Z _))
      rw [← e' A x]
      exact congrArg (fun w : Fin 1 → ℝ =>
        SymmetricSpectrum.iterStructureMap A.base A.σ n 1 x (w : sphere 1))
          (funext fun a => congrArg v (Subsingleton.elim _ _))

/-- A multimorphism out of one symmetric spectrum is the map of symmetric spectra. -/
theorem single_comp_ofSingle {Z : SymmetricSpectrum.{u}}
    (b : Multimorphism (fun _ : Fin 1 => A) Z) : (single A).comp (ofSingle b) = b := by
  refine ext_map fun d n h x => ?_
  obtain rfl := exists_eq_const d h
  refine congrArg (b.map _ n _) (funext fun i => ?_)
  obtain rfl := Subsingleton.elim 0 i
  rfl

variable (A)

/-- **The smash product of one symmetric spectrum** is that spectrum. -/
def smashOneIso : smash (fun _ : Fin 1 => A) ≅ A where
  hom := (single A).desc
  inv := ofSingle (universal _)
  hom_inv_id := hom_ext ((comp_comp _ _ _).symm.trans (single_comp_ofSingle _))
  inv_hom_id := rfl

end ComplementaryLemmas.Multimorphism
