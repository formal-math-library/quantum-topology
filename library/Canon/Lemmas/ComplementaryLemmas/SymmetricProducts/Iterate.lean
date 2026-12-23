import Canon.Lemmas.ComplementaryLemmas.SymmetricPairing.LoopRep
import Canon.Lemmas.ComplementaryLemmas.SymmetricProducts.CubeSign
import Canon.Lemmas.FoundationalLemmas.SymmetricRing.Perm

/-!
# Iterated stabilisation of a loop in a symmetric spectrum

For a loop `p : (Iᵈ, ∂Iᵈ) → (Xₙ, *)` in a symmetric spectrum of spaces, the `j`-fold stabilisation
is `σʲ ∘ (p ∧ Sʲ)`. A permutation of the level that extends a permutation of the first `n` places
acts on it through the first `n` places and, up to its sign, not at all through the others.

## Main results

* `ComplementaryLemmas.SymmetricProducts.stabLoops_apply`: the iterated stabilisation through the
  iterated structure map.
* `ComplementaryLemmas.SymmetricProducts.loopClass_actLoop`:
  `γ_* ιʲ x = sgn(γ) sgn(σ) ιʲ σ_* x` if `γ` extends `σ`.
-/

universe u

open OnePoint SymmetricSpectrum ComplementaryLemmas.LoopRep Equiv.Perm FurtherTheory.StableConjugation
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.SymmetricProducts

/-- The cube collapsed to the sphere of the same dimension, the point `0` in dimension zero. -/
def cubeSphere : ∀ j : ℕ, (Fin j → I) → sphere j
  | 0, _ => ((0 : Fin 0 → ℝ) : sphere 0)
  | j + 1, t => cubeToSphere j t

theorem cubeSphere_eq_coe_iff (j : ℕ) (t : Fin j → I) (a : Fin j → ℝ) :
    cubeSphere j t = (a : sphere j) ↔
      ∀ i, circleCoord.1 (t i) = ((fun _ => a i : Fin 1 → ℝ) : sphere 1) := by
  cases j with
  | zero => exact iff_of_true (congrArg (fun b : Fin 0 → ℝ => (b : sphere 0))
      (Subsingleton.elim 0 a)) fun i => i.elim0
  | succ j => exact cubeToSphere_eq_coe_iff j t a

theorem cubeSphere_eq_infty_iff (j : ℕ) (t : Fin j → I) :
    cubeSphere j t = ∞ ↔ t ∈ Cube.boundary (Fin j) := by
  cases j with
  | zero => exact iff_of_false (coe_ne_infty _) fun ⟨i, _⟩ => i.elim0
  | succ j => exact cubeToSphere_eq_infty_iff j t

/-- Permuting the coordinates of the sphere permutes those of the cube. -/
theorem sphereAct_cubeSphere {j : ℕ} (τ : Equiv.Perm (Fin j)) (t : Fin j → I) :
    sphereAct j τ (cubeSphere j t) = cubeSphere j (t ∘ τ.symm) := by
  generalize hx : cubeSphere j t = x
  symm
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨i, hi⟩ := (cubeSphere_eq_infty_iff j t).1 hx
    exact (cubeSphere_eq_infty_iff j _).2 ⟨τ i, by simpa using hi⟩
  | coe a =>
    exact (cubeSphere_eq_coe_iff j _ (coordAct j τ a)).2 fun i =>
      (cubeSphere_eq_coe_iff j _ _).1 hx (τ.symm i)

variable (X : SymmetricSpectrum.{u})

/-- The iterated stabilisation is the iterated structure map on the loop and the sphere. -/
theorem stabLoops_apply {d n : ℕ} (p : GenLoop (Fin d) (X.X n) (X.base n)) (j : ℕ)
    (t : Fin (d + j) → I) :
    stabLoops p j t = iterStructureMap X.base X.σ n j (p fun i => t (Fin.castAdd j i))
      (cubeSphere j fun i => t (Fin.natAdd d i)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    generalize hx : cubeSphere (j + 1) (fun i => t (Fin.natAdd d i)) = x
    induction x using OnePoint.rec with
    | infty =>
      obtain ⟨i, hi⟩ := (cubeSphere_eq_infty_iff _ _).1 hx
      exact (stabLoops p (j + 1)).2 t ⟨_, hi⟩
    | coe v =>
      have h := (cubeSphere_eq_coe_iff _ _ _).1 hx
      have h' : cubeSphere j (fun i => Fin.init t (Fin.natAdd d i)) =
          ((Fin.init v : Fin j → ℝ) : sphere j) :=
        (cubeSphere_eq_coe_iff _ _ _).2 fun i => h i.castSucc
      change X.σ (n + j) (stabLoops p j (Fin.init t)) (circleCoord.1 (t (Fin.last (d + j)))) =
        X.σ (n + j) (iterStructureMap X.base X.σ n j _ ((Fin.init v : Fin j → ℝ) : sphere j)) _
      rw [ih, h']
      exact congrArg (X.σ (n + j) _) (h (Fin.last j))

/-- The image of a loop under a permutation of the level. -/
def actLoop {d n : ℕ} (γ : Equiv.Perm (Fin n)) (p : GenLoop (Fin d) (X.X n) (X.base n)) :
    GenLoop (Fin d) (X.X n) (X.base n) :=
  ⟨⟨fun t => X.act n γ (p t), (X.act n γ).continuous.comp p.1.continuous⟩,
    fun t ht => (congrArg (X.act n γ) (p.2 t ht)).trans (X.act_base n γ)⟩

/-- A permutation that extends one of the first `n` places is a block sum. -/
theorem exists_eq_blockSum {n j : ℕ} (s : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin (n + j)))
    (h : ∀ i, g (Fin.castAdd j i) = Fin.castAdd j (s i)) :
    ∃ r : Equiv.Perm (Fin j), g = blockSum n j (s, r) := by
  have hp : ∀ i, finSumFinEquiv.symm.permCongr g (Sum.inl i) = Sum.inl (s i) := fun i => by
    rw [Equiv.permCongr_apply, Equiv.symm_symm, finSumFinEquiv_apply_left, h,
      finSumFinEquiv_symm_apply_castAdd]
  have hm : Set.MapsTo (finSumFinEquiv.symm.permCongr g) (Set.range Sum.inl)
      (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨s i, (hp i).symm⟩
  obtain ⟨⟨s', r⟩, hr⟩ := mem_sumCongrHom_range_of_perm_mapsTo_inl hm
  have hs : s' = s := Equiv.ext fun i => by
    have := hp i
    rw [← hr] at this
    exact Sum.inl_injective this
  subst hs
  refine ⟨r, (finSumFinEquiv.symm.permCongr).injective ?_⟩
  rw [← hr]
  ext x
  simp [blockSum]

theorem sign_blockSum {n j : ℕ} (s : Equiv.Perm (Fin n)) (r : Equiv.Perm (Fin j)) :
    sign (blockSum n j (s, r)) = sign s * sign r := by
  rw [← sign_sumCongr]
  exact sign_permCongr _ _

/-- A permutation of the level that extends one of the first `n` places acts on an iterated
stabilisation through the first `n` places and a permutation of the new coordinates of the cube. -/
theorem act_stabLoops {d n j : ℕ} (p : GenLoop (Fin d) (X.X n) (X.base n))
    (s : Equiv.Perm (Fin n)) (r : Equiv.Perm (Fin j)) (t : Fin (d + j) → unitInterval) :
    X.act (n + j) (blockSum n j (s, r)) (stabLoops p j t) =
      stabLoops (actLoop X s p) j (t ∘ (blockSum d j (1, r)).symm) := by
  have e1 (i : Fin d) : (blockSum d j (1, r)).symm (Fin.castAdd j i) = Fin.castAdd j i := by
    rw [Equiv.symm_apply_eq]
    simp [blockSum]
  have e2 (i : Fin j) : (blockSum d j (1, r)).symm (Fin.natAdd d i) = Fin.natAdd d (r.symm i) := by
    rw [Equiv.symm_apply_eq]
    simp [blockSum]
  rw [stabLoops_apply, stabLoops_apply, ← X.equivariant, sphereAct_cubeSphere]
  simp only [Function.comp_apply, e1, e2]
  rfl

/-- **The sign law.** Let `q` be the `j`-fold stabilisation of a loop `p` at level `n`, and `q'`
that of its image under a permutation `s` of the level. If the permutation `g` of `n + j` places
extends `s`, then `g_* [q] = sgn(g) sgn(s) [q']`. -/
theorem loopClass_actLoop {d n j e : ℕ} (h : d + j = e + 2)
    (p : GenLoop (Fin d) (X.X n) (X.base n)) (s : Equiv.Perm (Fin n)) (g : Equiv.Perm (Fin (n + j)))
    (hg : ∀ i, g (Fin.castAdd j i) = Fin.castAdd j (s i))
    (q q' : GenLoop (Fin (e + 2)) (X.X (n + j)) (X.base (n + j)))
    (hq : ∀ t, q t = stabLoops p j (t ∘ Fin.cast h))
    (hq' : ∀ t, q' t = stabLoops (actLoop X s p) j (t ∘ Fin.cast h)) :
    loopClass (actLoop X g q) = loopClass q' ^ ((sign g * sign s : ℤˣ) : ℤ) := by
  obtain ⟨r, rfl⟩ := exists_eq_blockSum s g hg
  have hs : sign (blockSum n j (s, r)) * sign s =
      sign ((finCongr h).permCongr (blockSum d j (1, r)).symm) := by
    rw [sign_permCongr, sign_symm, sign_blockSum, sign_blockSum, Equiv.Perm.sign_one, one_mul,
      mul_right_comm, Int.units_mul_self, one_mul]
  rw [hs]
  refine mk_comp_perm _ _ _ fun t => ?_
  rw [hq']
  change X.act _ _ (q t) = _
  rw [hq, act_stabLoops]
  rfl

end ComplementaryLemmas.SymmetricProducts
