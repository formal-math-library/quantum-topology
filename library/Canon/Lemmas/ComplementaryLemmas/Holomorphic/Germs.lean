import Canon.AlgebraicGeometry.DModule.HolomorphicOperators.GoodFiltration
import Canon.Lemmas.ComplementaryLemmas.Holomorphic.Cyclic
import Canon.Lemmas.ComplementaryLemmas.Holomorphic.Line

/-!
# Germs of differential operators on the complex line

The module over the differential operators on the complex line with one generator and the relation
`a d/dz + b` is of finite presentation. If `a` has isolated zeros then the germs of `a d/dz + b` are
no left zero divisors, so that there are no maps from the stalks of the module to the rings of
operators.

## Main results

* `ComplementaryLemmas.Holomorphic.Line.subsingleton_ext_of_exact`
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace DerivedGeometry
open ClassicalLanglands.DerivedTensor
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Holomorphic.Line

variable {U V W : Opens ℂ} {x : TopCat.of ℂ}

/-- The ring of germs of differential operators. -/
abbrev OpGerm (x : TopCat.of ℂ) : Type := ringStalk (operatorSheaf 𝓘(ℂ) ℂ).obj x

/-- The germ of an operator. -/
def germ (hx : x ∈ U) : Op U →+* OpGerm x :=
  ringGerm (operatorSheaf 𝓘(ℂ) ℂ).obj x U hx

/-- The restriction of an operator. -/
def restrictOp (h : V ≤ U) : Op U →ₐ[ℂ] Op V :=
  restrictOperators 𝓘(ℂ) h

theorem restrictOp_app (h : V ≤ U) (Q : Op U) (h' : W ≤ V) :
    (restrictOp h Q).app h' = Q.app (h'.trans h) :=
  rfl

theorem restrictOp_mulOp (h : V ≤ U) (f : Fn U) :
    restrictOp h (mulOp U f) = mulOp V (restrictFunctions 𝓘(ℂ) h f) :=
  rfl

theorem restrictOp_partialOp (h : V ≤ U) : restrictOp h (partialOp U) = partialOp V :=
  rfl

theorem germ_restrictOp (h : V ≤ U) (hx : x ∈ V) (Q : Op U) :
    germ hx (restrictOp h Q) = germ (h hx) Q :=
  ringGerm_res (R := (operatorSheaf 𝓘(ℂ) ℂ).obj) h hx Q

theorem HasOrderLE.restrictOp {n : ℕ} {Q : Op U} (hQ : HasOrderLE n Q) (h : V ≤ U) :
    HasOrderLE n (restrictOp h Q) :=
  fun W h' => hQ W (h'.trans h)

theorem exists_germ_eq (t : OpGerm x) :
    ∃ (U : Opens ℂ) (hx : x ∈ U) (Q : Op U) (n : ℕ), HasOrderLE n Q ∧ germ hx Q = t := by
  obtain ⟨U, hx, Q, rfl⟩ := exists_ringGerm_eq t
  obtain ⟨W, hW, n, hn⟩ := (show operatorsOn 𝓘(ℂ) U from Q).2.2 x hx
  exact ⟨U ⊓ W, ⟨hx, hW⟩, restrictOp inf_le_left Q, n, fun V hV =>
    hn ⟨V, hV.trans inf_le_left⟩ (hV.trans inf_le_right), germ_restrictOp inf_le_left _ Q⟩

theorem exists_restrictOp_eq_zero {hx : x ∈ U} {Q : Op U} (h : germ hx Q = 0) :
    ∃ (V : Opens ℂ) (h : V ≤ U), x ∈ V ∧ restrictOp h Q = 0 := by
  obtain ⟨V, hV, i, j, e⟩ := TopCat.Presheaf.germ_eq (C := RingCat)
    (operatorSheaf 𝓘(ℂ) ℂ).obj x hx hx Q (0 : Op U) (h.trans (map_zero (germ hx)).symm)
  exact ⟨V, i.le, hV, e.trans (map_zero (restrictOp j.le))⟩

instance (x : TopCat.of ℂ) : Nontrivial (OpGerm x) := by
  refine ⟨1, 0, fun h => ?_⟩
  obtain ⟨V, hV, hx, h1⟩ := exists_restrictOp_eq_zero (hx := Opens.mem_top x)
    ((map_one (germ (Opens.mem_top x))).trans h)
  exact one_ne_zero (α := ℂ)
    (congrArg (fun Q : Op V => Q.app le_rfl (1 : Fn V) ⟨x, hx⟩) h1)

/-- The operator `a d/dz + b` on the complex line. -/
def firstOrder (a b : Fn ⊤) : Op ⊤ := mulOp ⊤ a * partialOp ⊤ + mulOp ⊤ b

/-- The germ of `a d/dz + b` is no left zero divisor if `a` has isolated zeros. -/
theorem eq_zero_of_germ_firstOrder_mul {a b : Fn ⊤}
    (ha : ∀ (V : Opens ℂ) (f : Fn V), restrictFunctions 𝓘(ℂ) le_top a * f = 0 → f = 0)
    {t : OpGerm x} (h : germ (Opens.mem_top x) (firstOrder a b) * t = 0) : t = 0 := by
  obtain ⟨U, hx, Q, n, hQ, rfl⟩ := exists_germ_eq t
  rw [← germ_restrictOp le_top hx, ← map_mul] at h
  obtain ⟨V, hV, hx', h1⟩ := exists_restrictOp_eq_zero h
  obtain ⟨q, hq⟩ := (hQ.restrictOp hV).exists_eq_sum
  have h2 : (mulOp V (restrictFunctions 𝓘(ℂ) le_top a) * partialOp V +
      mulOp V (restrictFunctions 𝓘(ℂ) le_top b)) * restrictOp hV Q = 0 := h1
  rw [hq] at h2
  have h3 := eq_zero_of_mul_sum_eq_zero (mulOp V) (mulOp_injective V)
    (partialOp_mul_coord V) partialOp_mul_mulOp (ha V) h2
  rw [← germ_restrictOp hV hx', hq, h3, map_zero]

/-- Right multiplication by `a d/dz + b`. -/
def firstOrderMap (a b : Fn ⊤) : SheafOfModules.unit (operatorSheaf 𝓘(ℂ) ℂ) ⟶
    SheafOfModules.unit (operatorSheaf 𝓘(ℂ) ℂ) :=
  CyclicModule.ofGlobal (SheafOfModules.unit (operatorSheaf 𝓘(ℂ) ℂ)) (firstOrder a b)

theorem relation_firstOrderMap (a b : Fn ⊤) (x : TopCat.of ℂ) :
    CyclicModule.relation (firstOrderMap a b) x = germ (Opens.mem_top x) (firstOrder a b) :=
  congrArg (germ (Opens.mem_top x)) (one_mul (firstOrder a b))

/-- **The stalks of the module with one generator and the relation `a d/dz + b` have no maps to the
rings of operators** if `a` has isolated zeros. -/
theorem subsingleton_ext_of_exact {a b : Fn ⊤}
    (ha : ∀ (V : Opens ℂ) (f : Fn V), restrictFunctions 𝓘(ℂ) le_top a * f = 0 → f = 0)
    {M : SheafOfModules.{0} (operatorSheaf 𝓘(ℂ) ℂ)} {g : SheafOfModules.unit _ ⟶ M} [Epi g]
    (w : firstOrderMap a b ≫ g = 0) (x : TopCat.of ℂ) (i : ℕ) (hi : i < Module.finrank ℂ ℂ) :
    Subsingleton (Abelian.Ext (stalkObj M.val x) (ModuleCat.of _ (OpGerm x)) i) := by
  obtain rfl : i = 0 := by
    rw [Module.finrank_self] at hi
    omega
  refine CyclicModule.subsingleton_ext_zero (CyclicModule.exists_smul_generator_eq g)
    (CyclicModule.relation_smul_generator w x) fun Q hQ => ?_
  rw [relation_firstOrderMap] at hQ
  exact eq_zero_of_germ_firstOrder_mul ha hQ

end ComplementaryLemmas.Holomorphic.Line
