import Canon.Algebra.Homology.DerivedCategory.Perfect
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.RingTheory.Flat.Tensor

/-!
# K-projective complexes of modules are K-flat

Over a commutative ring, the tensor product of a K-projective complex `P` with an acyclic complex
`L` is acyclic. If a cycle of `P ⊗ L` is not a boundary, some functional `χ` with values in the
injective module `CharacterModule R` kills the boundaries but not the cycle; it is the same as a
map of complexes from `P` to the acyclic complex of functionals on `L`, and a null homotopy of
that map writes `χ` as a composite with the differential.

## Main result

* `CochainComplex.isKFlat_of_isKProjective`.
-/

universe u

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type u} [CommRing R]

namespace KProjectiveKFlat

variable (L : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)

/-- The functionals on the terms of `L` with values in the character module of the ring. -/
noncomputable abbrev dualObj (j : ℤ) : ModuleCat.{u} R :=
  ModuleCat.of R (L.X (n - j) →ₗ[R] CharacterModule R)

/-- The signed transpose of the differential of `L`. -/
noncomputable def dualD (i j : ℤ) : dualObj L n i ⟶ dualObj L n j :=
  ((i + 1).negOnePow : ℤ) • ModuleCat.ofHom
    (LinearMap.lcomp R (CharacterModule R) (L.d (n - j) (n - i)).hom)

lemma dualD_apply (i j : ℤ) (ψ : dualObj L n i) (l : L.X (n - j)) :
    dualD L n i j ψ l = ((i + 1).negOnePow : ℤ) • ψ (L.d (n - j) (n - i) l) := by
  simp [dualD]

/-- The complex of functionals on `L`, reindexed so that a map into it from `P` is a functional
on the term of degree `n` of `P ⊗ L`. -/
noncomputable def dual : CochainComplex (ModuleCat.{u} R) ℤ where
  X := dualObj L n
  d := dualD L n
  shape i j h := by
    ext ψ l
    rw [dualD_apply, L.shape _ _ (by intro h'; apply h; simp at h' ⊢; omega)]
    simp
  d_comp_d' i j k _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun ψ ↦ LinearMap.ext fun l ↦ ?_)
    change dualD L n j k (dualD L n i j ψ) l = 0
    rw [dualD_apply, dualD_apply]
    simp [← ConcreteCategory.comp_apply]

/-- The complex of functionals on an acyclic complex is acyclic. -/
lemma acyclic_dual (hL : L.Acyclic) : (dual L n).Acyclic := fun j ↦ by
  rw [(dual L n).exactAt_iff' (j - 1) j (j + 1) (by simp) (by simp)]
  rw [ShortComplex.moduleCat_exact_iff]
  intro (ψ : L.X (n - j) →ₗ[R] CharacterModule R) (hψ : dualD L n j (j + 1) ψ = 0)
  have hψ' (l : L.X (n - (j + 1))) : ψ (L.d (n - (j + 1)) (n - j) l) = 0 := by
    have h := LinearMap.congr_fun hψ l
    rw [dualD_apply, LinearMap.zero_apply] at h
    rcases Int.even_or_odd (j + 1) with he | ho
    · simpa [Int.negOnePow_even _ he] using h
    · simpa [Int.negOnePow_odd _ ho] using h
  have hex := (L.exactAt_iff' (n - (j + 1)) (n - j) (n - (j - 1)) (by simp; omega)
    (by simp; omega)).1 (hL (n - j))
  rw [ShortComplex.moduleCat_exact_iff] at hex
  let d := (L.d (n - j) (n - (j - 1))).hom
  have hker : LinearMap.ker d ≤ LinearMap.ker ψ := fun x hx ↦ by
    obtain ⟨l, rfl⟩ := hex x hx
    exact hψ' l
  have : Module.Injective R (CharacterModule R) :=
    Module.Flat.iff_characterModule_injective.1 inferInstance
  obtain ⟨η, hη⟩ := Module.Injective.out ((LinearMap.ker d).liftQ d le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    ((LinearMap.ker d).liftQ ψ hker)
  refine ⟨(j.negOnePow : ℤ) • η, LinearMap.ext fun (l : L.X (n - j)) ↦ ?_⟩
  change dualD L n (j - 1) j ((j.negOnePow : ℤ) • η) l = ψ l
  rw [dualD_apply, sub_add_cancel]
  have h : η (d l) = ψ l := hη (Submodule.Quotient.mk l)
  rcases Int.even_or_odd j with he | ho
  · simpa [Int.negOnePow_even _ he] using h
  · simpa [Int.negOnePow_odd _ ho] using h

variable {L} {n} {P : CochainComplex (ModuleCat.{u} R) ℤ} [HomologicalComplex.HasTensor P L]
  (χ : (HomologicalComplex.tensorObj P L).X n ⟶ ModuleCat.of R (CharacterModule R))

/-- The map from `P` to functionals on `L` given by a functional on `P ⊗ L`, in one degree. -/
noncomputable def curryF (i : ℤ) : P.X i ⟶ dualObj L n i :=
  ModuleCat.ofHom (TensorProduct.curry
    (HomologicalComplex.ιTensorObj P L i (n - i) n (by omega) ≫ χ).hom)

lemma curryF_apply (i : ℤ) (p : P.X i) (l : L.X (n - i)) :
    curryF χ i p l = χ (HomologicalComplex.ιTensorObj P L i (n - i) n (by omega) (p ⊗ₜ l)) :=
  rfl

/-- The differential of the tensor product on a pure tensor. -/
lemma d_tmul (i i' j j' m m' : ℤ) (hi : i + 1 = i') (hj : j + 1 = j') (hm : i + j = m)
    (hm' : m + 1 = m') (p : P.X i) (l : L.X j) :
    (HomologicalComplex.tensorObj P L).d m m'
        (HomologicalComplex.ιTensorObj P L i j m hm (p ⊗ₜ l)) =
      HomologicalComplex.ιTensorObj P L i' j m' (by omega) (P.d i i' p ⊗ₜ l) +
        (i.negOnePow : ℤ) • HomologicalComplex.ιTensorObj P L i j' m' (by omega)
          (p ⊗ₜ L.d j j' l) := by
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq P L (curriedTensor _) (ComplexShape.up ℤ)
      (show (ComplexShape.up ℤ).Rel i i' from hi) j m' (by simp; omega),
    HomologicalComplex.mapBifunctor.d₂_eq P L (curriedTensor _) (ComplexShape.up ℤ)
      i (show (ComplexShape.up ℤ).Rel j j' from hj) m' (by simp; omega)]
  simp [Units.smul_def]

/-- A functional killing the boundaries gives a map of complexes. -/
noncomputable def curryHom (hχ : (HomologicalComplex.tensorObj P L).d (n - 1) n ≫ χ = 0) :
    P ⟶ dual L n where
  f := curryF χ
  comm' i k hk := by
    obtain rfl : i + 1 = k := hk
    refine ModuleCat.hom_ext (LinearMap.ext fun p ↦ LinearMap.ext fun l ↦ ?_)
    change dualD L n i (i + 1) (curryF χ i p) l = curryF χ (i + 1) (P.d i (i + 1) p) l
    rw [dualD_apply, curryF_apply, curryF_apply]
    have h := congr(χ $(d_tmul (P := P) (L := L) i (i + 1) (n - (i + 1))
      (n - i) (n - 1) n rfl (by omega) (by omega) (by omega) p l))
    rw [← ConcreteCategory.comp_apply _ χ, hχ, map_add, map_zsmul] at h
    rcases Int.even_or_odd i with he | ho
    · rw [Int.negOnePow_even _ he] at h
      rw [Int.negOnePow_odd _ he.add_one]
      simp at h ⊢
      grind
    · rw [Int.negOnePow_odd _ ho] at h
      rw [Int.negOnePow_even _ ho.add_one]
      simp at h ⊢
      grind

end KProjectiveKFlat

open KProjectiveKFlat in
/-- A K-projective complex of modules over a commutative ring is K-flat. -/
theorem isKFlat_of_isKProjective (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsKProjective] :
    P.IsKFlat := by
  intro L _ hL n
  rw [(HomologicalComplex.tensorObj P L).exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro (z : (HomologicalComplex.tensorObj P L).X n)
    (hz : (HomologicalComplex.tensorObj P L).d n (n + 1) z = 0)
  let B := LinearMap.range ((HomologicalComplex.tensorObj P L).d (n - 1) n).hom
  by_contra hB
  have hzB : Submodule.Quotient.mk (p := B) z ≠ 0 := fun h ↦
    hB ((Submodule.Quotient.mk_eq_zero B).1 h)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hzB
  let χ : (HomologicalComplex.tensorObj P L).X n ⟶ ModuleCat.of R (CharacterModule R) :=
    ModuleCat.ofHom (CharacterModule.curry (CharacterModule.dual
      (B.mkQ ∘ₗ (TensorProduct.rid R _).toLinearMap) c))
  have hχ : (HomologicalComplex.tensorObj P L).d (n - 1) n ≫ χ = 0 := by
    ext x r
    change c (Submodule.Quotient.mk (r • (HomologicalComplex.tensorObj P L).d (n - 1) n x)) = 0
    rw [(Submodule.Quotient.mk_eq_zero B).2 (B.smul_mem r ⟨x, rfl⟩), map_zero]
  obtain ⟨H⟩ := IsKProjective.nonempty_homotopy_zero (curryHom χ hχ) (acyclic_dual L n hL)
  let hh : ∀ a b, P.X a ⟶ dualObj L n b := H.hom
  let ψ : (HomologicalComplex.tensorObj P L).X (n + 1) ⟶ ModuleCat.of R (CharacterModule R) :=
    HomologicalComplex.mapBifunctorDesc fun a b h ↦ ModuleCat.ofHom (TensorProduct.lift
      ((LinearMap.lcomp R (CharacterModule R) (eqToHom (congrArg L.X
        (show b = n - (a - 1) by simp at h; omega))).hom) ∘ₗ (hh a (a - 1)).hom))
  have hψ : χ = (HomologicalComplex.tensorObj P L).d n (n + 1) ≫ ψ := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun i j h ↦ ?_
    obtain rfl : j = n - i := by simp at h; omega
    refine ModuleCat.hom_ext (TensorProduct.ext' fun p l ↦ ?_)
    have hc : curryF χ i p = hh (i + 1) i (P.d i (i + 1) p) +
        dualD L n (i - 1) i (hh i (i - 1) p) := by
      have h := congr($(H.comm i) p)
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
        prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)] at h
      rw [HomologicalComplex.zero_f] at h
      change curryF χ i p = hh (i + 1) i (P.d i (i + 1) p) +
        dualD L n (i - 1) i (hh i (i - 1) p) + (0 : dualObj L n i) at h
      simpa using h
    have hc' := LinearMap.congr_fun hc l
    rw [curryF_apply, LinearMap.add_apply, dualD_apply, sub_add_cancel] at hc'
    change χ (HomologicalComplex.ιTensorObj P L i (n - i) n h (p ⊗ₜ l)) =
      ψ ((HomologicalComplex.tensorObj P L).d n (n + 1)
        (HomologicalComplex.ιTensorObj P L i (n - i) n h (p ⊗ₜ l)))
    rw [d_tmul i (i + 1) (n - i) (n - (i - 1)) n (n + 1) rfl (by omega) h rfl p l]
    have hψι (a b c : ℤ) (hc₁ : a - 1 = c) (hb : n - c = b) (hab : a + b = n + 1) (q : P.X a)
        (m : L.X b) :
        ψ (HomologicalComplex.ιTensorObj P L a b (n + 1) hab (q ⊗ₜ m)) =
          hh a c q (eqToHom (congrArg L.X hb.symm) m) := by
      subst hc₁
      rw [← ConcreteCategory.comp_apply]
      simp [ψ]
      rfl
    rw [map_add, map_zsmul, hψι (i + 1) (n - i) i (by omega) rfl,
      hψι i (n - (i - 1)) (i - 1) rfl rfl]
    simpa using hc'
  apply hc
  have := ConcreteCategory.congr_hom hψ z
  rw [ConcreteCategory.comp_apply, hz, map_zero] at this
  exact (congrArg (fun y ↦ c (Submodule.Quotient.mk y)) (one_smul R z).symm).trans congr($this 1)

end CochainComplex
