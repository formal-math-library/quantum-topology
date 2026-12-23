import Canon.AlgebraicTopology.SteenrodAlgebra.AOneModule
import Canon.Lemmas.ComplementaryLemmas.Steenrod.GradedEndomorphisms
import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

open CategoryTheory MonoidalCategory Opposite

namespace SteenrodAlgebra

open AOneGenerators

namespace AOneModuleSanity

/-- The underlying `𝔽₂`-vector space of `A(1)`. -/
abbrev V := Fin 8 → ZMod 2

/-- Coordinate `k` of `V`. -/
def c (k : Fin 8) : V →ₗ[ZMod 2] ZMod 2 := LinearMap.proj k

/-- `A(1)` acting on itself by left multiplication. -/
def freeModel : AOneGenerators (Module.End (ZMod 2) V) where
  sq1 := LinearMap.pi ![0, c 0, 0, c 2, 0, c 4, 0, c 6]
  sq2 := LinearMap.pi ![0, 0, c 0, 0, c 1, c 2, c 3, c 5]
  sq1_mul_sq1 := LinearMap.ext fun v => funext fun j => by fin_cases j <;> simp [c]
  sq2_mul_sq2 := LinearMap.ext fun v => funext fun j => by fin_cases j <;> simp [c]
  sq1_sq2_sq1_sq2 := LinearMap.ext fun v => funext fun j => by fin_cases j <;> simp [c]

/-- `Sq²Sq²` on the Joker, in the top cell: `(Sq²Sq² v)₄ = v₀`. -/
theorem joker_sq2_sq2_four (v : Joker) :
    (Joker.action.sq2 • Joker.action.sq2 • v) 4 = v 0 := by
  simp [Joker.action, Module.End.smul_def]

/-- `b` acts by zero on the Joker. -/
theorem joker_bOperator (v : Joker) : Joker.action.bOperator Joker v = 0 := by
  funext j
  fin_cases j <;> simp [bOperator, topElement, Joker.action, Module.End.smul_def]

end AOneModuleSanity

open AOneModuleSanity

/-- The Joker's cell diagram, on the standard basis of `𝔽₂⁵` with the cell `eᵢ` at height `i`:
straight edges `0 → 1`, `3 → 4` and curved edges `0 → 2`, `1 → 3`, `2 → 4`. It is the middle-right
diagram of the three examples of Freed–Hopkins §D.1 (p. 120–121). -/
noncomputable def jokerCellDiagram : Joker.action.CellDiagram (Fin 5) Joker Joker.grading where
  basis := Pi.basisFun (ZMod 2) (Fin 5)
  degree i := (i : ℕ)
  basis_mem i := by
    intro j hj
    have hji : j ≠ i := fun h => hj (by rw [h])
    simp [hji]
  sq1Edge := ![some 1, none, none, some 4, none]
  sq2Edge := ![some 2, some 3, some 4, none, none]
  sq1_smul i := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [Joker.action, Module.End.smul_def]
  sq2_smul i := by
    funext j
    fin_cases i <;> fin_cases j <;> simp [Joker.action, Module.End.smul_def]
  degree_sq1Edge := by decide
  degree_sq2Edge := by decide

/-- The Joker has a cell diagram on its standard basis with the cell `eᵢ` at height `i`: straight
edges `0 → 1`, `3 → 4` and curved edges `0 → 2`, `1 → 3`, `2 → 4`. -/
theorem joker_cellDiagram :
    ∃ D : Joker.action.CellDiagram (Fin 5) Joker Joker.grading, ∀ i, D.degree i = i :=
  ⟨jokerCellDiagram, fun _ => rfl⟩

/-- In the Joker's diagram the bottom cell reaches the top cell by two curved edges
`0 → 2 → 4` (`Sq²Sq² e₀ = e₄`), while the straight edge out of `0` ends at `1`, which has no
straight edge out of it (`Sq¹Sq¹ = 0`). -/
theorem jokerCellDiagram_edges :
    (jokerCellDiagram.sq2Edge 0).bind jokerCellDiagram.sq2Edge = some 4 ∧
      jokerCellDiagram.sq1Edge 0 = some 1 ∧ jokerCellDiagram.sq1Edge 1 = none := by
  decide

/-- In every cell diagram, straight edges do not compose (`Sq¹Sq¹ = 0`): a node reached by a
straight edge has no straight edge out of it. -/
theorem CellDiagram.sq1Edge_eq_none {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    {g : AOneGenerators A} {ι M : Type*} [AddCommGroup M] [Module A M] [Module (ZMod 2) M]
    {𝓜 : ℤ → AddSubgroup M} (D : g.CellDiagram ι M 𝓜) {i j : ι} (h : D.sq1Edge i = some j) :
    D.sq1Edge j = none := by
  have key : g.sq1 • g.sq1 • D.basis i = (D.sq1Edge j).elim 0 D.basis := by
    rw [D.sq1_smul i, h, Option.elim_some, D.sq1_smul j]
  rw [← mul_smul, g.sq1_mul_sq1, zero_smul] at key
  cases hk : D.sq1Edge j with
  | none => rfl
  | some k =>
    rw [hk, Option.elim_some] at key
    exact absurd key.symm (D.basis.ne_zero k)

/-- Degenerate case: the zero module has the cell diagram with no nodes, indexed by `Empty`. -/
theorem zero_module_empty_cellDiagram {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (g : AOneGenerators A) : Nonempty (g.CellDiagram Empty PUnit (fun _ => ⊥)) :=
  ⟨{ basis := Module.Basis.empty PUnit (R := ZMod 2)
     degree := fun i => i.elim
     basis_mem := fun i => i.elim
     sq1Edge := fun i => i.elim
     sq2Edge := fun i => i.elim
     sq1_smul := fun i => i.elim
     sq2_smul := fun i => i.elim
     degree_sq1Edge := fun i => i.elim
     degree_sq2Edge := fun i => i.elim }⟩

/-- Degenerate case: the zero module has no free submodules. -/
theorem hasNoFreeSubmodules_of_subsingleton {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (g : AOneGenerators A) (M : Type*) [AddCommGroup M] [Module A M] [Subsingleton M] :
    g.HasNoFreeSubmodules M :=
  fun _ => Subsingleton.elim _ _

/-- The free module `A(1)` of rank one has a free submodule (itself): `b · 1 ≠ 0`. -/
theorem not_hasNoFreeSubmodules_free : ¬ freeModel.HasNoFreeSubmodules V := by
  intro h
  have h7 := congrFun (h (Pi.single 0 1)) 7
  simp [bOperator, topElement, freeModel, c, Module.End.smul_def] at h7

/-- The Joker has no free submodules, although `Sq¹`, `Sq²` and `Sq²Sq²` all act nontrivially on
it. -/
theorem joker_hasNoFreeSubmodules : Joker.action.HasNoFreeSubmodules Joker :=
  joker_bOperator

/-- The Joker is attached by `Sq²Sq² = Sq¹Sq²Sq¹`, so the bottom cell reaches the top cell:
`Sq²Sq² e₀ = e₄`. -/
theorem joker_sq2_sq2_bottom :
    Joker.action.sq2 • Joker.action.sq2 • (Pi.single 0 1 : Joker) = Pi.single 4 1 := by
  funext j
  fin_cases j <;> simp [Joker.action, Module.End.smul_def]

/-- The mod 2 cohomology of a Joker spectrum has no free `A(1)`-submodules. -/
theorem KoSetting.JokerSpectrum.hasNoFreeSubmodules {C : Type*} [Category C] [MonoidalCategory C]
    {A : Type*} [Ring A] [Algebra (ZMod 2) A] {g : AOneGenerators A} {S : KoSetting C g}
    (J : S.JokerSpectrum) : g.HasNoFreeSubmodules (S.cohomology.obj (op J.obj)) := by
  intro x
  apply J.iso.injective
  have hb : g.bOperator _ x = g.sq2 • g.sq2 • g.sq2 • x := by
    simp [bOperator, topElement, mul_smul]
  rw [hb, J.map_sq2, J.map_sq2, J.map_sq2, map_zero]
  simpa [bOperator, topElement, mul_smul] using joker_bOperator (J.iso x)

/-- In a Joker spectrum, `Sq²Sq²` is nonzero on the nonzero class in degree `0`: the bottom cell
of `J` is attached to the top cell in degree `4`. -/
theorem KoSetting.JokerSpectrum.sq2_sq2_ne_zero {C : Type*} [Category C] [MonoidalCategory C]
    {A : Type*} [Ring A] [Algebra (ZMod 2) A] {g : AOneGenerators A} {S : KoSetting C g}
    (J : S.JokerSpectrum) (x : S.cohomology.obj (op J.obj)) (hx : x ∈ S.grading J.obj 0)
    (hx0 : x ≠ 0) : g.sq2 • g.sq2 • x ≠ 0 := by
  intro h
  have h4 := congrFun (congrArg J.iso h) 4
  rw [J.map_sq2, J.map_sq2, map_zero, joker_sq2_sq2_four] at h4
  have hdeg := (J.mem_grading_iff 0 x).mp hx
  apply hx0
  apply J.iso.injective
  rw [map_zero]
  funext j
  by_cases hj : j = 0
  · subst hj; exact h4
  · exact hdeg j (fun h => hj (Fin.ext (by rw [Fin.val_zero]; exact_mod_cast h)))

/-- `H^*(ko) = A//A(1)`: the bottom class of `H^*(ko; 𝔽₂)`, the image of `1 ∈ A`, is killed by
`Sq¹` and by `Sq²`. -/
theorem KoSetting.sq_smul_koBottom {C : Type*} [Category C] [MonoidalCategory C] {A : Type*}
    [Ring A] [Algebra (ZMod 2) A] {g : AOneGenerators A} (S : KoSetting C g) :
    g.sq1 • S.koCohomology.symm (Submodule.Quotient.mk 1) = 0 ∧
      g.sq2 • S.koCohomology.symm (Submodule.Quotient.mk 1) = 0 := by
  constructor <;>
  · rw [← map_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_of_mem (by simp)), map_zero]

/-- The bottom class of `H^*(ko; 𝔽₂)` lies in degree `0` and in no other degree. -/
theorem KoSetting.koBottom_mem_grading_iff {C : Type*} [Category C] [MonoidalCategory C] {A : Type*}
    [Ring A] [Algebra (ZMod 2) A] {g : AOneGenerators A} (S : KoSetting C g)
    (h : S.koCohomology.symm (Submodule.Quotient.mk 1) ≠ 0) (n : ℤ) :
    S.koCohomology.symm (Submodule.Quotient.mk 1) ∈ S.grading S.ko n ↔ n = 0 := by
  let := S.gradedRing
  rw [S.mem_grading_ko_iff, LinearEquiv.apply_symm_apply]
  refine ⟨fun ⟨a, ha, ha'⟩ => by_contra fun hn => h ?_, fun hn => hn ▸ ⟨1, SetLike.one_mem_graded _,
    rfl⟩⟩
  have hL : (Ideal.span {g.sq1, g.sq2}).IsHomogeneous S.operations := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro x (rfl | rfl)
    exacts [⟨1, S.sq1_mem⟩, ⟨2, S.sq2_mem⟩]
  have h1 := hL 0 ((Submodule.Quotient.eq _).1 ha')
  rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroup.coe_sub,
    DirectSum.decompose_of_mem_same _ (SetLike.one_mem_graded _),
    DirectSum.decompose_of_mem_ne _ ha hn, sub_zero] at h1
  rw [(Submodule.Quotient.mk_eq_zero _).2 h1, map_zero]

/-- A suspension `Σᵏ ko`, `k ≠ 0`, cannot take the place of `ko`: its cohomology, that of `ko`
shifted by `k` degrees, is not isomorphic to `A//A(1)` as a graded module. Here `A` has no operations
of negative degree, as the Steenrod algebra. -/
theorem KoSetting.not_shifted_ko {C : Type*} [Category C] [MonoidalCategory C] {A : Type*} [Ring A]
    [Algebra (ZMod 2) A] {g : AOneGenerators A} (S : KoSetting C g)
    (h : S.koCohomology.symm (Submodule.Quotient.mk 1) ≠ 0)
    (hA : ∀ n < 0, ∀ a ∈ S.operations n, a = 0) (Y : C) (k : ℤ) (hk : k ≠ 0)
    (e : S.cohomology.obj (op Y) ≃ₗ[A] S.cohomology.obj (op S.ko))
    (he : ∀ n x, x ∈ S.grading Y (n + k) ↔ e x ∈ S.grading S.ko n)
    (e' : S.cohomology.obj (op Y) ≃ₗ[A] A ⧸ Submodule.span A {g.sq1, g.sq2}) :
    ¬ ∀ n x, x ∈ S.grading Y n ↔ ∃ a ∈ S.operations n, e' x = Submodule.Quotient.mk a := by
  intro he'
  let := S.gradedRing
  have hneg (n : ℤ) (hn : n < 0) (x) (hx : x ∈ S.grading S.ko n) : x = 0 := by
    obtain ⟨a, ha, ha'⟩ := (S.mem_grading_ko_iff n x).1 hx
    rw [hA n hn a ha, Submodule.Quotient.mk_zero] at ha'
    exact S.koCohomology.map_eq_zero_iff.1 ha'
  obtain hk | hk := lt_or_gt_of_ne hk
  · -- the bottom class of `ko` has negative degree in the cohomology of `Y`
    have h1 : e.symm (S.koCohomology.symm (Submodule.Quotient.mk 1)) ∈ S.grading Y (0 + k) := by
      rw [he, LinearEquiv.apply_symm_apply, S.koBottom_mem_grading_iff h]
    obtain ⟨a, ha, ha'⟩ := (he' _ _).1 h1
    rw [hA _ (by omega) a ha, Submodule.Quotient.mk_zero] at ha'
    exact h (e.symm.map_eq_zero_iff.1 (e'.map_eq_zero_iff.1 ha'))
  · -- the bottom class of `Y` has negative degree in the cohomology of `ko`
    have h1 : e'.symm (Submodule.Quotient.mk 1) ∈ S.grading Y (-k + k) := by
      rw [he', LinearEquiv.apply_symm_apply, neg_add_cancel]
      exact ⟨1, SetLike.one_mem_graded _, rfl⟩
    have h2 := hneg _ (by omega) _ ((he _ _).1 h1)
    have h3 : (Submodule.Quotient.mk 1 : A ⧸ Submodule.span A {g.sq1, g.sq2}) = 0 :=
      e'.symm.map_eq_zero_iff.1 (e.map_eq_zero_iff.1 h2)
    exact h (by rw [h3, map_zero])

/-- `MS(S⁰) = π_*(ko)`: for the sphere (the monoidal unit), `MS` is the homotopy of `ko`. -/
theorem KoSetting.ms_tensorUnit {C : Type*} [Category C] [MonoidalCategory C] {A : Type*} [Ring A]
    [Algebra (ZMod 2) A] {g : AOneGenerators A} (S : KoSetting C g) (n : ℤ) :
    Nonempty (S.ms (𝟙_ C) n ≅ (S.homotopy n).obj S.ko) :=
  ⟨(S.homotopy n).mapIso (ρ_ S.ko)⟩

/-- `MJ(X) = MS(J ∧ X)`: the `J`-version is `MS` of `J ∧ X`. -/
theorem KoSetting.mj_iso_ms {C : Type*} [Category C] [MonoidalCategory C] {A : Type*} [Ring A]
    [Algebra (ZMod 2) A] {g : AOneGenerators A} (S : KoSetting C g) (J : S.JokerSpectrum) (X : C)
    (n : ℤ) : Nonempty (S.mj J X n ≅ S.ms (J.obj ⊗ X) n) :=
  ⟨(S.homotopy n).mapIso (α_ S.ko J.obj X)⟩

namespace AOneModuleSanity

/-- The `𝔽₂`-algebra `E = End_{𝔽₂}(Joker)` that carries `Joker.action`; the Joker is an
`E`-module by evaluation. -/
abbrev E := Module.End (ZMod 2) Joker

/-- The stand-in for `H^*(ko; 𝔽₂) = A/(A Sq¹ + A Sq²)`, over `A = E`. -/
abbrev KoQuot := E ⧸ Submodule.span E {Joker.action.sq1, Joker.action.sq2}

/-- The cohomology modules of the toy setting: object `0` is the Joker, object `1` (the monoidal
unit, playing `ko`) is `KoQuot`. -/
def toyObj : Fin 2 → ModuleCat.{0} E := ![ModuleCat.of E Joker, ModuleCat.of E KoQuot]

/-- The cohomology functor of the toy setting on `(Discrete (ZMod 2))ᵒᵖ`. -/
def toyCohomology : (Discrete (ZMod 2))ᵒᵖ ⥤ ModuleCat.{0} E :=
  (Discrete.opposite (ZMod 2)).functor ⋙ Discrete.functor fun x : ZMod 2 => toyObj x

/-- The endomorphisms of the Joker of degree `n`. -/
abbrev eDegree : ℤ → AddSubgroup E := ComplementaryLemmas.GradedEnd.degree fun i : Fin 5 => ((i : ℕ) : ℤ)

/-- On the Joker, `Sq¹` has degree `1` and `Sq²` has degree `2`. -/
theorem sq_mem_eDegree : Joker.action.sq1 ∈ eDegree 1 ∧ Joker.action.sq2 ∈ eDegree 2 := by
  constructor <;> intro i j h <;> fin_cases i <;> fin_cases j <;> simp [Joker.action] at h ⊢

/-- The grading of the toy setting: the Joker's grading on the object `0`, on the object `1` the
grading that `A//A(1)` has from `A`. -/
def toyGrading : (i : Fin 2) → ℤ → AddSubgroup (toyObj i)
  | 0 => Joker.grading
  | 1 => fun n => (eDegree n).map
      (Submodule.mkQ (Submodule.span E {Joker.action.sq1, Joker.action.sq2})).toAddMonoidHom

/-- Degenerate witness for `KoSetting`: the discrete monoidal category of `(ZMod 2, ·)` with
cohomology `toyCohomology`, grading `toyGrading`, constant homotopy groups `ZMod 2`, `ko := 1`
and `H^*(ko) = KoQuot` by the identity. No spectrum is involved. -/
noncomputable def toySetting : KoSetting (Discrete (ZMod 2)) Joker.action where
  operations := eDegree
  gradedRing := ComplementaryLemmas.GradedEnd.gradedRing _
  sq1_mem := sq_mem_eDegree.1
  sq2_mem := sq_mem_eDegree.2
  cohomology := toyCohomology
  grading X := toyGrading X.as
  homotopy _ := (Functor.const (Discrete (ZMod 2))).obj (AddCommGrpCat.of (ZMod 2))
  ko := Discrete.mk 1
  koCohomology := LinearEquiv.refl E KoQuot
  mem_grading_ko_iff _ _ := exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- Degenerate witness for `KoSetting.JokerSpectrum`: the object `0` of `toySetting`, whose
cohomology is the Joker itself, with the identity identification. -/
noncomputable def toyJokerSpectrum : toySetting.JokerSpectrum where
  obj := Discrete.mk 0
  iso := AddEquiv.refl Joker
  map_sq1 _ := rfl
  map_sq2 _ := rfl
  mem_grading_iff _ _ := Iff.rfl

end AOneModuleSanity

/-- The Joker has five cells: its underlying `𝔽₂`-vector space has dimension `5`, which rules out
the empty and the one-point carrier.
Catalogue: qt-def-joker-spectrum. -/
theorem joker_finrank : Module.finrank (ZMod 2) Joker = 5 :=
  Module.finrank_fin_fun (ZMod 2)

/-- The cell `e₂` lies in degree `2` of the Joker's grading and not in degree `3`, which rules out
the constant gradings `⊥` and `⊤`.
Catalogue: qt-def-joker-spectrum. -/
theorem joker_grading_two :
    (Pi.single 2 1 : Joker) ∈ Joker.grading 2 ∧ (Pi.single 2 1 : Joker) ∉ Joker.grading 3 := by
  constructor
  · show ∀ j : Fin 5, ((j : ℕ) : ℤ) ≠ 2 → (Pi.single 2 1 : Joker) j = 0
    intro j hj
    have hj2 : j ≠ 2 := by
      rintro rfl
      exact hj rfl
    simp [hj2]
  · intro h
    have h' : ∀ j : Fin 5, ((j : ℕ) : ℤ) ≠ 3 → (Pi.single 2 1 : Joker) j = 0 := h
    have h2 := h' 2 (by decide)
    simp at h2

namespace KoSetting

/-- `MS(S⁰)_n = πₙ(ko)` is not the zero group whenever `πₙ(ko)` is not: the value of `ms` at the
sphere is the homotopy of `ko`, which rules out the zero group as a value. The hypothesis is on the
input setting only; no setting on genuine spectra exists in the library to state it closed.
Catalogue: qt-def-the-spectra-groups-ms-x-and-mj-x. -/
theorem nontrivial_ms {C : Type*} [Category C] [MonoidalCategory C]
    {A : Type*} [Ring A] [Algebra (ZMod 2) A] {g : AOneGenerators A} (S : KoSetting C g) (n : ℤ)
    (h : Nontrivial ((S.homotopy n).obj S.ko)) : Nontrivial (KoSetting.ms S (𝟙_ C) n) :=
  (Iso.addCommGroupIsoToAddEquiv ((S.homotopy n).mapIso (ρ_ S.ko))).toEquiv.nontrivial

/-- `MJ(S⁰)_n = πₙ(ko ∧ J)` is not the zero group whenever `πₙ(ko ∧ J)` is not: the value of `mj`
at the sphere is the homotopy of `ko ∧ J`, which rules out the zero group as a value. The
hypothesis is on the input setting and Joker spectrum only.
Catalogue: qt-def-the-spectra-groups-ms-x-and-mj-x. -/
theorem nontrivial_mj {C : Type*} [Category C] [MonoidalCategory C]
    {A : Type*} [Ring A] [Algebra (ZMod 2) A] {g : AOneGenerators A} (S : KoSetting C g)
    (J : S.JokerSpectrum) (n : ℤ) (h : Nontrivial ((S.homotopy n).obj (S.ko ⊗ J.obj))) :
    Nontrivial (KoSetting.mj S J (𝟙_ C) n) :=
  (Iso.addCommGroupIsoToAddEquiv ((S.homotopy n).mapIso (ρ_ (S.ko ⊗ J.obj)))).toEquiv.nontrivial

end KoSetting

/-- The field `𝔽₂` has the two elements `0` and `1`. -/
private theorem zmod_two_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

/-- Two additive maps out of `𝔽₂ⁿ` that agree on the standard basis are equal. -/
private theorem cells_addHom_ext {n : ℕ} {M : Type*} [AddCommMonoid M]
    {f f' : (Fin n → ZMod 2) →+ M}
    (h : ∀ i : Fin n, f (Pi.single i 1) = f' (Pi.single i 1)) : f = f' := by
  refine AddMonoidHom.functions_ext M f f' fun i c => ?_
  rcases zmod_two_cases c with rfl | rfl
  · rw [Pi.single_zero, map_zero, map_zero]
  · exact h i

/-- Two additive maps out of the Joker that agree on the five cells are equal. -/
private theorem joker_addHom_ext {M : Type*} [AddCommMonoid M] {f f' : SteenrodAlgebra.Joker →+ M}
    (h0 : f (Pi.single 0 1) = f' (Pi.single 0 1)) (h1 : f (Pi.single 1 1) = f' (Pi.single 1 1))
    (h2 : f (Pi.single 2 1) = f' (Pi.single 2 1)) (h3 : f (Pi.single 3 1) = f' (Pi.single 3 1))
    (h4 : f (Pi.single 4 1) = f' (Pi.single 4 1)) : f = f' := by
  refine cells_addHom_ext fun i => ?_
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

/-- Two additive maps out of `𝔽₂⁸` that agree on the eight basis vectors are equal. -/
private theorem free_addHom_ext {M : Type*} [AddCommMonoid M] {f f' : (Fin 8 → ZMod 2) →+ M}
    (h0 : f (Pi.single 0 1) = f' (Pi.single 0 1)) (h1 : f (Pi.single 1 1) = f' (Pi.single 1 1))
    (h2 : f (Pi.single 2 1) = f' (Pi.single 2 1)) (h3 : f (Pi.single 3 1) = f' (Pi.single 3 1))
    (h4 : f (Pi.single 4 1) = f' (Pi.single 4 1)) (h5 : f (Pi.single 5 1) = f' (Pi.single 5 1))
    (h6 : f (Pi.single 6 1) = f' (Pi.single 6 1)) (h7 : f (Pi.single 7 1) = f' (Pi.single 7 1)) :
    f = f' := by
  refine cells_addHom_ext fun i => ?_
  fin_cases i
  exacts [h0, h1, h2, h3, h4, h5, h6, h7]

/-- The additive map from `𝔽₂ⁿ` to a module over an `𝔽₂`-algebra that sends the basis
vector `eᵢ` to `y i`. -/
private def cellLift {A : Type*} [Ring A] [Algebra (ZMod 2) A] {M : Type*} [AddCommGroup M]
    [Module A M]
    {n : ℕ} (y : Fin n → M) : (Fin n → ZMod 2) →+ M where
  toFun v := ∑ i, algebraMap (ZMod 2) A (v i) • y i
  map_zero' := Finset.sum_eq_zero fun i _ => by rw [Pi.zero_apply, map_zero, zero_smul]
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, map_add, add_smul]

/-- `cellLift y` sends the basis vector `eᵢ` to `y i`. -/
private theorem cellLift_single {A : Type*} [Ring A] [Algebra (ZMod 2) A] {M : Type*}
    [AddCommGroup M]
    [Module A M] {n : ℕ} (y : Fin n → M) (i : Fin n) :
    cellLift (A := A) y (Pi.single i 1) = y i := by
  show ∑ j, algebraMap (ZMod 2) A ((Pi.single i 1 : Fin n → ZMod 2) j) • y j = y i
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `Sq¹Sq¹ = 0` on an `A(1)`-module. -/
private theorem sq1_sq1_smul {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (g : SteenrodAlgebra.AOneGenerators A)
    {M : Type*} [AddCommGroup M] [Module A M] (z : M) : g.sq1 • g.sq1 • z = 0 := by
  rw [← mul_smul, g.sq1_mul_sq1, zero_smul]

/-- `Sq²Sq² = Sq¹Sq²Sq¹` on an `A(1)`-module. -/
private theorem sq2_sq2_smul {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (g : SteenrodAlgebra.AOneGenerators A)
    {M : Type*} [AddCommGroup M] [Module A M] (z : M) :
    g.sq2 • g.sq2 • z = g.sq1 • g.sq2 • g.sq1 • z := by
  rw [← mul_smul, g.sq2_mul_sq2, mul_smul, mul_smul]

/-- `Sq¹Sq²Sq¹Sq² = Sq²Sq¹Sq²Sq¹` on an `A(1)`-module. -/
private theorem sq1_sq2_sq1_sq2_smul {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (g : SteenrodAlgebra.AOneGenerators A) {M : Type*} [AddCommGroup M] [Module A M] (z : M) :
    g.sq1 • g.sq2 • g.sq1 • g.sq2 • z = g.sq2 • g.sq1 • g.sq2 • g.sq1 • z := by
  rw [← mul_smul, ← mul_smul, ← mul_smul, g.sq1_sq2_sq1_sq2, mul_smul, mul_smul, mul_smul]

/-- `Sq¹` on the free `A(1)`-module of rank one, which is `𝔽₂⁸` on the basis
`1, Sq¹, Sq², Sq¹Sq², Sq²Sq¹, Sq¹Sq²Sq¹, Sq²Sq¹Sq², Sq¹Sq²Sq¹Sq²` (the left regular representation,
as in `freeModel`). -/
private def freeSq1 : (Fin 8 → ZMod 2) →+ (Fin 8 → ZMod 2) where
  toFun w := ![0, w 0, 0, w 2, 0, w 4, 0, w 6]
  map_zero' := by decide
  map_add' v w := by
    funext j
    fin_cases j <;> rfl

/-- `Sq²` on the free `A(1)`-module of rank one, on the same basis. -/
private def freeSq2 : (Fin 8 → ZMod 2) →+ (Fin 8 → ZMod 2) where
  toFun w := ![0, 0, w 0, 0, w 1, w 2, w 3, w 5]
  map_zero' := by decide
  map_add' v w := by
    funext j
    fin_cases j <;> rfl

/-- The top class spans the socle of the free `A(1)`-module of rank one: every nonzero
subgroup stable under `Sq¹` and `Sq²` contains it. -/
private theorem free_socle (K : AddSubgroup (Fin 8 → ZMod 2)) (h1 : ∀ v ∈ K, freeSq1 v ∈ K)
    (h2 : ∀ v ∈ K, freeSq2 v ∈ K) (hK : K ≠ ⊥) : (Pi.single 7 1 : Fin 8 → ZMod 2) ∈ K := by
  obtain ⟨⟨w, hw⟩, hw0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hK
  have f0 : freeSq2 (freeSq2 (freeSq2 w)) = ![0, 0, 0, 0, 0, 0, 0, w 0] := rfl
  have f1 : freeSq2 (freeSq1 (freeSq2 w)) = ![0, 0, 0, 0, 0, 0, w 0, w 1] := rfl
  have f2 : freeSq1 (freeSq2 (freeSq1 w)) = ![0, 0, 0, 0, 0, w 0, 0, w 2] := rfl
  have f3 : freeSq1 (freeSq2 w) = ![0, 0, 0, w 0, 0, w 1, 0, w 3] := rfl
  have f4 : freeSq2 (freeSq1 w) = ![0, 0, 0, 0, w 0, 0, w 2, w 4] := rfl
  have f5 : freeSq2 w = ![0, 0, w 0, 0, w 1, w 2, w 3, w 5] := rfl
  have f6 : freeSq1 w = ![0, w 0, 0, w 2, 0, w 4, 0, w 6] := rfl
  have f7 : w = ![w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7] := by
    funext j
    fin_cases j <;> rfl
  have e7 : (Pi.single 7 1 : Fin 8 → ZMod 2) = ![0, 0, 0, 0, 0, 0, 0, 1] := by decide
  rw [e7]
  rcases zmod_two_cases (w 0) with a0 | a0
  swap
  · have h := h2 _ (h2 _ (h2 _ hw))
    rwa [f0, a0] at h
  rcases zmod_two_cases (w 1) with a1 | a1
  swap
  · have h := h2 _ (h1 _ (h2 _ hw))
    rwa [f1, a0, a1] at h
  rcases zmod_two_cases (w 2) with a2 | a2
  swap
  · have h := h1 _ (h2 _ (h1 _ hw))
    rwa [f2, a0, a2] at h
  rcases zmod_two_cases (w 3) with a3 | a3
  swap
  · have h := h1 _ (h2 _ hw)
    rwa [f3, a0, a1, a3] at h
  rcases zmod_two_cases (w 4) with a4 | a4
  swap
  · have h := h2 _ (h1 _ hw)
    rwa [f4, a0, a2, a4] at h
  rcases zmod_two_cases (w 5) with a5 | a5
  swap
  · have h := h2 _ hw
    rwa [f5, a0, a1, a2, a3, a5] at h
  rcases zmod_two_cases (w 6) with a6 | a6
  swap
  · have h := h1 _ hw
    rwa [f6, a0, a2, a4, a6] at h
  rcases zmod_two_cases (w 7) with a7 | a7
  · exfalso
    apply hw0
    apply Subtype.ext
    show w = 0
    rw [f7, a0, a1, a2, a3, a4, a5, a6, a7]
    decide
  · rwa [f7, a0, a1, a2, a3, a4, a5, a6, a7] at hw

/-- Two endomorphisms of the Joker that agree on the five cells are equal. -/
private theorem joker_end_ext {S T : Module.End (ZMod 2) SteenrodAlgebra.Joker}
    (h0 : S • (Pi.single 0 1 : SteenrodAlgebra.Joker) = T • (Pi.single 0 1 : SteenrodAlgebra.Joker))
    (h1 : S • (Pi.single 1 1 : SteenrodAlgebra.Joker) = T • (Pi.single 1 1 : SteenrodAlgebra.Joker))
    (h2 : S • (Pi.single 2 1 : SteenrodAlgebra.Joker) = T • (Pi.single 2 1 : SteenrodAlgebra.Joker))
    (h3 : S • (Pi.single 3 1 : SteenrodAlgebra.Joker) = T • (Pi.single 3 1 : SteenrodAlgebra.Joker))
    (h4 : S • (Pi.single 4 1 : SteenrodAlgebra.Joker) = T • (Pi.single 4 1 : SteenrodAlgebra.Joker)) :
    S = T :=
  LinearMap.toAddMonoidHom_injective (joker_addHom_ext h0 h1 h2 h3 h4)

/-- An endomorphism of the Joker that sends the cell `eᵢ` to `a • eₖ` sends `c • eᵢ` to
`(c * a) • eₖ`. -/
private theorem end_smul_single_of (S : Module.End (ZMod 2) SteenrodAlgebra.Joker) {i k : Fin 5}
    {a : ZMod 2}
    (h : S • (Pi.single i 1 : SteenrodAlgebra.Joker) = Pi.single k a) (c : ZMod 2) :
    S • (Pi.single i c : SteenrodAlgebra.Joker) = Pi.single k (c * a) := by
  have hc : (Pi.single i c : SteenrodAlgebra.Joker) =
      c • (Pi.single i 1 : SteenrodAlgebra.Joker) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hc, Module.End.smul_def, map_smul, ← Module.End.smul_def, h, ← Pi.single_smul, smul_eq_mul]

/-- An endomorphism of the Joker that kills the cell `eᵢ` kills `c • eᵢ`. -/
private theorem end_smul_single_zero (S : Module.End (ZMod 2) SteenrodAlgebra.Joker) {i : Fin 5}
    (h : S • (Pi.single i 1 : SteenrodAlgebra.Joker) = 0) (c : ZMod 2) :
    S • (Pi.single i c : SteenrodAlgebra.Joker) = 0 := by
  have hc : (Pi.single i c : SteenrodAlgebra.Joker) =
      c • (Pi.single i 1 : SteenrodAlgebra.Joker) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hc, Module.End.smul_def, map_smul, ← Module.End.smul_def, h, smul_zero]

/-- An `A(1)`-structure is determined by its `Sq¹` and its `Sq²`. -/
private theorem aOneGenerators_ext {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    {g g' : SteenrodAlgebra.AOneGenerators A} (h1 : g.sq1 = g'.sq1) (h2 : g.sq2 = g'.sq2) :
    g = g' := by
  cases g
  cases g'
  simp only [SteenrodAlgebra.AOneGenerators.mk.injEq]
  exact ⟨h1, h2⟩

/-- Over `𝔽₂`, the relation `b₀b₂ = a₀b₁a₃` with `b₀b₂ ≠ 0` forces all five coefficients
to be `1`. -/
private theorem f2_key : ∀ a0 b1 a3 b0 b2 : ZMod 2, b0 * b2 = a0 * b1 * a3 → b0 * b2 ≠ 0 →
    a0 = 1 ∧ b1 = 1 ∧ a3 = 1 ∧ b0 = 1 ∧ b2 = 1 := by decide

/-- The cell `eᵢ`, and its multiples, lie in degree `i` of the Joker. -/
private theorem single_mem_grading (i : Fin 5) (c : ZMod 2) :
    (Pi.single i c : SteenrodAlgebra.Joker) ∈ SteenrodAlgebra.Joker.grading ((i : ℕ) : ℤ) := by
  intro j hj
  have hji : j ≠ i := fun h => hj (by rw [h])
  exact Pi.single_eq_of_ne (M := fun _ : Fin 5 => ZMod 2) hji c

/-- An element of degree `i` of the Joker is a multiple of the cell `eᵢ`. -/
private theorem eq_single_of_mem_grading (i : Fin 5) {n : ℤ} (hn : ((i : ℕ) : ℤ) = n)
    {w : SteenrodAlgebra.Joker} (h : w ∈ SteenrodAlgebra.Joker.grading n) :
    w = Pi.single i (w i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    exact (Pi.single_eq_same (M := fun _ : Fin 5 => ZMod 2) j (w j)).symm
  · rw [Pi.single_eq_of_ne hj]
    exact h j fun h' => hj (Fin.ext (Int.ofNat_inj.mp (h'.trans hn.symm)))

/-- The Joker is zero above degree `4`. -/
private theorem eq_zero_of_mem_grading {n : ℤ} (hn : 4 < n) {w : SteenrodAlgebra.Joker}
    (h : w ∈ SteenrodAlgebra.Joker.grading n) : w = 0 := by
  funext j
  refine h j fun h' => ?_
  have hj : (j : ℕ) < 5 := j.isLt
  omega

/-- Degree 2 of a complex on the Joker: if the middle cell is a cycle of `d` and no
boundary of `d` has a middle coordinate, then the homology of `d` in degree 2 has order two. -/
private theorem graded_homology_card_eq_two
    (d : SteenrodAlgebra.Joker →+ SteenrodAlgebra.Joker)
    (B : AddSubgroup SteenrodAlgebra.Joker)
    (hcyc : d (Pi.single 2 1) = 0) (hbd : ∀ u, d u 2 = 0) :
    Nat.card (↥(d.ker ⊓ SteenrodAlgebra.Joker.grading 2) ⧸
      (B.map d).addSubgroupOf (d.ker ⊓ SteenrodAlgebra.Joker.grading 2)) = 2 := by
  change ((B.map d).addSubgroupOf (d.ker ⊓ SteenrodAlgebra.Joker.grading 2)).index = 2
  rw [AddSubgroup.index_eq_two_iff]
  refine ⟨⟨Pi.single 2 1, hcyc, single_mem_grading 2 1⟩, ?_⟩
  rintro ⟨v, hvk, hvg⟩
  have key : ∀ w : SteenrodAlgebra.Joker, w ∈ SteenrodAlgebra.Joker.grading 2 →
      (w ∈ B.map d ↔ w 2 = 0) := by
    intro w hw
    constructor
    · rintro ⟨u, -, rfl⟩
      exact hbd u
    · intro h2
      have hw0 : w = 0 := by
        rw [eq_single_of_mem_grading 2 rfl hw, h2, Pi.single_zero]
      rw [hw0]
      exact zero_mem _
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
  show Xor (v + Pi.single 2 1 ∈ B.map d) (v ∈ B.map d)
  rw [key _ (add_mem hvg (single_mem_grading 2 1)), key _ hvg]
  have hadd : (v + Pi.single 2 1 : SteenrodAlgebra.Joker) 2 = v 2 + 1 := rfl
  rw [hadd]
  rcases zmod_two_cases (v 2) with h | h
  · exact Or.inr ⟨h, by rw [h]; decide⟩
  · exact Or.inl ⟨by rw [h]; decide, by rw [h]; decide⟩

/-- If every cycle of `d` in `K` is the image under `d` of an element of `B`, then the
homology `(ker d ⊓ K) / d(B)` is trivial. -/
private theorem graded_homology_card_eq_one
    (d : SteenrodAlgebra.Joker →+ SteenrodAlgebra.Joker)
    (B K : AddSubgroup SteenrodAlgebra.Joker)
    (hex : ∀ v, d v = 0 → v ∈ K → ∃ u ∈ B, d u = v) :
    Nat.card (↥(d.ker ⊓ K) ⧸ (B.map d).addSubgroupOf (d.ker ⊓ K)) = 1 := by
  change ((B.map d).addSubgroupOf (d.ker ⊓ K)).index = 1
  rw [AddSubgroup.index_eq_one, AddSubgroup.eq_top_iff']
  rintro ⟨v, hvk, hvK⟩
  rw [AddSubgroup.mem_addSubgroupOf]
  exact hex v hvk hvK

/-- The top cell spans the socle of the Joker: every nonzero subgroup that is stable under `Sq¹`
and `Sq²` contains `e₄`, so two nonzero `A(1)`-submodules always meet and the Joker is
indecomposable.
Catalogue: qt-def-joker-spectrum. -/
theorem joker_socle_top_cell (H : AddSubgroup SteenrodAlgebra.Joker)
    (h1 : ∀ v ∈ H, SteenrodAlgebra.Joker.action.sq1 • v ∈ H)
    (h2 : ∀ v ∈ H, SteenrodAlgebra.Joker.action.sq2 • v ∈ H) (hH : H ≠ ⊥) :
    (Pi.single 4 1 : SteenrodAlgebra.Joker) ∈ H := by
  have key : ∀ v : SteenrodAlgebra.Joker, v ≠ 0 →
      SteenrodAlgebra.Joker.action.sq2 • SteenrodAlgebra.Joker.action.sq2 • v = Pi.single 4 1 ∨
      SteenrodAlgebra.Joker.action.sq1 • SteenrodAlgebra.Joker.action.sq2 • v = Pi.single 4 1 ∨
      SteenrodAlgebra.Joker.action.sq2 • v = Pi.single 4 1 ∨
      SteenrodAlgebra.Joker.action.sq1 • v = Pi.single 4 1 ∨ v = Pi.single 4 1 := by
    decide
  obtain ⟨⟨v, hv⟩, hv0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hH
  rcases key v (fun h => hv0 (Subtype.ext h)) with h | h | h | h | h
  · rw [← h]
    exact h2 _ (h2 _ hv)
  · rw [← h]
    exact h1 _ (h2 _ hv)
  · rw [← h]
    exact h2 _ hv
  · rw [← h]
    exact h1 _ hv
  · rw [← h]
    exact hv

/-- Both Margolis homologies of the Joker are `𝔽₂` in degree 2: for `i = 0, 1` the group
`H_n(J; Qᵢ)` has two elements for `n = 2` and is trivial for every other `n` (tests
`SteenrodAlgebra.Joker.action` together with `SteenrodAlgebra.Joker.grading`).
Catalogue: qt-def-joker-spectrum. -/
theorem joker_gradedMargolisHomology_card (i : Fin 2) (n : ℤ) :
    Nat.card (SteenrodAlgebra.Joker.action.gradedMargolisHomology i
      SteenrodAlgebra.Joker.grading n) = if n = 2 then 2 else 1 := by
  have q0 : ∀ v : SteenrodAlgebra.Joker,
      SteenrodAlgebra.Joker.action.milnorQ 0 • v = ![0, v 0, 0, 0, v 3] := by
    decide
  have q1 : ∀ v : SteenrodAlgebra.Joker,
      SteenrodAlgebra.Joker.action.milnorQ 1 • v = ![0, 0, 0, v 0, v 1] := by
    decide
  have d0 : SteenrodAlgebra.AOneGenerators.milnorDegree 0 = 1 := by decide
  have d1 : SteenrodAlgebra.AOneGenerators.milnorDegree 1 = 3 := by decide
  revert i
  rw [Fin.forall_fin_two]
  by_cases hn : n = 2
  ·
    subst hn
    rw [if_pos rfl]
    constructor
    · refine graded_homology_card_eq_two _ _ ?_ ?_
      · show SteenrodAlgebra.Joker.action.milnorQ 0 • (Pi.single 2 1 : SteenrodAlgebra.Joker) = 0
        rw [q0]
        decide
      · intro u
        show (SteenrodAlgebra.Joker.action.milnorQ 0 • u) 2 = 0
        rw [q0]
        rfl
    · refine graded_homology_card_eq_two _ _ ?_ ?_
      · show SteenrodAlgebra.Joker.action.milnorQ 1 • (Pi.single 2 1 : SteenrodAlgebra.Joker) = 0
        rw [q1]
        decide
      · intro u
        show (SteenrodAlgebra.Joker.action.milnorQ 1 • u) 2 = 0
        rw [q1]
        rfl
  ·
    rw [if_neg hn]
    constructor
    · refine graded_homology_card_eq_one _ _ _ ?_
      intro v hv hvn
      have hv' : SteenrodAlgebra.Joker.action.milnorQ 0 • v = 0 := hv
      rw [q0] at hv'
      have h0 : v 0 = 0 := congrFun hv' 1
      have h3 : v 3 = 0 := congrFun hv' 4
      have h2 : v 2 = 0 := hvn 2 (fun h => hn h.symm)
      refine ⟨![v 1, 0, 0, v 4, 0], ?_, ?_⟩
      · intro j hj
        rw [d0] at hj
        fin_cases j
        · exact hvn 1 fun h => hj (by subst h; rfl)
        · rfl
        · rfl
        · exact hvn 4 fun h => hj (by subst h; rfl)
        · rfl
      · show SteenrodAlgebra.Joker.action.milnorQ 0 • ![v 1, 0, 0, v 4, 0] = v
        rw [q0]
        funext j
        fin_cases j
        exacts [h0.symm, rfl, h2.symm, h3.symm, rfl]
    · refine graded_homology_card_eq_one _ _ _ ?_
      intro v hv hvn
      have hv' : SteenrodAlgebra.Joker.action.milnorQ 1 • v = 0 := hv
      rw [q1] at hv'
      have h0 : v 0 = 0 := congrFun hv' 3
      have h1 : v 1 = 0 := congrFun hv' 4
      have h2 : v 2 = 0 := hvn 2 (fun h => hn h.symm)
      refine ⟨![v 3, v 4, 0, 0, 0], ?_, ?_⟩
      · intro j hj
        rw [d1] at hj
        fin_cases j
        · exact hvn 3 fun h => hj (by subst h; rfl)
        · exact hvn 4 fun h => hj (by subst h; rfl)
        · rfl
        · rfl
        · rfl
      · show SteenrodAlgebra.Joker.action.milnorQ 1 • ![v 3, v 4, 0, 0, 0] = v
        rw [q1]
        funext j
        fin_cases j
        exacts [h0.symm, h1.symm, h2.symm, rfl, rfl]

/-- The Joker is `A(1)/A(1)Sq³` on its bottom cell: for `x` in any `A(1)`-module, `Sq¹Sq² x = 0`
holds exactly when some additive map from the Joker that commutes with `Sq¹` and `Sq²` sends `e₀`
to `x`, and such a map is unique (tests `SteenrodAlgebra.Joker.action`).
Catalogue: qt-def-joker-spectrum. -/
theorem joker_universal_property {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (g : SteenrodAlgebra.AOneGenerators A) {M : Type*} [AddCommGroup M] [Module A M] (x : M) :
    g.sq1 • g.sq2 • x = 0 ↔
      ∃! f : SteenrodAlgebra.Joker →+ M, f (Pi.single 0 1) = x ∧
        (∀ v, f (SteenrodAlgebra.Joker.action.sq1 • v) = g.sq1 • f v) ∧
        (∀ v, f (SteenrodAlgebra.Joker.action.sq2 • v) = g.sq2 • f v) := by
  have cells :
      SteenrodAlgebra.Joker.action.sq1 • (Pi.single 0 1 : SteenrodAlgebra.Joker) = Pi.single 1 1 ∧
      SteenrodAlgebra.Joker.action.sq1 • (Pi.single 1 1 : SteenrodAlgebra.Joker) = 0 ∧
      SteenrodAlgebra.Joker.action.sq1 • (Pi.single 2 1 : SteenrodAlgebra.Joker) = 0 ∧
      SteenrodAlgebra.Joker.action.sq1 • (Pi.single 3 1 : SteenrodAlgebra.Joker) = Pi.single 4 1 ∧
      SteenrodAlgebra.Joker.action.sq1 • (Pi.single 4 1 : SteenrodAlgebra.Joker) = 0 ∧
      SteenrodAlgebra.Joker.action.sq2 • (Pi.single 0 1 : SteenrodAlgebra.Joker) = Pi.single 2 1 ∧
      SteenrodAlgebra.Joker.action.sq2 • (Pi.single 1 1 : SteenrodAlgebra.Joker) = Pi.single 3 1 ∧
      SteenrodAlgebra.Joker.action.sq2 • (Pi.single 2 1 : SteenrodAlgebra.Joker) = Pi.single 4 1 ∧
      SteenrodAlgebra.Joker.action.sq2 • (Pi.single 3 1 : SteenrodAlgebra.Joker) = 0 ∧
      SteenrodAlgebra.Joker.action.sq2 • (Pi.single 4 1 : SteenrodAlgebra.Joker) = 0 := by
    decide
  obtain ⟨c10, c11, c12, c13, c14, c20, c21, c22, c23, c24⟩ := cells
  constructor
  · intro hx
    let y : Fin 5 → M := ![x, g.sq1 • x, g.sq2 • x, g.sq2 • g.sq1 • x, g.sq2 • g.sq2 • x]
    have y0 : cellLift (A := A) y (Pi.single 0 1) = x := cellLift_single y 0
    have y1 : cellLift (A := A) y (Pi.single 1 1) = g.sq1 • x := cellLift_single y 1
    have y2 : cellLift (A := A) y (Pi.single 2 1) = g.sq2 • x := cellLift_single y 2
    have y3 : cellLift (A := A) y (Pi.single 3 1) = g.sq2 • g.sq1 • x := cellLift_single y 3
    have y4 : cellLift (A := A) y (Pi.single 4 1) = g.sq2 • g.sq2 • x := cellLift_single y 4
    refine ⟨cellLift (A := A) y, ⟨y0, ?_, ?_⟩, ?_⟩
    · intro v
      have key : (cellLift (A := A) y).comp
            (DistribSMul.toAddMonoidHom SteenrodAlgebra.Joker SteenrodAlgebra.Joker.action.sq1) =
          (DistribSMul.toAddMonoidHom M g.sq1).comp (cellLift (A := A) y) := by
        refine joker_addHom_ext ?_ ?_ ?_ ?_ ?_
        · show cellLift (A := A) y (SteenrodAlgebra.Joker.action.sq1 • Pi.single 0 1) =
            g.sq1 • cellLift (A := A) y (Pi.single 0 1)
          rw [c10, y0, y1]
        · show cellLift (A := A) y (SteenrodAlgebra.Joker.action.sq1 • Pi.single 1 1) =
            g.sq1 • cellLift (A := A) y (Pi.single 1 1)
          rw [c11, y1, map_zero, sq1_sq1_smul]
        · show cellLift (A := A) y (SteenrodAlgebra.Joker.action.sq1 • Pi.single 2 1) =
            g.sq1 • cellLift (A := A) y (Pi.single 2 1)
          rw [c12, y2, map_zero, hx]
        · show cellLift (A := A) y (SteenrodAlgebra.Joker.action.sq1 • Pi.single 3 1) =
            g.sq1 • cellLift (A := A) y (Pi.single 3 1)
          rw [c13, y3, y4, sq2_sq2_smul]
        · show cellLift (A := A) y (SteenrodAlgebra.Joker.action.sq1 • Pi.single 4 1) =
            g.sq1 • cellLift (A := A) y (Pi.single 4 1)
          rw [c14, y4, map_zero, sq2_sq2_smul, sq1_sq1_smul]
      exact DFunLike.congr_fun key v
    · intro v
      have key : (cellLift (A := A) y).comp
            (DistribSMul.toAddMonoidHom SteenrodAlgebra.Joker SteenrodAlgebra.Joker.action.sq2) =
          (DistribSMul.toAddMonoidHom M g.sq2).comp (cellLift (A := A) y) := by
        refine joker_addHom_ext ?_ ?_ ?_ ?_ ?_
        · show cellLift (A := A) y (SteenrodAlgebra.Joker.action.sq2 • Pi.single 0 1) =
            g.sq2 • cellLift (A := A) y (Pi.single 0 1)
          rw [c20, y0, y2]
        · show cellLift (A := A) y (SteenrodAlgebra.Joker.action.sq2 • Pi.single 1 1) =
            g.sq2 • cellLift (A := A) y (Pi.single 1 1)
          rw [c21, y1, y3]
        · show cellLift (A := A) y (SteenrodAlgebra.Joker.action.sq2 • Pi.single 2 1) =
            g.sq2 • cellLift (A := A) y (Pi.single 2 1)
          rw [c22, y2, y4]
        · show cellLift (A := A) y (SteenrodAlgebra.Joker.action.sq2 • Pi.single 3 1) =
            g.sq2 • cellLift (A := A) y (Pi.single 3 1)
          rw [c23, y3, map_zero, sq2_sq2_smul, sq1_sq1_smul, smul_zero, smul_zero]
        · show cellLift (A := A) y (SteenrodAlgebra.Joker.action.sq2 • Pi.single 4 1) =
            g.sq2 • cellLift (A := A) y (Pi.single 4 1)
          rw [c24, y4, map_zero, sq2_sq2_smul, hx, smul_zero, smul_zero]
      exact DFunLike.congr_fun key v
    · rintro f ⟨h0, h1, h2⟩
      have e1 : f (Pi.single 1 1) = g.sq1 • x := by rw [← c10, h1, h0]
      have e2 : f (Pi.single 2 1) = g.sq2 • x := by rw [← c20, h2, h0]
      have e3 : f (Pi.single 3 1) = g.sq2 • g.sq1 • x := by rw [← c21, h2, e1]
      have e4 : f (Pi.single 4 1) = g.sq2 • g.sq2 • x := by rw [← c22, h2, e2]
      exact joker_addHom_ext (h0.trans y0.symm) (e1.trans y1.symm) (e2.trans y2.symm)
        (e3.trans y3.symm) (e4.trans y4.symm)
  · rintro ⟨f, ⟨h0, h1, h2⟩, -⟩
    rw [← h0, ← h2, ← h1, c20, c12, map_zero]

/-- An `A(1)`-module with fewer than `2⁸` elements has no free submodules, because `b x ≠ 0` would
embed the free module of rank one, with its `2⁸` elements, by `a ↦ a x`; so `b` is zero on the
`2⁵` elements of the Joker whatever the action (tests
`SteenrodAlgebra.AOneGenerators.HasNoFreeSubmodules`).
Catalogue: qt-def-a1-module-with-no-free-submodules. -/
theorem hasNoFreeSubmodules_of_card_lt {A : Type*} [Ring A] [Algebra (ZMod 2) A]
    (g : SteenrodAlgebra.AOneGenerators A) {M : Type*} [AddCommGroup M] [Module A M] [Finite M]
    (hM : Nat.card M < 2 ^ 8) : g.HasNoFreeSubmodules M := by
  intro x
  by_contra hx
  have cells :
      freeSq1 (Pi.single 0 1) = Pi.single 1 1 ∧ freeSq1 (Pi.single 1 1) = 0 ∧
      freeSq1 (Pi.single 2 1) = Pi.single 3 1 ∧ freeSq1 (Pi.single 3 1) = 0 ∧
      freeSq1 (Pi.single 4 1) = Pi.single 5 1 ∧ freeSq1 (Pi.single 5 1) = 0 ∧
      freeSq1 (Pi.single 6 1) = Pi.single 7 1 ∧ freeSq1 (Pi.single 7 1) = 0 ∧
      freeSq2 (Pi.single 0 1) = Pi.single 2 1 ∧ freeSq2 (Pi.single 1 1) = Pi.single 4 1 ∧
      freeSq2 (Pi.single 2 1) = Pi.single 5 1 ∧ freeSq2 (Pi.single 3 1) = Pi.single 6 1 ∧
      freeSq2 (Pi.single 4 1) = 0 ∧ freeSq2 (Pi.single 5 1) = Pi.single 7 1 ∧
      freeSq2 (Pi.single 6 1) = 0 ∧ freeSq2 (Pi.single 7 1) = 0 := by
    decide
  obtain ⟨s10, s11, s12, s13, s14, s15, s16, s17, s20, s21, s22, s23, s24, s25, s26, s27⟩ := cells
  let y : Fin 8 → M := ![x, g.sq1 • x, g.sq2 • x, g.sq1 • g.sq2 • x, g.sq2 • g.sq1 • x,
    g.sq1 • g.sq2 • g.sq1 • x, g.sq2 • g.sq1 • g.sq2 • x, g.sq1 • g.sq2 • g.sq1 • g.sq2 • x]
  have y0 : cellLift (A := A) y (Pi.single 0 1) = x := cellLift_single y 0
  have y1 : cellLift (A := A) y (Pi.single 1 1) = g.sq1 • x := cellLift_single y 1
  have y2 : cellLift (A := A) y (Pi.single 2 1) = g.sq2 • x := cellLift_single y 2
  have y3 : cellLift (A := A) y (Pi.single 3 1) = g.sq1 • g.sq2 • x := cellLift_single y 3
  have y4 : cellLift (A := A) y (Pi.single 4 1) = g.sq2 • g.sq1 • x := cellLift_single y 4
  have y5 : cellLift (A := A) y (Pi.single 5 1) = g.sq1 • g.sq2 • g.sq1 • x := cellLift_single y 5
  have y6 : cellLift (A := A) y (Pi.single 6 1) = g.sq2 • g.sq1 • g.sq2 • x := cellLift_single y 6
  have y7 : cellLift (A := A) y (Pi.single 7 1) = g.sq1 • g.sq2 • g.sq1 • g.sq2 • x :=
    cellLift_single y 7
  have c1 : (cellLift (A := A) y).comp freeSq1 =
      (DistribSMul.toAddMonoidHom M g.sq1).comp (cellLift (A := A) y) := by
    refine free_addHom_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show cellLift (A := A) y (freeSq1 (Pi.single 0 1)) =
        g.sq1 • cellLift (A := A) y (Pi.single 0 1)
      rw [s10, y1, y0]
    · show cellLift (A := A) y (freeSq1 (Pi.single 1 1)) =
        g.sq1 • cellLift (A := A) y (Pi.single 1 1)
      rw [s11, map_zero, y1, sq1_sq1_smul]
    · show cellLift (A := A) y (freeSq1 (Pi.single 2 1)) =
        g.sq1 • cellLift (A := A) y (Pi.single 2 1)
      rw [s12, y3, y2]
    · show cellLift (A := A) y (freeSq1 (Pi.single 3 1)) =
        g.sq1 • cellLift (A := A) y (Pi.single 3 1)
      rw [s13, map_zero, y3, sq1_sq1_smul]
    · show cellLift (A := A) y (freeSq1 (Pi.single 4 1)) =
        g.sq1 • cellLift (A := A) y (Pi.single 4 1)
      rw [s14, y5, y4]
    · show cellLift (A := A) y (freeSq1 (Pi.single 5 1)) =
        g.sq1 • cellLift (A := A) y (Pi.single 5 1)
      rw [s15, map_zero, y5, sq1_sq1_smul]
    · show cellLift (A := A) y (freeSq1 (Pi.single 6 1)) =
        g.sq1 • cellLift (A := A) y (Pi.single 6 1)
      rw [s16, y7, y6]
    · show cellLift (A := A) y (freeSq1 (Pi.single 7 1)) =
        g.sq1 • cellLift (A := A) y (Pi.single 7 1)
      rw [s17, map_zero, y7, sq1_sq1_smul]
  have c2 : (cellLift (A := A) y).comp freeSq2 =
      (DistribSMul.toAddMonoidHom M g.sq2).comp (cellLift (A := A) y) := by
    refine free_addHom_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show cellLift (A := A) y (freeSq2 (Pi.single 0 1)) =
        g.sq2 • cellLift (A := A) y (Pi.single 0 1)
      rw [s20, y2, y0]
    · show cellLift (A := A) y (freeSq2 (Pi.single 1 1)) =
        g.sq2 • cellLift (A := A) y (Pi.single 1 1)
      rw [s21, y4, y1]
    · show cellLift (A := A) y (freeSq2 (Pi.single 2 1)) =
        g.sq2 • cellLift (A := A) y (Pi.single 2 1)
      rw [s22, y5, y2, sq2_sq2_smul]
    · show cellLift (A := A) y (freeSq2 (Pi.single 3 1)) =
        g.sq2 • cellLift (A := A) y (Pi.single 3 1)
      rw [s23, y6, y3]
    · show cellLift (A := A) y (freeSq2 (Pi.single 4 1)) =
        g.sq2 • cellLift (A := A) y (Pi.single 4 1)
      rw [s24, map_zero, y4, sq2_sq2_smul, sq1_sq1_smul, smul_zero, smul_zero]
    · show cellLift (A := A) y (freeSq2 (Pi.single 5 1)) =
        g.sq2 • cellLift (A := A) y (Pi.single 5 1)
      rw [s25, y7, y5, sq1_sq2_sq1_sq2_smul]
    · show cellLift (A := A) y (freeSq2 (Pi.single 6 1)) =
        g.sq2 • cellLift (A := A) y (Pi.single 6 1)
      rw [s26, map_zero, y6, sq2_sq2_smul, sq1_sq1_smul, smul_zero, smul_zero]
    · show cellLift (A := A) y (freeSq2 (Pi.single 7 1)) =
        g.sq2 • cellLift (A := A) y (Pi.single 7 1)
      rw [s27, map_zero, y7, sq1_sq2_sq1_sq2_smul, sq2_sq2_smul, sq1_sq1_smul, smul_zero,
        smul_zero]
  have hker : (cellLift (A := A) y).ker = ⊥ := by
    by_contra hne
    have h7 : (Pi.single 7 1 : Fin 8 → ZMod 2) ∈ (cellLift (A := A) y).ker := by
      refine free_socle _ (fun v hv => ?_) (fun v hv => ?_) hne
      · show cellLift (A := A) y (freeSq1 v) = 0
        have hv' : cellLift (A := A) y v = 0 := hv
        have h : cellLift (A := A) y (freeSq1 v) = g.sq1 • cellLift (A := A) y v :=
          DFunLike.congr_fun c1 v
        rw [h, hv', smul_zero]
      · show cellLift (A := A) y (freeSq2 v) = 0
        have hv' : cellLift (A := A) y v = 0 := hv
        have h : cellLift (A := A) y (freeSq2 v) = g.sq2 • cellLift (A := A) y v :=
          DFunLike.congr_fun c2 v
        rw [h, hv', smul_zero]
    apply hx
    have h7' : cellLift (A := A) y (Pi.single 7 1) = 0 := h7
    rw [y7] at h7'
    show (g.sq2 * g.sq2 * g.sq2) • x = 0
    rw [mul_smul, mul_smul, sq2_sq2_smul, h7']
  have hinj : Function.Injective (cellLift (A := A) y) :=
    (AddMonoidHom.ker_eq_bot_iff _).mp hker
  have hcard : Nat.card (Fin 8 → ZMod 2) ≤ Nat.card M := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hcard
  exact absurd hM (not_lt.mpr hcard)

/-- Rigidity of the Joker: an `A(1)`-structure on `𝔽₂⁵` equals `Joker.action` exactly when its
`Sq¹` and `Sq²` raise the degree of `Joker.grading` by one and by two and its `Sq²Sq²` is nonzero
(tests every edge of `SteenrodAlgebra.Joker.action` against `SteenrodAlgebra.Joker.grading`).
Catalogue: qt-def-joker-spectrum. -/
theorem joker_action_unique
    (g : SteenrodAlgebra.AOneGenerators (Module.End (ZMod 2) SteenrodAlgebra.Joker)) :
    g = SteenrodAlgebra.Joker.action ↔
      (∀ (n : ℤ) (v : SteenrodAlgebra.Joker), v ∈ SteenrodAlgebra.Joker.grading n →
        g.sq1 • v ∈ SteenrodAlgebra.Joker.grading (n + 1)) ∧
      (∀ (n : ℤ) (v : SteenrodAlgebra.Joker), v ∈ SteenrodAlgebra.Joker.grading n →
        g.sq2 • v ∈ SteenrodAlgebra.Joker.grading (n + 2)) ∧
      g.sq2 * g.sq2 ≠ 0 := by
  have cells :
      SteenrodAlgebra.Joker.action.sq1 • (Pi.single 0 1 : SteenrodAlgebra.Joker) = Pi.single 1 1 ∧
      SteenrodAlgebra.Joker.action.sq1 • (Pi.single 1 1 : SteenrodAlgebra.Joker) = 0 ∧
      SteenrodAlgebra.Joker.action.sq1 • (Pi.single 2 1 : SteenrodAlgebra.Joker) = 0 ∧
      SteenrodAlgebra.Joker.action.sq1 • (Pi.single 3 1 : SteenrodAlgebra.Joker) = Pi.single 4 1 ∧
      SteenrodAlgebra.Joker.action.sq1 • (Pi.single 4 1 : SteenrodAlgebra.Joker) = 0 ∧
      SteenrodAlgebra.Joker.action.sq2 • (Pi.single 0 1 : SteenrodAlgebra.Joker) = Pi.single 2 1 ∧
      SteenrodAlgebra.Joker.action.sq2 • (Pi.single 1 1 : SteenrodAlgebra.Joker) = Pi.single 3 1 ∧
      SteenrodAlgebra.Joker.action.sq2 • (Pi.single 2 1 : SteenrodAlgebra.Joker) = Pi.single 4 1 ∧
      SteenrodAlgebra.Joker.action.sq2 • (Pi.single 3 1 : SteenrodAlgebra.Joker) = 0 ∧
      SteenrodAlgebra.Joker.action.sq2 • (Pi.single 4 1 : SteenrodAlgebra.Joker) = 0 := by
    decide
  obtain ⟨c10, c11, c12, c13, c14, c20, c21, c22, c23, c24⟩ := cells
  constructor
  · rintro rfl
    refine ⟨?_, ?_, fun h => ?_⟩
    ·
      intro n v hv j hj
      have hs : ∀ w : SteenrodAlgebra.Joker,
          SteenrodAlgebra.Joker.action.sq1 • w = ![0, w 0, 0, 0, w 3] := by
        decide
      rw [hs]
      fin_cases j
      · rfl
      · exact hv 0 fun h => hj (by subst h; rfl)
      · rfl
      · rfl
      · exact hv 3 fun h => hj (by subst h; rfl)
    ·
      intro n v hv j hj
      have hs : ∀ w : SteenrodAlgebra.Joker,
          SteenrodAlgebra.Joker.action.sq2 • w = ![0, 0, w 0, w 1, w 2] := by
        decide
      rw [hs]
      fin_cases j
      · rfl
      · rfl
      · exact hv 0 fun h => hj (by subst h; rfl)
      · exact hv 1 fun h => hj (by subst h; rfl)
      · exact hv 2 fun h => hj (by subst h; rfl)
    ·
      have h4 : (SteenrodAlgebra.Joker.action.sq2 * SteenrodAlgebra.Joker.action.sq2) •
          (Pi.single 0 1 : SteenrodAlgebra.Joker) = 0 := by
        rw [h, zero_smul]
      rw [mul_smul, c20, c22] at h4
      exact one_ne_zero ((Pi.single_eq_zero_iff (M := fun _ : Fin 5 => ZMod 2)).mp h4)
  · rintro ⟨h1, h2, hne⟩
    obtain ⟨a0, s10⟩ : ∃ a, g.sq1 • (Pi.single 0 1 : SteenrodAlgebra.Joker) = Pi.single 1 a :=
      ⟨_, eq_single_of_mem_grading 1 rfl (h1 _ _ (single_mem_grading 0 1))⟩
    obtain ⟨a1, s11⟩ : ∃ a, g.sq1 • (Pi.single 1 1 : SteenrodAlgebra.Joker) = Pi.single 2 a :=
      ⟨_, eq_single_of_mem_grading 2 rfl (h1 _ _ (single_mem_grading 1 1))⟩
    obtain ⟨a2, s12⟩ : ∃ a, g.sq1 • (Pi.single 2 1 : SteenrodAlgebra.Joker) = Pi.single 3 a :=
      ⟨_, eq_single_of_mem_grading 3 rfl (h1 _ _ (single_mem_grading 2 1))⟩
    obtain ⟨a3, s13⟩ : ∃ a, g.sq1 • (Pi.single 3 1 : SteenrodAlgebra.Joker) = Pi.single 4 a :=
      ⟨_, eq_single_of_mem_grading 4 rfl (h1 _ _ (single_mem_grading 3 1))⟩
    have s14 : g.sq1 • (Pi.single 4 1 : SteenrodAlgebra.Joker) = 0 :=
      eq_zero_of_mem_grading (by decide) (h1 _ _ (single_mem_grading 4 1))
    obtain ⟨b0, s20⟩ : ∃ b, g.sq2 • (Pi.single 0 1 : SteenrodAlgebra.Joker) = Pi.single 2 b :=
      ⟨_, eq_single_of_mem_grading 2 rfl (h2 _ _ (single_mem_grading 0 1))⟩
    obtain ⟨b1, s21⟩ : ∃ b, g.sq2 • (Pi.single 1 1 : SteenrodAlgebra.Joker) = Pi.single 3 b :=
      ⟨_, eq_single_of_mem_grading 3 rfl (h2 _ _ (single_mem_grading 1 1))⟩
    obtain ⟨b2, s22⟩ : ∃ b, g.sq2 • (Pi.single 2 1 : SteenrodAlgebra.Joker) = Pi.single 4 b :=
      ⟨_, eq_single_of_mem_grading 4 rfl (h2 _ _ (single_mem_grading 2 1))⟩
    have s23 : g.sq2 • (Pi.single 3 1 : SteenrodAlgebra.Joker) = 0 :=
      eq_zero_of_mem_grading (by decide) (h2 _ _ (single_mem_grading 3 1))
    have s24 : g.sq2 • (Pi.single 4 1 : SteenrodAlgebra.Joker) = 0 :=
      eq_zero_of_mem_grading (by decide) (h2 _ _ (single_mem_grading 4 1))
    have r1 : a0 * a1 = 0 := by
      have h : (g.sq1 * g.sq1) • (Pi.single 0 1 : SteenrodAlgebra.Joker) = 0 := by
        rw [g.sq1_mul_sq1, zero_smul]
      rw [mul_smul, s10, end_smul_single_of _ s11] at h
      exact (Pi.single_eq_zero_iff (M := fun _ : Fin 5 => ZMod 2)).mp h
    have r2 : a2 * a3 = 0 := by
      have h : (g.sq1 * g.sq1) • (Pi.single 2 1 : SteenrodAlgebra.Joker) = 0 := by
        rw [g.sq1_mul_sq1, zero_smul]
      rw [mul_smul, s12, end_smul_single_of _ s13] at h
      exact (Pi.single_eq_zero_iff (M := fun _ : Fin 5 => ZMod 2)).mp h
    have r3 : b0 * b2 = a0 * b1 * a3 := by
      have h : (g.sq2 * g.sq2) • (Pi.single 0 1 : SteenrodAlgebra.Joker) =
          (g.sq1 * g.sq2 * g.sq1) • (Pi.single 0 1 : SteenrodAlgebra.Joker) := by
        rw [g.sq2_mul_sq2]
      rw [mul_smul, s20, end_smul_single_of _ s22, mul_smul, mul_smul, s10,
        end_smul_single_of _ s21, end_smul_single_of _ s13] at h
      exact Pi.single_injective 4 h
    have r4 : b0 * b2 ≠ 0 := by
      intro h0
      refine hne (joker_end_ext ?_ ?_ ?_ ?_ ?_)
      · rw [mul_smul, s20, end_smul_single_of _ s22, h0, Pi.single_zero, zero_smul]
      · rw [mul_smul, s21, end_smul_single_zero _ s23, zero_smul]
      · rw [mul_smul, s22, end_smul_single_zero _ s24, zero_smul]
      · rw [mul_smul, s23, smul_zero, zero_smul]
      · rw [mul_smul, s24, smul_zero, zero_smul]
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := f2_key a0 b1 a3 b0 b2 r3 r4
    rw [one_mul] at r1
    rw [mul_one] at r2
    subst r1 r2
    refine aOneGenerators_ext (joker_end_ext ?_ ?_ ?_ ?_ ?_) (joker_end_ext ?_ ?_ ?_ ?_ ?_)
    · rw [s10, c10]
    · rw [s11, c11, Pi.single_zero]
    · rw [s12, c12, Pi.single_zero]
    · rw [s13, c13]
    · rw [s14, c14]
    · rw [s20, c20]
    · rw [s21, c21]
    · rw [s22, c22]
    · rw [s23, c23]
    · rw [s24, c24]

end SteenrodAlgebra
