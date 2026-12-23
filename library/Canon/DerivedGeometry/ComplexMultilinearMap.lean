import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators

/-!
# Multilinear maps of complexes of sheaves of modules

Let `f : Y ⟶ X` be a morphism of schemes, let `K a` be finitely many cochain complexes of
`O_X`-modules, indexed by a linearly ordered type, and let `L` be a cochain complex of
`O_Y`-modules. A multilinear map from the `K a` to `L` over `f` sends homogeneous sections of the
`K a` over an open `U` of `X` to a section of `L` over `f ⁻¹ U`, linearly in each variable along
`f`, compatibly with restrictions, in total degree, and commuting with the differentials by the
Leibniz rule with the Koszul sign. Multilinear maps of this kind represent the maps from the
pullback of the tensor product of the `K a` to `L`, without a choice of either.

## Main definitions

* `AlgebraicGeometry.Scheme.GradedSection`: a homogeneous section of a complex over an open.
* `AlgebraicGeometry.Scheme.ComplexMultilinearMap`: multilinear maps of complexes over a morphism.
* `AlgebraicGeometry.Scheme.ComplexMultilinearMap.ofUnique`: the identity as a map of one variable.
* `AlgebraicGeometry.Scheme.ComplexMultilinearMap.comp`: composition, with the Koszul sign of the
  shuffle of the variables.
-/

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- A homogeneous section over `U` of a cochain complex of `O_X`-modules: a degree with a section
of the term in that degree. -/
abbrev GradedSection (K : CochainComplex X.Modules ℤ) (U : X.Opens) : Type u :=
  Σ n : ℤ, Γ(K.X n, U)

namespace GradedSection

variable {K : CochainComplex X.Modules ℤ} {U V : X.Opens}

/-- The restriction of a homogeneous section to a smaller open. -/
noncomputable def restrict (i : U ⟶ V) (x : GradedSection K V) : GradedSection K U :=
  ⟨x.1, (K.X x.1).presheaf.map i.op x.2⟩

/-- The differential of a homogeneous section, one degree higher. -/
noncomputable def differential (x : GradedSection K U) : GradedSection K U :=
  ⟨x.1 + 1, (K.d x.1 (x.1 + 1)).app U x.2⟩

open Classical in
/-- The component in degree `n` of a homogeneous section: the section if it has degree `n`, and
zero otherwise. -/
noncomputable def component (x : GradedSection K U) (n : ℤ) : Γ(K.X n, U) :=
  if h : x.1 = n then h ▸ x.2 else 0

/-- The component of a homogeneous section in its own degree is the section. -/
@[simp]
theorem component_self (x : GradedSection K U) : x.component x.1 = x.2 := by
  simp [component]

/-- The component of a homogeneous section in another degree vanishes. -/
theorem component_of_ne (x : GradedSection K U) {n : ℤ} (h : x.1 ≠ n) : x.component n = 0 := by
  simp [component, h]

end GradedSection


/-- A *multilinear map* from a finite family `K` of cochain complexes of `O_X`-modules to a cochain
complex `L` of `O_Y`-modules over a morphism `f : Y ⟶ X` of schemes, of degree zero: for
homogeneous sections `x a` of `K a` over an open `U` of `X` it gives a section of `L^n` over
`f ⁻¹ U`, which vanishes unless `n` is the sum of the degrees of the `x a`. It is additive in each
variable and linear along `f`, commutes with restrictions, and satisfies the Leibniz rule
`d φ(x) = ∑ a, (-1) ^ (∑ b < a, |x b|) • φ(…, d (x a), …)`.

These are the multimorphisms of the symmetric multicategory of complexes of modules with Koszul
signs: a map from the pullback along `f` of the tensor product of the `K a` to `L`.

See more: standard textbooks
Convention: complexes are indexed cohomologically; the variables are ordered by the linear order of the index type, which fixes the Koszul signs. -/
@[ext]
structure ComplexMultilinearMap (f : Y ⟶ X) {ι : Type} [Fintype ι] [LinearOrder ι]
    (K : ι → CochainComplex X.Modules ℤ) (L : CochainComplex Y.Modules ℤ) : Type u where
  /-- The value in degree `n` on a family of homogeneous sections. -/
  app (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (n : ℤ) : Γ(L.X n, f ⁻¹ᵁ U)
  /-- The map has degree zero. -/
  app_eq_zero (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (n : ℤ)
    (h : ∑ a, (x a).1 ≠ n) : app U x n = 0
  /-- The map is additive in each variable. -/
  map_add (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (a : ι) (m : ℤ)
    (v w : Γ((K a).X m, U)) (n : ℤ) :
    app U (Function.update x a ⟨m, v + w⟩) n =
      app U (Function.update x a ⟨m, v⟩) n + app U (Function.update x a ⟨m, w⟩) n
  /-- The map is linear along `f` in each variable. -/
  map_smul (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (a : ι) (m : ℤ) (r : Γ(X, U))
    (v : Γ((K a).X m, U)) (n : ℤ) :
    app U (Function.update x a ⟨m, r • v⟩) n =
      f.app U r • app U (Function.update x a ⟨m, v⟩) n
  /-- The map commutes with restriction to smaller opens. -/
  naturality {U V : X.Opens} (i : U ⟶ V) (x : ∀ a, GradedSection (K a) V) (n : ℤ) :
    (L.X n).presheaf.map ((TopologicalSpace.Opens.map f.base).map i).op (app V x n) =
      app U (fun a => (x a).restrict i) n
  /-- The Leibniz rule, with the Koszul sign. -/
  leibniz (U : X.Opens) (x : ∀ a, GradedSection (K a) U) (n : ℤ) :
    (L.d n (n + 1)).app (f ⁻¹ᵁ U) (app U x n) =
      ∑ a, (∑ b ∈ Finset.univ.filter (· < a), (x b).1).negOnePow •
        app U (Function.update x a (x a).differential) (n + 1)

namespace ComplexMultilinearMap

open GradedSection

/-- The identity, as a multilinear map in a single variable over the identity morphism. -/
noncomputable def ofUnique {ι : Type} [Fintype ι] [LinearOrder ι] [Unique ι]
    (K : ι → CochainComplex X.Modules ℤ) : ComplexMultilinearMap (𝟙 X) K (K default) where
  app _ x n := (x default).component n
  app_eq_zero U x n h := component_of_ne _ (by simpa using h)
  map_add U x a m v w n := by
    obtain rfl := Unique.eq_default a
    rw [Function.update_self, Function.update_self, Function.update_self]
    by_cases h : m = n
    · subst h
      exact (component_self ⟨m, v + w⟩).trans
        (congrArg₂ (· + ·) (component_self ⟨m, v⟩).symm (component_self ⟨m, w⟩).symm)
    · rw [component_of_ne ⟨m, v + w⟩ h, component_of_ne ⟨m, v⟩ h, component_of_ne ⟨m, w⟩ h]
      exact (add_zero 0).symm
  map_smul U x a m r v n := by
    obtain rfl := Unique.eq_default a
    rw [Function.update_self, Function.update_self]
    by_cases h : m = n
    · subst h
      exact (component_self ⟨m, r • v⟩).trans (congrArg (r • ·) (component_self ⟨m, v⟩).symm)
    · rw [component_of_ne ⟨m, r • v⟩ h, component_of_ne ⟨m, v⟩ h]
      exact (smul_zero (A := Γ((K default).X n, U)) r).symm
  naturality {U V} i x n := by
    by_cases h : (x default).1 = n
    · subst h
      rw [component_self]
      exact (component_self ((x default).restrict i)).symm
    · rw [component_of_ne _ h, component_of_ne ((x default).restrict i) h]
      exact map_zero _
  leibniz U x n := by
    simp only [Fintype.sum_unique, Finset.sum_filter, lt_irrefl, if_false, Int.negOnePow_zero,
      Function.update_self]
    refine Eq.trans ?_ (one_smul _ _).symm
    by_cases h : (x default).1 = n
    · subst h
      rw [component_self]
      exact (component_self (x default).differential).symm
    · rw [component_of_ne _ h,
        component_of_ne (x default).differential (by simpa [differential] using h)]
      exact map_zero _

section Comp

variable {f : Y ⟶ X} {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex X.Modules ℤ} {L : CochainComplex Y.Modules ℤ}

/-- The value of a multilinear map on homogeneous sections, as a homogeneous section of degree
the sum of their degrees. -/
noncomputable def out (φ : ComplexMultilinearMap f K L) (U : X.Opens)
    (x : ∀ a, GradedSection (K a) U) : GradedSection L (f ⁻¹ᵁ U) :=
  ⟨∑ a, (x a).1, φ.app U x (∑ a, (x a).1)⟩

/-- The value of a multilinear map as a homogeneous section may be computed in any degree equal
to the sum of the degrees. -/
theorem out_eq (φ : ComplexMultilinearMap f K L) (U : X.Opens) (x : ∀ a, GradedSection (K a) U)
    {n : ℤ} (h : ∑ a, (x a).1 = n) : φ.out U x = ⟨n, φ.app U x n⟩ := by
  subst h; rfl

/-- The value of a multilinear map as a function of one of the variables, in a fixed degree. -/
noncomputable def applyAt (φ : ComplexMultilinearMap f K L) (U : X.Opens)
    (x : ∀ a, GradedSection (K a) U) (a : ι) (m n : ℤ) :
    Γ((K a).X m, U) →+ Γ(L.X n, f ⁻¹ᵁ U) :=
  AddMonoidHom.mk' (fun v => φ.app U (Function.update x a ⟨m, v⟩) n)
    fun v w => φ.map_add U x a m v w n

@[simp]
theorem applyAt_apply (φ : ComplexMultilinearMap f K L) (U : X.Opens)
    (x : ∀ a, GradedSection (K a) U) (a : ι) (m n : ℤ) (v : Γ((K a).X m, U)) :
    φ.applyAt U x a m n v = φ.app U (Function.update x a ⟨m, v⟩) n :=
  rfl

/-- The sum of the products `d p * d q` over the pairs of variables `q < p` whose blocks, given by
`π`, are in the other order: the exponent of the Koszul sign that sorts the variables by block. -/
def koszulExponent {κ : Type} [LinearOrder κ] (π : ι → κ) (d : ι → ℤ) : ℤ :=
  ∑ p, ∑ q, if q < p ∧ π p < π q then d p * d q else 0

/-- Raising one degree by one changes the Koszul exponent by the sum of the degrees of the
variables that are out of order with it. -/
theorem koszulExponent_update {κ : Type} [LinearOrder κ] (π : ι → κ) (d : ι → ℤ) (p : ι) :
    koszulExponent π (Function.update d p (d p + 1)) = koszulExponent π d +
      ((∑ q, if q < p ∧ π p < π q then d q else 0) +
        ∑ q, if p < q ∧ π q < π p then d q else 0) := by
  have key : ∀ r q, (if q < r ∧ π r < π q then
      Function.update d p (d p + 1) r * Function.update d p (d p + 1) q else 0) =
      (if q < r ∧ π r < π q then d r * d q else 0) +
        ((if r = p then if q < p ∧ π p < π q then d q else 0 else 0) +
          if q = p then if p < r ∧ π r < π p then d r else 0 else 0) := by
    intro r q
    by_cases hr : r = p <;> by_cases hq : q = p
    · subst hr hq; simp
    · subst hr; simp [hq]; split_ifs <;> ring
    · subst hq; simp [hr]; split_ifs <;> ring
    · simp [hr, hq]
  simp only [koszulExponent, key, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun r q => if q = p then if p < r ∧ π r < π p then d r else 0 else 0)]
  simp

/-- The sign identity behind the Leibniz rule of a composite: sorting by block before or after
differentiating the variable `p` gives the same sign. -/
theorem koszulExponent_update_negOnePow {κ : Type} [LinearOrder κ] (π : ι → κ) (d : ι → ℤ)
    (p : ι) :
    (koszulExponent π d + ((∑ q, if π q < π p then d q else 0) +
        ∑ q, if π q = π p ∧ q < p then d q else 0)).negOnePow =
      ((∑ q ∈ Finset.univ.filter (· < p), d q) +
        koszulExponent π (Function.update d p (d p + 1))).negOnePow := by
  have split : ∀ q, (if q < p then d q else 0) +
      (if p < q ∧ π q < π p then d q else 0) =
      (if π q < π p then d q else 0) + (if π q = π p ∧ q < p then d q else 0) +
        (if q < p ∧ π p < π q then d q else 0) := by
    intro q
    rcases lt_trichotomy q p with h | h | h <;> rcases lt_trichotomy (π q) (π p) with h' | h' | h'
    all_goals simp_all [lt_asymm, ne_of_lt, ne_of_gt]
  rw [koszulExponent_update, Finset.sum_filter, Int.negOnePow_eq_iff]
  have hsum := Finset.sum_congr rfl fun q (_ : q ∈ Finset.univ) => split q
  simp only [Finset.sum_add_distrib] at hsum
  exact ⟨-(∑ q, if q < p ∧ π p < π q then d q else 0), by linarith⟩

/-- Signs on the variables of a multilinear map come out as the product of the signs. -/
theorem app_negOnePow_smul (φ : ComplexMultilinearMap f K L) (U : X.Opens)
    (y : ∀ a, GradedSection (K a) U) (c : ι → ℤ) (n : ℤ) :
    φ.app U (fun a => ⟨(y a).1, (c a).negOnePow • (y a).2⟩) n =
      (∑ a, c a).negOnePow • φ.app U y n := by
  suffices key : ∀ s : Finset ι,
      φ.app U (fun a => if a ∈ s then ⟨(y a).1, (c a).negOnePow • (y a).2⟩ else y a) n =
        (∑ a ∈ s, c a).negOnePow • φ.app U y n by simpa using key Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ : (fun b => if b ∈ insert a s then ⟨(y b).1, (c b).negOnePow • (y b).2⟩ else y b) =
        Function.update (fun b => if b ∈ s then ⟨(y b).1, (c b).negOnePow • (y b).2⟩ else y b) a
          (⟨(y a).1, (c a).negOnePow • (y a).2⟩ : GradedSection (K a) U) := by
      funext b
      by_cases h : b = a
      · subst h; simp
      · simp [h]
    have h₂ : Function.update
        (fun b => if b ∈ s then ⟨(y b).1, (c b).negOnePow • (y b).2⟩ else y b) a
          (⟨(y a).1, (y a).2⟩ : GradedSection (K a) U) =
        fun b => if b ∈ s then ⟨(y b).1, (c b).negOnePow • (y b).2⟩ else y b := by
      funext b
      by_cases h : b = a
      · subst h; simp [ha]
      · simp [h]
    rw [h₁, ← applyAt_apply, Units.smul_def, map_zsmul, ← Units.smul_def, applyAt_apply, h₂, ih,
      smul_smul, ← Int.negOnePow_add, Finset.sum_insert ha]

/-- Sorting by blocks and then the blocks by bigger blocks gives the same sign as sorting by the
bigger blocks and then, within each of them, by the blocks. -/
theorem koszulExponent_comp {κ μ : Type} [Fintype κ] [LinearOrder κ] [LinearOrder μ]
    (π : ι → κ) (ρ : κ → μ) (d : ι → ℤ) :
    (koszulExponent π d + ∑ a, ∑ b,
        if b < a ∧ ρ a < ρ b then (∑ p, if π p = a then d p else 0) *
          (∑ q, if π q = b then d q else 0) else 0).negOnePow =
      (koszulExponent (fun i => ρ (π i)) d +
        ∑ p, ∑ q, if ρ (π p) = ρ (π q) then
          (if q < p ∧ π p < π q then d p * d q else 0) else 0).negOnePow := by
  have h₁ : (∑ a, ∑ b,
      if b < a ∧ ρ a < ρ b then (∑ p, if π p = a then d p else 0) *
          (∑ q, if π q = b then d q else 0) else 0) =
      ∑ p, ∑ q, if π q < π p ∧ ρ (π p) < ρ (π q) then d p * d q else 0 := by
    have hab : ∀ a b, (if b < a ∧ ρ a < ρ b then (∑ p, if π p = a then d p else 0) *
        (∑ q, if π q = b then d q else 0) else 0) =
        ∑ p, ∑ q, if π p = a ∧ π q = b ∧ b < a ∧ ρ a < ρ b then d p * d q else 0 := fun a b => by
      by_cases h : b < a ∧ ρ a < ρ b <;> simp [h, Finset.sum_mul_sum, ite_and]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> simp
    simp only [hab]
    refine ((Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    refine ((Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [ite_and]
  have h₂ : (∑ p, ∑ q, if π q < π p ∧ ρ (π p) < ρ (π q) then d p * d q else 0) =
      (∑ p, ∑ q, if q < p ∧ π q < π p ∧ ρ (π p) < ρ (π q) then d p * d q else 0) +
        ∑ p, ∑ q, if q < p ∧ π p < π q ∧ ρ (π q) < ρ (π p) then d p * d q else 0 := by
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases lt_trichotomy q p with h | h | h <;> simp [h, lt_asymm, mul_comm]
  rw [h₁, h₂, Int.negOnePow_eq_iff]
  refine ⟨∑ p, ∑ q, if q < p ∧ π p < π q ∧ ρ (π q) < ρ (π p) then d p * d q else 0, ?_⟩
  simp only [koszulExponent, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q < p
  · rcases lt_trichotomy (π p) (π q) with h' | h' | h'
    · rcases lt_trichotomy (ρ (π p)) (ρ (π q)) with h'' | h'' | h'' <;>
        simp [h, h', h'', h'.not_gt, lt_asymm, ne_of_lt, ne_of_gt]
    · simp [h, h']
    · rcases lt_trichotomy (ρ (π p)) (ρ (π q)) with h'' | h'' | h'' <;>
        simp [h, h', h'', h'.not_gt, lt_asymm, ne_of_lt, ne_of_gt]
  · simp [h]

variable {Z : Scheme.{u}} {g : Z ⟶ Y} {κ : Type} [Fintype κ] [LinearOrder κ]
  {σ : κ → Type} [∀ j, Fintype (σ j)] [∀ j, LinearOrder (σ j)]
  {M : κ → CochainComplex Y.Modules ℤ} {N : CochainComplex Z.Modules ℤ}

/-- The family of values of the inner maps of a composite. -/
noncomputable def innerValues (e : (Σ j, σ j) ≃ ι)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j)) (U : X.Opens)
    (x : ∀ i, GradedSection (K i) U) (j : κ) : GradedSection (M j) (f ⁻¹ᵁ U) :=
  (φ j).out U fun a => x (e ⟨j, a⟩)

omit [Fintype ι] [Fintype κ] in
/-- Changing one variable changes the value of the inner map of its block alone. -/
theorem innerValues_update (e : (Σ j, σ j) ≃ ι)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j)) (U : X.Opens)
    (x : ∀ i, GradedSection (K i) U) (j : κ) (a : σ j) (z : GradedSection (K (e ⟨j, a⟩)) U) :
    innerValues e φ U (Function.update x (e ⟨j, a⟩) z) =
      Function.update (innerValues e φ U x) j
        ((φ j).out U (Function.update (fun a' => x (e ⟨j, a'⟩)) a z)) := by
  funext j'
  by_cases h : j' = j
  · subst h
    rw [Function.update_self]
    refine congrArg ((φ j').out U) (funext fun a' => ?_)
    by_cases h' : a' = a
    · subst h'; simp
    · rw [Function.update_of_ne h', Function.update_of_ne]
      simpa using h'
  · rw [Function.update_of_ne h]
    refine congrArg ((φ j').out U) (funext fun a' => ?_)
    rw [Function.update_of_ne]
    simp [Sigma.ext_iff, h]

/-- The value of a composite of multilinear maps: the value of the outer map on the values of the
inner maps, with the Koszul sign of sorting the variables by block. -/
noncomputable def compApp (e : (Σ j, σ j) ≃ ι)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j))
    (ψ : ComplexMultilinearMap g M N) (U : X.Opens) (x : ∀ i, GradedSection (K i) U) (n : ℤ) :
    Γ(N.X n, g ⁻¹ᵁ (f ⁻¹ᵁ U)) :=
  (koszulExponent (fun i => (e.symm i).1) fun i => (x i).1).negOnePow •
    ψ.app (f ⁻¹ᵁ U) (innerValues e φ U x) n

/-- Changing one variable changes its degree and the value of the inner map of its block. -/
theorem compApp_update (e : (Σ j, σ j) ≃ ι)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j))
    (ψ : ComplexMultilinearMap g M N) (U : X.Opens) (x : ∀ i, GradedSection (K i) U) (j : κ)
    (a : σ j) (m : ℤ) (z : Γ((K (e ⟨j, a⟩)).X m, U)) (n : ℤ) :
    compApp e φ ψ U (Function.update x (e ⟨j, a⟩) ⟨m, z⟩) n =
      (koszulExponent (fun i => (e.symm i).1)
          (Function.update (fun i => (x i).1) (e ⟨j, a⟩) m)).negOnePow •
        ψ.app (f ⁻¹ᵁ U) (Function.update (innerValues e φ U x) j
          ⟨m + ∑ a' ∈ Finset.univ.erase a, (x (e ⟨j, a'⟩)).1,
            (φ j).applyAt U (fun a' => x (e ⟨j, a'⟩)) a m _ z⟩) n := by
    have hd : ∀ z : Γ((K (e ⟨j, a⟩)).X m, U),
        (fun i => (Function.update x (e ⟨j, a⟩) ⟨m, z⟩ i).1) =
          Function.update (fun i => (x i).1) (e ⟨j, a⟩) m := fun z => funext fun i => by
      by_cases h : i = e ⟨j, a⟩
      · subst h; simp
      · simp [h]
    have ho : ∀ z : Γ((K (e ⟨j, a⟩)).X m, U),
        (φ j).out U (Function.update (fun a' => x (e ⟨j, a'⟩)) a ⟨m, z⟩) =
          ⟨m + ∑ a' ∈ Finset.univ.erase a, (x (e ⟨j, a'⟩)).1,
            (φ j).applyAt U (fun a' => x (e ⟨j, a'⟩)) a m _ z⟩ := fun z => out_eq _ _ _ <| by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun b hb => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]
    rw [compApp, hd, innerValues_update, ho]

/-- The value of a composite is additive in each variable. -/
theorem compApp_map_add (e : (Σ j, σ j) ≃ ι)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j))
    (ψ : ComplexMultilinearMap g M N) (U : X.Opens) (x : ∀ i, GradedSection (K i) U) (i : ι)
    (m : ℤ) (v w : Γ((K i).X m, U)) (n : ℤ) :
    compApp e φ ψ U (Function.update x i ⟨m, v + w⟩) n =
      compApp e φ ψ U (Function.update x i ⟨m, v⟩) n +
        compApp e φ ψ U (Function.update x i ⟨m, w⟩) n := by
  obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective i
  rw [compApp_update, compApp_update, compApp_update, _root_.map_add, ψ.map_add, smul_add]

/-- The value of a composite is linear along the composite morphism in each variable. -/
theorem compApp_map_smul (e : (Σ j, σ j) ≃ ι)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j))
    (ψ : ComplexMultilinearMap g M N) (U : X.Opens) (x : ∀ i, GradedSection (K i) U) (i : ι)
    (m : ℤ) (r : Γ(X, U)) (v : Γ((K i).X m, U)) (n : ℤ) :
    compApp e φ ψ U (Function.update x i ⟨m, r • v⟩) n =
      g.app (f ⁻¹ᵁ U) (f.app U r) • compApp e φ ψ U (Function.update x i ⟨m, v⟩) n := by
  obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective i
  rw [compApp_update, compApp_update, applyAt_apply, applyAt_apply, (φ j).map_smul, ψ.map_smul]
  exact (smul_comm (g.app (f ⁻¹ᵁ U) (f.app U r)) _ _).symm

/-- The value of a composite satisfies the Leibniz rule with the Koszul sign. -/
theorem compApp_leibniz (e : (Σ j, σ j) ≃ ι) (he : ∀ j, StrictMono fun a => e ⟨j, a⟩)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j))
    (ψ : ComplexMultilinearMap g M N) (U : X.Opens) (x : ∀ i, GradedSection (K i) U) (n : ℤ) :
    (N.d n (n + 1)).app (g ⁻¹ᵁ (f ⁻¹ᵁ U)) (compApp e φ ψ U x n) =
      ∑ i, (∑ b ∈ Finset.univ.filter (· < i), (x b).1).negOnePow •
        compApp e φ ψ U (Function.update x i (x i).differential) (n + 1) := by
  simp only [compApp, Units.smul_def, map_zsmul]
  simp only [← Units.smul_def]
  rw [ψ.leibniz]
  simp only [Finset.smul_sum, smul_smul]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy : (innerValues e φ U x j).differential =
      ⟨(∑ a, (x (e ⟨j, a⟩)).1) + 1,
        ∑ a, (∑ b ∈ Finset.univ.filter (· < a), (x (e ⟨j, b⟩)).1).negOnePow •
          (φ j).app U (Function.update (fun a' => x (e ⟨j, a'⟩)) a (x (e ⟨j, a⟩)).differential)
            ((∑ a, (x (e ⟨j, a⟩)).1) + 1)⟩ :=
    Sigma.ext rfl (heq_of_eq ((φ j).leibniz U _ _))
  rw [hy, ← applyAt_apply, map_sum]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [innerValues_update]
  have ho : (φ j).out U
      (Function.update (fun a' => x (e ⟨j, a'⟩)) a (x (e ⟨j, a⟩)).differential) =
      ⟨(∑ a, (x (e ⟨j, a⟩)).1) + 1, (φ j).app U
        (Function.update (fun a' => x (e ⟨j, a'⟩)) a (x (e ⟨j, a⟩)).differential)
          ((∑ a, (x (e ⟨j, a⟩)).1) + 1)⟩ := out_eq _ _ _ <| by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self,
      ← Finset.add_sum_erase _ (fun a => (x (e ⟨j, a⟩)).1) (Finset.mem_univ a),
      Finset.sum_congr rfl fun b hb => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]]
    simp only [differential]
    ring
  rw [ho, Units.smul_def (m := (Int.negOnePow _ : ℤˣ)), map_zsmul, ← Units.smul_def,
    applyAt_apply, smul_smul]
  congr 1
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add, add_assoc]
  have hd : (fun i => (Function.update x (e ⟨j, a⟩) (x (e ⟨j, a⟩)).differential i).1) =
      Function.update (fun i => (x i).1) (e ⟨j, a⟩) ((x (e ⟨j, a⟩)).1 + 1) :=
    funext fun i => by
      by_cases h : i = e ⟨j, a⟩
      · subst h; simp [differential]
      · simp [h]
  rw [hd]
  refine Eq.trans ?_ (koszulExponent_update_negOnePow _ (fun i => (x i).1) (e ⟨j, a⟩))
  congr 1
  congr 1
  congr 1
  · simp only [← Equiv.sum_comp e, Fintype.sum_sigma, innerValues, out, Finset.sum_filter,
      Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun j' _ => ?_
    split_ifs <;> simp
  · simp only [← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_filter,
      Equiv.symm_apply_apply, ite_and]
    rw [Finset.sum_eq_single j (fun j' _ h => by simp [h]) (by simp)]
    simp [(he j).lt_iff_lt]

/-- The composite of multilinear maps `φ j` over `f`, one for each block of variables, with a
multilinear map `ψ` over `g` in the blocks, as a multilinear map over `g ≫ f` in all the
variables. Its sign is the Koszul sign of sorting the variables by block. -/
noncomputable def comp (e : (Σ j, σ j) ≃ ι) (he : ∀ j, StrictMono fun a => e ⟨j, a⟩)
    (φ : ∀ j, ComplexMultilinearMap f (fun a : σ j => K (e ⟨j, a⟩)) (M j))
    (ψ : ComplexMultilinearMap g M N) : ComplexMultilinearMap (g ≫ f) K N where
  app U x n := compApp e φ ψ U x n
  app_eq_zero U x n h := by
    refine (congrArg (fun y : Γ(N.X n, g ⁻¹ᵁ (f ⁻¹ᵁ U)) =>
      (koszulExponent (fun i => (e.symm i).1) fun i => (x i).1).negOnePow • y)
        (ψ.app_eq_zero _ _ _ ?_)).trans (smul_zero (A := Γ(N.X n, g ⁻¹ᵁ (f ⁻¹ᵁ U))) _)
    simpa [innerValues, out, ← Equiv.sum_comp e fun i => (x i).1, Fintype.sum_sigma] using h
  map_add := compApp_map_add e φ ψ
  map_smul := compApp_map_smul e φ ψ
  naturality {U V} i x n := by
    refine (map_zsmul _ _ _).trans (congrArg _ ?_)
    refine (ψ.naturality ((TopologicalSpace.Opens.map f.base).map i) _ n).trans ?_
    refine congrArg (fun y => ψ.app (f ⁻¹ᵁ U) y n) (funext fun j => ?_)
    exact Sigma.ext rfl (heq_of_eq ((φ j).naturality i _ _))
  leibniz := compApp_leibniz e he φ ψ

end Comp

end ComplexMultilinearMap

end AlgebraicGeometry.Scheme
