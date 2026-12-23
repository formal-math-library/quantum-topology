import Canon.Algebra.Homology.MatrixFactorization.Duality

universe v u

open CategoryTheory IsLocalRing TensorProduct

namespace Duplex

variable {R : Type u} [CommRing R] {w : R}

/-- The dual `M* = Hom_R(M, R)` of a duplex, `(M⁰)* --(d¹)*--> (M¹)* --(d⁰)*--> (M⁰)*`, an
`(R, w)`-duplex; a contravariant functor, sending `f` to the transposes `((f⁰)*, (f¹)*)`, for any
commutative ring `R` and any `w : R`. For `R : Type u` and `M` with modules in `Type v`, `M*` has
its modules in `Type (max u v)`. Not claimed: that `(M⁰)*` and `(M¹)*` are free when `M⁰` and `M¹`
are (the source's assertion that `M*` is a free `R`-module is guaranteed at finite rank only, see
`MatrixFactorization.dual`), that `M → M**` is an isomorphism, or that this functor is an
equivalence. The source's freeness assertion for `M*`, as we read it, fails beyond finite rank: for
`R = ℚ[[x]]`, `(R^(ℕ))* ≅ R^ℕ` is not free (this is not proved here); beyond finite
rank the uses of `M*` (biduality up to homotopy, the equivalence on HMF_w) are read here on this
duplex dual.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered.
Catalogue: qt-def-dual-factorization-m. -/
def dual : (Duplex.{v} R w)ᵒᵖ ⥤ Duplex.{max u v} R w where
  obj M :=
    { X₀ := ModuleCat.of R (Module.Dual R M.unop.X₀)
      X₁ := ModuleCat.of R (Module.Dual R M.unop.X₁)
      d₀ := M.unop.d₁.dualMap
      d₁ := M.unop.d₀.dualMap
      d₁_comp_d₀ := LinearMap.ext fun φ => LinearMap.ext fun x => by
        have h : M.unop.d₁ (M.unop.d₀ x) = w • x := LinearMap.congr_fun M.unop.d₁_comp_d₀ x
        exact show φ (M.unop.d₁ (M.unop.d₀ x)) = w * φ x by rw [h, map_smul, smul_eq_mul]
      d₀_comp_d₁ := LinearMap.ext fun φ => LinearMap.ext fun x => by
        have h : M.unop.d₀ (M.unop.d₁ x) = w • x := LinearMap.congr_fun M.unop.d₀_comp_d₁ x
        exact show φ (M.unop.d₀ (M.unop.d₁ x)) = w * φ x by rw [h, map_smul, smul_eq_mul] }
  map f :=
    { f₀ := f.unop.f₀.dualMap
      f₁ := f.unop.f₁.dualMap
      comm₀ := (congrArg LinearMap.dualMap f.unop.comm₁).symm
      comm₁ := (congrArg LinearMap.dualMap f.unop.comm₀).symm }
  map_id _ := Hom.ext LinearMap.dualMap_id LinearMap.dualMap_id
  map_comp _ _ := rfl

/-- The bullet dual `M• = (M*)₋`, the dual followed by the sign flip: a contravariant functor from
`(R, w)`-duplexes to `(R, -w)`-duplexes, for any commutative ring `R` and any `w : R`. For
`R : Type u` and `M` with modules in `Type v`, `M•` has its modules in `Type (max u v)`. Not
claimed: that the modules of `M•` are free when those of `M` are (guaranteed at finite rank only,
see `MatrixFactorization.bullet`), `{a, b}• ≅ {-b, a}`, or `Ext(M, N) ≅ H(N ⊗_R M•)`. For infinite
rank objects of MF_w and HMF_w this duplex `M•` is the only bullet dual declared.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 27, prose).
Catalogue: qt-def-the-bullet-duality-m-m. -/
def bullet : (Duplex.{v} R w)ᵒᵖ ⥤ Duplex.{max u v} R (-w) :=
  dual ⋙ signFlip

end Duplex

namespace MatrixFactorization

variable {R : Type u} [CommRing R] {w : R}

/-- The dual factorization `M* = Hom_R(M, R)` of a finite rank factorization (the duplex dual,
whose modules are then free), for any commutative ring `R` and any `w : R`. For `R : Type u` and
`M` with modules in `Type v`, `M*` has its modules in `Type (max u v)`, and has finite rank again.
Narrower than the source: the hypothesis used is that the duals of `M⁰`, `M¹` are free, and finite
rank is what gives it; as we read it, the source's statement that `M*` is a free `R`-module differs at infinite
rank (for `R = ℚ[[x]]`, `(R^(ℕ))* ≅ R^ℕ` is not free; not proved here). Not claimed: a dual
factorization of an infinite rank `M` (the source writes `M*` for every `M`; there `Duplex.dual`
gives a duplex only), or that `M → M**` is an isomorphism.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered.
Catalogue: qt-def-dual-factorization-m. -/
def dual (M : MatrixFactorization.{v} R w) (hM : M.IsFiniteRank) :
    MatrixFactorization.{max u v} R w :=
  haveI := M.property.1; haveI := M.property.2; haveI := hM.1; haveI := hM.2
  ⟨Duplex.dual.obj (.op M.obj), inferInstanceAs (Module.Free R (Module.Dual R M.obj.X₀)),
    inferInstanceAs (Module.Free R (Module.Dual R M.obj.X₁))⟩

/-- The bullet dual `M• = (M*)₋` of a finite rank `(R, w)`-factorization, an
`(R, -w)`-factorization, for any commutative ring `R` and any `w : R`. For `R : Type u` and `M`
with modules in `Type v`, `M•` has its modules in `Type (max u v)`, and has finite rank again.
Narrower than the source, as `MatrixFactorization.dual` is: the source's ⸢free `R`-module `M*`⸣
is guaranteed at finite rank only, so `M•` of an infinite rank object of MF_w or HMF_w is lost
here.
Not claimed: `M•` as a factorization for an infinite rank `M` (there `Duplex.bullet` gives a duplex
only), `{a, b}• ≅ {-b, a}`, or `Ext(M, N) ≅ H(N ⊗_R M•)` (Corollary 6).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 27, prose).
Catalogue: qt-def-the-bullet-duality-m-m. -/
def bullet (M : MatrixFactorization.{v} R w) (hM : M.IsFiniteRank) :
    MatrixFactorization.{max u v} R (-w) :=
  signFlip.obj (M.dual hM)

/-- The dual `M ↦ M*` as a contravariant functor on finite rank `(R, w)`-factorizations (MF'_w),
the lift of `Duplex.dual`; on objects it is `MatrixFactorization.dual`. Its values are taken in
MF^all_w, with modules in `Type (max u v)` for `R : Type u` and `M` with modules in `Type v`;
they have finite rank again, though the functor is not declared as an endofunctor of MF'_w. It
covers the source's MF'_w case only: for MF_w and HMF_w only `Duplex.dual` is declared, the
source's assertion that `M*` is a free `R`-module failing at infinite rank (for `R = ℚ[[x]]`,
`(R^(ℕ))* ≅ R^ℕ` is not free; not proved here). Not claimed: that it is an equivalence on MF'_w,
HMF'_w or HMF_w.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered.
Catalogue: qt-def-dual-factorization-m. -/
def dualFunctor :
    (ObjectProperty.FullSubcategory fun M : MatrixFactorization.{v} R w => M.IsFiniteRank)ᵒᵖ ⥤
      MatrixFactorization.{max u v} R w :=
  ObjectProperty.lift _ ((ObjectProperty.ι _).op ⋙ (ObjectProperty.ι _).op ⋙ Duplex.dual)
    fun M => (M.unop.obj.dual M.unop.property).property

/-- The bullet duality `M ↦ M•` as a contravariant functor from finite rank `(R, w)`-factorizations
to `(R, -w)`-factorizations, the lift of `Duplex.bullet`; on objects it is
`MatrixFactorization.bullet`. Its values are taken in MF^all_{-w}, with modules in
`Type (max u v)` for `R : Type u` and `M` with modules in `Type v`; they have finite rank again
(values in MF'_{-w}). Not claimed: a functor on all of MF^all_w, as the source states it; beyond
finite rank only `Duplex.bullet` is declared, the source's assertion that `M*` is a free
`R`-module failing at infinite rank.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 27, prose).
Catalogue: qt-def-the-bullet-duality-m-m. -/
def bulletFunctor :
    (ObjectProperty.FullSubcategory fun M : MatrixFactorization.{v} R w => M.IsFiniteRank)ᵒᵖ ⥤
      MatrixFactorization.{max u v} R (-w) :=
  ObjectProperty.lift _ ((ObjectProperty.ι _).op ⋙ (ObjectProperty.ι _).op ⋙ Duplex.bullet)
    fun M => (M.unop.obj.bullet M.unop.property).property

end MatrixFactorization
