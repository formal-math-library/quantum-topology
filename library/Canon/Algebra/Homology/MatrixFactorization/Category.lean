import Canon.Algebra.Homology.MatrixFactorization.Duplex
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RingTheory.Finiteness.Defs

universe v u

open CategoryTheory

namespace MatrixFactorization

variable {R : Type u} [CommRing R] {w : R}

/-- The rank `rk M = rk M⁰` of a factorization: Mathlib's `Module.rank` of the free module `M⁰`, a
cardinal in the universe `v` of the modules, for any commutative ring `R` and any `w : R`.
Not claimed: that `rk M⁰ = rk M¹` (we read it as obtained from `w` invertible in `Frac R`; as we formalise it, it fails at
`w = 0`), nor that this is `dim_{Frac R} (M⁰ ⊗ Frac R)` unless `R` is a domain; over the trivial
ring `Module.rank` is `1` for every `M`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 19, prose). -/
noncomputable def rank (M : MatrixFactorization.{v} R w) : Cardinal.{v} :=
  Module.rank R M.obj.X₀

/-- The direct sum `M ⊕ N` of factorizations: `(M ⊕ N)ⁱ = Mⁱ × Nⁱ` with `d = d_M × d_N`.
Not claimed here: that `M ⊕ N` is a biproduct of `M` and `N` in MF^all_w; the inclusions, the
projections and a `HasBinaryBiproducts` instance are not declared.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 19, prose). -/
def directSum (M N : MatrixFactorization.{v} R w) : MatrixFactorization.{v} R w :=
  haveI := M.property.1; haveI := M.property.2; haveI := N.property.1; haveI := N.property.2
  ⟨{ X₀ := ModuleCat.of R (M.obj.X₀ × N.obj.X₀)
     X₁ := ModuleCat.of R (M.obj.X₁ × N.obj.X₁)
     d₀ := M.obj.d₀.prodMap N.obj.d₀
     d₁ := M.obj.d₁.prodMap N.obj.d₁
     d₁_comp_d₀ := LinearMap.ext fun x => Prod.ext (LinearMap.congr_fun M.obj.d₁_comp_d₀ x.1)
       (LinearMap.congr_fun N.obj.d₁_comp_d₀ x.2)
     d₀_comp_d₁ := LinearMap.ext fun x => Prod.ext (LinearMap.congr_fun M.obj.d₀_comp_d₁ x.1)
       (LinearMap.congr_fun N.obj.d₀_comp_d₁ x.2) },
    inferInstanceAs (Module.Free R (M.obj.X₀ × N.obj.X₀)),
    inferInstanceAs (Module.Free R (M.obj.X₁ × N.obj.X₁))⟩

/-- The shift functor `⟨1⟩` on MF^all_w: `M⟨1⟩ⁱ = Mⁱ⁺¹` with `d_{M⟨1⟩} = -d_M` (indices mod 2), and
`f⟨1⟩ⁱ = fⁱ⁺¹` on homomorphisms. Not claimed here: the source's `⟨2⟩ ≅ Id`, the additivity and
`R`-linearity of the functor, and its descent to HMF^all_w; no `HasShift ℤ` is declared.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 19, prose). -/
def signedShift : MatrixFactorization.{v} R w ⥤ MatrixFactorization.{v} R w where
  obj M := ⟨⟨M.obj.X₁, M.obj.X₀, -M.obj.d₁, -M.obj.d₀,
    by rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, M.obj.d₀_comp_d₁],
    by rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, M.obj.d₁_comp_d₀]⟩,
    M.property.2, M.property.1⟩
  map {M N} f := ObjectProperty.homMk
    { f₀ := f.hom.f₁
      f₁ := f.hom.f₀
      comm₀ := show f.hom.f₀ ∘ₗ (-M.obj.d₁) = (-N.obj.d₁) ∘ₗ f.hom.f₁ by
        rw [LinearMap.comp_neg, LinearMap.neg_comp, f.hom.comm₁]
      comm₁ := show f.hom.f₁ ∘ₗ (-M.obj.d₀) = (-N.obj.d₀) ∘ₗ f.hom.f₀ by
        rw [LinearMap.comp_neg, LinearMap.neg_comp, f.hom.comm₀] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A homotopy between homomorphisms of factorizations `f g : M → N`: maps `hⁱ : Mⁱ → Nⁱ⁻¹`
(indices mod 2) with `f - g = h d_M + d_N h`, a homotopy of the underlying duplex homomorphisms.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 21, prose). -/
abbrev Homotopy {M N : MatrixFactorization.{v} R w} (f g : M ⟶ N) : Type v :=
  Duplex.Homotopy f.hom g.hom

/-- Two homomorphisms of factorizations are homotopic when some `Homotopy f g` joins them, i.e.
when `f - g` lies in the ideal of null-homotopic homomorphisms: `f` and `g` are homotopic exactly
when `f - g` is homotopic to `0` (`MatrixFactorization.homotopic_iff_sub_homotopic_zero`), and
they have the same image in HMF^all_w exactly when they are homotopic
(`MatrixFactorization.homotopyCategory_map_eq_iff`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose). -/
def homotopic : HomRel (MatrixFactorization.{v} R w) := fun _ _ f g => Duplex.homotopic f.hom g.hom

/-- Homotopy of factorizations is a congruence, inherited from homotopy of duplexes.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose). -/
instance : Congruence (homotopic.{v} (R := R) (w := w)) where
  equivalence :=
    { refl := fun f => (Congruence.equivalence (r := Duplex.homotopic)).refl f.hom
      symm := fun h => (Congruence.equivalence (r := Duplex.homotopic)).symm h
      trans := fun h h' => (Congruence.equivalence (r := Duplex.homotopic)).trans h h' }
  comp_left := fun f _ _ h => HomRel.comp_left (r := Duplex.homotopic) f.hom h
  comp_right := fun g h => HomRel.comp_right (r := Duplex.homotopic) g.hom h

/-- Sums of homotopic homomorphisms are homotopic: the homotopies add. -/
theorem homotopic_add {M N : MatrixFactorization.{v} R w} {f₁ f₂ g₁ g₂ : M ⟶ N}
    (h : homotopic f₁ f₂) (h' : homotopic g₁ g₂) : homotopic (f₁ + g₁) (f₂ + g₂) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := h'
  exact ⟨⟨h.h₀ + h'.h₀, h.h₁ + h'.h₁,
    show f₁.hom.f₀ + g₁.hom.f₀ - (f₂.hom.f₀ + g₂.hom.f₀) = _ by
      rw [add_sub_add_comm, h.eq₀, h'.eq₀, LinearMap.add_comp, LinearMap.comp_add,
        add_add_add_comm],
    show f₁.hom.f₁ + g₁.hom.f₁ - (f₂.hom.f₁ + g₂.hom.f₁) = _ by
      rw [add_sub_add_comm, h.eq₁, h'.eq₁, LinearMap.add_comp, LinearMap.comp_add,
        add_add_add_comm]⟩⟩

/-- Scalar multiples of homotopic homomorphisms are homotopic: the homotopy is multiplied. -/
theorem homotopic_smul (r : R) {M N : MatrixFactorization.{v} R w} {f₁ f₂ : M ⟶ N}
    (h : homotopic f₁ f₂) : homotopic (r • f₁) (r • f₂) := by
  obtain ⟨h⟩ := h
  exact ⟨⟨r • h.h₀, r • h.h₁,
    show r • f₁.hom.f₀ - r • f₂.hom.f₀ = _ by
      rw [← smul_sub, h.eq₀, smul_add, LinearMap.smul_comp, LinearMap.comp_smul],
    show r • f₁.hom.f₁ - r • f₂.hom.f₁ = _ by
      rw [← smul_sub, h.eq₁, smul_add, LinearMap.smul_comp, LinearMap.comp_smul]⟩⟩

variable (R w) in
/-- The homotopy category HMF^all_w: the quotient of MF^all_w by the ideal of null-homotopic
homomorphisms, with the same objects and `Hom_HMF(M, N) = Hom_MF(M, N) / {null-homotopic}`.
Not declared here: the shift on HMF^all_w induced by `signedShift` and the triangulated structure
(statement qt-prop-homotopy-category-of-factorizations-is-triangulated).
Regime: the source has `R = ℚ⟦x₁, …, x_k⟧` and `w` a potential (p. 18); here `R` is any
commutative ring and `w` any element of `R`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose). -/
abbrev HomotopyCategory : Type _ := CategoryTheory.Quotient (homotopic.{v} (R := R) (w := w))

/-- The category structure of HMF^all_w, that of the quotient category. -/
instance HomotopyCategory.instCategory : Category (HomotopyCategory.{v} R w) :=
  CategoryTheory.Quotient.category _

variable (R w) in
/-- The quotient functor MF^all_w ⥤ HMF^all_w: the identity on objects, sending a homomorphism
of factorizations to its homotopy class. -/
def toHomotopyCategory : MatrixFactorization.{v} R w ⥤ HomotopyCategory.{v} R w :=
  CategoryTheory.Quotient.functor _

/-- HMF^all_w is preadditive, with the addition induced from MF^all_w (homotopies add).
p. 22 prints no addition on HMF; it is induced from p. 19's ⸢additive and R-linear⸣.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose). -/
instance : Preadditive (CategoryTheory.Quotient (homotopic.{v} (R := R) (w := w))) :=
  CategoryTheory.Quotient.preadditive _ fun _ _ _ _ _ _ => homotopic_add

/-- The quotient functor MF^all_w ⥤ HMF^all_w is additive.
p. 22 prints no addition on HMF; it is induced from p. 19's ⸢additive and R-linear⸣.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose). -/
instance : (CategoryTheory.Quotient.functor (homotopic.{v} (R := R) (w := w))).Additive :=
  { map_add := rfl }

/-- HMF^all_w is `R`-linear, with the scalar multiplication induced from MF^all_w: this is the
action of R on Hom_HMF(M,N) of which Proposition 5 (p. 22) speaks. Not claimed: Proposition 5
itself, the source's statement relating this action to `R_w`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 22, prose). -/
instance : Linear R (CategoryTheory.Quotient (homotopic.{v} (R := R) (w := w))) :=
  CategoryTheory.Quotient.linear R _ fun r _ _ _ _ => homotopic_smul r

/-- A factorization has finite rank when the free modules `M⁰` and `M¹` are both finitely
generated (equivalently, free of finite rank). Not claimed, not even over a domain with `w ≠ 0`
(where it is true): that this is `M.rank < ℵ₀`. At `w = 0` the two can differ, as `rank` reads
`M⁰` only (`M⁰ = R`, `M¹` free of infinite rank, `d = 0`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(pp. 21–22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
def IsFiniteRank (M : MatrixFactorization.{v} R w) : Prop :=
  Module.Finite R M.obj.X₀ ∧ Module.Finite R M.obj.X₁

variable (R w) in
/-- The category HMF'_w: finite rank factorizations with homomorphisms modulo homotopy, the full
subcategory of HMF^all_w on the finite rank objects.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. 22, prose).
Catalogue: qt-def-category-hmf-w-of-finite-rank-factorizations-up-to-homotopy. -/
abbrev FiniteRankHomotopyCategory : Type _ :=
  ObjectProperty.FullSubcategory fun X : HomotopyCategory.{v} R w => IsFiniteRank X.as

/-- The factorization underlying an object of HMF'_w. -/
def FiniteRankHomotopyCategory.toFactorization (X : FiniteRankHomotopyCategory.{v} R w) :
    MatrixFactorization.{v} R w :=
  X.obj.as

end MatrixFactorization
