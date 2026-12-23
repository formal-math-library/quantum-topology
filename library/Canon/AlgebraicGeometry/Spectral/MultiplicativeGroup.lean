import Canon.AlgebraicGeometry.Group.Multiplicative
import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Basic
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.LocallyConstant.Algebra

universe u

open CategoryTheory

/-- The subfunctor `A ↦ H(A) ⊆ G(A)` of a functor to abelian groups, for subgroups `H(A)`
that the maps `G(f)` carry into one another (here always a kernel, the fibre of a map in
`Mod^cn_ℤ` between discrete modules).
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 1.6.16, p. 62.
Catalogue: ht-con-formal-multiplicative-group. -/
def AddCommGrpCat.subfunctor {C : Type*} [Category C] (G : C ⥤ AddCommGrpCat.{u})
    (H : ∀ A, AddSubgroup (G.obj A)) (hH : ∀ {A B : C} (f : A ⟶ B) (x), x ∈ H A → G.map f x ∈ H B) :
    C ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (H A)
  map f := AddCommGrpCat.ofHom
    (((G.map f).hom.comp (H _).subtype).codRestrict (H _) fun x => hH f x.1 x.2)
  map_id A := AddCommGrpCat.ext fun x => Subtype.ext (congrArg (fun g => g x.1) (G.map_id A))
  map_comp f g :=
    AddCommGrpCat.ext fun x => Subtype.ext (congrArg (fun h => h x.1) (G.map_comp f g))

namespace AlgebraicGeometry.Spectral

/-- The strict multiplicative group `Gm`, a functor with values in `Mod^cn_ℤ`, characterised by
`Map_ℤ(M, Gm(R)) ≃ Map_CAlg(Σ^∞_+M, R)` for lattices `M`. On discrete rings: `Gm(A) = Aˣ`
(the classical `multiplicativeGroupFunctor`, its π₀ shadow) written additively, so that
`n : Gm → Gm` is `x ↦ xⁿ`.
See more: lurie-ec2, Construction 1.6.10, p. 61.
See more: gepner-meier-equivariant-tmf, p. 20, prose (recalled).
See more: lurie-ec3, §2.8, unnumbered (recalled), p. 49.
Catalogue: ht-con-strict-multiplicative-group-gm-calg-mod-z-cn. -/
def strictMultiplicativeGroup : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  multiplicativeGroupFunctor ⋙ CommGrpCat.toAddCommGrp

/-- The formal multiplicative group `Ĝm(R) = fib(Gm(R) → Gm(R_red))` in `Mod^cn_ℤ`, `R` connective,
on discrete rings: the kernel of `Gm(A) → Gm(A ⧸ nil(A))`.
See more: Lurie, Elliptic Cohomology II: Orientations, Construction 1.6.16, p. 62.
Catalogue: ht-con-formal-multiplicative-group. -/
def formalMultiplicativeGroup : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  AddCommGrpCat.subfunctor strictMultiplicativeGroup
    (fun A => (strictMultiplicativeGroup.map
      (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical A)))).hom.ker)
    fun {A B} f x hx => by
      let g : A ⧸ nilradical A →+* B ⧸ nilradical B := Ideal.quotientMap _ f.hom fun a ha =>
        mem_nilradical.2 ((mem_nilradical.1 ha).map f.hom)
      have hsq : CommRingCat.ofHom (Ideal.Quotient.mk (nilradical A)) ≫ CommRingCat.ofHom g =
          f ≫ CommRingCat.ofHom (Ideal.Quotient.mk (nilradical B)) := by ext a; rfl
      have h := congrArg (fun φ => (strictMultiplicativeGroup.map φ).hom x) hsq
      simp only [Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
        Function.comp_apply] at h
      rw [AddMonoidHom.mem_ker] at hx ⊢
      rw [← h, hx, map_zero]

/-- The group `µ_n(R) = fib(n : Gm(R) → Gm(R))` of `n`-th roots of unity, formed in `Mod^cn_ℤ`, on
discrete rings: the kernel of `x ↦ xⁿ` on `Aˣ`. For `n = 0` it is `Gm` (the fibre of `0`).
See more: Lurie, Elliptic Cohomology II: Orientations, §2.2.4, unnumbered, p. 93.
Catalogue: ht-def-group-of-n-th-roots-of-unity. -/
def rootsOfUnity (n : ℕ) : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  AddCommGrpCat.subfunctor strictMultiplicativeGroup (fun A => (nsmulAddMonoidHom n).ker)
    fun f x hx => by
      show n • (strictMultiplicativeGroup.map f).hom x = 0
      rw [← map_nsmul, show n • x = 0 from hx, map_zero]

/-- The multiplicative p-divisible group `µ_{p^∞}(R) = fib(Gm(R) → Gm(R)[1/p])`, on discrete rings:
the kernel of the localisation `Gm(A) → Gm(A) ⊗ ℤ[1/p]`, i.e. the `(p^ℕ)`-torsion `torsion'`.
See more: Lurie, Elliptic Cohomology II: Orientations, Proposition 2.2.11, p. 93.
Catalogue: ht-def-multiplicative-p-divisible-group. -/
def multiplicativePDivisibleGroup (p : ℕ) : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  AddCommGrpCat.subfunctor strictMultiplicativeGroup
    (fun A => (Submodule.torsion' ℤ (strictMultiplicativeGroup.obj A)
      (Submonoid.powers (p : ℤ))).toAddSubgroup)
    fun f x hx => by
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion'_iff (R := ℤ) _ x).1 hx
      refine (Submodule.mem_torsion'_iff (R := ℤ) _ _).2 ⟨a, ?_⟩
      have h' := congrArg (strictMultiplicativeGroup.map f).hom ha
      rwa [Submonoid.smul_def, map_zsmul, map_zero, ← Submonoid.smul_def] at h'

end AlgebraicGeometry.Spectral

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} (R₀ : R.Pi0Ring)

/-- The formal multiplicative group over an E∞-ring `R`: `Ĝm` precomposed with the forgetful
functor from connective `R`-algebras to connective E∞-rings (the library's `R` is connective,
so `τ≥0R = R`). On discrete algebras this is the forgetful functor to `CommRingCat`.
See more: Lurie, Elliptic Cohomology II: Orientations, Remark 1.6.19, p. 63.
Catalogue: ht-con-formal-multiplicative-group-2. -/
def formalMultiplicativeGroup : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u} :=
  forget₂ (CommAlgCat.{u} R₀.ring) CommRingCat.{u} ⋙
    AlgebraicGeometry.Spectral.formalMultiplicativeGroup

/-- `Ω^∞gl₁(I)` for `I = fib(A → A^red)`: the fibre of `GL₁(A) → GL₁(A^red) = (π₀A)_redˣ` over `1`,
the subspace of `Ω^∞A` of the points `x` with `[x] − 1` nilpotent in `π₀A`.
See more: Lurie, Elliptic Cohomology II: Orientations, p. 85-86, prose (proof of Proposition 2.2.3).
Catalogue: ht-con-gl-1-i-for-i-the-fiber-of-a-map-of-e-rings. -/
def gl1Fiber {A : EInfinityRingSpace P} (A₀ : A.Pi0Ring) : Set A.carrier :=
  {x | IsNilpotent (A₀.equiv.symm (.mk x) - 1)}

/-- `GL₁^M : CAlg_A → S`, `B ↦ Map_{CMon(S)}(M, GL₁(B))`, on discrete `π₀A`-algebras: the group
`Hom(M, Bˣ) = Hom(M, Gm(B))` (the `torsion` of `Gm` at `M`), for an abelian group `M`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 5.3.33, p. 133.
Catalogue: ht-con-group-scheme-of-m-th-roots-of-unity. -/
def unitsOfGroup (M : Type u) [AddCommGroup M] : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u} :=
  torsion R₀ (forget₂ (CommAlgCat.{u} R₀.ring) CommRingCat.{u} ⋙
    AlgebraicGeometry.Spectral.strictMultiplicativeGroup) M

/-- `π₀` of the group algebra `C_*(M; A)`, the left adjoint of `GL₁` at a discrete `M`: the
`π₀A`-algebra `π₀A[M]`, which corepresents `GL₁^M` on discrete algebras.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 5.3.33, p. 133.
Catalogue: ht-con-group-scheme-of-m-th-roots-of-unity. -/
noncomputable def groupAlgebra (M : Type u) [AddCommGroup M] : CommAlgCat.{u} R₀.ring :=
  CommAlgCat.of R₀.ring (AddMonoidAlgebra R₀.ring M)

/-- The finite flat group scheme `µ_m = GL₁^{ℤ/mℤ}` over `A`, on discrete algebras `B`:
`Hom(ℤ/m, Bˣ)`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 5.3.33, p. 133.
Catalogue: ht-con-group-scheme-of-m-th-roots-of-unity. -/
abbrev rootsOfUnity (m : ℕ) : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u} :=
  unitsOfGroup R₀ (ULift.{u} (ZMod m))

/-- The constant finite flat (étale) group scheme over `A` associated to the abelian group `M`:
the constant local system with value `M`, which on discrete algebras is given by the locally
constant functions `Spec B → M`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Remark 5.3.32, p. 132.
Catalogue: ht-con-constant-finite-flat-group-scheme-attached-to-a-finite-abeli. -/
def constantGroupScheme (M : Type u) [AddCommGroup M] : CommAlgCat.{u} R₀.ring ⥤ AddCommGrpCat.{u}
    where
  obj B := AddCommGrpCat.of (LocallyConstant (PrimeSpectrum B) M)
  map f := AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom
    ⟨PrimeSpectrum.comap f.hom.toRingHom, PrimeSpectrum.continuous_comap _⟩)
  map_id _ := AddCommGrpCat.ext fun _ => LocallyConstant.ext fun _ => rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ => LocallyConstant.ext fun _ => rfl

end EInfinityRingSpace
