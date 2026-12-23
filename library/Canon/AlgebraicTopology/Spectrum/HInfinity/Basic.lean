import Canon.AlgebraicTopology.AdamsSpectralSequence.Basic
import Canon.AlgebraicTopology.Spectrum.Basic
import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic
import Canon.AlgebraicTopology.ThomSpace.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.VectorBundle.Basic

universe u v uB uE

open CategoryTheory Opposite Bundle Topology
noncomputable section

namespace Representation

variable {G : Type*} [Group G] {W : Type*} [AddCommMonoid W] [Module ℂ W]
  (ρ : Representation ℂ G W) (P : Type*) [MulAction G P]

/-- The Borel relation `(p, w) ∼ (g • p, ρ(g) w)` on `P × W`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
def borelSetoid : Setoid (P × W) where
  r a b := ∃ g : G, b = (g • a.1, ρ g a.2)
  iseqv :=
    { refl a := ⟨1, by simp only [one_smul, map_one, Module.End.one_apply, Prod.mk.eta]⟩
      symm := by
        rintro a _ ⟨g, rfl⟩
        exact ⟨g⁻¹, by simp only [inv_smul_smul, Representation.inv_self_apply, Prod.mk.eta]⟩
      trans := by
        rintro a _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
        exact ⟨h * g, by simp only [mul_smul, map_mul, Module.End.mul_apply]⟩ }

/-- The total space `P ×_G W` of the complex vector bundle over `P/G` associated to `ρ` (over `BG`
when `P` is a free contractible `G`-space), with the quotient topology, `W` with its module
topology.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
def BorelBundle : Type _ := Quotient (ρ.borelSetoid P)

/-- The quotient topology on `P ×_G W`, from `P × W` (`W` with its module topology).
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
instance [TopologicalSpace P] : TopologicalSpace (ρ.BorelBundle P) :=
  letI := moduleTopology ℂ W; instTopologicalSpaceQuotient

/-- The bundle projection `P ×_G W → P/G`, `[p, w] ↦ [p]`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
def BorelBundle.proj : ρ.BorelBundle P → MulAction.orbitRel.Quotient G P :=
  Quotient.map Prod.fst fun a _ ⟨g, hb⟩ =>
    MulAction.mem_orbit_iff.2 ⟨g⁻¹, by rw [hb]; exact inv_smul_smul g a.1⟩

/-- The fibre `π⁻¹(b) ⊆ P ×_G W` of the bundle projection over `b ∈ P/G`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
def BorelBundle.Fiber (b : MulAction.orbitRel.Quotient G P) : Type _ :=
  {x : ρ.BorelBundle P // BorelBundle.proj ρ P x = b}

/-- The map `W → π⁻¹(b)`, `w ↦ [p, w]`, for a point `p` over `b = [p]`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
def BorelBundle.fiberMk (p : P) {b : MulAction.orbitRel.Quotient G P}
    (hp : Quotient.mk (MulAction.orbitRel G P) p = b) (w : W) : BorelBundle.Fiber ρ P b :=
  ⟨Quotient.mk (ρ.borelSetoid P) (p, w), hp⟩

/-- For a free action, `w ↦ [p, w]` is a bijection `W ≃ π⁻¹[p]` (injective since `g • p = p`
forces `g = 1`; surjective since `[g • p, w] = [p, ρ(g)⁻¹ w]`).
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
def BorelBundle.fiberEquiv [IsCancelSMul G P] (p : P) {b : MulAction.orbitRel.Quotient G P}
    (hp : Quotient.mk (MulAction.orbitRel G P) p = b) : W ≃ BorelBundle.Fiber ρ P b :=
  Equiv.ofBijective (BorelBundle.fiberMk ρ P p hp)
    ⟨fun w w' h => by
      obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val h)
      obtain ⟨hgp, hw⟩ := Prod.mk.inj hg
      rw [IsCancelSMul.eq_one_of_smul hgp.symm, map_one, Module.End.one_apply] at hw
      exact hw.symm,
    fun ⟨x, hx⟩ => by
      induction x using Quotient.inductionOn with
      | h a =>
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (Quotient.exact (hx.trans hp.symm))
        refine ⟨ρ g⁻¹ a.2, Subtype.ext (Quotient.sound ⟨g, ?_⟩)⟩
        change a = (g • p, ρ g (ρ g⁻¹ a.2))
        rw [hg, Representation.self_inv_apply]⟩

/-- The additive structure of the fibre `π⁻¹(b)` of `P ×_G W` for a free action, transported along
`w ↦ [p, w]` for the chosen `p = b.out` (independent of `p`, as `ρ(g)` is linear).
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
instance [IsCancelSMul G P] (b : MulAction.orbitRel.Quotient G P) :
    AddCommMonoid (BorelBundle.Fiber ρ P b) :=
  (BorelBundle.fiberEquiv ρ P (Quotient.out b) (Quotient.out_eq b)).symm.addCommMonoid

/-- The complex vector space structure of the fibre `π⁻¹(b)` of `P ×_G W` for a free action,
transported along `w ↦ [p, w]` for the chosen `p = b.out` (independent of `p`).
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
instance [IsCancelSMul G P] (b : MulAction.orbitRel.Quotient G P) :
    Module ℂ (BorelBundle.Fiber ρ P b) :=
  (BorelBundle.fiberEquiv ρ P (Quotient.out b) (Quotient.out_eq b)).symm.module ℂ

/-- `V_std`: the bundle `P ×_{Σₙ} ℂⁿ` over `BΣₙ = P/Σₙ` associated to the standard (permutation)
representation of `Σₙ` on `ℂⁿ = ℂ[Fin n]`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
abbrev standardBundle (n : ℕ) (P : Type*) [MulAction (Equiv.Perm (Fin n)) P] :=
  (ofMulAction ℂ (Equiv.Perm (Fin n)) (Fin n)).BorelBundle P

/-- `V_std` as a family of complex vector spaces over `BΣₙ = P/Σₙ`, for a free continuous
`Σₙ`-space `P`: the fibre `π⁻¹(b) ≅ ℂⁿ` of `P ×_{Σₙ} ℂⁿ`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
abbrev standardFiber (n : ℕ) (P : Type*) [TopologicalSpace P] [MulAction (Equiv.Perm (Fin n)) P]
    [ContinuousConstSMul (Equiv.Perm (Fin n)) P] [IsCancelSMul (Equiv.Perm (Fin n)) P]
    (b : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) P) :=
  BorelBundle.Fiber (ofMulAction ℂ (Equiv.Perm (Fin n)) (Fin n)) P b

/-- `V_reg`: the Borel bundle `P ×_A ℂ[A]` over `BA = P/A` associated to the left regular complex
representation of a finite abelian group `A`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
abbrev regularBundle (A : Type*) [CommGroup A] [Finite A] (P : Type*) [MulAction A P] :=
  (leftRegular ℂ A).BorelBundle P

/-- `V_reg` as a family of complex vector spaces over `BA = P/A`, for a free continuous `A`-space
`P`: the fibre `π⁻¹(b) ≅ ℂ[A]` of `P ×_A ℂ[A]`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 7).
Catalogue: ht-not-notation-vstd-and-vreg-for-standard-and-regular-representati. -/
abbrev regularFiber (A : Type*) [CommGroup A] [Finite A] (P : Type*) [TopologicalSpace P]
    [MulAction A P] [ContinuousConstSMul A P] [IsCancelSMul A P]
    (b : MulAction.orbitRel.Quotient A P) :=
  BorelBundle.Fiber (leftRegular ℂ A) P b

end Representation

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "ℒ(" n ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- The based mapping space `S_U(E, F)`: maps of spectra with the level-wise compact-open subspace
topology, based at the constant map, enriching spectra over based spaces.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 6).
Catalogue: ht-def-category-of-spectra-over-a-universe. -/
def Spectrum.homSpace {A : IndexingSet U} (E F : Spectrum.{u, v} A) : PointedTopCat.{max u v} :=
  PointedTopCat.of (E ⟶ F) (ObjectProperty.homMk (Prespectrum.constHom E.obj F.obj))

/-- The Thom spectrum of the virtual bundle formed from `ξ` and the trivial bundle `X × W`,
`ξ` a real vector bundle: the shift desuspension `Σ^∞_W Tξ` of the library's Thom space
`Tξ = Bundle.ThomSpace F E` based at `∞`; for `W = 0` the suspension spectrum of `Tξ`. The spectrum
lives in the universe `max u uB uE` of `U` and the Thom space (a universal object in a smaller
universe need not exist).
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §2.4, unnumbered (p. 6).
Catalogue: ht-con-thom-spectrum. -/
abbrev ThomSpectrum {B : Type uB} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : B → Type uE) [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] (W : 𝕌) :=
  ShiftDesuspension.{u, max uB uE, max u uB uE} (X := ThomSpace F E) W none

variable [IsUniverse U]

variable {SH : Type*} [Category SH] {L : Spectrum.{u, v} 𝕌 ⥤ SH}

end CoordinateFree
