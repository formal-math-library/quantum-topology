import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.GroupTheory.GroupAction.ConjAct

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

/-- A categorical `n`-group, presented by its delooping `X`: `X` is an `(n+1)`-groupoid (a Kan
complex in which every horn `Λ[m+1, i]` with `m + 1 > n + 1` has a *unique* filler, Duskin–Glenn)
with exactly one vertex. For `n = 0` these are the nerves of groups.
See more: Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §2.2, unnumbered.
Catalogue: rt-def-categorical-n-group. -/
structure IsCategoricalGroup (n : ℕ) (X : SSet.{u}) : Prop where
  /-- The delooping is a Kan complex. -/
  kanComplex : KanComplex X
  /-- Horn fillers are unique in dimensions `> n + 1`. -/
  filler_unique (m : ℕ) (i : Fin (m + 2)) (σ τ : Δ[m + 1] ⟶ X) (hm : n + 1 ≤ m) :
    Λ[m + 1, i].ι ≫ σ = Λ[m + 1, i].ι ≫ τ → σ = τ
  /-- There is exactly one object. -/
  vertex_unique : Nonempty (Unique (X _⦋0⦌))

/-- The truncation of a categorical `n`-group (given by its delooping `X`) to a categorical
`(n-1)`-group: the quotient of `X` in which two `m`-simplices are identified when they are
homotopic relative to the `(n-1)`-skeleton of `Δ[m]`, i.e. by a homotopy `Δ[m] ⊗ Δ[1] ⟶ X`
constant on every simplex of dimension `< n`. On `n`-simplices this identifies isomorphic
`(n-1)`-morphisms; below dimension `n` nothing is identified.
See more: Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §2.2, unnumbered.
Catalogue: rt-con-truncation-n-groupoid. -/
def groupoidTruncation (n : ℕ) (X : SSet.{u}) : SSet.{u} where
  obj m := Quot fun a b : X.obj m => ∃ H : stdSimplex.obj m.unop ⊗ Δ[1] ⟶ X,
    ι₀ ≫ H = yonedaEquiv.symm a ∧ ι₁ ≫ H = yonedaEquiv.symm b ∧
      ∀ k < n, ∀ s : Δ[k] ⟶ stdSimplex.obj m.unop,
        s ▷ Δ[1] ≫ H = fst _ _ ≫ s ≫ yonedaEquiv.symm a
  map {m m'} f := TypeCat.ofHom <| Quot.lift (fun a => Quot.mk _ (X.map f a))
    fun a b ⟨H, h₀, h₁, h⟩ => Quot.sound ⟨stdSimplex.map f.unop ▷ Δ[1] ≫ H,
      by rw [ι₀_comp_assoc, h₀, yonedaEquiv_symm_naturality_left]; rfl,
      by rw [ι₁_comp_assoc, h₁, yonedaEquiv_symm_naturality_left]; rfl,
      fun k hk s => by
        rw [← comp_whiskerRight_assoc, h k hk, Category.assoc,
          yonedaEquiv_symm_naturality_left]
        rfl⟩
  map_id m := by
    ext x
    induction x using Quot.ind
    simp only [Opposite.op_unop, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
      CategoryTheory.Functor.map_id, id_apply]
  map_comp f g := by
    ext x
    induction x using Quot.ind
    simp only [Opposite.op_unop, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
      Functor.map_comp, comp_apply]

/-- The quotient map `X ⟶ groupoidTruncation n X` of the truncation: levelwise, an `m`-simplex of
`X` goes to its class modulo homotopy relative to the `(n-1)`-skeleton of `Δ[m]`. This is the
quotient map of the source's truncation construction.
See more: Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §2.2, unnumbered.
Catalogue: rt-con-truncation-n-groupoid. -/
def groupoidTruncation.π (n : ℕ) (X : SSet.{u}) : X ⟶ groupoidTruncation n X where
  app _ := TypeCat.ofHom fun a => Quot.mk _ a
  naturality _ _ _ := rfl

/-- The obstruction cochain of `f : A ⟶ Y` (`A` a subcomplex of `K`, e.g. an `m-1`-skeleton) at an
`m`-simplex `σ` of `K` whose boundary lies in `A`: the map of the boundary sphere
`∂Δ[m] ⟶ Y` obtained by restricting `f` along `∂σ`. Its homotopy class in `π_{m-1}(Y)` is the
value of the classical obstruction cocycle (`O3`, `O4` for `m = 3, 4`).
See more: Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §7.5, unnumbered.
Catalogue: rt-con-obstruction-theory-extending-maps-along-skeleta. -/
def obstructionCochain {K Y : SSet.{u}} (A : K.Subcomplex) (f : (A : SSet) ⟶ Y) {m : ℕ}
    (σ : Δ[m] ⟶ K) (hσ : Subcomplex.range (∂Δ[m].ι ≫ σ) ≤ A) : (∂Δ[m] : SSet) ⟶ Y :=
  Subcomplex.lift (∂Δ[m].ι ≫ σ) hσ ≫ f

/-- The obstruction at `σ` vanishes when the boundary sphere `obstructionCochain A f σ hσ`
extends over the simplex `Δ[m]`, i.e. `f` extends over `σ`.
See more: Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §7.5, unnumbered.
Catalogue: rt-con-obstruction-theory-extending-maps-along-skeleta. -/
def ObstructionVanishes {K Y : SSet.{u}} (A : K.Subcomplex) (f : (A : SSet) ⟶ Y) {m : ℕ}
    (σ : Δ[m] ⟶ K) (hσ : Subcomplex.range (∂Δ[m].ι ≫ σ) ≤ A) : Prop :=
  ∃ τ : Δ[m] ⟶ Y, ∂Δ[m].ι ≫ τ = obstructionCochain A f σ hσ

end SSet

/-- Conjugation by `g` as a morphism of `N`-representations `Res_{c_g}(Res_N M) ⟶ Res_N M`, where
`c_g : n ↦ g n g⁻¹` is conjugation on the normal subgroup `N`: it is `v ↦ ρ(g⁻¹) v` on `M`.
Through `groupCohomology.map` it induces the conjugation action of `G` on `H^q(N, M)`.
See more: Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, Equation (80).
Catalogue: rt-con-lyndon-hochschild-serre-spectral-sequence. -/
noncomputable def Rep.resConj {k G : Type u} [CommRing k] [Group G] (N : Subgroup G) [N.Normal]
    (M : Rep.{u} k G) (g : G) :
    Rep.res (MulAut.conjNormal (H := N) g).toMonoidHom (Rep.res N.subtype M) ⟶
      Rep.res N.subtype M :=
  Rep.ofHom ⟨M.ρ g⁻¹, fun n => by
    ext v
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, Subgroup.coe_subtype,
      MonoidHom.coe_coe, Function.comp_apply, MulAut.conjNormal_apply, mul_assoc,
      LinearMap.coe_comp, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]⟩

namespace CategoryTheory.E₂CohomologicalSpectralSequenceNat

variable {C : Type*} [Category C] [Abelian C]

/-- One step of the bottom-row edge map of a first-quadrant `E₂` cohomological spectral sequence:
no differential leaves the row `q = 0` (its target would have `q = 1 - r < 0`), so
`E_{r+1}^{p,0}` is the quotient of `E_r^{p,0}` by the incoming differential, and this is that
quotient map `E_{r+2}^{p,0} ⟶ E_{r+3}^{p,0}`.
See more: Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, Equation (80).
Catalogue: rt-con-lyndon-hochschild-serre-spectral-sequence. -/
noncomputable def edgeBottomStep (E : E₂CohomologicalSpectralSequenceNat C) (p r : ℕ) :
    (E.page ((r + 2 : ℕ) : ℤ)).X (p, 0) ⟶ (E.page ((r + 3 : ℕ) : ℤ)).X (p, 0) :=
  ((E.page _).iCyclesIso (p, 0) _ rfl ((E.page _).shape _ _ fun h => by
    simp only [ComplexShape.spectralSequenceNat_rel_iff] at h
    omega)).inv ≫ (E.page _).homologyπ (p, 0) ≫ (E.iso _ _ (p, 0)).hom

/-- The bottom-row edge map `E₂^{p,0} ⟶ E_{r+2}^{p,0}` of a first-quadrant `E₂` cohomological
spectral sequence, the composite of the quotient maps `edgeBottomStep`. For `r = p` its target is
`E_∞^{p,0} = E_{p+2}^{p,0}`.
See more: Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, Equation (80).
Catalogue: rt-con-lyndon-hochschild-serre-spectral-sequence. -/
noncomputable def edgeBottom (E : E₂CohomologicalSpectralSequenceNat C) (p : ℕ) :
    (r : ℕ) → ((E.page 2).X (p, 0) ⟶ (E.page ((r + 2 : ℕ) : ℤ)).X (p, 0))
  | 0 => 𝟙 _
  | r + 1 => edgeBottom E p r ≫ edgeBottomStep E p r

end CategoryTheory.E₂CohomologicalSpectralSequenceNat

namespace groupCohomology

/-- The Lyndon–Hochschild–Serre spectral sequence of `1 → N → G → G/N → 1` with coefficients in a
`G`-representation `M`: a first-quadrant cohomological spectral sequence with
`E₂^{p,q} ≅ H^p(G/N, H^q(N, M))` converging to `H^{p+q}(G, M)`, i.e. with a finite decreasing
filtration `F^p H^n` whose graded pieces are `E_∞^{p,q} = E_{p+q+2}^{p,q}`.
See more: Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, Equation (80).
Catalogue: rt-con-lyndon-hochschild-serre-spectral-sequence. -/
structure LyndonHochschildSerre {k G : Type u} [CommRing k] [Group G] (N : Subgroup G) [N.Normal]
    (M : Rep.{u} k G) where
  /-- The spectral sequence, from the `E₂` page on. -/
  E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{u} k)
  /-- `H^q(N, M)` with its action of `G/N`. -/
  fiber : ℕ → Rep.{u} k (G ⧸ N)
  /-- The underlying module of `fiber q` is `H^q(N, Res_N M)`. -/
  fiberIso (q : ℕ) : ModuleCat.of k (fiber q).V ≅ groupCohomology (Rep.res N.subtype M) q
  /-- The `G/N`-action on `fiber q` is conjugation: `gN` acts on `H^q(N, M)` through
  `n ↦ g⁻¹ n g` on `N` and `v ↦ ρ(g) v` on `M`. -/
  fiber_ρ (q : ℕ) (g : G) :
    ModuleCat.ofHom ((fiber q).ρ (QuotientGroup.mk g)) ≫ (fiberIso q).hom =
      (fiberIso q).hom ≫
        map (MulAut.conjNormal (H := N) g⁻¹).toMonoidHom (Rep.resConj N M g⁻¹) q
  /-- The `E₂` page: `E₂^{p,q} ≅ H^p(G/N, H^q(N, M))`. -/
  E₂Iso (p q : ℕ) : (E.page 2).X (p, q) ≅ groupCohomology (fiber q) p
  /-- The filtration `F^p H^n(G, M)`. -/
  filt (n p : ℕ) : Submodule k (groupCohomology M n)
  filt_succ_le (n p : ℕ) : filt n (p + 1) ≤ filt n p
  filt_zero (n : ℕ) : filt n 0 = ⊤
  filt_top (n : ℕ) : filt n (n + 1) = ⊥
  /-- Convergence: `E_∞^{p,q} = E_{p+q+2}^{p,q} ≅ F^p H^{p+q}(G, M) / F^{p+1} H^{p+q}(G, M)`. -/
  eInfinityIso (p q : ℕ) : (E.page ((p + q + 2 : ℕ) : ℤ)).X (p, q) ≅
    ModuleCat.of k (filt (p + q) p ⧸ (filt (p + q) (p + 1)).comap (filt (p + q) p).subtype)
  /-- The bottom-row edge map is inflation: for any `G/N`-morphism `φ : fiber 0 ⟶ M^N` lying over
  `fiberIso 0` and `H⁰(N, M) ≅ M^N`, the edge map `E₂^{p,0} ⟶ E_∞^{p,0} ⊆ H^p(G, M)` is
  `H^p(G/N, fiber 0) ⟶ H^p(G/N, M^N)` followed by inflation (compared modulo `F^{p+1} H^p`). -/
  edgeBottom_eq_inf (p : ℕ) (φ : fiber 0 ⟶ M.quotientToInvariants N)
      (hφ : ModuleCat.ofHom φ.hom.toLinearMap =
        (fiberIso 0).hom ≫ (H0Iso (Rep.res N.subtype M)).hom) :
    E₂CohomologicalSpectralSequenceNat.edgeBottom E p p ≫ (eInfinityIso p 0).hom ≫
        ModuleCat.ofHom (Submodule.mapQ _ _ (filt p p).subtype le_rfl) =
      (E₂Iso p 0).hom ≫ map (MonoidHom.id _) φ p ≫ (infNatTrans k N p).app M ≫
        ModuleCat.ofHom (filt p (p + 1)).mkQ

end groupCohomology
