import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.CategoryTheory.Sites.Descent.Equivariant
import Canon.RingTheory.AdicCompletion.Map
import Canon.RingTheory.TensorProduct.KerProductMap
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

noncomputable section

open scoped TensorProduct

universe u

namespace AlgebraicGeometry

open HopfAlgebra

namespace MeromorphicJets

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] {R R' : Type u} [CommRing R]
  [Algebra k R] [CommRing R'] [Algebra k R']

/-- The ideal of the graph of `x : Spec R → Spec B` in `B ⊗ R`, the kernel of `b ⊗ r ↦ x(b) r`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
def graphIdeal (x : B →ₐ[k] R) : Ideal (B ⊗[k] R) :=
  RingHom.ker (Algebra.TensorProduct.productMap x (AlgHom.id k R))

/-- The formal neighbourhood `D_x` of the graph of `x`: the completion of `B ⊗ R` along it.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
abbrev FormalDisc (x : B →ₐ[k] R) := AdicCompletion (graphIdeal x) (B ⊗[k] R)

/-- The elements `f` of `D_x` dividing a power of the graph ideal; inverting them inverts a local
equation of the graph and nothing else. This is the source's `K_x` only where the graph ideal is
principal on `D_x`, i.e. Zariski locally on `R` (where `x^* Ω_B` is trivial); there `D_x^*` is
`D_x` localized away from a generator (`LoopGroupSanity.PuncturedDisc.isLocalization_away`).
Where the graph ideal is not principal on `D_x`, `D_x^*` may just be `D_x` (an informal
argument, not formalized). So the functor `R ↦ D_x^*` must be Zariski-sheafified in `R` before
it is `K_x`; it is correct at field-valued points. When the graph ideal is not locally principal
(`B` not of relative dimension one, e.g. `B = k[s, t]`) only units divide a power of it at every
test ring and `J^mer` collapses to the arc group: the construction is the source's only for
curves.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
def poleSubmonoid (x : B →ₐ[k] R) : Submonoid (FormalDisc x) where
  carrier := {f | ∃ n : ℕ,
    (graphIdeal x).map (algebraMap (B ⊗[k] R) (FormalDisc x)) ^ n ≤ Ideal.span {f}}
  one_mem' := ⟨0, by
    simp only [pow_zero, Ideal.span_singleton_one, Ideal.one_eq_top, le_top]⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by
      rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]; exact Ideal.mul_mono hm hn⟩

/-- The punctured formal neighbourhood `D_x^*` of the graph of `x` (its ring of functions `K_x`,
Zariski locally on `R`: see `poleSubmonoid`).
As a presheaf this is the source's `K_x` only where the graph ideal is principal on `D_x`;
elsewhere it may just be `D_x` (informal argument, not formalized); `J^mer` is the source's only
after Zariski sheafification in `R`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
abbrev PuncturedDisc (x : B →ₐ[k] R) := Localization (poleSubmonoid x)

/-- Base change `B ⊗ R → B ⊗ R'` along `φ : R → R'`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
abbrev tensorMap (φ : R →ₐ[k] R') : B ⊗[k] R →ₐ[B] B ⊗[k] R' :=
  Algebra.TensorProduct.map (AlgHom.id B B) φ

/-- Base change `D_x → D_{φ ∘ x}` of formal discs along `φ : R → R'` (base change carries the
graph ideal of `x` onto that of `φ ∘ x`, so it is continuous).
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
def FormalDisc.map (φ : R →ₐ[k] R') (x : B →ₐ[k] R) :
    FormalDisc x →ₐ[B] FormalDisc (φ.comp x) :=
  AdicCompletion.mapAlgHom (tensorMap φ) fun n => ⟨n, Ideal.map_le_iff_le_comap.1
    (le_of_eq ((Ideal.map_pow _ _ _).trans
      (congrArg (· ^ n) (Algebra.TensorProduct.map_ker_productMap_id φ x))))⟩

/-- Base change `D_x^* → D_{φ ∘ x}^*` of punctured discs along `φ : R → R'` (base change of formal
discs carries the pole submonoid into the pole submonoid).
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
def PuncturedDisc.map (φ : R →ₐ[k] R') (x : B →ₐ[k] R) :
    PuncturedDisc x →ₐ[B] PuncturedDisc (φ.comp x) :=
  Localization.mapAlgHom (FormalDisc.map φ x) fun _ ha =>
    AdicCompletion.exists_pow_le_span_mapAlgHom _ _ (fun n => ⟨n, le_of_eq
      ((congrArg (· ^ n) (Algebra.TensorProduct.map_ker_productMap_id φ x)).symm.trans
        (Ideal.map_pow _ _ _).symm)⟩) ha

/-- Two points `Spec R → X` are infinitesimally close when they agree modulo nilpotents.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
def InfinitesimallyClose (x y : B →ₐ[k] R) : Prop := ∀ b, IsNilpotent (x b - y b)

/-- Infinitesimal closeness is preserved by base change.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
theorem InfinitesimallyClose.map {x y : B →ₐ[k] R} (h : InfinitesimallyClose x y)
    (φ : R →ₐ[k] R') : InfinitesimallyClose (φ.comp x) (φ.comp y) := fun b => by
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← map_sub]
  exact (h b).map φ

/-- The canonical connection on formal discs: for infinitesimally close `x, y` (and `B` of finite
type) a power of the graph ideal of `x` lies in that of `y`, so the identity of `B ⊗ R` is
continuous between the two adic topologies.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
def FormalDisc.conn [Algebra.FiniteType k B] (x y : B →ₐ[k] R)
    (h : InfinitesimallyClose x y) : FormalDisc x →ₐ[B] FormalDisc y :=
  AdicCompletion.mapAlgHom (AlgHom.id B (B ⊗[k] R)) fun n =>
    let ⟨p, hp⟩ := Algebra.TensorProduct.exists_ker_productMap_id_pow_le h
    ⟨p * n, fun a ha => by rw [pow_mul] at ha; exact Ideal.pow_right_mono hp n ha⟩

/-- The canonical connection on punctured discs, induced by `FormalDisc.conn` (which carries the
pole submonoid of `x` into that of `y`, closeness being symmetric).
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
def PuncturedDisc.conn [Algebra.FiniteType k B] (x y : B →ₐ[k] R)
    (h : InfinitesimallyClose x y) : PuncturedDisc x →ₐ[B] PuncturedDisc y :=
  Localization.mapAlgHom (FormalDisc.conn x y h) fun _ ha =>
    AdicCompletion.exists_pow_le_span_mapAlgHom _ _ (fun n =>
      let ⟨p, hp⟩ := Algebra.TensorProduct.exists_ker_productMap_id_pow_le (x := y) (y := x)
        fun b => by rw [← neg_sub]; exact (h b).neg
      ⟨p * n, fun _ hb => Ideal.mem_map_of_mem (AlgHom.id B (B ⊗[k] R))
        (by rw [pow_mul] at hb; exact Ideal.pow_right_mono hp n hb)⟩) ha

end MeromorphicJets

section Jets

variable (k : Type u) [CommRing k] (B : Type u) [CommRing B] [Algebra k B]

/-- The meromorphic jets `J^mer(𝒢)` of a group scheme `𝒢 = Spec 𝒢` over `X ⊇ Spec B`: at
`x : Spec R → X`, the group `𝒢(D_x^*)` of sections over the punctured disc at the graph of `x`.
As a presheaf this uses the source's `K_x` only where the graph ideal is principal on `D_x`;
elsewhere `D_x^*` may just be `D_x` (informal argument, not formalized); `J^mer` is the source's
only after Zariski sheafification in `R`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
abbrev MeromorphicJetGroup (𝒢 : Type u) [CommRing 𝒢] [HopfAlgebra B 𝒢] {R : Type u} [CommRing R]
    [Algebra k R] (x : B →ₐ[k] R) :=
  Points B 𝒢 (MeromorphicJets.PuncturedDisc x)

variable {k B}

/-- Base change `J^mer(𝒢)(R, x) → J^mer(𝒢)(R', φ ∘ x)` along `φ : R → R'`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
def MeromorphicJetGroup.map (𝒢 : Type u) [CommRing 𝒢] [HopfAlgebra B 𝒢] {R R' : Type u}
    [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R') (x : B →ₐ[k] R) :
    MeromorphicJetGroup k B 𝒢 x →* MeromorphicJetGroup k B 𝒢 (φ.comp x) :=
  pointsMap B 𝒢 (MeromorphicJets.PuncturedDisc.map φ x)

/-- The canonical connection on `J^mer(𝒢)` (for `B` of finite type): the map
`𝒢(D_x^*) → 𝒢(D_y^*)` at infinitesimally close points induced by `PuncturedDisc.conn`.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
def MeromorphicJetGroup.conn (𝒢 : Type u) [CommRing 𝒢] [HopfAlgebra B 𝒢]
    [Algebra.FiniteType k B] {R : Type u} [CommRing R] [Algebra k R] (x y : B →ₐ[k] R)
    (h : MeromorphicJets.InfinitesimallyClose x y) :
    MeromorphicJetGroup k B 𝒢 x →* MeromorphicJetGroup k B 𝒢 y :=
  pointsMap B 𝒢 (MeromorphicJets.PuncturedDisc.conn x y h)

variable (k B)

/-- `J^mer(G)` for a constant group `G = Spec H`: the jets of `G × X`, with fibre `G(K_x)` at
field-valued points.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
abbrev MeromorphicLoopGroup (H : Type u) [CommRing H] [HopfAlgebra k H] {R : Type u} [CommRing R]
    [Algebra k R] (x : B →ₐ[k] R) :=
  MeromorphicJetGroup k B (B ⊗[k] H) x

/-- An action of `J^mer(𝒢)` on a family `M` over `X`: a functor `(R, x) ↦ M(R, x)` on test points
(with base change along `φ : R → R'`), and at each `x : Spec R → X` an action of `𝒢(D_x^*)` on
`M(R, x)`, natural for base change.
This is a presheaf model. The source's `K_x` is used only where the graph ideal is principal on
`D_x`, and elsewhere possibly `D_x`. `J^mer` is obtained only after Zariski sheafification in `R`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
structure MeromorphicJetAction (𝒢 : Type u) [CommRing 𝒢] [HopfAlgebra B 𝒢] where
  /-- The family acted on. -/
  M : ∀ (R : Type u) [CommRing R] [Algebra k R], (B →ₐ[k] R) → Type u
  /-- Base change of the family along `φ : R → R'`. -/
  map : ∀ {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (φ : R →ₐ[k] R') (x : B →ₐ[k] R), M R x → M R' (φ.comp x)
  map_id : ∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R) (m : M R x),
    map (AlgHom.id k R) x m = m
  map_comp : ∀ {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    [CommRing R''] [Algebra k R''] (φ : R →ₐ[k] R') (ψ : R' →ₐ[k] R'') (x : B →ₐ[k] R)
    (m : M R x), map ψ (φ.comp x) (map φ x m) = map (ψ.comp φ) x m
  /-- The action. -/
  act : ∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R),
    MeromorphicJetGroup k B 𝒢 x → M R x → M R x
  one_act : ∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R) (m : M R x),
    act R x 1 m = m
  mul_act : ∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R) (g h) (m : M R x),
    act R x (g * h) m = act R x g (act R x h m)
  act_map : ∀ {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (φ : R →ₐ[k] R') (x : B →ₐ[k] R) (g) (m : M R x),
    map φ x (act R x g m) = act R' (φ.comp x) (MeromorphicJetGroup.map 𝒢 φ x g) (map φ x m)

open MeromorphicJets in
/-- A horizontal action of `J^mer(𝒢)` on `M` (for `𝒢 = G_Δ`, on `M_Δ`), for `B` of finite type:
`M` carries a connection along `X` (transports between fibres at infinitesimally close points,
trivial on the diagonal, transitive and compatible with base change: a crystal), and the action
intertwines it with the canonical connection `MeromorphicJetGroup.conn` on `J^mer(𝒢)`.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
structure HorizontalMeromorphicJetAction (𝒢 : Type u) [CommRing 𝒢] [HopfAlgebra B 𝒢]
    [Algebra.FiniteType k B] extends MeromorphicJetAction k B 𝒢 where
  /-- The connection on `M`. -/
  conn : ∀ (R : Type u) [CommRing R] [Algebra k R] (x y : B →ₐ[k] R),
    InfinitesimallyClose x y → M R x ≃ M R y
  conn_refl : ∀ (R : Type u) [CommRing R] [Algebra k R] (x : B →ₐ[k] R) (h),
    conn R x x h = Equiv.refl _
  conn_trans : ∀ (R : Type u) [CommRing R] [Algebra k R] (x y z : B →ₐ[k] R) (hxy hyz hxz),
    (conn R x y hxy).trans (conn R y z hyz) = conn R x z hxz
  conn_map : ∀ {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (φ : R →ₐ[k] R') (x y : B →ₐ[k] R) (h : InfinitesimallyClose x y) (m : M R x),
    map φ y (conn R x y h m) = conn R' (φ.comp x) (φ.comp y) (h.map φ) (map φ x m)
  horizontal : ∀ (R : Type u) [CommRing R] [Algebra k R] (x y : B →ₐ[k] R) (h) (g) (m : M R x),
    conn R x y h (act R x g m) = act R y (MeromorphicJetGroup.conn 𝒢 x y h g) (conn R x y h m)

end Jets

section Loop

variable (k : Type u) [CommRing k]

/-- Coefficientwise base change `k((t)) → R((t))` along `k → R`.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-action-loop-ind-group-g-bung-s. -/
def _root_.LaurentSeries.baseChangeAlgHom (k R : Type u) [CommRing k] [CommRing R]
    [Algebra k R] : LaurentSeries k →ₐ[k] LaurentSeries R where
  toFun f := f.map (algebraMap k R)
  map_one' := HahnSeries.map_one (algebraMap k R).toMonoidWithZeroHom
  map_mul' f g := HahnSeries.map_mul (algebraMap k R).toNonUnitalRingHom
  map_zero' := HahnSeries.ext <| funext fun i => by
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_zero, map_zero]
  map_add' f g := HahnSeries.ext <| funext fun i => by
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_add, map_add]
  commutes' c := HahnSeries.ext <| funext fun i => by
    rw [HahnSeries.map_coeff, HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single, apply_ite, map_zero, ite_eq_left_iff,
      ite_eq_right_iff]
    split_ifs with hi
    exacts [fun h => absurd hi h, fun h => absurd h hi]

variable (H : Type u) [CommRing H] [HopfAlgebra k H] (S : Type u)

/-- The loop group `G(K_S) = ∏_{x ∈ S} G(R((t)))` at a test ring `R`, local coordinates chosen
at the points of `S`.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-action-loop-ind-group-g-bung-s. -/
abbrev SemilocalLoopGroup (R : Type u) [CommRing R] [Algebra k R] :=
  Points k H (S → LaurentSeries R)

/-- The arc group `G(O_S) = ∏_{x ∈ S} G(R[[t]])` at a test ring `R`.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-action-loop-ind-group-g-bung-s. -/
abbrev SemilocalArcGroup (R : Type u) [CommRing R] [Algebra k R] :=
  Points k H (S → PowerSeries R)

/-- The inclusion `G(O_S) → G(K_S)`.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-action-loop-ind-group-g-bung-s. -/
def SemilocalArcGroup.toLoopGroup (R : Type u) [CommRing R] [Algebra k R] :
    SemilocalArcGroup k H S R →* SemilocalLoopGroup k H S R :=
  pointsMap k H (AlgHom.compLeft (LaurentSeries.ofPowerSeriesAlgHom k R) S)

end Loop

section Curve

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (S : Type u)

/-- The data of a curve `X ⊇ S` over a field `k` seen from `X ∖ S`: the ring `A = O(X ∖ S)` (a
Dedekind domain) with its Laurent expansions `ε : A → ∏_{x ∈ S} k((t))` at the points of `S`,
injective; such that the cokernel of `A × ∏_{x ∈ S} k[[t]] → ∏_{x ∈ S} k((t))`, `(a, f) ↦ ε a + f`,
is finite-dimensional (it is `H¹(X, O_X)`); and such that the functions regular at every point of
`S` are the constants (`X` proper and connected; `S` is the whole polar locus, so the maximal
ideals of `A` are the points of `X ∖ S`).
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-action-loop-ind-group-g-bung-s. -/
structure PuncturedCurve where
  /-- The ring of functions on `X ∖ S`. -/
  A : Type u
  [commRing : CommRing A]
  [algebra : Algebra k A]
  [isDedekindDomain : IsDedekindDomain A]
  /-- The Laurent expansions at the points of `S`. -/
  ε : A →ₐ[k] (S → LaurentSeries k)
  injective : Function.Injective ε
  finiteDimensional_cokernel : FiniteDimensional k ((S → LaurentSeries k) ⧸ Submodule.span k
    (Set.range ε ∪ Set.range (AlgHom.compLeft (LaurentSeries.ofPowerSeriesAlgHom k k) S)))
  regular : ∀ a, (∀ s, ∃ p : PowerSeries k, LaurentSeries.ofPowerSeriesAlgHom k k p = ε a s) →
    a ∈ Set.range (algebraMap k A)

attribute [instance] PuncturedCurve.commRing PuncturedCurve.algebra
  PuncturedCurve.isDedekindDomain

/-- The Laurent expansions `A ⊗ R → ∏_{x ∈ S} R((t))` at a test ring `R`.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-action-loop-ind-group-g-bung-s. -/
def PuncturedCurve.expansion {S} (C : PuncturedCurve k S) (R : Type u) [CommRing R]
    [Algebra k R] : C.A ⊗[k] R →ₐ[k] (S → LaurentSeries R) :=
  Algebra.TensorProduct.productMap
    ((AlgHom.compLeft (LaurentSeries.baseChangeAlgHom k R) S).comp C.ε)
    ((Pi.constAlgHom k S (LaurentSeries R)).comp ((LaurentSeries.ofPowerSeriesAlgHom k R).comp
      ((Algebra.ofId R (PowerSeries R)).restrictScalars k)))

/-- The uniformized locus of `Bun_{G,S}` at a test ring `R`: `G`-bundles on `X` trivialized on
the formal neighbourhood of a non-empty finite `S` that are trivial on `X ∖ S`, as gluing data
`G(K_S)/G(A ⊗ R)`, `A = O(X ∖ S)` (the source's interpretation, §§2.3.4, 2.3.7); the
`G(K_S)`-action is Mathlib's action on left cosets. `Bun_{G,S}` itself (bundles not trivial on
`X ∖ S`) is not defined here.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-action-loop-ind-group-g-bung-s. -/
abbrev UniformizedBunGLevel [Nonempty S] [Finite S] (C : PuncturedCurve k S) (R : Type u)
    [CommRing R] [Algebra k R] :=
  SemilocalLoopGroup k H S R ⧸ (pointsMap k H (C.expansion k R)).range

/-- The action of `G(O_S)` on the uniformized locus, through `G(O_S) → G(K_S)`.
See more: beilinson-drinfeld-hitchin, §4.1.7, unnumbered.
Catalogue: rt-con-action-loop-ind-group-g-bung-s. -/
instance [Nonempty S] [Finite S] (C : PuncturedCurve k S) (R : Type u) [CommRing R]
    [Algebra k R] :
    MulAction (SemilocalArcGroup k H S R) (UniformizedBunGLevel k H S C R) :=
  MulAction.compHom _ (SemilocalArcGroup.toLoopGroup k H S R)

end Curve

end AlgebraicGeometry

namespace Matrix.GeneralLinearGroup

variable {K : Type u} [Field K] (O : ValuationSubring K) (n : ℕ)

/-- `B^J(K_x)⁺ = N^J(K_x) T^J(K_x)⁺`: upper triangular, diagonal entries in `O_x` (`J`-twist
trivialized at `x`; the set does not depend on the trivialization).
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def positiveBorel : Submonoid (GL (Fin n) K) where
  carrier := {g | g.val.BlockTriangular id ∧ ∀ i, g.val i i ∈ O}
  one_mem' := ⟨blockTriangular_one, fun i => by
    simp only [Units.val_one, one_apply_eq, one_mem]⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨by rw [Units.val_mul]; exact hg.mul hh, fun i => ?_⟩
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · exact mul_mem (hg' i) (hh' i)
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with hl | hl
      · rw [hg hl, zero_mul]
      · rw [hh hl, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, mul_eq_zero, IsEmpty.forall_iff]

/-- `T^J(K_x)⁺ = T^J(K_x) ∩ Diag(O_x)`: invertible diagonal matrices with entries in `O_x`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def positiveTorus : Submonoid (GL (Fin n) K) :=
  positiveBorel O n ⊓
    { carrier := {g | g.val.BlockTriangular OrderDual.toDual}
      one_mem' := blockTriangular_one
      mul_mem' := fun {g h} hg hh => by
        simp only [Set.mem_ofPred_eq, Units.val_mul] at *; exact hg.mul hh }

/-- `P^J(K_x)⁺ = {[[a, b], [0, c]] : a ∈ GL_n(K_x), c ∈ K_x^×, |c| ≤ 1} ⊆ GL_{n+1}(K_x)`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def positiveMirabolic : Submonoid (GL (Fin (n + 1)) K) where
  carrier := {g | (∀ j, j ≠ Fin.last n → g.val (Fin.last n) j = 0) ∧
    g.val (Fin.last n) (Fin.last n) ∈ O}
  one_mem' := ⟨fun j hj => by
      simp only [Units.val_one, ne_eq, hj.symm, not_false_eq_true, one_apply_ne],
    by simp only [Units.val_one, one_apply_eq, one_mem]⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    have e : ∀ j, (g * h).val (Fin.last n) j =
        g.val (Fin.last n) (Fin.last n) * h.val (Fin.last n) j := by
      intro j
      rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
      · intro l _ hl; rw [hg l hl, zero_mul]
      · simp only [Finset.mem_univ, not_true_eq_false, mul_eq_zero, IsEmpty.forall_iff]
    exact ⟨fun j hj => by rw [e, hh j hj, mul_zero], by rw [e]; exact mul_mem hg' hh'⟩

/-- `GL_n(O_x) ⊆ GL_n(K_x)`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def integral : Subgroup (GL (Fin n) K) := (map (n := Fin n) O.subtype).range

open scoped RestrictedProduct
open Filter

variable {P : Type u} {Kₓ : P → Type u} [∀ x, Field (Kₓ x)] (Oₓ : ∀ x, ValuationSubring (Kₓ x))

/-- The adelic group `GL_n(𝔸) = ∏'_{x ∈ |X|} (GL_n(K_x), GL_n(O_x))`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
abbrev adelic := Πʳ x, [GL (Fin n) (Kₓ x), integral (Oₓ x) n]

/-- `B^J(𝔸)⁺`, the restricted product of the `B^J(K_x)⁺`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def adelicPositiveBorel : Submonoid (adelic n Oₓ) :=
  (Submonoid.pi Set.univ fun x => positiveBorel (Oₓ x) n).comap RestrictedProduct.coeMonoidHom

/-- `P^J(𝔸)⁺`, the restricted product of the `P^J(K_x)⁺`.
See more: fgkv-geometric-whittaker, §2.4, prose.
Catalogue: rt-con-integral-positive-twisted-subgroups-t-j-b-j-p-j-their-adelic. -/
def adelicPositiveMirabolic : Submonoid (adelic (n + 1) Oₓ) :=
  (Submonoid.pi Set.univ fun x => positiveMirabolic (Oₓ x) n).comap RestrictedProduct.coeMonoidHom

end Matrix.GeneralLinearGroup
