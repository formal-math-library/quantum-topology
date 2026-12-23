import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer

universe w w' u u' v

open CategoryTheory Limits OnePoint Topology

noncomputable section

namespace ExtendedPower

/-- The coequalizer diagram of an extended power in `𝒞`: summands `D(n)` (`C(n) × Xⁿ`, resp.
`C(n) ⋉ E^(n)`), for each injection `φ : m ↪ n` a domain summand `D(φ)` (`C(n) × X^m`, resp.
`C(n) ⋉ E^(m)`) and maps `D(φ) → D(m)` (`φ^*` on `C`) and `D(φ) → D(n)` (`φ_*` on the power).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §3, unnumbered (following
Proposition 3.6).
Catalogue: ht-con-natural-filtration-f-scx-f-sce-of-the-extended-powers. -/
structure Diagram (𝒞 : Type u) [Category.{v} 𝒞] where
  /-- The summand `D(n)`. -/
  summand : ℕ → 𝒞
  /-- The domain summand `D(φ)` of an injection `φ : m ↪ n`. -/
  twisted : ∀ {m n : ℕ}, (Fin m ↪ Fin n) → 𝒞
  /-- `D(φ) → D(m)`: restriction along `φ` on the coefficients. -/
  restrict : ∀ {m n : ℕ} (φ : Fin m ↪ Fin n), twisted φ ⟶ summand m
  /-- `D(φ) → D(n)`: insertion along `φ` of the unit (basepoint) on the power. -/
  insert : ∀ {m n : ℕ} (φ : Fin m ↪ Fin n), twisted φ ⟶ summand n

namespace Diagram

/-- The shape of the coequalizer diagram truncated to `n ≤ s`: the right objects are the degrees
`n ≤ s`, the left objects the injections `φ : m ↪ n` with `m, n ≤ s`, sent to `m` and to `n`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §3, unnumbered (following
Proposition 3.6).
Catalogue: ht-con-natural-filtration-f-scx-f-sce-of-the-extended-powers. -/
def multispanShape (s : ℕ∞) : MultispanShape where
  L := Σ (m n : {n : ℕ // (n : ℕ∞) ≤ s}), Fin m.1 ↪ Fin n.1
  R := {n : ℕ // (n : ℕ∞) ≤ s}
  fst a := a.1
  snd a := a.2.1

variable {𝒞 : Type u} [Category.{v} 𝒞] (D : Diagram 𝒞)

/-- The diagram truncated to `n ≤ s`, as a Mathlib `MultispanIndex`: `D(φ) ⇉ D(m), D(n)` by
`φ^*` and `φ_*`; its multicoequalizer is `F_s` (`F_sCX`, resp. `F_sCE`).
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §3, unnumbered (following
Proposition 3.6).
Catalogue: ht-con-natural-filtration-f-scx-f-sce-of-the-extended-powers. -/
def multispanIndex (s : ℕ∞) : MultispanIndex (multispanShape s) 𝒞 where
  left a := D.twisted a.2.2
  right n := D.summand n.1
  fst a := D.restrict a.2.2
  snd a := D.insert a.2.2

end Diagram

/-- The natural filtration `{F_s}` of an extended power: for `s ∈ ℕ ∪ {∞}`, `F_s` is the
coequalizer of the diagram truncated to `n ≤ s` (a colimit `Multicofork` of
`D.multispanIndex s`), `F_∞` is `CX`, resp. `CE`, with maps `F_s → F_t` (`l_s`, `t_s`,
`F_s → CX`) compatible with the summand maps.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §3, unnumbered (following
Proposition 3.6).
Catalogue: ht-con-natural-filtration-f-scx-f-sce-of-the-extended-powers. -/
structure Filtration {𝒞 : Type u} [Category.{v} 𝒞] (D : Diagram 𝒞) where
  /-- The multicofork `D(n) → F_s`, `n ≤ s`, coequalizing every pair `D(φ) ⇉`. -/
  cofork : ∀ s : ℕ∞, Multicofork (D.multispanIndex s)
  /-- `F_s` is the multicoequalizer of the truncated diagram. -/
  isColimit : ∀ s : ℕ∞, IsColimit (cofork s)
  /-- The comparison map `F_s → F_t`. -/
  map : ∀ {s t : ℕ∞}, s ≤ t → ((cofork s).pt ⟶ (cofork t).pt)
  ι_map : ∀ {s t : ℕ∞} (h : s ≤ t) (n : ℕ) (hn : (n : ℕ∞) ≤ s),
    (cofork s).π ⟨n, hn⟩ ≫ map h = (cofork t).π ⟨n, hn.trans h⟩

namespace Filtration

variable {𝒞 : Type u} [Category.{v} 𝒞] {D : Diagram 𝒞} (F : Filtration D)

/-- `F_s`; `F_⊤` is the extended power.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §3, unnumbered (following
Proposition 3.6).
Catalogue: ht-con-natural-filtration-f-scx-f-sce-of-the-extended-powers. -/
abbrev obj (s : ℕ∞) : 𝒞 := (F.cofork s).pt

/-- The map `D(n) → F_s`, `n ≤ s`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §3, unnumbered (following
Proposition 3.6).
Catalogue: ht-con-natural-filtration-f-scx-f-sce-of-the-extended-powers. -/
abbrev ι (s : ℕ∞) (n : ℕ) (hn : (n : ℕ∞) ≤ s) : D.summand n ⟶ F.obj s :=
  (F.cofork s).π ⟨n, hn⟩

end Filtration

namespace Diagram

variable {G : Type w} [Monoid G] (D : Diagram (Action TopCat.{u} G))

/-- The `G`-space `F_s` of a diagram of `G`-spaces: `∐_{n ≤ s} D(n)` modulo `φ^* z ∼ φ_* z` for
`z ∈ D(φ)`, `φ : m ↪ n`, `n ≤ s`, with the quotient topology and the induced `G`-action;
`s = ⊤` gives `CX`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 191-192, unnumbered
(following Prop 3.6).
Catalogue: ht-con-natural-filtration-of-cx-and-ce. -/
def spaceFiltration (s : ℕ∞) : Action TopCat.{u} G where
  V := TopCat.of (Quot fun p q : Σ n : {n : ℕ // (n : ℕ∞) ≤ s}, (D.summand n.1).V =>
    ∃ (m n : ℕ) (φ : Fin m ↪ Fin n) (hm : (m : ℕ∞) ≤ s) (hn : (n : ℕ∞) ≤ s) (z : (D.twisted φ).V),
      p = ⟨⟨m, hm⟩, (D.restrict φ).hom z⟩ ∧ q = ⟨⟨n, hn⟩, (D.insert φ).hom z⟩)
  ρ :=
    { toFun := fun g => TopCat.ofHom
        ⟨Quot.map (fun p => ⟨p.1, ((D.summand p.1.1).ρ g).hom p.2⟩) (by
          rintro _ _ ⟨m, n, φ, hm, hn, z, rfl, rfl⟩
          exact ⟨m, n, φ, hm, hn, ((D.twisted φ).ρ g).hom z,
            congrArg (Sigma.mk _) (ConcreteCategory.congr_hom ((D.restrict φ).comm g) z).symm,
            congrArg (Sigma.mk _) (ConcreteCategory.congr_hom ((D.insert φ).comm g) z).symm⟩),
        continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun i =>
          continuous_sigmaMk.comp ((D.summand i.1).ρ g).hom.continuous))⟩
      map_one' := TopCat.ext (Quot.ind fun ⟨n, x⟩ =>
        congrArg (fun y => Quot.mk _ (Sigma.mk (β := fun k : {k : ℕ // (k : ℕ∞) ≤ s} =>
          (D.summand k.1).V) n y)) (by rw [map_one]; rfl))
      map_mul' := fun g h => TopCat.ext (Quot.ind fun ⟨n, x⟩ =>
        congrArg (fun y => Quot.mk _ (Sigma.mk (β := fun k : {k : ℕ // (k : ℕ∞) ≤ s} =>
          (D.summand k.1).V) n y)) (by rw [map_mul]; rfl)) }

/-- The `G`-map `F_s → F_t` for `s ≤ t`, induced on the quotients by the inclusion of the
truncated diagrams: `l_s` for `t = s + 1`, the map `F_s → CX` for `t = ⊤`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 191-192, unnumbered
(following Prop 3.6).
Catalogue: ht-con-natural-filtration-of-cx-and-ce. -/
def spaceFiltrationMap {s t : ℕ∞} (h : s ≤ t) : D.spaceFiltration s ⟶ D.spaceFiltration t where
  hom := TopCat.ofHom ⟨Quot.map (fun p => ⟨⟨p.1.1, p.1.2.trans h⟩, p.2⟩) (by
      rintro _ _ ⟨m, n, φ, hm, hn, z, rfl, rfl⟩
      exact ⟨m, n, φ, hm.trans h, hn.trans h, z, rfl, rfl⟩),
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun i =>
      show Continuous (Sigma.mk (β := fun n : {n : ℕ // (n : ℕ∞) ≤ t} => (D.summand n.1).V)
        ⟨i.1, i.2.trans h⟩) from continuous_sigmaMk))⟩
  comm _ := TopCat.ext (Quot.ind fun _ => rfl)

end Diagram

/-- A coefficient system of `G`-spaces: `G`-spaces `C(n)`, `n ≥ 0` (`G` acting continuously),
contravariantly functorial in the injections `Fin m ↪ Fin n` through `G`-maps (so `C(n)` is a
`(G × Σₙ)`-space with degeneracies), with `C(0)` a point.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 191-192, unnumbered
(following Prop 3.6); chapter VII, Definitions 3.1(ii).
Catalogue: ht-con-natural-filtration-of-cx-and-ce. -/
structure CoefficientSystem (G : Type w) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    where
  /-- The `G`-space `C(n)`. -/
  space : ℕ → Action TopCat.{u} G
  /-- `G` acts continuously on `C(n)`. -/
  continuous_smul : ∀ n, Continuous fun p : G × (space n).V => ((space n).ρ p.1).hom p.2
  /-- `φ^* : C(n) → C(m)`, a `G`-map. -/
  restrict : ∀ {m n : ℕ}, (Fin m ↪ Fin n) → (space n ⟶ space m)
  restrict_refl : ∀ n, restrict (Function.Embedding.refl (Fin n)) = 𝟙 _
  restrict_trans : ∀ {l m n : ℕ} (φ : Fin l ↪ Fin m) (ψ : Fin m ↪ Fin n),
    restrict (φ.trans ψ) = restrict ψ ≫ restrict φ
  subsingleton_zero : Subsingleton (space 0).V
  nonempty_zero : Nonempty (space 0).V

namespace CoefficientSystem

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (C : CoefficientSystem.{w, u} G) {X : Type u} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- The `G`-space `C(n) × X^k` with the diagonal action, `G` acting on `X^k` coordinatewise: the
summands (`k = n`) and domain summands (`k = m`) of diagram (1) of `CX`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 191-192, unnumbered
(following Prop 3.6).
Catalogue: ht-con-natural-filtration-of-cx-and-ce. -/
def summand (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (n k : ℕ) :
    Action TopCat.{u} G where
  V := TopCat.of ((C.space n).V × (Fin k → X))
  ρ :=
    { toFun := fun g => TopCat.ofHom
        ⟨fun p => (((C.space n).ρ g).hom p.1, g • p.2),
          ((C.space n).ρ g).hom.continuous.prodMap (continuous_const_smul g)⟩
      map_one' := TopCat.ext fun p => by
        change (((C.space n).ρ 1).hom p.1, (1 : G) • p.2) = p
        rw [map_one, one_smul]
        rfl
      map_mul' := fun g h => TopCat.ext fun p => by
        change (((C.space n).ρ (g * h)).hom p.1, (g * h) • p.2) =
          (((C.space n).ρ g).hom (((C.space n).ρ h).hom p.1), g • h • p.2)
        rw [map_mul, mul_smul]
        rfl }

/-- Diagram (1) of `CX` for a based `G`-space `(X, x₀)`, `x₀` fixed by `G`: `D(n) = C(n) × Xⁿ`,
`D(φ) = C(n) × X^m`, `(c, x) ↦ (φ^*c, x)` and `(c, x) ↦ (c, φ_*x)`, `φ_*x` having `x_i` in place
`φ(i)` and `x₀` elsewhere, all `G`-maps for the diagonal actions; `F_sCX` is
`(C.diagram x₀).spaceFiltration s`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 191-192, unnumbered
(following Prop 3.6).
Catalogue: ht-con-natural-filtration-of-cx-and-ce. -/
def diagram (x₀ : MulAction.fixedPoints G X) : Diagram (Action TopCat.{u} G) where
  summand n := C.summand X n n
  twisted {m n} _ := C.summand X n m
  restrict φ :=
    { hom := TopCat.ofHom ((C.restrict φ).hom.hom.prodMap (ContinuousMap.id _))
      comm := fun g => TopCat.ext fun p =>
        congrArg (·, g • p.2) (congrArg (fun k => TopCat.Hom.hom k p.1) ((C.restrict φ).comm g)) }
  insert φ :=
    { hom := TopCat.ofHom ⟨fun p => (p.1, Function.extend φ p.2 fun _ => (x₀ : X)), by
        refine continuous_fst.prodMk (continuous_pi fun b => ?_)
        by_cases hb : ∃ a, φ a = b
        · obtain ⟨a, rfl⟩ := hb
          simp only [φ.injective.extend_apply]
          fun_prop
        · simp only [Function.extend_apply' _ _ _ hb]
          exact continuous_const⟩
      comm := fun g => TopCat.ext fun p => by
        change (((C.space _).ρ g).hom p.1, Function.extend φ (g • p.2) fun _ => (x₀ : X)) =
          (((C.space _).ρ g).hom p.1, g • Function.extend φ p.2 fun _ => (x₀ : X))
        refine congrArg _ (funext fun b => ?_)
        by_cases hb : ∃ a, φ a = b
        · obtain ⟨a, rfl⟩ := hb
          simp only [φ.injective.extend_apply, Pi.smul_apply]
        · simp only [Function.extend_apply' _ _ _ hb, Pi.smul_apply, x₀.2 g] }

end CoefficientSystem

/-- The degenerate subspace `o(X^s) = ⋃_{0 ≤ q ≤ s} o_q(X^s) ⊆ X^{s+1}`, `o_q : X^s → X^{s+1}`
inserting the basepoint `x₀` in place `q`: the points with a coordinate at the basepoint.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, p. 192, unnumbered (prose,
following the pushout description of F_sCX).
Catalogue: ht-not-degenerate-subspace-of-x-s-1. -/
def degenerateSubspace {X : Type u} (x₀ : X) (s : ℕ) : Set (Fin (s + 1) → X) :=
  ⋃ q : Fin (s + 1), Set.range (Fin.insertNth (α := fun _ => X) q x₀)

end ExtendedPower

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  {T : Type w} [TopologicalSpace T] (α : C(T, LinearIsometrySpace U U'))
  (V : IndexingSet.univ (U := U)) (V' : IndexingSet.univ (U := U')) (π : Type*) [Group π]
  [MulAction π (isometryThomCarrier α V V')] {Y : Type w'} [TopologicalSpace Y] [MulAction π Y]

/-- The relative Thom complex `T(Λ; V, Y)` (the source's `T(Λ; V', Y^(j))`, `Λ = T`): the Thom
carrier of `Z = η(α)_{V,V'}` times `Y`, modulo `π` acting diagonally and with the wedge and
`Tα_{V,V'} × {y₀}` (the Thom complex over `Λ ×_π {*}`) collapsed to the basepoint.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remarks 5.4.
Catalogue: ht-con-relative-thom-complex-t-lambda-v-y-j-of-an-extended-power-an. -/
def relativeThomComplex (y₀ : Y) : TopCat :=
  TopCat.of (Quot fun p q : isometryThomCarrier α V V' × Y =>
    ((p.1.1.1 = .inr () ∨ p.1.1.2 = ∞ ∨ p.2 = y₀) ∧ (q.1.1.1 = .inr () ∨ q.1.1.2 = ∞ ∨ q.2 = y₀))
      ∨ ∃ g : π, q = g • p)

end CoordinateFree

namespace MulAction

variable {Θ : Type w} [Group Θ] (σ : Subgroup Θ) (P J : Type u) [TopologicalSpace P]
  [TopologicalSpace J] [MulAction Θ P] [MulAction Θ J]

/-- The bundle of fibres `ξ : F = P ×_σ J → K = P/σ`, `[p, j] ↦ [p]`, with total group `Θ`,
structural group `σ` and fibre `J`, as a space over `K`; `F` and `K` are Mathlib's orbit spaces
(`orbitRel.Quotient`, quotient topology) of `σ ≤ Θ` acting on `P × J` (diagonally) and on `P`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, section 7, unnumbered,
introductory paragraphs before Theorem 7.1.
Catalogue: ht-con-bundle-of-fibres-built-from-a-diagram-of-group-extensions. -/
def bundleOfFibres : Over (TopCat.of (orbitRel.Quotient σ P)) :=
  Over.mk (Y := TopCat.of (orbitRel.Quotient σ (P × J))) <| TopCat.ofHom
    ⟨Quotient.map' Prod.fst fun _ _ ⟨g, h⟩ => ⟨g, congrArg Prod.fst h⟩,
      continuous_fst.quotient_map' _⟩

end MulAction
