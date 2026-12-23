import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Mod

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The pullback `g^* s ∈ Γ(g^* M, X)` of a global section `s` of `M` along `g : X ⟶ Y`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
noncomputable def pullbackSection {Y : Scheme.{u}} (g : X ⟶ Y) {M : Y.Modules} (s : Γ(M, ⊤)) :
    Γ((pullback g).obj M, ⊤) :=
  ((pullback g).obj M).presheaf.map (homOfLE (Scheme.Hom.preimage_top g).ge).op
    (((pullbackPushforwardAdjunction g).unit.app M).app ⊤ s)

/-- `Z_{f ≠ 0}` for a global section `f` of an invertible sheaf `L`: the union of the opens on
which `f` generates `L`, i.e. every section over `W ⊆ V` is `a • f|_W`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
def nonvanishingLocus (L : X.Modules) (f : Γ(L, ⊤)) : X.Opens :=
  sSup {V | ∀ W ≤ V, ∀ s : Γ(L, W), ∃ a : Γ(X, W), s = a • L.presheaf.map (homOfLE le_top).op f}

/-- The pullback `h^* φ` of an isomorphism `φ : f^* M ≅ g^* M` along `h : W ⟶ X`, read through
`h^* f^* ≅ (h ≫ f)^*` as an isomorphism `(h ≫ f)^* M ≅ (h ≫ g)^* M`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
noncomputable def pullbackIsoComp {W Y : Scheme.{u}} (h : W ⟶ X) {f g : X ⟶ Y} {M : Y.Modules}
    (φ : (pullback f).obj M ≅ (pullback g).obj M) :
    (pullback (h ≫ f)).obj M ≅ (pullback (h ≫ g)).obj M :=
  ((pullbackComp h f).app M).symm ≪≫ (pullback h).mapIso φ ≪≫ (pullbackComp h g).app M

/-- The pulled-back local section `g^* s|_W ∈ Γ(g^* M, W)` of `s ∈ Γ(M, U)`, for `W ≤ g⁻¹U`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
noncomputable def pullbackLocalSection {Y : Scheme.{u}} (g : X ⟶ Y) {M : Y.Modules}
    {U : Y.Opens} (W : X.Opens) (h : W ≤ g ⁻¹ᵁ U) (s : Γ(M, U)) :
    Γ((pullback g).obj M, W) :=
  ((pullback g).obj M).presheaf.map (homOfLE h).op
    (((pullbackPushforwardAdjunction g).unit.app M).app U s)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

open MonObj

variable {S : Scheme.{u}}

/-- The orbit map `G → Z`, `g ↦ g · z`, of an `S`-point `z` of `Z`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
noncomputable def GIT.orbitMap (G : Over S) {Z : Over S} [MonObj G] [ModObj G Z]
    (z : 𝟙_ (Over S) ⟶ Z) : G ⟶ Z :=
  lift (𝟙 G) (toUnit G ≫ z) ≫ γ[G, Z]

/-- The orbit map `Ψ_z : G ×_S T → Z ×_S T`, `(g, t) ↦ (g · z(t), t)`, of a `T`-point `z` of `Z`;
its image is the orbit of `z`, and its fibre over the graph `(z, id) : T → Z ×_S T` is the
stabilizer of `z`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
noncomputable def GIT.orbitGraph (G : Over S) {T Z : Over S} [MonObj G] [ModObj G Z]
    (z : T ⟶ Z) : G ⊗ T ⟶ Z ⊗ T :=
  lift ((G ◁ z) ≫ γ[G, Z]) (snd G T)

section Laws

variable (G Z : Over S) [MonObj G] [ModObj G Z]

/-- On the unit section `(e, id) : Z ⟶ G ×_S Z` the action `σ` and the projection `pr₂` agree
(both are the identity of `Z`).
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem unitSection_smul_left :
    ((λ_ Z).inv ≫ η[G] ▷ Z).left ≫ γ[G, Z].left =
      ((λ_ Z).inv ≫ η[G] ▷ Z).left ≫ (snd G Z).left := by
  rw [← Over.comp_left, ← Over.comp_left]
  congr 1
  simp

/-- `σ ∘ (m × id) = σ ∘ (id × σ)` on `G ×_S G ×_S Z`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem mul_smul_left :
    ((α_ G G Z).inv ≫ μ[G] ▷ Z).left ≫ γ[G, Z].left = (G ◁ γ[G, Z]).left ≫ γ[G, Z].left := by
  rw [← Over.comp_left, ← Over.comp_left]
  congr 1
  simp

/-- `pr₂ ∘ (id × σ) = σ ∘ pr₂₃` on `G ×_S G ×_S Z`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem whiskerLeft_smul_snd_left :
    (G ◁ γ[G, Z]).left ≫ (snd G Z).left = (snd G (G ⊗ Z)).left ≫ γ[G, Z].left := by
  rw [← Over.comp_left, ← Over.comp_left]
  congr 1
  exact whiskerLeft_snd _ _

omit [ModObj G Z] in
/-- `pr₂ ∘ pr₂₃ = pr₂ ∘ (m × id)` on `G ×_S G ×_S Z`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
theorem snd_snd_left :
    (snd G (G ⊗ Z)).left ≫ (snd G Z).left =
      ((α_ G G Z).inv ≫ μ[G] ▷ Z).left ≫ (snd G Z).left := by
  rw [← Over.comp_left, ← Over.comp_left]
  congr 1
  simp

end Laws

/-- A `G`-linearized invertible sheaf `L` on `Z`, for a group scheme `G` acting on `Z` over `S`,
with its tensor powers: sheaves `L^{⊗n}`, each locally isomorphic to `𝒪_Z`, with isomorphisms
`φ_n : σ^* L^{⊗n} ≅ pr₂^* L^{⊗n}` satisfying the unit law `(e × id)^* φ_n = id` and the cocycle
law `(m × id)^* φ_n = pr₂₃^* φ_n ∘ (id × σ)^* φ_n`. The powers are tied to `L = L^{⊗1}` by
natural bilinear pairings `L^{⊗a} × L^{⊗b} → L^{⊗(a+b)}` carrying local generators to local
generators, with a generator `1` of `L^{⊗0}` acting as the identity (so `L^{⊗0} ≅ 𝒪_Z` and
`L^{⊗(a+b)} ≅ L^{⊗a} ⊗ L^{⊗b}`), and `h^* φ_{a+b}(σ^*(s t)) = h^* φ_a(σ^* s) h^* φ_b(σ^* t)`
for every `T`-point `h = (g, z)` of `G ×_S Z` and every open `W` of `T` over `U` and `V` (so
`φ_n = φ_1^{⊗n}`, and a pulled-back linearization inherits the law).
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
structure Linearization (G Z : Over S) [GrpObj G] [ModObj G Z] where
  /-- The tensor power `L^{⊗n}`. -/
  power : ℕ → Z.left.Modules
  /-- Each `L^{⊗n}` is locally isomorphic to `𝒪_Z`. -/
  locallyTrivial : ∀ (n : ℕ) (x : Z.left), ∃ U : Z.left.Opens, x ∈ U ∧
    Nonempty ((power n).restrict U.ι ≅ SheafOfModules.unit (U : Scheme).ringCatSheaf)
  /-- The pairing `L^{⊗a}(U) × L^{⊗b}(U) → L^{⊗(a+b)}(U)`, bilinear over `𝒪_Z(U)`. -/
  mul : ∀ (a b : ℕ) (U : Z.left.Opens),
    Γ(power a, U) →ₗ[Γ(Z.left, U)] Γ(power b, U) →ₗ[Γ(Z.left, U)] Γ(power (a + b), U)
  /-- The pairing commutes with restriction. -/
  mul_map : ∀ (a b : ℕ) {U V : Z.left.Opens} (i : V ⟶ U) (s : Γ(power a, U))
    (t : Γ(power b, U)), (power (a + b)).presheaf.map i.op (mul a b U s t) =
      mul a b V ((power a).presheaf.map i.op s) ((power b).presheaf.map i.op t)
  /-- The pairing carries local generators to a local generator. -/
  mul_generates : ∀ (a b : ℕ) (U : Z.left.Opens) (s : Γ(power a, U)) (t : Γ(power b, U)),
    (∀ (W : Z.left.Opens) (hW : W ≤ U) (r : Γ(power a, W)), ∃ c : Γ(Z.left, W),
      r = c • (power a).presheaf.map (homOfLE hW).op s) →
    (∀ (W : Z.left.Opens) (hW : W ≤ U) (r : Γ(power b, W)), ∃ c : Γ(Z.left, W),
      r = c • (power b).presheaf.map (homOfLE hW).op t) →
    ∀ (W : Z.left.Opens) (hW : W ≤ U) (r : Γ(power (a + b), W)), ∃ c : Γ(Z.left, W),
      r = c • (power (a + b)).presheaf.map (homOfLE hW).op (mul a b U s t)
  /-- The generator `1` of `L^{⊗0}`. -/
  one : Γ(power 0, ⊤)
  /-- `1` generates `L^{⊗0}` everywhere, so `L^{⊗0} ≅ 𝒪_Z`. -/
  one_generates : ∀ (W : Z.left.Opens) (r : Γ(power 0, W)), ∃ c : Γ(Z.left, W),
    r = c • (power 0).presheaf.map (homOfLE le_top).op one
  /-- `1` is a unit for the pairing. -/
  mul_one : ∀ (b : ℕ) (U : Z.left.Opens) (t : Γ(power b, U)),
    mul b 0 U t ((power 0).presheaf.map (homOfLE le_top).op one) = t
  /-- The linearization `σ^* L^{⊗n} ≅ pr₂^* L^{⊗n}` on `G ×_S Z`. -/
  iso : ∀ n : ℕ, (Scheme.Modules.pullback (γ[G, Z] : G ⊗ Z ⟶ Z).left).obj (power n) ≅
    (Scheme.Modules.pullback (snd G Z).left).obj (power n)
  /-- The unit law: the pullback of the linearization along `(e, id) : Z ⟶ G ×_S Z` is the
  identity of `L^{⊗n}`. -/
  iso_unit : ∀ n : ℕ, Scheme.Modules.pullbackIsoComp ((λ_ Z).inv ≫ η[G] ▷ Z).left (iso n) =
    (Scheme.Modules.pullbackCongr (unitSection_smul_left G Z)).app (power n)
  /-- The cocycle law `(m × id)^* φ = pr₂₃^* φ ∘ (id × σ)^* φ` on `G ×_S G ×_S Z`. -/
  iso_cocycle : ∀ n : ℕ,
    Scheme.Modules.pullbackIsoComp ((α_ G G Z).inv ≫ μ[G] ▷ Z).left (iso n) =
      (Scheme.Modules.pullbackCongr (mul_smul_left G Z)).app (power n) ≪≫
        Scheme.Modules.pullbackIsoComp (G ◁ γ[G, Z]).left (iso n) ≪≫
        (Scheme.Modules.pullbackCongr (whiskerLeft_smul_snd_left G Z)).app (power n) ≪≫
        Scheme.Modules.pullbackIsoComp (snd G (G ⊗ Z)).left (iso n) ≪≫
        (Scheme.Modules.pullbackCongr (snd_snd_left G Z)).app (power n)
  /-- The linearizations are multiplicative at every `T`-point: for every `T`-point
  `h = (g, z)` of `G ×_S Z` and every open `W` of `T` over `U` (along `h ≫ σ`) and `V` (along
  `h ≫ pr₂`), if `h^* φ_a(σ^* s) = c pr₂^* s'` and `h^* φ_b(σ^* t) = d pr₂^* t'` on `W`, then
  `h^* φ_{a+b}(σ^*(s t)) = c d pr₂^*(s' t')`. -/
  iso_mul : ∀ (a b : ℕ) {T : Scheme.{u}} (h : T ⟶ (G ⊗ Z).left) {U V : Z.left.Opens}
    (W : T.Opens) (hU : W ≤ (h ≫ (γ[G, Z] : G ⊗ Z ⟶ Z).left) ⁻¹ᵁ U)
    (hV : W ≤ (h ≫ (snd G Z).left) ⁻¹ᵁ V) (s : Γ(power a, U)) (t : Γ(power b, U))
    (s' : Γ(power a, V)) (t' : Γ(power b, V)) (c d : Γ(T, W)),
    (Scheme.Modules.pullbackIsoComp h (iso a)).hom.app W
        (Scheme.Modules.pullbackLocalSection _ W hU s) =
      c • Scheme.Modules.pullbackLocalSection _ W hV s' →
    (Scheme.Modules.pullbackIsoComp h (iso b)).hom.app W
        (Scheme.Modules.pullbackLocalSection _ W hU t) =
      d • Scheme.Modules.pullbackLocalSection _ W hV t' →
    (Scheme.Modules.pullbackIsoComp h (iso (a + b))).hom.app W
        (Scheme.Modules.pullbackLocalSection _ W hU (mul a b U s t)) =
      (c * d) • Scheme.Modules.pullbackLocalSection _ W hV (mul a b V s' t')

namespace Linearization

variable {G Z : Over S} [GrpObj G] [ModObj G Z] (L : Linearization G Z)

/-- A section `f` of `L^{⊗n}` is `G`-invariant if the linearization carries `σ^* f` to `pr₂^* f`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
def IsInvariant {n : ℕ} (f : Γ(L.power n, ⊤)) : Prop :=
  (L.iso n).hom.app ⊤ (Scheme.Modules.pullbackSection (γ[G, Z] : G ⊗ Z ⟶ Z).left f) =
    Scheme.Modules.pullbackSection (snd G Z).left f

/-- The semistable locus `Z^ss ⊆ Z`: the union of the affine `Z_{f ≠ 0}` over the `G`-invariant
`f ∈ H⁰(Z, L^{⊗n})`, `n ≥ 1`; the points `x` with some such `f(x) ≠ 0`. Open by construction.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
def semistableLocus : Z.left.Opens :=
  ⨆ (n : ℕ) (f : Γ(L.power n, ⊤)) (_ : 0 < n ∧ L.IsInvariant f ∧
      IsAffineOpen (Scheme.Modules.nonvanishingLocus _ f)),
    Scheme.Modules.nonvanishingLocus _ f

/-- The properly stable locus `Z^s ⊆ Z`: the points `x` with some `G`-invariant
`f ∈ H⁰(Z, L^{⊗n})`, `n ≥ 1`, `f(x) ≠ 0`, `Z_{f ≠ 0}` affine and the orbit of every point `y` of
`Z_{f ≠ 0}` closed in it (the orbit of the `κ(y)`-point `y`, closed in `Z_{f ≠ 0} ×_S κ(y)`),
and such that the `κ(x)`-point `x` has finite stabilizer over `κ(x)` (the fibre of
`Ψ_x : G ×_S κ(x) → Z ×_S κ(x)` over the graph of `x`).
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
def properlyStableLocus : Set Z.left :=
  {x | (∃ (n : ℕ) (f : Γ(L.power n, ⊤)), 0 < n ∧ L.IsInvariant f ∧
      x ∈ Scheme.Modules.nonvanishingLocus _ f ∧
      IsAffineOpen (Scheme.Modules.nonvanishingLocus _ f) ∧
      ∀ y ∈ Scheme.Modules.nonvanishingLocus _ f,
        closure (Set.range (GIT.orbitGraph G (Over.homMk (Z.left.fromSpecResidueField y) :
            Over.mk (Z.left.fromSpecResidueField y ≫ Z.hom) ⟶ Z)).left) ∩
          (fst Z (Over.mk (Z.left.fromSpecResidueField y ≫ Z.hom))).left ⁻¹ᵁ
            Scheme.Modules.nonvanishingLocus _ f ⊆
          Set.range (GIT.orbitGraph G (Over.homMk (Z.left.fromSpecResidueField y) :
            Over.mk (Z.left.fromSpecResidueField y ≫ Z.hom) ⟶ Z)).left) ∧
    IsFinite (pullback.snd (GIT.orbitGraph G (Over.homMk (Z.left.fromSpecResidueField x) :
        Over.mk (Z.left.fromSpecResidueField x ≫ Z.hom) ⟶ Z)).left
      (lift (Over.homMk (Z.left.fromSpecResidueField x) :
        Over.mk (Z.left.fromSpecResidueField x ≫ Z.hom) ⟶ Z) (𝟙 _)).left)}

/-- An `S`-point `z` is semistable if it lies in `Z^ss`: every point of `z(S)` has an invariant
`f ∈ H⁰(Z, L^{⊗n})`, `n ≥ 1`, not vanishing there, with `Z_{f ≠ 0}` affine.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
def IsSemistablePoint (z : 𝟙_ (Over S) ⟶ Z) : Prop :=
  Set.range z.left ⊆ L.semistableLocus

/-- An `S`-point `z` is properly stable if it lies in `Z^s`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-git-semistable-point-properly-stable-point. -/
def IsProperlyStablePoint (z : 𝟙_ (Over S) ⟶ Z) : Prop :=
  Set.range z.left ⊆ L.properlyStableLocus

end Linearization

end AlgebraicGeometry
