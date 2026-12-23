import Canon.AlgebraicGeometry.AffineGrassmannian.BeilinsonDrinfeld.Global
import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert

noncomputable section

universe u v u₁ u₂ u₃ u₄

open CategoryTheory Limits HopfAlgebra

namespace AlgebraicGeometry

variable (k : Type u₁) [CommRing k] (H : Type u₂) [CommRing H] [HopfAlgebra k H]

/-- The `n`-fold convolution Grassmannian `Gr ×̃ ⋯ ×̃ Gr` at `R`: torsors `E₀, …, Eₙ` on `D_R`
with `E₀ = E⁰` (a trivialisation of `E₀` over `D_R`) and `βᵢ : Eᵢ|_{D*} ≅ Eᵢ₋₁|_{D*}`, the latter
recorded by pullback of generic trivialisations. `n = 2` is `Gr ×̃ Gr`; `n = 0` is a point.
See more: zhu-intro-affine-grassmannians, (1.2.12).
Catalogue: rt-def-convolution-grassmannian. -/
structure ConvolutionGrassmannian (n : ℕ) (R : Type u₃) [CommRing R] [Algebra k R] where
  /-- The torsors `E₀, …, Eₙ` on `D_R`. -/
  E : Fin (n + 1) → DiscTorsor.{v} k H R
  /-- The identification `E₀ = E⁰`: a trivialisation of `E₀` over `D_R`. -/
  triv : (E 0).Triv
  /-- `βᵢ₊₁ : Eᵢ₊₁|_{D*} ≅ Eᵢ|_{D*}`, as `φ ↦ φ ∘ βᵢ₊₁` on generic trivialisations. -/
  β : ∀ i : Fin n, (E i.castSucc).GenTriv →[LoopGroup k H R] (E i.succ).GenTriv

namespace ConvolutionGrassmannian

variable {k H} {n : ℕ} {R : Type u₃} [CommRing R] [Algebra k R]

/-- An isomorphism `(Eᵢ, βᵢ) ≅ (E'ᵢ, β'ᵢ)` of points of `Gr ×̃ ⋯ ×̃ Gr` at `R`: isomorphisms
`fᵢ : Eᵢ ≅ E'ᵢ`, recorded by the transport `φ ↦ φ ∘ fᵢ⁻¹` of trivialisations over `D` and over
`D*` (equivariant maps of torsors, hence bijective), commuting with restriction to `D*`, carrying
the trivialisation of `E₀` to that of `E'₀`, and intertwining `βᵢ` with `β'ᵢ`.
See more: zhu-intro-affine-grassmannians, (1.2.12).
Catalogue: rt-def-convolution-grassmannian. -/
@[ext]
structure Hom (a b : ConvolutionGrassmannian.{v} k H n R) where
  /-- `fᵢ` on trivialisations over `D`. -/
  trivMap : ∀ i, (a.E i).Triv →[ArcGroup k H R] (b.E i).Triv
  /-- `fᵢ` on trivialisations over `D*`. -/
  genTrivMap : ∀ i, (a.E i).GenTriv →[LoopGroup k H R] (b.E i).GenTriv
  restrict_comm : ∀ i φ, genTrivMap i ((a.E i).restrict φ) = (b.E i).restrict (trivMap i φ)
  triv_comm : trivMap 0 a.triv = b.triv
  β_comm : ∀ i φ, genTrivMap i.succ (a.β i φ) = b.β i (genTrivMap i.castSucc φ)

/-- The points of `Gr ×̃ ⋯ ×̃ Gr` at `R` as a category (a groupoid: every morphism is invertible).
See more: zhu-intro-affine-grassmannians, (1.2.12).
Catalogue: rt-def-convolution-grassmannian. -/
instance : Category (ConvolutionGrassmannian.{v} k H n R) where
  Hom := Hom
  id a := ⟨fun _ => MulActionHom.id _, fun _ => MulActionHom.id _, fun _ _ => rfl, rfl,
    fun _ _ => rfl⟩
  comp f g := ⟨fun i => (g.trivMap i).comp (f.trivMap i),
    fun i => (g.genTrivMap i).comp (f.genTrivMap i),
    fun i φ => by simp only [MulActionHom.comp_apply, f.restrict_comm, g.restrict_comm],
    by simp only [MulActionHom.comp_apply, f.triv_comm, g.triv_comm],
    fun i φ => by simp only [MulActionHom.comp_apply, f.β_comm, g.β_comm]⟩
  id_comp _ := Hom.ext rfl rfl
  comp_id _ := Hom.ext rfl rfl
  assoc _ _ _ := Hom.ext rfl rfl

/-- The base change `a_{R'}` of a point along a `k`-algebra map `R → R'`: each `Eᵢ` and `βᵢ` base
changed (`DiscTorsor.baseChange`, `DiscTorsor.baseChangeHom`), and the trivialisation of `E₀`
induced, `[1, triv]`. The torsors move to a larger universe, as for `DiscTorsor.baseChange`.
See more: zhu-intro-affine-grassmannians, (1.2.12).
Catalogue: rt-def-convolution-grassmannian. -/
def baseChange {R' : Type u₄} [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
    (a : ConvolutionGrassmannian.{v} k H n R) :
    ConvolutionGrassmannian.{max v u₂ u₄} k H n R' where
  E i := (a.E i).baseChange f
  triv := DiscTorsor.Induced.of a.triv
  β i := DiscTorsor.baseChangeHom f (a.β i)

/-- The projection `pr_j : Gr ×̃ ⋯ ×̃ Gr → Gr ×̃ ⋯ ×̃ Gr` from the `n`-fold to the `j`-fold product,
`j ≤ n`: `(E₀, …, Eₙ; β₁, …, βₙ) ↦ (E₀, …, Eⱼ; β₁, …, βⱼ)`, forgetting `(Eᵢ, βᵢ)` for `i > j`.
See more: zhu-intro-affine-grassmannians, (1.2.12)-(1.2.16).
Catalogue: rt-def-convolution-grassmannian. -/
def truncate (j : ℕ) (hj : j ≤ n) (a : ConvolutionGrassmannian.{v} k H n R) :
    ConvolutionGrassmannian.{v} k H j R where
  E i := a.E (Fin.castLE (Nat.succ_le_succ hj) i)
  triv := a.triv
  β i := a.β (Fin.castLE hj i)

/-- The action of `L⁺G(R) = G(O)` on `Gr ×̃ ⋯ ×̃ Gr`, changing the identification `E₀ = E⁰`:
`h • (Eᵢ, E₀ = E⁰, βᵢ) = (Eᵢ, h ∘ (E₀ = E⁰), βᵢ)`, i.e. `h` acts on the trivialisation of `E₀`.
See more: zhu-intro-affine-grassmannians, (1.2.12)-(1.2.13).
Catalogue: rt-def-convolution-grassmannian. -/
instance : MulAction (ArcGroup k H R) (ConvolutionGrassmannian.{v} k H n R) where
  smul h a := ⟨a.E, h • a.triv, a.β⟩
  one_smul a := congrArg (fun t => ConvolutionGrassmannian.mk a.E t a.β) (one_smul _ a.triv)
  mul_smul g h a :=
    congrArg (fun t => ConvolutionGrassmannian.mk a.E t a.β) (mul_smul g h a.triv)

/-- The convolution map in moduli form, `(Eᵢ, βᵢ) ↦ (Eₙ, β₁ ⋯ βₙ)`: the trivialisation
`β₁ ⋯ βₙ` of `Eₙ|_{D*}`, i.e. that of `E₀ = E⁰` pulled back along `β₁`, then `β₂`, ….
See more: zhu-intro-affine-grassmannians, (1.2.13).
Catalogue: rt-con-convolution-map-2. -/
def convolutionTriv (a : ConvolutionGrassmannian.{v} k H n R) : (a.E (Fin.last n)).GenTriv :=
  Fin.induction (motive := fun i => (a.E i).GenTriv) ((a.E 0).restrict a.triv)
    (fun i γ => a.β i γ) (Fin.last n)

/-- The convolution map `m : Gr ×̃ ⋯ ×̃ Gr → Gr`, `(Eᵢ, βᵢ) ↦ (Eₙ, β₁ ⋯ βₙ)`, valued in
`Gr(R) = G(F)/G(O)`: the class of `g`, where `β₁ ⋯ βₙ = g ∘ φ|_{D*}` for a trivialisation `φ` of
`Eₙ` over `D_R`. Changing `φ` changes `g` by `G(O)` on the right.
See more: zhu-intro-affine-grassmannians, (1.2.13).
Catalogue: rt-con-convolution-map-2. -/
def convolutionMap (a : ConvolutionGrassmannian.{v} k H n R) : AffineGrassmannian k H R :=
  QuotientGroup.mk
    (a.convolutionTriv /ₛ (a.E (Fin.last n)).restrict (Classical.arbitrary _))

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N]

/-- The points over `R` of a locally closed part of `Gr ×̃ ⋯ ×̃ Gr` with its reduced scheme
structure. The part is given by a condition `C` on the points over reduced `k`-algebras. A point
over `R` lies in it if, locally on `Spec R`, it is the base change of a point with `C` over a
reduced `k`-algebra `A` (namely the coordinate ring of an affine open of the part). For reduced `R`
and a condition `C` that is local and stable under base change these are the points with `C`; if `R`
has nilpotents, a condition at the points of `Spec R` would let in infinitesimal deformations.
See more: zhu-intro-affine-grassmannians, §2.1, p. 24. -/
def _root_.ComplementaryLemmas.ConvolutionGrassmannian.reducedPoints
    (C : ∀ (A : Type u₃) [CommRing A] [Algebra k A], Set (ConvolutionGrassmannian.{v} k H n A)) :
    Set (ConvolutionGrassmannian.{v} k H n R) :=
  {a | ∀ x : PrimeSpectrum R, ∃ f ∉ x.asIdeal, ∃ (A : Type u₃) (_ : CommRing A) (_ : Algebra k A)
    (_ : _root_.IsReduced A) (φ : A →ₐ[k] Localization.Away f), ∃ a' ∈ C A,
      Nonempty (a'.baseChange φ ≅ a.baseChange (IsScalarTower.toAlgHom k R (Localization.Away f)))}

/-- The twisted product `Gr_{≤μ₁} ×̃ ⋯ ×̃ Gr_{≤μₙ}` of Schubert varieties, for `G` split
reductive with base `b` and dominant coweights `μᵢ`: the part of `Gr ×̃ ⋯ ×̃ Gr` given by
`Inv(βᵢ) ≤ μᵢ`, with its reduced scheme structure (`reducedPoints`). Over a reduced `k`-algebra `A`
the condition is `Inv_x(βᵢ) ≤ μᵢ` at every `x ∈ Spec A`: `Inv_x(βᵢ)` is the double coset of `t^ν`
over the algebraic closure of `k(x)`, for some dominant `ν` with `μᵢ - ν` a sum of positive coroots.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered (before (2.1.17)).
Catalogue: rt-con-twisted-product-schubert-varieties. -/
def twistedSchubert (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base)
    (μ : Fin n → {ν : N // ∀ j, b.IsPos j → 0 ≤ G.rootDatum.toLinearMap (G.rootDatum.root j) ν}) :
    Set (ConvolutionGrassmannian.{v} k H n R) :=
  ComplementaryLemmas.ConvolutionGrassmannian.reducedPoints fun A _ _ =>
    {a | ∀ (i : Fin n) (x : PrimeSpectrum A), ∃ ν : N,
      (∀ j, b.IsPos j → 0 ≤ G.rootDatum.toLinearMap (G.rootDatum.root j) ν) ∧
      (μ i : N) - ν ∈ AddSubmonoid.closure (G.positiveCoroots b) ∧
      DiscTorsor.relativePositionAt (a.β i) x = DoubleCoset.mk _ _
        (LoopGroup.map k H (Algebra.ofId k (AlgebraicClosure x.asIdeal.ResidueField))
          (AffineGrassmannian.tPow k H ((G.cocharacter ν).comp G.torus)))}

/-- The twisted product `Gr_{μ•} = Gr_{μ₁} ×̃ ⋯ ×̃ Gr_{μₙ}` of Schubert cells, for `G` split
reductive with base `b` and dominant coweights `μᵢ`: the part of `Gr ×̃ ⋯ ×̃ Gr` given by
`Inv(βᵢ) = μᵢ`, with its reduced scheme structure (`reducedPoints`); it is smooth, and open in
`Gr_{≤μ•}` (`twistedSchubert`). Over a reduced `k`-algebra `A` the condition is `Inv_x(βᵢ) = μᵢ` at
every `x ∈ Spec A`, i.e. `Inv_x(βᵢ)` is the double coset of `t^{μᵢ}` over the algebraic closure of
`k(x)`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered (before (2.1.17)).
Catalogue: rt-con-twisted-product-schubert-varieties. -/
def twistedSchubertCell (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base)
    (μ : Fin n → {ν : N // ∀ j, b.IsPos j → 0 ≤ G.rootDatum.toLinearMap (G.rootDatum.root j) ν}) :
    Set (ConvolutionGrassmannian.{v} k H n R) :=
  ComplementaryLemmas.ConvolutionGrassmannian.reducedPoints fun A _ _ =>
    {a | ∀ (i : Fin n) (x : PrimeSpectrum A),
      DiscTorsor.relativePositionAt (a.β i) x = DoubleCoset.mk _ _
        (LoopGroup.map k H (Algebra.ofId k (AlgebraicClosure x.asIdeal.ResidueField))
          (AffineGrassmannian.tPow k H ((G.cocharacter (μ i : N)).comp G.torus)))}

/-- The convolution map `m : Gr_{≤μ•} → Gr_{≤|μ•|}`, `(Eᵢ, βᵢ) ↦ (Eₙ, β₁ ⋯ βₙ)`, on the twisted
product of Schubert varieties (`μᵢ` dominant). Its values lie in `Gr_{≤|μ•|}`, `|μ•| = Σ μᵢ`; that
is a catalogued result, so the codomain here is `Gr`.
See more: zhu-intro-affine-grassmannians, (2.1.17).
Catalogue: rt-con-convolution-map-affine-grassmannian. -/
def convolutionMapSchubert (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base)
    (μ : Fin n → {ν : N // ∀ j, b.IsPos j → 0 ≤ G.rootDatum.toLinearMap (G.rootDatum.root j) ν})
    (a : ConvolutionGrassmannian.{v} k H n R) (_ : a ∈ twistedSchubert G b μ) :
    AffineGrassmannian k H R :=
  a.convolutionMap

end ConvolutionGrassmannian

variable {X S : Scheme.{u}} (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]

/-- An isomorphism `P|_U ≅ Q|_U` of `𝒢`-torsors over an open `U ⊆ Y`: a map from `P|_U` to `Q`
over `Y` that is `𝒢`-equivariant (so an isomorphism onto `Q|_U`).
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
structure Scheme.Torsor.IsoOn {Y : Over X} (P Q : Scheme.Torsor 𝒢 Y) (U : Y.left.Opens) where
  /-- The map of total spaces `P|_U → Q`. -/
  toHom : (P.proj.left ⁻¹ᵁ U).toScheme ⟶ Q.tot.left
  toHom_proj : toHom ≫ Q.proj.left = (P.proj.left ⁻¹ᵁ U).ι ≫ P.proj.left
  equivariant : ∀ (W : Over X) (g : W ⟶ 𝒢) (q r : W.left ⟶ (P.proj.left ⁻¹ᵁ U).toScheme)
    (hq : (q ≫ (P.proj.left ⁻¹ᵁ U).ι) ≫ P.tot.hom = W.hom) (hq' : (q ≫ toHom) ≫ Q.tot.hom = W.hom),
    r ≫ (P.proj.left ⁻¹ᵁ U).ι = (CartesianMonoidalCategory.lift g
      (Over.homMk (q ≫ (P.proj.left ⁻¹ᵁ U).ι) hq) ≫ ModObj.smul (M := 𝒢) (X := P.tot)).left →
    r ≫ toHom = (CartesianMonoidalCategory.lift g (Over.homMk (q ≫ toHom) hq') ≫
      ModObj.smul (M := 𝒢) (X := Q.tot)).left

/-- The convolution Grassmannian `Gr_{G,φ} = Gr_{X^{J₁}} ×̃ ⋯ ×̃ Gr_{X^{Jₙ}}` over `X^J`, for
`φ : J → {1, …, n}`, `J` finite and `X → S` separated: points `(x, (Eᵢ, βᵢ))` over `T`,
`x ∈ X^J(T)`, `Eᵢ` a `𝒢`-torsor on `X_T` with `E₀` trivialised, and
`βᵢ : Eᵢ₋₁ ≅ Eᵢ` off the graphs of `x_{Jᵢ} = (x_j)_{φ j = i}`. `φ` need not be surjective.
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
structure BeilinsonDrinfeldGrassmannian.Convolution {J : Type*} [Finite J] [IsSeparated p] {n : ℕ}
    (φ : J → Fin n) where
  /-- The test scheme `T → S`. -/
  base : Over S
  /-- The points `x ∈ X^J(T)`. -/
  x : J → (base ⟶ Over.mk p)
  /-- The torsors `E₀, …, Eₙ` on `X_T`. -/
  E : Fin (n + 1) → Scheme.Torsor 𝒢 ((Over.pullback p).obj base)
  /-- The trivialisation of `E₀`. -/
  triv : Scheme.Torsor.Section 𝒢 (E 0) ⊤
  /-- `βᵢ₊₁ : Eᵢ ≅ Eᵢ₊₁` off the graphs of `x_{Jᵢ₊₁}`. -/
  β : ∀ i : Fin n, Scheme.Torsor.IsoOn 𝒢 (E i.castSucc) (E i.succ)
    (graphs p fun j : {j // φ j = i} => x j.1).compl

/-- A section of a `𝒢`-torsor `P` on `X_T` over the formal neighbourhood of `Γ_x`: sections
`V → P` over every affine `V → X_T` with image in `Γ_x`, natural in `V` (as `GlobalArcGroup.Arc`
for `𝒢` itself), i.e. a trivialisation of `P` there.
See more: mirkovic-vilonen-geometric-satake, §5, eqs. (5.2)-(5.4).
Catalogue: rt-con-twisted-product. -/
structure Scheme.Torsor.FormalSection {T : Over S} (P : Scheme.Torsor 𝒢 ((Over.pullback p).obj T))
    {I : Type*} (x : I → (T ⟶ Over.mk p)) where
  /-- The section over the formal neighbourhood. -/
  μ : ∀ (V : Scheme.{u}) [IsAffine V] (v : V ⟶ pullback T.hom p),
    Set.range v ⊆ (graphs p x : Set _) → (V ⟶ P.tot.left)
  μ_proj : ∀ (V : Scheme.{u}) [IsAffine V] v h, μ V v h ≫ P.proj.left = v
  μ_natural : ∀ (V W : Scheme.{u}) [IsAffine V] [IsAffine W] (w : W ⟶ V) v h h',
    μ W (w ≫ v) h' = w ≫ μ V v h

namespace BeilinsonDrinfeldGrassmannian

variable {p 𝒢} [IsSeparated p] {J : Type*} [Finite J] {n : ℕ} {φ : J → Fin n}

/-- The `i`-th torsor `(T, Eᵢ)` of a point of `Gr_{G,φ}`, as a point of `Bun_𝒢`.
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
abbrev Convolution.bun (a : Convolution p 𝒢 φ) (i : Fin (n + 1)) : Bun p 𝒢 := ⟨a.base, a.E i⟩

/-- The domain `Eᵢ₋₁|_{X_T − Γ_{x_{Jᵢ}}}` of `βᵢ`, an open of the total space of `Eᵢ₋₁`.
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
abbrev Convolution.domainβ (a : Convolution p 𝒢 φ) (i : Fin n) : (a.E i.castSucc).tot.left.Opens :=
  (a.E i.castSucc).proj.left ⁻¹ᵁ (graphs p fun j : {j // φ j = i} => a.x j.1).compl

/-- A morphism of `Gr_{G,φ}` over `f : T' → T`: `x' = x ∘ f`, and cartesian squares `E'ᵢ → Eᵢ`
of `Bun_𝒢` over `f` carrying the trivialisation of `E₀` and intertwining every `βᵢ` (on the
preimages of `X_T − Γ_{x_{Jᵢ}}`), as for `Gr_{𝒢,X^I}`.
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
@[ext]
structure Convolution.Hom (a b : Convolution p 𝒢 φ) where
  /-- The map `f : T' → T` of test schemes. -/
  base : a.base ⟶ b.base
  x_comp : ∀ j, base ≫ b.x j = a.x j
  /-- The cartesian squares `E'ᵢ → Eᵢ` over `f`. -/
  tors : ∀ i, a.bun i ⟶ b.bun i
  tors_base : ∀ i, Bun.Hom.base (tors i) = base
  triv_comp : Bun.Hom.Restricts (tors 0) a.triv b.triv
  β_comp : ∀ i, ∃ g : (a.domainβ i).toScheme ⟶ (b.domainβ i).toScheme,
    g ≫ (b.domainβ i).ι = (a.domainβ i).ι ≫ (Bun.Hom.tot (tors i.castSucc)).left ∧
      (a.β i).toHom ≫ (Bun.Hom.tot (tors i.succ)).left = g ≫ (b.β i).toHom

/-- The identity morphism of `(x, (Eᵢ, βᵢ))`.
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
def Convolution.Hom.id (a : Convolution p 𝒢 φ) : Convolution.Hom a a where
  base := 𝟙 a.base
  x_comp _ := Category.id_comp _
  tors i := 𝟙 (a.bun i)
  tors_base _ := rfl
  triv_comp := by
    refine ⟨𝟙 _, ?_, ?_⟩
    · show 𝟙 _ ≫ Scheme.Opens.ι ⊤ = Scheme.Opens.ι ⊤ ≫ ((Over.pullback p).map (𝟙 a.base)).left
      rw [(Over.pullback p).map_id, Over.id_left]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · show a.triv.toHom ≫ 𝟙 _ = _
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  β_comp i := ⟨𝟙 _, by
    show 𝟙 _ ≫ (a.domainβ i).ι = (a.domainβ i).ι ≫ 𝟙 _ ∧ (a.β i).toHom ≫ 𝟙 _ = 𝟙 _ ≫ _
    exact ⟨(Category.id_comp _).trans (Category.comp_id _).symm,
      (Category.comp_id _).trans (Category.id_comp _).symm⟩⟩

/-- The composite of morphisms of `Gr_{G,φ}`.
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
def Convolution.Hom.comp {a b c : Convolution p 𝒢 φ} (f : Convolution.Hom a b)
    (g : Convolution.Hom b c) : Convolution.Hom a c where
  base := f.base ≫ g.base
  x_comp j := by rw [Category.assoc, g.x_comp, f.x_comp]
  tors i := f.tors i ≫ g.tors i
  tors_base i := by
    show Bun.Hom.base (f.tors i) ≫ Bun.Hom.base (g.tors i) = _
    rw [f.tors_base, g.tors_base]
  triv_comp := by
    obtain ⟨s, hs, hs'⟩ := f.triv_comp
    obtain ⟨t, ht, ht'⟩ := g.triv_comp
    refine ⟨s ≫ t, ?_, ?_⟩
    · show (s ≫ t) ≫ Scheme.Opens.ι ⊤ = Scheme.Opens.ι ⊤ ≫
        ((Over.pullback p).map (Bun.Hom.base (f.tors 0) ≫ Bun.Hom.base (g.tors 0))).left
      rw [Category.assoc, ht, reassoc_of% hs, Functor.map_comp, Over.comp_left]
    · show a.triv.toHom ≫ (Bun.Hom.tot (f.tors 0) ≫ Bun.Hom.tot (g.tors 0)).left =
        (s ≫ t) ≫ c.triv.toHom
      rw [Over.comp_left, reassoc_of% hs', ht', Category.assoc]
  β_comp i := by
    obtain ⟨g₁, h₁, h₁'⟩ := f.β_comp i
    obtain ⟨g₂, h₂, h₂'⟩ := g.β_comp i
    refine ⟨g₁ ≫ g₂, ?_, ?_⟩
    · show (g₁ ≫ g₂) ≫ (c.domainβ i).ι = (a.domainβ i).ι ≫
        (Bun.Hom.tot (f.tors i.castSucc) ≫ Bun.Hom.tot (g.tors i.castSucc)).left
      rw [Over.comp_left, Category.assoc, h₂, reassoc_of% h₁]
    · show (a.β i).toHom ≫ (Bun.Hom.tot (f.tors i.succ) ≫ Bun.Hom.tot (g.tors i.succ)).left =
        (g₁ ≫ g₂) ≫ (c.β i).toHom
      rw [Over.comp_left, reassoc_of% h₁', h₂', Category.assoc]

/-- `Gr_{G,φ}` as a category (fibred in groupoids over `Sch/S`).
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
instance : Category (Convolution p 𝒢 φ) where
  Hom := Convolution.Hom
  id a := Convolution.Hom.id a
  comp f g := Convolution.Hom.comp f g
  id_comp f := Convolution.Hom.ext (Category.id_comp f.base)
    (funext fun i => Category.id_comp (f.tors i))
  comp_id f := Convolution.Hom.ext (Category.comp_id f.base)
    (funext fun i => Category.comp_id (f.tors i))
  assoc f g h := Convolution.Hom.ext (Category.assoc f.base g.base h.base)
    (funext fun i => Category.assoc (f.tors i) (g.tors i) (h.tors i))

/-- `X ×_S f : X_{T'} → X_T` maps `X_{T'} − Γ_{x'}` into `X_T − Γ_x`, for a morphism of `Gr_{G,φ}`
over `f` (each `βᵢ` is carried along `f`, and the torsors are surjective over `X_{T'}`).
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
def Convolution.Hom.complMap {a b : Convolution p 𝒢 φ} (f : Convolution.Hom a b) :
    Scheme.Opens.toScheme (graphs p a.x).compl ⟶ Scheme.Opens.toScheme (graphs p b.x).compl :=
  IsOpenImmersion.lift (Scheme.Opens.ι (graphs p b.x).compl)
    (Scheme.Opens.ι (graphs p a.x).compl ≫ ((Over.pullback p).map f.base).left) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      have hsub : ∀ (c : Convolution p 𝒢 φ) (i : Fin n),
          SetLike.coe (graphs p fun j : {j // φ j = i} => c.x j.1) ⊆ SetLike.coe (graphs p c.x) :=
        fun _ _ => by
        exact closure_mono (Set.iUnion_subset fun j => Set.subset_iUnion_of_subset _ subset_rfl)
      have hcl : SetLike.coe (graphs p b.x) ⊆
          ⋃ i : Fin n, SetLike.coe (graphs p fun j : {j // φ j = i} => b.x j.1) := by
        refine closure_minimal (Set.iUnion_subset fun j => ?_)
          (isClosed_iUnion_of_finite fun i => (graphs p _).isClosed)
        refine Set.Subset.trans ?_ (Set.subset_iUnion_of_subset (φ j) subset_rfl)
        refine Set.Subset.trans ?_ subset_closure
        exact Set.subset_iUnion_of_subset (⟨j, rfl⟩ : {j' // φ j' = φ j}) subset_rfl
      intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcl hz)
      obtain ⟨e, he⟩ := (a.E i.castSucc).surjective.surj z.1
      have hea : e ∈ a.domainβ i := by
        show (a.E i.castSucc).proj.left e ∉ _
        rw [he]
        exact fun h => z.2 (hsub a i h)
      obtain ⟨g, hg, -⟩ := f.β_comp i
      have hb := (g ⟨e, hea⟩).2
      have h1 := congrArg (fun h => h ⟨e, hea⟩) hg
      have h2 := congrArg (fun h => h.left e) (f.tors i.castSucc).isPullback.w
      have h1' : (g ⟨e, hea⟩).1 = (f.tors i.castSucc).tot.left e := h1
      simp only [Scheme.Hom.comp_apply] at hi
      simp only [Over.comp_left, Scheme.Hom.comp_apply, he, f.tors_base] at h2
      change (b.E i.castSucc).proj.left (g ⟨e, hea⟩).1 ∉ _ at hb
      rw [h1', h2] at hb
      exact hb hi)

/-- The trivialisation of `E₀` carried along `β₁, …, βᵢ` off all the graphs `Γ_x`: a section of
`Eᵢ` over `X_T − Γ_x`.
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
def Convolution.sectionAt (a : Convolution p 𝒢 φ) (i : Fin (n + 1)) :
    Scheme.Torsor.Section 𝒢 (a.E i) (graphs p a.x).compl :=
  Fin.induction (motive := fun i => Scheme.Torsor.Section 𝒢 (a.E i) (graphs p a.x).compl)
    ⟨Scheme.homOfLE _ le_top ≫ a.triv.toHom, by
      simp only [Category.assoc, a.triv.toHom_proj, Scheme.homOfLE_ι]⟩
    (fun i s => ⟨IsOpenImmersion.lift _ s.toHom (by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨z, rfl⟩
        rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, s.toHom_proj]
        intro hz
        exact z.2 (closure_mono (by exact Set.iUnion_subset fun j =>
          Set.subset_iUnion_of_subset _ subset_rfl) hz)) ≫ (a.β i).toHom, by
      rw [Category.assoc, (a.β i).toHom_proj, IsOpenImmersion.lift_fac_assoc, s.toHom_proj]⟩)
    i

/-- The convolution map `m_φ : Gr_{G,φ} → Gr_{X^J}`, `(x, (Eᵢ, βᵢ)) ↦ (x, Eₙ, β₁ ⋯ βₙ)`: the
trivialisation of `E₀`, carried along `β₁, …, βₙ` off all the graphs `Γ_x`.
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
def Convolution.convolutionMap (a : Convolution p 𝒢 φ) : BeilinsonDrinfeldGrassmannian p 𝒢 J where
  base := a.base
  torsor := a.E (Fin.last n)
  x := a.x
  triv := a.sectionAt (Fin.last n)

/-- The convolution map `m_φ` as a functor `Gr_{G,φ} ⥤ Gr_{𝒢,X^J}`: a morphism of `Gr_{G,φ}` over
`f : T' → T` goes to its square `E'ₙ → Eₙ`, which carries `β'₁ ⋯ β'ₙ` to `β₁ ⋯ βₙ`.
See more: zhu-intro-affine-grassmannians, §3.1, p. 43, prose.
Catalogue: rt-con-convolution-map. -/
def Convolution.convolutionFunctor : Convolution p 𝒢 φ ⥤ BeilinsonDrinfeldGrassmannian p 𝒢 J where
  obj a := a.convolutionMap
  map {a b} (f : Convolution.Hom a b) :=
    { toHom := f.tors _
      x_comp := fun j => by rw [f.tors_base]; exact f.x_comp j
      triv_comp := by
        have hfac : f.complMap ≫ Scheme.Opens.ι (graphs p b.x).compl =
            Scheme.Opens.ι (graphs p a.x).compl ≫ ((Over.pullback p).map f.base).left :=
          IsOpenImmersion.lift_fac _ _ _
        have key : ∀ i, Bun.Hom.Restricts (f.tors i) (a.sectionAt i)
            (b.sectionAt i) := by
          intro i
          induction i using Fin.induction with
          | zero =>
            obtain ⟨g₀, h₀, h₀'⟩ := f.triv_comp
            refine ⟨f.complMap, by rw [Convolution.Hom.tors_base]; exact hfac, ?_⟩
            simp only [Convolution.sectionAt, Fin.induction_zero]
            rw [Category.assoc, h₀', ← Category.assoc, ← Category.assoc]
            congr 1
            rw [← cancel_mono (Scheme.Opens.ι ⊤), Category.assoc, Category.assoc, h₀,
              Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι, Convolution.Hom.tors_base]
            exact hfac.symm
          | succ i ih =>
            obtain ⟨g', hg', hg''⟩ := ih
            obtain ⟨g₂, h₂, h₂'⟩ := f.β_comp i
            refine ⟨f.complMap, by rw [Convolution.Hom.tors_base]; exact hfac, ?_⟩
            have eg : g' = f.complMap := by
              rw [← cancel_mono (Scheme.Opens.ι (graphs p b.x).compl), hg', hfac,
                Convolution.Hom.tors_base]
            subst eg
            simp only [Convolution.sectionAt, Fin.induction_succ] at hg'' ⊢
            rw [Category.assoc, h₂', ← Category.assoc, ← Category.assoc]
            congr 1
            rw [← cancel_mono (b.domainβ i).ι, Category.assoc, h₂,
              IsOpenImmersion.lift_fac_assoc, hg'', Category.assoc,
              IsOpenImmersion.lift_fac]
        exact key _ }
  map_id _ := BeilinsonDrinfeldGrassmannian.Hom.ext rfl
  map_comp _ _ := BeilinsonDrinfeldGrassmannian.Hom.ext rfl

/-- MV's twisted product `Gr_X ×̃ Gr_X → X²`: `Gr_{G,φ}` for `φ = id` on `J = {1, 2}`. A point is
`(x₁, x₂; E₀ = E⁰; F₁ ≅ E⁰ off x₁; η : F₁ ≅ F off x₂)`, that is MV's `(F₁, ν₁; F, η)`. MV's
`m : Gr_X ×̃ Gr_X → Gr_{X²}`, `(F₁, ν₁; F, η) ↦ (F, η ∘ ν₁)`, is `Convolution.convolutionMap`.
See more: mirkovic-vilonen-geometric-satake, §5, eqs. (5.2)-(5.4).
Catalogue: rt-con-twisted-product. -/
abbrev TwistedProduct (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢] [IsSeparated p] :=
  Convolution p 𝒢 (id : Fin 2 → Fin 2)

variable (p 𝒢) in
/-- MV's `Gr_X ×^ Gr_X` over `X²`: points `(F₁, ν₁, µ₁; F₂, ν₂)` over `T`, `(x₁, F₁, ν₁)` and
`(x₂, F₂, ν₂)` points of `Gr_X` over the same `T`, and `µ₁` a trivialisation of `F₁` on the formal
neighbourhood of `x₂` (`Scheme.Torsor.FormalSection`).
See more: mirkovic-vilonen-geometric-satake, §5, eqs. (5.2)-(5.4).
Catalogue: rt-con-twisted-product. -/
structure FramedProduct where
  /-- The test scheme `T → S`. -/
  base : Over S
  /-- The points `x₁, x₂ ∈ X(T)` (indexed `0, 1`). -/
  x : Fin 2 → (base ⟶ Over.mk p)
  /-- The torsors `F₁, F₂` on `X_T`. -/
  F : Fin 2 → Scheme.Torsor 𝒢 ((Over.pullback p).obj base)
  /-- `νᵢ`: a trivialisation of `Fᵢ` off the graph of `xᵢ`. -/
  ν : ∀ i, Scheme.Torsor.Section 𝒢 (F i) (graphs p fun _ : Unit => x i).compl
  /-- `µ₁`: a trivialisation of `F₁` on the formal neighbourhood of `x₂`. -/
  μ : Scheme.Torsor.FormalSection p 𝒢 (F 0) (fun _ : Unit => x 1)

/-- MV's `p : Gr_X ×^ Gr_X → Gr_X × Gr_X`, forgetting `µ₁`: the pair `(x₁, F₁, ν₁)`, `(x₂, F₂, ν₂)`
of points of `Gr_X` over the same `T`.
See more: mirkovic-vilonen-geometric-satake, §5, eqs. (5.2)-(5.4).
Catalogue: rt-con-twisted-product. -/
def FramedProduct.forget (a : FramedProduct p 𝒢) :
    BeilinsonDrinfeldGrassmannian p 𝒢 Unit × BeilinsonDrinfeldGrassmannian p 𝒢 Unit :=
  (⟨⟨a.base, a.F 0⟩, fun _ => a.x 0, a.ν 0⟩, ⟨⟨a.base, a.F 1⟩, fun _ => a.x 1, a.ν 1⟩)

end BeilinsonDrinfeldGrassmannian

end AlgebraicGeometry
