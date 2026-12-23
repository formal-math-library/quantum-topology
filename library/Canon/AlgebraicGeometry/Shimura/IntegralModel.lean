import Canon.AlgebraicGeometry.Shimura.Datum
import Canon.AlgebraicGeometry.Group.Linear.Reductive
import Canon.NumberTheory.ClassFieldTheory.Reciprocity
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Homeomorph.Defs

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

local notation "pb[" f "]" => Over.pullback (Spec.map (CommRingCat.ofHom f))
local notation "κ̄[" O "]" => AlgebraicClosure (IsLocalRing.ResidueField O)

namespace AlgebraicGroup

/-- Restriction of scalars `CommAlgCat F ⥤ CommAlgCat O` along `O → F`. Auxiliary.
See more: Milne, *Introduction to Shimura Varieties*, Definition 16.1, p. 142.
Catalogue: nt-def-hyperspecial-subgroup. -/
def restrictAlgebras (O F : Type u) [CommRing O] [CommRing F] [Algebra O F] :
    CommAlgCat.{u} F ⥤ CommAlgCat.{u} O where
  obj A := letI := Algebra.compHom A (algebraMap O F); CommAlgCat.of O A
  map {A B} f := letI := Algebra.compHom A (algebraMap O F)
    letI := Algebra.compHom B (algebraMap O F)
    CommAlgCat.ofHom { toRingHom := f.hom.toRingHom, commutes' := fun r => f.hom.commutes _ }

variable (O : Type u) {F : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F]

variable {O} {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}

end AlgebraicGroup

namespace ShimuraDatum

open IsDedekindDomain

local notation "𝔸f" => CommAlgCat.of ℚ (FiniteAdeleRing ℤ ℚ)

variable {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}

set_option hygiene false in
local notation "Level[" v ", " Kp "]" => {K : Subgroup (G.obj 𝔸f) // IsLevelAt v Kp K}

/-- The `w`-component `G(𝔸_f) → G(ℚ_w)` of the projection `𝔸_f → ℚ_w`. Auxiliary.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 369.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 367.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
def localComponent (w : HeightOneSpectrum ℤ) : G.obj 𝔸f →* G.obj (.of ℚ (w.adicCompletion ℚ)) :=
  (G.map (CommAlgCat.ofHom (show FiniteAdeleRing ℤ ℚ →+* w.adicCompletion ℚ from
    RestrictedProduct.evalRingHom _ w).toRatAlgHom)).hom

/-- The identity of `ℚ_w` as a `ℚ`-algebra map, from `ℚ_w` with the structure of
`restrictAlgebras ℚ ℚ_w` (through `ℚ → ℚ_w`) to `ℚ_w` with Mathlib's (not identified at instance
transparency). Auxiliary.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 369.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 367.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
def restrictAdicCompletionHom (w : HeightOneSpectrum ℤ) :
    (AlgebraicGroup.restrictAlgebras ℚ (w.adicCompletion ℚ)).obj (.of _ (w.adicCompletion ℚ)) ⟶
      CommAlgCat.of ℚ (w.adicCompletion ℚ) :=
  @CommAlgCat.ofHom ℚ _ (w.adicCompletion ℚ) (w.adicCompletion ℚ) _
    (Algebra.compHom (w.adicCompletion ℚ) (algebraMap ℚ (w.adicCompletion ℚ))) _ _
    (@AlgHom.mk ℚ _ _ _ _ _
      (Algebra.compHom (w.adicCompletion ℚ) (algebraMap ℚ (w.adicCompletion ℚ))) _
      (RingHom.id _) fun _ => rfl)

variable (v : HeightOneSpectrum ℤ) (Kp : Subgroup (G.obj (.of ℚ (v.adicCompletion ℚ))))

variable [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The topology of `G(𝔸_f)`: `G(𝔸_f) = Hom_ℚ(ℚ[G], 𝔸_f) ⊆ 𝔸_f^{ℚ[G]}`, product topology.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 369.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 367.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
@[instance_reducible]
def adelicTopology : TopologicalSpace (G.obj 𝔸f) :=
  .induced (fun g (a : (G ⋙ forget GrpCat).coreprX) => (show FiniteAdeleRing ℤ ℚ from
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom a)) inferInstance

attribute [local instance] adelicTopology

/-- `K ⊆ G(𝔸_f)` is a level `K^p K_p`: `K` is compact open, `K ↠ K_p`, and `g ∈ K` if `g_p ∈ K_p`
and `g_ℓ = 1`, `ℓ ≠ p`.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 369.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 367.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
def IsLevelAt (K : Subgroup (G.obj 𝔸f)) : Prop :=
  K.map (localComponent v) = Kp ∧
    (∀ g, localComponent v g ∈ Kp → (∀ w ≠ v, localComponent w g = 1) → g ∈ K) ∧
    IsOpen (K : Set (G.obj 𝔸f)) ∧ IsCompact (K : Set (G.obj 𝔸f))

variable (X : Type) [MulAction (G.obj (.of ℚ ℚ)) X]

/-- The system `Sh^p(G,X)(ℂ) = (G(ℚ)\X × G(𝔸_f)/K^p K_p)_{K^p}`, `[x, a]_K ↦ [x, a]_{K'}`, `K ⊆ K'`.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 369.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 367.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
def tower : Level[v, Kp] ⥤ Type where
  obj K := ComplexPoints G X K.1
  map {K K'} h := TypeCat.ofHom (heckeMap 1 fun k hk => by
    simpa only [inv_one, one_mul, mul_one] using (leOfHom h : K.1 ≤ K'.1) hk)
  map_id K := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨p⟩ := x; exact congrArg (Quot.mk _) (Prod.ext rfl (mul_one _))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨p⟩ := x; exact congrArg (Quot.mk _) (Prod.ext rfl (mul_one _).symm)

variable [TopologicalSpace X]

/-- The topology of `G(ℚ)\X × G(𝔸_f)/K`: the quotient topology of `X × G(𝔸_f)`.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 369.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 367.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
@[instance_reducible]
def complexPointsTopology (K : Subgroup (G.obj 𝔸f)) : TopologicalSpace (ComplexPoints G X K) := by
  unfold ComplexPoints; exact inferInstance

omit [(G ⋙ forget GrpCat).IsCorepresentable] in
/-- The analytic topology on `Y(ℂ) = Hom(Spec ℂ, Y)`: the coarsest in which, for each open `U ⊆ Y`
and `f ∈ Γ(Y, U)`, the points in `U` form an open set on which `y ↦ f(y)` is continuous.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 369.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 367.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
@[instance_reducible]
def analyticTopology (Y : Scheme.{0}) : TopologicalSpace (Spec (.of ℂ) ⟶ Y) :=
  .generateFrom {s | ∃ (U : Y.Opens) (f : Γ(Y, U)) (V : Set ℂ), IsOpen V ∧
    s = {y | ∃ hy : (Scheme.SpecToEquivOfField ℂ Y y).1 ∈ U,
      (Scheme.SpecToEquivOfField ℂ Y y).2.hom ((Y.evaluation U _ hy).hom f) ∈ V}}

/-- A model over `E ⊆ ℂ` of `Sh^p(G,X)` (rung 4): reduced separated `E`-schemes `Sh_K` of finite
type (varieties; reduced is geometrically reduced since `char E = 0`), Hecke morphisms `T(γ)` for
`γ_p = 1`, `γ⁻¹Kγ ⊆ K'`, with `T(1) = id` and `T(γ')T(γ) = T(γγ')`, and a homeomorphism
`Sh_K(ℂ) ≃ G(ℚ)\X × G(𝔸_f)/K` (analytic topology) carrying `T(γ)` to `heckeMap γ`.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 369.
See more: Clay Math. Proc. 4 (Milne), §16, unnumbered, p. 367.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
structure TowerModel (E : Type) [Field E] (σ : E →+* ℂ) where
  /-- The `E`-scheme `Sh_K`. -/ sch : Level[v, Kp] → Over (Spec (.of E))
  /-- `Sh_K` is locally of finite type over `E`. -/
  locallyOfFiniteType : ∀ K, LocallyOfFiniteType (sch K).hom
  /-- `Sh_K` is quasi-compact over `E`. -/ quasiCompact : ∀ K, QuasiCompact (sch K).hom
  /-- `Sh_K` is separated over `E`. -/ isSeparated : ∀ K, IsSeparated (sch K).hom
  /-- `Sh_K` is reduced. -/ isReduced : ∀ K, IsReduced (sch K).left
  /-- The Hecke morphism `T(γ) : Sh_K → Sh_{K'}`. -/
  hecke : ∀ γ, localComponent v γ = 1 → ∀ K K' : Level[v, Kp], (∀ k ∈ K.1, γ⁻¹ * k * γ ∈ K'.1) →
    (sch K ⟶ sch K')
  /-- `T(1) : Sh_K → Sh_K` is the identity. -/
  hecke_one : ∀ K h, hecke 1 (map_one _) K K h = 𝟙 _
  /-- `T(γ')T(γ) = T(γγ')`: `G(𝔸_f^p)` acts on the system. -/
  hecke_comp : ∀ γ hγ γ' hγ' K K' K'' h h' hγγ' h'',
    hecke γ hγ K K' h ≫ hecke γ' hγ' K' K'' h' = hecke (γ * γ') hγγ' K K'' h''
  /-- `Sh_K(ℂ) ≃ G(ℚ)\X × G(𝔸_f)/K`. -/
  points : ∀ K, (Over.mk (Spec.map (CommRingCat.ofHom σ)) ⟶ sch K) ≃ ComplexPoints G X K.1
  /-- `T(γ)` on `ℂ`-points is `heckeMap γ`. -/
  points_hecke : ∀ γ hγ K K' h x, points K' (x ≫ hecke γ hγ K K' h) = heckeMap γ h (points K x)
  /-- `Sh_K(ℂ) ≃ G(ℚ)\X × G(𝔸_f)/K` is a homeomorphism (analytic and quotient topologies). -/
  isHomeomorph_points : ∀ K, @IsHomeomorph _ _
    (.induced (fun x => (x.left : Spec (.of ℂ) ⟶ (sch K).left)) (analyticTopology _))
    (complexPointsTopology X K.1) (points K)

variable {v Kp X} {E : Type} [Field E] {σ : E →+* ℂ}

open NumberField TensorProduct

/-- The action of `τ ∈ Aut(ℂ)` fixing `σ(E)` on `Sh_K(ℂ) = Hom_E(Spec ℂ, Sh_K)`: `P ↦ P ∘ Spec τ`
(on coordinates, `τ` applied to the coordinates of `P`).
See more: Clay Math. Proc. 4 (Milne), Definition 12.10, p. 346.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
def TowerModel.galoisAct (M : TowerModel v Kp X E σ) (K : Level[v, Kp]) (τ : ℂ ≃+* ℂ)
    (hτ : ∀ e, τ (σ e) = σ e) (P : Over.mk (Spec.map (CommRingCat.ofHom σ)) ⟶ M.sch K) :
    Over.mk (Spec.map (CommRingCat.ofHom σ)) ⟶ M.sch K :=
  Over.homMk (Spec.map (CommRingCat.ofHom (τ : ℂ →+* ℂ)) ≫ P.left) (by
    rw [Category.assoc, Over.w P]
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom σ) = Spec.map (CommRingCat.ofHom σ)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext hτ))

/-- The projection `𝔸_ℚ = ℝ × 𝔸_f → 𝔸_f` onto the finite adèles.
See more: Clay Math. Proc. 4 (Milne), Definition 12.10, p. 346.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
def finiteAdeleProj : CommAlgCat.of ℚ (AdeleRing ℤ ℚ) ⟶ 𝔸f :=
  CommAlgCat.ofHom (show AdeleRing ℤ ℚ →+* FiniteAdeleRing ℤ ℚ from RingHom.snd _ _).toRatAlgHom

/-- `M` is canonical (Milne's reciprocity law at special points), for `x ↦ h_x : X → DeligneHom G`:
for a special pair `ι : T ↪ G` of `h_x`, `μ_x : ℂˣ → T(ℂ)` with `ι ∘ μ_x = h_{x,ℂ}(·, 1)`, a number
field `E' ⊆ ℂ` containing `σ(E)` over which `μ_x` has a reciprocity map `r = r(T, μ_x)`, an
embedding `E'^al → ℂ` over `E'`, `τ ∈ Aut(ℂ/E')` and `s ∈ 𝔸_{E'}^×` with `τ = art_{E'}(s)` on
`E'^ab`: `τ [x, a]_K = [x, r_f(s) a]_K` on `Sh_K(ℂ)`. The law at the reflex field `E(x)` is the law
at every such `E'`. `art` is Langlands' `art_{E'}`; `adeleEquiv` identifies `𝔸_{E'}` with
`E' ⊗_ℚ 𝔸_ℚ` (not in Mathlib).
See more: Clay Math. Proc. 4 (Milne), Definition 12.10, p. 346.
See more: Milne, *Introduction to Shimura Varieties*, p. 142, prose.
Catalogue: nt-con-shimura-variety-tower-sh-p-g-x-with-fixed-hyperspecial-level. -/
def TowerModel.IsCanonical (M : TowerModel v Kp X E σ) (hX : X → DeligneHom G)
    (art : ∀ (E' : Subfield ℂ) [NumberField E'], ArtinReciprocityMap E')
    (adeleEquiv : ∀ (E' : Subfield ℂ) [NumberField E'],
      E' ⊗[ℚ] AdeleRing ℤ ℚ ≃ₐ[E'] AdeleRing (𝓞 E') E') : Prop :=
  ∀ (x : X) (T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}) (ι : T ⋙ forget₂ CommGrpCat GrpCat ⟶ G),
    IsSpecialPair ι (hX x) → ∀ μ : ℂˣ →* T.obj (.of ℚ ℂ),
    (∀ z, (ι.app (.of ℚ ℂ)).hom (μ z) = (hX x).complex (z, 1)) →
    ∀ (E' : Subfield ℂ) [NumberField E'] (hE : ∀ e, σ e ∈ E') (r : ReciprocityHom E' μ)
      (c : AlgebraicClosure E' →ₐ[E'] ℂ) (τ : ℂ ≃ₐ[E'] ℂ) (s : (AdeleRing (𝓞 E') E')ˣ),
    (∀ y : maximalAbelianExtension E' (AlgebraicClosure E'),
      τ (c y) = c ((art E').art s y : AlgebraicClosure E')) →
    ∀ K a P, M.points K P = Quot.mk _ (x, a) →
      M.points K (M.galoisAct K τ.toRingEquiv (fun e => τ.commutes ⟨σ e, hE e⟩) P) =
        Quot.mk _ (x, (ι.app 𝔸f).hom ((T.map finiteAdeleProj).hom
          (r.adelic (Units.map (adeleEquiv E').symm.toMonoidHom s))) * a)

variable [NumberField E] {hX : X → DeligneHom G}
  {art : ∀ (E' : Subfield ℂ) [NumberField E'], ArtinReciprocityMap E'}
  {adeleEquiv : ∀ (E' : Subfield ℂ) [NumberField E'],
    E' ⊗[ℚ] AdeleRing ℤ ℚ ≃ₐ[E'] AdeleRing (𝓞 E') E'}

set_option hygiene false in
local notation "𝒪𝔭" => HeightOneSpectrum.adicCompletionIntegers E 𝔭

set_option hygiene false in
local notation "E𝔭" => HeightOneSpectrum.adicCompletion E 𝔭

/-- Good reduction data of a canonical model `M` (`hM`) at a prime `𝔭` of `E` over `p`
(`O = Ô_𝔭`, `F = E_𝔭`): flat separated `O`-schemes `S_K` of finite type with an action `T(γ)` of
`G(𝔸_f^p)` (`T(1) = id`, `T(γ')T(γ) = T(γγ')`), `S_K ⊗ F ≅ Sh_K ⊗ F` compatibly with Hecke maps,
and below every compact open level a level under which the special fibres are smooth and the
transitions finite étale. The reduction condition is imposed at every level: the special fibre
`S_K ⊗ κ(𝔭)` is reduced (geometrically, as `κ(𝔭)` is perfect), and every connected component of
`S_K` meets it (so `S_K ⊗ F` alone, with empty reduction, is not a model).
See more: Milne, *Introduction to Shimura Varieties*, Remark 16.5(a), p. 143.
See more: Clay Math. Proc. 4 (Milne), Remark 16.5(a), p. 368.
Catalogue: nt-def-good-reduction-of-a-shimura-variety-at-a-prime-of-the-reflex. -/
structure GoodReductionModel (M : TowerModel v Kp X E σ) (_hM : M.IsCanonical hX art adeleEquiv)
    (𝔭 : HeightOneSpectrum (𝓞 E))
    (h𝔭 : 𝔭.asIdeal.comap (algebraMap ℤ (𝓞 E)) = v.asIdeal) where
  /-- The `O`-scheme `S_K`. -/ sch : Level[v, Kp] → Over (Spec (.of 𝒪𝔭))
  /-- `S_K` is flat over `O`. -/ flat : ∀ K, Flat (sch K).hom
  /-- `S_K` is locally of finite type over `O`. -/
  locallyOfFiniteType : ∀ K, LocallyOfFiniteType (sch K).hom
  /-- `S_K` is quasi-compact over `O`. -/ quasiCompact : ∀ K, QuasiCompact (sch K).hom
  /-- `S_K` is separated over `O`. -/ isSeparated : ∀ K, IsSeparated (sch K).hom
  /-- Every connected component of `S_K` meets the special fibre (nonempty reduction). -/
  meets_special : ∀ K (x : (sch K).left), ∃ y ∈ connectedComponent x,
    (sch K).hom y = IsLocalRing.closedPoint 𝒪𝔭
  /-- The special fibre `S_K ⊗ κ(𝔭)` is reduced at every level (the reduction mod `𝔭` is a system of
  varieties). `κ(𝔭)` is finite, hence perfect, so reduced is geometrically reduced. -/
  isReduced_special : ∀ K, IsReduced ((pb[IsLocalRing.residue 𝒪𝔭]).obj (sch K)).left
  /-- The Hecke morphisms `S_K → S_{K'}`. -/
  hecke : ∀ γ, localComponent v γ = 1 → ∀ K K' : Level[v, Kp], (∀ k ∈ K.1, γ⁻¹ * k * γ ∈ K'.1) →
    (sch K ⟶ sch K')
  /-- `T(1) : S_K → S_K` is the identity. -/
  hecke_one : ∀ K h, hecke 1 (map_one _) K K h = 𝟙 _
  /-- `T(γ')T(γ) = T(γγ')`: `G(𝔸_f^p)` acts on `S^p`. -/
  hecke_comp : ∀ γ hγ γ' hγ' K K' K'' h h' hγγ' h'',
    hecke γ hγ K K' h ≫ hecke γ' hγ' K' K'' h' = hecke (γ * γ') hγγ' K K'' h''
  /-- `S_K ⊗ F ≅ Sh_K ⊗ F`. -/
  generic : ∀ K, (pb[algebraMap 𝒪𝔭 E𝔭]).obj (sch K) ≅ (pb[algebraMap E E𝔭]).obj (M.sch K)
  /-- The Hecke morphisms of `S` extend those of `Sh`. -/
  generic_hecke : ∀ γ hγ K K' h, (pb[algebraMap 𝒪𝔭 E𝔭]).map (hecke γ hγ K K' h) ≫
    (generic K').hom = (generic K).hom ≫ (pb[algebraMap E E𝔭]).map (M.hecke γ hγ K K' h)
  /-- Below each compact open level `K₁` a level `K₀` under which the special fibres are smooth and
  the transitions `S_K → S_{K'}` finite étale. -/
  small : ∀ K₁ : Level[v, Kp], ∃ K₀ ≤ K₁, ∀ K K' (h : K ≤ K'), K' ≤ K₀ →
    Smooth ((pb[IsLocalRing.residue 𝒪𝔭]).obj (sch K)).hom ∧
    (@IsFinite ⊓ @Etale) ((pb[IsLocalRing.residue 𝒪𝔭]).map (hecke 1 (map_one _) K K' fun k hk => by
      simpa only [inv_one, one_mul, mul_one] using h hk)).left

variable (M : TowerModel v Kp X E σ) (hM : M.IsCanonical hX art adeleEquiv)
  (𝔭 : HeightOneSpectrum (𝓞 E)) (h𝔭 : 𝔭.asIdeal.comap (algebraMap ℤ (𝓞 E)) = v.asIdeal)

/-- `Sh^p(G,X)` (its canonical model `M`) has good reduction at `𝔭 | p`: a good-reduction model
over `O = Ô_𝔭` exists.
See more: Milne, *Introduction to Shimura Varieties*, Remark 16.5(a), p. 143.
See more: Clay Math. Proc. 4 (Milne), Remark 16.5(a), p. 368.
Catalogue: nt-def-good-reduction-of-a-shimura-variety-at-a-prime-of-the-reflex. -/
def HasGoodReduction : Prop := Nonempty (GoodReductionModel M hM 𝔭 h𝔭)

variable {M hM 𝔭 h𝔭}

/-- The map (69) `Hom_O(T, lim S_K) → Hom_F(T_F, lim Sh_K ⊗ F)` on compatible families, `f ↦ f_F`.
See more: Milne, *Introduction to Shimura Varieties*, Remark 16.5(b), p. 143.
See more: Clay Math. Proc. 4 (Milne), Remark 16.5(b), p. 368.
Catalogue: nt-def-canonical-good-reduction-of-a-shimura-variety. -/
def GoodReductionModel.extend (S : GoodReductionModel M hM 𝔭 h𝔭) (T : Over (Spec (.of 𝒪𝔭))) :
    {f : ∀ K, T ⟶ S.sch K // ∀ K K' (h : K ≤ K'),
      f K ≫ S.hecke 1 (map_one _) K K' (fun k hk => by
        simpa only [inv_one, one_mul, mul_one] using h hk) = f K'} →
    {g : ∀ K, (pb[algebraMap 𝒪𝔭 E𝔭]).obj T ⟶ (pb[algebraMap E E𝔭]).obj (M.sch K) // ∀ K K'
      (h : K ≤ K'), g K ≫ (pb[algebraMap E E𝔭]).map
        (M.hecke 1 (map_one _) K K' fun k hk => by
          simpa only [inv_one, one_mul, mul_one] using h hk) = g K'} :=
  fun f => ⟨fun K => (pb[algebraMap 𝒪𝔭 E𝔭]).map (f.1 K) ≫ (S.generic K).hom, fun K K' h => by
    rw [Category.assoc, ← S.generic_hecke, ← Functor.map_comp_assoc, f.2 K K' h]⟩

/-- Canonical good reduction: (69) is bijective for every formally smooth `Ô_𝔭`-scheme `T`.
See more: Milne, *Introduction to Shimura Varieties*, Remark 16.5(b), p. 143.
See more: Clay Math. Proc. 4 (Milne), Remark 16.5(b), p. 368.
Catalogue: nt-def-canonical-good-reduction-of-a-shimura-variety. -/
def GoodReductionModel.IsCanonical (S : GoodReductionModel M hM 𝔭 h𝔭) : Prop :=
  ∀ T : Over (Spec (.of 𝒪𝔭)), affineLocally @RingHom.FormallySmooth T.hom →
    Function.Bijective (S.extend T)

variable (M hM 𝔭 h𝔭) in
/-- `Sh^p(G,X)` has canonical good reduction at `𝔭`: some good-reduction model is canonical.
See more: Milne, *Introduction to Shimura Varieties*, Remark 16.5(b), p. 143.
See more: Clay Math. Proc. 4 (Milne), Remark 16.5(b), p. 368.
Catalogue: nt-def-canonical-good-reduction-of-a-shimura-variety. -/
def HasCanonicalGoodReduction : Prop := ∃ S : GoodReductionModel M hM 𝔭 h𝔭, S.IsCanonical

end ShimuraDatum
