import Canon.AlgebraicTopology.OrthogonalSpace.GlobalModel

universe u

open CategoryTheory Limits
open scoped Matrix
open GSpaceCat (fixedPoints)

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ
local notation "ℒ(" n ", " k ")" => (⟨n⟩ : CoordLinearIsometryCat) ⟶ ⟨k⟩
noncomputable section

/-- `[A, X]^G`: `G`-maps `A → X` modulo `G`-homotopy (homotopy through `G`-maps), functorial in
`X` by postcomposition.
See more: Schwede, Global homotopy theory, Definition 1.5.1.
Catalogue: ht-def-set-of-equivariant-homotopy-classes-of-maps. -/
def GSpaceCat.homotopyClasses {G : Type} [Monoid G] [TopologicalSpace G] (A : GSpaceCat.{u} G) :
    GSpaceCat.{u} G ⥤ Type u where
  obj X := Quot fun f f' : A ⟶ X => ContinuousMap.HomotopicWith f.hom.hom.hom f'.hom.hom.hom
    fun h => ∀ g a, h ((A.obj.ρ g).hom a) = (X.obj.ρ g).hom (h a)
  map {X X'} φ := TypeCat.ofHom <| Quot.lift (fun f => Quot.mk _ (f ≫ φ)) fun _ _ ⟨H⟩ =>
    Quot.sound ⟨{ toHomotopy := (ContinuousMap.Homotopy.refl φ.hom.hom.hom).comp H.toHomotopy
                  prop' := fun t g a => by
                    have h1 := congrArg φ.hom.hom.hom (H.prop t g a)
                    have h2 := congrArg (fun k => k.hom (H (t, a))) (φ.hom.comm g)
                    simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at h2
                    exact h1.trans h2 }⟩
  map_id X := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind; exact congrArg _ (Category.comp_id _)
  map_comp φ ψ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind; exact congrArg _ (Category.assoc _ _ _).symm

/-- `π₀` as a functor on spaces: `X ↦ ZerothHomotopy X`, `[x] ↦ [f x]`.
See more: Schwede, Global homotopy theory, Definition 1.5.5.
Catalogue: ht-def-g-equivariant. -/
def TopCat.zerothHomotopy : TopCat.{u} ⥤ Type u where
  obj X := ZerothHomotopy X
  map f := TypeCat.ofHom <| ZerothHomotopy.lift (fun x => .mk (f x)) fun _ _ p =>
    ZerothHomotopy.sound (p.map f.hom.continuous)
  map_id X := ConcreteCategory.hom_ext _ _ fun x => by induction x; rfl
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => by induction x; rfl

namespace OrthogonalSpace

variable {K : Type} [Group K] [TopologicalSpace K] {𝕌 : Type*} [NormedAddCommGroup 𝕌]
  [InnerProductSpace ℝ 𝕌] {𝒰 : CoordinateFree.GUniverse K 𝕌}

/-- The diagram `m ↦ Y(ℝ^{d_m})` of `K`-spaces along the stages of `U_K`, natural in `Y`; its
colimit is `Y(U_K)`.
See more: Schwede, Global homotopy theory, Definition 1.5.1.
Catalogue: ht-def-set-of-equivariant-homotopy-classes-of-maps. -/
def CompleteUniverse.stages (U : CompleteUniverse 𝒰) : OrthogonalSpace.{u} ⥤ ℕ ⥤ GSpaceCat.{u} K :=
  (Functor.ofSequence fun m => structureMap (U.continuous_rep m) (U.continuous_rep (m + 1))
    (U.step m) (U.step_comm m)).flip

/-- `[A, Y]^K = colim_{V ∈ s(U_K)} [A, Y(V)]^K`, the colimit of the `K`-homotopy classes of
`K`-maps `A → Y(V)` over the stages of `U_K`.
See more: Schwede, Global homotopy theory, Definition 1.5.1.
Catalogue: ht-def-set-of-equivariant-homotopy-classes-of-maps. -/
def EquivariantHomotopySet (U : CompleteUniverse 𝒰) (A : GSpaceCat.{u} K)
    (Y : OrthogonalSpace.{u}) : Type u :=
  Limits.colimit (U.stages.obj Y ⋙ A.homotopyClasses)

/-- `π₀^K(Y) = colim_{V ∈ s(U_K)} π₀(Y(V)^K)`, path components of the `K`-fixed points.
See more: Schwede, Global homotopy theory, Definition 1.5.5.
Catalogue: ht-def-g-equivariant. -/
def PiZero (U : CompleteUniverse 𝒰) (Y : OrthogonalSpace.{u}) : Type u :=
  Limits.colimit (U.stages.obj Y ⋙ fixedPoints Set.univ ⋙ TopCat.zerothHomotopy)

/-- The canonical map `[A, Y]^K → [A, Y(U_K)]^K` induced by the `K`-maps `Y(V) → Y(U_K)`, with
`Y(U_K) = colim_m Y(ℝ^{d_m})` the colimit of the stage diagram (`U.underlying.obj Y`).
See more: Schwede, Global homotopy theory, equation (1.5.2), p. 78.
Catalogue: ht-con-canonical-map-from-a-y-g-to-a-y-u-g-g. -/
def toUnderlyingHomotopySet [HasColimitsOfShape ℕ (GSpaceCat.{u} K)] (U : CompleteUniverse 𝒰)
    (A : GSpaceCat.{u} K) (Y : OrthogonalSpace.{u}) :
    EquivariantHomotopySet U A Y ⟶ A.homotopyClasses.obj (Limits.colimit (U.stages.obj Y)) :=
  Limits.colimit.post (U.stages.obj Y) A.homotopyClasses

/-- `⟨y⟩ = [Y(j)(y)] ∈ π₀^K(Y)` for a `K`-fixed point `y` of `Y(V)`, `V = (ℝⁿ, ρ)` any
`K`-representation, computed with the given equivariant isometric embedding `j` of `V` into the
stage `ℝ^{d_m}` of `U_K` (independence of `j` is Proposition 1.5.8).
See more: Schwede, Global homotopy theory, p. 80-81, prose.
Catalogue: ht-con-class-y-in-0-g-y-associated-to-an-arbitrary-g-fixed-point. -/
def fixedPointClass (U : CompleteUniverse 𝒰) (Y : OrthogonalSpace.{u}) {n : ℕ} (ρ : K →* O(n))
    (hρ : Continuous ρ) (m : ℕ) (j : ℒ(n, U.dim m))
    (hj : ∀ g, (U.rep m g).1 * j.1 = j.1 * (ρ g).1)
    (y : (fixedPoints Set.univ).obj ((evalRep ρ hρ).obj Y)) : PiZero U Y :=
  Limits.colimit.ι (U.stages.obj Y ⋙ fixedPoints Set.univ ⋙ TopCat.zerothHomotopy) m
    (.mk ((fixedPoints Set.univ).map ((structureMap hρ (U.continuous_rep m) j hj).app Y) y))

/-- The restriction map `α^* : π₀^G(Y) → π₀^K(Y)` along a continuous homomorphism `α : K → G`,
`[y] ↦ ⟨y⟩`: the map together with its defining law, for every stage of `U_G`, every stage of `U_K`
and every `K`-embedding `j` of `α^*(ℝ^{d_m})` into it.
See more: Schwede, Global homotopy theory, equation (1.5.9), p. 82.
Catalogue: ht-def-restriction-map-in-equivariant-homotopy-theory. -/
structure RestrictionMap {G : Type} [Group G] [TopologicalSpace G] {𝕍 : Type*}
    [NormedAddCommGroup 𝕍] [InnerProductSpace ℝ 𝕍] {𝒱 : CoordinateFree.GUniverse G 𝕍}
    (UK : CompleteUniverse 𝒰) (UG : CompleteUniverse 𝒱) (α : K →ₜ* G)
    (Y : OrthogonalSpace.{u}) where
  /-- The map `α^* : π₀^G(Y) → π₀^K(Y)`. -/
  toFun : PiZero UG Y → PiZero UK Y
  /-- `α^*[y] = ⟨y⟩`, the class of `y` as a `K`-fixed point of `Y(α^*(ℝ^{d_m}))`. -/
  map_class (m k : ℕ) (j : ℒ(UG.dim m, UK.dim k))
    (hj : ∀ x, (UK.rep k x).1 * j.1 = j.1 * (UG.rep m (α x)).1)
    (y : (fixedPoints Set.univ).obj ((evalRep (UG.rep m) (UG.continuous_rep m)).obj Y)) :
    toFun (Limits.colimit.ι (UG.stages.obj Y ⋙ fixedPoints Set.univ ⋙ TopCat.zerothHomotopy) m
      (ZerothHomotopy.mk y)) = fixedPointClass UK Y ((UG.rep m).comp α.toMonoidHom)
        ((UG.continuous_rep m).comp (map_continuous α)) k j hj ⟨y.1, fun x _ => y.2 (α x) trivial⟩

end OrthogonalSpace

/-- The conjugation homomorphism `c_g : H → H^g`, `c_g(h) = g⁻¹ h g`, the continuous form of
`MulEquiv.subgroupMap (MulAut.conj g⁻¹) H`.
See more: Schwede, Global homotopy theory, p. 82, prose.
Catalogue: ht-con-conjugation-action-g-on-equivariant-homotopy-sets. -/
def Subgroup.conjugateHom {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (g : G) : H →ₜ* H.conjugate g where
  toFun h := ⟨g⁻¹ * h * g, Subgroup.mem_map.2
    ⟨h, h.2, show g⁻¹ * h * g⁻¹⁻¹ = g⁻¹ * h * g by rw [inv_inv]⟩⟩
  map_one' := Subtype.ext (by simp only [OneMemClass.coe_one, mul_one, inv_mul_cancel])
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left])
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- The conjugation action `g⋆ = (c_g)^* : π₀^{H^g}(Y) → π₀^H(Y)`, the restriction map along
`c_g : H → H^g`, `h ↦ g⁻¹ h g`.
See more: Schwede, Global homotopy theory, p. 82, prose.
Catalogue: ht-con-conjugation-action-g-on-equivariant-homotopy-sets. -/
abbrev OrthogonalSpace.ConjugationAction {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (g : G) {𝕌 𝕍 : Type*} [NormedAddCommGroup 𝕌]
    [InnerProductSpace ℝ 𝕌] [NormedAddCommGroup 𝕍] [InnerProductSpace ℝ 𝕍]
    {𝒰 : CoordinateFree.GUniverse H 𝕌} {𝒱 : CoordinateFree.GUniverse (H.conjugate g) 𝕍}
    (UH : CompleteUniverse 𝒰) (UHg : CompleteUniverse 𝒱) (Y : OrthogonalSpace.{u}) :=
  RestrictionMap UH UHg (H.conjugateHom g) Y

/-- The category of compact Lie groups (in `Type`) and continuous homomorphisms.
See more: Schwede, Global homotopy theory, p. 83, prose.
Catalogue: ht-def-category-of-compact-lie-groups-and-conjugacy-classes-of-homo. -/
structure CompactLieGroupCat : Type 1 where
  /-- The underlying group. -/
  carrier : Type
  [group : Group carrier]
  [topologicalSpace : TopologicalSpace carrier]
  isCompactLieGroup : IsCompactLieGroup carrier

namespace CompactLieGroupCat
attribute [instance] group topologicalSpace

/-- Continuous homomorphisms, composed as maps.
See more: Schwede, Global homotopy theory, p. 83, prose.
Catalogue: ht-def-category-of-compact-lie-groups-and-conjugacy-classes-of-homo. -/
instance : Category CompactLieGroupCat where
  Hom K G := K.carrier →ₜ* G.carrier
  id K := ContinuousMonoidHom.id K.carrier
  comp α β := β.comp α
  id_comp _ := ContinuousMonoidHom.ext fun _ => rfl
  comp_id _ := ContinuousMonoidHom.ext fun _ => rfl
  assoc _ _ _ := ContinuousMonoidHom.ext fun _ => rfl

/-- `α ∼ α'` iff `α' = c_g ∘ α` for some `g ∈ G`, i.e. `α' x = g⁻¹ (α x) g` for all `x`.
See more: Schwede, Global homotopy theory, p. 83, prose.
Catalogue: ht-def-category-of-compact-lie-groups-and-conjugacy-classes-of-homo. -/
def conjugacyRel : HomRel CompactLieGroupCat := fun _ G (α β : _ →ₜ* G.carrier) =>
  ∃ g : G.carrier, ∀ x, β x = g⁻¹ * α x * g

/-- `Rep`: the quotient of the category of compact Lie groups by the relation `conjugacyRel`,
so that morphisms are conjugacy classes of homomorphisms.
See more: Schwede, Global homotopy theory, p. 83, prose.
Catalogue: ht-def-category-of-compact-lie-groups-and-conjugacy-classes-of-homo. -/
abbrev Rep : Type 1 := CategoryTheory.Quotient conjugacyRel

/-- A `Rep`-functor: a functor `Rep^op → (sets)`.
See more: Schwede, Global homotopy theory, p. 83, prose.
Catalogue: ht-def-rep-functor. -/
abbrev RepFunctor : Type (u + 1) := Rep ᵒᵖ ⥤ Type u

end CompactLieGroupCat

namespace OrthogonalSpace

variable {K : Type} [Group K] [TopologicalSpace K] {𝕌 : Type*} [NormedAddCommGroup 𝕌]
  [InnerProductSpace ℝ 𝕌] {𝒰 : CoordinateFree.GUniverse K 𝕌}

/-- The tautological class `u_{K,V} = ⟨Id_V · K⟩ ∈ π₀^K(L_{K,V})`, `L_{K,V}` corepresenting
`X ↦ X(V)^K` and `Id_V · K` its universal `K`-fixed point, placed in `U_K` along `j`.
See more: Schwede, Global homotopy theory, equation (1.5.11), p. 83.
Catalogue: ht-con-tautological-class-u-g-v. -/
def tautologicalClass (U : CompleteUniverse 𝒰) {n : ℕ} (ρ : K →* O(n)) (hρ : Continuous ρ)
    {L : OrthogonalSpace.{u}}
    (e : (evalRep ρ hρ ⋙ fixedPoints Set.univ ⋙ forget TopCat).CorepresentableBy L) (m : ℕ)
    (j : ℒ(n, U.dim m)) (hj : ∀ g, (U.rep m g).1 * j.1 = j.1 * (ρ g).1) : PiZero U L :=
  fixedPointClass U L ρ hρ m j hj (e.homEquiv (𝟙 L))

end OrthogonalSpace
