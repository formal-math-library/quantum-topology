import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian.Schubert
import Canon.AlgebraicGeometry.AffineGrassmannian.WittVector
import Canon.AlgebraicGeometry.Group.Cocharacter
import Canon.AlgebraicGeometry.HodgeStructure.PeriodDomain
import Mathlib.Algebra.Category.Grp.Adjunctions

universe u

open CategoryTheory PeriodSheaf

noncomputable section

/-- `𝔾_m` over a ring `O`, the group functor `R ↦ Rˣ` on commutative `O`-algebras. -/
local notation "𝔾ₘ[" O "]" => forget₂ (CommAlgCat O) CommRingCat ⋙
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- The inclusion `B_dR⁺ → B_dR = B_dR⁺[1/ξ]` as a morphism of `O`-algebras. -/
local notation "ι⁺" O:max θ:max ξ:max =>
  CommAlgCat.ofHom (IsScalarTower.toAlgHom O (BdRPlus θ) (BdR θ ξ))

namespace AlgebraicGroup

variable (O : Type u) [CommRing O] (G : CommAlgCat.{u} O ⥤ GrpCat.{u}) {A : Type u} [CommRing A]
  [Algebra O A]

/-- The Beilinson–Drinfeld Grassmannian over the base, at `S` over the `S`-point given by the
untilt `θ : A → C` with equation `ξ`: `G`-torsors on `S ×˙ Spa O` with a trivialisation off
`S^♯`, meromorphic along `S^♯`, i.e. `G(B_dR) / G(B_dR⁺)` on the completion along `ker θ`.
`O = ℚ_p` gives `Gr_{G,Spd ℚ_p}`; `O = ℤ_p` and `G = 𝒢` a smooth model give `Gr_{𝒢,Spd ℤ_p}`.
See more: scholze-weinstein-berkeley, Definition 20.2.1.
See more: scholze-weinstein-berkeley, Definition 20.3.1.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-4, nt-def-beilinson-drinfeld-grassmannian-5. -/
abbrev BeilinsonDrinfeldGrassmannian {C : Type u} [CommRing C] (θ : A →+* C) (ξ : A) : Type u :=
  G.obj (CommAlgCat.of O (BdR θ ξ)) ⧸ (G.map (ι⁺ O θ ξ)).hom.range

/-- The Beilinson–Drinfeld Grassmannian over `(Spd O)ᵐ`, at `S` with untilts `θᵢ : A → Cᵢ`:
torsors trivialised off `⋃ S_i^♯`, meromorphic along that divisor, i.e. the one-point version on
the completion of `A` along `ker (θ₁, …, θ_m)` with poles along `ξ₁ ⋯ ξ_m`.
See more: scholze-weinstein-berkeley, Definition 20.4.1.
See more: scholze-weinstein-berkeley, Definition 20.5.1.
Catalogue: nt-def-beilinson-drinfeld-grassmannian-6, nt-def-beilinson-drinfeld-grassmannian-7. -/
abbrev BeilinsonDrinfeldGrassmannian.pi {m : ℕ} {C : Fin m → Type u} [∀ i, CommRing (C i)]
    (θ : ∀ i, A →+* C i) (ξ : Fin m → A) : Type u :=
  BeilinsonDrinfeldGrassmannian O G (RingHom.pi θ) (∏ i, ξ i)

/-- The convolution Beilinson–Drinfeld Grassmannian over `(Spd O)ᵐ`: torsors `P₁, …, P_m` on the
completion along `D = ⋃ S_i^♯`, with `gᵢ : Pᵢ ≅ Pᵢ₋₁` (`P₀` trivial) meromorphic along `S_i^♯`
only, so `gᵢ ∈ G(B_D⁺[1/ξᵢ])`, modulo `(hᵢ) ∈ G(B_D⁺)ᵐ` acting by `gᵢ ↦ hᵢ₋₁⁻¹ gᵢ hᵢ` (`h₀ = 1`).
See more: scholze-weinstein-berkeley, Definition 20.4.2.
See more: scholze-weinstein-berkeley, §20.5, unnumbered (follows Definition 20.5.1).
Catalogue: nt-def-convolution-beilinson-drinfeld-grassmannian,
nt-def-convolution-beilinson-drinfeld-grassmannian-2. -/
def ConvolutionBeilinsonDrinfeldGrassmannian {m : ℕ} {C : Fin m → Type u} [∀ i, CommRing (C i)]
    (θ : ∀ i, A →+* C i) (ξ : Fin m → A) : Type u :=
  Quot fun g g' : (∀ i, G.obj (CommAlgCat.of O (BdR (RingHom.pi θ) (ξ i)))) =>
    ∃ h : Fin m → G.obj (CommAlgCat.of O (BdRPlus (RingHom.pi θ))), ∀ i, g' i =
      ((G.map (ι⁺ O (RingHom.pi θ) (ξ i))).hom ((Fin.cons 1 h : Fin (m + 1) → _) i.castSucc))⁻¹ *
        g i * (G.map (ι⁺ O (RingHom.pi θ) (ξ i))).hom (h i)

/-- The field of definition `E` of a conjugacy class `µ` of cocharacters: the fixed field in `K`
(e.g. `Q̄_p`) of the stabiliser of `µ` under the Galois action on `Λ` (`X_*(T)⁺`, the conjugacy
classes). The descended Schubert variety `Gr_{G,Spd E,≤µ}` is `beilinsonDrinfeldSchubertVariety`
over `O = E`, `m = 1`.
See more: scholze-weinstein-berkeley, §20.2, unnumbered (prose after Proposition 20.2.2).
Catalogue: nt-con-field-of-definition-of-a-conjugacy-class-of-cocharacters. -/
def cocharacterField (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K] {Λ : Type*}
    [MulAction (K ≃ₐ[F] K) Λ] (μ : Λ) : IntermediateField F K :=
  IntermediateField.fixedField (MulAction.stabilizer (K ≃ₐ[F] K) μ)

/-- The Schubert cell `G(B_dR⁺) µ(ξ)⁻¹ G(B_dR⁺)` of a cocharacter `µ : 𝔾_m → G` over `O` in the
one-point Beilinson–Drinfeld Grassmannian at `(θ, ξ)` (Caraiani–Scholze sign).
See more: scholze-weinstein-berkeley, Definition 20.3.5.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety. -/
def beilinsonDrinfeldCell (μ : 𝔾ₘ[O] ⟶ G) {C : Type u} [CommRing C] (θ : A →+* C) (ξ : A) :
    Set (BeilinsonDrinfeldGrassmannian O G θ ξ) :=
  Set.range fun h : G.obj (CommAlgCat.of O (BdRPlus θ)) => (QuotientGroup.mk
    ((G.map (ι⁺ O θ ξ)).hom h * ((μ.app (CommAlgCat.of O (BdR θ ξ))).hom
      (show (BdR θ ξ)ˣ from (IsLocalization.Away.algebraMap_isUnit (S := BdR θ ξ)
        (algebraMap A (BdRPlus θ) ξ)).unit))⁻¹) :
    BeilinsonDrinfeldGrassmannian O G θ ξ)

variable {O G} {Λ : Type*} [AddCommGroup Λ] (Φ dom : Set Λ) (ι : Λ → (𝔾ₘ[O] ⟶ G)) {m : ℕ}
  (μ : Fin m → Λ) {C : Fin m → Type u} [∀ i, CommRing (C i)] (θ : ∀ i, A →+* C i) (ξ : Fin m → A)
  {X : Type u} {Y : X → Type u} {Ax Cx : ∀ x, Y x → Type u} [∀ x y, CommRing (Ax x y)]
  [∀ x y, CommRing (Cx x y)] [∀ x y, Algebra O (Ax x y)] {θx : ∀ x y, Ax x y →+* Cx x y}
  {ξx : ∀ x y, Ax x y} (a : ∀ x, Fin m → Y x)
  (f : ∀ x y, BdRPlus (RingHom.pi θ) →ₐ[O] BdRPlus (θx x y))

open Classical in
/-- The Beilinson–Drinfeld Schubert variety `Gr_{≤µ•}`: at each geometric rank-1 point `x` (its
distinct untilts `y ∈ Y x`, `S_i^♯` specialising to `a x i`, `f x y : B_D⁺ → B_dR⁺(y)` sending `ξⱼ`
to `ξ_y` times a unit if `a x j = y` and to a unit otherwise, hence inducing `B_D → B_dR(y)`),
every representative lies at `S_i^♯` in a cell of a dominant `µ' ≤ Σ_{j : a x j = a x i} µⱼ`.
`m = 1`, `O = O_E` is `Gr_{G,Spd O_E,≤µ}`; `O = E` its generic fibre.
See more: scholze-weinstein-berkeley, Definition 20.3.5.
See more: scholze-weinstein-berkeley, Definition 20.4.4.
See more: scholze-weinstein-berkeley, Definition 20.5.3.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety, nt-def-beilinson-drinfeld-schubert-variety-2,
nt-def-beilinson-drinfeld-schubert-variety-3. -/
def beilinsonDrinfeldSchubertVariety
    (hf : ∀ x j, ∃ u : (BdRPlus (θx x (a x j)))ˣ, f x (a x j) (algebraMap A _ (ξ j)) =
      algebraMap (Ax x (a x j)) _ (ξx x (a x j)) * u)
    (hf' : ∀ x y j, a x j ≠ y → IsUnit (f x y (algebraMap A _ (ξ j)))) :
    Set (BeilinsonDrinfeldGrassmannian.pi O G θ ξ) :=
  let φ : ∀ x y, BdR (RingHom.pi θ) (∏ i, ξ i) →ₐ[O] BdR (θx x y) (ξx x y) := fun x y =>
    IsLocalization.Away.liftAlgHom (algebraMap A (BdRPlus (RingHom.pi θ)) (∏ i, ξ i))
      (f := (IsScalarTower.toAlgHom O _ (BdR (θx x y) (ξx x y))).comp (f x y)) (by
        rw [map_prod, map_prod, IsUnit.prod_univ_iff]
        intro j
        by_cases h : a x j = y
        · subst h
          obtain ⟨u, hu⟩ := hf x j
          rw [AlgHom.comp_apply, hu, map_mul]
          exact (IsLocalization.Away.algebraMap_isUnit _).mul (u.isUnit.map (algebraMap _ _))
        · exact (hf' x y j h).map (IsScalarTower.toAlgHom O _ (BdR (θx x y) (ξx x y))))
  {z | ∀ x i (g : G.obj (CommAlgCat.of O (BdR (RingHom.pi θ) (∏ i, ξ i)))),
    (QuotientGroup.mk g : BeilinsonDrinfeldGrassmannian.pi O G θ ξ) = z →
    ∃ μ' ∈ dom, BruhatLE Φ μ' (∑ j ∈ Finset.univ.filter (a x · = a x i), μ j) ∧
      QuotientGroup.mk ((G.map (CommAlgCat.ofHom (φ x (a x i)))).hom g) ∈
        beilinsonDrinfeldCell O G (ι μ') (θx x (a x i)) (ξx x (a x i))}

/-- The convolution Beilinson–Drinfeld Schubert variety `G̃r_{≤µ•}`: at each geometric rank-1
point `x` (point data as for `beilinsonDrinfeldSchubertVariety`), for every representative `(gᵢ)`,
the relative position of `Pᵢ` to `Pᵢ₋₁` at `S_i^♯` (the image of `gᵢ` under
`B_D⁺[1/ξᵢ] → B_D⁺[1/ξ₁⋯ξ_m] → B_dR` at `a x i`) lies in a cell of a dominant `µ' ≤ µᵢ`.
See more: scholze-weinstein-berkeley, Definition 20.4.4.
See more: scholze-weinstein-berkeley, Definition 20.5.3.
Catalogue: nt-def-beilinson-drinfeld-schubert-variety-2,
nt-def-beilinson-drinfeld-schubert-variety-3. -/
def convolutionBeilinsonDrinfeldSchubertVariety
    (hf : ∀ x j, ∃ u : (BdRPlus (θx x (a x j)))ˣ, f x (a x j) (algebraMap A _ (ξ j)) =
      algebraMap (Ax x (a x j)) _ (ξx x (a x j)) * u)
    (hf' : ∀ x y j, a x j ≠ y → IsUnit (f x y (algebraMap A _ (ξ j)))) :
    Set (ConvolutionBeilinsonDrinfeldGrassmannian O G θ ξ) :=
  let φ : ∀ x y, BdR (RingHom.pi θ) (∏ i, ξ i) →ₐ[O] BdR (θx x y) (ξx x y) := fun x y =>
    IsLocalization.Away.liftAlgHom (algebraMap A (BdRPlus (RingHom.pi θ)) (∏ i, ξ i))
      (f := (IsScalarTower.toAlgHom O _ (BdR (θx x y) (ξx x y))).comp (f x y)) (by
        rw [map_prod, map_prod, IsUnit.prod_univ_iff]
        intro j
        by_cases h : a x j = y
        · subst h
          obtain ⟨u, hu⟩ := hf x j
          rw [AlgHom.comp_apply, hu, map_mul]
          exact (IsLocalization.Away.algebraMap_isUnit _).mul (u.isUnit.map (algebraMap _ _))
        · exact (hf' x y j h).map (IsScalarTower.toAlgHom O _ (BdR (θx x y) (ξx x y))))
  {z | ∀ g, Quot.mk _ g = z → ∀ x i, ∃ μ' ∈ dom, BruhatLE Φ μ' (μ i) ∧
    QuotientGroup.mk ((G.map (CommAlgCat.ofHom ((φ x (a x i)).comp
      (IsLocalization.Away.liftAlgHom (S := BdR (RingHom.pi θ) (ξ i))
        (algebraMap A (BdRPlus (RingHom.pi θ)) (ξ i))
        (f := IsScalarTower.toAlgHom O _ (BdR (RingHom.pi θ) (∏ j, ξ j)))
        (isUnit_of_dvd_unit (map_dvd _ (map_dvd _ (Finset.dvd_prod_of_mem ξ (Finset.mem_univ i))))
          (IsLocalization.Away.algebraMap_isUnit _)))))).hom (g i)) ∈
      beilinsonDrinfeldCell O G (ι μ') (θx x (a x i)) (ξx x (a x i))}

end AlgebraicGroup

namespace AlgebraicGroup

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The flag variety `Fl_{G,µ} = G/P_µ` at a `k`-algebra `R`, `P_µ = {g | lim_{t→∞} µ(t) g µ(t)⁻¹
exists}` (`cocharacterParabolicStd`, containing `B⁻` for `µ` `B`-dominant): left cosets
`G(R)/P_µ(R)`, the presheaf quotient. `k` is a field over which `µ` is defined (`E` if `G` is
quasi-split over `E`); over `R = k` these are the parabolics of `G_k` conjugate to `P_µ`.
See more: scholze-weinstein-berkeley, Definition 19.4.1.
See more: scholze-weinstein-berkeley, §20.2, unnumbered (prose before Proposition 20.2.3).
See more: caraiani-scholze-generic-part, §2.1, unnumbered.
Catalogue: nt-def-parabolic-subgroup-attached-to-a-cocharacter,
nt-def-partial-flag-variety-associated-to-a-conjugacy-class-of-coch. -/
abbrev CocharacterFlagVariety
    (μ : AlgebraicTorus.weilRestrictionGm (F := k) k ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
    (R : CommAlgCat.{u} k) : Type u :=
  G.obj R ⧸ cocharacterParabolicStd μ R

end AlgebraicGroup
