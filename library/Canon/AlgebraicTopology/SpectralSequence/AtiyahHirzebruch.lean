import Canon.AlgebraicTopology.SpectralSequence.FilteredSpectrum
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section

universe w v u

open CategoryTheory Limits Opposite

namespace SymmetricSpectrum.HomotopySetting

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (S : HomotopySetting.{w} C)

/-- A CW structure on the spectrum `X` with exactly one cell in each dimension of a set `I` of
cell dimensions. It consists of skeleta `X⁽ⁿ⁾` (`n ∈ ℤ`) with inclusions, with `X` their colimit
and with zero limit as `n → -∞`. For `n ∈ I` there is an attaching map `φₙ : F_m Sᵏ → X⁽ⁿ⁻¹⁾`
from a free spectrum of dimension `k - m = n - 1`, and `X⁽ⁿ⁻¹⁾ → X⁽ⁿ⁾` is the mapping-cone
inclusion `X⁽ⁿ⁻¹⁾ → C(φₙ)` (one `n`-cell `F_m Dᵏ⁺¹` attached). For `n ∉ I`, `X⁽ⁿ⁻¹⁾ → X⁽ⁿ⁾`
is an isomorphism (no `n`-cell).
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
structure OneCellCWStructure (X : C) where
  /-- The set `I` of dimensions of the cells. -/
  cells : Set ℤ
  /-- The skeleta `n ↦ X⁽ⁿ⁾`, with the inclusions `X⁽ᵐ⁾ → X⁽ⁿ⁾` for `m ≤ n`. -/
  skeleton : ℤ ⥤ C
  /-- The inclusions `X⁽ⁿ⁾ → X`. -/
  ι : skeleton ⟶ (Functor.const ℤ).obj X
  /-- `X` is the union of its skeleta. -/
  isColimit : IsColimit (Cocone.mk X ι)
  /-- The skeleta have zero limit as `n → -∞`: every cone over them is zero. -/
  eq_zero_of_cone : ∀ (c : Cone skeleton) (n : ℤ), c.π.app n = 0
  /-- The level `m` of the free spectrum `F_m Sᵏ` carrying the attaching map of an `n`-cell. -/
  level : ℤ → ℕ
  /-- The sphere dimension `k` of the free spectrum `F_m Sᵏ`. -/
  sphereDim : ℤ → ℕ
  /-- The attaching sphere of an `n`-cell has dimension `k - m = n - 1`. -/
  sphereDim_sub_level : ∀ n ∈ cells, (sphereDim n : ℤ) - level n = n - 1
  /-- The attaching map `φₙ : F_m Sᵏ → X⁽ⁿ⁻¹⁾` of the `n`-cell. -/
  attach : ∀ n ∈ cells, S.free (level n) (sphereDim n) ⟶ skeleton.obj (n - 1)
  /-- `X⁽ⁿ⁾ ≅ C(φₙ)`. -/
  coneIso : ∀ n (h : n ∈ cells), S.cone.obj (Arrow.mk (attach n h)) ≅ skeleton.obj n
  /-- Under `X⁽ⁿ⁻¹⁾`: the cone inclusion followed by `C(φₙ) ≅ X⁽ⁿ⁾` is `X⁽ⁿ⁻¹⁾ → X⁽ⁿ⁾`. -/
  coneIncl_comp_coneIso : ∀ n (h : n ∈ cells),
    S.coneIncl.app (Arrow.mk (attach n h)) ≫ (coneIso n h).hom =
      skeleton.map (homOfLE (by omega : n - 1 ≤ n))
  /-- No `n`-cell: `X⁽ⁿ⁻¹⁾ → X⁽ⁿ⁾` is an isomorphism. -/
  isIso_of_not_mem : ∀ n ∉ cells, IsIso (skeleton.map (homOfLE (by omega : n - 1 ≤ n)))

/-- The point-set smash product `X ∧ Y` and function spectra `F(X, Y)` of the spectra of `C`, tied
to the homotopy setting `S`: `− ∧ X ⊣ F(X, −)` and `E ∧ 𝕊 ≅ E`; smashing with a free spectrum
`F_m Sᵏ` and mapping out of `S¹ ∧ F_m Sᵏ` (`≅ F_m Sᵏ⁺¹`) shift true homotopy groups, naturally in
`E`: `π_j(E ∧ F_m Sᵏ) ≅ π_{j-(k-m)} E` and `π_j F(S¹ ∧ F_m Sᵏ, QE) ≅ π_{j+1+(k-m)} E` (`QE` an
Ω-spectrum); and they carry the cofibre sequence `A → Y → C(f)` of `S` to fibre sequences, through
comparison maps: `E ∧ A → F(E ∧ Y → E ∧ C(f))` over `E ∧ f : E ∧ A → E ∧ Y`, and
`F(S¹ ∧ A, QE) → F(F(C(f), QE) → F(Y, QE))` over `F(C(f) → S¹ ∧ A, QE)`, both inducing
isomorphisms of true homotopy groups.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14 (`E`-homology `π_*(E ∧ X)`, `E`-cohomology through function
spectra).
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
structure SmashData where
  /-- The point-set smash product `X ∧ Y`. -/
  smash : C ⥤ C ⥤ C
  /-- The function spectrum `F(X, Y)`. -/
  func : Cᵒᵖ ⥤ C ⥤ C
  /-- `− ∧ X ⊣ F(X, −)`. -/
  adj (X : C) : smash.flip.obj X ⊣ func.obj (op X)
  /-- `E ∧ 𝕊 ≅ E`. -/
  smashSphere : smash.flip.obj S.sphere ≅ 𝟭 C
  /-- `π_j(E ∧ F_m Sᵏ) ≅ π_{j-(k-m)} E`, natural in `E`. -/
  smashFree (m k : ℕ) (j : ℤ) :
    smash.flip.obj (S.free m k) ⋙ S.trueHomotopy j ≅ S.trueHomotopy (j - ((k : ℤ) - m))
  /-- `π_j F(S¹ ∧ F_m Sᵏ, QE) ≅ π_{j+1+(k-m)} E`, natural in `E`. -/
  funcFree (m k : ℕ) (j : ℤ) :
    S.Q ⋙ func.obj (op (S.susp.obj (S.free m k))) ⋙ S.trueHomotopy j ≅
      S.trueHomotopy (j + (1 + ((k : ℤ) - m)))
  /-- The comparison map `E ∧ A → F(E ∧ Y → E ∧ C(f))`. -/
  smashFiberCone (E : C) {A Y : C} (f : A ⟶ Y) :
    (smash.obj E).obj A ⟶
      S.fiber.obj (Arrow.mk ((smash.obj E).map (S.coneIncl.app (Arrow.mk f))))
  /-- The comparison map lies over `E ∧ f`: followed by the fibre projection it is `E ∧ f`. -/
  smashFiberCone_fiberProj (E : C) {A Y : C} (f : A ⟶ Y) :
    smashFiberCone E f ≫ S.fiberProj.app _ = (smash.obj E).map f
  /-- The comparison map `E ∧ A → F(E ∧ Y → E ∧ C(f))` is a `π_*`-isomorphism. -/
  isIso_smashFiberCone (E : C) {A Y : C} (f : A ⟶ Y) (j : ℤ) :
    IsIso ((S.trueHomotopy j).map (smashFiberCone E f))
  /-- The comparison map `F(S¹ ∧ A, QE) → F(F(C(f), QE) → F(Y, QE))`. -/
  funcFiberCone (E : C) {A Y : C} (f : A ⟶ Y) :
    (func.obj (op (S.susp.obj A))).obj (S.Q.obj E) ⟶
      S.fiber.obj (Arrow.mk ((func.map (S.coneIncl.app (Arrow.mk f)).op).app (S.Q.obj E)))
  /-- The comparison map lies over `F(C(f) → S¹ ∧ A, QE)`. -/
  funcFiberCone_fiberProj (E : C) {A Y : C} (f : A ⟶ Y) :
    funcFiberCone E f ≫ S.fiberProj.app _ =
      (func.map (S.coneProj.app (Arrow.mk f)).op).app (S.Q.obj E)
  /-- The comparison map `F(S¹ ∧ A, QE) → F(F(C(f), QE) → F(Y, QE))` is a `π_*`-isomorphism. -/
  isIso_funcFiberCone (E : C) {A Y : C} (f : A ⟶ Y) (j : ℤ) :
    IsIso ((S.trueHomotopy j).map (funcFiberCone E f))

namespace OneCellCWStructure

variable {S} {X : C} (K : S.OneCellCWStructure X) (M : S.SmashData)

/-- The cohomological tower `n ↦ F(X⁽ⁿ⁾, QE)` of a one-cell-per-dimension CW spectrum, with the
restrictions `F(X⁽ⁿ⁾, QE) → F(X⁽ᵐ⁾, QE)` for `m ≤ n`. The cohomological Atiyah–Hirzebruch
spectral sequence of `X` with coefficients in `E` is the spectral sequence of this tower:
`E_r^{s,t}` is `(K.cohomologyTower M E).page S r s t`, `d_r : E_r^{s,t} → E_r^{s+r,t+r-1}` is its
`differential`, and `E_1^{s,t} = π_{t-s} F(X⁽ˢ⁾/X⁽ˢ⁻¹⁾, QE)`, which is `π_t E` for `s ∈ I` and
`0` otherwise.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
def cohomologyTower (E : C) : FilteredSpectrum C :=
  ⟨K.skeleton.op ⋙ M.func.flip.obj (S.Q.obj E)⟩

/-- The order-reversing negation `ℤᵒᵖ ⥤ ℤ`, `n ↦ -n`, turning the increasing skeletal
filtration into a tower.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
def negIndex : ℤᵒᵖ ⥤ ℤ where
  obj n := -unop n
  map f := homOfLE (by have := leOfHom f.unop; omega)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The homological tower `n ↦ E ∧ X⁽⁻ⁿ⁾` of a one-cell-per-dimension CW spectrum, with the maps
`E ∧ X⁽⁻ⁿ⁾ → E ∧ X⁽⁻ᵐ⁾` for `m ≤ n`. The homological Atiyah–Hirzebruch spectral sequence of `X`
with coefficients in `E` is the spectral sequence of this tower, reindexed by `homologicalPage`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
def homologyTower (E : C) : FilteredSpectrum C :=
  ⟨negIndex ⋙ K.skeleton ⋙ M.smash.obj E⟩

/-- The page `E^r_{s,t}` (`r ≥ 1`) of the homological Atiyah–Hirzebruch spectral sequence of `X`
with coefficients in `E`: the page of `K.homologyTower M E` at `(1 - s, t)`, a subquotient of
`π_{s+t-1}` of the fibre of `E ∧ X⁽ˢ⁻¹⁾ → E ∧ X⁽ˢ⁾`. We have `E^1_{s,t} = π_t E` for `s ∈ I` and
`0` otherwise. Its differential `d_r : E^r_{s,t} → E^r_{s-r,t+r-1}` is `homologicalDifferential`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
abbrev homologicalPage (E : C) (r s t : ℤ) (hr : 1 ≤ r := by omega) : Type w :=
  (K.homologyTower M E).page S r (1 - s) t hr

/-- The identification `E_r^{a,t} ≃+ E_r^{b,t}` of the pages of a filtered spectrum at
equal filtration degrees `a = b`.
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
def pageEquivOfEq (T : FilteredSpectrum C) (r : ℤ) {a b : ℤ} (h : a = b) (t : ℤ)
    (hr : 1 ≤ r := by omega) : T.page S r a t hr ≃+ T.page S r b t hr := by
  subst h
  exact AddEquiv.refl _

/-- The differential `d_r : E^r_{s,t} → E^r_{s-r,t+r-1}` (`r ≥ 1`) of the homological
Atiyah–Hirzebruch spectral sequence of `X` with coefficients in `E`: the differential of
`K.homologyTower M E` at `(1 - s, t)`, which lands in its page at `(1 - s + r, t + r - 1)`,
transported along `1 - s + r = 1 - (s - r)`. It lowers the total degree `s + t` by one (the
source prints the target as `E^r_{s-r,t-r+1}`, which differs from the target in our formal reading).
See more: Hopkins–Lin–Shi–Xu, Intersection forms of spin 4-manifolds and the Pin(2)-equivariant
Mahowald invariant, Terminology 2.14.
Catalogue: ht-def-atiyah-hirzebruch-spectral-sequence. -/
def homologicalDifferential (E : C) (r s t : ℤ) (hr : 1 ≤ r := by omega) :
    K.homologicalPage M E r s t hr →+ K.homologicalPage M E r (s - r) (t + r - 1) hr :=
  (pageEquivOfEq (K.homologyTower M E) r (by omega : 1 - s + r = 1 - (s - r)) (t + r - 1)
    hr).toAddMonoidHom.comp ((K.homologyTower M E).differential S r (1 - s) t hr)

end OneCellCWStructure

end SymmetricSpectrum.HomotopySetting
