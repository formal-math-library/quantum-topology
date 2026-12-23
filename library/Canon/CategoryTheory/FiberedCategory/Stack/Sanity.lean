import Canon.CategoryTheory.FiberedCategory.Stack
import Canon.Lemmas.CategoryTheory.FiberedCategory.ProdFst
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Group

/-!
# Tests for descent data and cartesian cubes over a family

For a functor `p : 𝒳 ⥤ 𝒮`, a family `Dᵢ ⟶ D` with chosen overlaps `Dᵢⱼ`, `Dᵢⱼₖ`, the file tests
`DescentData` (the objects of `Fdesc`), `DescentData.Hom`, `CartesianCube` (the objects of
`Fcomp`), `CartesianCube.Hom` and the forgetful functor `CartesianCube.forget`.

* General facts: the vertices of a descent datum lie over the overlaps and `p` carries its arrows
  to the projections; every component of a morphism lies over an identity; a morphism of descent
  data is determined by its components at the `ξᵢ`, a morphism of cubes by its apex component;
  all paths from `ξᵢⱼₖ` to the apex of a cube agree; sending a cube to its apex is a fully
  faithful functor to the fibre over `D`, and an equivalence when `p` is fibred.
* The identity functor: the cube of overlaps is a cube, and the forgetful functor is an
  equivalence.
* The product `𝒮 × B(G)` for a group `G`: the transition elements of a descent datum form a
  cocycle and every cocycle occurs; for a cube they are the coboundary of the legs; the constant
  cube has the gauge transformations by the elements of `G` as its endomorphisms, and the
  forgetful functor is bijective on them when the family has a member and not faithful over the
  empty family.
* The source's example `Opens ℝ × B(ℤ)` over the cover of the line by `(-∞, 1)` and `(0, ∞)`,
  with the gauge transformation by `1 ∈ ℤ`.
* Non-examples: the proper open subsets of the line carry a descent datum over that cover and no
  cube; they carry no descent datum over a family that has the whole line as a member.
-/

namespace CategoryTheory.Functor

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

/-! ### General lemmas on arrows lying over arrows, descent data and cubes -/

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}

/-- An arrow lies over at most one arrow with given ends. -/
theorem IsHomLift.eq_of_isHomLift_of_isHomLift {R S : 𝒮} {a b : 𝒳} (g g' : R ⟶ S) (φ : a ⟶ b)
    [p.IsHomLift g φ] [p.IsHomLift g' φ] : g = g' := by
  rw [IsHomLift.fac p g φ, IsHomLift.fac p g' φ]

/-- An arrow between two objects over `P` lies over an endomorphism of `P`. -/
theorem IsHomLift.exists_of_obj_eq {P Q : 𝒮} {a b : 𝒳} (ha : p.obj a = P) (hb : p.obj b = Q)
    (φ : a ⟶ b) : ∃ g : P ⟶ Q, p.IsHomLift g φ :=
  ⟨eqToHom ha.symm ≫ p.map φ ≫ eqToHom hb, IsHomLift.of_fac p _ φ ha hb rfl⟩

/-- Two parallel arrows lying over the same arrow are equal if `p` is faithful. -/
theorem IsHomLift.hom_eq_of_faithful [p.Faithful] {R S : 𝒮} (g : R ⟶ S) {a b : 𝒳} (φ ψ : a ⟶ b)
    [p.IsHomLift g φ] [p.IsHomLift g ψ] : φ = ψ :=
  p.map_injective (by rw [IsHomLift.fac' p g φ, IsHomLift.fac' p g ψ])

/-- Composing a strongly cartesian arrow with an equality of objects on the left keeps it
strongly cartesian. -/
theorem IsStronglyCartesian.eqToHom_comp {R S : 𝒮} (g : R ⟶ S) {a a' b : 𝒳} (φ : a ⟶ b)
    [p.IsStronglyCartesian g φ] (h : a' = a) : p.IsStronglyCartesian g (eqToHom h ≫ φ) := by
  subst h
  simpa

/-- Every arrow is strongly cartesian over its image under a fully faithful functor. -/
theorem isStronglyCartesian_map_of_fullyFaithful (p : 𝒳 ⥤ 𝒮) [p.Full] [p.Faithful] {a b : 𝒳}
    (φ : a ⟶ b) : p.IsStronglyCartesian (p.map φ) φ where
  universal_property' {a'} g φ' _ := by
    refine ⟨p.preimage g, ⟨?_, p.map_injective ?_⟩, fun χ hχ => p.map_injective ?_⟩
    · simpa using CategoryTheory.IsHomLift.map p (p.preimage g)
    · rw [p.map_comp, p.map_preimage]
      exact IsHomLift.eq_of_isHomLift p (g ≫ p.map φ) φ'
    · have := hχ.1
      rw [p.map_preimage]
      exact (IsHomLift.eq_of_isHomLift p g χ).symm

variable {ι : Type w} {D : 𝒮} {U : ι → 𝒮} {f : ∀ i, U i ⟶ D}
  {sq : ∀ i j, ChosenPullback (f i) (f j)}
  {sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)}

namespace DescentData

variable (X : DescentData p sq sq₃)

/-- The object `ξᵢ` of a descent datum lies over `Dᵢ`. -/
theorem obj₁_over (i : ι) : p.obj (X.obj₁ i) = U i :=
  have := X.isCartesian_fst i i
  IsHomLift.codomain_eq p (sq i i).p₁ (X.fst i i)

/-- The object `ξᵢⱼ` of a descent datum lies over `Dᵢⱼ`. -/
theorem obj₂_over (i j : ι) : p.obj (X.obj₂ i j) = (sq i j).pullback :=
  have := X.isCartesian_fst i j
  IsHomLift.domain_eq p (sq i j).p₁ (X.fst i j)

/-- The object `ξᵢⱼₖ` of a descent datum lies over `Dᵢⱼₖ`. -/
theorem obj₃_over (i j k : ι) : p.obj (X.obj₃ i j k) = (sq₃ i j k).pullback :=
  have := X.isCartesian_p₁₂ i j k
  IsHomLift.domain_eq p (sq₃ i j k).p₁₂ (X.p₁₂ i j k)

namespace Hom

variable {X} {Y : DescentData p sq sq₃} (a : DescentData.Hom X Y)

/-- The component of a morphism of descent data at `ξᵢⱼ` lies over the identity of `Dᵢⱼ`. -/
theorem isHomLift₂ (i j : ι) : p.IsHomLift (𝟙 (sq i j).pullback) (a.hom₂ i j) := by
  obtain ⟨g, hg⟩ := IsHomLift.exists_of_obj_eq (X.obj₂_over i j) (Y.obj₂_over i j) (a.hom₂ i j)
  have := X.isCartesian_fst i j
  have := Y.isCartesian_fst i j
  have := X.isCartesian_snd i j
  have := Y.isCartesian_snd i j
  have := a.isHomLift₁ i
  have := a.isHomLift₁ j
  have h₁ : g ≫ (sq i j).p₁ = (sq i j).p₁ ≫ 𝟙 _ := by
    have l : p.IsHomLift ((sq i j).p₁ ≫ 𝟙 _) (a.hom₂ i j ≫ Y.fst i j) := by
      rw [a.fst]
      infer_instance
    exact IsHomLift.eq_of_isHomLift_of_isHomLift (p := p) _ _ (a.hom₂ i j ≫ Y.fst i j)
  have h₂ : g ≫ (sq i j).p₂ = (sq i j).p₂ ≫ 𝟙 _ := by
    have l : p.IsHomLift ((sq i j).p₂ ≫ 𝟙 _) (a.hom₂ i j ≫ Y.snd i j) := by
      rw [a.snd]
      infer_instance
    exact IsHomLift.eq_of_isHomLift_of_isHomLift (p := p) _ _ (a.hom₂ i j ≫ Y.snd i j)
  obtain rfl : g = 𝟙 _ := (sq i j).hom_ext (by simpa using h₁) (by simpa using h₂)
  exact hg

/-- The component of a morphism of descent data at `ξᵢⱼₖ` lies over the identity of `Dᵢⱼₖ`. -/
theorem isHomLift₃ (i j k : ι) : p.IsHomLift (𝟙 (sq₃ i j k).pullback) (a.hom₃ i j k) := by
  obtain ⟨g, hg⟩ :=
    IsHomLift.exists_of_obj_eq (X.obj₃_over i j k) (Y.obj₃_over i j k) (a.hom₃ i j k)
  have := X.isCartesian_p₁₂ i j k
  have := Y.isCartesian_p₁₂ i j k
  have := X.isCartesian_p₂₃ i j k
  have := Y.isCartesian_p₂₃ i j k
  have := a.isHomLift₂ i j
  have := a.isHomLift₂ j k
  have h₁ : g ≫ (sq₃ i j k).p₁₂ = (sq₃ i j k).p₁₂ ≫ 𝟙 _ := by
    have l : p.IsHomLift ((sq₃ i j k).p₁₂ ≫ 𝟙 _) (a.hom₃ i j k ≫ Y.p₁₂ i j k) := by
      rw [a.p₁₂]
      infer_instance
    exact IsHomLift.eq_of_isHomLift_of_isHomLift (p := p) _ _ (a.hom₃ i j k ≫ Y.p₁₂ i j k)
  have h₂ : g ≫ (sq₃ i j k).p₂₃ = (sq₃ i j k).p₂₃ ≫ 𝟙 _ := by
    have l : p.IsHomLift ((sq₃ i j k).p₂₃ ≫ 𝟙 _) (a.hom₃ i j k ≫ Y.p₂₃ i j k) := by
      rw [a.p₂₃]
      infer_instance
    exact IsHomLift.eq_of_isHomLift_of_isHomLift (p := p) _ _ (a.hom₃ i j k ≫ Y.p₂₃ i j k)
  obtain rfl : g = 𝟙 _ :=
    (sq₃ i j k).isPullback₂.hom_ext (by simpa using h₁) (by simpa using h₂)
  exact hg

/-- A morphism of descent data is determined by its components at the objects `ξᵢ`. -/
theorem ext_hom₁ {a b : DescentData.Hom X Y} (h : ∀ i, a.hom₁ i = b.hom₁ i) : a = b := by
  have h₂ : ∀ i j, a.hom₂ i j = b.hom₂ i j := fun i j => by
    have := Y.isCartesian_fst i j
    have := a.isHomLift₂ i j
    have := b.isHomLift₂ i j
    exact IsStronglyCartesian.ext p (sq i j).p₁ (Y.fst i j) (𝟙 _)
      (by rw [a.fst, b.fst, h])
  have h₃ : ∀ i j k, a.hom₃ i j k = b.hom₃ i j k := fun i j k => by
    have := Y.isCartesian_p₁₂ i j k
    have := a.isHomLift₃ i j k
    have := b.isHomLift₃ i j k
    exact IsStronglyCartesian.ext p (sq₃ i j k).p₁₂ (Y.p₁₂ i j k) (𝟙 _)
      (by rw [a.p₁₂, b.p₁₂, h₂])
  exact DescentData.Hom.ext (funext h) (funext fun i => funext (h₂ i))
    (funext fun i => funext fun j => funext (h₃ i j))

end Hom

end DescentData

namespace CartesianCube

namespace Hom

variable {X Y : CartesianCube p sq sq₃}

/-- A morphism of cubes is determined by its component at the apex. -/
theorem ext_apex {a b : CartesianCube.Hom X Y} (h : a.apex = b.apex) : a = b := by
  refine CartesianCube.Hom.ext (DescentData.Hom.ext_hom₁ fun i => ?_) h
  have := Y.isCartesian_leg i
  have := DescentData.Hom.isHomLift₁ a.toHom i
  have := DescentData.Hom.isHomLift₁ b.toHom i
  exact IsStronglyCartesian.ext p (f i) (Y.leg i) (𝟙 _) (by rw [a.leg, b.leg, h])

/-- Every arrow between the apexes of two cubes that lies over the identity of `D` is the apex
component of a morphism of cubes. -/
theorem exists_apex_eq (X Y : CartesianCube p sq sq₃) (g : X.apex ⟶ Y.apex)
    [p.IsHomLift (𝟙 D) g] : ∃ a : CartesianCube.Hom X Y, a.apex = g := by
  have cX₁ := X.isCartesian_fst
  have cX₂ := X.isCartesian_snd
  have cY₁ := Y.isCartesian_fst
  have cY₂ := Y.isCartesian_snd
  have cXl := X.isCartesian_leg
  have cYl := Y.isCartesian_leg
  have cX₁₂ := X.isCartesian_p₁₂
  have cX₁₃ := X.isCartesian_p₁₃
  have cX₂₃ := X.isCartesian_p₂₃
  have cY₁₂ := Y.isCartesian_p₁₂
  have cY₁₃ := Y.isCartesian_p₁₃
  have cY₂₃ := Y.isCartesian_p₂₃
  let h₁ : ∀ i, X.obj₁ i ⟶ Y.obj₁ i := fun i =>
    IsStronglyCartesian.map p (f i) (Y.leg i) (Category.id_comp (f i)).symm (X.leg i ≫ g)
  have h₁_lift : ∀ i, p.IsHomLift (𝟙 (U i)) (h₁ i) := fun i => inferInstance
  have h₁_fac : ∀ i, h₁ i ≫ Y.leg i = X.leg i ≫ g := fun i => IsStronglyCartesian.fac ..
  let h₂ : ∀ i j, X.obj₂ i j ⟶ Y.obj₂ i j := fun i j =>
    IsStronglyCartesian.map p (sq i j).p₁ (Y.fst i j) (Category.id_comp _).symm
      (X.fst i j ≫ h₁ i)
  have h₂_lift : ∀ i j, p.IsHomLift (𝟙 (sq i j).pullback) (h₂ i j) := fun i j => inferInstance
  have h₂_fst : ∀ i j, h₂ i j ≫ Y.fst i j = X.fst i j ≫ h₁ i := fun i j =>
    IsStronglyCartesian.fac ..
  have h₂_snd : ∀ i j, h₂ i j ≫ Y.snd i j = X.snd i j ≫ h₁ j := fun i j => by
    refine IsStronglyCartesian.ext p (f j) (Y.leg j) (sq i j).p₂ ?_
    rw [Category.assoc, ← Y.comm₀, reassoc_of% (h₂_fst i j), h₁_fac, Category.assoc, h₁_fac,
      reassoc_of% (X.comm₀ i j)]
  let h₃ : ∀ i j k, X.obj₃ i j k ⟶ Y.obj₃ i j k := fun i j k =>
    IsStronglyCartesian.map p (sq₃ i j k).p₁₂ (Y.p₁₂ i j k) (Category.id_comp _).symm
      (X.p₁₂ i j k ≫ h₂ i j)
  have h₃_lift : ∀ i j k, p.IsHomLift (𝟙 (sq₃ i j k).pullback) (h₃ i j k) :=
    fun i j k => inferInstance
  have h₃_p₁₂ : ∀ i j k, h₃ i j k ≫ Y.p₁₂ i j k = X.p₁₂ i j k ≫ h₂ i j := fun i j k =>
    IsStronglyCartesian.fac ..
  have h₃_p₁₃ : ∀ i j k, h₃ i j k ≫ Y.p₁₃ i j k = X.p₁₃ i j k ≫ h₂ i k := fun i j k => by
    refine IsStronglyCartesian.ext p (sq i k).p₁ (Y.fst i k) (sq₃ i j k).p₁₃ ?_
    rw [Category.assoc, ← Y.comm₁, reassoc_of% (h₃_p₁₂ i j k), h₂_fst, Category.assoc, h₂_fst,
      reassoc_of% (X.comm₁ i j k)]
  have h₃_p₂₃ : ∀ i j k, h₃ i j k ≫ Y.p₂₃ i j k = X.p₂₃ i j k ≫ h₂ j k := fun i j k => by
    refine IsStronglyCartesian.ext p (sq j k).p₁ (Y.fst j k) (sq₃ i j k).p₂₃ ?_
    rw [Category.assoc, ← Y.comm₂, reassoc_of% (h₃_p₁₂ i j k), h₂_snd, Category.assoc, h₂_fst,
      reassoc_of% (X.comm₂ i j k)]
  exact ⟨⟨⟨h₁, h₂, h₃, h₁_lift, h₂_fst, h₂_snd, h₃_p₁₂, h₃_p₁₃, h₃_p₂₃⟩, g, inferInstance,
    h₁_fac⟩, rfl⟩

end Hom

variable (sq sq₃) in
/-- If `p` is fibred, every object over `D` is the apex of a cube: pull it back to the members
of the family and to their overlaps. -/
theorem exists_apex_eq [p.IsFibered] (ξ : 𝒳) (hξ : p.obj ξ = D) :
    ∃ X : CartesianCube p sq sq₃, X.apex = ξ := by
  let o₁ : ι → 𝒳 := fun i => IsPreFibered.pullbackObj hξ (f i)
  let l : ∀ i, o₁ i ⟶ ξ := fun i => IsPreFibered.pullbackMap hξ (f i)
  have ho₁ : ∀ i, p.obj (o₁ i) = U i := fun i => IsPreFibered.pullbackObj_proj hξ (f i)
  have cl : ∀ i, p.IsStronglyCartesian (f i) (l i) := fun i => inferInstance
  let o₂ : ι → ι → 𝒳 := fun i j => IsPreFibered.pullbackObj (ho₁ i) (sq i j).p₁
  let a : ∀ i j, o₂ i j ⟶ o₁ i := fun i j => IsPreFibered.pullbackMap (ho₁ i) (sq i j).p₁
  have ho₂ : ∀ i j, p.obj (o₂ i j) = (sq i j).pullback := fun i j =>
    IsPreFibered.pullbackObj_proj (ho₁ i) (sq i j).p₁
  have ca : ∀ i j, p.IsStronglyCartesian (sq i j).p₁ (a i j) := fun i j => inferInstance
  let b : ∀ i j, o₂ i j ⟶ o₁ j := fun i j =>
    IsStronglyCartesian.map p (f j) (l j) (sq i j).condition (a i j ≫ l i)
  have hb : ∀ i j, b i j ≫ l j = a i j ≫ l i := fun i j => IsStronglyCartesian.fac ..
  have cb : ∀ i j, p.IsStronglyCartesian (sq i j).p₂ (b i j) := fun i j => by
    have : p.IsStronglyCartesian ((sq i j).p₂ ≫ f j) (b i j ≫ l j) := by
      rw [hb, ← (sq i j).condition]
      infer_instance
    exact IsStronglyCartesian.of_comp p (ψ := l j) (g := f j)
  let o₃ : ι → ι → ι → 𝒳 := fun i j k => IsPreFibered.pullbackObj (ho₂ i j) (sq₃ i j k).p₁₂
  let c : ∀ i j k, o₃ i j k ⟶ o₂ i j := fun i j k =>
    IsPreFibered.pullbackMap (ho₂ i j) (sq₃ i j k).p₁₂
  have cc : ∀ i j k, p.IsStronglyCartesian (sq₃ i j k).p₁₂ (c i j k) := fun i j k =>
    inferInstance
  have e₁₃ : ∀ i j k, (sq₃ i j k).p₁₂ ≫ (sq i j).p₁ = (sq₃ i j k).p₁₃ ≫ (sq i k).p₁ :=
    fun i j k => by simp
  have e₂₃ : ∀ i j k, (sq₃ i j k).p₁₂ ≫ (sq i j).p₂ = (sq₃ i j k).p₂₃ ≫ (sq j k).p₁ :=
    fun i j k => by simp
  let d : ∀ i j k, o₃ i j k ⟶ o₂ i k := fun i j k =>
    IsStronglyCartesian.map p (sq i k).p₁ (a i k) (e₁₃ i j k) (c i j k ≫ a i j)
  have hd : ∀ i j k, d i j k ≫ a i k = c i j k ≫ a i j := fun i j k =>
    IsStronglyCartesian.fac ..
  have cd : ∀ i j k, p.IsStronglyCartesian (sq₃ i j k).p₁₃ (d i j k) := fun i j k => by
    have : p.IsStronglyCartesian ((sq₃ i j k).p₁₃ ≫ (sq i k).p₁) (d i j k ≫ a i k) := by
      rw [hd, ← e₁₃]
      infer_instance
    exact IsStronglyCartesian.of_comp p (ψ := a i k) (g := (sq i k).p₁)
  let e : ∀ i j k, o₃ i j k ⟶ o₂ j k := fun i j k =>
    IsStronglyCartesian.map p (sq j k).p₁ (a j k) (e₂₃ i j k) (c i j k ≫ b i j)
  have he : ∀ i j k, e i j k ≫ a j k = c i j k ≫ b i j := fun i j k =>
    IsStronglyCartesian.fac ..
  have ce : ∀ i j k, p.IsStronglyCartesian (sq₃ i j k).p₂₃ (e i j k) := fun i j k => by
    have : p.IsStronglyCartesian ((sq₃ i j k).p₂₃ ≫ (sq j k).p₁) (e i j k ≫ a j k) := by
      rw [he, ← e₂₃]
      infer_instance
    exact IsStronglyCartesian.of_comp p (ψ := a j k) (g := (sq j k).p₁)
  have h₃ : ∀ i j k, d i j k ≫ b i k = e i j k ≫ b j k := fun i j k => by
    have l₁ : p.IsHomLift (sq₃ i j k).p₃ (d i j k ≫ b i k) := by
      rw [← (sq₃ i j k).p₁₃_p₃]
      infer_instance
    have l₂ : p.IsHomLift (sq₃ i j k).p₃ (e i j k ≫ b j k) := by
      rw [← (sq₃ i j k).p₂₃_p₃]
      infer_instance
    refine IsStronglyCartesian.ext p (f k) (l k) (sq₃ i j k).p₃ ?_
    rw [Category.assoc, hb, reassoc_of% (hd i j k), Category.assoc, hb, reassoc_of% (he i j k),
      hb]
  exact ⟨⟨⟨o₁, o₂, o₃, a, b, c, d, e, ca, cb, cc, cd, ce, fun i j k => (hd i j k).symm,
    fun i j k => (he i j k).symm, h₃⟩, ξ, l, hξ, cl, fun i j => (hb i j).symm⟩, rfl⟩

end CartesianCube

end CategoryTheory.Functor

namespace CategoryTheory.Functor.StackSanity

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits TopologicalSpace

section General

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
  {ι : Type w} {D : 𝒮} {U : ι → 𝒮} {f : ∀ i, U i ⟶ D}
  {sq : ∀ i j, ChosenPullback (f i) (f j)}
  {sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)}

/-! ### Descent data over any category over a base -/

/-- The objects `ξᵢ`, `ξᵢⱼ`, `ξᵢⱼₖ` of a descent datum lie over `Dᵢ`, `Dᵢⱼ`, `Dᵢⱼₖ`. -/
theorem descentData_obj_over (X : DescentData p sq sq₃) (i j k : ι) :
    p.obj (X.obj₁ i) = U i ∧ p.obj (X.obj₂ i j) = (sq i j).pullback ∧
      p.obj (X.obj₃ i j k) = (sq₃ i j k).pullback :=
  ⟨X.obj₁_over i, X.obj₂_over i j, X.obj₃_over i j k⟩

/-- The functor `p` carries the arrows of a descent datum to the projections of the cube of
overlaps. -/
theorem descentData_map_eq (X : DescentData p sq sq₃) (i j k : ι) :
    p.map (X.fst i j) = eqToHom (X.obj₂_over i j) ≫ (sq i j).p₁ ≫ eqToHom (X.obj₁_over i).symm ∧
    p.map (X.snd i j) = eqToHom (X.obj₂_over i j) ≫ (sq i j).p₂ ≫ eqToHom (X.obj₁_over j).symm ∧
    p.map (X.p₁₂ i j k) =
      eqToHom (X.obj₃_over i j k) ≫ (sq₃ i j k).p₁₂ ≫ eqToHom (X.obj₂_over i j).symm ∧
    p.map (X.p₁₃ i j k) =
      eqToHom (X.obj₃_over i j k) ≫ (sq₃ i j k).p₁₃ ≫ eqToHom (X.obj₂_over i k).symm ∧
    p.map (X.p₂₃ i j k) =
      eqToHom (X.obj₃_over i j k) ≫ (sq₃ i j k).p₂₃ ≫ eqToHom (X.obj₂_over j k).symm := by
  have := X.isCartesian_fst i j
  have := X.isCartesian_snd i j
  have := X.isCartesian_p₁₂ i j k
  have := X.isCartesian_p₁₃ i j k
  have := X.isCartesian_p₂₃ i j k
  exact ⟨IsHomLift.fac' p _ _, IsHomLift.fac' p _ _, IsHomLift.fac' p _ _, IsHomLift.fac' p _ _,
    IsHomLift.fac' p _ _⟩

/-- All components of a morphism of descent data lie over identities, also those at the objects
`ξᵢⱼ` and `ξᵢⱼₖ`. -/
theorem descentData_hom_isHomLift {X Y : DescentData p sq sq₃} (a : X ⟶ Y) (i j k : ι) :
    p.IsHomLift (𝟙 (U i)) (DescentData.Hom.hom₁ a i) ∧
      p.IsHomLift (𝟙 (sq i j).pullback) (DescentData.Hom.hom₂ a i j) ∧
      p.IsHomLift (𝟙 (sq₃ i j k).pullback) (DescentData.Hom.hom₃ a i j k) :=
  ⟨DescentData.Hom.isHomLift₁ a i, DescentData.Hom.isHomLift₂ a i j,
    DescentData.Hom.isHomLift₃ a i j k⟩

/-- Identities and composites of morphisms of descent data are formed vertex by vertex. -/
theorem descentData_id_comp {X Y Z : DescentData p sq sq₃} (a : X ⟶ Y) (b : Y ⟶ Z) (i : ι) :
    DescentData.Hom.hom₁ (𝟙 X) i = 𝟙 (X.obj₁ i) ∧
      DescentData.Hom.hom₁ (a ≫ b) i = DescentData.Hom.hom₁ a i ≫ DescentData.Hom.hom₁ b i :=
  ⟨rfl, rfl⟩

/-- A morphism of descent data is determined by its components at the objects `ξᵢ`. -/
theorem descentData_hom_ext {X Y : DescentData p sq sq₃} (a b : X ⟶ Y)
    (h : ∀ i, DescentData.Hom.hom₁ a i = DescentData.Hom.hom₁ b i) : a = b :=
  DescentData.Hom.ext_hom₁ h

/-- If `p` is faithful there is at most one morphism between two descent data: an arrow over an
identity is then unique. -/
theorem descentData_hom_subsingleton [p.Faithful] (X Y : DescentData p sq sq₃) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun a b => DescentData.Hom.ext_hom₁ fun i =>
    have := DescentData.Hom.isHomLift₁ a i
    have := DescentData.Hom.isHomLift₁ b i
    IsHomLift.hom_eq_of_faithful (p := p) (𝟙 (U i)) _ _⟩

/-! ### Cubes over any category over a base -/

/-- The six paths from `ξᵢⱼₖ` to the apex of a cube agree. -/
theorem cartesianCube_paths (X : CartesianCube p sq sq₃) (i j k : ι) :
    X.p₁₃ i j k ≫ X.fst i k ≫ X.leg i = X.p₁₂ i j k ≫ X.fst i j ≫ X.leg i ∧
      X.p₁₂ i j k ≫ X.snd i j ≫ X.leg j = X.p₁₂ i j k ≫ X.fst i j ≫ X.leg i ∧
      X.p₂₃ i j k ≫ X.fst j k ≫ X.leg j = X.p₁₂ i j k ≫ X.fst i j ≫ X.leg i ∧
      X.p₂₃ i j k ≫ X.snd j k ≫ X.leg k = X.p₁₂ i j k ≫ X.fst i j ≫ X.leg i ∧
      X.p₁₃ i j k ≫ X.snd i k ≫ X.leg k = X.p₁₂ i j k ≫ X.fst i j ≫ X.leg i := by
  have h₁ : X.p₁₃ i j k ≫ X.fst i k ≫ X.leg i = X.p₁₂ i j k ≫ X.fst i j ≫ X.leg i := by
    rw [reassoc_of% (X.comm₁ i j k)]
  have h₂ : X.p₁₂ i j k ≫ X.snd i j ≫ X.leg j = X.p₁₂ i j k ≫ X.fst i j ≫ X.leg i := by
    rw [X.comm₀]
  have h₃ : X.p₂₃ i j k ≫ X.fst j k ≫ X.leg j = X.p₁₂ i j k ≫ X.fst i j ≫ X.leg i := by
    rw [← reassoc_of% (X.comm₂ i j k), h₂]
  have h₄ : X.p₂₃ i j k ≫ X.snd j k ≫ X.leg k = X.p₁₂ i j k ≫ X.fst i j ≫ X.leg i := by
    rw [← X.comm₀, h₃]
  refine ⟨h₁, h₂, h₃, h₄, ?_⟩
  rw [reassoc_of% (X.comm₃ i j k), h₄]

/-- A morphism of cubes is determined by its component at the apex. -/
theorem cartesianCube_hom_ext {X Y : CartesianCube p sq sq₃} (a b : X ⟶ Y)
    (h : CartesianCube.Hom.apex a = CartesianCube.Hom.apex b) : a = b :=
  CartesianCube.Hom.ext_apex h

/-- Every arrow between the apexes of two cubes over the identity of `D` extends to a morphism
of cubes. -/
theorem cartesianCube_hom_exists {X Y : CartesianCube p sq sq₃} (g : X.apex ⟶ Y.apex)
    [p.IsHomLift (𝟙 D) g] : ∃ a : X ⟶ Y, CartesianCube.Hom.apex a = g :=
  CartesianCube.Hom.exists_apex_eq X Y g

/-- If `p` is faithful there is at most one morphism between two cubes. -/
theorem cartesianCube_hom_subsingleton [p.Faithful] (X Y : CartesianCube p sq sq₃) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun a b => CartesianCube.Hom.ext_apex <|
    have := CartesianCube.Hom.isHomLift_apex a
    have := CartesianCube.Hom.isHomLift_apex b
    IsHomLift.hom_eq_of_faithful (p := p) (𝟙 D) _ _⟩

/-- A cube needs an object over `D`: there is none if the fibre of `p` over `D` is empty. -/
theorem isEmpty_cartesianCube_of_fiber (h : ∀ ξ : 𝒳, p.obj ξ ≠ D) :
    IsEmpty (CartesianCube p sq sq₃) :=
  ⟨fun X => h X.apex X.apex_over⟩

/-- The functor `Fcomp ⥤ F(D)` that sends a cube to its apex and a morphism of cubes to its
component at the apex. -/
def apexFunctor (p : 𝒳 ⥤ 𝒮) (sq : ∀ i j, ChosenPullback (f i) (f j))
    (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)) :
    CartesianCube p sq sq₃ ⥤ p.Fiber D where
  obj X := Fiber.mk X.apex_over
  map a := ⟨CartesianCube.Hom.apex a, CartesianCube.Hom.isHomLift_apex a⟩

/-- The apex functor is fully faithful, for every functor `p`. -/
theorem apexFunctor_fullyFaithful :
    (apexFunctor p sq sq₃).Full ∧ (apexFunctor p sq sq₃).Faithful := by
  refine ⟨⟨fun {X Y} g => ?_⟩, ⟨fun {X Y} a b h => ?_⟩⟩
  · rcases g with ⟨g, hg⟩
    change X.apex ⟶ Y.apex at g
    change p.IsHomLift (𝟙 D) g at hg
    obtain ⟨a, ha⟩ := CartesianCube.Hom.exists_apex_eq X Y g
    exact ⟨a, Subtype.ext ha⟩
  · exact CartesianCube.Hom.ext_apex (congrArg Subtype.val h)

/-- If `p` is a fibred category, the apex functor `Fcomp ⥤ F(D)` is an equivalence. -/
theorem apexFunctor_isEquivalence [p.IsFibered] : (apexFunctor p sq sq₃).IsEquivalence where
  faithful := apexFunctor_fullyFaithful.2
  full := apexFunctor_fullyFaithful.1
  essSurj := ⟨fun ξ => by
    obtain ⟨X, hX⟩ := CartesianCube.exists_apex_eq sq sq₃ ξ.1 ξ.2
    exact ⟨X, ⟨eqToIso (Subtype.ext hX)⟩⟩⟩

/-! ### The forgetful functor -/

/-- The forgetful functor remembers the vertices away from the apex: two cubes with isomorphic
images have isomorphic objects over every `Dᵢ`. -/
theorem forget_obj_iso {X Y : CartesianCube p sq sq₃}
    (e : CartesianCube.forget.obj X ≅ CartesianCube.forget.obj Y) (i : ι) :
    Nonempty (X.obj₁ i ≅ Y.obj₁ i) :=
  ⟨⟨DescentData.Hom.hom₁ e.hom i, DescentData.Hom.hom₁ e.inv i,
    congrArg (fun a => DescentData.Hom.hom₁ a i) e.hom_inv_id,
    congrArg (fun a => DescentData.Hom.hom₁ a i) e.inv_hom_id⟩⟩

/-- If `p` is faithful, so is the forgetful functor. -/
theorem forget_faithful_of_faithful [p.Faithful] :
    (CartesianCube.forget : CartesianCube p sq sq₃ ⥤ DescentData p sq sq₃).Faithful :=
  ⟨fun {X Y} a b _ => (cartesianCube_hom_subsingleton X Y).elim a b⟩

end General

section Identity

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {ι : Type w} {D : 𝒮} {U : ι → 𝒮} {f : ∀ i, U i ⟶ D}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

/-! ### The identity functor: the cube of overlaps itself -/

/-- Example: for the identity functor of `𝒮` the cube of overlaps is a cube over itself, with
`ξ = D`, `ξᵢ = Dᵢ`, `ξᵢⱼ = Dᵢⱼ`, `ξᵢⱼₖ = Dᵢⱼₖ` and the projections as arrows. -/
def idCube : CartesianCube (𝟭 𝒮) sq sq₃ where
  obj₁ := U
  obj₂ i j := (sq i j).pullback
  obj₃ i j k := (sq₃ i j k).pullback
  fst i j := (sq i j).p₁
  snd i j := (sq i j).p₂
  p₁₂ i j k := (sq₃ i j k).p₁₂
  p₁₃ i j k := (sq₃ i j k).p₁₃
  p₂₃ i j k := (sq₃ i j k).p₂₃
  isCartesian_fst i j := isStronglyCartesian_map_of_fullyFaithful (𝟭 𝒮) (sq i j).p₁
  isCartesian_snd i j := isStronglyCartesian_map_of_fullyFaithful (𝟭 𝒮) (sq i j).p₂
  isCartesian_p₁₂ i j k := isStronglyCartesian_map_of_fullyFaithful (𝟭 𝒮) (sq₃ i j k).p₁₂
  isCartesian_p₁₃ i j k := isStronglyCartesian_map_of_fullyFaithful (𝟭 𝒮) (sq₃ i j k).p₁₃
  isCartesian_p₂₃ i j k := isStronglyCartesian_map_of_fullyFaithful (𝟭 𝒮) (sq₃ i j k).p₂₃
  comm₁ i j k := by simp
  comm₂ i j k := by simp
  comm₃ i j k := by simp
  apex := D
  leg := f
  apex_over := rfl
  isCartesian_leg i := isStronglyCartesian_map_of_fullyFaithful (𝟭 𝒮) (f i)
  comm₀ i j := (sq i j).condition

/-- Over every family there are a cube and a descent datum for the identity functor. -/
theorem nonempty_cartesianCube_id :
    Nonempty (CartesianCube (𝟭 𝒮) sq sq₃) ∧ Nonempty (DescentData (𝟭 𝒮) sq sq₃) :=
  ⟨⟨idCube sq sq₃⟩, ⟨(idCube sq sq₃).toDescentData⟩⟩

/-- For the identity functor the forgetful functor `Fcomp ⥤ Fdesc` is an equivalence, over every
family: a descent datum is completed by the apex `D` and the legs `Dᵢ ⟶ D`. -/
theorem forget_isEquivalence_id :
    (CartesianCube.forget : CartesianCube (𝟭 𝒮) sq sq₃ ⥤ DescentData (𝟭 𝒮) sq sq₃).IsEquivalence
    where
  faithful := forget_faithful_of_faithful
  full := ⟨fun {X Y} a => by
    change X.toDescentData ⟶ Y.toDescentData at a
    have hXY : X.apex = Y.apex := X.apex_over.trans Y.apex_over.symm
    have : (𝟭 𝒮).IsHomLift (𝟙 D) (eqToHom hXY) :=
      IsHomLift.eqToHom_domain_lift_id hXY X.apex_over
    have := DescentData.Hom.isHomLift₁ a
    have := X.isCartesian_leg
    have := Y.isCartesian_leg
    exact ⟨⟨a, eqToHom hXY, inferInstance, fun i =>
      IsHomLift.hom_eq_of_faithful (p := 𝟭 𝒮) (f i) _ _⟩,
      rfl⟩⟩
  essSurj := ⟨fun Y => by
    have := Y.isCartesian_fst
    have := Y.isCartesian_snd
    have hf : ∀ i, (𝟭 𝒮).IsStronglyCartesian (f i) (f i) := fun i =>
      isStronglyCartesian_map_of_fullyFaithful (𝟭 𝒮) (f i)
    have hl : ∀ i, (𝟭 𝒮).IsStronglyCartesian (f i) (eqToHom (Y.obj₁_over i) ≫ f i) := fun i =>
      IsStronglyCartesian.eqToHom_comp (f i) (f i) _
    refine ⟨⟨Y, D, fun i => eqToHom (Y.obj₁_over i) ≫ f i, rfl, hl, fun i j => ?_⟩, ⟨Iso.refl _⟩⟩
    have : (𝟭 𝒮).IsHomLift ((sq i j).p₁ ≫ f i) (Y.snd i j ≫ eqToHom (Y.obj₁_over j) ≫ f j) := by
      rw [(sq i j).condition]
      infer_instance
    exact IsHomLift.hom_eq_of_faithful (p := 𝟭 𝒮) ((sq i j).p₁ ≫ f i) _ _⟩

end Identity

section Group

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {G : Type v₂} [Group G]
  {ι : Type w} {D : 𝒮} {U : ι → 𝒮} {f : ∀ i, U i ⟶ D}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

/-! ### The product `𝒮 × B(G)` over `𝒮`: descent data are cocycles -/

/-- In a descent datum of `𝒮 × 𝒟` over `𝒮` every arrow has an invertible second component: a
diagram over the cube of overlaps with a non-invertible one is not a descent datum. -/
theorem descentData_prod_isIso {𝒟 : Type u₂} [Category.{v₂} 𝒟]
    (X : DescentData (Prod.fst 𝒮 𝒟) sq sq₃) (i j k : ι) :
    IsIso (X.fst i j).2 ∧ IsIso (X.snd i j).2 ∧ IsIso (X.p₁₂ i j k).2 ∧
      IsIso (X.p₁₃ i j k).2 ∧ IsIso (X.p₂₃ i j k).2 :=
  have := X.isCartesian_fst i j
  have := X.isCartesian_snd i j
  have := X.isCartesian_p₁₂ i j k
  have := X.isCartesian_p₁₃ i j k
  have := X.isCartesian_p₂₃ i j k
  ⟨isIso_snd_of_isStronglyCartesian_prodFst (sq i j).p₁ _,
    isIso_snd_of_isStronglyCartesian_prodFst (sq i j).p₂ _,
    isIso_snd_of_isStronglyCartesian_prodFst (sq₃ i j k).p₁₂ _,
    isIso_snd_of_isStronglyCartesian_prodFst (sq₃ i j k).p₁₃ _,
    isIso_snd_of_isStronglyCartesian_prodFst (sq₃ i j k).p₂₃ _⟩

/-- The transition elements `ξᵢ ⟶ ξᵢⱼ ⟶ ξⱼ` of a descent datum of `𝒮 × B(G)` satisfy the cocycle
identity. -/
theorem descentData_cocycle (X : DescentData (Prod.fst 𝒮 (SingleObj G)) sq sq₃) (i j k : ι) :
    ((X.snd j k).2 : G) * ((X.fst j k).2 : G)⁻¹ * (((X.snd i j).2 : G) * ((X.fst i j).2 : G)⁻¹) =
      ((X.snd i k).2 : G) * ((X.fst i k).2 : G)⁻¹ := by
  have h₁ : ((X.fst i j).2 : G) * ((X.p₁₂ i j k).2 : G) =
      ((X.fst i k).2 : G) * ((X.p₁₃ i j k).2 : G) := congrArg _root_.Prod.snd (X.comm₁ i j k)
  have h₂ : ((X.snd i j).2 : G) * ((X.p₁₂ i j k).2 : G) =
      ((X.fst j k).2 : G) * ((X.p₂₃ i j k).2 : G) := congrArg _root_.Prod.snd (X.comm₂ i j k)
  have h₃ : ((X.snd i k).2 : G) * ((X.p₁₃ i j k).2 : G) =
      ((X.snd j k).2 : G) * ((X.p₂₃ i j k).2 : G) := congrArg _root_.Prod.snd (X.comm₃ i j k)
  rw [eq_mul_inv_of_mul_eq h₁, eq_mul_inv_of_mul_eq h₂, eq_mul_inv_of_mul_eq h₃]
  group

/-- The transition elements of a cube of `𝒮 × B(G)` are the coboundary of its legs. -/
theorem cartesianCube_coboundary (X : CartesianCube (Prod.fst 𝒮 (SingleObj G)) sq sq₃)
    (i j : ι) :
    ((X.snd i j).2 : G) * ((X.fst i j).2 : G)⁻¹ = ((X.leg j).2 : G)⁻¹ * ((X.leg i).2 : G) := by
  have h : ((X.leg i).2 : G) * ((X.fst i j).2 : G) = ((X.leg j).2 : G) * ((X.snd i j).2 : G) :=
    congrArg _root_.Prod.snd (X.comm₀ i j)
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, inv_mul_cancel_left]

/-- The arrow of `𝒮 × B(G)` with first component `u` and second component `g`. -/
abbrev arrow {R S : 𝒮} (u : R ⟶ S) (g : G) :
    (R, SingleObj.star G) ⟶ (S, SingleObj.star G) :=
  Prod.mkHom u g

/-- Every arrow of `𝒮 × B(G)` is strongly cartesian over its first component. -/
theorem isStronglyCartesian_arrow {R S : 𝒮} (u : R ⟶ S) (g : G) :
    (Prod.fst 𝒮 (SingleObj G)).IsStronglyCartesian u (arrow u g) :=
  isStronglyCartesian_prodFst_of_isIso (arrow u g)

/-- Example: the descent datum of `𝒮 × B(G)` glued by a cocycle `g`: all objects are the point
of `B(G)` over the cube of overlaps, the arrow `ξᵢⱼ ⟶ ξⱼ` has second component `g i j`. -/
def cocycleDescentData (g : ι → ι → G) (hg : ∀ i j k, g j k * g i j = g i k) :
    DescentData (Prod.fst 𝒮 (SingleObj G)) sq sq₃ where
  obj₁ i := (U i, SingleObj.star G)
  obj₂ i j := ((sq i j).pullback, SingleObj.star G)
  obj₃ i j k := ((sq₃ i j k).pullback, SingleObj.star G)
  fst i j := arrow (sq i j).p₁ 1
  snd i j := arrow (sq i j).p₂ (g i j)
  p₁₂ i j k := arrow (sq₃ i j k).p₁₂ 1
  p₁₃ i j k := arrow (sq₃ i j k).p₁₃ 1
  p₂₃ i j k := arrow (sq₃ i j k).p₂₃ (g i j)
  isCartesian_fst i j := isStronglyCartesian_arrow _ _
  isCartesian_snd i j := isStronglyCartesian_arrow _ _
  isCartesian_p₁₂ i j k := isStronglyCartesian_arrow _ _
  isCartesian_p₁₃ i j k := isStronglyCartesian_arrow _ _
  isCartesian_p₂₃ i j k := isStronglyCartesian_arrow _ _
  comm₁ i j k := Prod.ext (by simp) rfl
  comm₂ i j k := Prod.ext (by simp) ((mul_one (g i j)).trans (one_mul (g i j)).symm)
  comm₃ i j k := Prod.ext (by simp) ((mul_one (g i k)).trans (hg i j k).symm)

/-- Every cocycle with values in `G` is the family of transition elements of a descent datum of
`𝒮 × B(G)`. -/
theorem exists_descentData_cocycle (g : ι → ι → G) (hg : ∀ i j k, g j k * g i j = g i k) :
    ∃ X : DescentData (Prod.fst 𝒮 (SingleObj G)) sq sq₃,
      ∀ i j, ((X.snd i j).2 : G) * ((X.fst i j).2 : G)⁻¹ = g i j :=
  ⟨cocycleDescentData sq sq₃ g hg, fun i j => by
    show g i j * (1 : G)⁻¹ = g i j
    rw [inv_one, mul_one]⟩

/-- A family `g` with `l j * g i j = l i` for some `l` is a cocycle. -/
theorem cocycle_of_coboundary {g : ι → ι → G} {l : ι → G} (h : ∀ i j, l j * g i j = l i)
    (i j k : ι) : g j k * g i j = g i k :=
  mul_left_cancel (a := l k) (by rw [← mul_assoc, h j k, h i j, h i k])

/-- Example: the cube of `𝒮 × B(G)` with apex `(D, ∗)` whose legs have second components `l i`,
over the descent datum glued by a cocycle `g` with `l j * g i j = l i`. -/
def cocycleCube (g : ι → ι → G) (l : ι → G) (h : ∀ i j, l j * g i j = l i) :
    CartesianCube (Prod.fst 𝒮 (SingleObj G)) sq sq₃ where
  toDescentData := cocycleDescentData sq sq₃ g (cocycle_of_coboundary h)
  apex := (D, SingleObj.star G)
  leg i := arrow (f i) (l i)
  apex_over := rfl
  isCartesian_leg _ := isStronglyCartesian_arrow _ _
  comm₀ i j := Prod.ext (sq i j).condition ((mul_one (l i)).trans (h i j).symm)

/-- Example: the morphism between two cocycle descent data whose components over `Dᵢ`, `Dᵢⱼ`
and `Dᵢⱼₖ` have second component `s i`. -/
def cocycleHom {g g' : ι → ι → G} (hg : ∀ i j k, g j k * g i j = g i k)
    (hg' : ∀ i j k, g' j k * g' i j = g' i k) (s : ι → G)
    (h : ∀ i j, g' i j * s i = s j * g i j) :
    cocycleDescentData sq sq₃ g hg ⟶ cocycleDescentData sq sq₃ g' hg' where
  hom₁ i := arrow (𝟙 (U i)) (s i)
  hom₂ i j := arrow (𝟙 (sq i j).pullback) (s i)
  hom₃ i j k := arrow (𝟙 (sq₃ i j k).pullback) (s i)
  isHomLift₁ i := (isStronglyCartesian_arrow (𝟙 (U i)) (s i)).toIsHomLift
  fst i _ := Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((one_mul (s i)).trans (mul_one (s i)).symm)
  snd i j := Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) (h i j)
  p₁₂ i _ _ := Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((one_mul (s i)).trans (mul_one (s i)).symm)
  p₁₃ i _ _ := Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((one_mul (s i)).trans (mul_one (s i)).symm)
  p₂₃ i j _ := Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) (h i j)

/-- Example: the morphism between two cocycle cubes with second components `s i` away from the
apex and `t` at the apex. -/
def cocycleCubeHom {g g' : ι → ι → G} {l l' : ι → G} (h : ∀ i j, l j * g i j = l i)
    (h' : ∀ i j, l' j * g' i j = l' i) (s : ι → G) (t : G) (hs : ∀ i, l' i * s i = t * l i) :
    cocycleCube sq sq₃ g l h ⟶ cocycleCube sq sq₃ g' l' h' where
  toHom := cocycleHom sq sq₃ (cocycle_of_coboundary h) (cocycle_of_coboundary h') s fun i j =>
    mul_left_cancel (a := l' j) (by
      rw [← mul_assoc, h' i j, hs i, ← mul_assoc, hs j, mul_assoc, h i j])
  apex := arrow (𝟙 D) t
  isHomLift_apex := (isStronglyCartesian_arrow (𝟙 D) t).toIsHomLift
  leg i := Prod.ext ((Category.id_comp (f i)).trans (Category.comp_id (f i)).symm) (hs i)

/-! ### The constant cube of `𝒮 × B(G)` and its gauge transformations -/

/-- Example: the constant cube of `𝒮 × B(G)`: apex `(D, ∗)`, every arrow the projection with
second component `1`. -/
def constCube (G : Type v₂) [Group G] : CartesianCube (Prod.fst 𝒮 (SingleObj G)) sq sq₃ :=
  cocycleCube sq sq₃ (fun _ _ => 1) (fun _ => 1) fun _ _ => mul_one 1

/-- Example: the gauge transformation of the constant cube by `t`: every component is the
identity with second component `t`. -/
def gauge (t : G) : constCube sq sq₃ G ⟶ constCube sq sq₃ G :=
  cocycleCubeHom sq sq₃ _ _ (fun _ => t) t fun _ => (one_mul t).trans (mul_one t).symm

/-- Gauge transformations compose as in `B(G)`, and the one by `1` is the identity. -/
theorem gauge_comp_one (t t' : G) :
    gauge sq sq₃ t ≫ gauge sq sq₃ t' = gauge sq sq₃ (t' * t) ∧
      gauge sq sq₃ (1 : G) = 𝟙 (constCube sq sq₃ G) :=
  ⟨CartesianCube.Hom.ext_apex (Prod.ext (Category.id_comp (𝟙 D)) rfl),
    CartesianCube.Hom.ext_apex rfl⟩

/-- Distinct elements give distinct gauge transformations. -/
theorem gauge_injective : Function.Injective (gauge (G := G) sq sq₃) := fun _ _ h =>
  congrArg (fun a : constCube sq sq₃ G ⟶ constCube sq sq₃ G =>
    ((CartesianCube.Hom.apex a).2 : G)) h

/-- Every endomorphism of the constant cube is the gauge transformation by exactly one element of
`G`. -/
theorem existsUnique_gauge (a : constCube sq sq₃ G ⟶ constCube sq sq₃ G) :
    ∃! t : G, a = gauge sq sq₃ t := by
  have h₁ : (CartesianCube.Hom.apex a).1 = 𝟙 D :=
    fst_eq_of_isHomLift_prodFst (𝟙 D) (CartesianCube.Hom.apex a)
      (CartesianCube.Hom.isHomLift_apex a)
  exact ⟨(CartesianCube.Hom.apex a).2, CartesianCube.Hom.ext_apex (Prod.ext h₁ rfl),
    fun t ht => by rw [ht]; rfl⟩

/-- If the family has a member, every endomorphism of the constant descent datum is the image of
the gauge transformation by exactly one element of `G`: the components of an endomorphism over
two members of the family agree, being compared on the overlap. -/
theorem existsUnique_gauge_toHom [Nonempty ι]
    (a : (constCube sq sq₃ G).toDescentData ⟶ (constCube sq sq₃ G).toDescentData) :
    ∃! t : G, a = CartesianCube.Hom.toHom (gauge sq sq₃ t) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h₁ : ∀ i, (DescentData.Hom.hom₁ a i).1 = 𝟙 (U i) := fun i =>
    fst_eq_of_isHomLift_prodFst (𝟙 (U i)) (DescentData.Hom.hom₁ a i)
      (DescentData.Hom.isHomLift₁ a i)
  have h₂ : ∀ i, ((DescentData.Hom.hom₁ a i).2 : G) = (DescentData.Hom.hom₁ a i₀).2 := fun i => by
    have e₁ : (1 : G) * ((DescentData.Hom.hom₂ a i i₀).2 : G) =
        ((DescentData.Hom.hom₁ a i).2 : G) * 1 :=
      congrArg _root_.Prod.snd (DescentData.Hom.fst a i i₀)
    have e₂ : (1 : G) * ((DescentData.Hom.hom₂ a i i₀).2 : G) =
        ((DescentData.Hom.hom₁ a i₀).2 : G) * 1 :=
      congrArg _root_.Prod.snd (DescentData.Hom.snd a i i₀)
    rw [← mul_one ((DescentData.Hom.hom₁ a i).2 : G), ← e₁, e₂, mul_one]
  refine ⟨(DescentData.Hom.hom₁ a i₀).2, DescentData.Hom.ext_hom₁ fun i =>
    Prod.ext (h₁ i) (h₂ i), fun t ht => ?_⟩
  rw [ht]
  rfl

/-- If the family has a member, the forgetful functor is bijective on the endomorphisms of the
constant cube. -/
theorem forget_map_bijective_constCube [Nonempty ι] :
    Function.Bijective
      (fun a : constCube sq sq₃ G ⟶ constCube sq sq₃ G => CartesianCube.forget.map a) := by
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · obtain ⟨t, rfl, -⟩ := existsUnique_gauge sq sq₃ a
    obtain ⟨t', rfl, -⟩ := existsUnique_gauge sq sq₃ b
    obtain ⟨u, -, hu⟩ := existsUnique_gauge_toHom sq sq₃ (CartesianCube.forget.map (gauge sq sq₃ t))
    rw [hu t rfl, hu t' h]
  · obtain ⟨t, ht, -⟩ := existsUnique_gauge_toHom sq sq₃ b
    exact ⟨gauge sq sq₃ t, ht.symm⟩

/-- Over the empty family the forgetful functor is not faithful when `G` is not trivial: all
gauge transformations of the constant cube have the same image. -/
theorem not_faithful_forget_of_isEmpty [IsEmpty ι] [Nontrivial G] :
    ¬ (CartesianCube.forget :
      CartesianCube (Prod.fst 𝒮 (SingleObj G)) sq sq₃ ⥤ DescentData _ sq sq₃).Faithful := by
  intro hF
  obtain ⟨t, ht⟩ := exists_ne (1 : G)
  exact ht (gauge_injective sq sq₃ (hF.map_injective
    (DescentData.Hom.ext_hom₁ fun i => isEmptyElim i)))

end Group

section Semilattice

variable {α : Type u₁} [SemilatticeInf α]

/-- In a semilattice, seen as a category, the meet of two elements is their pullback over any
common upper bound. -/
def infPullback {a b s : α} (f₁ : a ⟶ s) (f₂ : b ⟶ s) : ChosenPullback f₁ f₂ where
  pullback := a ⊓ b
  p₁ := homOfLE inf_le_left
  p₂ := homOfLE inf_le_right
  condition := Subsingleton.elim _ _
  isLimit := PullbackCone.IsLimit.mk _
    (fun t => homOfLE (le_inf (leOfHom t.fst) (leOfHom t.snd)))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _)

/-- In a semilattice the triple overlap of three elements over a common upper bound is the meet
of the two overlaps `a ⊓ b` and `b ⊓ c`. -/
def infPullback₃ {a b c s : α} (f₁ : a ⟶ s) (f₂ : b ⟶ s) (f₃ : c ⟶ s) :
    ChosenPullback₃ (infPullback f₁ f₂) (infPullback f₂ f₃) (infPullback f₁ f₃) where
  chosenPullback := infPullback _ _
  l :=
    { f := homOfLE (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
      f_p₁ := Subsingleton.elim _ _
      f_p₂ := Subsingleton.elim _ _
      f_p := Subsingleton.elim _ _ }

end Semilattice

section HalfLines

/-! ### The cover of the real line by two half-lines -/

/-- The half-lines `(-∞, 1)` and `(0, ∞)`, indexed by `false` and `true`. -/
def halfLine : Bool → Opens ℝ
  | false => ⟨Set.Iio 1, isOpen_Iio⟩
  | true => ⟨Set.Ioi 0, isOpen_Ioi⟩

/-- The inclusion of a half-line into the line. -/
def halfLineIncl (i : Bool) : halfLine i ⟶ (⊤ : Opens ℝ) :=
  homOfLE le_top

/-- The two half-lines cover the line, and neither of them is the whole line. -/
theorem iSup_halfLine : (⨆ i, halfLine i = ⊤) ∧ ∀ i, halfLine i ≠ ⊤ := by
  refine ⟨eq_top_iff.2 fun x _ => ?_, fun i h => ?_⟩
  · rw [Opens.mem_iSup]
    by_cases hx : 0 < x
    · exact ⟨true, hx⟩
    · exact ⟨false, show x < 1 by linarith [not_lt.1 hx]⟩
  · cases i
    · exact lt_irrefl (1 : ℝ) (show (1 : ℝ) ∈ halfLine false from h ▸ trivial)
    · exact lt_irrefl (0 : ℝ) (show (0 : ℝ) ∈ halfLine true from h ▸ trivial)

/-- The overlaps of the half-lines: intersections. -/
def halfLineSq (i j : Bool) : ChosenPullback (halfLineIncl i) (halfLineIncl j) :=
  infPullback _ _

/-- The triple overlaps of the half-lines. -/
def halfLineSq₃ (i j k : Bool) :
    ChosenPullback₃ (halfLineSq i j) (halfLineSq j k) (halfLineSq i k) :=
  infPullback₃ _ _ _

/-- The source's example: the constant cube of `Opens ℝ × B(ℤ)` over `Opens ℝ` for the cover of
the line by `(-∞, 1)` and `(0, ∞)`. -/
def halfLineCube :
    CartesianCube (Prod.fst (Opens ℝ) (SingleObj (Multiplicative ℤ))) halfLineSq halfLineSq₃ :=
  constCube halfLineSq halfLineSq₃ (Multiplicative ℤ)

/-- The constant cube has apex `(ℝ, ∗)` and, over a half-line or an overlap, the object
`(Dᵢ, ∗)` or `(Dᵢ ∩ Dⱼ, ∗)`. -/
theorem halfLineCube_obj (i j : Bool) :
    halfLineCube.apex = (⊤, SingleObj.star (Multiplicative ℤ)) ∧
      halfLineCube.obj₁ i = (halfLine i, SingleObj.star (Multiplicative ℤ)) ∧
      halfLineCube.obj₂ i j = (halfLine i ⊓ halfLine j, SingleObj.star (Multiplicative ℤ)) :=
  ⟨rfl, rfl, rfl⟩

/-- The source's example: the gauge transformation of the constant cube by `n ∈ ℤ`. -/
def halfLineGauge (n : ℤ) : halfLineCube ⟶ halfLineCube :=
  gauge halfLineSq halfLineSq₃ (Multiplicative.ofAdd n)

/-- The gauge transformation by `1 ∈ ℤ` is not the identity; gauge transformations compose by
adding the integers. -/
theorem halfLineGauge_one_ne_id_add (m n : ℤ) :
    halfLineGauge 1 ≠ 𝟙 halfLineCube ∧
      halfLineGauge m ≫ halfLineGauge n = halfLineGauge (m + n) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' : gauge halfLineSq halfLineSq₃ (Multiplicative.ofAdd (1 : ℤ)) =
        gauge halfLineSq halfLineSq₃ 1 :=
      h.trans (gauge_comp_one halfLineSq halfLineSq₃ (1 : Multiplicative ℤ) 1).2.symm
    exact absurd (Multiplicative.ofAdd.injective (a₁ := (1 : ℤ)) (a₂ := 0)
      (gauge_injective _ _ h')) one_ne_zero
  · rw [add_comm]
    exact (gauge_comp_one halfLineSq halfLineSq₃ _ _).1

/-- The endomorphisms of the constant cube are the gauge transformations by the integers, each
counted once. -/
theorem existsUnique_halfLineGauge (a : halfLineCube ⟶ halfLineCube) :
    ∃! n : ℤ, a = halfLineGauge n := by
  obtain ⟨t, ht, hu⟩ := existsUnique_gauge halfLineSq halfLineSq₃ a
  exact ⟨Multiplicative.toAdd t, ht, fun n hn => congrArg Multiplicative.toAdd (hu _ hn)⟩

/-- The endomorphisms of the constant descent datum are the images of the gauge transformations
by the integers, each counted once: the forgetful functor is bijective on the endomorphisms of
the constant cube. -/
theorem forget_map_bijective_halfLine :
    Function.Bijective
      (fun a : halfLineCube ⟶ halfLineCube => CartesianCube.forget.map a) :=
  forget_map_bijective_constCube halfLineSq halfLineSq₃

/-- Over the empty family of open subsets of the line the forgetful functor of `Opens ℝ × B(ℤ)`
is not faithful: the cube is the apex `(ℝ, ∗)` alone, with endomorphisms `ℤ`, and the descent
datum is empty. -/
theorem not_faithful_forget_empty :
    ¬ (CartesianCube.forget : CartesianCube (ι := PEmpty.{1}) (D := (⊤ : Opens ℝ))
        (U := fun i => i.elim) (f := fun i => i.elim)
        (Prod.fst (Opens ℝ) (SingleObj (Multiplicative ℤ))) (fun i _ => i.elim)
        (fun i _ _ => i.elim) ⥤ DescentData _ _ _).Faithful :=
  not_faithful_forget_of_isEmpty _ _

/-- The inclusion of the proper open subsets of the line into all open subsets: a category over
`Opens ℝ` with no object over the whole line. -/
def properIncl : {V : Opens ℝ // V ≠ ⊤} ⥤ Opens ℝ :=
  (Subtype.mono_coe fun V : Opens ℝ => V ≠ ⊤).functor

/-- Every arrow between proper opens is strongly cartesian over the inclusion of their images. -/
theorem properIncl_isStronglyCartesian {a b : {V : Opens ℝ // V ≠ ⊤}} (φ : a ⟶ b)
    (u : a.1 ⟶ b.1) : properIncl.IsStronglyCartesian u φ := by
  have : properIncl.Full := ⟨fun g => ⟨homOfLE (leOfHom g), Subsingleton.elim _ _⟩⟩
  have : properIncl.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  obtain rfl : u = properIncl.map φ := Subsingleton.elim _ _
  exact isStronglyCartesian_map_of_fullyFaithful properIncl φ

/-- The half-lines and their overlaps form a descent datum of proper opens. -/
def properDescentData : DescentData properIncl halfLineSq halfLineSq₃ where
  obj₁ i := ⟨halfLine i, iSup_halfLine.2 i⟩
  obj₂ i j := ⟨halfLine i ⊓ halfLine j, ne_top_of_le_ne_top (iSup_halfLine.2 i) inf_le_left⟩
  obj₃ i j k := ⟨halfLine i ⊓ halfLine j ⊓ (halfLine j ⊓ halfLine k),
    ne_top_of_le_ne_top (iSup_halfLine.2 i) (inf_le_left.trans inf_le_left)⟩
  fst i j := homOfLE (show halfLine i ⊓ halfLine j ≤ halfLine i from inf_le_left)
  snd i j := homOfLE (show halfLine i ⊓ halfLine j ≤ halfLine j from inf_le_right)
  p₁₂ i j k := homOfLE
    (show halfLine i ⊓ halfLine j ⊓ (halfLine j ⊓ halfLine k) ≤ halfLine i ⊓ halfLine j from
      inf_le_left)
  p₁₃ i j k := homOfLE
    (show halfLine i ⊓ halfLine j ⊓ (halfLine j ⊓ halfLine k) ≤ halfLine i ⊓ halfLine k from
      le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  p₂₃ i j k := homOfLE
    (show halfLine i ⊓ halfLine j ⊓ (halfLine j ⊓ halfLine k) ≤ halfLine j ⊓ halfLine k from
      inf_le_right)
  isCartesian_fst _ _ := properIncl_isStronglyCartesian _ _
  isCartesian_snd _ _ := properIncl_isStronglyCartesian _ _
  isCartesian_p₁₂ _ _ _ := properIncl_isStronglyCartesian _ _
  isCartesian_p₁₃ _ _ _ := properIncl_isStronglyCartesian _ _
  isCartesian_p₂₃ _ _ _ := properIncl_isStronglyCartesian _ _
  comm₁ _ _ _ := Subsingleton.elim _ _
  comm₂ _ _ _ := Subsingleton.elim _ _
  comm₃ _ _ _ := Subsingleton.elim _ _

/-- Non-example: over the cover of the line by the half-lines there is a descent datum of proper
opens but no cube, since no proper open lies over the line; so the forgetful functor is not
essentially surjective. -/
theorem isEmpty_cartesianCube_proper :
    Nonempty (DescentData properIncl halfLineSq halfLineSq₃) ∧
      IsEmpty (CartesianCube properIncl halfLineSq halfLineSq₃) ∧
      ¬ (CartesianCube.forget :
        CartesianCube properIncl halfLineSq halfLineSq₃ ⥤ DescentData _ _ _).EssSurj := by
  have h : IsEmpty (CartesianCube properIncl halfLineSq halfLineSq₃) :=
    isEmpty_cartesianCube_of_fiber fun ξ => ξ.2
  exact ⟨⟨properDescentData⟩, h, fun hF => h.false (hF.mem_essImage properDescentData).witness⟩

/-- Non-example: a family of opens having the whole line as a member carries no descent datum of
proper opens. -/
theorem isEmpty_descentData_proper_top :
    IsEmpty (DescentData properIncl (fun _ _ : Unit => infPullback (𝟙 (⊤ : Opens ℝ)) (𝟙 ⊤))
      fun _ _ _ => infPullback₃ _ _ _) :=
  ⟨fun X => (X.obj₁ ()).2 (X.obj₁_over ())⟩

end HalfLines

section ForgetValues

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}
  {ι : Type w} {D : 𝒮} {U : ι → 𝒮} {f : ∀ i, U i ⟶ D}
  {sq : ∀ i j, ChosenPullback (f i) (f j)}
  {sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)}

/-! ### The values of the forgetful functor -/

/-- The forgetful functor keeps the seven vertices of a cube other than the apex and the arrows
between them, and the components of a morphism at these vertices. -/
theorem forget_obj_map {X Y : CartesianCube p sq sq₃} (a : X ⟶ Y) (i j k : ι) :
    (CartesianCube.forget.obj X).obj₁ i = X.obj₁ i ∧
      (CartesianCube.forget.obj X).obj₂ i j = X.obj₂ i j ∧
      (CartesianCube.forget.obj X).obj₃ i j k = X.obj₃ i j k ∧
      DescentData.Hom.hom₁ (CartesianCube.forget.map a) i =
        DescentData.Hom.hom₁ (CartesianCube.Hom.toHom a) i ∧
      DescentData.Hom.hom₂ (CartesianCube.forget.map a) i j =
        DescentData.Hom.hom₂ (CartesianCube.Hom.toHom a) i j ∧
      DescentData.Hom.hom₃ (CartesianCube.forget.map a) i j k =
        DescentData.Hom.hom₃ (CartesianCube.Hom.toHom a) i j k :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The forgetful functor keeps the arrows of a cube that do not end at the apex. -/
theorem forget_obj_arrows (X : CartesianCube p sq sq₃) (i j k : ι) :
    (CartesianCube.forget.obj X).fst i j = X.fst i j ∧
      (CartesianCube.forget.obj X).snd i j = X.snd i j ∧
      (CartesianCube.forget.obj X).p₁₂ i j k = X.p₁₂ i j k ∧
      (CartesianCube.forget.obj X).p₁₃ i j k = X.p₁₃ i j k ∧
      (CartesianCube.forget.obj X).p₂₃ i j k = X.p₂₃ i j k :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end ForgetValues

end CategoryTheory.Functor.StackSanity
