import Canon.Geometry.Manifold.RiemannSurface.OpenClosed
import Canon.Geometry.Manifold.RiemannSurface.GradedLocalSystem.Monoidal
import Canon.Topology.Sheaves.LocalSystem.Sanity
import Canon.Lemmas.RiemannSurface.SphereFourDiscs
import Canon.Lemmas.RiemannSurface.BoundaryCircles
import Canon.Lemmas.RiemannSurface.OpenMapping
import Canon.Lemmas.Topology.Sheaves.Frame
import Mathlib.Algebra.Field.NegOnePow

/-!
# Tests for spaces with graded local systems

The objects are pairs `(X, E)` of a space and a `ℤ`-graded local system, the morphisms pairs of
a continuous map `f` and a degree-preserving map `E → f*F`, and the symmetry of the tensor
product carries the Koszul sign `(-1)^{pq}`.  The tests build the two examples of the entry, the
circle with the constant system `ℚ²` in every degree and its double cover `z ↦ z²` with the
canonical map, read off stalks, base maps and composites, and separate the three notions from
nearby wrong ones: systems with finite stalks only, constant systems only, systems in degrees
`≥ 0` only, sheaves whose stalks change their rank, morphisms that are isomorphisms on stalks,
that send every section of `E` to one section of `F`, or that forget the degree, and signs
`(-1)^{p+q}` or `(-1)^p`.
-/

noncomputable section

namespace GradedSpaceWithLocalSystem.Sanity

open CategoryTheory TopologicalSpace Opposite SheavesLocalSystemRouteModels

universe u

variable {K : Type u} [Field K]

/-! ### Objects -/

/-- The space `X` with the constant local system of value `V d` in degree `d`. -/
def const (X : TopCat.{u}) (V : ℤ → ModuleCat.{u} K) : GradedSpaceWithLocalSystem K :=
  ⟨X, fun d => constLocallyConstantSheaf X (V d),
    fun _ => ⟨⊤, trivial, fun d => isConstant_sheafRestrict_constSheaf X ⊤ (V d)⟩⟩

/-- The stalk in degree `d` of the constant graded local system is `V d`. -/
def constStalkEquiv (X : TopCat.{u}) (V : ℤ → ModuleCat.{u} K) (d : ℤ) (x : X) :
    ((const X V).system d).sheaf.presheaf.stalk x ≃ₗ[K] V d :=
  (constSheafStalkIso X (V d) x).toLinearEquiv

/-- The space `X` with the constant local system `ℚ^(r d)` in degree `d`. -/
def ofRank (X : TopCat.{0}) (r : ℤ → ℕ) : GradedSpaceWithLocalSystem ℚ :=
  const X fun d => ModuleCat.of ℚ (Fin (r d) → ℚ)

/-- The stalks of `ofRank X r` in degree `d` have dimension `r d`. -/
theorem finrank_stalk_ofRank (X : TopCat.{0}) (r : ℤ → ℕ) (d : ℤ) (x : X) :
    Module.finrank ℚ (((ofRank X r).system d).sheaf.presheaf.stalk x) = r d :=
  (constStalkEquiv X _ d x).finrank_eq.trans (Module.finrank_fin_fun ℚ)

/-- The entry's first example: the circle with the constant rank two `ℚ` local system in every
degree. -/
def circleRankTwo : GradedSpaceWithLocalSystem ℚ :=
  ofRank circle fun _ => 2

/-- In every degree, positive or negative, and at every point of the circle, the stalk of the
first example has dimension two. -/
theorem finrank_stalk_circleRankTwo (d : ℤ) (z : circle) :
    Module.finrank ℚ ((circleRankTwo.system d).sheaf.presheaf.stalk z) = 2 :=
  finrank_stalk_ofRank circle _ d z

/-- Something that is not a graded local system: on a space whose points are closed, no degree
of a graded local system is the skyscraper sheaf with a nonzero value at a non-isolated point. -/
theorem system_sheaf_ne_skyscraper (A : GradedSpaceWithLocalSystem K) [T1Space A.space] (d : ℤ)
    (p₀ : A.space) [∀ U : Opens A.space, Decidable (p₀ ∈ U)] (hp : ¬IsOpen {p₀})
    (V : ModuleCat.{u} K) [Nontrivial V] : (A.system d).sheaf ≠ skyscraperSheaf p₀ V :=
  fun h => TopCat.LocallyConstantSheaf.not_exists_skyscraper p₀ hp V ⟨A.system d, h⟩

/-- The grading runs over all integers and the degrees are independent: the point carries a
graded local system with `ℚ` in degree `-1` and zero in degree `0`. -/
theorem exists_finrank_stalk_neg_one :
    ∃ (A : GradedSpaceWithLocalSystem ℚ) (x : A.space),
      Module.finrank ℚ ((A.system (-1)).sheaf.presheaf.stalk x) = 1 ∧
        Module.finrank ℚ ((A.system 0).sheaf.presheaf.stalk x) = 0 := by
  refine ⟨ofRank (TopCat.of PUnit.{1}) fun d => if d = -1 then 1 else 0, PUnit.unit, ?_, ?_⟩
  · rw [finrank_stalk_ofRank]
    rfl
  · rw [finrank_stalk_ofRank]
    rfl

/-- The rank of a graded local system is locally constant: every point has a neighbourhood on
which the stalks of degree `d` have the rank of the stalk at the point. -/
theorem exists_nhds_rank_stalk_eq (A : GradedSpaceWithLocalSystem ℚ) (d : ℤ) (x : A.space) :
    ∃ U : Opens A.space, x ∈ U ∧ ∀ y ∈ U,
      Module.rank ℚ ((A.system d).sheaf.presheaf.stalk y) =
        Module.rank ℚ ((A.system d).sheaf.presheaf.stalk x) := by
  obtain ⟨U, hU, hc⟩ := (A.system d).isLocallyConstant x
  obtain ⟨V, ⟨i⟩⟩ := hc.mem_essImage
  have e : ∀ y : U, V ≅ (A.system d).sheaf.presheaf.stalk y.1 := fun y =>
    (constSheafStalkIso (TopCat.of U) V y).symm ≪≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) (X := TopCat.of U) y).mapIso
        ((sheafToPresheaf (Opens.grothendieckTopology U) (ModuleCat.{0} ℚ)).mapIso i) ≪≫
      AlgebraicGeometry.PresheafedSpace.restrictStalkIso (C := ModuleCat.{0} ℚ)
        ⟨A.space, (A.system d).sheaf.presheaf⟩ (f := TopCat.ofHom ⟨_, continuous_subtype_val⟩)
        U.isOpenEmbedding y
  exact ⟨U, hU, fun y hy => ((e ⟨y, hy⟩).symm ≪≫ e ⟨x, hU⟩).toLinearEquiv.rank_eq⟩

/-- One neighbourhood serves all the degrees: near each point the ranks of all the degrees are
constant at once. -/
theorem exists_nhds_forall_rank_stalk_eq (A : GradedSpaceWithLocalSystem ℚ) (x : A.space) :
    ∃ U : Opens A.space, x ∈ U ∧ ∀ d : ℤ, ∀ y ∈ U,
      Module.rank ℚ ((A.system d).sheaf.presheaf.stalk y) =
        Module.rank ℚ ((A.system d).sheaf.presheaf.stalk x) := by
  obtain ⟨U, hU, hc⟩ := A.exists_isConstant x
  refine ⟨U, hU, fun d y hy => ?_⟩
  obtain ⟨φ⟩ := TopCat.Sheaf.nonempty_frame_of_isConstant _ U (hc d)
  exact ((φ.equiv y hy).symm.trans (φ.equiv x hU)).rank_eq

/-- The systems need not be constant: the circle carries a graded local system, of rank two in
every degree, none of whose degrees is a constant sheaf (the direct image of `ℚ` along the double
cover). -/
theorem exists_not_isConstant :
    ∃ A : GradedSpaceWithLocalSystem ℚ, A.space = circle ∧ ∀ d : ℤ,
      (∀ z : A.space, Module.finrank ℚ ((A.system d).sheaf.presheaf.stalk z) = 2) ∧
        ¬(A.system d).sheaf.IsConstant (Opens.grothendieckTopology A.space) :=
  ⟨⟨circle, fun _ => doubleCoverLocallyConstantSheafRow, fun x =>
    let ⟨U, hU, h⟩ := doubleCoverLocallyConstantSheafRow.isLocallyConstant x
    ⟨U, hU, fun _ => h⟩⟩, rfl, fun _ =>
    ⟨doubleCoverLocallyConstantSheafRow_first, doubleCoverLocallyConstantSheafRow_sep⟩⟩

/-- Local systems are locally constant and need not be constant: some graded local system has
a degree that is not a constant sheaf. -/
theorem exists_system_not_isConstant :
    ∃ (A : GradedSpaceWithLocalSystem ℚ) (d : ℤ),
      ¬(A.system d).sheaf.IsConstant (Opens.grothendieckTopology A.space) :=
  ⟨⟨circle, fun _ => doubleCoverLocallyConstantSheafRow, fun x =>
    let ⟨U, hU, h⟩ := doubleCoverLocallyConstantSheafRow.isLocallyConstant x
    ⟨U, hU, fun _ => h⟩⟩, 0,
    doubleCoverLocallyConstantSheafRow_sep⟩

/-- The stalks need not be finite-dimensional: the point carries a graded local system whose
degree zero stalk is not finitely generated. -/
theorem exists_not_finite_stalk :
    ∃ (A : GradedSpaceWithLocalSystem ℚ) (x : A.space),
      ¬Module.Finite ℚ ((A.system 0).sheaf.presheaf.stalk x) := by
  refine ⟨const (TopCat.of PUnit.{1}) fun _ => ModuleCat.of ℚ (ℕ →₀ ℚ), PUnit.unit, fun h => ?_⟩
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.equiv
    (constStalkEquiv (TopCat.of PUnit.{1}) (fun _ => ModuleCat.of ℚ (ℕ →₀ ℚ)) 0 PUnit.unit)
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

/-! ### Morphisms -/

/-- The morphism of constant graded local systems over a continuous map `f`: in every degree the
canonical map `V_X → f*V_Y`, the identity of `V d` on stalks. -/
def constHom {X Y : TopCat.{u}} (f : X ⟶ Y) (V : ℤ → ModuleCat.{u} K) :
    Hom (const X V) (const Y V) :=
  ⟨f, fun d => constHomOver (V d) f⟩

/-- On stalks, read in `V d`, the canonical morphism over `f` is the identity. -/
theorem constStalkEquiv_constHom {X Y : TopCat.{u}} (f : X ⟶ Y) (V : ℤ → ModuleCat.{u} K) (d : ℤ)
    (x : X) (a : ((const X V).system d).sheaf.presheaf.stalk x) :
    constStalkEquiv Y V d (f x) (((constHom f V).toHomOver d).stalkMap x a) =
      constStalkEquiv X V d x a :=
  iso_hom_inv_apply (constSheafStalkIso Y (V d) (f x)) _

/-- The entry's second example: the double cover `z ↦ z²` of the circle with the canonical map
`E → f*E` of the constant rank two system. -/
def doubleCover : Hom circleRankTwo circleRankTwo :=
  constHom circleSq _

/-- The double cover lies over `z ↦ z²`, which identifies `-1` and `1`, and it is bijective on
every stalk in every degree. -/
theorem doubleCover_base_and_stalkMap :
    (∀ z : circle, doubleCover.base z = z ^ 2) ∧ ¬Function.Injective doubleCover.base ∧
      ∀ (d : ℤ) (z : circle), Function.Bijective ((doubleCover.toHomOver d).stalkMap z) := by
  refine ⟨fun _ => rfl, fun h => circle_exp_pi_ne_one (h ?_), fun d z => ?_⟩
  · change Circle.exp Real.pi ^ 2 = (1 : Circle) ^ 2
    rw [one_pow, ← Circle.exp_nsmul, nsmul_eq_mul, Nat.cast_ofNat, Circle.exp_two_pi]
  · have h : ⇑((doubleCover.toHomOver d).stalkMap z) =
        (constStalkEquiv circle _ d (circleSq z)).symm ∘ constStalkEquiv circle _ d z := by
      funext a
      exact ((LinearEquiv.eq_symm_apply _).2 (constStalkEquiv_constHom circleSq _ d z a))
    rw [h]
    exact (LinearEquiv.bijective _).comp (LinearEquiv.bijective _)

/-- The double cover composed with itself lies over `z ↦ z⁴`: composition composes the maps of
spaces. -/
theorem doubleCover_comp_base (z : circle) :
    Hom.base (CategoryStruct.comp (obj := GradedSpaceWithLocalSystem ℚ) doubleCover doubleCover) z =
      z ^ 4 := by
  change (z ^ 2) ^ 2 = z ^ 4
  rw [← pow_mul]

/-- The identity morphism is the identity of the space and of every stalk, and a composite acts
on stalks by the composite of the stalk maps. -/
theorem id_and_comp_stalkMap {A B C : GradedSpaceWithLocalSystem K} (f : Hom A B) (g : Hom B C)
    (d : ℤ) (x : A.space) :
    Hom.base (𝟙 A) = 𝟙 A.space ∧ ((Hom.toHomOver (𝟙 A)) d).stalkMap x = LinearMap.id ∧
      ((Hom.toHomOver (CategoryStruct.comp (obj := GradedSpaceWithLocalSystem K) f g)) d).stalkMap x
        = ((g.toHomOver d).stalkMap (f.base x)).comp ((f.toHomOver d).stalkMap x) :=
  ⟨rfl, rfl, rfl⟩

/-- The stalk maps of a morphism vary with the point as a map of sheaves does: the points at
which they kill a given section form an open set. -/
theorem isOpen_setOf_stalkMap_germ_eq_zero {A B : GradedSpaceWithLocalSystem ℚ} (f : Hom A B)
    (d : ℤ) (U : Opens A.space) (s : (A.system d).sheaf.presheaf.obj (op U)) :
    IsOpen {y : A.space | ∃ hy : y ∈ U,
      (f.toHomOver d).stalkMap y (((A.system d).sheaf.presheaf.germ U y hy).hom s) = 0} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro y ⟨hy, h0⟩
  obtain ⟨V, t, W, hW, h⟩ := (f.toHomOver d).locallyInduced U s y hy
  obtain ⟨_, hV, e⟩ := h y (mem_of_mem_nhds hW)
  obtain ⟨N, hN, i, _, eN⟩ := (B.system d).sheaf.presheaf.germ_eq (f.base y) hV hV t 0
    ((e.symm.trans h0).trans (map_zero _).symm)
  rw [map_zero] at eN
  filter_upwards [hW, f.base.hom.continuous.continuousAt.preimage_mem_nhds
    (N.isOpen.mem_nhds hN)] with z hz hzN
  obtain ⟨hzU, hzV, ez⟩ := h z hz
  refine ⟨hzU, ez.trans ?_⟩
  rw [← (B.system d).sheaf.presheaf.germ_res_apply i (f.base z) hzN t]
  exact (congrArg _ eN).trans (map_zero _)

/-- A morphism `(X, E) → (Y, F)` is a continuous map `f` together with, in every degree `d`, a
map of sheaves `E^d → f*F^d` into the pullback along `f`. -/
def homEquiv (A B : GradedSpaceWithLocalSystem K) :
    Hom A B ≃ Σ f : A.space ⟶ B.space, ∀ d : ℤ,
      ((A.system d).sheaf ⟶ (TopCat.Sheaf.pullback (ModuleCat.{u} K) f).obj (B.system d).sheaf)
    where
  toFun h := ⟨h.base, fun d => TopCat.Sheaf.HomOver.equivPullback h.base (h.toHomOver d)⟩
  invFun p := ⟨p.1, fun d => (TopCat.Sheaf.HomOver.equivPullback p.1).symm (p.2 d)⟩
  left_inv h := by
    obtain ⟨b, g⟩ := h
    simp
  right_inv p := by
    obtain ⟨b, φ⟩ := p
    simp

/-- The first component of `homEquiv` is the map of spaces. -/
theorem homEquiv_fst {A B : GradedSpaceWithLocalSystem K} (h : Hom A B) :
    (homEquiv A B h).1 = h.base :=
  rfl

/-- The part of degree `d`: a space with a graded local system gives the space with its local
system of degree `d`, functorially. -/
def component (d : ℤ) : GradedSpaceWithLocalSystem K ⥤ TopCat.SpaceWithLocalSystem K where
  obj A := ⟨A.space, A.system d⟩
  map f := ⟨Hom.base f, Hom.toHomOver f d⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A morphism is determined by its parts of all degrees. -/
theorem hom_ext_component {A B : GradedSpaceWithLocalSystem K} (f g : Hom A B)
    (h : ∀ d : ℤ, (component d).map f = (component d).map g) : f = g := by
  obtain ⟨fb, fh⟩ := f
  obtain ⟨gb, gh⟩ := g
  have hb : fb = gb := congrArg TopCat.SpaceWithLocalSystem.Hom.base (h 0)
  subst hb
  have hh : fh = gh := funext fun d => by
    injection h d
  rw [hh]

/-- The zero morphism over a continuous map `f`: zero on every stalk in every degree. -/
def zeroHom (A B : GradedSpaceWithLocalSystem K) (f : A.space ⟶ B.space) : Hom A B :=
  ⟨f, fun _ => ⟨fun _ => 0, fun U _ _ hy => ⟨⊤, 0, U, U.isOpen.mem_nhds hy, fun _ hy' =>
    ⟨hy', trivial, (LinearMap.zero_apply _).trans (map_zero _).symm⟩⟩⟩⟩

/-- A morphism need not be injective on stalks: the zero endomorphism of the circle with the
rank two system, over the identity, is a morphism, and its stalk maps kill nonzero vectors. -/
theorem zeroHom_stalkMap_not_injective (d : ℤ) (z : circle) :
    ¬Function.Injective (((zeroHom circleRankTwo circleRankTwo (𝟙 _)).toHomOver d).stalkMap z) := by
  intro h
  have hsub : Subsingleton ((circleRankTwo.system d).sheaf.presheaf.stalk z) :=
    ⟨fun a b => h rfl⟩
  have h2 := finrank_stalk_circleRankTwo d z
  rw [Module.finrank_zero_of_subsingleton] at h2
  omega

/-- There are morphisms that are not injective on stalks, so morphisms are maps `E → f*F` and
not only isomorphisms `E ≅ f*F`. -/
theorem exists_hom_stalkMap_not_injective :
    ∃ (A B : GradedSpaceWithLocalSystem ℚ) (f : Hom A B) (d : ℤ) (x : A.space),
      ¬Function.Injective ((f.toHomOver d).stalkMap x) :=
  ⟨circleRankTwo, circleRankTwo, zeroHom _ _ (𝟙 _), 0, (1 : Circle),
    zeroHom_stalkMap_not_injective 0 _⟩

/-- Isomorphic spaces with graded local systems have stalks of the same rank degree by degree:
an isomorphism is injective on stalks, and so is its inverse. -/
theorem rank_stalk_eq_of_iso {A B : GradedSpaceWithLocalSystem K} (i : A ≅ B) (d : ℤ)
    (x : A.space) :
    Module.rank K ((A.system d).sheaf.presheaf.stalk x) =
      Module.rank K ((B.system d).sheaf.presheaf.stalk (Hom.base i.hom x)) := by
  have h1 := SpaceWithLocalSystem.Hom.stalkMap_injective_of_eq_id
    ((component d).map i.hom ≫ (component d).map i.inv)
    (by rw [← Functor.map_comp, i.hom_inv_id, CategoryTheory.Functor.map_id]) x
  have h2 := SpaceWithLocalSystem.Hom.stalkMap_injective_of_eq_id
    ((component d).map i.inv ≫ (component d).map i.hom)
    (by rw [← Functor.map_comp, i.inv_hom_id, CategoryTheory.Functor.map_id]) (Hom.base i.hom x)
  have h1' : Function.Injective ((Hom.toHomOver i.hom d).stalkMap x) :=
    Function.Injective.of_comp (f := (Hom.toHomOver i.inv d).stalkMap (Hom.base i.hom x)) h1
  have h2' : Function.Injective ((Hom.toHomOver i.inv d).stalkMap (Hom.base i.hom x)) :=
    Function.Injective.of_comp
      (f := (Hom.toHomOver i.hom d).stalkMap (Hom.base i.inv (Hom.base i.hom x))) h2
  have hx : Hom.base i.inv (Hom.base i.hom x) = x :=
    congrArg (fun m : Hom A A => m.base x) i.hom_inv_id
  have le1 := LinearMap.rank_le_of_injective _ h1'
  have le2 := LinearMap.rank_le_of_injective _ h2'
  rw [hx] at le2
  exact le_antisymm le1 le2

/-- The maps of local systems preserve the degree: the point with `ℚ` in degree `0` and the point
with `ℚ` in degree `1` are not isomorphic, although their total stalks agree. -/
theorem not_nonempty_iso_ofRank_single :
    ¬Nonempty (ofRank (TopCat.of PUnit.{1}) (fun d => if d = 0 then 1 else 0) ≅
      ofRank (TopCat.of PUnit.{1}) (fun d => if d = 1 then 1 else 0)) := by
  rintro ⟨i⟩
  have h := rank_stalk_eq_of_iso i 0 PUnit.unit
  have h1 := finrank_stalk_ofRank (TopCat.of PUnit.{1}) (fun d => if d = 0 then 1 else 0) 0
    PUnit.unit
  have h2 := finrank_stalk_ofRank (TopCat.of PUnit.{1}) (fun d => if d = 1 then 1 else 0) 0
    (Hom.base i.hom PUnit.unit)
  rw [Module.finrank, h] at h1
  rw [Module.finrank, h1] at h2
  norm_num at h2

/-- Over the union of two disjoint open sets the constant sheaf has a section with one given
value on the first set and another on the second. -/
theorem exists_section_two_values {X : TopCat.{0}} (V : ModuleCat.{0} ℚ) {B₁ B₂ : Opens X}
    (hdisj : B₁ ⊓ B₂ = ⊥) (a₁ a₂ : V) :
    ∃ s : (constSheaf X V).presheaf.obj (op (B₁ ⊔ B₂)),
      (∀ z : (B₁ ⊔ B₂ : Opens X), z.1 ∈ B₁ → constValue V s z = a₁) ∧
        ∀ z : (B₁ ⊔ B₂ : Opens X), z.1 ∈ B₂ → constValue V s z = a₂ := by
  let F := constSheaf X V
  let e₁ := ((constUnit X V).app (op B₁)).hom a₁
  let e₂ := ((constUnit X V).app (op B₂)).hom a₂
  obtain ⟨l, hl₁, hl₂⟩ := Limits.BinaryFan.IsLimit.lift'
    (TopCat.Sheaf.isProductOfDisjoint F B₁ B₂ hdisj)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ e₁))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ e₂))
  refine ⟨l.hom 1, fun z hz => ?_, fun z hz => ?_⟩
  · have e : (F.presheaf.map (homOfLE (le_sup_left : B₁ ≤ B₁ ⊔ B₂)).op).hom (l.hom 1) = e₁ := by
      have := ConcreteCategory.congr_hom hl₁ (1 : ℚ)
      rw [ConcreteCategory.comp_apply] at this
      exact this.trans (one_smul ℚ e₁)
    show (constSheafStalkIso X V z.1).hom.hom ((F.presheaf.germ (B₁ ⊔ B₂) z.1 z.2).hom (l.hom 1)) =
      a₁
    rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE (le_sup_left : B₁ ≤ B₁ ⊔ B₂)) z.1 hz,
      e]
    exact constValue_constUnit V B₁ a₁ ⟨z.1, hz⟩
  · have e : (F.presheaf.map (homOfLE (le_sup_right : B₂ ≤ B₁ ⊔ B₂)).op).hom (l.hom 1) = e₂ := by
      have := ConcreteCategory.congr_hom hl₂ (1 : ℚ)
      rw [ConcreteCategory.comp_apply] at this
      exact this.trans (one_smul ℚ e₂)
    show (constSheafStalkIso X V z.1).hom.hom ((F.presheaf.germ (B₁ ⊔ B₂) z.1 z.2).hom (l.hom 1)) =
      a₂
    rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE (le_sup_right : B₂ ≤ B₁ ⊔ B₂)) z.1 hz,
      e]
    exact constValue_constUnit V B₂ a₂ ⟨z.1, hz⟩

/-- A map `E → f*F` is given by sections of `F` only locally. Over the map of two points onto
one point, the canonical morphism of the constant systems `ℚ` takes the section with the value
`1` at one point and `2` at the other to germs that no single section of `F` has. -/
theorem exists_hom_not_induced_by_one_section :
    ∃ (A B : GradedSpaceWithLocalSystem ℚ) (f : Hom A B) (d : ℤ) (U : Opens A.space)
      (s : (A.system d).sheaf.presheaf.obj (op U)),
      ¬∃ (V : Opens B.space) (t : (B.system d).sheaf.presheaf.obj (op V)),
        ∀ (y : A.space) (hy : y ∈ U), ∃ hV : f.base y ∈ V,
          (f.toHomOver d).stalkMap y (((A.system d).sheaf.presheaf.germ U y hy).hom s) =
            ((B.system d).sheaf.presheaf.germ V (f.base y) hV).hom t := by
  let X : TopCat.{0} := TopCat.of Bool
  let Y : TopCat.{0} := TopCat.of PUnit.{1}
  let p : X ⟶ Y := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  let W : ℤ → ModuleCat.{0} ℚ := fun _ => ModuleCat.of ℚ ℚ
  let B₁ : Opens X := ⟨{true}, isOpen_discrete _⟩
  let B₂ : Opens X := ⟨{false}, isOpen_discrete _⟩
  have hdisj : B₁ ⊓ B₂ = ⊥ := by
    ext z
    simp only [Opens.coe_inf, Opens.coe_bot, Set.mem_inter_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro (rfl : z = true) (h : true = false)
    exact Bool.noConfusion h
  obtain ⟨s, hs₁, hs₂⟩ := exists_section_two_values (X := X) (W 0) hdisj (1 : ℚ) (2 : ℚ)
  refine ⟨const X W, const Y W, constHom p W, 0, B₁ ⊔ B₂, s, ?_⟩
  rintro ⟨V, t, h⟩
  have m₁ : (true : X) ∈ B₁ ⊔ B₂ := Or.inl rfl
  have m₂ : (false : X) ∈ B₁ ⊔ B₂ := Or.inr rfl
  obtain ⟨hV₁, h₁⟩ := h true m₁
  obtain ⟨hV₂, h₂⟩ := h false m₂
  have c₁ := constStalkEquiv_constHom p W 0 true
    ((((const X W).system 0).sheaf.presheaf.germ (B₁ ⊔ B₂) true m₁).hom s)
  have c₂ := constStalkEquiv_constHom p W 0 false
    ((((const X W).system 0).sheaf.presheaf.germ (B₁ ⊔ B₂) false m₂).hom s)
  rw [h₁] at c₁
  rw [h₂] at c₂
  have v₁ : constStalkEquiv X W 0 true
      ((((const X W).system 0).sheaf.presheaf.germ (B₁ ⊔ B₂) true m₁).hom s) = (1 : ℚ) :=
    hs₁ ⟨true, m₁⟩ rfl
  have v₂ : constStalkEquiv X W 0 false
      ((((const X W).system 0).sheaf.presheaf.germ (B₁ ⊔ B₂) false m₂).hom s) = (2 : ℚ) :=
    hs₂ ⟨false, m₂⟩ rfl
  have : (1 : ℚ) = 2 := v₁.symm.trans (c₁.symm.trans (c₂.trans v₂))
  norm_num at this

/-! ### The product -/

open MonoidalCategory DirectSum TensorProduct in
/-- The product is graded: in degree `d` its stalk at `(x, y)` is the sum of the spaces
`E^i_x ⊗ F^j_y` with `i + j = d`. -/
theorem nonempty_stalk_tensorObj_equiv (A B : GradedSpaceWithLocalSystem K) (d : ℤ) (x : A.space)
    (y : B.space) :
    Nonempty (((A ⊗ B).system d).sheaf.presheaf.stalk (x, y) ≃ₗ[K]
      ⨁ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = d}, (A.system ij.1.1).sheaf.presheaf.stalk x ⊗[K]
        (B.system ij.1.2).sheaf.presheaf.stalk y) :=
  ⟨tensorEquiv A B d (x, y)⟩

open MonoidalCategory in
/-- The interchange of the factors takes `a ⊗ b` at `(x, y)` to `(-1)^{ij} b ⊗ a` at `(y, x)`,
for `a` of degree `i` and `b` of degree `j`. -/
theorem stalkMap_braiding (A B : GradedSpaceWithLocalSystem K) (i j : ℤ) (x : A.space)
    (y : B.space) (a : (A.system i).sheaf.presheaf.stalk x)
    (b : (B.system j).sheaf.presheaf.stalk y) :
    Hom.stalkMap (β_ A B).hom (i + j) (x, y) (tensorGerm A B ⟨(i, j), rfl⟩ (x, y) a b) =
      (-1 : K) ^ (i * j) • tensorGerm B A ⟨(j, i), add_comm j i⟩ (y, x) b a :=
  (braidHom_tensorGerm (A := A) (B := B) ⟨(i, j), rfl⟩ (x, y) a b).trans
    (congrArg (· • _) (Int.cast_negOnePow K (i * j)))

/-! ### The Koszul sign -/

/-- Two odd classes anticommute: the sign in degrees `(1, 1)` is `-1`. -/
theorem koszulSign_one_one : koszulSign 1 1 = -1 :=
  rfl

/-- The sign is `1` as soon as one of the degrees is even. -/
theorem koszulSign_of_even {p : ℤ} (hp : Even p) (q : ℤ) :
    koszulSign p q = 1 ∧ koszulSign q p = 1 :=
  ⟨Even.neg_one_zpow (hp.mul_right q), Even.neg_one_zpow (hp.mul_left q)⟩

/-- The sign is `-1` when both degrees are odd, negative degrees included. -/
theorem koszulSign_of_odd {p q : ℤ} (hp : Odd p) (hq : Odd q) : koszulSign p q = -1 :=
  Odd.neg_one_zpow (hp.mul hq)

/-- The sign does not depend on the order of the two degrees, and the symmetry applied twice has
sign `1`. -/
theorem koszulSign_comm (p q : ℤ) :
    koszulSign p q = koszulSign q p ∧ koszulSign p q * koszulSign q p = 1 := by
  have h : koszulSign p q = koszulSign q p := by
    unfold koszulSign
    rw [mul_comm]
  refine ⟨h, ?_⟩
  rw [← h]
  exact Int.units_mul_self _

/-- The sign is multiplicative in each degree, as the hexagon of the symmetry demands. -/
theorem koszulSign_add (p p' q : ℤ) :
    koszulSign (p + p') q = koszulSign p q * koszulSign p' q ∧
      koszulSign q (p + p') = koszulSign q p * koszulSign q p' := by
  unfold koszulSign
  rw [add_mul, mul_add, zpow_add, zpow_add]
  exact ⟨rfl, rfl⟩

/-- The sign is Mathlib's `Int.negOnePow` of the product of the degrees. -/
theorem koszulSign_eq_negOnePow (p q : ℤ) : koszulSign p q = (p * q).negOnePow :=
  rfl

end GradedSpaceWithLocalSystem.Sanity

namespace CappedOpenClosedSurface.Sanity

open Set Canon.Models.RiemannSphereOnePoint SphereFourDiscs

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-! ### Arcs of the circle -/

/-- An arc starts at its starting point. -/
theorem circleArc_zero (ζ₀ : Circle) (s ℓ : ℝ) : circleArc ζ₀ s ℓ 0 = ζ₀ := by
  rw [circleArc, mul_zero, Circle.exp_zero, mul_one]

/-- Running an arc for the time `t + t'` is running it for the time `t` and then, from the point
reached, for the time `t'`. -/
theorem circleArc_add (ζ₀ : Circle) (s ℓ t t' : ℝ) :
    circleArc ζ₀ s ℓ (t + t') = circleArc (circleArc ζ₀ s ℓ t) s ℓ t' := by
  simp only [circleArc]
  rw [mul_add, Circle.exp_add]
  exact (mul_assoc _ _ _).symm

/-- In the complex plane the arc is `ζ₀ e^{isℓt}`. -/
theorem coe_circleArc (ζ₀ : Circle) (s ℓ t : ℝ) :
    ((circleArc ζ₀ s ℓ t : Circle) : ℂ) = ζ₀ * Complex.exp ((s * ℓ * t : ℝ) * Complex.I) := by
  rw [circleArc, Circle.coe_mul, Circle.coe_exp]

/-- The arc of angle `π` from `1` with the boundary orientation (`s = 1`) passes through `i` at
half time and ends at `-1`; against it (`s = -1`) it passes through `-i` and ends at `-1`. -/
theorem coe_circleArc_one_pi :
    ((circleArc 1 1 Real.pi (1 / 2) : Circle) : ℂ) = Complex.I ∧
      ((circleArc 1 1 Real.pi 1 : Circle) : ℂ) = -1 ∧
      ((circleArc 1 (-1) Real.pi (1 / 2) : Circle) : ℂ) = -Complex.I ∧
      ((circleArc 1 (-1) Real.pi 1 : Circle) : ℂ) = -1 :=
  ⟨coe_exp_pi_mul_half, coe_exp_pi_mul_one, coe_exp_neg_pi_mul_half, coe_exp_neg_pi_mul_one⟩

/-- An arc of angle `ℓ` in `(0, 2π)`, run with or against the boundary orientation, does not
close up: it is injective on `[0, 1]`, so it parametrises an interval of the circle. -/
theorem injOn_circleArc (ζ₀ : Circle) {s ℓ : ℝ} (hs : s = 1 ∨ s = -1)
    (hℓ : ℓ ∈ Ioo 0 (2 * Real.pi)) : InjOn (circleArc ζ₀ s ℓ) (Icc 0 1) := by
  intro t ht t' ht' h
  have h' : Circle.exp (s * ℓ * t) = Circle.exp (s * ℓ * t') := mul_left_cancel h
  rcases hs with rfl | rfl
  · have hinj := Circle.exp_injOn_Icc (a := 0) (b := ℓ) (by linarith [hℓ.2])
    have h1 : (1 : ℝ) * ℓ * t ∈ Icc 0 ℓ :=
      ⟨by nlinarith [ht.1, hℓ.1], by nlinarith [ht.2, hℓ.1]⟩
    have h2 : (1 : ℝ) * ℓ * t' ∈ Icc 0 ℓ :=
      ⟨by nlinarith [ht'.1, hℓ.1], by nlinarith [ht'.2, hℓ.1]⟩
    have h3 := hinj h1 h2 h'
    nlinarith [hℓ.1]
  · have hinj := Circle.exp_injOn_Icc (a := -ℓ) (b := 0) (by linarith [hℓ.2])
    have h1 : (-1 : ℝ) * ℓ * t ∈ Icc (-ℓ) 0 :=
      ⟨by nlinarith [ht.2, hℓ.1], by nlinarith [ht.1, hℓ.1]⟩
    have h2 : (-1 : ℝ) * ℓ * t' ∈ Icc (-ℓ) 0 :=
      ⟨by nlinarith [ht'.2, hℓ.1], by nlinarith [ht'.1, hℓ.1]⟩
    have h3 := hinj h1 h2 h'
    nlinarith [hℓ.1]

/-- The angle `2π` is excluded: that arc closes up. -/
theorem circleArc_two_pi (ζ₀ : Circle) : circleArc ζ₀ 1 (2 * Real.pi) 1 = ζ₀ := by
  rw [circleArc, one_mul, mul_one, Circle.exp_two_pi, mul_one]

/-! ### The sphere minus four discs -/

/-- The entry's example: the Riemann sphere minus the open unit discs around `0`, `3`, `6`, `9`.
Circle `0` is an incoming closed boundary and circle `1` an outgoing one; circle `2` carries an
incoming open boundary and circle `3` an outgoing one, both of angle `π` from the parameter
`ζ = 1`; the rest of the circles `2` and `3` is free. -/
def fourHoles : CappedOpenClosedSurface 1 1 1 1 where
  carrier := OnePoint ℂ
  holes := 4
  coords := fourDiscs
  closed := closedTwo
  openHole := Sum.elim (fun _ => 2) fun _ => 3
  openStart _ := 1
  openLength _ := Real.pi
  openLength_mem _ := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  openHole_not_mem := by
    rintro (o | o)
    · exact (notMem_range_closedTwo_iff 2).2 (Or.inl rfl)
    · exact (notMem_range_closedTwo_iff 3).2 (Or.inr rfl)
  disjoint_open := by
    rintro (o | o) (o' | o') hne h
    · exact absurd (congrArg Sum.inl (Subsingleton.elim o o')) hne
    · exact absurd (show (2 : Fin 4) = 3 from h) (by decide)
    · exact absurd (show (3 : Fin 4) = 2 from h) (by decide)
    · exact absurd (congrArg Sum.inr (Subsingleton.elim o o')) hne
  standing x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, Or.inl ⟨0, rfl⟩⟩

/-- The incoming open boundary of the example runs on the circle around `6` from `7` through
`6 - i` to `5`; the outgoing one runs on the circle around `9` from `10` through `9 + i` to `8`,
in the opposite sense. -/
theorem fourHoles_arcParam :
    fourHoles.arcParam (Sum.inl 0) 0 = ((7 : ℂ) : OnePoint ℂ) ∧
      fourHoles.arcParam (Sum.inl 0) (1 / 2) = ((6 - Complex.I : ℂ) : OnePoint ℂ) ∧
      fourHoles.arcParam (Sum.inl 0) 1 = ((5 : ℂ) : OnePoint ℂ) ∧
      fourHoles.arcParam (Sum.inr 0) 0 = ((10 : ℂ) : OnePoint ℂ) ∧
      fourHoles.arcParam (Sum.inr 0) (1 / 2) = ((9 + Complex.I : ℂ) : OnePoint ℂ) ∧
      fourHoles.arcParam (Sum.inr 0) 1 = ((8 : ℂ) : OnePoint ℂ) := by
  have key : ∀ (i : Fin 4) (ζ : Circle) (z : ℂ), z = centre i + (ζ : ℂ)⁻¹ →
      fourDiscs.boundaryParam i ζ = (z : OnePoint ℂ) :=
    fun i ζ z h => ((coe_eq_fourDiscs_boundaryParam_iff z i ζ).2 h).symm
  obtain ⟨h1, h2, h3, h4⟩ := coe_circleArc_one_pi
  refine ⟨key 2 _ _ ?_, key 2 _ _ ?_, key 2 _ _ ?_, key 3 _ _ ?_, key 3 _ _ ?_, key 3 _ _ ?_⟩
  · show (7 : ℂ) = centre 2 + ((circleArc 1 1 Real.pi 0 : Circle) : ℂ)⁻¹
    rw [circleArc_zero, centre_two, Circle.coe_one]
    norm_num
  · show (6 - Complex.I : ℂ) = centre 2 + ((circleArc 1 1 Real.pi (1 / 2) : Circle) : ℂ)⁻¹
    rw [h1, centre_two, Complex.inv_I]
    ring
  · show (5 : ℂ) = centre 2 + ((circleArc 1 1 Real.pi 1 : Circle) : ℂ)⁻¹
    rw [h2, centre_two]
    norm_num
  · show (10 : ℂ) = centre 3 + ((circleArc 1 (-1) Real.pi 0 : Circle) : ℂ)⁻¹
    rw [circleArc_zero, centre_three, Circle.coe_one]
    norm_num
  · show (9 + Complex.I : ℂ) = centre 3 + ((circleArc 1 (-1) Real.pi (1 / 2) : Circle) : ℂ)⁻¹
    rw [h3, centre_three, inv_neg, Complex.inv_I]
    ring
  · show (8 : ℂ) = centre 3 + ((circleArc 1 (-1) Real.pi 1 : Circle) : ℂ)⁻¹
    rw [h4, centre_three]
    norm_num

/-- The free boundary of the example is the open upper half of the circle around `6` together
with the open lower half of the circle around `9`: the complement, in the circles `2` and `3`, of
the two open boundaries. -/
theorem mem_freeBoundary_fourHoles_iff (x : OnePoint ℂ) :
    x ∈ fourHoles.freeBoundary ↔ ∃ θ ∈ Ioo 0 Real.pi,
      x = ((6 + (Circle.exp θ : ℂ) : ℂ) : OnePoint ℂ) ∨
        x = ((9 + (Circle.exp (-θ) : ℂ) : ℂ) : OnePoint ℂ) :=
  mem_freeSet_iff x

/-- The incoming open boundary of the example, continued to all times, is `t ↦ 6 + e^{-iπt}`. -/
theorem fourHoles_arcParam_inl (t : ℝ) : fourHoles.arcParam (Sum.inl 0) t =
    ((6 + (Circle.exp (-(Real.pi * t)) : ℂ) : ℂ) : OnePoint ℂ) :=
  fourDiscs_boundaryParam_arcPoint_inl t

/-- The outgoing open boundary of the example, continued to all times, is `t ↦ 9 + e^{iπt}`. -/
theorem fourHoles_arcParam_inr (t : ℝ) : fourHoles.arcParam (Sum.inr 0) t =
    ((9 + (Circle.exp (Real.pi * t) : ℂ) : ℂ) : OnePoint ℂ) :=
  fourDiscs_boundaryParam_arcPoint_inr t

/-- A point of the plane with imaginary part `≤ 0` or real part off `[5, 7]`, and imaginary part
`≥ 0` or real part off `[8, 10]`, is not on the free boundary of the example. -/
theorem coe_notMem_freeBoundary_fourHoles {z : ℂ} (h6 : z.im ≤ 0 ∨ 1 < |z.re - 6|)
    (h9 : 0 ≤ z.im ∨ 1 < |z.re - 9|) : (z : OnePoint ℂ) ∉ fourHoles.freeBoundary :=
  coe_notMem_freeSet h6 h9

/-- The points of the open boundaries of the example are not free. -/
theorem fourHoles_arcParam_notMem_freeBoundary (o : Fin 1 ⊕ Fin 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : fourHoles.arcParam o t ∉ fourHoles.freeBoundary :=
  fourDiscs_boundaryParam_arcPoint_notMem_freeSet o ht

/-- Points on and off the free boundary of the example: `6 + i` and `9 - i` are free; `6 - i` and
`9 + i` lie on the open boundaries and `7` is an end of one; `1` lies on the closed circle around
`0`; `20` is an interior point of the surface. -/
theorem fourHoles_freeBoundary :
    ((6 + Complex.I : ℂ) : OnePoint ℂ) ∈ fourHoles.freeBoundary ∧
      ((9 - Complex.I : ℂ) : OnePoint ℂ) ∈ fourHoles.freeBoundary ∧
      ((6 - Complex.I : ℂ) : OnePoint ℂ) ∉ fourHoles.freeBoundary ∧
      ((9 + Complex.I : ℂ) : OnePoint ℂ) ∉ fourHoles.freeBoundary ∧
      ((7 : ℂ) : OnePoint ℂ) ∉ fourHoles.freeBoundary ∧
      ((1 : ℂ) : OnePoint ℂ) ∉ fourHoles.freeBoundary ∧
      ((20 : ℂ) : OnePoint ℂ) ∉ fourHoles.freeBoundary := by
  have hI : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    exact (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_pi_div_two_mul_I
  have hI' : ((Circle.exp (-(Real.pi / 2)) : Circle) : ℂ) = -Complex.I := by
    rw [Circle.coe_exp]
    exact (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_neg_pi_div_two_mul_I
  have hmem : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨(mem_freeBoundary_fourHoles_iff _).2 ⟨_, hmem, Or.inl (by rw [hI])⟩,
    (mem_freeBoundary_fourHoles_iff _).2 ⟨_, hmem, Or.inr (by rw [hI', sub_eq_add_neg])⟩,
    coe_notMem_freeBoundary_fourHoles (Or.inl ?_) (Or.inr ?_),
    coe_notMem_freeBoundary_fourHoles (Or.inr ?_) (Or.inl ?_),
    coe_notMem_freeBoundary_fourHoles (Or.inl ?_) (Or.inl ?_),
    coe_notMem_freeBoundary_fourHoles (Or.inl ?_) (Or.inl ?_),
    coe_notMem_freeBoundary_fourHoles (Or.inl ?_) (Or.inl ?_)⟩ <;> norm_num

/-! ### The standing requirement and the open boundaries -/

/-- The sphere minus four discs with the circle around `0` closed and incoming and the other three
closed and outgoing: an open-closed surface without free boundary. -/
def oneInThreeOut : CappedOpenClosedSurface 1 3 0 0 where
  carrier := OnePoint ℂ
  holes := 4
  coords := fourDiscs
  closed := finSumFinEquiv.toEmbedding
  openHole o := isEmptyElim o
  openStart _ := 1
  openLength _ := Real.pi
  openLength_mem _ := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  openHole_not_mem o := isEmptyElim o
  disjoint_open o := isEmptyElim o
  standing x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, Or.inl ⟨0, rfl⟩⟩

/-- One incoming closed boundary meets the standing requirement even when no point of the boundary
is free. -/
theorem freeBoundary_oneInThreeOut : oneInThreeOut.freeBoundary = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨i, _, ⟨hi, _⟩, _⟩ =>
    hi ((finSumFinEquiv (m := 1) (n := 3)).surjective i)

/-- Non-example. A surface all of whose boundary circles are closed and outgoing fails the standing
requirement: no non-empty open-closed surface has this boundary. -/
theorem not_exists_all_outgoing (cOut : ℕ) :
    ¬ ∃ S : CappedOpenClosedSurface 0 cOut 0 0,
      Nonempty S.carrier ∧ Function.Surjective S.closed := by
  rintro ⟨S, ⟨x⟩, hS⟩
  obtain ⟨i, -, h⟩ := S.standing x
  rcases h with ⟨c, -⟩ | ⟨-, h, -⟩
  · exact c.elim0
  · exact h (hS i)

/-- Non-example. A closed surface, with no boundary at all, is no open-closed surface. -/
theorem not_exists_no_holes {cIn cOut oIn oOut : ℕ} :
    ¬ ∃ S : CappedOpenClosedSurface cIn cOut oIn oOut, Nonempty S.carrier ∧ S.holes = 0 := by
  rintro ⟨S, ⟨x⟩, hS⟩
  exact (Fin.cast hS (S.standing x).choose).elim0

/-- An open boundary is an interval and not a circle: its two ends are different points. -/
theorem arcParam_zero_ne_one {cIn cOut oIn oOut : ℕ}
    (S : CappedOpenClosedSurface cIn cOut oIn oOut) (o : Fin oIn ⊕ Fin oOut) :
    S.arcParam o 0 ≠ S.arcParam o 1 := fun h => by
  have hs : Sum.elim (1 : Fin oIn → ℝ) (-1) o = 1 ∨ Sum.elim (1 : Fin oIn → ℝ) (-1) o = -1 := by
    cases o <;> simp
  exact zero_ne_one (injOn_circleArc (S.openStart o) hs (S.openLength_mem o)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (S.coords.boundaryParam_eq_iff.1 h).2)

/-- The open boundaries do not meet the closed ones. -/
theorem arcParam_ne_closed {cIn cOut oIn oOut : ℕ}
    (S : CappedOpenClosedSurface cIn cOut oIn oOut) (o : Fin oIn ⊕ Fin oOut) (t : ℝ)
    (c : Fin cIn ⊕ Fin cOut) (ζ : Circle) :
    S.arcParam o t ≠ S.coords.boundaryParam (S.closed c) ζ := fun h =>
  S.openHole_not_mem o ⟨c, ((S.coords.boundaryParam_eq_iff.1 h).1).symm⟩

/-! ### Isomorphisms -/

section Iso

open scoped Manifold

variable {cIn cOut oIn oOut : ℕ} {S T : CappedOpenClosedSurface cIn cOut oIn oOut}
  {Φ : S.carrier → T.carrier}

/-- The identity is an isomorphism of every open-closed surface with itself. -/
theorem isoVia_id (S : CappedOpenClosedSurface cIn cOut oIn oOut) : S.IsoVia S ∅ id :=
  ⟨id, bijOn_id _, invOn_id _, continuousOn_id, continuousOn_id, mdifferentiableOn_id,
    by rw [image_id]; exact mdifferentiableOn_id, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The inverse of an isomorphism is an isomorphism. -/
theorem exists_isoVia_symm (h : S.IsoVia T ∅ Φ) :
    ∃ Ψ, T.IsoVia S ∅ Ψ ∧ InvOn Ψ Φ S.coords.surface T.coords.surface := by
  obtain ⟨Ψ, hbij, hinv, hΦc, hΨc, hΦd, hΨd, hclosed, harc⟩ := h
  have hmaps : MapsTo Ψ T.coords.surface S.coords.surface := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    rw [hinv.1 hx]
    exact hx
  refine ⟨Ψ, ⟨Φ, hinv.symm.bijOn hmaps hbij.mapsTo, hinv.symm, hΨc, hΦc, by simpa using hΨd,
    by simpa using hΦd, fun c ζ => ?_, fun o t ht => ?_⟩, hinv⟩
  · rw [← hclosed c ζ, hinv.1 (S.coords.boundaryParam_mem_surface _ _)]
  · rw [← harc o t ht]
    exact hinv.1 (S.coords.boundaryParam_mem_surface _ _)

/-- An isomorphism carries the free boundary to the free boundary.  The image of a free point is
not interior, because the inverse is holomorphic and injective on the interior and so maps it onto
an open set; and it is on no closed or open boundary, because these are the images of the closed
and open boundaries. -/
theorem mapsTo_freeBoundary_of_isoVia (h : S.IsoVia T ∅ Φ) :
    MapsTo Φ S.freeBoundary T.freeBoundary := by
  obtain ⟨Ψ, hbij, hinv, -, -, -, hΨd, hclosed, harc⟩ := h
  rintro x ⟨i, ζ, ⟨hi, hζ⟩, rfl⟩
  have hx := S.coords.boundaryParam_mem_surface i ζ
  have hy : Φ (S.coords.boundaryParam i ζ) ∉ interior T.coords.surface := by
    intro hy
    have hΨd' : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ (interior T.coords.surface) := by
      simpa using hΨd
    have hopen := RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn
      isOpen_interior hΨd' (hinv.2.injOn.mono interior_subset)
    have hsub : Ψ '' interior T.coords.surface ⊆ S.coords.surface := by
      rintro _ ⟨y, hy', rfl⟩
      obtain ⟨x', hx', rfl⟩ := hbij.surjOn (interior_subset hy')
      rw [hinv.1 hx']
      exact hx'
    exact S.coords.boundaryParam_notMem_interior_surface i ζ
      (interior_maximal hsub hopen ⟨_, hy, hinv.1 hx⟩)
  obtain ⟨j, ξ, hj⟩ := T.coords.exists_eq_boundaryParam_of_notMem_interior (hbij.mapsTo hx) hy
  refine ⟨j, ξ, ⟨?_, ?_⟩, hj⟩
  · rintro ⟨c, rfl⟩
    rw [← hclosed c ξ] at hj
    exact hi ⟨c, ((S.coords.boundaryParam_eq_iff).1
      (hbij.injOn hx (S.coords.boundaryParam_mem_surface _ _) hj)).1.symm⟩
  · intro o t ht ho hξ
    have e : Φ (S.coords.boundaryParam i ζ) = Φ (S.arcParam o t) := by
      rw [harc o t ht, hj, arcParam, ho, hξ]
    obtain ⟨h1, h2⟩ := (S.coords.boundaryParam_eq_iff).1
      (hbij.injOn hx (S.coords.boundaryParam_mem_surface _ _) e)
    exact hζ o t ht h1.symm h2.symm

end Iso

end CappedOpenClosedSurface.Sanity

namespace CappedDBraneSurface.Sanity

open Set Topology Filter OnePoint Canon.Models.RiemannSphereOnePoint SphereFourDiscs
open CappedOpenClosedSurface.Sanity

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-! ### D-brane labels on the sphere minus four discs -/

/-- Boundary data with one closed boundary and one open boundary, which runs from the D-brane `a`
to the D-brane `b`. -/
abbrev oneOne {Λ : Type*} (a b : Λ) : OpenClosedBoundary Λ := ⟨1, 1, fun _ => a, fun _ => b⟩

/-- On the example the labels are forced by the boundary data.  The incoming open boundary begins
and ends on the same free arc, so its two D-branes agree (`a = b`), and likewise for the outgoing
one (`c = d`); every free boundary point is labelled `a` or `c`. -/
theorem label_eq_of_surface_eq_fourHoles {Λ : Type*} {a b c d : Λ}
    (S : CappedDBraneSurface (oneOne a b) (oneOne c d)) (hS : S.surface = fourHoles) :
    a = b ∧ c = d ∧ ∀ x, S.label x = a ∨ S.label x = c := by
  obtain ⟨surface, label, h1, h2, h3⟩ := S
  subst hS
  exact eq_and_eq_of_isLocallyConstant h1 h2 h3

/-- Something that is not a morphism of `M_Λ`: the example cannot be labelled so that its incoming
open boundary runs between two different D-branes. -/
theorem not_exists_surface_eq_fourHoles :
    ¬ ∃ S : CappedDBraneSurface (oneOne false true) (oneOne true true), S.surface = fourHoles := by
  rintro ⟨S, hS⟩
  exact Bool.false_ne_true (label_eq_of_surface_eq_fourHoles S hS).1

/-- The entry's example of a morphism of `M_Λ` for `Λ = Bool`: the sphere minus four discs, with
the free arc on the circle around `6` labelled `false` and the free arc on the circle around `9`
labelled `true`.  Its incoming open boundary runs from `false` to `false`, its outgoing one from
`true` to `true`. -/
def fourHolesBrane : CappedDBraneSurface (oneOne false false) (oneOne true true) where
  surface := fourHoles
  label x := sideLabel x.1
  isLocallyConstant_label := isLocallyConstant_sideLabel
  label_start o := by
    filter_upwards [Ioo_union_mem_nhdsLT_and_nhdsGT.1] with t ht
    exact sideLabel_arcPoint ht o
  label_end o := by
    filter_upwards [Ioo_union_mem_nhdsLT_and_nhdsGT.2] with t ht
    exact sideLabel_arcPoint ht o

/-- The data of the example do carry a D-brane surface on the sphere minus four discs. -/
theorem exists_surface_eq_fourHoles :
    ∃ S : CappedDBraneSurface (oneOne false false) (oneOne true true), S.surface = fourHoles :=
  ⟨fourHolesBrane, rfl⟩

/-- The labels of the example at the free points `6 + i` and `9 - i`. -/
theorem fourHolesBrane_label :
    fourHolesBrane.label ⟨((6 + Complex.I : ℂ) : OnePoint ℂ), fourHoles_freeBoundary.1⟩ = false ∧
      fourHolesBrane.label ⟨((9 - Complex.I : ℂ) : OnePoint ℂ), fourHoles_freeBoundary.2.1⟩ =
        true :=
  sideLabel_six_add_I_and_nine_sub_I

/-! ### An open boundary between two different D-branes -/

/-- A second example: the sphere minus four discs with both open boundaries on the circle around
`6`.  In the parameter `ζ` of that circle the incoming open boundary runs from `1` to `i` and the
outgoing one from `-i` to `-1`; the two quarter circles between them are free, and so is the
circle around `9`. -/
def twoArcs : CappedOpenClosedSurface 1 1 1 1 where
  carrier := OnePoint ℂ
  holes := 4
  coords := fourDiscs
  closed := closedTwo
  openHole _ := 2
  openStart := quarterStart
  openLength _ := Real.pi / 2
  openLength_mem _ := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  openHole_not_mem _ := (notMem_range_closedTwo_iff 2).2 (Or.inl rfl)
  disjoint_open := by
    rintro (o | o) (o' | o') hne _ t ht t' ht'
    · exact absurd (congrArg Sum.inl (Subsingleton.elim o o')) hne
    · exact quarterPoint_inl_ne_quarterPoint_inr ht ht' o o'
    · exact (quarterPoint_inl_ne_quarterPoint_inr ht' ht o' o).symm
    · exact absurd (congrArg Sum.inr (Subsingleton.elim o o')) hne
  standing x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _, Or.inl ⟨0, rfl⟩⟩

/-- The open boundaries of the second example by their ends.  The incoming one runs on the circle
around `6` from `7` to `6 - i`.  The outgoing one starts at `6 + i`, the point of the parameter
`ζ = -i` and not of `ζ = 1`, and ends a quarter circle further, at `5`. -/
theorem twoArcs_arcParam :
    twoArcs.arcParam (Sum.inl 0) 0 = ((7 : ℂ) : OnePoint ℂ) ∧
      twoArcs.arcParam (Sum.inl 0) 1 = ((6 - Complex.I : ℂ) : OnePoint ℂ) ∧
      twoArcs.arcParam (Sum.inr 0) 0 = ((6 + Complex.I : ℂ) : OnePoint ℂ) ∧
      twoArcs.arcParam (Sum.inr 0) 1 = ((5 : ℂ) : OnePoint ℂ) := by
  have key : ∀ (ζ : Circle) (z : ℂ), z = 6 + (ζ : ℂ)⁻¹ →
      fourDiscs.boundaryParam 2 ζ = (z : OnePoint ℂ) :=
    fun ζ z h => ((coe_eq_fourDiscs_boundaryParam_iff z 2 ζ).2 (by rw [centre_two]; exact h)).symm
  have hneg : ((Circle.exp (-(Real.pi / 2)) : Circle) : ℂ) = -Complex.I := by
    rw [Circle.coe_exp]
    exact (congrArg Complex.exp (by push_cast; ring)).trans Complex.exp_neg_pi_div_two_mul_I
  refine ⟨key _ _ ?_, key _ _ ?_, key _ _ ?_, key _ _ ?_⟩
  · show (7 : ℂ) = 6 + ((circleArc 1 1 (Real.pi / 2) 0 : Circle) : ℂ)⁻¹
    rw [circleArc_zero, Circle.coe_one]
    norm_num
  · show (6 - Complex.I : ℂ) =
      6 + (((1 : Circle) * Circle.exp (1 * (Real.pi / 2) * 1) : Circle) : ℂ)⁻¹
    rw [one_mul, one_mul, mul_one, Circle.coe_exp]
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    ring
  · show (6 + Complex.I : ℂ) =
      6 + ((circleArc (Circle.exp (-(Real.pi / 2))) (-1) (Real.pi / 2) 0 : Circle) : ℂ)⁻¹
    rw [circleArc_zero, hneg, inv_neg, Complex.inv_I, neg_neg]
  · show (5 : ℂ) =
      6 + ((Circle.exp (-(Real.pi / 2)) * Circle.exp (-1 * (Real.pi / 2) * 1) : Circle) : ℂ)⁻¹
    rw [show (-1 * (Real.pi / 2) * 1 : ℝ) = -(Real.pi / 2) by ring, Circle.coe_mul, hneg]
    rw [show -Complex.I * -Complex.I = -1 by rw [neg_mul_neg, Complex.I_mul_I]]
    norm_num

/-- On the second example the D-branes of an open boundary are read off the free boundary next to
its two ends.  The whole free quarter circle before the start of the incoming open boundary is
labelled with its first D-brane `a`, and the whole free quarter circle after its end with its
second D-brane `b`; the outgoing open boundary starts and ends on the same two quarter circles, so
it has the same two D-branes. -/
theorem label_arcParam_of_surface_eq_twoArcs {Λ : Type*} {a b c d : Λ}
    (S : CappedDBraneSurface (oneOne a b) (oneOne c d)) (hS : S.surface = twoArcs) :
    (∀ t ∈ Ioo (-1 : ℝ) 0, ∀ h, S.label ⟨S.surface.arcParam (Sum.inl 0) t, h⟩ = a) ∧
      (∀ t ∈ Ioo (1 : ℝ) 2, ∀ h, S.label ⟨S.surface.arcParam (Sum.inl 0) t, h⟩ = b) ∧
        a = c ∧ b = d := by
  obtain ⟨surface, label, h1, h2, h3⟩ := S
  subst hS
  exact apply_quarterPoint_eq_of_isLocallyConstant h1 h2 h3

/-- The second example as a morphism of `M_Λ` for `Λ = Bool`: the free quarter circle where the
two open boundaries start is labelled `false`, the one where they end `true`, and the circle
around `9` is labelled `false`.  Each open boundary runs from `false` to `true`. -/
def twoArcsBrane : CappedDBraneSurface (oneOne false true) (oneOne false true) where
  surface := twoArcs
  label x := quarterLabel x.1
  isLocallyConstant_label := isLocallyConstant_quarterLabel
  label_start o := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
    exact quarterLabel_quarterPoint_of_mem_Ioo_neg ht o
  label_end o := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with t ht
    exact quarterLabel_quarterPoint_of_mem_Ioo_one ht o

/-- The second example cannot be labelled so that its outgoing open boundary runs between other
D-branes than its incoming one. -/
theorem not_exists_surface_eq_twoArcs :
    ¬ ∃ S : CappedDBraneSurface (oneOne false true) (oneOne true false), S.surface = twoArcs := by
  rintro ⟨S, hS⟩
  exact Bool.false_ne_true (label_arcParam_of_surface_eq_twoArcs S hS).2.2.1

/-! ### Surfaces with free boundary only -/

/-- The sphere minus four discs with all four boundary circles free: an open-closed surface
without closed and without open boundaries. -/
def freeHoles : CappedOpenClosedSurface 0 0 0 0 where
  carrier := OnePoint ℂ
  holes := 4
  coords := fourDiscs
  closed := Function.Embedding.ofIsEmpty
  openHole o := isEmptyElim o
  openStart _ := 1
  openLength _ := Real.pi
  openLength_mem _ := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  openHole_not_mem o := isEmptyElim o
  disjoint_open o := isEmptyElim o
  standing x :=
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _,
      Or.inr ⟨1, fun ⟨c, _⟩ => isEmptyElim c, fun o => isEmptyElim o⟩⟩

/-- The free boundary of a surface without closed and open boundaries is the whole boundary: the
four circles. -/
theorem mem_freeBoundary_freeHoles_iff (x : OnePoint ℂ) :
    x ∈ freeHoles.freeBoundary ↔ ∃ i ζ, x = fourDiscs.boundaryParam i ζ :=
  ⟨fun ⟨i, ζ, _, h⟩ => ⟨i, ζ, h⟩,
    fun ⟨i, ζ, h⟩ => ⟨i, ζ, ⟨fun ⟨c, _⟩ => isEmptyElim c, fun o => isEmptyElim o⟩, h⟩⟩

/-- The point `1` of the circle around `0` is free. -/
theorem one_mem_freeBoundary_freeHoles : ((1 : ℂ) : OnePoint ℂ) ∈ freeHoles.freeBoundary :=
  (mem_freeBoundary_freeHoles_iff _).2
    ⟨0, 1, (coe_eq_fourDiscs_boundaryParam_iff 1 0 1).2 (by rw [centre_zero]; simp)⟩

/-- Boundary data without closed and without open boundaries: the empty object of `M_Λ`. -/
abbrev noBoundary (Λ : Type*) : OpenClosedBoundary Λ := ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- The sphere minus four discs with every free circle labelled `e`: an endomorphism of the empty
object of `M_Λ`.  There is no open boundary, so the labels are constrained by local constancy
alone. -/
def constBrane {Λ : Type*} (e : Λ) : CappedDBraneSurface (noBoundary Λ) (noBoundary Λ) where
  surface := freeHoles
  label _ := e
  isLocallyConstant_label := IsLocallyConstant.const e
  label_start o := isEmptyElim o
  label_end o := isEmptyElim o

/-! ### Maps preserving the labels -/

/-- Between two constant labellings of the same surface, the identity preserves the labels exactly
when the two labels agree. -/
theorem preservesLabels_constBrane_id_iff {Λ : Type*} (e e' : Λ) :
    (constBrane e).PreservesLabels (constBrane e') id ↔ e = e' :=
  ⟨fun h => (h _ one_mem_freeBoundary_freeHoles one_mem_freeBoundary_freeHoles).symm,
    fun h _ _ _ => h.symm⟩

/-- Only the points that a map sends to the free boundary are constrained: the constant map to
the point `∞`, which is on no boundary circle, preserves any labels.  That free boundaries go to
free boundaries is a property of isomorphisms, not of label-preserving maps. -/
theorem preservesLabels_constBrane_infty {Λ : Type*} (e e' : Λ) :
    (constBrane e).PreservesLabels (constBrane e') fun _ => (∞ : OnePoint ℂ) := by
  intro x hx hy
  obtain ⟨i, ζ, h⟩ := (mem_freeBoundary_freeHoles_iff _).1 hy
  exact absurd h (infty_ne_fourDiscs_boundaryParam i ζ)

/-- The identity preserves the labels of the example. -/
theorem preservesLabels_id : fourHolesBrane.PreservesLabels fourHolesBrane id :=
  fun _ _ _ => rfl

/-- The half turn `z ↦ 15 - z` of the sphere about the point `15 / 2`.  It exchanges the circles
around `6` and `9`, and with them the two free arcs of the example. -/
def halfTurn (x : OnePoint ℂ) : OnePoint ℂ := x.elim ∞ fun z => ((15 - z : ℂ) : OnePoint ℂ)

/-- The half turn carries the free point `6 + i`, labelled `false`, to the free point `9 - i`,
labelled `true`: it does not preserve the labels of the example. -/
theorem not_preservesLabels_halfTurn :
    ¬ fourHolesBrane.PreservesLabels fourHolesBrane halfTurn := by
  intro h
  have e : halfTurn ((6 + Complex.I : ℂ) : OnePoint ℂ) = ((9 - Complex.I : ℂ) : OnePoint ℂ) := by
    show ((15 - (6 + Complex.I) : ℂ) : OnePoint ℂ) = _
    congr 1
    ring
  have h1 := h ((6 + Complex.I : ℂ) : OnePoint ℂ) fourHoles_freeBoundary.1
    (e ▸ fourHoles_freeBoundary.2.1)
  have h2 : fourHolesBrane.label ⟨halfTurn ((6 + Complex.I : ℂ) : OnePoint ℂ),
      e ▸ fourHoles_freeBoundary.2.1⟩ = true := by
    show sideLabel (halfTurn ((6 + Complex.I : ℂ) : OnePoint ℂ)) = true
    rw [e]
    exact fourHolesBrane_label.2
  rw [h2, fourHolesBrane_label.1] at h1
  exact Bool.noConfusion h1

/-- For an isomorphism of the underlying surfaces, preserving the labels is the condition of the
source: every free point goes to a free point, and that point carries the same label. -/
theorem preservesLabels_iff_of_isoVia {Λ : Type*} {α β : OpenClosedBoundary Λ}
    {S T : CappedDBraneSurface α β} {Φ : S.surface.carrier → T.surface.carrier}
    (h : S.surface.IsoVia T.surface ∅ Φ) :
    S.PreservesLabels T Φ ↔ ∀ x (hx : x ∈ S.surface.freeBoundary),
      ∃ hy : Φ x ∈ T.surface.freeBoundary, T.label ⟨Φ x, hy⟩ = S.label ⟨x, hx⟩ :=
  ⟨fun hl x hx => ⟨mapsTo_freeBoundary_of_isoVia h hx, hl x hx _⟩,
    fun hl x hx _ => (hl x hx).2⟩

/-! ### Classes of D-brane surfaces -/

/-- D-brane surfaces related by a label-preserving isomorphism are the same morphism of `M_Λ`. -/
theorem mk_eq_mk {Λ : Type*} {α β : OpenClosedBoundary Λ} {S T : CappedDBraneSurface α β}
    {Φ : S.surface.carrier → T.surface.carrier} (h : S.surface.IsoVia T.surface ∅ Φ)
    (hl : S.PreservesLabels T Φ) : Moduli.mk S = Moduli.mk T :=
  Quot.sound ⟨Φ, h, hl⟩

/-- Every point of `Moduli α β` is the class of a D-brane surface. -/
theorem exists_mk_eq {Λ : Type*} {α β : OpenClosedBoundary Λ} (x : Moduli α β) :
    ∃ S, Moduli.mk S = x :=
  Quot.exists_rep x

/-- A label-preserving isomorphism matches the D-branes that label the free boundaries: free
points go to free points, in both directions. -/
theorem range_label_eq_of_isoVia {Λ : Type*} {α β : OpenClosedBoundary Λ} {S T : CappedDBraneSurface α β}
    {Φ : S.surface.carrier → T.surface.carrier} (h : S.surface.IsoVia T.surface ∅ Φ)
    (hl : S.PreservesLabels T Φ) : range S.label = range T.label := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact ⟨⟨Φ x, mapsTo_freeBoundary_of_isoVia h hx⟩, hl x hx _⟩
  · rintro _ ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨Ψ, hΨ, hinv⟩ := exists_isoVia_symm h
    have hy' : y ∈ T.surface.coords.surface := by
      obtain ⟨j, ξ, -, rfl⟩ := hy
      exact T.surface.coords.boundaryParam_mem_surface j ξ
    have e : Φ (Ψ y) = y := hinv.2 hy'
    have hx := mapsTo_freeBoundary_of_isoVia hΨ hy
    have hy₂ : Φ (Ψ y) ∈ T.surface.freeBoundary := by
      rw [e]
      exact hy
    exact ⟨⟨Ψ y, hx⟩, (hl (Ψ y) hx hy₂).symm.trans (congrArg T.label (Subtype.ext e))⟩

/-- The set of D-branes that label the free boundary is an invariant of the morphism of `M_Λ`. -/
theorem range_label_eq_of_mk_eq {Λ : Type*} {α β : OpenClosedBoundary Λ} {S T : CappedDBraneSurface α β}
    (h : Moduli.mk S = Moduli.mk T) : range S.label = range T.label :=
  congrArg (Quot.lift (fun S : CappedDBraneSurface α β => range S.label)
    fun _ _ ⟨_, hΦ, hl⟩ => range_label_eq_of_isoVia hΦ hl) h

/-- The morphisms of `M_Λ` given by the sphere minus four discs with all its boundary circles
labelled `e` are different for different `e`. -/
theorem mk_constBrane_injective {Λ : Type*} :
    Function.Injective fun e : Λ => Moduli.mk (constBrane e) := by
  intro e e' h
  have h1 : e ∈ range (constBrane e').label :=
    range_label_eq_of_mk_eq h ▸ ⟨⟨_, one_mem_freeBoundary_freeHoles⟩, rfl⟩
  obtain ⟨_, rfl⟩ := h1
  rfl

end CappedDBraneSurface.Sanity

end
