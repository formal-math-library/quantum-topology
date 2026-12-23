import Canon.AlgebraicTopology.EquivariantCohomology.OrbitHomotopyCategory
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Topology.Connected.PathConnected

/-!
# `G`-maps between orbits and their `G`-homotopy classes

Lemmas on the equivariant maps `G/H → G/K` between the orbits of a topological group `G`, and on
the homotopy category `hO` of the orbit category (`CategoryTheory.OrbitHomotopyCategory`).

## Main results

* `ClosedSubgroup.top`, `ClosedSubgroup.bot`: the whole group and the trivial subgroup as closed
  subgroups.
* `Action.orbitProj`, `Action.orbitTranslate`: the projection `G/H → G/K` for `H ≤ K`, and the
  translation of `G/H` by an element of a commutative group.
* `CategoryTheory.TopOrbitCategory.orbit`, `CategoryTheory.TopOrbitCategory.homMk`: the orbit
  `G/H` as an object of the orbit category `O`, and a `G`-map as a morphism of `O`.
* `CategoryTheory.OrbitHomotopyCategory.orbit`, `CategoryTheory.OrbitHomotopyCategory.homClass`:
  the orbit `G/H` as an object of `hO`, and the class in `hO` of a `G`-map.
* `CategoryTheory.TopOrbitCategory.gHomotopic_of_smul`: for a commutative group, two `G`-maps that
  differ by a translation joined to the identity by a path are `G`-homotopic.
* `CategoryTheory.OrbitHomotopyCategory.subsingleton_hom`: for a commutative path-connected
  group, `hO` has at most one morphism between two orbits.
* `CategoryTheory.OrbitHomotopyCategory.nonempty_hom_iff`: for a commutative group, there is a
  morphism `G/H → G/K` in `hO` exactly when `H ≤ K`.
* `CategoryTheory.OrbitHomotopyCategory.isEmpty_hom_of_ne_top`: there is no morphism `G/G → G/H`
  unless `H = G`.
* `CategoryTheory.yoneda_comp_free_map_ne_id`: a non-identity endomorphism acts non-trivially on
  the free abelian group on the morphisms into its object.
-/

universe u

open CategoryTheory Opposite

namespace ClosedSubgroup

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The whole group `G` as a closed subgroup; its orbit `G/G` is a point. -/
def top : ClosedSubgroup G :=
  ⟨⊤, isClosed_univ⟩

/-- The trivial subgroup of a `T₁` group as a closed subgroup; its orbit `G/1` is `G`. -/
def bot [T1Space G] : ClosedSubgroup G :=
  ⟨⊥, isClosed_singleton⟩

/-- The subgroup underlying the closed subgroup `top G` is the whole group. -/
@[simp]
lemma toSubgroup_top : (top G).toSubgroup = ⊤ :=
  rfl

end ClosedSubgroup

namespace Action

section Group

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The underlying map of cosets `G/H → G/K` of a `G`-map of orbits. -/
def orbitHomFun {H K : Subgroup G} (f : orbit G H ⟶ orbit G K) : G ⧸ H → G ⧸ K :=
  fun x => f.hom.hom x

/-- A `G`-map `G/H → G/K` commutes with the translations. -/
lemma orbitHomFun_smul {H K : Subgroup G} (f : orbit G H ⟶ orbit G K) (g : G) (x : G ⧸ H) :
    orbitHomFun f (g • x) = g • orbitHomFun f x :=
  DFunLike.congr_fun (congrArg TopCat.Hom.hom (f.comm g)) x

/-- A `G`-map `G/H → G/K` is determined by the image of the coset of `1`. -/
lemma orbitHomFun_mk {H K : Subgroup G} (f : orbit G H ⟶ orbit G K) (g : G) :
    orbitHomFun f (QuotientGroup.mk g) = g • orbitHomFun f (QuotientGroup.mk 1) := by
  rw [← orbitHomFun_smul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- The projection `G/H → G/K`, `gH ↦ gK`, for `H ≤ K`, as a `G`-map. -/
def orbitProj {H K : Subgroup G} (h : H ≤ K) : orbit G H ⟶ orbit G K where
  hom := TopCat.ofHom ⟨Subgroup.quotientMapOfLE h, continuous_id.quotient_map' _⟩
  comm _ := TopCat.ext fun x => Quotient.inductionOn' x fun _ => rfl

/-- The projection `orbitProj h` from `G/H` to `G/K`, for `H ≤ K`, sends the coset of `g` to the
coset of `g`. -/
@[simp]
lemma orbitHomFun_orbitProj_mk {H K : Subgroup G} (h : H ≤ K) (g : G) :
    orbitHomFun (orbitProj h) (QuotientGroup.mk g) = QuotientGroup.mk g :=
  rfl

/-- If there is a `G`-map `G/G → G/H`, then `H = G`: the image of the point is fixed by `G`. -/
lemma eq_top_of_orbit_hom {H : Subgroup G} (f : orbit G ⊤ ⟶ orbit G H) : H = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (orbitHomFun f (QuotientGroup.mk 1))
  have h₁ : ∀ k : G, (QuotientGroup.mk (k * a) : G ⧸ H) = QuotientGroup.mk a := fun k => by
    have e := orbitHomFun_smul f k (QuotientGroup.mk 1)
    rw [MulAction.Quotient.smul_mk,
      (QuotientGroup.eq.2 (Subgroup.mem_top _) : (QuotientGroup.mk (k • 1) : G ⧸ (⊤ : Subgroup G)) =
        QuotientGroup.mk 1), ← ha] at e
    exact (MulAction.Quotient.smul_mk H k a).symm.trans e.symm
  have h₂ := QuotientGroup.eq.1 (h₁ (a * g * a⁻¹))
  simpa [mul_assoc] using H.inv_mem h₂

end Group

section CommGroup

variable {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- For a commutative group, the translation `x ↦ a • x` of an orbit `A/H` is an `A`-map. -/
def orbitTranslate (a : A) (H : Subgroup A) : orbit A H ⟶ orbit A H where
  hom := (orbit A H).ρ a
  comm g := by
    rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]

/-- The translation `orbitTranslate a H` of the orbit `A/H` sends `x` to `a • x`. -/
@[simp]
lemma orbitHomFun_orbitTranslate (a : A) (H : Subgroup A) (x : A ⧸ H) :
    orbitHomFun (orbitTranslate a H) x = a • x :=
  rfl

/-- The translation of `A/1` by an element `a ≠ 1` is not the identity. -/
lemma orbitTranslate_bot_ne_id {a : A} (ha : a ≠ 1) :
    orbitTranslate a (⊥ : Subgroup A) ≠ 𝟙 (orbit A ⊥) := by
  intro h
  have e : a • (QuotientGroup.mk 1 : A ⧸ (⊥ : Subgroup A)) = QuotientGroup.mk 1 :=
    congrArg (fun ψ => orbitHomFun ψ (QuotientGroup.mk 1)) h
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, Subgroup.mem_bot] at e
  exact ha (by simpa using e)

/-- For a commutative group, an `A`-map `A/H → A/K` exists only if `H ≤ K`. -/
lemma le_of_orbit_hom {H K : Subgroup A} (f : orbit A H ⟶ orbit A K) : H ≤ K := by
  intro h hh
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (orbitHomFun f (QuotientGroup.mk 1))
  have e := orbitHomFun_smul f h (QuotientGroup.mk 1)
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
    (QuotientGroup.eq.2 (by simpa using hh) : (QuotientGroup.mk h : A ⧸ H) = QuotientGroup.mk 1),
    ← ha, MulAction.Quotient.smul_mk, smul_eq_mul] at e
  simpa using QuotientGroup.eq.1 e

/-- For a commutative group, two `A`-maps `A/H → A/K` differ by a translation. -/
lemma exists_smul_eq_of_orbit_hom {H K : Subgroup A} (f₀ f₁ : orbit A H ⟶ orbit A K) :
    ∃ b : A, ∀ x : A ⧸ H, orbitHomFun f₁ x = b • orbitHomFun f₀ x := by
  obtain ⟨a₀, h₀⟩ := QuotientGroup.mk_surjective (orbitHomFun f₀ (QuotientGroup.mk 1))
  obtain ⟨a₁, h₁⟩ := QuotientGroup.mk_surjective (orbitHomFun f₁ (QuotientGroup.mk 1))
  refine ⟨a₁ * a₀⁻¹, fun x => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [orbitHomFun_mk f₁, orbitHomFun_mk f₀, ← h₀, ← h₁]
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
  exact congrArg _ (by rw [mul_comm g a₁, mul_assoc, mul_left_comm a₀⁻¹ g a₀, inv_mul_cancel,
    mul_one])

end CommGroup

end Action

namespace CategoryTheory

namespace TopOrbitCategory

section Group

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The orbit `G/H` of a closed subgroup `H`, as an object of the orbit category `O`. -/
def orbit (H : ClosedSubgroup G) : TopOrbitCategory G :=
  H

/-- A `G`-map `G/H → G/K`, as a morphism of the orbit category `O`. -/
def homMk {H K : ClosedSubgroup G}
    (f : Action.orbit G H.toSubgroup ⟶ Action.orbit G K.toSubgroup) : orbit H ⟶ orbit K :=
  InducedCategory.homMk f

end Group

variable {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- For a commutative group, two `A`-maps of orbits that differ by the translation by `b` are
`A`-homotopic as soon as `b` is joined to `1` by a path `γ`: the homotopy is
`(t, x) ↦ γ(t) • f₀(x)`. -/
lemma gHomotopic_of_smul {X Y : TopOrbitCategory A} (f₀ f₁ : X ⟶ Y) {b : A} (γ : Path (1 : A) b)
    (h : ∀ x, Action.orbitHomFun f₁.hom x = b • Action.orbitHomFun f₀.hom x) :
    GHomotopic A f₀ f₁ := by
  let F : C(unitInterval × (A ⧸ X.toSubgroup), A ⧸ Y.toSubgroup) :=
    ⟨fun p => γ p.1 • Action.orbitHomFun f₀.hom p.2,
      (γ.continuous.comp continuous_fst).smul (f₀.hom.hom.hom.continuous.comp continuous_snd)⟩
  exact ⟨{
    toContinuousMap := F
    map_zero_left := fun x => by
      change γ 0 • Action.orbitHomFun f₀.hom x = Action.orbitHomFun f₀.hom x
      rw [γ.source, one_smul]
    map_one_left := fun x => by
      change γ 1 • Action.orbitHomFun f₀.hom x = Action.orbitHomFun f₁.hom x
      rw [γ.target]
      exact (h x).symm
    prop' := fun t g => ContinuousMap.ext fun (x : A ⧸ X.toSubgroup) => by
      change γ t • Action.orbitHomFun f₀.hom (g • x) = g • γ t • Action.orbitHomFun f₀.hom x
      rw [Action.orbitHomFun_smul, smul_comm] }⟩

/-- In the orbit category of a commutative `T₁` group, the translation of `A/1` by an element
`a ≠ 1` is not the identity morphism. -/
lemma homMk_orbitTranslate_bot_ne_id [T1Space A] {a : A} (ha : a ≠ 1) :
    homMk (Action.orbitTranslate a (ClosedSubgroup.bot A).toSubgroup) ≠
      𝟙 (orbit (ClosedSubgroup.bot A)) := by
  intro h
  have e := congrArg InducedCategory.Hom.hom h
  exact Action.orbitTranslate_bot_ne_id ha e

end TopOrbitCategory

namespace OrbitHomotopyCategory

section Group

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The orbit `G/H` of a closed subgroup `H`, as an object of `hO`. -/
def orbit (H : ClosedSubgroup G) : OrbitHomotopyCategory G :=
  ⟨TopOrbitCategory.orbit H⟩

/-- The morphism `G/H → G/K` of `hO` given by a `G`-map: its `G`-homotopy class. -/
def homClass {H K : ClosedSubgroup G}
    (f : Action.orbit G H.toSubgroup ⟶ Action.orbit G K.toSubgroup) : orbit H ⟶ orbit K :=
  (Quotient.functor _).map (TopOrbitCategory.homMk f)

/-- `G`-homotopic `G`-maps have the same class in `hO`. -/
lemma homClass_eq_of_gHomotopic {H K : ClosedSubgroup G}
    {f₀ f₁ : Action.orbit G H.toSubgroup ⟶ Action.orbit G K.toSubgroup}
    (h : TopOrbitCategory.GHomotopic G (TopOrbitCategory.homMk f₀) (TopOrbitCategory.homMk f₁)) :
    homClass f₀ = homClass f₁ :=
  Quotient.sound _ h

/-- Every morphism of `hO` is the class of a `G`-map. -/
lemma homClass_surjective {H K : ClosedSubgroup G} :
    Function.Surjective (homClass (H := H) (K := K)) := fun φ => by
  obtain ⟨f, rfl⟩ := (Quotient.functor (TopOrbitCategory.GHomotopic G)).map_surjective φ
  exact ⟨f.hom, rfl⟩

/-- There is no morphism `G/G → G/H` in `hO` unless `H = G`: a `G`-map from the one-point orbit
picks a point of `G/H` fixed by every translation. -/
lemma isEmpty_hom_of_ne_top {H K : ClosedSubgroup G} (hH : H.toSubgroup = ⊤)
    (hK : K.toSubgroup ≠ ⊤) : IsEmpty (orbit H ⟶ orbit K) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨f, -⟩ := homClass_surjective φ
  obtain ⟨H, hHc⟩ := H
  cases hH
  exact hK (Action.eq_top_of_orbit_hom f)

end Group

section CommGroup

variable {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- For a commutative path-connected group, such as the circle, `hO` has at most one morphism
between two orbits: any two `A`-maps `A/H → A/K` are `A`-homotopic. -/
lemma subsingleton_hom [PathConnectedSpace A] (H K : ClosedSubgroup A) :
    Subsingleton (orbit H ⟶ orbit K) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨f, rfl⟩ := homClass_surjective φ
  obtain ⟨g, rfl⟩ := homClass_surjective ψ
  obtain ⟨b, hb⟩ := Action.exists_smul_eq_of_orbit_hom f g
  exact homClass_eq_of_gHomotopic (TopOrbitCategory.gHomotopic_of_smul _ _
    (PathConnectedSpace.somePath 1 b) hb)

/-- For a commutative path-connected group, the translation of an orbit by any element is the
identity of `hO`. -/
lemma homClass_orbitTranslate [PathConnectedSpace A] (a : A) (H : ClosedSubgroup A) :
    homClass (Action.orbitTranslate a H.toSubgroup) = 𝟙 (orbit H) :=
  (subsingleton_hom H H).elim _ _

/-- For a commutative group, there is a morphism `A/H → A/K` in `hO` exactly when `H ≤ K`. -/
lemma nonempty_hom_iff (H K : ClosedSubgroup A) : Nonempty (orbit H ⟶ orbit K) ↔ H ≤ K := by
  refine ⟨fun ⟨φ⟩ => ?_, fun h => ⟨homClass (Action.orbitProj h)⟩⟩
  obtain ⟨f, -⟩ := homClass_surjective φ
  exact Action.le_of_orbit_hom f

end CommGroup

end OrbitHomotopyCategory

/-- A non-identity endomorphism `φ` of `X` acts non-trivially on the free abelian group on the
morphisms into `X`: it sends the generator `𝟙 X` to the generator `φ`. -/
lemma yoneda_comp_free_map_ne_id {C : Type*} [Category.{u} C] {X : C} {φ : X ⟶ X} (h : φ ≠ 𝟙 X) :
    (yoneda.obj X ⋙ AddCommGrpCat.free).map φ.op ≠ 𝟙 _ := by
  intro e
  have e' := congrArg (fun ψ => AddCommGrpCat.Hom.hom ψ (FreeAbelianGroup.of (𝟙 X))) e
  change FreeAbelianGroup.map _ (FreeAbelianGroup.of (𝟙 X)) = FreeAbelianGroup.of (𝟙 X) at e'
  rw [FreeAbelianGroup.map_of_apply] at e'
  exact h ((Category.comp_id φ).symm.trans (FreeAbelianGroup.of_injective e'))

end CategoryTheory
