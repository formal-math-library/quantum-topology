import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence.LoopInclusion
import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Equivariant.StrictFiber
import Canon.Lemmas.OrthogonalSpectrum.Const
import Canon.Models.WirthmullerSpectra

/-!
# Tests for `OrthogonalGSpectrum.strictFiberWithMap`

The pair `strictFiberWithMap f` consists of the strict fiber of `f : X ⟶ Y` and its morphism `j`
to the homotopy fiber. Throughout, `toHomotopyFiber f` is the morphism `j`, and `incl f` is the
morphism from the strict fiber to `X` obtained from `j` by the projection from the homotopy
fiber to `X`.

## The strict fiber

* `incl_apply_val`, `range_incl`, `isEmbedding_incl`, `incl_apply`: at each level the strict
  fiber of `f` is the fiber of `f` over the base point, a subspace of `X` with the base point,
  the actions and the structure maps of `X`, and `incl f` is its inclusion.
* `incl_comp`, `existsUnique_comp_incl_eq`: the strict fiber is the pullback of `f` along the
  morphism from the trivial spectrum to `Y`.
* Values: the strict fiber of an identity is a point at each level (`range_incl_id`); the
  strict fiber of a trivial morphism is its source (`bijective_incl_trivialHom`); the strict
  fiber of the projection from the homotopy fiber of `f : X ⟶ Y` is the spectrum of the loops
  of `Y` (`exists_homeomorph_strictFiber_homotopyFiberProj`).
* The sphere spectrum with the trivial action of a group: `incl_sphereSpectrum`,
  `strictFiber_homotopyFiberProj_sphereSpectrum`. A spectrum with two points at each level:
  `range_incl_boolSpectrum`.

## The morphism to the homotopy fiber

* `toHomotopyFiber_apply`, `eq_toHomotopyFiber`,
  `range_toHomotopyFiber`: the morphism sends a point to itself with the constant
  path at the base point, which determines it, and its image consists of the points whose path
  is constant at the base point.
* `isEmbedding_toHomotopyFiber`: it is a topological embedding at each level.
* `toHomotopyFiber_sphereSpectrum`: for the identity of the sphere spectrum it is not
  surjective, the circle having a loop which is not constant.
* `bijective_toHomotopyFiber_boolSpectrum`: for a spectrum with discrete levels it is a
  bijection at each level.
-/

namespace OrthogonalGSpectrum.StrictFiberSanity

open CategoryTheory OnePoint unitInterval

variable {G : Type} [Group G] [TopologicalSpace G]

section General

variable {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)

/-- The morphism from the strict fiber of `f : X ⟶ Y` to `X`: the morphism `j` to the homotopy
fiber of `f` followed by the projection from the homotopy fiber to `X`. -/
def incl : strictFiber f ⟶ X :=
  (strictFiberWithMap f).2 ≫ homotopyFiberProj f

/-- The morphism `j` of `strictFiberWithMap f`, from the strict fiber of `f` to the homotopy
fiber of `f`. -/
def toHomotopyFiber : strictFiber f ⟶ homotopyFiberSpectrum f :=
  (strictFiberWithMap f).2

/-- **The strict fiber.** The first component of `strictFiberWithMap f` is the spectrum
`OrthogonalGSpectrum.strictFiber f`, whose levels, actions and structure maps the tests below
describe through its inclusion `incl f` into `X`. -/
theorem fst_strictFiberWithMap : (strictFiberWithMap f).1 = strictFiber f :=
  rfl

/-- **The inclusion.** At each level a point of the strict fiber of `f : X ⟶ Y` is a point of
`X`, to which `incl f` sends it. -/
theorem incl_apply_val (n : ℕ) (x : (strictFiber f).obj.V.X n) :
    (incl f).hom.hom.f n x = x.1 :=
  rfl

/-- **The points of the strict fiber.** At each level the morphism `incl f` from the strict
fiber of `f` to the source of `f` is injective, and its image is the fiber of `f` over the base
point. -/
theorem range_incl (n : ℕ) :
    Function.Injective ((incl f).hom.hom.f n) ∧
      Set.range ((incl f).hom.hom.f n) = {x | f.hom.hom.f n x = Y.obj.V.base n} :=
  ⟨Subtype.val_injective, Subtype.range_coe_subtype⟩

/-- **The topology of the strict fiber.** At each level the strict fiber of `f` is a subspace of
the source of `f`. -/
theorem isEmbedding_incl (n : ℕ) : Topology.IsEmbedding ((incl f).hom.hom.f n) :=
  Topology.IsEmbedding.subtypeVal

/-- **The structure of the strict fiber is that of the source.** The morphism `incl f` from the
strict fiber of `f : X ⟶ Y` to `X` carries the base point, the action of the orthogonal group,
the action of `G` and the structure maps of the strict fiber to those of `X`. -/
theorem incl_apply (n : ℕ) (x : (strictFiber f).obj.V.X n) :
    (incl f).hom.hom.f n ((strictFiber f).obj.V.base n) = X.obj.V.base n ∧
    (∀ A, (incl f).hom.hom.f n ((strictFiber f).obj.V.act n A x) =
      X.obj.V.act n A ((incl f).hom.hom.f n x)) ∧
    (∀ g : G, (incl f).hom.hom.f n (((strictFiber f).obj.ρ g).f n x) =
      (X.obj.ρ g).f n ((incl f).hom.hom.f n x)) ∧
    ∀ m k (h : n + m = k) v, (incl f).hom.hom.f k ((strictFiber f).obj.V.σ n m k h x v) =
      X.obj.V.σ n m k h ((incl f).hom.hom.f n x) v :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

/-- **The composite with `f`** of the morphism `incl f` from the strict fiber is the trivial
morphism. -/
theorem incl_comp : incl f ≫ f = trivialHom (strictFiber f) Y :=
  hom_ext_levels fun _ x => x.2

/-- **The universal property.** The strict fiber of `f : X ⟶ Y` is the pullback of `f` along
the morphism from the trivial spectrum to `Y`: a morphism `g : Z ⟶ X` of orthogonal `G`-spectra
whose composite with `f` is trivial factors through `incl f`, by a unique morphism of orthogonal
`G`-spectra. -/
theorem existsUnique_comp_incl_eq {Z : OrthogonalGSpectrum.{0} G} (g : Z ⟶ X)
    (hg : g ≫ f = trivialHom Z Y) : ∃! h : Z ⟶ strictFiber f, h ≫ incl f = g := by
  have hz : ∀ n (z : Z.obj.V.X n), f.hom.hom.f n (g.hom.hom.f n z) = Y.obj.V.base n :=
    fun n z => congrArg (fun φ : Z ⟶ Y => φ.hom.hom.f n z) hg
  refine ⟨ObjectProperty.homMk
    { hom := ⟨fun n z => ⟨g.hom.hom.f n z, hz n z⟩,
        fun n => (g.hom.hom.continuous_f n).subtype_mk _,
        fun n => Subtype.ext (g.hom.hom.f_base n),
        fun n A z => Subtype.ext (g.hom.hom.f_act n A z),
        fun n m k h z v => Subtype.ext (g.hom.hom.f_σ n m k h z v)⟩
      comm := fun k => hom_ext_of_f_eq (funext fun n => funext fun z => Subtype.ext
        (congrArg (fun ψ : Z.obj.V ⟶ X.obj.V => ψ.f n z) (g.hom.comm k))) },
    hom_ext_levels fun _ _ => rfl, fun h' hh' => hom_ext_levels fun n z => Subtype.ext ?_⟩
  exact congrArg (fun φ : Z ⟶ X => φ.hom.hom.f n z) hh'

/-- **The strict fiber of an identity** has one point at each level: the image of its inclusion
is the base point, and the inclusion is injective by `range_incl`. -/
theorem range_incl_id (X : OrthogonalGSpectrum.{0} G) (n : ℕ) :
    Set.range ((incl (𝟙 X)).hom.hom.f n) = {X.obj.V.base n} :=
  (range_incl (𝟙 X) n).2

/-- **The strict fiber of the trivial morphism** `X ⟶ Y` is `X`: at each level the morphism
`incl` is a bijection. -/
theorem bijective_incl_trivialHom (X Y : OrthogonalGSpectrum.{0} G) (n : ℕ) :
    Function.Bijective ((incl (trivialHom X Y)).hom.hom.f n) :=
  ⟨Subtype.val_injective, fun x => ⟨⟨x, rfl⟩, rfl⟩⟩

/-- **The fiber of the projection from the homotopy fiber.** The strict fiber of the projection
`F(f) ⟶ X` from the homotopy fiber of `f : X ⟶ Y` is the loop spectrum of `Y`: each of its
levels is homeomorphic to the space of the loops of the level of `Y` at the base point, a point
of the fiber going to its path. -/
theorem exists_homeomorph_strictFiber_homotopyFiberProj (n : ℕ) :
    ∃ e : (strictFiber (homotopyFiberProj f)).obj.V.X n ≃ₜ
        {p : C(I, Y.obj.V.X n) // p 0 = Y.obj.V.base n ∧ p 1 = Y.obj.V.base n},
      ∀ q, (e q : C(I, Y.obj.V.X n)) = ((incl (homotopyFiberProj f)).hom.hom.f n q).1.1 := by
  refine ⟨{ toFun := fun q => ⟨q.1.1.1, q.1.2.1, q.1.2.2.trans
              ((congrArg (f.hom.hom.f n) q.2).trans (f.hom.hom.f_base n))⟩
            invFun := fun p => ⟨⟨(p.1, X.obj.V.base n), p.2.1,
              p.2.2.trans (f.hom.hom.f_base n).symm⟩, rfl⟩
            left_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext rfl q.2.symm))
            right_inv := fun p => rfl
            continuous_toFun := by
              have h1 := (incl (homotopyFiberProj f)).hom.hom.continuous_f n
              have h2 : Continuous fun q : (homotopyFiberSpectrum f).obj.V.X n => q.1.1 :=
                continuous_fst.comp continuous_subtype_val
              exact (h2.comp h1).subtype_mk _
            continuous_invFun := by
              refine (isEmbedding_incl (homotopyFiberProj f) n).continuous_iff.2 ?_
              exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _ },
    fun q => rfl⟩

/-- **The values of the morphism to the homotopy fiber.** At each level the morphism from the
strict fiber of `f : X ⟶ Y` to the homotopy fiber sends a point `x` to the pair of the point `x`
of `X` and the path in `Y` which is constant at the base point. -/
theorem toHomotopyFiber_apply (n : ℕ) (x : (strictFiber f).obj.V.X n) :
    ((toHomotopyFiber f).hom.hom.f n x).1.2 = x.1 ∧
      ∀ t, ((toHomotopyFiber f).hom.hom.f n x).1.1 t = Y.obj.V.base n :=
  ⟨rfl, fun _ => rfl⟩

/-- **The image of the morphism to the homotopy fiber.** At each level the morphism from the
strict fiber to the homotopy fiber is injective, and its image consists of the points of the
homotopy fiber whose path is constant at the base point. -/
theorem range_toHomotopyFiber (n : ℕ) :
    Function.Injective ((toHomotopyFiber f).hom.hom.f n) ∧
      Set.range ((toHomotopyFiber f).hom.hom.f n) =
        {q | ∀ t, q.1.1 t = Y.obj.V.base n} := by
  refine ⟨fun x y h => Subtype.ext (congrArg (fun q : (homotopyFiberSpectrum f).obj.V.X n =>
    q.1.2) h), Set.ext fun q => ⟨?_, fun hq => ⟨⟨q.1.2, ?_⟩, ?_⟩⟩⟩
  · rintro ⟨x, rfl⟩ t
    rfl
  · exact q.2.2.symm.trans (hq 1)
  · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t => (hq t).symm) rfl)

/-- **The morphism to the homotopy fiber is determined** by its values: a morphism from the
strict fiber to the homotopy fiber which sends each point `x` to a pair of the point `x` and a
path which is constant at the base point is the morphism `j`. -/
theorem eq_toHomotopyFiber (k : strictFiber f ⟶ homotopyFiberSpectrum f)
    (hk : ∀ n x, (k.hom.hom.f n x).1.2 = x.1)
    (hpath : ∀ n x t, (k.hom.hom.f n x).1.1 t = Y.obj.V.base n) :
    k = toHomotopyFiber f :=
  hom_ext_levels fun n x => Subtype.ext (Prod.ext (ContinuousMap.ext fun t => hpath n x t)
    (hk n x))

/-- **A topological embedding.** At each level the morphism from the strict fiber to the
homotopy fiber is a topological embedding. -/
theorem isEmbedding_toHomotopyFiber (n : ℕ) :
    Topology.IsEmbedding ((toHomotopyFiber f).hom.hom.f n) := by
  have h1 : Topology.IsEmbedding ((incl f).hom.hom.f n) := isEmbedding_incl f n
  have h2 : (incl f).hom.hom.f n =
      (homotopyFiberProj f).hom.hom.f n ∘ (toHomotopyFiber f).hom.hom.f n := rfl
  rw [h2] at h1
  exact Topology.IsEmbedding.of_comp ((toHomotopyFiber f).hom.hom.continuous_f n)
    ((homotopyFiberProj f).hom.hom.continuous_f n) h1

end General

section Sphere

/-- The level `0` of the sphere spectrum has a point which is not the base point. -/
theorem sphereSpectrum_zero_ne_base :
    (((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) : WirthmullerSanity.sphereSpectrum.X 0) ≠
      WirthmullerSanity.sphereSpectrum.base 0 :=
  OnePoint.coe_ne_infty _

/-- In the level `1` of the sphere spectrum, the circle `ℝ ∪ {∞}`, there is a loop at the base
point `∞` which is not constant. -/
theorem exists_loop_sphereSpectrum_one :
    ∃ p : C(I, WirthmullerSanity.sphereSpectrum.X 1),
      p 0 = WirthmullerSanity.sphereSpectrum.base 1 ∧
      p 1 = WirthmullerSanity.sphereSpectrum.base 1 ∧
      ∃ t, p t ≠ WirthmullerSanity.sphereSpectrum.base 1 := by
  let e : OnePoint ℝ ≃ₜ OnePoint (Fin 1 → ℝ) :=
    (Homeomorph.funUnique (Fin 1) ℝ).symm.onePointCongr
  have he : ∀ z : OnePoint ℝ, e z = ∞ ↔ z = ∞ := fun z => by
    induction z using OnePoint.rec with
    | infty => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | coe a => exact ⟨fun h => absurd h (OnePoint.coe_ne_infty _), fun h =>
        absurd h (OnePoint.coe_ne_infty _)⟩
  refine ⟨(e : C(OnePoint ℝ, OnePoint (Fin 1 → ℝ))).comp CoordinateFree.GPrespectrum.circleQuot,
    (he _).2 CoordinateFree.GPrespectrum.circleQuot_zero,
    (he _).2 CoordinateFree.GPrespectrum.circleQuot_one, ⟨1 / 2, by norm_num, by norm_num⟩,
    fun h => ?_⟩
  have h1 := (CoordinateFree.GPrespectrum.circleQuot_eq_infty_iff _).1 ((he _).1 h)
  norm_num at h1

variable (G)

/-- **The sphere spectrum.** For the sphere spectrum with the trivial action of `G`, the strict
fiber of the identity is not the whole spectrum: at the level `0`, where the sphere spectrum has
two points, the morphism `incl` is not surjective. The strict fiber of the trivial morphism of
the sphere spectrum is the whole sphere spectrum. -/
theorem incl_sphereSpectrum :
    ¬Function.Surjective ((incl
      (𝟙 ((OrthogonalSpectrum.trivialAction G).obj WirthmullerSanity.sphereSpectrum))).hom.hom.f
        0) ∧
    ∀ n, Function.Bijective ((incl
      (trivialHom ((OrthogonalSpectrum.trivialAction G).obj WirthmullerSanity.sphereSpectrum)
        ((OrthogonalSpectrum.trivialAction G).obj WirthmullerSanity.sphereSpectrum))).hom.hom.f
          n) := by
  refine ⟨fun h => ?_, fun n => bijective_incl_trivialHom _ _ n⟩
  obtain ⟨x, hx⟩ := h (((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))
  exact sphereSpectrum_zero_ne_base (hx.symm.trans x.2)

/-- **The strict fiber is not the homotopy fiber.** For the identity of the sphere spectrum with
the trivial action of `G`, the morphism from the strict fiber to the homotopy fiber is not
surjective at the level `1`: the strict fiber is a point, and the homotopy fiber contains the
loops of the circle at the base point, one of which is not constant. -/
theorem toHomotopyFiber_sphereSpectrum :
    ¬Function.Surjective ((toHomotopyFiber
      (𝟙 ((OrthogonalSpectrum.trivialAction G).obj WirthmullerSanity.sphereSpectrum))).hom.hom.f
        1) := by
  intro h
  obtain ⟨p, h0, h1, t, ht⟩ := exists_loop_sphereSpectrum_one
  obtain ⟨x, hx⟩ := h ⟨(p, WirthmullerSanity.sphereSpectrum.base 1), h0, h1⟩
  exact ht (congrArg (fun q : (homotopyFiberSpectrum (𝟙 ((OrthogonalSpectrum.trivialAction
    G).obj WirthmullerSanity.sphereSpectrum))).obj.V.X 1 => q.1.1 t) hx).symm

/-- **Loops of the circle as a strict fiber.** For the identity of the sphere spectrum with the
trivial action of `G`, the strict fiber of the projection from the homotopy fiber is neither a
point nor the whole homotopy fiber at the level `1`: it has two different points, and the
morphism `incl` is not surjective. -/
theorem strictFiber_homotopyFiberProj_sphereSpectrum :
    (∃ x y : (strictFiber (homotopyFiberProj
      (𝟙 ((OrthogonalSpectrum.trivialAction G).obj WirthmullerSanity.sphereSpectrum)))).obj.V.X 1,
        x ≠ y) ∧
    ¬Function.Surjective ((incl (homotopyFiberProj
      (𝟙 ((OrthogonalSpectrum.trivialAction G).obj WirthmullerSanity.sphereSpectrum)))).hom.hom.f
        1) := by
  obtain ⟨p, h0, h1, t, ht⟩ := exists_loop_sphereSpectrum_one
  refine ⟨⟨⟨⟨(p, WirthmullerSanity.sphereSpectrum.base 1), h0, h1⟩, rfl⟩,
    ⟨⟨(ContinuousMap.const I (WirthmullerSanity.sphereSpectrum.base 1),
      WirthmullerSanity.sphereSpectrum.base 1), rfl, rfl⟩, rfl⟩, fun e => ?_⟩, fun h => ?_⟩
  · exact ht (congrArg (fun q : (strictFiber (homotopyFiberProj
      (𝟙 ((OrthogonalSpectrum.trivialAction G).obj WirthmullerSanity.sphereSpectrum)))).obj.V.X 1 =>
        q.1.1.1 t) e)
  · let c : C(I, I) := ⟨fun s => s * t, continuous_id.mul continuous_const⟩
    have hc0 : c 0 = 0 := Subtype.ext (zero_mul _)
    have hc1 : c 1 = t := Subtype.ext (one_mul _)
    obtain ⟨x, hx⟩ := h ⟨(p.comp c, p t), (congrArg p hc0).trans h0, congrArg p hc1⟩
    exact ht ((congrArg (fun q : (homotopyFiberSpectrum (𝟙 ((OrthogonalSpectrum.trivialAction
      G).obj WirthmullerSanity.sphereSpectrum))).obj.V.X 1 => q.1.2) hx).symm.trans x.2)

end Sphere

section TwoPoint

variable (G)

/-- The orthogonal `G`-spectrum all of whose levels are the two-point space `Bool` based at
`false`, with the trivial actions of `G` and of the orthogonal groups. -/
def boolSpectrum : OrthogonalGSpectrum.{0} G :=
  (OrthogonalSpectrum.trivialAction G).obj (OrthogonalSpectrum.const Bool false)

/-- **A spectrum with two points at each level.** For the spectrum all of whose levels are the
two-point space, the strict fiber of the identity is the base point at each level, and the
strict fiber of the trivial morphism is the whole two-point space. -/
theorem range_incl_boolSpectrum (n : ℕ) :
    Set.range ((incl (𝟙 (boolSpectrum G))).hom.hom.f n) = {false} ∧
      Set.range ((incl (trivialHom (boolSpectrum G) (boolSpectrum G))).hom.hom.f n) =
        {false, true} := by
  have hb : (Set.univ : Set Bool) = {false, true} := by
    ext b
    cases b <;> simp
  exact ⟨range_incl_id _ n, ((bijective_incl_trivialHom _ _ n).2.range_eq).trans hb⟩

/-- **Discrete levels.** For the spectrum all of whose levels are the two-point space, the
morphism from the strict fiber of the trivial morphism to the homotopy fiber is a bijection at
each level: a path in the two-point space is constant. -/
theorem bijective_toHomotopyFiber_boolSpectrum (n : ℕ) :
    Function.Bijective ((toHomotopyFiber
      (trivialHom (boolSpectrum G) (boolSpectrum G))).hom.hom.f n) := by
  refine ⟨(range_toHomotopyFiber _ n).1, fun q => ?_⟩
  have hq : q ∈ Set.range ((toHomotopyFiber
      (trivialHom (boolSpectrum G) (boolSpectrum G))).hom.hom.f n) := by
    rw [(range_toHomotopyFiber _ n).2]
    intro t
    have hc : ∀ (p : C(I, Bool)) (t : I), p t = p 0 := fun p t =>
      PreconnectedSpace.constant inferInstance p.continuous
    exact (hc q.1.1 t).trans q.2.1
  exact hq

end TwoPoint

end OrthogonalGSpectrum.StrictFiberSanity
