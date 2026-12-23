import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Canon.Lemmas.AlgebraicTopology.Spectrum.OrthogonalHom
import Canon.Topology.Constructions.SmashProduct
import Mathlib.Topology.CompactOpen

/-!
# Homotopies between maps of orthogonal `G`-spectra

The cylinder `X ∧ I₊` of an orthogonal `G`-spectrum, its two ends, and the homotopies and
`G`-homotopies between two maps `X → Y`.
-/

open CategoryTheory

universe u

namespace OrthogonalSpectrum

/-- The cylinder `X ∧ I₊` on an orthogonal spectrum `X`: its level `n` is the smash product of
`Xₙ` with `I₊ = I ⊔ {+}`, based at `+`, and the orthogonal groups and the structure maps act on
the factor `Xₙ` alone: `A (x ∧ t) = A x ∧ t` and `σ(x ∧ t, v) = σ(x, v) ∧ t`. -/
def cylinder (X : OrthogonalSpectrum.{u}) : OrthogonalSpectrum.{u} where
  X n := SmashProduct (X.base n) (Sum.inr PUnit.unit : ULift.{u} unitInterval ⊕ PUnit.{u + 1})
  base _ := SmashProduct.base _ _
  act n B := Quot.map (Prod.map (X.act n B) id) fun _ _ h =>
    ⟨h.1.imp_left fun e => (congrArg (X.act n B) e).trans (X.act_base n B),
      h.2.imp_left fun e => (congrArg (X.act n B) e).trans (X.act_base n B)⟩
  σ n p k h w v := Quot.map (Prod.map (X.σ n p k h · v) id) (fun _ _ h' =>
    ⟨h'.1.imp_left fun e => (congrArg (X.σ n p k h · v) e).trans (X.σ_base n p k h v),
      h'.2.imp_left fun e => (congrArg (X.σ n p k h · v) e).trans (X.σ_base n p k h v)⟩) w
  act_one n := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (X.act_one n q.1) rfl)
  act_mul n B C := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (X.act_mul n B C q.1) rfl)
  act_base n B := congrArg (Quot.mk _) (Prod.ext (X.act_base n B) rfl)
  continuous_act n :=
    haveI := compactSpace_orthogonalGroup n
    isQuotientMap_quot_mk.continuous_lift_prod_right
      (continuous_quot_mk.comp (((X.continuous_act n).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)))
  continuous_σ n p k h := isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp (((X.continuous_σ n p k h).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)))
  σ_base n p k h v := congrArg (Quot.mk _) (Prod.ext (X.σ_base n p k h v) rfl)
  σ_infty n p k h := Quot.ind fun q =>
    Quot.sound ⟨Or.inl (X.σ_infty n p k h q.1), Or.inl rfl⟩
  σ_zero n := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (X.σ_zero n q.1) rfl)
  σ_assoc n m p k l h₁ h₂ := Quot.ind fun q a b =>
    congrArg (Quot.mk _) (Prod.ext (X.σ_assoc n m p k l h₁ h₂ q.1 a b) rfl)
  σ_equivariant n m k h B B' C hC := Quot.ind fun q v =>
    congrArg (Quot.mk _) (Prod.ext (X.σ_equivariant n m k h B B' C hC q.1 v) rfl)

/-- The cylinder as a functor: a map `f : X → Y` gives `f ∧ I₊ : X ∧ I₊ → Y ∧ I₊`,
`x ∧ t ↦ f x ∧ t`. -/
def cylinderFunctor : OrthogonalSpectrum.{u} ⥤ OrthogonalSpectrum.{u} where
  obj := cylinder
  map f :=
    ⟨fun n => Quot.map (Prod.map (f.f n) id) fun _ _ h =>
        ⟨h.1.imp_left fun e => (congrArg (f.f n) e).trans (f.f_base n),
          h.2.imp_left fun e => (congrArg (f.f n) e).trans (f.f_base n)⟩,
      fun n => continuous_quot_lift _
        (continuous_quot_mk.comp ((f.continuous_f n).prodMap continuous_id)),
      fun n => congrArg (Quot.mk _) (Prod.ext (f.f_base n) rfl),
      fun n B => Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext (f.f_act n B q.1) rfl),
      fun n p k h => Quot.ind fun q v => congrArg (Quot.mk _) (Prod.ext (f.f_σ n p k h q.1 v) rfl)⟩
  map_id _ := hom_ext (funext fun _ => funext (Quot.ind fun _ => rfl))
  map_comp _ _ := hom_ext (funext fun _ => funext (Quot.ind fun _ => rfl))

end OrthogonalSpectrum

namespace OrthogonalGSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

/-- The cylinder `X ∧ I₊` on an orthogonal `G`-spectrum `X`: the cylinder on the underlying
orthogonal spectrum, with `G` acting on the factor `X` alone, `g (x ∧ t) = g x ∧ t`, so trivially
on the interval. -/
def cylinder (X : OrthogonalGSpectrum.{u} G) : OrthogonalGSpectrum.{u} G :=
  ⟨(OrthogonalSpectrum.cylinderFunctor.mapAction G).obj X.obj, fun n =>
    isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
      (((X.property n).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)))⟩

/-- The end `i_t : X → X ∧ I₊` of the cylinder at `t ∈ I`, given levelwise by `x ↦ x ∧ t`. -/
def cylinderEnd (X : OrthogonalGSpectrum.{u} G) (t : unitInterval) :
    X.obj.V ⟶ (cylinder X).obj.V :=
  ⟨fun _ x => SmashProduct.mk _ _ x (Sum.inl (ULift.up t)),
    fun _ => continuous_quot_mk.comp (continuous_id.prodMk continuous_const),
    fun _ => Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- The homotopies and the `G`-homotopies between two maps `f, g : X → Y` of orthogonal
`G`-spectra, maps that need not commute with `G`. The first set holds the homotopies from `f` to
`g`: the maps `h : X ∧ I₊ → Y`, again not necessarily `G`-maps, with `h ∘ i₀ = f` and
`h ∘ i₁ = g`. The second holds the `G`-homotopies: the `G`-maps `h : X ∧ I₊ → Y` with the same
two ends; there is one only if `f` and `g` are `G`-maps.

See more: mandell-may-equivariant-orthogonal p.40
Convention: an orthogonal `G`-spectrum is an orthogonal spectrum with a continuous action of `G` (Schwede's form; its value at a representation `G → O(n)` is the level `Xₙ` with the diagonal action), and `G` is any locally compact group; the value is the pair (homotopies, `G`-homotopies). -/
def homotopies {X Y : OrthogonalGSpectrum.{u} G} (f g : X.obj.V ⟶ Y.obj.V) :
    Set ((cylinder X).obj.V ⟶ Y.obj.V) × Set (cylinder X ⟶ Y) :=
  ({h | cylinderEnd X 0 ≫ h = f ∧ cylinderEnd X 1 ≫ h = g},
    {h | cylinderEnd X 0 ≫ h.hom.hom = f ∧ cylinderEnd X 1 ≫ h.hom.hom = g})

end OrthogonalGSpectrum
