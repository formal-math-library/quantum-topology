/-
Finite étale covers that are torsors under a finite group, and their monodromy.
-/
import Canon.Lemmas.ComplementaryLemmas.FibrePaths.Transitive
import Canon.RepresentationTheory.GeometricLanglands.LocSys.EtaleGroupoid

/-!
# The monodromy of a torsor

Let `Y` be a finite étale cover of a scheme `X` on which a group `H` acts simply transitively on
every fibre.  After the choice of a point of every fibre each path gives an element of `H`, which is
multiplicative in the path and continuous on loops.  If `Y` is connected, every element of `H` comes
from a loop.  If a morphism `F : X ⟶ X` lifts to a morphism of `Y` that commutes with `H`, then the
element of the image of a path under `F` is that of the path, up to the change of the chosen points.

## Main definitions

All names are in `ComplementaryLemmas.FibrePaths`.

* `IsTorsor`: the condition on the action.
* `IsTorsor.cocycle`: the element of `H` given by a path.

## Main results

* `IsTorsor.cocycle_trans`, `IsTorsor.continuous_cocycle`, `IsTorsor.exists_cocycle_eq`
* `IsTorsor.cocycle_map_mul`: the compatibility with a morphism that lifts to `Y`.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Topology

universe v u

noncomputable section

namespace ComplementaryLemmas.FibrePaths

variable {X : Scheme.{u}} {Y : X.FiniteEtale} {H : Type v} [Group H] {D : H → (Y ⟶ Y)}

variable (D) in
/-- The maps `D h` of a finite étale cover act simply transitively on every fibre, so that the cover
is a torsor under the group `H`. -/
structure IsTorsor : Prop where
  /-- The maps are multiplicative. -/
  map_mul (a b : H) : D (a * b) = D a ≫ D b
  /-- The action on the fibres is simply transitive. -/
  existsUnique {x : X.GeometricPoint} (s t : Fib x Y) : ∃! h, fib x (D h) s = t

namespace IsTorsor

variable (hD : IsTorsor D) (b : ∀ x : X.GeometricPoint, Fib x Y) {x y z : X.GeometricPoint}

/-- The element of the group that compares the image of a chosen point along a path with the chosen
point at its end. -/
def cocycle (γ : FiniteEtale.fiberFunctor x ≅ FiniteEtale.fiberFunctor y) : H :=
  (hD.existsUnique (b y) (γ.hom.app Y (b x))).choose

/-- The image of the chosen point along a path. -/
theorem fib_cocycle (γ : FiniteEtale.fiberFunctor x ≅ FiniteEtale.fiberFunctor y) :
    fib y (D (hD.cocycle b γ)) (b y) = γ.hom.app Y (b x) :=
  (hD.existsUnique (b y) (γ.hom.app Y (b x))).choose_spec.1

include hD in
/-- The action is free. -/
theorem eq_of_fib_eq {s : Fib x Y} {g h : H} (e : fib x (D g) s = fib x (D h) s) : g = h :=
  (hD.existsUnique s _).unique e rfl

/-- Paths commute with the maps of covers. -/
theorem app_fib {Y Z : X.FiniteEtale} (γ : FiniteEtale.fiberFunctor x ≅ FiniteEtale.fiberFunctor y)
    (f : Y ⟶ Z) (s : Fib x Y) : γ.hom.app Z (fib x f s) = fib y f (γ.hom.app Y s) :=
  congr($(γ.hom.naturality f) s)

/-- The comparison is multiplicative. -/
theorem cocycle_trans (γ : FiniteEtale.fiberFunctor x ≅ FiniteEtale.fiberFunctor y)
    (δ : FiniteEtale.fiberFunctor y ≅ FiniteEtale.fiberFunctor z) :
    hD.cocycle b (γ ≪≫ δ) = hD.cocycle b δ * hD.cocycle b γ := by
  refine hD.eq_of_fib_eq (s := b z) ?_
  rw [fib_cocycle, hD.map_mul, fib_comp, fib_cocycle, ← app_fib, fib_cocycle]
  rfl

/-- The comparison is trivial for the constant path. -/
theorem cocycle_refl (x : X.GeometricPoint) :
    hD.cocycle b (Iso.refl (FiniteEtale.fiberFunctor x)) = 1 := by
  have h := hD.cocycle_trans b (Iso.refl (FiniteEtale.fiberFunctor x)) (Iso.refl _)
  rwa [Iso.refl_trans, left_eq_mul] at h

/-- On a connected cover every element of the group is the comparison for some path. -/
theorem exists_cocycle_eq [PreconnectedSpace X] [ConnectedSpace Y.left] (x y : X.GeometricPoint)
    (h : H) : ∃ γ : FiniteEtale.fiberFunctor x ≅ FiniteEtale.fiberFunctor y,
      hD.cocycle b γ = h := by
  obtain ⟨γ, hγ⟩ := exists_path_app_eq (b x) (fib y (D h) (b y))
  exact ⟨γ, hD.eq_of_fib_eq ((hD.fib_cocycle b γ).trans hγ)⟩

/-- The comparison of loops is continuous. -/
theorem continuous_cocycle [TopologicalSpace H] (x : X.GeometricPoint) :
    Continuous fun γ : EtaleFundamentalGroup X x ↦ hD.cocycle b γ := by
  have h : Continuous[_, ⊥] fun γ : EtaleFundamentalGroup X x ↦ γ.hom.app Y (b x) :=
    continuous_iInf_dom (continuous_iInf_dom continuous_induced_dom)
  exact @Continuous.comp _ _ _ _ ⊥ _ _
    (fun s : Fib x Y ↦ (hD.existsUnique (b x) s).choose) continuous_bot h

end IsTorsor

/-! ### Morphisms of schemes -/

variable {X' : Scheme.{u}} {f : X ⟶ X'} {Y' : X'.FiniteEtale} {Φ : Y.left ⟶ Y'.left}
  (hΦ : Φ ≫ proj Y' = proj Y ≫ f)

/-- The map of fibres given by a map of covers over a morphism of schemes. -/
def fibOver (x : X.GeometricPoint) (s : Fib x Y) : Fib (x.map f) Y' :=
  let t : Spec (.of x.field) ⟶ Y'.left := toHom (x := x) s ≫ Φ
  ofHom (x := x.map f) t (by
    change (toHom (x := x) s ≫ Φ) ≫ proj Y' = x.hom ≫ f
    rw [Category.assoc, hΦ, ← Category.assoc, toHom_proj])

/-- The map to the pullback given by a map of covers over a morphism of schemes. -/
def toPullback : Y ⟶ (MorphismProperty.Over.pullback (@IsFinite ⊓ @Etale) ⊤ f).obj Y' :=
  MorphismProperty.Over.homMk (pullback.lift Φ (proj Y) hΦ) (pullback.lift_snd _ _ _) trivial

/-- The map of fibres factors through the fibre of the pullback. -/
theorem fiberPullbackIso_hom_app (x : X.GeometricPoint) (s : Fib x Y) :
    (EtaleGroupoid.fiberPullbackIso f x).hom.app Y' (fib x (toPullback hΦ) s) = fibOver hΦ x s := by
  apply toHom_injective
  change (toHom (x := x) s ≫ (toPullback hΦ).left) ≫ pullback.fst (proj Y') f =
    toHom (x := x) s ≫ Φ
  exact (Category.assoc _ _ _).trans (congrArg (toHom (x := x) s ≫ ·) (pullback.lift_fst _ _ _))

/-- The maps of fibres commute with paths. -/
theorem map_app_fibOver {x y : EtaleGroupoid X} (γ : x ⟶ y) (s : Fib x.point Y) :
    ((EtaleGroupoid.map f).map γ).hom.app Y' (fibOver hΦ x.point s) =
      fibOver hΦ y.point (γ.hom.app Y s) := by
  rw [← fiberPullbackIso_hom_app, ← fiberPullbackIso_hom_app, ← IsTorsor.app_fib]
  change (EtaleGroupoid.fiberPullbackIso f y.point).hom.app Y' (γ.hom.app _
    ((EtaleGroupoid.fiberPullbackIso f x.point).inv.app Y'
      ((EtaleGroupoid.fiberPullbackIso f x.point).hom.app Y' _))) = _
  refine congrArg (fun z ↦ (EtaleGroupoid.fiberPullbackIso f y.point).hom.app Y' (γ.hom.app _ z)) ?_
  exact congr($((EtaleGroupoid.fiberPullbackIso f x.point).hom_inv_id_app Y') _)

/-! ### Torsors with a Frobenius structure -/

section Equivariant

variable {F : X ⟶ X} {Φ : Y.left ⟶ Y.left} (hΦ : Φ ≫ proj Y = proj Y ≫ F)

/-- The map of fibres commutes with the action of the group if the map of covers does. -/
theorem fibOver_fib {g : Y ⟶ Y} (hg : Φ ≫ g.left = g.left ≫ Φ) (x : X.GeometricPoint)
    (s : Fib x Y) : fibOver hΦ x (fib x g s) = fib (x.map F) g (fibOver hΦ x s) := by
  apply toHom_injective
  change (toHom (x := x) s ≫ g.left) ≫ Φ = (toHom (x := x) s ≫ Φ) ≫ g.left
  rw [Category.assoc, Category.assoc, hg]

namespace IsTorsor

variable (hD : IsTorsor D) (b : ∀ x : X.GeometricPoint, Fib x Y)

/-- The element of the group that compares the image of a chosen point under the map of fibres with
the chosen point there. -/
def shift (x : X.GeometricPoint) : H :=
  (hD.existsUnique (b (x.map F)) (fibOver hΦ x (b x))).choose

/-- The image of the chosen point under the map of fibres. -/
theorem fib_shift (x : X.GeometricPoint) :
    fib (x.map F) (D (hD.shift hΦ b x)) (b (x.map F)) = fibOver hΦ x (b x) :=
  (hD.existsUnique (b (x.map F)) (fibOver hΦ x (b x))).choose_spec.1

/-- The comparison along the image of a path. -/
theorem cocycle_map_mul (hΦD : ∀ h, Φ ≫ (D h).left = (D h).left ≫ Φ) {x y : EtaleGroupoid X}
    (γ : x ⟶ y) : hD.cocycle b ((EtaleGroupoid.map F).map γ) * hD.shift hΦ b x.point =
      hD.shift hΦ b y.point * hD.cocycle b γ := by
  refine hD.eq_of_fib_eq (s := b (y.point.map F)) ?_
  rw [hD.map_mul, hD.map_mul, fib_comp, fib_comp, fib_shift]
  refine (congrArg _ (hD.fib_cocycle b ((EtaleGroupoid.map F).map γ))).trans ?_
  refine (app_fib ((EtaleGroupoid.map F).map γ) _ _).symm.trans ?_
  refine (congrArg _ (hD.fib_shift hΦ b x.point)).trans ?_
  rw [map_app_fibOver, ← fibOver_fib hΦ (hΦD _), fib_cocycle]

end IsTorsor

end Equivariant

end ComplementaryLemmas.FibrePaths

end
