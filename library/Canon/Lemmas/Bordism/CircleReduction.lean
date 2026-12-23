/-
Products with the circle: first cohomology, colourings, and model examples.
-/
import Canon.Bordism.Circle
import Canon.Bordism.ExtendedTQFT
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.One

/-!
# Products with the circle

Lemmas and model examples for the products `M × S¹` of a closed 1-manifold and `Y × S¹` of a
surface with the circle, and for the reduction of a field theory along the circle.

## Main results

* `AlgebraicTopology.singularCohomologyB.ker_map_slice`: in the first cohomology of a space
  identified with a product `X × Y` of path-connected spaces, the classes that vanish on a slice
  `X × {y}` are the classes pulled back from `Y`.
* `AlgebraicTopology.singularCohomologyB.map_slice_eq`: the restriction to a slice `X × {y}` does
  not depend on `y`, for `Y` path-connected.
* `LocallyConstant.prodEquiv`: the locally constant functions on `X × Y`, with `Y` connected, are
  those on `X`.
* `BordismB.Colouring.colourMap_prod`, `BordismB.Colouring.tensorMap_prod`: the colouring maps of a
  product `Y × Q` with a connected space are those of `Y`.
* `BordismB.Colouring.extendedTQFT κ`: the colouring theory in dimension three, as a theory on
  extended surfaces.
* `BordismB.CircleWitness.torus`, `BordismB.CircleWitness.torusProd`: the torus as a closed
  oriented surface, identified with the product of the circle with the circle.
* `BordismB.CircleWitness.torusBordism`, `BordismB.CircleWitness.threeSphere`,
  `BordismB.CircleWitness.emptyExtended n`: the torus as a closed bordism, and the 3-sphere and
  the bordism without points, with the weight `n`, as closed extended bordisms.
-/

universe u v w

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
  {X Y S : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]

/-- The slice `x ↦ (x, y)` of a product, as a continuous map. -/
def sliceMap (X : Type u) [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y] (y : Y) :
    C(X, X × Y) :=
  ⟨fun x => (x, y), continuous_id.prodMk continuous_const⟩

/-- The restriction to a slice `X × {y}` of the class `pr₁^* a + pr₂^* b` of a product is `a`. -/
theorem singularCohomologyB.map_sliceMap_prodMap (y : Y) (a : singularCohomologyB R X A 1)
    (b : singularCohomologyB R Y A 1) :
    singularCohomologyB.map R A 1 (sliceMap X y) (singularCohomologyOneProdMap R A (a, b)) = a := by
  rw [singularCohomologyOneProdMap, LinearMap.coprod_apply, map_add, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, ← singularCohomologyB.map_comp]
  have h1 : (ContinuousMap.fst : C(X × Y, X)).comp (sliceMap X y) = ContinuousMap.id X := rfl
  have h2 : (ContinuousMap.snd : C(X × Y, Y)).comp (sliceMap X y) = ContinuousMap.const X y := rfl
  rw [h1, h2, singularCohomologyB.map_id, singularCohomologyB.map_const R A one_ne_zero,
    LinearMap.id_apply, LinearMap.zero_apply, add_zero]

/-- In the first cohomology of a product of path-connected spaces, the classes that vanish on a
slice `X × {y}` are the classes pulled back from the second factor. -/
theorem singularCohomologyB.ker_map_sliceMap [PathConnectedSpace X] [PathConnectedSpace Y] (y : Y) :
    LinearMap.ker (singularCohomologyB.map R A 1 (sliceMap X y)) =
      LinearMap.range (singularCohomologyB.map R A 1 (ContinuousMap.snd : C(X × Y, Y))) := by
  ext c
  obtain ⟨⟨a, b⟩, rfl⟩ := (singularCohomologyOneProdMap_bijective R A (X := X) (Y := Y)).2 c
  rw [LinearMap.mem_ker, singularCohomologyB.map_sliceMap_prodMap, LinearMap.mem_range]
  constructor
  · rintro rfl
    refine ⟨b, ?_⟩
    rw [singularCohomologyOneProdMap, LinearMap.coprod_apply, map_zero, zero_add]
  · rintro ⟨b', hb'⟩
    have h : singularCohomologyOneProdMap R A (X := X) (Y := Y) (0, b') =
        singularCohomologyOneProdMap R A (a, b) := by
      rw [← hb', singularCohomologyOneProdMap, LinearMap.coprod_apply, map_zero, zero_add]
    exact (congrArg Prod.fst ((singularCohomologyOneProdMap_bijective R A).1 h)).symm

end AlgebraicTopology

namespace Homeomorph

variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]

/-- The first coordinate `S → X` of a space identified with a product `X × Y`. -/
def fstMap (φ : S ≃ₜ X × Y) : C(S, X) :=
  ⟨fun s => (φ s).1, continuous_fst.comp φ.continuous⟩

/-- The second coordinate `S → Y` of a space identified with a product `X × Y`. -/
def sndMap (φ : S ≃ₜ X × Y) : C(S, Y) :=
  ⟨fun s => (φ s).2, continuous_snd.comp φ.continuous⟩

/-- The slice `X → S`, `x ↦ (x, y)`, of a space identified with a product `X × Y`. -/
def sliceMap (φ : S ≃ₜ X × Y) (y : Y) : C(X, S) :=
  ⟨fun x => φ.symm (x, y), φ.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

end Homeomorph

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
  {X Y S : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]

section Homeomorph

variable (φ : S ≃ₜ X × Y) (y : Y) {f : C(X, S)} (hf : ∀ x, f x = φ.symm (x, y))

include hf in
/-- Let `S` be identified with a product `X × Y`.  The restriction to the slice `X × {y}` of a
class pulled back from `X` along the first coordinate is that class. -/
theorem singularCohomologyB.map_slice_map_fst {g : C(S, X)} (hg : ∀ s, g s = (φ s).1) (n : ℕ)
    (a : singularCohomologyB R X A n) :
    singularCohomologyB.map R A n f (singularCohomologyB.map R A n g a) = a := by
  have h : g.comp f = ContinuousMap.id X := by
    ext x
    change g (f x) = x
    rw [hg, hf, φ.apply_symm_apply]
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h, singularCohomologyB.map_id,
    LinearMap.id_apply]

include hf in
/-- Let `S` be identified with a product `X × Y`.  The restriction to the slice `X × {y}` of a
class of positive degree pulled back from `Y` along the second coordinate vanishes. -/
theorem singularCohomologyB.map_slice_map_snd {g : C(S, Y)} (hg : ∀ s, g s = (φ s).2) {n : ℕ}
    (hn : n ≠ 0) (b : singularCohomologyB R Y A n) :
    singularCohomologyB.map R A n f (singularCohomologyB.map R A n g b) = 0 := by
  have h : g.comp f = ContinuousMap.const X y := by
    ext x
    change g (f x) = y
    rw [hg, hf, φ.apply_symm_apply]
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h,
    singularCohomologyB.map_const R A hn, LinearMap.zero_apply]

include hf in
/-- Let `S` be identified with a product `X × Y` of path-connected spaces.  In the first
cohomology of `S`, the classes that vanish on the slice `X × {y}` are the classes pulled back
from `Y` along the second coordinate. -/
theorem singularCohomologyB.ker_map_slice [PathConnectedSpace X] [PathConnectedSpace Y]
    {g : C(S, Y)} (hg : ∀ s, g s = (φ s).2) :
    LinearMap.ker (singularCohomologyB.map R A 1 f) =
      LinearMap.range (singularCohomologyB.map R A 1 g) := by
  have hf' : f = (⟨φ.symm, φ.symm.continuous⟩ : C(X × Y, S)).comp (sliceMap X y) :=
    ContinuousMap.ext hf
  have hg' : g = (ContinuousMap.snd : C(X × Y, Y)).comp (⟨φ, φ.continuous⟩ : C(S, X × Y)) :=
    ContinuousMap.ext hg
  have h1 : (⟨φ.symm, φ.symm.continuous⟩ : C(X × Y, S)).comp
      (⟨φ, φ.continuous⟩ : C(S, X × Y)) = ContinuousMap.id S :=
    ContinuousMap.ext φ.symm_apply_apply
  have h2 : (⟨φ, φ.continuous⟩ : C(S, X × Y)).comp
      (⟨φ.symm, φ.symm.continuous⟩ : C(X × Y, S)) = ContinuousMap.id (X × Y) :=
    ContinuousMap.ext φ.apply_symm_apply
  ext c
  rw [hf', hg', singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.mem_ker,
    LinearMap.comp_apply, ← LinearMap.mem_ker, singularCohomologyB.ker_map_sliceMap,
    LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [LinearMap.comp_apply, hb, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h1,
      singularCohomologyB.map_id, LinearMap.id_apply]
  · rintro ⟨b, rfl⟩
    refine ⟨b, ?_⟩
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply (singularCohomologyB.map R A 1 _)
      (singularCohomologyB.map R A 1 _), ← singularCohomologyB.map_comp, h2,
      singularCohomologyB.map_id, LinearMap.id_apply]

include hf in
/-- Let `S` be identified with a product `X × Y`, with `Y` path-connected.  The restriction of
cohomology classes of `S` to the slice `X × {y}` does not depend on the point `y`. -/
theorem singularCohomologyB.map_slice_eq [PathConnectedSpace Y] {y' : Y} {f' : C(X, S)}
    (hf' : ∀ x, f' x = φ.symm (x, y')) (n : ℕ) :
    singularCohomologyB.map R A n f = singularCohomologyB.map R A n f' := by
  let γ : Path y y' := PathConnectedSpace.somePath y y'
  refine singularCohomologyB.map_eq_of_homotopy R A n
    { toFun := fun p => φ.symm (p.2, γ p.1)
      continuous_toFun :=
        φ.symm.continuous.comp (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
      map_zero_left := fun x => by simp [hf]
      map_one_left := fun x => by simp [hf'] }

/-- Let `S` be identified with a product `X × Y`, with `X` not empty.  The pull-back of
cohomology classes from `Y` to `S` along the second coordinate is injective. -/
theorem singularCohomologyB.map_snd_injective [Nonempty X] {g : C(S, Y)}
    (hg : ∀ s, g s = (φ s).2) (n : ℕ) :
    Function.Injective (singularCohomologyB.map R A n g) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let j : C(Y, S) := ⟨fun z => φ.symm (x₀, z),
    φ.symm.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have h : g.comp j = ContinuousMap.id Y := by
    ext z
    change g (φ.symm (x₀, z)) = z
    rw [hg, φ.apply_symm_apply]
  refine Function.LeftInverse.injective (g := singularCohomologyB.map R A n j) fun b => ?_
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h, singularCohomologyB.map_id,
    LinearMap.id_apply]

end Homeomorph

/-- The first real cohomology of the circle has dimension one. -/
theorem finrank_singularCohomology_one_circle :
    Module.finrank ℝ (singularCohomologyB ℝ Circle ℝ 1) = 1 := by
  rw [(singularCohomologyOneCircle ℝ ℝ).finrank_eq, Module.finrank_self]

/-- The first cohomology of a space without points vanishes. -/
theorem subsingleton_singularCohomology_of_isEmpty [IsEmpty X] (n : ℕ) :
    Subsingleton (singularCohomologyB R X A n) := by
  have := isEmpty_singularSimplex (X := X) n
  unfold singularCohomologyB
  infer_instance

end AlgebraicTopology

section LocallyConstant

variable {P X Y κ : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

/-- A locally constant function on a space identified with a product `X × Y`, with `Y` connected,
does not depend on the second coordinate. -/
theorem LocallyConstant.apply_symm_prod_eq [PreconnectedSpace Y] (φ : P ≃ₜ X × Y)
    (c : LocallyConstant P κ) (x : X) (y y' : Y) : c (φ.symm (x, y)) = c (φ.symm (x, y')) := by
  have hlc : IsLocallyConstant fun s : Y => c (φ.symm (x, s)) :=
    c.isLocallyConstant.comp_continuous
      (φ.symm.continuous.comp (continuous_const.prodMk continuous_id))
  exact hlc.apply_eq_of_preconnectedSpace y y'

/-- The locally constant functions on a space identified with a product `X × Y`, with `Y`
connected, are the locally constant functions on `X`: a function is restricted to the slice
`X × {y₀}`, and a function on `X` is composed with the first coordinate. -/
def LocallyConstant.prodEquiv [PreconnectedSpace Y] (φ : P ≃ₜ X × Y) (y₀ : Y) (κ : Type*) :
    LocallyConstant P κ ≃ LocallyConstant X κ where
  toFun c := c.comap ⟨fun x => φ.symm (x, y₀),
    φ.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  invFun d := d.comap ⟨fun p => (φ p).1, continuous_fst.comp φ.continuous⟩
  left_inv c := by
    ext p
    change c (φ.symm ((φ p).1, y₀)) = c p
    rw [LocallyConstant.apply_symm_prod_eq φ c (φ p).1 y₀ (φ p).2, Prod.mk.eta,
      φ.symm_apply_apply]
  right_inv d := by
    ext x
    change d (φ (φ.symm (x, y₀))).1 = d x
    rw [φ.apply_symm_apply]

/-- Two locally constant functions on a space without points are equal. -/
theorem LocallyConstant.eq_of_isEmpty [IsEmpty X] (c c' : LocallyConstant X κ) : c = c' :=
  LocallyConstant.ext fun x => isEmptyElim x

/-- The functions on the set of the locally constant maps from a connected space to a finite set
`κ` form a space of dimension the number of elements of `κ`. -/
theorem LocallyConstant.finrank_fun (k : Type*) [Field k] (X : Type*) [TopologicalSpace X]
    [ConnectedSpace X] (κ : Type*) [Fintype κ] :
    Module.finrank k (LocallyConstant X κ → k) = Fintype.card κ := by
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let E : LocallyConstant X κ ≃ κ :=
    { toFun := fun f => f x₀
      invFun := fun a => LocallyConstant.const X a
      left_inv := fun f => LocallyConstant.ext fun x =>
        f.isLocallyConstant.apply_eq_of_preconnectedSpace x₀ x
      right_inv := fun a => rfl }
  rw [← (LinearEquiv.funCongrLeft k k E).finrank_eq, Module.finrank_fintype_fun_eq_card]

end LocallyConstant

namespace BordismB

namespace Colouring

section Product

variable {κ : Type} {m n : ℕ} {M N : ClosedOrientedManifold m}
  {T T' : ClosedOrientedManifold n} {Q : Type*} [TopologicalSpace Q] [PreconnectedSpace Q]

/-- The colouring map of a product.  Let the bordism `W` from `T` to `T'` be identified with
the product `Y × Q` of a bordism `Y` from `M` to `N` and a connected space `Q`, in such a way
that the two ends of `W` are the ends of `Y` times `Q`, through identifications `e` of `T` with
`M × Q` and `e'` of `T'` with `N × Q`.  Then the colouring map of `W` is the colouring map of
`Y`, when the functions on the colourings of `T` and of `M`, and of `T'` and of `N`, are
identified through the slice at a point `z` of `Q`. -/
theorem colourMap_prod [Finite κ] (k : Type*) [CommSemiring k] (W : BordismB T T')
    (Y : BordismB M N) (e : T.carrier ≃ₜ M.carrier × Q) (e' : T'.carrier ≃ₜ N.carrier × Q)
    (ψ : W.carrier ≃ₜ Y.carrier × Q) (z : Q)
    (hin : ∀ p : T.carrier, ψ (W.inCollar (Manifold.halfLineMk 0, p)) =
      (Y.inCollar (Manifold.halfLineMk 0, (e p).1), (e p).2))
    (hout : ∀ q : T'.carrier, ψ (W.outCollar (Manifold.halfLineMk 0, q)) =
      (Y.outCollar (Manifold.halfLineMk 0, (e' q).1), (e' q).2)) :
    colourMap k κ W ∘ₗ LinearMap.funLeft k k (LocallyConstant.prodEquiv e z κ) =
      LinearMap.funLeft k k (LocallyConstant.prodEquiv e' z κ) ∘ₗ colourMap k κ Y := by
  unfold colourMap
  rw [← LinearMap.spanMap_comp_left, ← LinearMap.spanMap_comp_right]
  refine LinearMap.spanMap_congr (LocallyConstant.prodEquiv ψ z κ) (fun c => ?_) (fun c => ?_)
  · ext x
    change c (ψ.symm (Y.inCollar (Manifold.halfLineMk 0, x), z)) =
      c (W.inCollar (Manifold.halfLineMk 0, e.symm (x, z)))
    congr 1
    rw [ψ.symm_apply_eq, hin, e.apply_symm_apply]
  · ext q
    change c (ψ.symm (Y.outCollar (Manifold.halfLineMk 0, (e' q).1), z)) =
      c (W.outCollar (Manifold.halfLineMk 0, q))
    rw [LocallyConstant.apply_symm_prod_eq ψ c _ z (e' q).2, ← hout, ψ.symm_apply_apply]

/-- The comparison maps of the colouring theory for products.  If `T` is identified with `M × Q`
and `T'` with `N × Q`, with `Q` connected, and `T ⊔ T'` with `(M ⊔ N) × Q` by the disjoint union
of the two identifications, then the comparison map for `M` and `N` is the comparison map for
`T` and `T'`, when functions on colourings are identified through the slice at a point of
`Q`. -/
theorem tensorMap_prod (k : Type*) [CommSemiring k] (e : T.carrier ≃ₜ M.carrier × Q)
    (e' : T'.carrier ≃ₜ N.carrier × Q) (e'' : (T.sum T').carrier ≃ₜ (M.sum N).carrier × Q) (z : Q)
    (hl : ∀ p : T.carrier, e'' (Sum.inl p) = (Sum.inl (e p).1, (e p).2))
    (hr : ∀ q : T'.carrier, e'' (Sum.inr q) = (Sum.inr (e' q).1, (e' q).2)) :
    LinearMap.funLeft k k (LocallyConstant.prodEquiv e'' z κ) ∘ₗ tensorMap k κ M N =
      tensorMap k κ T T' ∘ₗ
        TensorProduct.map (LinearMap.funLeft k k (LocallyConstant.prodEquiv e z κ))
          (LinearMap.funLeft k k (LocallyConstant.prodEquiv e' z κ)) := by
  refine TensorProduct.ext' fun f g => ?_
  funext c
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.funLeft_apply,
    tensorMap_tmul]
  congr 2
  · ext x
    change c (e''.symm (Sum.inl x, z)) = c (Sum.inl (e.symm (x, z)))
    congr 1
    exact e''.symm_apply_eq.2 ((hl _).trans (by rw [e.apply_symm_apply]; rfl)).symm
  · ext y
    change c (e''.symm (Sum.inr y, z)) = c (Sum.inr (e'.symm (y, z)))
    congr 1
    exact e''.symm_apply_eq.2 ((hr _).trans (by rw [e'.apply_symm_apply]; rfl)).symm

/-- The colouring map of the bordism without points between two empty manifolds is the
identification of the functions on the one colouring of each. -/
theorem colourMap_emptyBordism (k : Type*) [CommSemiring k] [Finite κ]
    (M N : ClosedOrientedManifold m) [IsEmpty M.carrier] [IsEmpty N.carrier]
    (f : LocallyConstant M.carrier κ → k) (ψ : LocallyConstant N.carrier κ)
    (φ : LocallyConstant M.carrier κ) :
    colourMap k κ (emptyBordism M N) f ψ = f φ := by
  have hbij : Function.Bijective (resOut (κ := κ) (emptyBordism M N)) :=
    ⟨fun c c' _ => LocallyConstant.eq_of_isEmpty c c', fun ψ' =>
      ⟨⟨fun x => isEmptyElim x, fun _ => by
        convert isOpen_univ
        exact Set.eq_univ_of_forall fun x => isEmptyElim x⟩, LocallyConstant.eq_of_isEmpty _ _⟩⟩
  unfold colourMap
  rw [LinearMap.spanMap_eq_funLeft (fun _ => φ) hbij fun c => LocallyConstant.eq_of_isEmpty _ _]
  rfl

/-- The colouring map of the cylinder over the target of a diffeomorphism `g`, seen from the
source of `g`, is the pushforward along `g`. -/
theorem colourMap_cylinder_relabelIn (k : Type*) [CommSemiring k] [Finite κ]
    {M N : ClosedOrientedManifold m} (g : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hg : M.orientation.Preserves N.orientation g) :
    colourMap k κ ((cylinder N).relabelIn g hg) = pushforward k κ ⟨g, g.continuous⟩ := by
  rw [colourMap_relabelIn, colourMap_cylinder, LinearMap.id_comp]

end Product

variable (κ : Type) [Finite κ]

/-- The colouring theory on extended surfaces: an extended surface goes to the complex functions
on the colourings of its surface, an extended bordism to the colouring map of its bordism.  The
Lagrangian subspaces and the weights play no role. -/
def extendedTQFT : ExtendedTQFTB fun S => LocallyConstant S.surface.carrier κ → ℂ where
  map W := colourMap ℂ κ W.toBordismB
  tensor S S' := LinearEquiv.ofBijective (tensorMap ℂ κ S.surface S'.surface) tensorMap_bijective
  unit := (LinearEquiv.ofBijective (unitMap ℂ κ 2) unitMap_bijective).symm
  map_congr _ _ ψ hψ hin hout _ := colourMap_eq_of_equiv ⟨ψ, hψ, hin, hout⟩
  map_gluing _ _ _ _ _ h := h.1.colourMap_comp.symm
  map_cylinder S := colourMap_cylinder S.surface
  map_sum W W' x y :=
    LinearMap.congr_fun (colourMap_sum W.toBordismB W'.toBordismB) (x ⊗ₜ[ℂ] y)
  map_associator S S' S'' x y z := by
    have h := LinearMap.congr_fun
      (pushforward_sumAssoc_comp_tensorMap (k := ℂ) (κ := κ) S.surface S'.surface S''.surface)
      ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)
    exact (LinearMap.congr_fun (colourMap_cylinder_relabelIn ℂ
      (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface)
      (ClosedOrientedManifold.preserves_sumAssoc S.surface S'.surface S''.surface)) _).trans h
  map_leftUnitor S v x := by
    have h := LinearMap.congr_fun
      (pushforward_emptySum_comp_tensorMap (k := ℂ) (κ := κ) S.surface)
      ((LinearEquiv.ofBijective (unitMap ℂ κ 2) unitMap_bijective).symm v ⊗ₜ[ℂ] x)
    refine (LinearMap.congr_fun (colourMap_cylinder_relabelIn ℂ
      (ClosedOrientedManifold.emptySum S.surface)
      (ClosedOrientedManifold.preserves_emptySum S.surface)) _).trans ?_
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul] at h
    rw [show unitMap ℂ κ 2 ((LinearEquiv.ofBijective (unitMap ℂ κ 2) unitMap_bijective).symm v) = v
      from (LinearEquiv.ofBijective (unitMap ℂ κ 2) unitMap_bijective).apply_symm_apply v] at h
    exact h
  map_rightUnitor S x v := by
    have h := LinearMap.congr_fun
      (pushforward_sumEmpty_comp_tensorMap (k := ℂ) (κ := κ) S.surface)
      (x ⊗ₜ[ℂ] (LinearEquiv.ofBijective (unitMap ℂ κ 2) unitMap_bijective).symm v)
    refine (LinearMap.congr_fun (colourMap_cylinder_relabelIn ℂ
      (ClosedOrientedManifold.sumEmpty S.surface)
      (ClosedOrientedManifold.preserves_sumEmpty S.surface)) _).trans ?_
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul] at h
    rw [show unitMap ℂ κ 2 ((LinearEquiv.ofBijective (unitMap ℂ κ 2) unitMap_bijective).symm v) = v
      from (LinearEquiv.ofBijective (unitMap ℂ κ 2) unitMap_bijective).apply_symm_apply v] at h
    exact h
  map_braiding S S' x y := by
    have h := LinearMap.congr_fun
      (pushforward_sumComm_comp_tensorMap (k := ℂ) (κ := κ) S.surface S'.surface) (x ⊗ₜ[ℂ] y)
    exact (LinearMap.congr_fun (colourMap_cylinder_relabelIn ℂ
      (ClosedOrientedManifold.sumComm S.surface S'.surface)
      (ClosedOrientedManifold.preserves_sumComm S.surface S'.surface)) _).trans h

/-- The colouring theory on extended surfaces takes an extended bordism to the colouring map of
its bordism. -/
theorem extendedTQFT_map {S S' : ExtendedSurface} (W : ExtendedBordismB S S') :
    (extendedTQFT κ).map W = colourMap ℂ κ W.toBordismB :=
  rfl

end Colouring

namespace CircleWitness

/-- The torus `S¹ × S¹` as a closed oriented surface: the torus charted over the half-plane,
charted over the plane. -/
def torus : ClosedOrientedManifold 2 where
  carrier := Manifold.OverEuclidean 2 Manifold.TorusOverHalfSpace
  orientation := Manifold.OverEuclidean.orientation 2 Manifold.TorusOverHalfSpace.orientation

/-- The identification of the torus with the product of the circle with the circle. -/
def torusProd : torus.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle :=
  (Manifold.OverEuclidean.diffeomorph 2 Manifold.TorusOverHalfSpace ∞).symm.trans
    Manifold.TorusOverHalfSpace.ofProd.symm

/-- The identification of the torus with `S¹ × S¹` preserves orientation. -/
theorem preserves_torusProd :
    torus.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) torusProd := by
  have h1 : Manifold.TorusOverHalfSpace.orientation.Preserves torus.orientation
      (Manifold.OverEuclidean.diffeomorph 2 Manifold.TorusOverHalfSpace ∞) :=
    Manifold.ModelChange.preserves_equiv _ _ _
  exact Manifold.Orientation.Preserves.diffeomorph_trans h1.diffeomorph_symm
    Manifold.TorusOverHalfSpace.preserves_ofProd.diffeomorph_symm

/-- The circle, as a closed oriented 1-manifold, is path-connected. -/
theorem pathConnectedSpace_circle : PathConnectedSpace circle.carrier :=
  inferInstanceAs (PathConnectedSpace Circle)

/-- The torus has a point. -/
instance : Nonempty torus.carrier :=
  ⟨torusProd.symm ((1 : Circle), (1 : Circle))⟩

/-- The identification of the empty surface with the product of the empty 1-manifold with the
circle. -/
def emptyProd : ExtendedSurface.empty.surface.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯
    (ClosedOrientedManifold.empty 1).carrier × Circle where
  toEquiv := Equiv.equivOfIsEmpty _ _
  contMDiff_toFun x := isEmptyElim x
  contMDiff_invFun x := isEmptyElim x

/-- The torus, a closed surface, as a bordism from the empty 1-manifold to itself. -/
def torusBordism : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1) :=
  ofClosed Manifold.TorusOverHalfSpace Manifold.TorusOverHalfSpace.orientation

/-- The torus has a point. -/
instance : Nonempty torusBordism.carrier :=
  ⟨Manifold.TorusOverHalfSpace.mk 1 1⟩

/-- The torus is connected. -/
instance : ConnectedSpace torusBordism.carrier :=
  Manifold.TorusOverHalfSpace.connectedSpace

/-- The 3-sphere with the weight `0`, a closed extended bordism. -/
def threeSphere : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty where
  toBordismB := sphere 2
  weight := 0

/-- The bordism without points with the weight `n`, a closed extended bordism. -/
def emptyExtended (n : ℤ) : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty where
  toBordismB := emptyBordism _ _
  weight := n

end CircleWitness

end BordismB
