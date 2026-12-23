import Canon.Lemmas.ComplementaryLemmas.EquivariantNorm.InducedMap
import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Norm
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# The edges at a commutative algebra over the rational numbers

The transports of the tensor powers and the values of the algebra are edges of nerves, and so given
by maps of tuples of vector spaces.

## Main results

* `ComplementaryLemmas.EquivariantNorm.foldAt_edge`: the edge from `(R, …, R)` to `R ⊗ ⋯ ⊗ R`.
* `ComplementaryLemmas.EquivariantNorm.component_edge`: the edge from `(R, …, R)` to its member.
* `ComplementaryLemmas.EquivariantNorm.tuple_edge`: the edges of the permutations of `(R, …, R)`.
* `ComplementaryLemmas.EquivariantNorm.actionFamily_edge`: the edges at which `R` multiplies.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open SSet hiding Fam
open InfinityCat FoundationalLemmas.TensorPresentable RatVect
open InfinityCat.FurtherTheory.RationalAlgebra

noncomputable section

namespace ComplementaryLemmas.EquivariantNorm

section Triangles

variable {D : Type*} [Category* D] {x y z : D} {t : (nerve D) _⦋2⦌}

/-- The middle face of a triangle of the nerve is the composite. -/
theorem δ_one_eq_comp {f : x ⟶ y} {g : y ⟶ z} (h₂ : (nerve D).δ 2 t = ComposableArrows.mk₁ f)
    (h₀ : (nerve D).δ 0 t = ComposableArrows.mk₁ g) :
    (nerve D).δ 1 t = ComposableArrows.mk₁ (f ≫ g) :=
  (congrArg ((nerve D).δ 1) (eq_of_δ_two_of_δ_zero (h₂.trans (nerve.δ₂_mk₂_eq f g).symm)
    (h₀.trans (nerve.δ₀_mk₂_eq f g).symm))).trans (nerve.δ₁_mk₂_eq f g)

/-- The last face of a triangle of the nerve is a morphism between the sources of the other two. -/
theorem exists_δ_two_eq {g : y ⟶ z} {h : x ⟶ z} (h₀ : (nerve D).δ 0 t = ComposableArrows.mk₁ g)
    (h₁ : (nerve D).δ 1 t = ComposableArrows.mk₁ h) :
    ∃ f : x ⟶ y, (nerve D).δ 2 t = ComposableArrows.mk₁ f ∧ f ≫ g = h := by
  obtain ⟨x', y', z', f', g', rfl⟩ := ComposableArrows.mk₂_surjective t
  rw [nerve.δ₀_mk₂_eq] at h₀
  rw [nerve.δ₁_mk₂_eq] at h₁
  obtain rfl : y' = y := congrArg (fun s : ComposableArrows D 1 => s.obj 0) h₀
  obtain rfl : z' = z := congrArg (fun s : ComposableArrows D 1 => s.obj 1) h₀
  obtain rfl : x' = x := congrArg (fun s : ComposableArrows D 1 => s.obj 0) h₁
  obtain rfl := mk₁_injective h₀
  exact ⟨f', nerve.δ₂_mk₂_eq f' g', mk₁_injective h₁⟩

/-- The first face of a triangle of the nerve is a morphism between the targets of the other two. -/
theorem exists_δ_zero_eq {f : x ⟶ y} {h : x ⟶ z} (h₂ : (nerve D).δ 2 t = ComposableArrows.mk₁ f)
    (h₁ : (nerve D).δ 1 t = ComposableArrows.mk₁ h) :
    ∃ g : y ⟶ z, (nerve D).δ 0 t = ComposableArrows.mk₁ g ∧ f ≫ g = h := by
  obtain ⟨x', y', z', f', g', rfl⟩ := ComposableArrows.mk₂_surjective t
  rw [nerve.δ₂_mk₂_eq] at h₂
  rw [nerve.δ₁_mk₂_eq] at h₁
  obtain rfl : x' = x := congrArg (fun s : ComposableArrows D 1 => s.obj 0) h₂
  obtain rfl : y' = y := congrArg (fun s : ComposableArrows D 1 => s.obj 1) h₂
  obtain rfl : z' = z := congrArg (fun s : ComposableArrows D 1 => s.obj 1) h₁
  obtain rfl := mk₁_injective h₂
  exact ⟨g', nerve.δ₀_mk₂_eq f' g', mk₁_injective h₁⟩

end Triangles

variable {G : Type 1} [Group G] {n : ℕ} {ρ : G →* Equiv.Perm (Fin n)} {R : Type} [CommRing R]
  [Algebra ℚ R] [MulSemiringAction G R]

theorem single_obj_injective : Function.Injective single.obj := fun _ _ h =>
  congrFun (fam_obj_injective 1 h) 0

/-- An edge between vector spaces is a linear map. -/
theorem exists_single_map {e : (nerve Vect) _⦋1⦌} {V W : Vect} {f : single.obj V ⟶ single.obj W}
    (h : (nerveMap single).app _ e = ComposableArrows.mk₁ f) :
    ∃ φ : V ⟶ W, e = ComposableArrows.mk₁ φ ∧ single.map φ = f := by
  obtain ⟨V', W', φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [nerveMap_app_mk₁] at h
  obtain rfl := single_obj_injective (congrArg (fun s : ComposableArrows Fam 1 => s.obj 0) h)
  obtain rfl := single_obj_injective (congrArg (fun s : ComposableArrows Fam 1 => s.obj 1) h)
  exact ⟨φ, rfl, mk₁_injective h⟩

variable (G R) in
theorem comp_commAlgebraForget_actionAlgebra : actionAlgebra G R ≫ commAlgebraForget vectorSpaces ≫
    underlyingι vectorSpaces = lift (SSet.const (finStarVertex 1)) (𝟙 _) ≫ actionFamily G R :=
  (InducedTuple.comp_commAlgebraForget _).trans
    (congrArg (lift _ _ ≫ ·) (uncurry_ofFamily _ _ _))

variable (G R) in
theorem vectIso_inv_underlying :
    vectIso.inv.app _ (InducedTuple.underlying (actionAlgebra G R)) =
      nerveEquiv.symm (ModuleCat.of ℚ R) := by
  obtain ⟨V, hV⟩ := nerveEquiv.symm.surjective
    (vectIso.inv.app _ (InducedTuple.underlying (actionAlgebra G R)))
  have h : (nerveMap single).app (op ⦋0⦌) (nerveEquiv.symm V) =
      (actionFamily G R).app (op ⦋0⦌) (finStarVertex 1, baseVertex G) := by
    refine (congrArg _ hV).trans ((congrArg (fun φ : underlyingCategory vectorSpaces ⟶ nerve Fam =>
      φ.app _ (InducedTuple.underlying (actionAlgebra G R))) vectIso_inv_comp).trans ?_)
    refine (congrArg (fun φ : nerve (SingleObj G) ⟶ nerve Fam => φ.app _ (baseVertex G))
      (comp_commAlgebraForget_actionAlgebra G R)).trans ?_
    exact congrArg (fun v => (actionFamily G R).app (op ⦋0⦌) (v, baseVertex G))
      (InfinityCat.const_app_zero (finStarVertex.{1} 1) (baseVertex G))
  rw [← hV]
  exact congrArg nerveEquiv.symm (single_obj_injective
    (congrArg (fun s : ComposableArrows Fam 0 => s.obj 0) h))

variable (ρ) in
/-- The edge from the tuple of copies of `R` to their tensor product. -/
theorem foldAt_edge : SSet.yonedaEquiv (lift (SSet.const (baseVertex G)) (𝟙 Δ[1]) ≫
    InducedTuple.foldAt (tensorPowers ρ) (InducedTuple.underlying (actionAlgebra G R))) =
      ComposableArrows.mk₁ ((toTensorPower ρ).app (SingleObj.star G, ModuleCat.of ℚ R)) := by
  have h : pairs.app _ ((lift (𝟙 _) (SSet.const (InducedTuple.underlying
      (actionAlgebra G R)))).app (op ⦋0⦌) (baseVertex G)) =
        nerveEquiv.symm (SingleObj.star G, ModuleCat.of ℚ R) := by
    refine (congrArg (fun v : ComposableArrows Vect 0 => Functor.prod' (baseVertex G) v)
      ((congrArg (vectIso.inv.app _) (InfinityCat.const_app_zero _ (baseVertex G))).trans
        (vectIso_inv_underlying G R))).trans (ComposableArrows.ext₀ rfl)
  rw [InducedTuple.foldAt, component_whiskerRight]
  refine (congrArg SSet.yonedaEquiv (component_whiskerRight pairs _ _)).trans ?_
  rw [h, component_nerveHomotopyLift]

variable (ρ) in
/-- The edge from the tuple of copies of `R` to its member. -/
theorem component_edge (i : Fin n) :
    SSet.yonedaEquiv (lift (SSet.const (InducedTuple.underlying (actionAlgebra G R))) (𝟙 Δ[1]) ≫
      (tensorPowers ρ).componentTransport i) =
        ComposableArrows.mk₁ (evalHom i fun _ => ModuleCat.of ℚ R) := by
  have h : (vectIso.inv ≫ nerveMap (diagonal n)).app _
      (InducedTuple.underlying (actionAlgebra G R)) = nerveEquiv.symm fun _ => ModuleCat.of ℚ R :=
    (congrArg ((nerveMap (diagonal n)).app _) (vectIso_inv_underlying G R)).trans
      (ComposableArrows.ext₀ rfl)
  refine (congrArg SSet.yonedaEquiv (component_whiskerRight _ _ _)).trans ?_
  rw [h, component_nerveHomotopy]
  rfl

/-- The edge of the nerve of a group that an element gives. -/
abbrev loop (g : G) : (nerve (SingleObj G)) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g

theorem δ_loop (g : G) (j : Fin 2) : (nerve (SingleObj G)).δ j (loop g) = baseVertex G :=
  ComposableArrows.ext₀ rfl

/-- The edges at which the algebra multiplies. -/
theorem actionFamily_edge {k l : ℕ} (α : FinPtd.of.{1} k ⟶ FinPtd.of l) (g : G)
    {f : finPointedNerve.{1} _⦋1⦌} (hf : nfinIso.inv.app _ f = ComposableArrows.mk₁ α) :
    (actionFamily G R).app (op ⦋1⦌) (f, loop g) = ComposableArrows.mk₁ (multiply R α g) :=
  (congrArg (fun s : ComposableArrows FinPtd.{1} 1 => s.prod' (loop g) ⋙ actionPowers G R)
    hf).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The edges of the permutations of a tuple of copies of `R`. -/
theorem tuple_edge (g : G) : (lift (𝟙 _) (SSet.const (InducedTuple.underlying
    (actionAlgebra G R))) ≫ (tensorPowers ρ).tuple).app (op ⦋1⦌) (loop g) =
      ComposableArrows.mk₁ (permute ρ R g) := by
  have h : SSet.const (InducedTuple.underlying (actionAlgebra G R)) ≫ vectIso.inv =
      SSet.const (X := nerve (SingleObj G)) (nerveEquiv.symm (ModuleCat.of ℚ R)) :=
    (const_comp _ _).trans (congrArg SSet.const (vectIso_inv_underlying G R))
  exact (congrArg (fun φ : nerve (SingleObj G) ⟶ nerve Vect =>
    Functor.prod' (loop g) (φ.app (op ⦋1⦌) (loop g)) ⋙ copies ρ) h).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end ComplementaryLemmas.EquivariantNorm
