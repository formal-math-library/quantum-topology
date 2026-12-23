import Canon.Bordism.HilbertTQFT
import Canon.Bordism.UnitaryTQFT.Positive
import Canon.Lemmas.Bordism.TQFT
import Canon.Lemmas.Links3.TensorCat.HilbForget

/-!
# Unitary theories as functors to Hilbert spaces

A theory with values in finite-dimensional Hilbert spaces and linear maps has an underlying complex
theory, and its inner products are forms on the spaces of this theory.  A complex theory with forms
comes in this way from a symmetric monoidal functor which preserves the daggers, that is, which
sends the bordism with the opposite orientation to the adjoint map, if and only if it is unitary
with positive forms.

## Main definitions and results

* `BordismB.TQFT.ofHilb`, `BordismB.TQFT.hilbForm`: the complex theory and its inner products.
* `BordismB.TQFT.isPositiveUnitary_ofHilb_iff`: the inner products make the complex theory unitary
  if and only if the functor preserves the daggers.
* `BordismB.TQFT.IsPositiveUnitary.toHilb`: the functor to Hilbert spaces of a unitary theory.
* `BordismB.TQFT.isPositiveUnitary_iff_exists_hilb`: the unitary theories are those of the functors
  to Hilbert spaces which preserve the daggers.
* `BordismB.TQFT.IsHilbertUnitary.isPositiveUnitary`: those whose inner products respect the tensor
  product are among them.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace BordismB.TQFT

variable {m : ℕ}

/-- The complex theory of a theory with values in Hilbert spaces and linear maps. -/
def ofHilb (F : TQFT m Published3.Hilb) : TQFT m (ModuleCat.{0} ℂ) :=
  .ofBraided (F.toFunctor ⋙ Published3.Hilb.forget ⋙ (ModuleCat.isFG ℂ).ι) inferInstance

/-- The inner products of a theory with values in Hilbert spaces, as forms on the spaces of its
complex theory. -/
def hilbForm (F : TQFT m Published3.Hilb) (S : ClosedOrientedManifold m) :
    (ofHilb F).obj S →ₗ⋆[ℂ] (ofHilb F).obj S →ₗ[ℂ] ℂ :=
  innerₛₗ ℂ (E := (F.obj S).space)

/-- The inner products of a theory with values in Hilbert spaces make its complex theory unitary if
and only if the bordism with the opposite orientation goes to the adjoint map. -/
theorem isPositiveUnitary_ofHilb_iff (F : TQFT m Published3.Hilb) :
    (ofHilb F).IsPositiveUnitary (hilbForm F) ↔ ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T),
      F.map (Hom.reverse W : T ⟶ S) = Published3.Hilb.adjoint.dagger (F.map W) := by
  refine ⟨fun hF S T W => ?_, fun hF => ⟨fun S x y => ?_, fun S x hx => ?_,
    fun {S T} W x y => ?_⟩⟩
  · exact (LinearMap.eq_adjoint_iff (F.map (Hom.reverse W : T ⟶ S)) (F.map W)).2 fun y x =>
      (inner_conj_symm _ _).symm.trans ((congrArg star (hF.map_reverse W x y).symm).trans
        (inner_conj_symm _ _))
  · exact (inner_conj_symm (𝕜 := ℂ) (E := (F.obj S).space) y x).symm
  · exact (re_inner_self_pos (𝕜 := ℂ) (E := (F.obj S).space)).2 hx
  · exact (LinearMap.adjoint_inner_right (F.map W) x y).symm.trans
      (congrArg (fun f : (F.obj T).space →ₗ[ℂ] (F.obj S).space => hilbForm F S x (f y)) (hF W).symm)

variable {Z : TQFT m (ModuleCat.{0} ℂ)}
  {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}

namespace IsPositiveUnitary

/-- The inner product of a space of a unitary theory. -/
abbrev core (hZ : Z.IsPositiveUnitary h) (S : ClosedOrientedManifold m) :
    InnerProductSpace.Core ℂ (Z.obj S) where
  inner x y := h S x y
  conj_inner_symm x y := (hZ.symm S y x).symm
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hZ.re_pos S x hx).le
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x hx := by
    by_contra hne
    have := hZ.re_pos S x hne
    simp [hx] at this

/-- The Hilbert space of a manifold. -/
def space (hZ : Z.IsPositiveUnitary h) (S : ClosedOrientedManifold m) : Published3.Hilb :=
  letI := @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (hZ.core S)
  letI : InnerProductSpace ℂ (Z.obj S) := InnerProductSpace.ofCore _
  haveI : FiniteDimensional ℂ (Z.obj S) := Z.finite_obj S
  ⟨Z.obj S⟩

/-- The functor to Hilbert spaces of a unitary theory. -/
def functor (hZ : Z.IsPositiveUnitary h) : ClosedOrientedManifold m ⥤ Published3.Hilb where
  obj := hZ.space
  map f := (Z.map f).hom
  map_id S := congrArg ModuleCat.Hom.hom (Z.toFunctor.map_id S)
  map_comp f g := congrArg ModuleCat.Hom.hom (Z.toFunctor.map_comp f g)

instance (hZ : Z.IsPositiveUnitary h) : hZ.functor.LaxBraided where
  ε := (ε Z.toFunctor).hom
  μ S T := (μ Z.toFunctor S T).hom
  μ_natural_left f S := congrArg ModuleCat.Hom.hom (μ_natural_left Z.toFunctor f S)
  μ_natural_right S f := congrArg ModuleCat.Hom.hom (μ_natural_right Z.toFunctor S f)
  associativity S T U :=
    congrArg ModuleCat.Hom.hom (Functor.LaxMonoidal.associativity Z.toFunctor S T U)
  left_unitality S :=
    congrArg ModuleCat.Hom.hom (Functor.LaxMonoidal.left_unitality Z.toFunctor S)
  right_unitality S :=
    congrArg ModuleCat.Hom.hom (Functor.LaxMonoidal.right_unitality Z.toFunctor S)
  braided S T := congrArg ModuleCat.Hom.hom (Functor.LaxBraided.braided (F := Z.toFunctor) S T)

/-- The theory with values in Hilbert spaces and linear maps of a unitary theory. -/
def toHilb (hZ : Z.IsPositiveUnitary h) : TQFT m Published3.Hilb where
  toFunctor := hZ.functor
  isIso_ε := ⟨(η Z.toFunctor).hom, congrArg ModuleCat.Hom.hom (Functor.Monoidal.ε_η Z.toFunctor),
    congrArg ModuleCat.Hom.hom (Functor.Monoidal.η_ε Z.toFunctor)⟩
  isIso_μ S T := ⟨(δ Z.toFunctor S T).hom,
    congrArg ModuleCat.Hom.hom (Functor.Monoidal.μ_δ Z.toFunctor S T),
    congrArg ModuleCat.Hom.hom (Functor.Monoidal.δ_μ Z.toFunctor S T)⟩

/-- The complex theory of the functor to Hilbert spaces is the theory itself. -/
theorem ofHilb_toHilb (hZ : Z.IsPositiveUnitary h) : ofHilb hZ.toHilb = Z :=
  rfl

/-- The inner products of the functor to Hilbert spaces are the forms of the theory. -/
theorem hilbForm_toHilb (hZ : Z.IsPositiveUnitary h) : hilbForm hZ.toHilb = h :=
  rfl

end IsPositiveUnitary

/-- **Unitary theories are functors to Hilbert spaces.**  The forms `h` make the theory `Z` unitary
if and only if `Z` is isomorphic to the complex theory of a symmetric monoidal functor `F` to the
category of Hilbert spaces and linear maps which sends the bordism with the opposite orientation to
the adjoint map, the isomorphism carrying the inner products of `F` to `h`. -/
theorem isPositiveUnitary_iff_exists_hilb :
    Z.IsPositiveUnitary h ↔ ∃ (F : TQFT m Published3.Hilb) (e : ofHilb F ≅ Z),
      (∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T),
        F.map (Hom.reverse W : T ⟶ S) = Published3.Hilb.adjoint.dagger (F.map W)) ∧
      ∀ (S : ClosedOrientedManifold m) (x y : (ofHilb F).obj S),
        h S ((e.hom.hom.hom.app S).hom x) ((e.hom.hom.hom.app S).hom y) = hilbForm F S x y := by
  refine ⟨fun hZ => ⟨hZ.toHilb, Iso.refl _, (isPositiveUnitary_ofHilb_iff hZ.toHilb).1 hZ,
    fun S x y => rfl⟩, ?_⟩
  rintro ⟨F, e, hF, he⟩
  have hF' := (isPositiveUnitary_ofHilb_iff F).2 hF
  let φ (S : ClosedOrientedManifold m) : (ofHilb F).obj S →ₗ[ℂ] Z.obj S :=
    (e.hom.hom.hom.app S).hom
  have hφ (S : ClosedOrientedManifold m) (x y : (ofHilb F).obj S) :
      h S (φ S x) (φ S y) = hilbForm F S x y := he S x y
  have hs (S : ClosedOrientedManifold m) : Function.Surjective (φ S) :=
    fun x => ⟨(e.inv.hom.hom.app S).hom x, LinearMap.congr_fun
      (congrArg (fun f : Z ⟶ Z => (f.hom.hom.app S).hom) e.inv_hom_id) x⟩
  have hn {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : (ofHilb F).obj S) :
      (Z.map W).hom (φ S x) = φ T (((ofHilb F).map W).hom x) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.hom.hom.naturality W)) x).symm
  clear_value φ
  refine ⟨fun S => ?_, fun S => ?_, fun {S T} W => ?_⟩
  · refine (hs S).forall₂.2 fun x y => ?_
    rw [hφ, hφ, hF'.symm]
  · refine (hs S).forall.2 fun x hx => ?_
    rw [hφ]
    exact hF'.re_pos S x fun h0 => hx (by rw [h0, map_zero])
  · refine (hs S).forall.2 fun x => (hs T).forall.2 fun y => ?_
    rw [hn, hn, hφ, hφ, hF'.map_reverse]

/-- The unitary theories whose forms respect the tensor product, the comparison maps being
isometries, are unitary theories. -/
theorem IsHilbertUnitary.isPositiveUnitary (hZ : Z.IsHilbertUnitary h) : Z.IsPositiveUnitary h where
  symm := hZ.symm
  re_pos := hZ.re_pos
  map_reverse := hZ.map_reverse

end BordismB.TQFT

end
