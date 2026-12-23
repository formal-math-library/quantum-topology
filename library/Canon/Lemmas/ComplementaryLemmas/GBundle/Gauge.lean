import Canon.AlgebraicGeometry.FarguesFontaine.PhiBundle.Point

/-!
# Gauge transformations of bundles with trivial underlying torsor

For points `c` and `d` of `G(R)`, a point `g` with `g c = d σ(g)` acts on the modules `R ⊗ V` and
takes the Frobenius `c (σ ⊗ 1)` to `d (σ ⊗ 1)`. It is an isomorphism of the tensor functors
`pointBundle σ c` and `pointBundle σ d`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct Published2.GroupFunctor

noncomputable section

namespace ComplementaryLemmas

section Point

variable {E : Type u} [CommRing E] {R : Type u} [CommRing R] [Algebra E R] {σ : R ≃ₐ[E] R}
  {G : CommAlgCat.{u} E ⥤ GrpCat.{u}}

/-- The automorphism of `G(R)` given by the automorphism `σ` of `R`. -/
abbrev pointAut (G : CommAlgCat.{u} E ⥤ GrpCat.{u}) (σ : R ≃ₐ[E] R) :
    G.obj (CommAlgCat.of E R) →* G.obj (CommAlgCat.of E R) :=
  (G.map (CommAlgCat.ofHom σ.toAlgHom)).hom

theorem frobeniusTensor_act (V : Rep G) (g : G.obj (CommAlgCat.of E R)) (x : R ⊗[E] V) :
    frobeniusTensor σ V (V.act (CommAlgCat.of E R) g x) =
      V.act (CommAlgCat.of E R) (pointAut G σ g) (frobeniusTensor σ V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    have h : r ⊗ₜ[E] v = r • ((1 : R) ⊗ₜ[E] v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, frobeniusTensor_smul, frobeniusTensor_smul, map_smul, frobeniusTensor_tmul,
      map_one, V.act_map (CommAlgCat.ofHom σ.toAlgHom) g v]
    rfl

variable {c d g : G.obj (CommAlgCat.of E R)}

theorem act_mul_eq_one (V : Rep G) (h : c * d = 1) :
    V.act (CommAlgCat.of E R) c ∘ₗ V.act (CommAlgCat.of E R) d = LinearMap.id :=
  (map_mul (V.act (CommAlgCat.of E R)) c d).symm.trans ((congrArg _ h).trans (map_one _))

/-- The action of `g` takes the Frobenius of `c` to the Frobenius of `d` if `g c = d σ(g)`. -/
theorem act_pointFrobenius (h : g * c = d * pointAut G σ g) (V : Rep G) (x : R ⊗[E] V) :
    V.act (CommAlgCat.of E R) g (pointFrobenius σ c V x) =
      pointFrobenius σ d V (V.act (CommAlgCat.of E R) g x) := by
  rw [pointFrobenius_apply, pointFrobenius_apply, frobeniusTensor_act, ← Module.End.mul_apply,
    ← Module.End.mul_apply, ← map_mul, ← map_mul, h]

/-- The morphism of tensor functors given by a point `g` with `g c = d σ(g)`. -/
def pointBundleHom (h : g * c = d * pointAut G σ g) : pointBundle σ c ⟶ pointBundle σ d where
  app V := ⟨V.obj.act (CommAlgCat.of E R) g, act_pointFrobenius h V.obj⟩
  naturality _ _ f := PhiBundle.hom_ext (f.hom.2 (CommAlgCat.of E R) g)

instance (h : g * c = d * pointAut G σ g) : (pointBundleHom h).IsMonoidal where
  unit := PhiBundle.hom_ext (LinearMap.ext fun _ => rfl)
  tensor V W := PhiBundle.hom_ext (TensorProduct.ext' fun x y =>
    Rep.tensorObj_act V.obj W.obj (CommAlgCat.of E R) g x y)

end Point

end ComplementaryLemmas
