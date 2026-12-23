import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine


universe u v

open CategoryTheory

noncomputable section

namespace OrthogonalSpectrum

variable (G : Type v) [Group G] [Finite G]

structure GeometricFixedPoints where
  functor : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u}
  level (X : GSpectrum.{u} G) (n : ℕ) : (functor.obj X).X n ≃ₜ levelSpace G X n
  level_base (X : GSpectrum.{u} G) (n : ℕ) : (level X n ((functor.obj X).base n)).1 = X.V.base _
  level_act (X : GSpectrum.{u} G) (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) y :
    (level X n ((functor.obj X).act n A y)).1 = X.V.act _ (tensorOne G n A) (level X n y).1
  level_σ (X : GSpectrum.{u} G) (n m k : ℕ) (h : n + m = k) y (v : OnePoint (Fin m → ℝ)) :
    (level X k ((functor.obj X).σ n m k h y v)).1 = X.V.σ _ _ _ (by rw [← h, Nat.add_mul])
      (level X n y).1 (OnePoint.map (regularDiagonal G m) v)
  level_map {X Y : GSpectrum.{u} G} (φ : X ⟶ Y) (n : ℕ) y :
    (level Y n ((functor.map φ).f n y)).1 = φ.hom.f _ (level X n y).1

def trivialCircle : OrthogonalSpectrum.{u} ⥤ CircleSpectrum.{u} :=
  IsContinuousAction.lift
    { obj := fun Y => Action.trivial Circle Y
      map := fun f => ⟨f, fun _ => (Category.id_comp f).trans (Category.comp_id f).symm⟩ }
    (fun _ _ => continuous_snd)

end OrthogonalSpectrum
