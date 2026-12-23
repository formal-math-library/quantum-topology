import Canon.Lemmas.Algebra.SimplicialModules.HomologyTransfer
import Canon.Lemmas.Algebra.SimplicialModules.SmulHom
import Canon.Lemmas.Algebra.SimplicialModules.WhiskerEquiv

/-!
# Base change keeps bijectivity on total homology

Let `f` be a map of modules over a simplicial ring `R` that is the base change of a map `g` of
modules that are semifree at every level.  If `g` is bijective on total homology then so is `f`.

## Main results

* `SimplicialDifferential.IsTotalEquiv.baseChange`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory TensorProduct DirectSum

namespace SimplicialDifferential

variable {A R : SimplicialObject CommRingCat.{u}}
  {v : A ⋙ forget₂ CommRingCat RingCat ⟶ R ⋙ forget₂ CommRingCat RingCat}
  {K L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
  {T T' : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)}
  {g : K ⟶ L} {gK : K ⟶ (PresheafOfModules.restrictScalars v).obj T}
  {gL : L ⟶ (PresheafOfModules.restrictScalars v).obj T'} {f : T ⟶ T'}

/-- A square of maps gives one of their extensions. -/
theorem smulHom_square (hsq : gK ≫ (PresheafOfModules.restrictScalars v).map f = g ≫ gL) :
    smulHom v gK ≫ (PresheafOfModules.restrictScalars v).map f =
      g ▷ ringModule v ≫ smulHom v gL := by
  refine tensor_hom_ext fun n x r => ?_
  have h : f.app n (show T.obj n from gK.app n x) = (show T'.obj n from gL.app n (g.app n x)) :=
    congrArg (fun φ : K ⟶ (PresheafOfModules.restrictScalars v).obj T' => φ.app n x) hsq
  change f.app n ((show R.obj n from r) • (show T.obj n from gK.app n x)) =
    (show T'.obj n from (smulHom v gL).app n (g.app n x ⊗ₜ[A.obj n] r))
  refine ((f.app n).hom.map_smul _ _).trans ?_
  exact congrArg (fun y : T'.obj n => (show R.obj n from r) • y) h

/-- A commutative square gives one of totalizations. -/
theorem totalHom_square {K₁ K₂ L₁ L₂ : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    {a : K₁ ⟶ K₂} {b : K₁ ⟶ L₁} {c : K₂ ⟶ L₂} {d : L₁ ⟶ L₂} (h : b ≫ d = a ≫ c)
    (x : ⨁ p : ℕ, K₁.obj (op ⦋p⦌)) :
    totalHom L₁ d (totalHom K₁ b x) = totalHom K₂ c (totalHom K₁ a x) := by
  refine DFinsupp.ext fun p => ?_
  rw [totalHom_apply, totalHom_apply, totalHom_apply, totalHom_apply]
  exact congrArg (fun φ : K₁ ⟶ L₂ => φ.app (op ⦋p⦌) (x p)) h

/-- Restriction of scalars leaves the totalizations as they are. -/
theorem totalMap_restrictScalars (dT : T ⟶ T) :
    totalMap ((PresheafOfModules.restrictScalars v).obj T)
      ((PresheafOfModules.restrictScalars v).map dT) = totalMap T dT :=
  rfl

theorem totalHom_restrictScalars (f : T ⟶ T') :
    totalHom ((PresheafOfModules.restrictScalars v).obj T)
      ((PresheafOfModules.restrictScalars v).map f) = totalHom T f :=
  rfl

variable (v) in
theorem isTotalEquiv_restrictScalars_iff (f : T ⟶ T') (dT : T ⟶ T) (dT' : T' ⟶ T') :
    IsTotalEquiv ((PresheafOfModules.restrictScalars v).map f)
        ((PresheafOfModules.restrictScalars v).map dT)
        ((PresheafOfModules.restrictScalars v).map dT') ↔ IsTotalEquiv f dT dT' := by
  unfold IsTotalEquiv
  rw [totalMap_restrictScalars, totalMap_restrictScalars, totalHom_restrictScalars]
  rfl

variable {d e : K ⟶ K} {d' e' : L ⟶ L} {dT : T ⟶ T} {dT' : T' ⟶ T'}

/-- A map whose extensions to the target ring are bijective is bijective on total homology when
the map tensored with the target ring is. -/
theorem IsTotalEquiv.of_smulHom
    (hgK : d ≫ gK = gK ≫ (PresheafOfModules.restrictScalars v).map dT)
    (hgL : d' ≫ gL = gL ≫ (PresheafOfModules.restrictScalars v).map dT')
    (hsq : gK ≫ (PresheafOfModules.restrictScalars v).map f = g ≫ gL)
    (hbK : ∀ n, Function.Bijective ((smulHom v gK).app n))
    (hbL : ∀ n, Function.Bijective ((smulHom v gL).app n))
    (hG : IsTotalEquiv (g ▷ ringModule v) (d ▷ ringModule v + e ⊗ₘ 0)
      (d' ▷ ringModule v + e' ⊗ₘ 0)) : IsTotalEquiv f dT dT' := by
  have h₁ : IsTotalEquiv ((PresheafOfModules.restrictScalars v).map f)
      ((PresheafOfModules.restrictScalars v).map dT)
      ((PresheafOfModules.restrictScalars v).map dT') :=
    IsHomologyEquiv.of_square (totalHom_bijective (smulHom v gK) hbK)
      (totalHom_bijective (smulHom v gL) hbL)
      (totalHom_totalMap _ _ _ _ (differential_comp_smulHom v gK d e dT hgK))
      (totalHom_totalMap _ _ _ _ (differential_comp_smulHom v gL d' e' dT' hgL))
      (totalHom_square (smulHom_square hsq)) hG
  exact (isTotalEquiv_restrictScalars_iff v f dT dT').1 h₁

/-- **Base change keeps bijectivity on total homology.** -/
theorem IsTotalEquiv.baseChange (hK : IsLevelwiseSemifree d e)
    (hL : IsLevelwiseSemifree d' e') (hg : d ≫ g = g ≫ d') (hge : e ≫ g = g ≫ e')
    (hgK : d ≫ gK = gK ≫ (PresheafOfModules.restrictScalars v).map dT)
    (hgL : d' ≫ gL = gL ≫ (PresheafOfModules.restrictScalars v).map dT')
    (hsq : gK ≫ (PresheafOfModules.restrictScalars v).map f = g ≫ gL)
    (hbK : ∀ n, Function.Bijective ((smulHom v gK).app n))
    (hbL : ∀ n, Function.Bijective ((smulHom v gL).app n))
    (h : IsTotalEquiv g d d') : IsTotalEquiv f dT dT' :=
  IsTotalEquiv.of_smulHom hgK hgL hsq hbK hbL
    (IsTotalEquiv.whiskerRight hK hL hg hge Limits.comp_zero h)

end SimplicialDifferential
