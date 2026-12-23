/-
The acyclic double of a dg functor as an acyclic theory.
-/
import Canon.ChainFactorization.FieldTheory
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.AcyclicDouble

/-!
# The cone of the identity of a dg functor

The doubles of the values of a dg functor from a dg symmetric monoidal category to complexes are the
values of another one, the cone of its identity.  They are acyclic, so with comparison maps zero
they form an h-split module.  So what is known of the values of h-split modules without their
comparison maps holds for every dg functor.

* `ChainFactorization.coneModule`, `ChainFactorization.isHSplit_coneModule`.
-/

universe w v₁ v₃ u₁

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open StatementNotions.OpenModuli (double isHomologyIso_zero_double)

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] (N : LeftModule.{w, v₁, u₁, v₃} R A)

theorem degreeSign_act {a a' : A} {p : ℤ} {φ : a ⟶ a'} (hφ : φ ∈ homDeg a a' p) (x : N.obj a) :
    degreeSign N.toComplexFamily a' (N.act φ x) =
      p.negOnePow • N.act φ (degreeSign N.toComplexFamily a x) := by
  let := N.decomposition a
  refine DirectSum.Decomposition.inductionOn (N.deg a) (by simp) (@fun q m => ?_)
    (fun u v hu hv => by simp only [map_add, hu, hv, smul_add]) x
  rw [degreeSign_apply N.toComplexFamily (N.act_mem hφ m.2),
    degreeSign_apply N.toComplexFamily m.2, add_comm, Int.negOnePow_add, mul_smul,
    Units.smul_def (q.negOnePow), Units.smul_def (q.negOnePow), map_zsmul]

/-- The cone of the identity of a module, with comparison maps zero. -/
def coneModule : LeftModule.{w, v₁, u₁, v₃} R A where
  toComplexFamily := double N.toComplexFamily
  act := LinearMap.mk₂ R (fun φ x => (N.act φ x.1, N.act φ x.2))
    (fun φ ψ x => Prod.ext (N.act.map_add₂ φ ψ x.1) (N.act.map_add₂ φ ψ x.2))
    (fun c φ x => Prod.ext (N.act.map_smul₂ c φ x.1) (N.act.map_smul₂ c φ x.2))
    (fun φ x y => Prod.ext (map_add (N.act φ) x.1 y.1) (map_add (N.act φ) x.2 y.2))
    fun c φ x => Prod.ext (map_smul (N.act φ) c x.1) (map_smul (N.act φ) c x.2)
  act_mem hφ hx := ⟨N.act_mem hφ hx.1, by
    have := N.act_mem hφ hx.2
    rwa [sub_add_eq_add_sub] at this⟩
  d_act {a a' p φ} x hφ := Prod.ext
    (by
      change N.d a' (N.act φ x.1) + degreeSign N.toComplexFamily a' (N.act φ x.2) =
        N.act (ChainDGCategory.d a a' φ) x.1 +
          p.negOnePow • N.act φ (N.d a x.1 + degreeSign N.toComplexFamily a x.2)
      rw [N.d_act _ hφ, degreeSign_act N hφ, map_add, smul_add, add_assoc])
    (N.d_act _ hφ)
  act_id x := Prod.ext (N.act_id _) (N.act_id _)
  act_comp φ ψ x := Prod.ext (N.act_comp φ ψ _) (N.act_comp φ ψ _)
  μ _ _ := 0
  μ_mem _ _ := zero_mem _
  d_μ _ _ := by simp
  μ_act _ _ _ _ := by simp [← Prod.zero_eq_mk]
  μ_assoc _ _ _ := by simp
  μ_braiding _ _ := by simp

/-- The cone of the identity is h-split, being acyclic. -/
theorem isHSplit_coneModule : IsHSplit (coneModule N) := fun a b =>
  isHomologyIso_zero_double N.toComplexFamily N.toComplexFamily a b _

end ChainFactorization
