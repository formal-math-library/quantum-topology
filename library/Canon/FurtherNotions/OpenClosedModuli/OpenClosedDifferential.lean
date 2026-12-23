/-
The category of chains on the moduli spaces of open–closed surfaces as a dg category.
-/
import Canon.FurtherNotions.OpenClosedModuli.OpenClosedChains

/-!
# Chains on the moduli spaces of open–closed surfaces as a differential graded category

## Main definitions

* `FurtherNotions.OpenClosedModuli.OpenClosedChains.chain`: the chain that a morphism is.
* `FurtherNotions.OpenClosedModuli.OpenClosedChains.chainDGCategory`: degrees and boundaries of chains.
-/

open CategoryTheory ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli.OpenClosedChains

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

instance : Preadditive (OpenClosedChains K d L) where
  homGroup X Y :=
    inferInstanceAs (AddCommGroup ((moduliComplex K _ _).obj (det K d X.boundary Y.boundary)))
  add_comp _ _ _ f f' g := (OpenClosedModuli.comp K d _ _ _ g).map_add f f'
  comp_add _ _ _ f g g' :=
    LinearMap.congr_fun ((OpenClosedModuli.comp K d _ _ _).map_add g g') f

instance : Linear K (OpenClosedChains K d L) where
  homModule X Y :=
    inferInstanceAs (Module K ((moduliComplex K _ _).obj (det K d X.boundary Y.boundary)))
  smul_comp _ _ _ r f g := (OpenClosedModuli.comp K d _ _ _ g).map_smul r f
  comp_smul _ _ _ f r g :=
    LinearMap.congr_fun ((OpenClosedModuli.comp K d _ _ _).map_smul r g) f

/-- The chain that a morphism is. -/
def chain {X Y : OpenClosedChains K d L} :
    (X ⟶ Y) ≃ₗ[K] StatementNotions.OpenModuli.SurfaceChains (det K d X.boundary Y.boundary) :=
  LinearEquiv.refl K _

theorem chain_id (X : OpenClosedChains K d L) : chain (𝟙 X) = thin K d (.refl X.boundary) := rfl

theorem chain_comp {X Y Z : OpenClosedChains K d L} (f : X ⟶ Y) (g : Y ⟶ Z) :
    chain (f ≫ g) = OpenClosedModuli.comp K d _ _ _ (chain g) (chain f) := rfl

/-- The category `OC^d_Λ` as a differential graded category.  A chain on the moduli space has the
dimension of its simplices plus the degree of its determinant lines as its degree, and the
alternating sum of its faces as its boundary.  It is quasi-isomorphic to Costello's cellular model
of this category, as a differential graded symmetric monoidal category and by functors that respect
the types of boundaries (`FurtherNotions.OpenClosedModuli.quasiIsomorphicOver_openClosedChains`).

See more: costello-tcft-calabi-yau p.20
Convention: composition is written with the first morphism first, so `d (f ≫ g) = f ≫ d g + (-1)^|g| d f ≫ g`. Disjoint union is given by a definition of its own. -/
instance chainDGCategory : ChainDGCategory K (OpenClosedChains K d L) where
  homDeg X Y := (moduliComplex K _ _).deg (det K d X.boundary Y.boundary)
  decomposition X Y := (moduliComplex K _ _).decomposition (det K d X.boundary Y.boundary)
  d X Y := (moduliComplex K _ _).d (det K d X.boundary Y.boundary)
  d_mem := (moduliComplex K _ _).d_mem
  d_d := (moduliComplex K _ _).d_d
  id_mem X := thin_mem (.refl X.boundary)
  comp_mem hf hg := by
    rw [add_comm]
    exact OpenClosedModuli.comp_mem hg hf
  d_comp f g hg := boundary_comp hg f

end FurtherNotions.OpenClosedModuli.OpenClosedChains

end
