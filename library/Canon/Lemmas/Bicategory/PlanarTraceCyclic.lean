/-
The left planar trace of a planar pivotal 2-category is cyclic, and so are the 2-spherical traces
and the trace pairing of a pivotal 2-category.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Spherical.Pairing
import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion

/-!
# Cyclicity of the planar and the 2-spherical traces

In a planar pivotal 2-category every 1-morphism `f` has a chosen right adjoint `f*` with
`f** = f`, and the mate of a 2-morphism for the chosen adjunctions of `f` and `g` agrees with
its mate for those of `f*` and `g*`.  For 2-morphisms `α : f ⟹ g` and `β : g ⟹ f` the two
composites `α ≫ β` and `β ≫ α` then have the same right planar trace
(`CategoryTheory.Bicategory.PlanarPivotal.rightTrace_comp_comm`): `α` slides over the counit to
its mate on the other strand, and the mate slides back over the unit to its own mate, which is
`α` again.  Here the same is proved for the left planar trace.

The back and the front 2-spherical trace of a pivotal 2-category are right planar traces of a
2-morphism that depends functorially on the given one, so they are cyclic as well, and the trace
pairing of a prefusion 2-category is symmetric.

## Main results

* `CategoryTheory.Bicategory.PlanarPivotal.leftTrace_comp_comm`: the left planar trace is
  cyclic.
* `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.backTrace_comp_comm`,
  `CategoryTheory.Bicategory.SemistrictMonoidal.Pivotal.frontTrace_comp_comm`: the 2-spherical
  traces are cyclic.
* `CategoryTheory.Bicategory.SemistrictMonoidal.IsPrefusion.tracePairing_comm`: the trace
  pairing is symmetric, `⟨α, β⟩ = ⟨β, α⟩`.
-/

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

namespace PlanarPivotal

variable (P : PlanarPivotal B) {a b : B} {f g : a ⟶ b}

/-- The left planar trace of a planar pivotal 2-category is cyclic: for 2-morphisms
`α : f ⟹ g` and `β : g ⟹ f` the composites `α ≫ β` and `β ≫ α` have the same trace. -/
theorem leftTrace_comp_comm (α : f ⟶ g) (β : g ⟶ f) :
    P.leftTrace (α ≫ β) = P.leftTrace (β ≫ α) := by
  have h1 := unit_comp_whiskerLeft_conjugateEquiv (P.adj g) (P.adj f) α
  have h2 := whiskerLeft_comp_counit_eq_conjugateEquiv (P.adj (P.dual f)) (P.adj (P.dual g))
    (conjugateEquiv (P.adj g) (P.adj f) α)
  have hρ : conjugateEquiv (P.adj (P.dual f)) (P.adj (P.dual g))
      (conjugateEquiv (P.adj g) (P.adj f) α) =
        eqToHom (P.dual_dual f) ≫ α ≫ eqToHom (P.dual_dual g).symm := by
    rw [P.mate_eq α, Equiv.apply_symm_apply]
  rw [hρ] at h2
  have e : ∀ x : a ⟶ b, eqToHom (congrArg (· ≫ P.dual x) (P.dual_dual x).symm) =
      eqToHom (P.dual_dual x).symm ▷ P.dual x := fun x => (eqToHom_whiskerRight _ _).symm
  unfold leftTrace
  rw [e f, e g]
  calc
    _ = ((P.adj f).unit ≫ α ▷ P.dual f) ≫ (β ≫ eqToHom (P.dual_dual f).symm) ▷ P.dual f ≫
          (P.adj (P.dual f)).counit := by
      simp only [comp_whiskerRight, Category.assoc]
    _ = (P.adj g).unit ≫ (g ◁ conjugateEquiv (P.adj g) (P.adj f) α ≫
          (β ≫ eqToHom (P.dual_dual f).symm) ▷ P.dual f) ≫ (P.adj (P.dual f)).counit := by
      rw [← h1]
      simp only [Category.assoc]
    _ = (P.adj g).unit ≫ (β ≫ eqToHom (P.dual_dual f).symm) ▷ P.dual g ≫
          (P.dual (P.dual f) ◁ conjugateEquiv (P.adj g) (P.adj f) α ≫
            (P.adj (P.dual f)).counit) := by
      rw [whisker_exchange]
      simp only [Category.assoc]
    _ = (P.adj g).unit ≫ (β ≫ α) ▷ P.dual g ≫ eqToHom (P.dual_dual g).symm ▷ P.dual g ≫
          (P.adj (P.dual g)).counit := by
      have hc : eqToHom (P.dual_dual f).symm ▷ P.dual g ≫
          eqToHom (P.dual_dual f) ▷ P.dual g = 𝟙 _ := by
        rw [← comp_whiskerRight, eqToHom_trans, eqToHom_refl, id_whiskerRight]
      rw [h2]
      simp only [comp_whiskerRight, Category.assoc]
      rw [reassoc_of% hc]

end PlanarPivotal

namespace SemistrictMonoidal

variable [Bicategory.Strict B] {M : SemistrictMonoidal B} {P : M.PlanarPivotal} (V : Pivotal P)

/-- The back 2-spherical trace of a pivotal 2-category is cyclic: for 2-morphisms `α : f ⟹ g`
and `β : g ⟹ f` the composites `α ≫ β` and `β ≫ α` have the same back trace. -/
theorem Pivotal.backTrace_comp_comm {A X : B} {f g : A ⟶ X} (α : f ⟶ g) (β : g ⟶ f) :
    V.backTrace (α ≫ β) = V.backTrace (β ≫ α) := by
  unfold Pivotal.backTrace
  rw [Functor.map_comp, comp_whiskerRight, Functor.map_comp, comp_whiskerRight]
  exact P.toPlanarPivotal.rightTrace_comp_comm _ _

/-- The front 2-spherical trace of a pivotal 2-category is cyclic: for 2-morphisms `α : f ⟹ g`
and `β : g ⟹ f` the composites `α ≫ β` and `β ≫ α` have the same front trace. -/
theorem Pivotal.frontTrace_comp_comm {A X : B} {f g : A ⟶ X} (α : f ⟶ g) (β : g ⟶ f) :
    V.frontTrace (α ≫ β) = V.frontTrace (β ≫ α) := by
  unfold Pivotal.frontTrace
  rw [Functor.map_comp, comp_whiskerRight, Functor.map_comp, comp_whiskerRight]
  exact P.toPlanarPivotal.rightTrace_comp_comm _ _

/-- The trace pairing of a prefusion 2-category with a pivotal structure is symmetric: for
2-morphisms `α : f ⟹ g` and `β : g ⟹ f` the pairing `⟨α, β⟩`, the trace of the 2-endomorphism
`α · β` of `g`, is the pairing `⟨β, α⟩`, the trace of the 2-endomorphism `β · α` of `f`. -/
theorem IsPrefusion.tracePairing_comm {k : Type*} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {A X : B}
    (f g : A ⟶ X) (α : f ⟶ g) (β : g ⟶ f) :
    h.tracePairing V f g α β = h.tracePairing V g f β α := by
  unfold IsPrefusion.tracePairing
  rw [LinearMap.mk₂_apply, LinearMap.mk₂_apply, V.backTrace_comp_comm β α]

end SemistrictMonoidal

end CategoryTheory.Bicategory
