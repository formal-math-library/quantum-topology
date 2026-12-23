import Canon.Lemmas.ClassicalLanglands.Bun.TrivialTranslation
import Canon.Lemmas.ClassicalLanglands.BunStackDescent

/-!
# Bundles over algebras as families over affine schemes

An `R`-point of the stack of bundles on algebras is a family of torsors over `Spec R`. So the
points are the families over affine test schemes, and the automorphisms of a trivial bundle are the
points of the group.

## Main results

* `ClassicalLanglands.BunPoint.essImage_toBun`: the points reach the families over affine schemes.
* `ClassicalLanglands.BunPoint.nonempty_mulEquiv_automorphisms`: automorphisms of trivial bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped MonObj

namespace ClassicalLanglands.BunPoint

variable {k : CommRingCat.{u}} {X G : Over (Spec k)} [GrpObj G]

theorem familyMap_id (A : BunPoint X G) : familyMap (𝟙 A) = 𝟙 (family A) :=
  have h : (familyMap (𝟙 A)).map.hom = 𝟙 A.torsor.tot := rfl
  Bun.Hom.ext' ((algSpec k).map_id (op A.algebra)) h

theorem familyMap_comp {A B C : BunPoint X G} (m : A ⟶ B) (n : B ⟶ C) :
    familyMap (m ≫ n) = familyMap n ≫ familyMap m :=
  have h : (familyMap (m ≫ n)).map.hom = (familyMap n).map.hom ≫ (familyMap m).map.hom := rfl
  Bun.Hom.ext' ((algSpec k).map_comp (Hom.map n).op (Hom.map m).op) h

theorem familyMap_injective {A C : BunPoint X G} {m n : A ⟶ C} (h : familyMap m = familyMap n) :
    m = n :=
  Hom.ext (Quiver.Hom.op_inj ((algSpec k).map_injective (congrArg Bun.Hom.base h)))
    (congrArg (fun f => f.map.hom) h)

/-- The points are the families over affine schemes. -/
theorem essImage_toBun (a : Bun X G) : (toBun X G).essImage a ↔ IsAffine a.base.left := by
  constructor
  · rintro ⟨A, ⟨e⟩⟩
    exact essImage_algSpec.1 ⟨op A.unop.algebra, ⟨Bun.toBase.mapIso e⟩⟩
  · intro h
    obtain ⟨R, ⟨e⟩⟩ := essImage_algSpec.2 h
    let A : BunPoint X G := ⟨R.unop, a.torsor.pullback (X ◁ e.hom)⟩
    let f : family A ⟶ a := ⟨e.hom, .ofPullback _ _⟩
    have : IsIso (Bun.toBase.map f) := e.isIso_hom
    exact ⟨op A, ⟨@asIso _ _ _ _ f
      (Functor.IsStronglyCartesian.isIso_of_base_isIso Bun.toBase (Bun.toBase.map f) f)⟩⟩

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

variable (X G) in
/-- The trivial bundle over an algebra. -/
abbrev trivial (R : CommAlgCat.{u} k) : BunPoint X G :=
  ⟨R, .trivial G _⟩

/-- A map of algebras and a map to the group give a morphism of trivial bundles. -/
theorem exists_translation {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (σ : X ⊗ (algSpec k).obj (op S) ⟶ G) :
    ∃ m : trivial X G R ⟶ trivial X G S, familyMap m = Bun.translation ((algSpec k).map f.op) σ :=
  exists_familyMap_eq (A := trivial X G R) (D := trivial X G S) _

variable (X G) in
/-- The automorphisms of the trivial bundle over the identity of `R` are the maps `X_R → G`. -/
theorem nonempty_mulEquiv_automorphisms (R : CommAlgCat.{u} k) :
    Nonempty ((X ⊗ (algSpec k).obj (op R) ⟶ G) ≃*
      ((toAlgebra X G).mapAut (trivial X G R)).ker) := by
  choose m hm using fun σ => exists_translation (X := X) (G := G) (𝟙 R) σ
  replace hm (σ) : familyMap (m σ) = Bun.translation (𝟙 _) σ :=
    (hm σ).trans (congrArg (Bun.translation · σ) ((algSpec k).map_id (op R)))
  have h₁ : m 1 = 𝟙 (trivial X G R) := familyMap_injective
    (((hm 1).trans (Bun.translation_one _)).trans (familyMap_id (trivial X G R)).symm)
  have h₂ (σ τ) : m σ ≫ m τ = m (σ * τ) := familyMap_injective (by
    rw [familyMap_comp, hm, hm, hm, Bun.translation_comp, whiskerLeft_id, Category.id_comp,
      Category.id_comp])
  let φ : (X ⊗ (algSpec k).obj (op R) ⟶ G) →* Aut (trivial X G R) :=
    { toFun σ := ⟨m σ⁻¹, m σ, by rw [h₂, inv_mul_cancel, h₁], by rw [h₂, mul_inv_cancel, h₁]⟩
      map_one' := Iso.ext ((congrArg m inv_one).trans h₁)
      map_mul' σ τ := Iso.ext ((congrArg m (mul_inv_rev σ τ)).trans (h₂ τ⁻¹ σ⁻¹).symm) }
  have hφ : φ.range = ((toAlgebra X G).mapAut (trivial X G R)).ker := by
    ext a
    constructor
    · rintro ⟨σ, rfl⟩
      refine Iso.ext (Quiver.Hom.op_inj ((algSpec k).map_injective ?_))
      exact (congrArg Bun.Hom.base (hm σ⁻¹)).trans ((algSpec k).map_id (op R)).symm
    · intro ha
      obtain ⟨σ, hσ, -⟩ := Bun.existsUnique_translation (familyMap a.hom)
      have ha' : Hom.map a.hom = 𝟙 R := congrArg Iso.hom ha
      have hb : (algSpec k).map (Hom.map a.hom).op = 𝟙 _ := by
        rw [ha']
        exact (algSpec k).map_id (op R)
      refine ⟨σ⁻¹, Iso.ext (familyMap_injective ?_)⟩
      refine (congrArg (fun t => familyMap (m t)) (inv_inv σ)).trans ((hm σ).trans ?_)
      exact (congrArg (Bun.translation · σ) hb.symm).trans hσ.symm
  have hi : Function.Injective φ := fun σ τ h => by
    have h' : m σ = m τ := congrArg Iso.inv h
    exact (Bun.existsUnique_translation (Bun.translation (𝟙 _) σ)).unique rfl
      ((hm σ).symm.trans ((congrArg familyMap h').trans (hm τ)))
  exact ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr hφ)⟩

end ClassicalLanglands.BunPoint

end
