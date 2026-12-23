import Canon.AlgebraicTopology.Spectrum.SModule.Bimodule

/-!
# Smashing with the S-algebra itself

For an S-algebra `R`, regarded as a right module over itself, and a left `R`-module `M`, the action
`R ∧ M → M` identifies `R ∧_R M` with `M`, naturally in `M`.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace ComplementaryLemmas.SelfSmash

open CoordinateFree LSmashStructure.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

/-- An S-algebra as a right module over itself. -/
abbrev rightSelf (R : L.SAlgebra) : R.RightMod where
  carrier := R.carrier.obj
  ract := R.mul
  ract_assoc := R.mul_assoc
  ract_unit := R.mul_unit
  isSModule := R.carrier.property

variable {R : L.SAlgebra} [HasCoequalizers 𝕃.Algebra]

/-- The action `R ∧ M → M` induces an isomorphism `R ∧_R M ≅ M`. -/
def rightSelfIso (M : R.Mod) : relSmash (rightSelf R) M ≅ M.obj.carrier :=
  have : IsIso (L.unitMap.app M.obj.carrier) := M.property
  have hRM : IsIso (L.unitMap.app ((L.smash.obj R.carrier.obj).obj M.obj.carrier)) :=
    L.isSModule_smash R.carrier.property _
  let s : M.obj.carrier ⟶ (L.smash.obj R.carrier.obj).obj M.obj.carrier :=
    inv (L.unitMap.app M.obj.carrier) ≫ (L.smash.map R.unit).app M.obj.carrier
  let t : (L.smash.obj R.carrier.obj).obj M.obj.carrier ⟶
      (L.smash.obj ((L.smash.obj R.carrier.obj).obj R.carrier.obj)).obj M.obj.carrier :=
    inv (L.unitMap.app _) ≫ (L.smash.map R.unit).app _ ≫
      (L.assoc R.carrier.obj R.carrier.obj M.obj.carrier).inv
  have hs : s ≫ M.obj.act = 𝟙 _ := by
    simp only [s, Category.assoc, M.obj.act_unit, IsIso.inv_hom_id]
  let f₁ := (L.smash.map R.mul).app M.obj.carrier
  let f₂ := (L.assoc R.carrier.obj R.carrier.obj M.obj.carrier).hom ≫
    (L.smash.obj R.carrier.obj).map M.obj.act
  have ht₁ : t ≫ f₁ = 𝟙 _ := by
    have h₁ : (L.smash.map R.unit).app ((L.smash.obj R.carrier.obj).obj M.obj.carrier) ≫
        (L.assoc R.carrier.obj R.carrier.obj M.obj.carrier).inv =
        (L.assoc L.sphere R.carrier.obj M.obj.carrier).inv ≫
          (L.smash.map ((L.smash.map R.unit).app R.carrier.obj)).app M.obj.carrier := by
      rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_left, Iso.inv_hom_id_assoc]
    simp only [t, f₁, Category.assoc]
    rw [reassoc_of% h₁, ← NatTrans.comp_app, ← Functor.map_comp, R.unit_mul, ← L.unitMap_assoc,
      Iso.inv_hom_id_assoc, IsIso.inv_hom_id]
  have ht₂ : t ≫ f₂ = M.obj.act ≫ s := by
    have n := L.unitMap.naturality M.obj.act
    dsimp only [Functor.id_obj, Functor.id_map] at n
    have hl : inv (L.unitMap.app _) ≫ (L.smash.obj L.sphere).map M.obj.act =
        M.obj.act ≫ inv (L.unitMap.app M.obj.carrier) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, n]
    simp only [t, f₂, s, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← (L.smash.map R.unit).naturality, reassoc_of% hl]
  have hd : f₁ ≫ M.obj.act = f₂ ≫ M.obj.act :=
    M.obj.act_assoc.trans (Category.assoc _ _ _).symm
  show coequalizer f₁ f₂ ≅ M.obj.carrier from
    { hom := coequalizer.desc M.obj.act hd
      inv := s ≫ coequalizer.π f₁ f₂
      hom_inv_id := coequalizer.hom_ext (by
        rw [coequalizer.π_desc_assoc, Category.comp_id, ← reassoc_of% ht₂, ← coequalizer.condition,
          ← Category.assoc, ht₁, Category.id_comp])
      inv_hom_id := by rw [Category.assoc, coequalizer.π_desc, hs] }

/-- On the smash product over the sphere, `R ∧_R M ≅ M` is the action. -/
theorem relSmashπ_rightSelfIso (M : R.Mod) :
    relSmashπ (rightSelf R) M ≫ (rightSelfIso M).hom = M.obj.act :=
  coequalizer.π_desc _ _

/-- The isomorphism `R ∧_R M ≅ M` is natural in `M`. -/
theorem relSmashMap_rightSelfIso {M N : R.Mod} (f : M ⟶ N) :
    relSmashMap (rightSelf R) f ≫ (rightSelfIso N).hom = (rightSelfIso M).hom ≫ f.hom.hom := by
  apply relSmash_hom_ext
  rw [relSmashπ_relSmashMap_assoc, relSmashπ_rightSelfIso, ← Category.assoc, relSmashπ_rightSelfIso]
  exact f.hom.comm

end ComplementaryLemmas.SelfSmash
