import Canon.Lemmas.ComplementaryLemmas.Koszul.Cone
import Canon.Lemmas.ComplementaryLemmas.Koszul.Sum
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# The cylinder of a complex with an action of the Koszul complex

The cylinder of `F` is the direct sum of `F` and the mapping cone of its identity. Homotopic
morphisms from `F` are the composites of two sections of its projection with one morphism.
-/

open CategoryTheory Limits CochainComplex CochainComplex.HomComplex

namespace ComplementaryLemmas.Koszul

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {C : Type*} [Category C] [Preadditive C] [Linear k C] [HasBinaryBiproducts C]
  {ρ : V →ₗ[k] (𝟭 C ⟶ 𝟭 C)} {F G K : KoszulModule ρ}

/-- The inclusion of the target in a mapping cone. -/
noncomputable def coneInr (φ : F ⟶ G) : G ⟶ cone φ :=
  homMk (mappingCone.inr φ.1) fun x => (mappingCone.inr_descCochain φ.1 _ _ _).symm.trans
    (congrArg (fun z : Cochain (mappingCone φ.1) (mappingCone φ.1) (-1) =>
      (Cochain.ofHom (mappingCone.inr φ.1)).comp z (zero_add (-1))) (act_cone φ x)).symm

/-- The map of complexes from a mapping cone given by a homotopy that anticommutes with the actions
commutes with the actions. -/
theorem coneAct_comp_desc (φ : F ⟶ G) (s : Cochain F.complex K.complex (-1)) (g : G ⟶ K)
    (hs : δ (-1) 0 s = Cochain.ofHom (φ.1 ≫ g.1))
    (h : ∀ x, (act F x).comp s (by lia : (-1 : ℤ) + (-1) = -2) =
      -s.comp (act K x) (by lia : (-1 : ℤ) + (-1) = -2)) (x : V) :
    (coneAct φ x).comp (Cochain.ofHom (mappingCone.desc φ.1 s g.1 hs)) (add_zero (-1)) =
      (Cochain.ofHom (mappingCone.desc φ.1 s g.1 hs)).comp (act K x) (zero_add (-1)) := by
  refine (mappingCone.ext_cochain_from_iff φ.1 (-2) (-1) (by lia)).2 ⟨?_, ?_⟩
  · rw [← Cochain.comp_assoc_of_third_is_zero_cochain, coneAct, mappingCone.inl_descCochain,
      ← Cochain.comp_assoc_of_second_is_zero_cochain, mappingCone.inl_desc, Cochain.neg_comp,
      Cochain.comp_assoc_of_third_is_zero_cochain, mappingCone.inl_desc, h, neg_neg]
  · rw [← Cochain.comp_assoc_of_first_is_zero_cochain, coneAct, mappingCone.inr_descCochain,
      ← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp,
      Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp, mappingCone.inr_desc,
      act_comp_hom]

/-- The morphism from a mapping cone given by a homotopy that anticommutes with the actions. -/
noncomputable def coneDesc (φ : F ⟶ G) (s : Cochain F.complex K.complex (-1)) (g : G ⟶ K)
    (hs : δ (-1) 0 s = Cochain.ofHom (φ.1 ≫ g.1))
    (h : ∀ x, (act F x).comp s (by lia : (-1 : ℤ) + (-1) = -2) =
      -s.comp (act K x) (by lia : (-1 : ℤ) + (-1) = -2)) : cone φ ⟶ K :=
  homMk (mappingCone.desc φ.1 s g.1 hs) fun x =>
    (congrArg (fun z : Cochain (mappingCone φ.1) (mappingCone φ.1) (-1) =>
      z.comp (Cochain.ofHom (mappingCone.desc φ.1 s g.1 hs)) (add_zero (-1)))
        (act_cone φ x)).trans (coneAct_comp_desc φ s g hs h x)

/-- The zero morphism. -/
def zeroHom (F G : KoszulModule ρ) : F ⟶ G :=
  homMk 0 fun x => by rw [Cochain.ofHom_zero, Cochain.comp_zero, Cochain.zero_comp]

/-- The difference of two morphisms. -/
def subHom (f g : F ⟶ G) : F ⟶ G :=
  homMk (f.1 - g.1) fun x => by
    rw [Cochain.ofHom_sub, Cochain.comp_sub, Cochain.sub_comp, act_comp_hom, act_comp_hom]

variable (F) in
/-- The cylinder of a complex with an action: its direct sum with the cone of its identity. -/
noncomputable def cylinder : KoszulModule ρ :=
  sum F (cone (𝟙 F))

variable (F) in
/-- The projection of the cylinder of a complex to the complex. -/
noncomputable def cylinderFst : cylinder F ⟶ F :=
  sumFst

/-- Two homotopic morphisms are the composites of two sections of the projection of the cylinder
with one morphism. -/
theorem exists_cylinder {f g : F ⟶ G} (h : KoszulModule.homotopic f g) :
    ∃ (i₀ i₁ : F ⟶ cylinder F) (q : cylinder F ⟶ G), i₀ ≫ cylinderFst F = 𝟙 F ∧
      i₁ ≫ cylinderFst F = 𝟙 F ∧ i₀ ≫ q = f ∧ i₁ ≫ q = g := by
  obtain ⟨s, hs⟩ := h
  have hs' : δ (-1) 0 (Cochain.ofHomotopy s) =
      Cochain.ofHom ((𝟙 F : F ⟶ F).1 ≫ (subHom f g).1) := by
    rw [δ_ofHomotopy, ← Cochain.ofHom_sub]
    exact congrArg Cochain.ofHom (Category.id_comp _).symm
  let u : cone (𝟙 F) ⟶ G := coneDesc (𝟙 F) (Cochain.ofHomotopy s) (subHom f g) hs' fun x => by
    refine Cochain.ext _ _ fun p q hpq => ?_
    rw [Cochain.neg_v, Cochain.comp_v _ _ _ p (p - 1) q (by lia) (by lia),
      Cochain.comp_v _ _ _ p (p - 1) q (by lia) (by lia)]
    exact hs x p (p - 1) q
  refine ⟨sumLift (𝟙 F) (coneInr (𝟙 F)), sumLift (𝟙 F) (zeroHom F _), sumDesc g u,
    Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact biprod.lift_fst _ _
  · exact biprod.lift_fst _ _
  · refine biprod.lift_desc.trans ((congrArg₂ (· + ·) (Category.id_comp g.1)
      (mappingCone.inr_desc (𝟙 F.complex) _ _ hs')).trans ?_)
    exact add_sub_cancel g.1 f.1
  · exact biprod.lift_desc.trans ((congrArg₂ (· + ·) (Category.id_comp g.1) zero_comp).trans
      (add_zero _))

end ComplementaryLemmas.Koszul
